module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lael Edwards-Costa, "Outer length billiards
   on polygons", arXiv:2510.11869, https://arxiv.org/abs/2510.11869. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11869.PolygonalVertices

import Mathlib.Topology.Order.Lattice

/-!
# Regularity, Connected-Component Constancy, and Ray Discontinuities

Topological regularity of `outerLengthBilliard (Q.hull ℝ)` for a strictly positively convex $n$-gon
`Q` (Section 2.1, `fourth_polygons.tex:190-211`) from `arXiv:2510.11869v1` under standard Lean
axioms: open wedge continuity (`continuousOn_auxRadius_oneStepNonsingular`,
`continuousOn_outerLengthBilliard`), connected-component constancy of visible vertices
(`rightVertex_eq_on_isPreconnected`, `leftVertex_eq_on_isPreconnected`,
`supportVertices_eq_on_isPreconnected`), and discontinuity on clockwise side rays
(`not_tendsto_outerLengthBilliard_at_mem_clockwiseSideRay`).
-/

public section
namespace Papers.arxiv_2510_11869
open Affine EuclideanGeometry Filter Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace Topology
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

private noncomputable def perpVec (u : Plane) : Plane := !₂[-u 1, u 0]
private lemma inner_fin2 (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma norm_sq_fin2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring
private lemma inner_perpVec_left (u v : Plane) : inner ℝ (perpVec u) v = areaForm u v := by
  rw [inner_fin2, stdPlaneOrientation_areaForm_apply]
  change (-u 1) * v 0 + u 0 * v 1 = _; ring
private lemma norm_perpVec (u : Plane) : ‖perpVec u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_sq_fin2, norm_sq_fin2]; change (-u 1) ^ 2 + u 0 ^ 2 = _; ring)
private lemma areaForm_perpVec_unit {u : Plane} (hu : ‖u‖ = 1) : areaForm u (perpVec u) = 1 := by
  rw [← inner_perpVec_left, real_inner_self_eq_norm_sq, norm_perpVec, hu, one_pow]
private lemma orthonormal_decomp {u : Plane} (hu : ‖u‖ = 1) (w : Plane) :
    inner ℝ u w • u + inner ℝ (perpVec u) w • perpVec u = w := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_fin2, hu, one_pow]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, inner_fin2] <;> change _ = w _ <;>
    first
    | (change (u 0 * w 0 + u 1 * w 1) * u 0 + (-u 1 * w 0 + u 0 * w 1) * (-u 1) = w 0
       linear_combination w 0 * hu2)
    | (change (u 0 * w 0 + u 1 * w 1) * u 1 + (-u 1 * w 0 + u 0 * w 1) * u 0 = w 1
       linear_combination w 1 * hu2)
private lemma inner_linComb_perp {u : Plane} (hu : ‖u‖ = 1) (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℝ (a₁ • u + b₁ • perpVec u) (a₂ • u + b₂ • perpVec u) = a₁ * a₂ + b₁ * b₂ := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_fin2, hu, one_pow]
  rw [inner_fin2]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change (a₁ * u 0 + b₁ * (-u 1)) * (a₂ * u 0 + b₂ * (-u 1)) +
    (a₁ * u 1 + b₁ * u 0) * (a₂ * u 1 + b₂ * u 0) = a₁ * a₂ + b₁ * b₂
  linear_combination (a₁ * a₂ + b₁ * b₂) * hu2
private lemma inner_sq_add_areaForm_sq (u v : Plane) :
    inner ℝ u v ^ 2 + areaForm u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_fin2, stdPlaneOrientation_areaForm_apply, norm_sq_fin2, norm_sq_fin2]; ring
private noncomputable def unitRay (x z : Plane) : Plane := (dist x z)⁻¹ • (z - x)
private lemma norm_unitRay {x z : Plane} (hxz : x ≠ z) : ‖unitRay x z‖ = 1 := by
  rw [unitRay, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), dist_comm x z,
    dist_eq_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxz.symm))]
private lemma sub_eq_dist_smul_unitRay {x z : Plane} (hxz : x ≠ z) :
    z - x = dist x z • unitRay x z := by
  rw [unitRay, smul_smul, mul_inv_cancel₀ (dist_pos.mpr hxz).ne', one_smul]
private lemma smul_of_areaForm_eq_zero {u v : Plane} (hu : u ≠ 0) (h : areaForm u v = 0) :
    v = (inner ℝ u v / ‖u‖ ^ 2) • u := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hdet : u 0 * v 1 - u 1 * v 0 = 0 := by rwa [stdPlaneOrientation_areaForm_apply] at h
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
    div_mul_eq_mul_div] <;> rw [eq_div_iff hn, inner_fin2, norm_sq_fin2] <;>
    first | linear_combination -u 1 * hdet | linear_combination u 0 * hdet
private lemma sbtw_sub_eq_smul {a b c : Plane} (h : Sbtw ℝ a b c) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, a - b = (θ / (1 - θ)) • (b - c) := by
  obtain ⟨⟨θ, ⟨h0, h1⟩, hθ⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [AffineMap.lineMap_apply_module'] at hθ; refine ⟨θ, ⟨h0, h1⟩, ?_⟩; ext i
  have hi := congrArg (fun v : Plane ↦ v i) hθ
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
  field_simp [(sub_pos.mpr h1).ne']; linear_combination hi
private lemma continuous_areaForm_sub (v p : Plane) : Continuous (fun x ↦ areaForm v (x - p)) :=
  (areaForm v).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
private lemma continuous_unitRay {q : Plane} {U : Set Plane} (hU : ∀ x ∈ U, x ≠ q) :
    ContinuousOn (fun x ↦ unitRay x q) U :=
  ((continuous_id.dist continuous_const).continuousOn.inv₀ fun x hx ↦
    (dist_pos.mpr (hU x hx)).ne').smul (continuous_const.sub continuous_id).continuousOn
private lemma continuousOn_areaForm {f g : Plane → Plane} {U : Set Plane}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    ContinuousOn (fun x ↦ areaForm (f x) (g x)) U := by
  simp_rw [stdPlaneOrientation_areaForm_apply]
  have c (h : Plane → Plane) (hh : ContinuousOn h U) (i : Fin 2) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_continuousOn hh
  exact ((c f hf 0).mul (c g hg 1)).sub ((c f hf 1).mul (c g hg 0))
private lemma tendsto_areaForm_nhdsGT {u v : Plane} {f g : ℝ → Plane}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 u)) (hg : Tendsto g (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun t ↦ areaForm (f t) (g t)) (𝓝[>] 0) (𝓝 (areaForm u v)) := by
  simp_rw [stdPlaneOrientation_areaForm_apply]
  have p (m : Fin 2) {h : ℝ → Plane} {w : Plane} (hh : Tendsto h (𝓝[>] 0) (𝓝 w)) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) m).continuousAt.tendsto.comp hh
  exact ((p 0 hf).mul (p 1 hg)).sub ((p 1 hf).mul (p 0 hg))
private lemma tendsto_line_base (x n₀ : Plane) (σ : ℝ) :
    Tendsto (fun t : ℝ ↦ x + (σ * t) • n₀) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous (fun t : ℝ ↦ x + (σ * t) • n₀) :=
    continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
  convert (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  rw [mul_zero, zero_smul, add_zero]
private lemma tendsto_line_ray {x n₀ q : Plane} (σ : ℝ) (hxq : x ≠ q) :
    Tendsto (fun t : ℝ ↦ unitRay (x + (σ * t) • n₀) q) (𝓝[>] 0) (𝓝 (unitRay x q)) ∧
      Tendsto (fun t : ℝ ↦ dist (x + (σ * t) • n₀) q) (𝓝[>] 0) (𝓝 (dist x q)) :=
  have hγ := tendsto_line_base x n₀ σ
  ⟨((hγ.dist tendsto_const_nhds).inv₀ (dist_pos.mpr hxq).ne').smul
    (tendsto_const_nhds.sub hγ), hγ.dist tendsto_const_nhds⟩
private lemma continuousOn_supportHalfTanScale {U : Set Plane} {ρf Xf Yf : Plane → ℝ}
    (hρ : ContinuousOn ρf U) (hX : ContinuousOn Xf U) (hY : ContinuousOn Yf U)
    (hden : ∀ x ∈ U, 2 * ρf x + Yf x ≠ 0) :
    ContinuousOn (fun x ↦ supportHalfTanScale (ρf x) (Xf x) (Yf x)) U := by
  simp_rw [supportHalfTanScale_def]
  exact (hρ.mul (hX.add ((((continuousOn_const.mul hρ).mul hY).add (hX.pow 2)).add
    (hY.pow 2)).sqrt)).div ((continuousOn_const.mul hρ).add hY) hden
private lemma finRotate_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  have : NeZero n := ⟨by omega⟩; simpa [finRotate_apply] using TauCeti.add_one_ne_self (by omega) i
private lemma finRotate_twice_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  have : NeZero n := ⟨by omega⟩; simpa [finRotate_apply] using TauCeti.add_one_add_one_ne_self hn i
private lemma areaForm_unitRay_sub {x a b : Plane} (hxa : x ≠ a) (hxb : x ≠ b) :
    areaForm (unitRay x a) (b - a) = dist x b * areaForm (unitRay x a) (unitRay x b) := by
  rw [show b - a = dist x b • unitRay x b - dist x a • unitRay x a by
      rw [← sub_eq_dist_smul_unitRay hxb, ← sub_eq_dist_smul_unitRay hxa]; abel,
    map_sub, map_smul, map_smul, Orientation.areaForm_apply_self, smul_zero, sub_zero, smul_eq_mul]
private lemma areaForm_sub_self_unitRay {x a b : Plane} (hxa : x ≠ a) :
    areaForm (x - a) (b - a) = -dist x a * areaForm (unitRay x a) (b - a) := by
  rw [show x - a = (-dist x a) • unitRay x a by
    rw [← neg_sub, sub_eq_dist_smul_unitRay hxa, neg_smul], map_smul, LinearMap.smul_apply,
    smul_eq_mul]
private lemma div_areaForm_le_of_areaForm_nonneg {u₁ u₂ uⱼ : Plane} (hu₁ : ‖u₁‖ = 1)
    (hu₂ : ‖u₂‖ = 1) (huⱼ : ‖uⱼ‖ = 1) (hS₁ : 0 < areaForm u₂ u₁) (hSⱼ : 0 < areaForm u₂ uⱼ)
    (h₁ⱼ : 0 ≤ areaForm uⱼ u₁) :
    (1 + inner ℝ u₁ u₂) / areaForm u₂ u₁ ≤ (1 + inner ℝ uⱼ u₂) / areaForm u₂ uⱼ := by
  set C₁ := inner ℝ u₂ u₁; set S₁ := areaForm u₂ u₁; set Cⱼ := inner ℝ u₂ uⱼ
  set Sⱼ := areaForm u₂ uⱼ
  have hsq₁ : C₁ ^ 2 + S₁ ^ 2 = 1 := by
    simpa [hu₁, hu₂, C₁, S₁] using inner_sq_add_areaForm_sq u₂ u₁
  have hsqⱼ : Cⱼ ^ 2 + Sⱼ ^ 2 = 1 := by
    simpa [huⱼ, hu₂, Cⱼ, Sⱼ] using inner_sq_add_areaForm_sq u₂ uⱼ
  have hdiff : areaForm uⱼ u₁ = Cⱼ * S₁ - Sⱼ * C₁ := by
    rw [show u₁ = C₁ • u₂ + S₁ • perpVec u₂ by
        simpa [inner_perpVec_left, C₁, S₁] using (orthonormal_decomp hu₂ u₁).symm,
      show uⱼ = Cⱼ • u₂ + Sⱼ • perpVec u₂ by
        simpa [inner_perpVec_left, Cⱼ, Sⱼ] using (orthonormal_decomp hu₂ uⱼ).symm]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      Orientation.areaForm_apply_self, stdPlaneOrientation.areaForm_swap (perpVec u₂) u₂,
      areaForm_perpVec_unit hu₂, smul_eq_mul]; ring
  have hC_le : C₁ ≤ Cⱼ := by
    by_contra hlt; push Not at hlt; rcases le_or_gt 0 Cⱼ with hCj0 | hCj0
    · nlinarith [show S₁ < Sⱼ by nlinarith]
    · rcases le_or_gt 0 C₁ with hC10 | hC10
      · nlinarith [mul_neg_of_neg_of_pos hCj0 hS₁, mul_nonneg hC10 hSⱼ.le]
      · nlinarith [show Sⱼ < S₁ by nlinarith]
  have hid : ((1 + Cⱼ) * S₁) ^ 2 - ((1 + C₁) * Sⱼ) ^ 2 = 2 * (1 + C₁) * (1 + Cⱼ) * (Cⱼ - C₁) :=
    by linear_combination (1 + Cⱼ) ^ 2 * hsq₁ - (1 + C₁) ^ 2 * hsqⱼ
  rw [real_inner_comm u₂ u₁, real_inner_comm u₂ uⱼ, div_le_div_iff₀ hS₁ hSⱼ]
  nlinarith [sq_nonneg (C₁ + 1), sq_nonneg (Cⱼ + 1), mul_nonneg (by nlinarith : 0 ≤ 1 + C₁)
    (by nlinarith : 0 ≤ 1 + Cⱼ), mul_nonneg (by nlinarith : 0 ≤ 1 + C₁) hSⱼ.le,
    mul_nonneg (by nlinarith : 0 ≤ 1 + Cⱼ) hS₁.le]
private lemma supportHalfTanScale_eq_of_orthRadius_zero {ρ X Y s : ℝ} (hρ : 0 < ρ)
    (hY : 0 ≤ Y) (hs : 0 < s) (hq : (2 * ρ + Y) * s ^ 2 - 2 * ρ * X * s - ρ ^ 2 * Y = 0) :
    supportHalfTanScale ρ X Y = s := by
  have hden : 0 < 2 * ρ + Y := by linarith
  set D := 2 * ρ * Y + X ^ 2 + Y ^ 2; have hD : X ^ 2 ≤ D := by dsimp [D]; nlinarith
  have hsq_id : ((2 * ρ + Y) * s - ρ * X) ^ 2 - (ρ * √D) ^ 2 = 0 := by
    rw [mul_pow, Real.sq_sqrt (le_trans (sq_nonneg X) hD)]; linear_combination (2 * ρ + Y) * hq
  have hpos : 0 ≤ (2 * ρ + Y) * s - ρ * X := by
    by_contra hneg; push Not at hneg
    have hX_le := le_trans (le_abs_self X) ((Real.sqrt_sq_eq_abs X).symm ▸ Real.sqrt_le_sqrt hD)
    nlinarith [mul_pos hden hs, mul_nonneg hρ.le (Real.sqrt_nonneg D)]
  rw [supportHalfTanScale_def, div_eq_iff hden.ne']
  linarith [(sq_eq_sq₀ hpos (mul_nonneg hρ.le (Real.sqrt_nonneg D))).mp (sub_eq_zero.mp hsq_id)]
private lemma supportHalfTanScale_pos_of_area_pos {ρ X Y : ℝ} (hρ : 0 < ρ) (hY : 0 < Y) :
    0 < supportHalfTanScale ρ X Y := by
  rw [supportHalfTanScale_def]; refine div_pos (mul_pos hρ ?_) (by linarith)
  linarith [neg_abs_le X, Real.sqrt_sq_eq_abs X ▸ Real.sqrt_lt_sqrt (sq_nonneg X)
    (by nlinarith [sq_nonneg Y] : X ^ 2 < 2 * ρ * Y + X ^ 2 + Y ^ 2)]
private lemma supportHalfTanScale_zero_area {ρ X : ℝ} (hρ : 0 < ρ) :
    supportHalfTanScale ρ X 0 = if 0 ≤ X then X else 0 := by
  simp only [supportHalfTanScale_def, mul_zero, zero_pow two_ne_zero, add_zero, zero_add,
    Real.sqrt_sq_eq_abs]
  split_ifs with hX
  · rw [abs_of_nonneg hX]; field_simp [hρ.ne']; ring
  · rw [abs_of_neg (lt_of_not_ge hX), add_neg_cancel, mul_zero, zero_div]
private lemma supportHalfTanScale_monotone_shift_root {K₀ L₁ L₂ zₓ z_y : ℝ}
    (hK₀ : 0 < K₀) (hL₁ : 0 < L₁) (hL₁₂ : L₁ < L₂) (hzy : 0 < z_y) :
    L₁ + supportHalfTanScale (L₁ * K₀) (zₓ - L₁) z_y <
      L₂ + supportHalfTanScale (L₂ * K₀) (zₓ - L₂) z_y := by
  have hchar (L : ℝ) (hL : 0 < L) : z_y * supportHalfTanScale (L * K₀) (zₓ - L) z_y = K₀ * L *
      (√((zₓ - (L + supportHalfTanScale (L * K₀) (zₓ - L) z_y)) ^ 2 + z_y ^ 2) +
        (zₓ - (L + supportHalfTanScale (L * K₀) (zₓ - L) z_y))) := by
    set ρ := L * K₀; set X := zₓ - L; set s := supportHalfTanScale ρ X z_y
    set D := 2 * ρ * z_y + X ^ 2 + z_y ^ 2; have hρ := mul_pos hL hK₀
    have hden : 0 < 2 * ρ + z_y := by linarith
    have hs := supportHalfTanScale_pos_of_area_pos (X := X) hρ hzy
    have hsq1 : ((2 * ρ + z_y) * s - ρ * X) ^ 2 - ρ ^ 2 * D = 0 := by
      rw [show (2 * ρ + z_y) * s - ρ * X = ρ * √D by
        rw [show s = supportHalfTanScale ρ X z_y from rfl, supportHalfTanScale_def,
          mul_div_cancel₀ _ hden.ne']; ring, mul_pow, Real.sq_sqrt (by positivity), sub_self]
    have hid : (2 * ρ + z_y) * ((z_y * s - ρ * (zₓ - (L + s))) ^ 2 - ρ ^ 2 * ((zₓ - (L + s)) ^ 2
        + z_y ^ 2)) = z_y * (((2 * ρ + z_y) * s - ρ * X) ^ 2 - ρ ^ 2 * D) := by dsimp [D, X]; ring
    rw [hsq1, mul_zero, mul_eq_zero] at hid
    have hsq2 : (z_y * s - ρ * (zₓ - (L + s))) ^ 2 =
        (ρ * √((zₓ - (L + s)) ^ 2 + z_y ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith [hid.resolve_left hden.ne']
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with h | h
    · dsimp [ρ] at h ⊢; linarith
    · have hlt := Real.sqrt_sq_eq_abs (zₓ - (L + s)) ▸ Real.sqrt_lt_sqrt (sq_nonneg _)
        (by nlinarith : (zₓ - (L + s)) ^ 2 < (zₓ - (L + s)) ^ 2 + z_y ^ 2)
      exfalso; nlinarith [mul_pos hzy hs, mul_pos hρ (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _)
        hlt))]
  set S₁ := supportHalfTanScale (L₁ * K₀) (zₓ - L₁) z_y
  set S₂ := supportHalfTanScale (L₂ * K₀) (zₓ - L₂) z_y
  have heq₁ := hchar L₁ hL₁; have heq₂ := hchar L₂ (lt_trans hL₁ hL₁₂)
  by_contra hle; push Not at hle; set a := (L₁ + S₁) - zₓ; set b := (L₂ + S₂) - zₓ
  set s₁ := √(a ^ 2 + z_y ^ 2); set s₂ := √(b ^ 2 + z_y ^ 2)
  rw [show zₓ - (L₁ + S₁) = -a by dsimp [a]; ring, neg_sq] at heq₁
  rw [show zₓ - (L₂ + S₂) = -b by dsimp [b]; ring, neg_sq] at heq₂
  have hlt (t : ℝ) : t < √(t ^ 2 + z_y ^ 2) := lt_of_le_of_lt (le_abs_self t)
    (Real.sqrt_sq_eq_abs t ▸ Real.sqrt_lt_sqrt (sq_nonneg t) (by nlinarith))
  have hψ_le : s₁ - a ≤ s₂ - b := by
    rcases le_or_gt (a + b) 0 with hab | hab
    · exact sub_le_sub (Real.sqrt_le_sqrt (by nlinarith)) (by dsimp [a, b]; linarith)
    · have ha := hlt a; have hb := hlt b; have hdiff : (s₁ - s₂) * (s₁ + s₂) = (a - b) * (a + b)
        := by linear_combination Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + z_y ^ 2) -
          Real.sq_sqrt (by positivity : 0 ≤ b ^ 2 + z_y ^ 2)
      nlinarith [mul_nonneg (sub_nonneg.mpr (by dsimp [a, b]; linarith : b ≤ a))
        (by linarith : 0 ≤ s₁ + s₂ - (a + b))]
  have hA := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hL₁₂ hK₀) (sub_pos.mpr (hlt a))
  have hB := mul_le_mul_of_nonneg_left hψ_le (mul_pos hK₀ (lt_trans hL₁ hL₁₂)).le
  nlinarith [mul_lt_mul_of_pos_left (by linarith : S₂ < S₁) hzy]
private lemma fin_eq_on_isPreconnected {n : ℕ} {f : Plane → Fin n} {W : Fin n → Set Plane}
    {U : Set Plane} (hW : ∀ k, IsOpen (W k)) (hdisj : ∀ ⦃j k⦄, j ≠ k → Disjoint (W j) (W k))
    (hcov : ∀ z ∈ U, z ∈ W (f z)) (hU : IsPreconnected U) {x y : Plane}
    (hx : x ∈ U) (hy : y ∈ U) : f x = f y := by
  set k := f x; have hU_sub := hU.subset_left_of_subset_union (u := W k)
    (v := ⋃ j ∈ (Finset.univ : Finset (Fin n)).erase k, W j) (hW k)
    (isOpen_biUnion fun j _ ↦ hW j) (disjoint_left.mpr fun z hzk hzj ↦ by
      rcases mem_iUnion₂.mp hzj with ⟨j, hj, hzj'⟩
      exact (hdisj (Finset.mem_erase.mp hj).1).le_bot ⟨hzj', hzk⟩)
    (fun z hz ↦ if hzk : f z = k then Or.inl (hzk ▸ hcov z hz) else
      Or.inr (mem_iUnion₂.mpr ⟨f z, Finset.mem_erase.mpr ⟨hzk, Finset.mem_univ _⟩, hcov z hz⟩))
    ⟨x, hx, hcov x hx⟩
  by_contra hne; exact (hdisj (Ne.symm hne)).le_bot ⟨hcov y hy, hU_sub hy⟩

/-! ### Open Right-Vertex Wedges, Continuity, and Vertex Constancy -/
section Regularity
variable {n : ℕ}
/-- Every exterior wedge `rightVertexWedge Q k` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_rightVertexWedge (Q : Polygon Plane n) (k : Fin n) :
    IsOpen (rightVertexWedge Q k) := by
  rw [rightVertexWedge_def]
  exact (isOpen_lt (continuous_areaForm_sub _ _) continuous_const).inter
    (isOpen_lt continuous_const (continuous_areaForm_sub _ _))
/-- The open wedges `rightVertexWedge Q k` cover `{x | IsOneStepNonsingular (Q.hull ℝ) x}`. -/
theorem iUnion_rightVertexWedge_eq_oneStepNonsingular {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    (⋃ k : Fin n, rightVertexWedge Q k) = {x | IsOneStepNonsingular (Q.hull ℝ) x} := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_rightVertexWedge_iff_rightVertex_eq hQ]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨rightVertex Q x, hx, rfl⟩⟩
/-- The one-step non-singular locus `{x | IsOneStepNonsingular (Q.hull ℝ) x}` is open. -/
theorem isOpen_oneStepNonsingular {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    IsOpen {x | IsOneStepNonsingular (Q.hull ℝ) x} :=
  iUnion_rightVertexWedge_eq_oneStepNonsingular hQ ▸ isOpen_iUnion (isOpen_rightVertexWedge Q)
private lemma rightVertexWedge_props [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {k : Fin n} {x : Plane}
    (hx : x ∈ rightVertexWedge Q k) : IsOneStepNonsingular (Q.hull ℝ) x ∧ rightVertex Q x = k ∧
      rightTouchPoint (Q.hull ℝ) x = Q k ∧
      ∀ j : Fin n, j ≠ k → 0 < areaForm (unitRay x (Q k)) (unitRay x (Q j)) := by
  obtain ⟨hx_ns, hk⟩ := (mem_rightVertexWedge_iff_rightVertex_eq hQ).mp hx
  refine ⟨hx_ns, hk, (apply_rightVertex_eq_rightTouchPoint hQ hx_ns).symm.trans (congrArg Q hk),
    fun j hjk ↦ ?_⟩
  have hxo := hx_ns.notMem; have hxk : x ≠ Q k := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ k)
  have hxj : x ≠ Q j := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ j)
  have hr := isRightSupportLineThrough_iff.mp
    (rightSupportLine_spec Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hxo)
  have hkℓ : Q k ∈ rightSupportLine (Q.hull ℝ) x :=
    hk ▸ apply_rightVertex_mem_rightSupportLine hQ hxo
  have hnn : 0 ≤ areaForm (unitRay x (Q k)) (Q j - Q k) := by
    have hrj := hr.2.2.2 (Q k) ⟨Q.apply_mem_hull ℝ k, hkℓ⟩ (Q j) (Q.apply_mem_hull ℝ j)
    rw [areaForm_sub_self_unitRay hxk] at hrj
    exact nonneg_of_mul_nonpos_right hrj (neg_lt_zero.mpr (dist_pos.mpr hxk))
  have hne0 : areaForm (unitRay x (Q k)) (Q j - Q k) ≠ 0 := fun h0 ↦ by
    have hsm := smul_of_areaForm_eq_zero (fun h ↦ by
      have := norm_unitRay hxk; rw [h, norm_zero] at this; norm_num at this) h0
    have hjℓ : Q j ∈ rightSupportLine (Q.hull ℝ) x := vsub_vadd (Q j) (Q k) ▸
      AffineSubspace.vadd_mem_of_mem_direction (by
        rw [vsub_eq_sub, hsm, unitRay, smul_smul]; exact (rightSupportLine (Q.hull ℝ)
          x).direction.smul_mem _ (AffineSubspace.vsub_mem_direction hkℓ hr.2.1)) hkℓ
    exact hjk (((mem_rightSupportLine_iff_eq_rightVertex hQ hx_ns).mp hjℓ).trans hk)
  have hpos_kj := hnn.lt_of_ne' hne0; rw [areaForm_unitRay_sub hxk hxj] at hpos_kj
  exact pos_of_mul_pos_right hpos_kj (dist_pos.mpr hxj).le
/-- On `rightVertexWedge Q k`, `auxRadius (Q.hull ℝ) x` equals the finite `Finset.inf'` of the
half-angle cotangent vertex candidates over `j ∈ Finset.univ.erase k`. -/
theorem auxRadius_eq_inf'_rightVertexWedge [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {k : Fin n} {x : Plane}
    (hx : x ∈ rightVertexWedge Q k) : auxRadius (Q.hull ℝ) x = (Finset.univ.erase k).inf'
      ⟨leftVertex Q x, Finset.mem_erase.mpr
        ⟨(((mem_rightVertexWedge_iff_rightVertex_eq hQ).mp hx).2 ▸ leftVertex_ne_rightVertex hQ
          ((mem_rightVertexWedge_iff_rightVertex_eq hQ).mp hx).1.notMem), Finset.mem_univ _⟩⟩
      (fun j ↦ dist x (Q k) *
        (1 + inner ℝ ((dist x (Q j))⁻¹ • (Q j - x)) ((dist x (Q k))⁻¹ • (Q k - x))) /
        areaForm ((dist x (Q k))⁻¹ • (Q k - x)) ((dist x (Q j))⁻¹ • (Q j - x))) := by
  obtain ⟨hx_ns, hk, hp, harea_pos⟩ := rightVertexWedge_props hQ hx
  let l := leftVertex Q x; have hxo := hx_ns.notMem
  have hlk : l ≠ k := hk ▸ leftVertex_ne_rightVertex hQ hxo
  have hrad : auxRadius (Q.hull ℝ) x = dist x (Q k) * (1 + inner ℝ (unitRay x (Q l))
      (unitRay x (Q k))) / areaForm (unitRay x (Q k)) (unitRay x (Q l)) := by
    have h := auxRadius_eq Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hxo
      (apply_leftVertex_mem_inter hQ hxo)
    rw [hp] at h; exact h
  change auxRadius (Q.hull ℝ) x = (Finset.univ.erase k).inf' _ (fun j ↦ dist x (Q k) *
    (1 + inner ℝ (unitRay x (Q j)) (unitRay x (Q k))) /
      areaForm (unitRay x (Q k)) (unitRay x (Q j)))
  refine le_antisymm (Finset.le_inf' _ _ fun j hj ↦ ?_)
    (le_trans (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ _⟩)) hrad.ge)
  have hjk := (Finset.mem_erase.mp hj).1
  have hxk : x ≠ Q k := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ k)
  have hxl : x ≠ Q l := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ l)
  have hxj : x ≠ Q j := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ j)
  have hl_sup := (isLeftSupportLineThrough_iff.mp (leftSupportLine_spec Q.isCompact_hull
    (Q.convex_hull ℝ) (hull_nonempty hQ) hxo)).2.2.2 (Q l) (apply_leftVertex_mem_inter hQ hxo)
    (Q j) (Q.apply_mem_hull ℝ j)
  have hj_area : 0 ≤ areaForm (unitRay x (Q j)) (unitRay x (Q l)) := by
    rw [areaForm_sub_self_unitRay hxl, areaForm_unitRay_sub hxl hxj,
      stdPlaneOrientation.areaForm_swap (unitRay x (Q l))] at hl_sup
    nlinarith [mul_pos (dist_pos.mpr hxl) (dist_pos.mpr hxj)]
  rw [hrad]; simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left
    (div_areaForm_le_of_areaForm_nonneg (norm_unitRay hxl) (norm_unitRay hxk) (norm_unitRay hxj)
      (harea_pos l hlk) (harea_pos j hjk) hj_area) dist_nonneg
private lemma continuousOn_auxRadius_rightVertexWedge [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (k : Fin n) :
    ContinuousOn (auxRadius (Q.hull ℝ)) (rightVertexWedge Q k) := by
  refine (ContinuousOn.finset_inf'_apply ⟨finRotate n k, Finset.mem_erase.mpr
    ⟨finRotate_ne_self hQ.three_le k, Finset.mem_univ _⟩⟩ fun j hj ↦ ?_).congr
    fun x hx ↦ auxRadius_eq_inf'_rightVertexWedge hQ hx
  have hu (m : Fin n) := continuous_unitRay fun x (hx : x ∈ rightVertexWedge Q k) h ↦
    ((mem_rightVertexWedge_iff_rightVertex_eq hQ).mp hx).1.notMem (h ▸ Q.apply_mem_hull ℝ m)
  exact ((continuous_id.dist continuous_const).continuousOn.mul
    (continuousOn_const.add ((hu j).inner (hu k)))).div (continuousOn_areaForm (hu k) (hu j))
    fun x hx ↦ ((rightVertexWedge_props hQ hx).2.2.2 j (Finset.mem_erase.mp hj).1).ne'
/-- `auxRadius (Q.hull ℝ)` is continuous on `{x | IsOneStepNonsingular (Q.hull ℝ) x}`. -/
theorem continuousOn_auxRadius_oneStepNonsingular {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    ContinuousOn (auxRadius (Q.hull ℝ)) {x | IsOneStepNonsingular (Q.hull ℝ) x} := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  rw [← iUnion_rightVertexWedge_eq_oneStepNonsingular hQ,
    (isOpen_iUnion (isOpen_rightVertexWedge Q)).continuousOn_iff]
  exact fun _ ⟨_, ⟨k, rfl⟩, hxk⟩ ↦ (isOpen_rightVertexWedge Q k).continuousOn_iff.mp
    (continuousOn_auxRadius_rightVertexWedge hQ k) hxk
private lemma rightVertexWedge_hull_area_nonneg [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {k : Fin n} {x : Plane}
    (hx : x ∈ rightVertexWedge Q k) {z : Plane} (hzK : z ∈ Q.hull ℝ) :
    0 ≤ areaForm (unitRay x (Q k)) (z - Q k) := by
  obtain ⟨hx_ns, hk, -, -⟩ := rightVertexWedge_props hQ hx
  have hxo := hx_ns.notMem; have hxk : x ≠ Q k := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ k)
  have hr' := (isRightSupportLineThrough_iff.mp (rightSupportLine_spec Q.isCompact_hull
    (Q.convex_hull ℝ) (hull_nonempty hQ) hxo)).2.2.2 (Q k) ⟨Q.apply_mem_hull ℝ k,
    hk ▸ apply_rightVertex_mem_rightSupportLine hQ hxo⟩ z hzK
  rw [areaForm_sub_self_unitRay hxk] at hr'
  exact nonneg_of_mul_nonpos_right hr' (neg_lt_zero.mpr (dist_pos.mpr hxk))
private lemma sSup_signedScale_eq_sup'_rightVertexWedge [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {k : Fin n} {x : Plane}
    (hx : x ∈ rightVertexWedge Q k) :
    sSup ((fun z ↦ supportHalfTanScale (auxRadius (Q.hull ℝ) x)
        (inner ℝ ((dist x (rightTouchPoint (Q.hull ℝ) x))⁻¹ •
          (rightTouchPoint (Q.hull ℝ) x - x)) (z - rightTouchPoint (Q.hull ℝ) x))
        (areaForm ((dist x (rightTouchPoint (Q.hull ℝ) x))⁻¹ •
          (rightTouchPoint (Q.hull ℝ) x - x)) (z - rightTouchPoint (Q.hull ℝ) x))) ''
        Q.hull ℝ) = (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun m ↦
      supportHalfTanScale (auxRadius (Q.hull ℝ) x) (inner ℝ (unitRay x (Q k)) (Q m - Q k))
        (areaForm (unitRay x (Q k)) (Q m - Q k))) := by
  obtain ⟨hx_ns, -, hp, harea_pos⟩ := rightVertexWedge_props hQ hx
  have hxo := hx_ns.notMem; have hxk : x ≠ Q k := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ k)
  set u₂ := unitRay x (Q k); set ρ := auxRadius (Q.hull ℝ) x; have hu₂ := norm_unitRay hxk
  have hρ := auxRadius_pos Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hxo
    (not_collinear_insert_of_interior_nonempty (interior_hull_nonempty hQ) x)
  let g : Plane → ℝ :=
    fun z ↦ supportHalfTanScale ρ (inner ℝ u₂ (z - Q k)) (areaForm u₂ (z - Q k))
  rw [hp]; change sSup (g '' Q.hull ℝ) = Finset.univ.sup' Finset.univ_nonempty (g ∘ Q)
  have hbdd : BddAbove (g '' Q.hull ℝ) := (Q.isCompact_hull.image_of_continuousOn
    (continuousOn_supportHalfTanScale continuousOn_const
      (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn
      (continuous_areaForm_sub u₂ (Q k)).continuousOn fun z hzK ↦ (by
        linarith [rightVertexWedge_hull_area_nonneg hQ hx hzK] :
          2 * ρ + areaForm u₂ (z - Q k) ≠ 0))).bddAbove
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun m _ ↦ le_csSup hbdd ⟨Q m, Q.apply_mem_hull ℝ m,
    rfl⟩); set S₀ := sSup (g '' Q.hull ℝ)
  have hS₀_pos : 0 < S₀ := by
    have hne : x ≠ Q (finRotate n k) := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ _)
    have hm_area : 0 < areaForm u₂ (Q (finRotate n k) - Q k) := by
      rw [areaForm_unitRay_sub hxk hne]
      exact mul_pos (dist_pos.mpr hne) (harea_pos _ (finRotate_ne_self hQ.three_le k))
    exact lt_of_lt_of_le (supportHalfTanScale_pos_of_area_pos hρ hm_area)
      (le_csSup hbdd ⟨Q (finRotate n k), Q.apply_mem_hull ℝ _, rfl⟩)
  have hs_eq : dist (Q k) (outerLengthBilliard (Q.hull ℝ) x) = S₀ := by
    rw [show outerLengthBilliard (Q.hull ℝ) x = Q k + S₀ • u₂ by
        rw [outerLengthBilliard_def]; dsimp only; rw [hp]; rfl,
      dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, hu₂, mul_one,
      Real.norm_of_nonneg hS₀_pos.le]
  obtain ⟨hfr, ⟨q₀, hq₀K, hq₀ℓ⟩, v, hv_dir, hv_ne, hv_sup⟩ := isSupportLine_iff.mp
    (isCommonSupportLine_iff.mp (isCommonSupportLine_thirdSupportLine Q.isCompact_hull
      (Q.convex_hull ℝ) (hull_nonempty hQ) hx_ns)).1
  let φ : Plane →ᵃ[ℝ] ℝ := AffineMap.mk' (fun z ↦ areaForm v (z - q₀)) (areaForm v) q₀
    fun _ ↦ by simp [vsub_eq_sub]
  obtain ⟨m, hm0⟩ := exists_vertex_eq_zero_of_affine_nonneg (Q := Q) φ (fun m ↦ hv_sup q₀ hq₀ℓ
    (Q m) (Q.apply_mem_hull ℝ m)) hq₀K (by simp [φ])
  have hm_mem : Q m ∈ thirdSupportLine (Q.hull ℝ) x := by
    have hsp := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem v _).mpr hv_dir)
      ((finrank_span_singleton hv_ne).trans hfr.symm)
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction (show Q m -ᵥ q₀ ∈
      (thirdSupportLine (Q.hull ℝ) x).direction by
        rw [vsub_eq_sub, smul_of_areaForm_eq_zero hv_ne hm0]
        exact Submodule.smul_mem _ _ (hsp ▸ Submodule.mem_span_singleton_self v)) hq₀ℓ
  set c := circleCenter (Q.hull ℝ) x; set t₀ := c + (2 * ρ ^ 2 * S₀ / (ρ ^ 2 + S₀ ^ 2)) • u₂ +
    ((ρ ^ 2 - S₀ ^ 2) / (ρ ^ 2 + S₀ ^ 2)) • (Q k - c)
  rw [show thirdSupportLine (Q.hull ℝ) x = (auxCircle (Q.hull ℝ) x).orthRadius t₀ by
      rw [thirdSupportLine_def]; dsimp only; rw [hp, hs_eq]; rfl,
    Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub, auxCircle_center] at hm_mem
  have hpc : Q k - c = ρ • perpVec u₂ := by
    dsimp [c]; rw [circleCenter_def]; dsimp only; rw [hp]
    change Q k - (Q k - ρ • perpVec u₂) = ρ • perpVec u₂; abel
  set X := inner ℝ u₂ (Q m - Q k); set Y := areaForm u₂ (Q m - Q k)
  have hqp : Q m - Q k = X • u₂ + Y • perpVec u₂ := by
    simpa [inner_perpVec_left, eq_comm, X, Y] using orthonormal_decomp hu₂ (Q m - Q k)
  have htc : t₀ - c = (2 * ρ ^ 2 * S₀ / (ρ ^ 2 + S₀ ^ 2)) • u₂ +
      (ρ * ((ρ ^ 2 - S₀ ^ 2) / (ρ ^ 2 + S₀ ^ 2))) • perpVec u₂ := by
    dsimp [t₀]; rw [hpc, smul_smul, mul_comm _ ρ]; abel
  have hmt : Q m - t₀ = (X - 2 * ρ ^ 2 * S₀ / (ρ ^ 2 + S₀ ^ 2)) • u₂ +
      (Y + ρ - ρ * ((ρ ^ 2 - S₀ ^ 2) / (ρ ^ 2 + S₀ ^ 2))) • perpVec u₂ := by
    rw [show Q m - t₀ = (Q m - Q k) + (Q k - c) - (t₀ - c) by abel, hqp, hpc, htc]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hden_pos : 0 < ρ ^ 2 + S₀ ^ 2 := by positivity
  rw [hmt, htc, inner_linComb_perp hu₂] at hm_mem
  have hid : (X - 2 * ρ ^ 2 * S₀ / (ρ ^ 2 + S₀ ^ 2)) * (2 * ρ ^ 2 * S₀ / (ρ ^ 2 + S₀ ^ 2)) +
      (Y + ρ - ρ * ((ρ ^ 2 - S₀ ^ 2) / (ρ ^ 2 + S₀ ^ 2))) *
      (ρ * ((ρ ^ 2 - S₀ ^ 2) / (ρ ^ 2 + S₀ ^ 2))) = -(ρ / (ρ ^ 2 + S₀ ^ 2)) *
      ((2 * ρ + Y) * S₀ ^ 2 - 2 * ρ * X * S₀ - ρ ^ 2 * Y) := by field_simp [hden_pos.ne']; ring
  rw [hid, mul_eq_zero] at hm_mem; exact (supportHalfTanScale_eq_of_orthRadius_zero hρ
    (rightVertexWedge_hull_area_nonneg hQ hx (Q.apply_mem_hull ℝ m)) hS₀_pos
    (hm_mem.resolve_left (neg_ne_zero.mpr (div_pos hρ hden_pos).ne'))) ▸
      Finset.le_sup' (fun j ↦ g (Q j)) (Finset.mem_univ m)
private lemma continuousOn_outerLengthBilliard_rightVertexWedge [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) (k : Fin n) :
    ContinuousOn (outerLengthBilliard (Q.hull ℝ)) (rightVertexWedge Q k) := by
  have huk := continuous_unitRay fun x (hx : x ∈ rightVertexWedge Q k) h ↦
    ((mem_rightVertexWedge_iff_rightVertex_eq hQ).mp hx).1.notMem (h ▸ Q.apply_mem_hull ℝ k)
  have hterm : ∀ m ∈ (Finset.univ : Finset (Fin n)), ContinuousOn (fun x ↦
      supportHalfTanScale (auxRadius (Q.hull ℝ) x) (inner ℝ (unitRay x (Q k)) (Q m - Q k))
        (areaForm (unitRay x (Q k)) (Q m - Q k))) (rightVertexWedge Q k) := fun m _ ↦
    continuousOn_supportHalfTanScale (continuousOn_auxRadius_rightVertexWedge hQ k)
      (ContinuousOn.inner (𝕜 := ℝ) huk continuousOn_const)
      (continuousOn_areaForm huk continuousOn_const) fun x hx ↦ by
        have hxo := ((mem_rightVertexWedge_iff_rightVertex_eq hQ).mp hx).1.notMem
        have hρ := auxRadius_pos Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ) hxo
          (not_collinear_insert_of_interior_nonempty (interior_hull_nonempty hQ) x)
        linarith [rightVertexWedge_hull_area_nonneg hQ hx (Q.apply_mem_hull ℝ m)]
  refine ((continuousOn_const (c := Q k)).add
    ((ContinuousOn.finset_sup'_apply Finset.univ_nonempty hterm).smul huk)).congr fun x hx ↦ ?_
  rw [outerLengthBilliard_def]; dsimp only
  rw [sSup_signedScale_eq_sup'_rightVertexWedge hQ hx, (rightVertexWedge_props hQ hx).2.2.1]; rfl
/-- `outerLengthBilliard (Q.hull ℝ)` is continuous on
`{x | IsOneStepNonsingular (Q.hull ℝ) x}`. -/
theorem continuousOn_outerLengthBilliard {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    ContinuousOn (outerLengthBilliard (Q.hull ℝ)) {x | IsOneStepNonsingular (Q.hull ℝ) x} := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ
  rw [← iUnion_rightVertexWedge_eq_oneStepNonsingular hQ,
    (isOpen_iUnion (isOpen_rightVertexWedge Q)).continuousOn_iff]
  exact fun _ ⟨_, ⟨k, rfl⟩, hxk⟩ ↦ (isOpen_rightVertexWedge Q k).continuousOn_iff.mp
    (continuousOn_outerLengthBilliard_rightVertexWedge hQ k) hxk
/-- `outerLengthBilliard (Q.hull ℝ)` is continuous on `nonsingularDomain (Q.hull ℝ)`. -/
theorem continuousOn_outerLengthBilliard_nonsingularDomain {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    ContinuousOn (outerLengthBilliard (Q.hull ℝ)) (nonsingularDomain (Q.hull ℝ)) :=
  (continuousOn_outerLengthBilliard hQ).mono fun _ hx ↦ (mem_nonsingularDomain_iff.mp hx) 0
/-- On any preconnected subset of `{x | IsOneStepNonsingular (Q.hull ℝ) x}`, `rightVertex Q` is
constant. -/
theorem rightVertex_eq_on_isPreconnected [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {U : Set Plane}
    (hU_sub : U ⊆ {x | IsOneStepNonsingular (Q.hull ℝ) x}) (hU : IsPreconnected U)
    {x y : Plane} (hx : x ∈ U) (hy : y ∈ U) : rightVertex Q x = rightVertex Q y :=
  fin_eq_on_isPreconnected (isOpen_rightVertexWedge Q)
    (fun _ _ hne ↦ disjoint_left.mpr fun _ a b ↦
      hne (((mem_rightVertexWedge_iff_rightVertex_eq hQ).mp a).2.symm.trans
        ((mem_rightVertexWedge_iff_rightVertex_eq hQ).mp b).2))
    (fun _ hz ↦ (mem_rightVertexWedge_iff_rightVertex_eq hQ).mpr ⟨hU_sub hz, rfl⟩) hU hx hy
/-- On any preconnected subset `U` where both `x` and `outerLengthBilliard (Q.hull ℝ) x` are
one-step non-singular, `x ↦ rightVertex Q (outerLengthBilliard (Q.hull ℝ) x)` is constant. -/
theorem rightVertex_outerLengthBilliard_eq_on_isPreconnected [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {U : Set Plane}
    (hU_sub : U ⊆ {x | IsOneStepNonsingular (Q.hull ℝ) x ∧
      IsOneStepNonsingular (Q.hull ℝ) (outerLengthBilliard (Q.hull ℝ) x)})
    (hU : IsPreconnected U) {x y : Plane} (hx : x ∈ U) (hy : y ∈ U) :
    rightVertex Q (outerLengthBilliard (Q.hull ℝ) x) =
      rightVertex Q (outerLengthBilliard (Q.hull ℝ) y) :=
  rightVertex_eq_on_isPreconnected hQ (by rintro _ ⟨z, hz, rfl⟩; exact (hU_sub hz).2)
    (hU.image _ ((continuousOn_outerLengthBilliard hQ).mono fun z hz ↦ (hU_sub hz).1))
    ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
/-- On any preconnected subset of `(Q.hull ℝ)ᶜ \ allSideExtensions Q`, `leftVertex Q` is
constant. -/
theorem leftVertex_eq_on_isPreconnected [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {U : Set Plane}
    (hU_sub : U ⊆ (Q.hull ℝ)ᶜ \ allSideExtensions Q) (hU : IsPreconnected U)
    {x y : Plane} (hx : x ∈ U) (hy : y ∈ U) : leftVertex Q x = leftVertex Q y := by
  refine fin_eq_on_isPreconnected (fun k ↦ (isOpen_lt continuous_const (continuous_areaForm_sub _
      _)).inter (isOpen_lt (continuous_areaForm_sub _ _) continuous_const))
    (fun _ _ hne ↦ (disjoint_leftVertexWedge hQ hne).mono
      (fun _ hz ↦ mem_leftVertexWedge_iff.mpr ⟨hz.1.le, hz.2⟩)
      (fun _ hz ↦ mem_leftVertexWedge_iff.mpr ⟨hz.1.le, hz.2⟩)) (fun z hz ↦ ?_) hU hx hy
  obtain ⟨hzo, hz_ext⟩ := hU_sub hz
  have hlw := mem_leftVertexWedge_iff.mp
    ((mem_leftVertexWedge_iff_leftVertex_eq hQ).mpr ⟨hzo, rfl⟩)
  refine ⟨hlw.1.lt_of_ne' fun ha0 ↦ ?_, hlw.2⟩; set k := leftVertex Q z
  let j := (finRotate n).symm k; have hj : finRotate n j = k := Equiv.apply_symm_apply _ k
  have hne_kj : Q k - Q j ≠ 0 :=
    sub_ne_zero.mpr (hj ▸ (hQ.isWeaklyPosConvex.hasNondegenerateEdges j).symm)
  set c := inner ℝ (Q k - Q j) (z - Q k) / ‖Q k - Q j‖ ^ 2
  have hz_eq : z - Q k = c • (Q k - Q j) := smul_of_areaForm_eq_zero hne_kj ha0
  have hc_pos : 0 < c := by
    have hlt := hlw.2; rw [hz_eq, map_smul, smul_eq_mul, stdPlaneOrientation.areaForm_swap] at hlt
    nlinarith [areaForm_prev_next_pos hQ k]
  have h1 : 0 < 1 + c := by linarith
  have hzj : z - Q j = (1 + c) • (Q k - Q j) := by
    rw [show z - Q j = (z - Q k) + (Q k - Q j) by abel, hz_eq]; module
  refine hz_ext (mem_allSideExtensions_iff.mpr ⟨j, Or.inr (mem_counterclockwiseSideRay_iff.mpr
    (hj ▸ ⟨⟨1 / (1 + c), ⟨div_nonneg zero_le_one h1.le, (div_le_one h1).mpr (by linarith)⟩, by
      rw [AffineMap.lineMap_apply_module', hzj]; ext m
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [h1.ne']; ring⟩, fun h ↦ hne_kj (sub_eq_zero.mpr h),
      fun h ↦ hne_kj ((smul_eq_zero.mp (by rw [← hz_eq, ← h, sub_self])).resolve_left
        hc_pos.ne')⟩))⟩)
/-- On any preconnected subset of `nonsingularDomain (Q.hull ℝ) \ allSideExtensions Q`, all three
visible support vertices `(leftVertex Q x, rightVertex Q x, rightVertex Q (T x))` are constant. -/
theorem supportVertices_eq_on_isPreconnected [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {U : Set Plane}
    (hU_sub : U ⊆ nonsingularDomain (Q.hull ℝ) \ allSideExtensions Q)
    (hU : IsPreconnected U) {x y : Plane} (hx : x ∈ U) (hy : y ∈ U) :
    leftVertex Q x = leftVertex Q y ∧ rightVertex Q x = rightVertex Q y ∧
      rightVertex Q (outerLengthBilliard (Q.hull ℝ) x) =
        rightVertex Q (outerLengthBilliard (Q.hull ℝ) y) :=
  ⟨leftVertex_eq_on_isPreconnected hQ
    (fun _ hz ↦ ⟨((mem_nonsingularDomain_iff.mp (hU_sub hz).1) 0).notMem, (hU_sub hz).2⟩) hU hx
    hy, rightVertex_eq_on_isPreconnected hQ (fun _ hz ↦ (mem_nonsingularDomain_iff.mp (hU_sub
    hz).1) 0) hU hx hy, rightVertex_outerLengthBilliard_eq_on_isPreconnected hQ (fun _ hz ↦
    ⟨(mem_nonsingularDomain_iff.mp (hU_sub hz).1) 0, (mem_nonsingularDomain_iff.mp (hU_sub
    hz).1) 1⟩) hU hx hy⟩
private lemma erase_insert_filter_eq {n : ℕ} (k j₀ : Fin n) (hne : j₀ ≠ k) :
    Finset.univ.erase k = insert j₀ (Finset.univ.filter fun j : Fin n ↦ j ≠ k ∧ j ≠ j₀) := by
  ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
    Finset.mem_filter, true_and]
  exact ⟨fun hj ↦ if h : j = j₀ then Or.inl h else Or.inr ⟨hj, h⟩,
    fun hj ↦ hj.elim (· ▸ hne) And.left⟩
private lemma tendsto_cw_wedge_side {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x y₀ e n₀ : Plane} (hxo : x ∉ Q.hull ℝ)
    (he : ‖e‖ = 1) (hy₀ : Tendsto (outerLengthBilliard (Q.hull ℝ))
      (𝓝[{z | IsOneStepNonsingular (Q.hull ℝ) z}] x) (𝓝 y₀))
    {J : Finset (Fin n)} (hJ : J.Nonempty) (hJ_area : ∀ j ∈ J, 0 ≤ areaForm e (Q j - x))
    (hJ_u : ∀ j ∈ J, 0 < areaForm e (unitRay x (Q j)))
    {K₀ : ℝ} (hK₀_eq : K₀ = J.inf' hJ
      (fun j ↦ (1 + inner ℝ (unitRay x (Q j)) e) / areaForm e (unitRay x (Q j))))
    (hK₀_pos : 0 < K₀) (σ : ℝ) (k j₀ : Fin n) {L₁ L₂ : ℝ} (L : ℝ) (hL₁₂ : L₁ < L₂) (hL : 0 < L)
    (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + (σ * t) • n₀ ∈ rightVertexWedge Q k)
    (hk_eq : Q k - x = L • e) (hk_dist : dist x (Q k) = L) (hk_ray : unitRay x (Q k) = e)
    (hj₀_ray : unitRay x (Q j₀) = e) (h_er : Finset.univ.erase k = insert j₀ J)
    (h_ar : ∀ t : ℝ, areaForm (Q k - (x + (σ * t) • n₀)) (Q j₀ - (x + (σ * t) • n₀)) =
      (L₂ - L₁) * t) (h0i : 0 ≤ areaForm e (Q k - x)) (h0j : 0 ≤ areaForm e (Q j₀ - x)) :
    y₀ = x + (L + Finset.univ.sup' Finset.univ_nonempty (fun m ↦
      supportHalfTanScale (L * K₀) (inner ℝ e (Q m - x) - L) (areaForm e (Q m - x)))) • e := by
  have hxk : x ≠ Q k := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ k)
  have hxj₀ : x ≠ Q j₀ := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ j₀)
  have hur_k := hk_ray ▸ (tendsto_line_ray (n₀ := n₀) σ hxk).1
  have hd_k := hk_dist ▸ (tendsto_line_ray (n₀ := n₀) σ hxk).2
  let term : ℝ → Fin n → ℝ := fun t j ↦ dist (x + (σ * t) • n₀) (Q k) *
    (1 + inner ℝ (unitRay (x + (σ * t) • n₀) (Q j)) (unitRay (x + (σ * t) • n₀) (Q k))) /
    areaForm (unitRay (x + (σ * t) • n₀) (Q k)) (unitRay (x + (σ * t) • n₀) (Q j))
  have hLK_eq : J.inf' hJ (fun j ↦ L * (1 + inner ℝ (unitRay x (Q j)) e) /
      areaForm e (unitRay x (Q j))) = L * K₀ := le_antisymm
    (by obtain ⟨j₁, hj₁, hj₁_eq⟩ := Finset.exists_mem_eq_inf' hJ
          (fun j ↦ (1 + inner ℝ (unitRay x (Q j)) e) / areaForm e (unitRay x (Q j)))
        rw [hK₀_eq, hj₁_eq, ← mul_div_assoc]; exact Finset.inf'_le _ hj₁)
    (Finset.le_inf' _ _ fun j hj ↦ by
      rw [mul_div_assoc, hK₀_eq]; exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj) hL.le)
  have hJ_lim : Tendsto (fun t ↦ J.inf' hJ (term t)) (𝓝[>] 0) (𝓝 (L * K₀)) :=
    hLK_eq ▸ Filter.Tendsto.finset_inf'_nhds_apply hJ fun j hj ↦ by
      have hxj : x ≠ Q j := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ j)
      exact (hd_k.mul ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_line_ray (n₀ := n₀) σ hxj).1.inner hur_k))).div
        (tendsto_areaForm_nhdsGT hur_k (tendsto_line_ray (n₀ := n₀) σ hxj).1) (hJ_u j hj).ne'
  have hj₀_big : ∀ᶠ t in 𝓝[>] (0 : ℝ), L * K₀ + 1 < term t j₀ := by
    have hd_j := (tendsto_line_ray (x := x) (n₀ := n₀) (q := Q j₀) σ hxj₀).2
    have h1C : Tendsto (fun t ↦ 1 + inner ℝ (unitRay (x + (σ * t) • n₀) (Q j₀))
        (unitRay (x + (σ * t) • n₀) (Q k))) (𝓝[>] 0) (𝓝 2) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((hj₀_ray ▸ (tendsto_line_ray (n₀ := n₀) σ hxj₀).1).inner hur_k)
      rwa [real_inner_self_eq_norm_sq, he, one_pow, show (1 : ℝ) + 1 = 2 by ring] at h
    have ht_pos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hden : Tendsto (fun t : ℝ ↦ (L₂ - L₁) * t) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨((continuous_const_mul (L₂ - L₁)).tendsto' 0 0
        (mul_zero _)).mono_left nhdsWithin_le_nhds,
        ht_pos_ev.mono fun _ ht ↦ mul_pos (sub_pos.mpr hL₁₂) ht⟩
    refine ((Filter.Tendsto.pos_mul_atTop (mul_pos (mul_pos (sq_pos_of_pos hL)
      (dist_pos.mpr hxj₀)) two_pos) (((hd_k.pow 2).mul hd_j).mul h1C)
      (tendsto_inv_nhdsGT_zero.comp hden)).congr' ?_).eventually
        (eventually_gt_atTop (L * K₀ + 1))
    filter_upwards [hd_k.eventually (lt_mem_nhds (by linarith : L / 2 < L)), hd_j.eventually
      (lt_mem_nhds (by linarith [dist_pos.mpr hxj₀] : dist x (Q j₀) / 2 < dist x (Q j₀))),
      ht_pos_ev] with t hdk hdj ht0
    have har : areaForm (unitRay (x + (σ * t) • n₀) (Q k)) (unitRay (x + (σ * t) • n₀) (Q j₀)) =
        (L₂ - L₁) * t / (dist (x + (σ * t) • n₀) (Q k) * dist (x + (σ * t) • n₀) (Q j₀)) := by
      simp only [unitRay, map_smul, LinearMap.smul_apply, smul_eq_mul, h_ar t]
      field_simp [(by linarith : 0 < dist (x + (σ * t) • n₀) (Q k)).ne',
        (by linarith [dist_pos.mpr hxj₀] : 0 < dist (x + (σ * t) • n₀) (Q j₀)).ne']
    dsimp only [term, Function.comp_apply]; rw [har]
    field_simp [(by linarith : 0 < dist (x + (σ * t) • n₀) (Q k)).ne',
      (by linarith [dist_pos.mpr hxj₀] : 0 < dist (x + (σ * t) • n₀) (Q j₀)).ne',
      ht0.ne', (sub_pos.mpr hL₁₂).ne']
  have hρ_lim : Tendsto (fun t ↦ auxRadius (Q.hull ℝ) (x + (σ * t) • n₀)) (𝓝[>] 0) (𝓝 (L * K₀)) :=
    hJ_lim.congr' (by
      filter_upwards [hw, hJ_lim.eventually (gt_mem_nhds (by linarith : L * K₀ < L * K₀ + 1)),
        hj₀_big] with t hwt hJ_lt hj₀_gt
      have haux := auxRadius_eq_inf'_rightVertexWedge hQ hwt
      change auxRadius (Q.hull ℝ) (x + (σ * t) • n₀) =
        (Finset.univ.erase k).inf' (h_er ▸ Finset.insert_nonempty _ _) (term t) at haux
      have hinf_eq : (Finset.univ.erase k).inf' (h_er ▸ Finset.insert_nonempty _ _) (term t) =
          min (term t j₀) (J.inf' hJ (term t)) := by
        simpa [h_er] using Finset.inf'_insert hJ (f := term t) (b := j₀)
      rw [haux, hinf_eq, min_eq_right (le_of_lt (lt_trans hJ_lt hj₀_gt))])
  have hsup_lim : Tendsto (fun t ↦ (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty
      (fun m ↦ supportHalfTanScale (auxRadius (Q.hull ℝ) (x + (σ * t) • n₀))
        (inner ℝ (unitRay (x + (σ * t) • n₀) (Q k)) (Q m - Q k))
        (areaForm (unitRay (x + (σ * t) • n₀) (Q k)) (Q m - Q k)))) (𝓝[>] 0)
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty (fun m ↦
        supportHalfTanScale (L * K₀) (inner ℝ e (Q m - x) - L) (areaForm e (Q m - x))))) :=
    Filter.Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty fun m _ ↦ by
      have hidX : inner ℝ e (Q m - Q k) = inner ℝ e (Q m - x) - L := by
        rw [show Q m - Q k = (Q m - x) - L • e by rw [← hk_eq]; abel, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      have hidY : areaForm e (Q m - Q k) = areaForm e (Q m - x) := by
        rw [show Q m - Q k = (Q m - x) - L • e by rw [← hk_eq]; abel, map_sub, map_smul,
          Orientation.areaForm_apply_self, smul_zero, sub_zero]
      have hX := hidX ▸ Tendsto.inner (𝕜 := ℝ) hur_k (tendsto_const_nhds (x := Q m - Q k))
      have hY := hidY ▸ tendsto_areaForm_nhdsGT hur_k (tendsto_const_nhds (x := Q m - Q k))
      have hY_nn : 0 ≤ areaForm e (Q m - x) := by
        by_cases hmk : m = k; · exact hmk ▸ h0i
        rcases Finset.mem_insert.mp (h_er ▸ Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ m⟩) with
          rfl | hmJ
        exacts [h0j, hJ_area m hmJ]
      simp only [supportHalfTanScale_def]
      exact (hρ_lim.mul (hX.add (((hρ_lim.const_mul 2).mul hY |>.add (hX.pow 2)
        |>.add (hY.pow 2)).sqrt))).div ((hρ_lim.const_mul 2).add hY)
        (by have := mul_pos hL hK₀_pos; linarith : 0 < 2 * (L * K₀) + areaForm e (Q m - x)).ne'
  have hstep : Tendsto (fun t ↦ outerLengthBilliard (Q.hull ℝ) (x + (σ * t) • n₀)) (𝓝[>] 0)
      (𝓝 (x + (L + Finset.univ.sup' Finset.univ_nonempty (fun m ↦ supportHalfTanScale (L * K₀)
        (inner ℝ e (Q m - x) - L) (areaForm e (Q m - x)))) • e)) := by
    rw [show x + (L + _) • e = Q k + _ • e by
      rw [show Q k = x + L • e by rw [← hk_eq, add_sub_cancel], add_assoc, ← add_smul]]
    refine (tendsto_const_nhds.add (hsup_lim.smul hur_k)).congr' ?_
    filter_upwards [hw] with t hwt
    rw [outerLengthBilliard_def]; dsimp only
    rw [sSup_signedScale_eq_sup'_rightVertexWedge hQ hwt, (rightVertexWedge_props hQ hwt).2.2.1]
    rfl
  exact tendsto_nhds_unique (hy₀.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_line_base x n₀ σ,
    hw.mono fun _ ht ↦ ((mem_rightVertexWedge_iff_rightVertex_eq hQ).mp ht).1⟩)) hstep
private lemma tendsto_areaForm_line_lt {v q x n₀ : Plane} (σ : ℝ) (h0 : areaForm v (x - q) < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), areaForm v (x + (σ * t) • n₀ - q) < 0 :=
  ((areaForm v).continuous_of_finiteDimensional.continuousAt.tendsto.comp
    ((tendsto_line_base x n₀ σ).sub (tendsto_const_nhds (x := q)))).eventually (gt_mem_nhds h0)
/-- For a strictly positively convex polygon `Q`, `outerLengthBilliard (Q.hull ℝ)` has NO limit
within `{z | IsOneStepNonsingular (Q.hull ℝ) z}` at any point `x ∈ clockwiseSideRay Q i`. -/
theorem not_tendsto_outerLengthBilliard_at_mem_clockwiseSideRay {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {i : Fin n} {x : Plane}
    (hx : x ∈ clockwiseSideRay Q i) :
    ¬ ∃ y₀ : Plane, Tendsto (outerLengthBilliard (Q.hull ℝ))
      (𝓝[{z | IsOneStepNonsingular (Q.hull ℝ) z}] x) (𝓝 y₀) := by
  have : NeZero n := neZero_of_isStrictlyPosConvex hQ; rintro ⟨y₀, hy₀⟩
  set k₂ := finRotate n i; set p₁ := Q i; set p₂ := Q k₂
  have hk₂i : k₂ ≠ i := finRotate_ne_self hQ.three_le i
  have hsbtw := mem_clockwiseSideRay_iff.mp hx
  have hxo := notMem_hull_of_mem_clockwiseSideRay hQ hx
  have hxp₁ : x ≠ p₁ := hsbtw.ne_right.symm; set e := unitRay x p₁
  have he := norm_unitRay hxp₁; set n₀ := perpVec e
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hvec₂⟩ := sbtw_sub_eq_smul hsbtw; set L₁ := dist x p₁
  have hL₁ : 0 < L₁ := dist_pos.mpr hxp₁; set L₂ := (1 + θ / (1 - θ)) * L₁
  have hL₁₂ : L₁ < L₂ := by dsimp [L₂]; nlinarith [div_pos hθ0 (sub_pos.mpr hθ1)]
  have hL₂ : 0 < L₂ := lt_trans hL₁ hL₁₂
  have hp₁x : p₁ - x = L₁ • e := sub_eq_dist_smul_unitRay hxp₁
  have hp₂x : p₂ - x = L₂ • e := by
    rw [show p₂ - x = (p₂ - p₁) + (p₁ - x) by abel, hvec₂, hp₁x]; dsimp [L₂]; module
  have hp₂₁_e : p₂ - p₁ = (L₂ - L₁) • e := by
    rw [show p₂ - p₁ = (p₂ - x) - (p₁ - x) by abel, hp₂x, hp₁x]; module
  have hdist₂ : dist x p₂ = L₂ := by
    rw [dist_comm, dist_eq_norm, hp₂x, norm_smul, he, mul_one, Real.norm_of_nonneg hL₂.le]
  have he_p₂ : unitRay x p₂ = e := by
    rw [unitRay, hdist₂, hp₂x, smul_smul, inv_mul_cancel₀ hL₂.ne', one_smul]
  have hen : areaForm e n₀ = 1 := areaForm_perpVec_unit he
  have hturn₂ : 0 < areaForm (p₂ - p₁) (Q (finRotate n k₂) - p₂) := by
    have h := hQ.areaForm_edgeVec_pos i; rwa [Polygon.edgeVec_def, Polygon.edgeVec_def] at h
  have h_prev_neg : areaForm (p₁ - Q ((finRotate n).symm i)) (x - p₁) < 0 := by
    rw [show x - p₁ = (-(L₁ / (L₂ - L₁))) • (p₂ - p₁) by
      rw [show x - p₁ = -(p₁ - x) by abel, hp₁x, hp₂₁_e]; ext m
      simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [(sub_pos.mpr hL₁₂).ne'], map_smul, smul_eq_mul]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hL₁ (sub_pos.mpr hL₁₂)))
      (areaForm_prev_next_pos hQ i)
  have h_next_pos : areaForm (p₂ - Q (finRotate n k₂)) (x - p₂) < 0 := by
    rw [show x - p₂ = (-(L₂ / (L₂ - L₁))) • (p₂ - p₁) by
      rw [show x - p₂ = -(p₂ - x) by abel, hp₂x, hp₂₁_e]; ext m
      simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [(sub_pos.mpr hL₁₂).ne'],
      show p₂ - Q (finRotate n k₂) = -(Q (finRotate n k₂) - p₂) by abel, map_smul, map_neg,
      LinearMap.neg_apply, stdPlaneOrientation.areaForm_swap, smul_eq_mul]
    nlinarith [div_pos hL₂ (sub_pos.mpr hL₁₂)]
  have hwedge_plus : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + (1 * t) • n₀ ∈ rightVertexWedge Q i := by
    filter_upwards [self_mem_nhdsWithin, tendsto_areaForm_line_lt 1 h_prev_neg] with t ht ht_neg
    refine mem_rightVertexWedge_iff.mpr ⟨ht_neg, ?_⟩
    rw [one_mul, add_sub_right_comm, show x - p₁ = (-L₁) • e by rw [← neg_sub, hp₁x, neg_smul],
      hp₂₁_e, map_smul, LinearMap.smul_apply, map_add, map_smul, Orientation.areaForm_apply_self,
      smul_zero, zero_add, map_smul, hen, smul_eq_mul, smul_eq_mul, mul_one]
    exact mul_pos (sub_pos.mpr hL₁₂) ht
  have hwedge_minus : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + ((-1) * t) • n₀ ∈ rightVertexWedge Q k₂ := by
    filter_upwards [self_mem_nhdsWithin, tendsto_areaForm_line_lt (-1) h_next_pos] with t ht hn2
    refine mem_rightVertexWedge_iff.mpr ⟨?_, by
      rw [show Q (finRotate n k₂) - p₂ = -(p₂ - Q (finRotate n k₂)) by abel, map_neg,
        LinearMap.neg_apply, neg_pos]; exact hn2⟩
    rw [Equiv.symm_apply_apply _ i, neg_one_mul, add_sub_right_comm,
      show x - p₂ = (-L₂) • e by rw [← neg_sub, hp₂x, neg_smul], hp₂₁_e, map_smul,
      LinearMap.smul_apply, map_add, map_smul, Orientation.areaForm_apply_self, smul_zero,
      zero_add, map_smul, hen, smul_eq_mul, smul_eq_mul, mul_one]
    nlinarith [sub_pos.mpr hL₁₂, show (0 : ℝ) < t from ht]
  let J : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j ≠ i ∧ j ≠ k₂)
  have hm₀_mem : finRotate n k₂ ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    finRotate_twice_ne hQ.three_le i, finRotate_ne_self hQ.three_le k₂⟩
  have hJ : J.Nonempty := ⟨finRotate n k₂, hm₀_mem⟩
  have hJ_area : ∀ j ∈ J, 0 < areaForm e (Q j - x) := fun j hj ↦ by
    obtain ⟨hji, hjk⟩ := (Finset.mem_filter.mp hj).2
    have hop := Polygon.mem_openEdgeHalfPlane_iff.mp (hQ.vertex_mem_openEdgeHalfPlane i j hji hjk)
    rw [Polygon.edgeVec_def, vsub_eq_sub, hp₂₁_e, map_smul, LinearMap.smul_apply, smul_eq_mul]
      at hop
    have hpos_j := pos_of_mul_pos_right hop (sub_pos.mpr hL₁₂).le
    rwa [show Q j - x = (Q j - p₁) + L₁ • e by rw [← hp₁x]; abel, map_add, map_smul,
      Orientation.areaForm_apply_self, smul_zero, add_zero]
  have hJ_unit_area : ∀ j ∈ J, 0 < areaForm e (unitRay x (Q j)) := fun j hj ↦ by
    have hxj : x ≠ Q j := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ j)
    have hpos := hJ_area j hj; rw [sub_eq_dist_smul_unitRay hxj, map_smul, smul_eq_mul] at hpos
    exact pos_of_mul_pos_right hpos (dist_pos.mpr hxj).le
  have hJ_1C : ∀ j ∈ J, 0 < 1 + inner ℝ (unitRay x (Q j)) e := fun j hj ↦ by
    have hxj : x ≠ Q j := fun h ↦ hxo (h ▸ Q.apply_mem_hull ℝ j)
    have hsq := inner_sq_add_areaForm_sq e (unitRay x (Q j))
    rw [he, norm_unitRay hxj, one_pow, mul_one, real_inner_comm] at hsq
    have hs := hJ_unit_area j hj; nlinarith [sq_nonneg (inner ℝ (unitRay x (Q j)) e + 1)]
  set K₀ := J.inf' hJ (fun j ↦ (1 + inner ℝ (unitRay x (Q j)) e) / areaForm e (unitRay x (Q j)))
  have hK₀ := (Finset.lt_inf'_iff hJ).mpr fun j hj ↦ div_pos (hJ_1C j hj) (hJ_unit_area j hj)
  have h0₁ : areaForm e (p₁ - x) = 0 := by
    rw [hp₁x, map_smul, Orientation.areaForm_apply_self, smul_zero]
  have h0₂ : areaForm e (p₂ - x) = 0 := by
    rw [hp₂x, map_smul, Orientation.areaForm_apply_self, smul_zero]
  let limSup (L : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun m ↦ supportHalfTanScale (L * K₀) (inner ℝ e (Q m - x) - L) (areaForm e (Q m - x)))
  have heq_p := tendsto_cw_wedge_side hQ hxo he hy₀ hJ (fun j hj ↦ (hJ_area j hj).le)
    hJ_unit_area rfl hK₀ 1 i k₂ L₁ hL₁₂ hL₁ hwedge_plus hp₁x rfl rfl he_p₂
    (erase_insert_filter_eq i k₂ hk₂i) (fun t ↦ by
      rw [show p₁ - (x + (1 * t) • n₀) = L₁ • e - t • n₀ by rw [← hp₁x, one_mul]; abel,
        show p₂ - (x + (1 * t) • n₀) = L₂ • e - t • n₀ by rw [← hp₂x, one_mul]; abel]
      simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Orientation.areaForm_apply_self, stdPlaneOrientation.areaForm_swap n₀ e, hen]; ring)
    h0₁.ge h0₂.ge
  have heq_m := tendsto_cw_wedge_side hQ hxo he hy₀ hJ (fun j hj ↦ (hJ_area j hj).le)
    hJ_unit_area rfl hK₀ (-1) k₂ i L₂ hL₁₂ hL₂ hwedge_minus hp₂x hdist₂ he_p₂ rfl
    (by simpa [and_comm] using erase_insert_filter_eq k₂ i hk₂i.symm) (fun t ↦ by
      rw [show p₂ - (x + ((-1) * t) • n₀) = L₂ • e + t • n₀ by
          rw [← hp₂x, neg_one_mul, neg_smul]; abel,
        show p₁ - (x + ((-1) * t) • n₀) = L₁ • e + t • n₀ by
          rw [← hp₁x, neg_one_mul, neg_smul]; abel]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Orientation.areaForm_apply_self, stdPlaneOrientation.areaForm_swap n₀ e, hen]; ring)
    h0₂.ge h0₁.ge
  set y₁ := L₁ + limSup L₁; set y₂ := L₂ + limSup L₂
  have hy₂_gt_L₂ : L₂ < y₂ := by
    have hm₀_pos := supportHalfTanScale_pos_of_area_pos (X := inner ℝ e (Q (finRotate n k₂) - x) -
      L₂) (mul_pos hL₂ hK₀) (hJ_area _ hm₀_mem)
    have hle := Finset.le_sup' (fun m ↦ supportHalfTanScale (L₂ * K₀)
      (inner ℝ e (Q m - x) - L₂) (areaForm e (Q m - x))) (Finset.mem_univ (finRotate n k₂))
    change L₂ + limSup L₂ > L₂; dsimp only [limSup] at *; linarith
  have hy₁_lt_y₂ : y₁ < y₂ := by
    obtain ⟨m', -, hm'_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun m ↦
      supportHalfTanScale (L₁ * K₀) (inner ℝ e (Q m - x) - L₁) (areaForm e (Q m - x)))
    change L₁ + limSup L₁ < y₂; dsimp only [limSup]; rw [hm'_eq]
    by_cases hJ_m : m' ∈ J
    · have hlt_m := supportHalfTanScale_monotone_shift_root (zₓ := inner ℝ e (Q m' - x)) hK₀ hL₁
        hL₁₂ (hJ_area m' hJ_m)
      have hle := Finset.le_sup' (fun j ↦ supportHalfTanScale (L₂ * K₀)
        (inner ℝ e (Q j - x) - L₂) (areaForm e (Q j - x))) (Finset.mem_univ m')
      dsimp [y₂, limSup] at *; linarith
    · have hcase (L : ℝ) (hL : L₁ ≤ L) (hpm : Q m' - x = L • e) (hY : L ≤ L₂) :
          L₁ + supportHalfTanScale (L₁ * K₀) (inner ℝ e (Q m' - x) - L₁)
            (areaForm e (Q m' - x)) < y₂ := by
        rw [hpm, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
          map_smul, Orientation.areaForm_apply_self, smul_zero,
          supportHalfTanScale_zero_area (mul_pos hL₁ hK₀),
          ite_eq_left_iff.mpr fun h ↦ absurd (sub_nonneg.mpr hL) h]; linarith
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hJ_m
      by_cases hmi : m' = i
      · exact hcase L₁ le_rfl (hmi ▸ hp₁x) hL₁₂.le
      · exact hcase L₂ hL₁₂.le ((hJ_m hmi) ▸ hp₂x) le_rfl
  have hsub := congrArg (· - x) (heq_p.symm.trans heq_m); simp only [add_sub_cancel_left] at hsub
  have hn := congrArg norm (sub_eq_zero.mpr hsub)
  rw [← sub_smul, norm_smul, he, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at hn
  linarith
end Regularity
end Papers.arxiv_2510_11869
