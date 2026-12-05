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

public import Papers.arxiv_2510_11869.TwoGonMap

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Major-Axis Attraction for Outer Length Billiard Orbits on a 2-Gon

This module formalizes the forward and reverse convergence of 2-gon outer length billiard orbits
to the major axis of the invariant focal ellipse (`prop:2-gon`, `fourth_polygons.tex:233-236`)
from Lael Edwards-Costa, *Outer length billiards on polygons* (`arXiv:2510.11869v1`), proved
under standard Lean axioms:

* **Major axis and focal coordinates**: `focalMajorAxis`, `focal_coords_identity`,
  `focalRatio_step_sbtw_fst`.
* **Exponential convergence (`prop:2-gon`)**:
  `tendsto_infDist_focalMajorAxis_outerLengthBilliard_twoGon` and
  `tendsto_infDist_focalMajorAxis_twoGonInverse`.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Filter Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Internal Euclidean & Focal Helpers -/

private lemma inner_fin2 (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma sbtw_sub_eq_smul {a b c : Plane} (h : Sbtw ℝ a b c) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, c - b = -((1 - θ) / θ) • (a - b) ∧
      a - b = (θ / (1 - θ)) • (b - c) := by
  obtain ⟨⟨θ, ⟨h0, h1⟩, hθ⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [AffineMap.lineMap_apply_module'] at hθ; refine ⟨θ, ⟨h0, h1⟩, ?_, ?_⟩ <;>
    (ext i; have hi := congrArg (fun v : Plane ↦ v i) hθ
     simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢)
  · field_simp [h0.ne']; linear_combination hi
  · field_simp [(sub_pos.mpr h1).ne']; linear_combination hi

private lemma dist_fst_pos_of_mem_focalEllipse {F₁ F₂ P : Plane} {a : ℝ}
    (hfa : dist F₁ F₂ < 2 * a) (hP : P ∈ focalEllipse F₁ F₂ a) : 0 < dist F₁ P := by
  rw [mem_focalEllipse_iff] at hP
  exact dist_pos.mpr fun h0 ↦ by
    subst h0; rw [dist_self, zero_add] at hP; linarith [dist_comm F₁ F₂]

/-! ### Forward and Reverse Attraction to the Major Axis (`prop:2-gon`) -/

/-- Major axis `line[ℝ, F₁, F₂]` of the focal ellipse family with foci `F₁` and `F₂`. -/
noncomputable def focalMajorAxis (F₁ F₂ : Plane) : AffineSubspace ℝ Plane := line[ℝ, F₁, F₂]

/-- Definitional expansion of `focalMajorAxis`. -/
theorem focalMajorAxis_def (F₁ F₂ : Plane) : focalMajorAxis F₁ F₂ = line[ℝ, F₁, F₂] := by rfl

/-- Membership characterization of `focalMajorAxis`. -/
@[simp] theorem mem_focalMajorAxis_iff {F₁ F₂ z : Plane} :
    z ∈ focalMajorAxis F₁ F₂ ↔ z ∈ line[ℝ, F₁, F₂] := by rfl

/-- Symmetry of `focalMajorAxis` in `F₁` and `F₂`. -/
theorem focalMajorAxis_comm (F₁ F₂ : Plane) : focalMajorAxis F₂ F₁ = focalMajorAxis F₁ F₂ := by
  rw [focalMajorAxis_def, focalMajorAxis_def, Set.pair_comm]

private lemma focal_coords_identity {F₁ F₂ P : Plane} {a : ℝ} (hF : F₁ ≠ F₂)
    (hfa : dist F₁ F₂ < 2 * a) (hP : P ∈ focalEllipse F₁ F₂ a) :
    let C := midpoint ℝ F₁ F₂
    let e₁ := focalMajorDir F₁ F₂
    let e₂ := symplecticRot.symm e₁
    let f := dist F₁ F₂ / 2
    let X := inner ℝ (P - C) e₁
    let Y := inner ℝ (P - C) e₂
    dist F₁ P = a + (f / a) * X ∧
      dist F₂ P = a - (f / a) * X ∧
      a ^ 2 * Y ^ 2 = (a ^ 2 - f ^ 2) * (a ^ 2 - X ^ 2) ∧
      Metric.infDist P (focalMajorAxis F₁ F₂ : Set Plane) ≤ |Y| := by
  intro C e₁ e₂ f X Y
  have ha_pos : 0 < a := by linarith [dist_nonneg (x := F₁) (y := F₂)]
  have hf_pos : 0 < f := by dsimp [f]; exact half_pos (dist_pos.mpr hF)
  have he₁_norm : ‖e₁‖ = 1 := norm_focalMajorDir F₁ F₂
  have he₂_norm : ‖e₂‖ = 1 := by dsimp [e₂]; rw [symplecticRot.symm.norm_map, he₁_norm]
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by
    dsimp [e₂]; rw [inner_symplecticRot_symm, Orientation.areaForm_apply_self]
  have he_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by rw [← norm_sq_fin2, he₁_norm, one_pow]
  have hPC : P - C = X • e₁ + Y • e₂ := by
    ext i; fin_cases i <;>
      simp only [X, Y, e₂, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, inner_fin2, symplecticRot_symm_apply_zero,
        symplecticRot_symm_apply_one]
    · linear_combination -(P 0 - C 0) * he_sq
    · linear_combination -(P 1 - C 1) * he_sq
  have hfe : f • e₁ = (2⁻¹ : ℝ) • (F₂ - F₁) := by
    dsimp [f, e₁]; rw [focalMajorDir_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hF), smul_smul]
    rw [show dist F₁ F₂ / 2 * (dist F₁ F₂)⁻¹ = (2⁻¹ : ℝ) by
      field_simp [(dist_pos.mpr hF).ne']]
  have hF₁_eq : F₁ = C - f • e₁ := by
    dsimp [C]; rw [midpoint_eq_smul_add, invOf_eq_inv, hfe]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hF₂_eq : F₂ = C + f • e₁ := by
    dsimp [C]; rw [midpoint_eq_smul_add, invOf_eq_inv, hfe]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hPF₁ : P - F₁ = (X + f) • e₁ + Y • e₂ := by
    rw [hF₁_eq, show P - (C - f • e₁) = (P - C) + f • e₁ by abel, hPC, add_smul]; abel
  have hPF₂ : P - F₂ = (X - f) • e₁ + Y • e₂ := by
    rw [hF₂_eq, show P - (C + f • e₁) = (P - C) - f • e₁ by abel, hPC, sub_smul]; abel
  have hnorm_lin : ∀ u v : ℝ, ‖u • e₁ + v • e₂‖ ^ 2 = u ^ 2 + v ^ 2 := fun u v ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, he₁_norm, he₂_norm, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, he₁₂, mul_zero, mul_zero, mul_zero,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have hd₁_sq : dist F₁ P ^ 2 = (X + f) ^ 2 + Y ^ 2 := by
    rw [dist_comm, dist_eq_norm, hPF₁, hnorm_lin]
  have hd₂_sq : dist F₂ P ^ 2 = (X - f) ^ 2 + Y ^ 2 := by
    rw [dist_comm, dist_eq_norm, hPF₂, hnorm_lin]
  have hsum : dist F₁ P + dist F₂ P = 2 * a := mem_focalEllipse_iff.mp hP
  have hdiff : dist F₁ P - dist F₂ P = 2 * (f / a) * X := by
    have hmul : (dist F₁ P - dist F₂ P) * (2 * a) = 4 * f * X := by
      rw [← hsum]; linear_combination hd₁_sq - hd₂_sq
    field_simp [ha_pos.ne'] at hmul ⊢; linarith
  have hd₁ : dist F₁ P = a + (f / a) * X := by linarith
  have hd₂ : dist F₂ P = a - (f / a) * X := by linarith
  have hY_sq : a ^ 2 * Y ^ 2 = (a ^ 2 - f ^ 2) * (a ^ 2 - X ^ 2) := by
    have h1 : a ^ 2 * dist F₁ P ^ 2 = a ^ 2 * ((X + f) ^ 2 + Y ^ 2) :=
      congrArg (a ^ 2 * ·) hd₁_sq
    rw [hd₁] at h1
    field_simp [ha_pos.ne'] at h1; linarith
  have hC_mem : C ∈ focalMajorAxis F₁ F₂ := by
    have hmid : AffineMap.lineMap F₁ F₂ (2⁻¹ : ℝ) = C := by
      dsimp [C]; rw [midpoint_eq_smul_add, invOf_eq_inv, AffineMap.lineMap_apply_module']
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [mem_focalMajorAxis_iff, ← hmid]
    exact AffineMap.lineMap_mem _ (left_mem_affineSpan_pair ℝ F₁ F₂)
      (right_mem_affineSpan_pair ℝ F₁ F₂)
  have he₁_dir : X • e₁ ∈ (focalMajorAxis F₁ F₂).direction := by
    rw [focalMajorAxis_def, direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
    refine ⟨-(X * (dist F₁ F₂)⁻¹), ?_⟩
    dsimp [e₁]
    rw [focalMajorDir_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hF), smul_smul,
      neg_smul, ← smul_neg, neg_sub]
  have hproj_mem : X • e₁ +ᵥ C ∈ (focalMajorAxis F₁ F₂ : Set Plane) :=
    AffineSubspace.vadd_mem_of_mem_direction he₁_dir hC_mem
  have hinf : Metric.infDist P (focalMajorAxis F₁ F₂ : Set Plane) ≤ |Y| := by
    refine (Metric.infDist_le_dist_of_mem hproj_mem).trans_eq ?_
    rw [vadd_eq_add, add_comm (X • e₁) C, dist_eq_norm,
      show P - (C + X • e₁) = (P - C) - X • e₁ by abel, hPC, add_sub_cancel_left,
      norm_smul, he₂_norm, mul_one, Real.norm_eq_abs]
  exact ⟨hd₁, hd₂, hY_sq, hinf⟩

private lemma focalRatio_step_sbtw_fst {F₁ F₂ P P' : Plane} {a : ℝ} (hF : F₁ ≠ F₂)
    (hfa : dist F₁ F₂ < 2 * a) (hP : P ∈ focalEllipse F₁ F₂ a)
    (hP' : P' ∈ focalEllipse F₁ F₂ a) (hP_nc : ¬ Collinear ℝ ({F₁, F₂, P} : Set Plane))
    (hP'_nc : ¬ Collinear ℝ ({F₁, F₂, P'} : Set Plane)) (hsb : Sbtw ℝ P F₁ P') :
    let C := midpoint ℝ F₁ F₂
    let e₁ := focalMajorDir F₁ F₂
    let f := dist F₁ F₂ / 2
    let X := inner ℝ (P - C) e₁
    let X' := inner ℝ (P' - C) e₁
    let q := (a - X) / (a + X)
    let q' := (a - X') / (a + X')
    0 < q ∧ 0 < q' ∧ q' * q = ((a + f) / (a - f)) ^ 2 := by
  intro C e₁ f X X' q q'
  have ha_pos : 0 < a := by linarith [dist_nonneg (x := F₁) (y := F₂)]
  have hf_lt : f < a := by dsimp [f]; linarith
  have hP_id := focal_coords_identity hF hfa hP
  have hP'_id := focal_coords_identity hF hfa hP'
  have he₁_eq : e₁ = (dist F₁ F₂)⁻¹ • (F₂ - F₁) := by
    dsimp [e₁]; rw [focalMajorDir_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hF)]
  have hfe : f • e₁ = (2⁻¹ : ℝ) • (F₂ - F₁) := by
    rw [he₁_eq, smul_smul]; dsimp [f]; field_simp [(dist_pos.mpr hF).ne']
  have hY_ne : ∀ Q : Plane, ¬ Collinear ℝ ({F₁, F₂, Q} : Set Plane) →
      inner ℝ (Q - C) (symplecticRot.symm e₁) ≠ 0 := fun Q hQ h0 ↦ by
    have harea := not_collinear_triple_iff_areaForm_ne_zero.mp hQ
    have hQC : Q - C = (Q - F₁) - f • e₁ := by
      dsimp [C]; rw [midpoint_eq_smul_add, invOf_eq_inv, hfe]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [inner_symplecticRot_symm, hQC, map_sub, map_smul, Orientation.areaForm_apply_self,
      smul_zero, sub_zero, he₁_eq, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at h0
    exact h0.elim (inv_ne_zero (dist_pos.mpr hF).ne') harea
  have hpos_bounds : ∀ Y X₀ : ℝ, Y ≠ 0 → a ^ 2 * Y ^ 2 = (a ^ 2 - f ^ 2) * (a ^ 2 - X₀ ^ 2) →
      0 < a - X₀ ∧ 0 < a + X₀ := fun Y X₀ hY hrel ↦ by
    have h1 : 0 < a ^ 2 * Y ^ 2 := mul_pos (sq_pos_of_pos ha_pos) (sq_pos_iff.mpr hY)
    have h2 : 0 < a ^ 2 - f ^ 2 := by nlinarith [show 0 ≤ f from by dsimp [f]; positivity]
    have h3 : 0 < (a - X₀) * (a + X₀) := by nlinarith
    have hsum : 0 < (a - X₀) + (a + X₀) := by linarith
    rcases mul_pos_iff.mp h3 with ⟨hp1, hp2⟩ | ⟨hn1, hn2⟩
    · exact ⟨hp1, hp2⟩
    · linarith
  obtain ⟨haX_pos, haXp_pos⟩ := hpos_bounds _ X (hY_ne P hP_nc) hP_id.2.2.1
  obtain ⟨haX'_pos, haXp'_pos⟩ := hpos_bounds _ X' (hY_ne P' hP'_nc) hP'_id.2.2.1
  have hq_pos : 0 < q := div_pos haX_pos haXp_pos
  have hq'_pos : 0 < q' := div_pos haX'_pos haXp'_pos
  refine ⟨hq_pos, hq'_pos, ?_⟩
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hP'F₁, -⟩ := sbtw_sub_eq_smul hsb
  set t := (1 - θ) / θ
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hθ1) hθ0
  have hvec : P' - F₁ = -t • (P - F₁) := by rw [hP'F₁, neg_smul]
  have hd_ratio : dist F₁ P' = t * dist F₁ P := by
    rw [dist_comm, dist_eq_norm, hvec, norm_smul,
      Real.norm_of_nonpos (neg_lt_zero.mpr ht_pos).le, neg_neg, ← dist_eq_norm, dist_comm]
  have hF₁_eq : F₁ = C - f • e₁ := by
    dsimp [C]; rw [midpoint_eq_smul_add, invOf_eq_inv, hfe]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h_in_F₁ (Q : Plane) : inner ℝ (Q - F₁) e₁ = inner ℝ (Q - C) e₁ + f := by
    rw [hF₁_eq, show Q - (C - f • e₁) = (Q - C) + f • e₁ by abel, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_focalMajorDir, one_pow, mul_one]
  have ht_alg : X' + f = -t * (X + f) := by
    have h := congrArg (fun v : Plane ↦ inner ℝ v e₁) hvec
    dsimp [X, X']
    rw [h_in_F₁ P', real_inner_smul_left, h_in_F₁ P] at h
    exact h
  have hd_pos : 0 < dist F₁ P := dist_fst_pos_of_mem_focalEllipse hfa hP
  have ht_eq : t = dist F₁ P' / dist F₁ P := (eq_div_iff hd_pos.ne').mpr hd_ratio.symm
  have hap : a * dist F₁ P = a ^ 2 + f * X := by
    have h1 : dist F₁ P = a + (f / a) * X := hP_id.1
    rw [h1]; field_simp [ha_pos.ne']
  have hap' : a * dist F₁ P' = a ^ 2 + f * X' := by
    have h1 : dist F₁ P' = a + (f / a) * X' := hP'_id.1
    rw [h1]; field_simp [ha_pos.ne']
  have hcross : (a ^ 2 + f * X) * (X' + f) = -(a ^ 2 + f * X') * (X + f) := by
    have h1 : (a * dist F₁ P) * (X' + f) = -(a * dist F₁ P * (dist F₁ P' / dist F₁ P)) *
        (X + f) := by rw [← ht_eq]; linear_combination (a * dist F₁ P) * ht_alg
    have hcancel : dist F₁ P * (dist F₁ P' / dist F₁ P) = dist F₁ P' :=
      mul_div_cancel₀ _ hd_pos.ne'
    have h2 : a * dist F₁ P * (dist F₁ P' / dist F₁ P) = a * dist F₁ P' := by
      rw [mul_assoc, hcancel]
    rw [h2, hap, hap'] at h1
    exact h1
  have hpoly : (a - f) ^ 2 * (a - X') * (a - X) = (a + f) ^ 2 * (a + X') * (a + X) := by
    linear_combination -2 * a * hcross
  dsimp only [q, q']
  field_simp [(sub_pos.mpr hf_lt).ne', haXp_pos.ne', haXp'_pos.ne']
  linear_combination hpoly

private lemma tendsto_infDist_focalMajorAxis_of_alternating_sbtw (F₁ F₂ : Plane) {a : ℝ}
    (hF : F₁ ≠ F₂) (hfa : dist F₁ F₂ < 2 * a) (seq : ℕ → Plane)
    (hmem : ∀ n : ℕ, seq n ∈ focalEllipse F₁ F₂ a)
    (hnc : ∀ n : ℕ, ¬ Collinear ℝ ({F₁, F₂, seq n} : Set Plane))
    (heven : ∀ k : ℕ, Sbtw ℝ (seq (2 * k)) F₁ (seq (2 * k + 1)))
    (hodd : ∀ k : ℕ, Sbtw ℝ (seq (2 * k + 1)) F₂ (seq (2 * k + 2))) :
    Tendsto (fun n ↦ Metric.infDist (seq n) (focalMajorAxis F₁ F₂ : Set Plane)) atTop (𝓝 0) := by
  set C := midpoint ℝ F₁ F₂
  set e₁ := focalMajorDir F₁ F₂
  set e₂ := symplecticRot.symm e₁
  set f := dist F₁ F₂ / 2
  set lam := ((a - f) / (a + f)) ^ 2
  have ha_pos : 0 < a := by linarith [dist_nonneg (x := F₁) (y := F₂)]
  have hf_pos : 0 < f := by dsimp [f]; exact half_pos (dist_pos.mpr hF)
  have hf_lt : f < a := by dsimp [f]; linarith
  have hlam_pos : 0 < lam := by
    dsimp [lam]; exact sq_pos_of_pos (div_pos (by linarith) (by linarith))
  have hlam_lt : lam < 1 := by
    dsimp [lam]
    have hlt1 : (a - f) / (a + f) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith [div_pos (sub_pos.mpr hf_lt) (add_pos ha_pos hf_pos)]
  let X : ℕ → ℝ := fun n ↦ inner ℝ (seq n - C) e₁
  let Y : ℕ → ℝ := fun n ↦ inner ℝ (seq n - C) e₂
  let q : ℕ → ℝ := fun n ↦ (a - X n) / (a + X n)
  let r : ℕ → ℝ := fun n ↦ if n % 2 = 0 then q n else (q n)⁻¹
  have hstep_even : ∀ k : ℕ, 0 < q (2 * k) ∧ 0 < q (2 * k + 1) ∧
      q (2 * k + 1) * q (2 * k) = lam⁻¹ := fun k ↦ by
    have h := focalRatio_step_sbtw_fst hF hfa (hmem (2 * k)) (hmem (2 * k + 1))
      (hnc (2 * k)) (hnc (2 * k + 1)) (heven k)
    refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2]; dsimp [lam]; rw [← inv_pow, inv_div]
  have hstep_odd : ∀ k : ℕ, 0 < q (2 * k + 1) ∧ 0 < q (2 * k + 2) ∧
      q (2 * k + 2) * q (2 * k + 1) = lam := fun k ↦ by
    have h := focalRatio_step_sbtw_fst hF.symm (by rwa [dist_comm])
      (by simpa [mem_focalEllipse_iff, add_comm] using hmem (2 * k + 1))
      (by simpa [mem_focalEllipse_iff, add_comm] using hmem (2 * k + 2))
      (not_collinear_twoGon_swap (hnc (2 * k + 1)))
      (not_collinear_twoGon_swap (hnc (2 * k + 2)))
      (hodd k)
    have he₁_swap : focalMajorDir F₂ F₁ = -e₁ := by
      dsimp [e₁]
      rw [focalMajorDir_def, focalMajorDir_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hF.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hF), dist_comm, ← smul_neg, neg_sub]
    have hC_swap : midpoint ℝ F₂ F₁ = C := midpoint_comm F₂ F₁
    have hX_swap : ∀ n : ℕ, inner ℝ (seq n - midpoint ℝ F₂ F₁) (focalMajorDir F₂ F₁) = -X n :=
      fun n ↦ by rw [hC_swap, he₁_swap, inner_neg_right]
    have hq_swap : ∀ n : ℕ,
        (a - inner ℝ (seq n - midpoint ℝ F₂ F₁) (focalMajorDir F₂ F₁)) /
          (a + inner ℝ (seq n - midpoint ℝ F₂ F₁) (focalMajorDir F₂ F₁)) = (q n)⁻¹ := fun n ↦ by
      rw [hX_swap n, sub_neg_eq_add, ← sub_eq_add_neg]; dsimp [q]; rw [inv_div]
    dsimp only at h
    rw [hq_swap (2 * k + 1), hq_swap (2 * k + 2), dist_comm F₂ F₁] at h
    rcases h with ⟨hq1_inv, hq2_inv, hprod⟩
    have hq1_pos : 0 < q (2 * k + 1) := inv_pos.mp hq1_inv
    have hq2_pos : 0 < q (2 * k + 2) := inv_pos.mp hq2_inv
    refine ⟨hq1_pos, hq2_pos, ?_⟩
    have hinv : (q (2 * k + 2))⁻¹ * (q (2 * k + 1))⁻¹ = lam⁻¹ := by
      rw [hprod]; dsimp [lam]; rw [← inv_pow, inv_div]
    field_simp [hq1_pos.ne', hq2_pos.ne', hlam_pos.ne'] at hinv ⊢
    linarith
  have hr_eq : ∀ n : ℕ, r n = q 0 * lam ^ n := by
    intro n; induction n with
    | zero => dsimp [r]; simp
    | succ n ih =>
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hn : n = 2 * k := by omega
        subst hn
        have hev : (2 * k) % 2 = 0 := by omega
        have hod : (2 * k + 1) % 2 ≠ 0 := by omega
        dsimp [r] at ih ⊢
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hod)]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)] at ih
        obtain ⟨hq0, hq1, hprod⟩ := hstep_even k
        have hinv : (q (2 * k + 1))⁻¹ = lam * q (2 * k) := by
          field_simp [hq0.ne', hq1.ne', hlam_pos.ne'] at hprod ⊢
          nlinarith
        rw [hinv, ih, pow_succ]; ring
      · have hn : n = 2 * k + 1 := by omega
        subst hn
        have hod : (2 * k + 1) % 2 ≠ 0 := by omega
        have hev : (2 * k + 1 + 1) % 2 = 0 := by omega
        dsimp [r] at ih ⊢
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hod)] at ih
        obtain ⟨hq1, hq2, hprod⟩ := hstep_odd k
        have hnext : q (2 * k + 1 + 1) = lam * (q (2 * k + 1))⁻¹ := by
          rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at hprod ⊢
          field_simp [hq1.ne', hq2.ne'] at hprod ⊢; linarith
        rw [hnext, ih, pow_succ]; ring
  have hinf_bound : ∀ n : ℕ,
      Metric.infDist (seq n) (focalMajorAxis F₁ F₂ : Set Plane) ^ 2 ≤
        4 * (a ^ 2 - f ^ 2) * q 0 * lam ^ n := fun n ↦ by
    have hP_id := focal_coords_identity hF hfa (hmem n)
    have hY_sq : a ^ 2 * Y n ^ 2 = (a ^ 2 - f ^ 2) * ((a - X n) * (a + X n)) := by
      dsimp [X, Y]; linear_combination hP_id.2.2.1
    have hinf_le : Metric.infDist (seq n) (focalMajorAxis F₁ F₂ : Set Plane) ^ 2 ≤ Y n ^ 2 := by
      have h0 : 0 ≤ Metric.infDist (seq n) (focalMajorAxis F₁ F₂ : Set Plane) :=
        Metric.infDist_nonneg
      calc Metric.infDist (seq n) (focalMajorAxis F₁ F₂ : Set Plane) ^ 2
          ≤ |Y n| ^ 2 := sq_le_sq' (by linarith [abs_nonneg (Y n), hP_id.2.2.2]) hP_id.2.2.2
        _ = Y n ^ 2 := sq_abs (Y n)
    have hq_pos : 0 < q n ∧ 0 < a - X n ∧ 0 < a + X n := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hn : n = 2 * k := by omega
        subst hn
        have hq0 := (hstep_even k).1
        have hsum : 0 < (a - X (2 * k)) + (a + X (2 * k)) := by linarith
        have h_ne0 : a + X (2 * k) ≠ 0 := fun h0 ↦ by
          dsimp [q] at hq0; rw [h0, div_zero] at hq0; exact lt_irrefl 0 hq0
        have hmul : (a - X (2 * k)) * (a + X (2 * k)) = q (2 * k) * (a + X (2 * k)) ^ 2 := by
          dsimp [q]; field_simp [h_ne0]
        have hpos_prod : 0 < (a - X (2 * k)) * (a + X (2 * k)) := by
          rw [hmul]; exact mul_pos hq0 (sq_pos_iff.mpr h_ne0)
        rcases mul_pos_iff.mp hpos_prod with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hq0, h1, h2⟩
        · linarith
      · have hn : n = 2 * k + 1 := by omega
        subst hn
        have hq1 := (hstep_even k).2.1
        have hsum : 0 < (a - X (2 * k + 1)) + (a + X (2 * k + 1)) := by linarith
        have h_ne0 : a + X (2 * k + 1) ≠ 0 := fun h0 ↦ by
          dsimp [q] at hq1; rw [h0, div_zero] at hq1; exact lt_irrefl 0 hq1
        have hmul : (a - X (2 * k + 1)) * (a + X (2 * k + 1)) =
            q (2 * k + 1) * (a + X (2 * k + 1)) ^ 2 := by
          dsimp [q]; field_simp [h_ne0]
        have hpos_prod : 0 < (a - X (2 * k + 1)) * (a + X (2 * k + 1)) := by
          rw [hmul]; exact mul_pos hq1 (sq_pos_iff.mpr h_ne0)
        rcases mul_pos_iff.mp hpos_prod with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hq1, h1, h2⟩
        · linarith
    have hprod_le : (a - X n) * (a + X n) ≤ 4 * a ^ 2 * r n := by
      rcases eq_or_ne (n % 2) 0 with hev | hod
      · have hr_n : r n = q n := ite_eq_left_iff.mpr fun h ↦ absurd hev h
        have haX_le : a - X n ≤ 2 * a * q n := by
          have h1 : a + X n ≤ 2 * a := by linarith [hq_pos.2.1]
          have heq : a - X n = q n * (a + X n) := by
            dsimp [q]; field_simp [hq_pos.2.2.ne']
          nlinarith [hq_pos.1]
        have haXp_le : a + X n ≤ 2 * a := by linarith [hq_pos.2.1]
        rw [hr_n]
        nlinarith [hq_pos.2.1, hq_pos.2.2]
      · have hr_n : r n = (q n)⁻¹ := ite_eq_right_iff.mpr fun h ↦ absurd h hod
        have haXp_le : a + X n ≤ 2 * a * (q n)⁻¹ := by
          have h1 : a - X n ≤ 2 * a := by linarith [hq_pos.2.2]
          have heq : a + X n = (q n)⁻¹ * (a - X n) := by
            dsimp [q]; field_simp [hq_pos.2.1.ne', hq_pos.2.2.ne']
          nlinarith [inv_pos.mpr hq_pos.1]
        have haX_le : a - X n ≤ 2 * a := by linarith [hq_pos.2.2]
        rw [hr_n]
        nlinarith [hq_pos.2.1, hq_pos.2.2]
    have hY_le : Y n ^ 2 ≤ 4 * (a ^ 2 - f ^ 2) * r n := by
      have h1 : a ^ 2 * Y n ^ 2 ≤ a ^ 2 * (4 * (a ^ 2 - f ^ 2) * r n) := by
        have hpos_af : 0 < a ^ 2 - f ^ 2 := by nlinarith
        rw [hY_sq]
        nlinarith
      exact le_of_mul_le_mul_left h1 (sq_pos_of_pos ha_pos)
    rw [mul_assoc, ← hr_eq n]
    exact hinf_le.trans hY_le
  have hlim_sq : Tendsto (fun n : ℕ ↦ 4 * (a ^ 2 - f ^ 2) * q 0 * lam ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt)
  have hlim_sqrt : Tendsto (fun n : ℕ ↦ √(4 * (a ^ 2 - f ^ 2) * q 0 * lam ^ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hlim_sq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_sqrt
    (fun _ ↦ Metric.infDist_nonneg) fun n ↦ ?_
  rw [← Real.sqrt_sq Metric.infDist_nonneg]
  exact Real.sqrt_le_sqrt (hinf_bound n)

/-- **Forward attraction to the major axis** (`prop:2-gon`, `fourth_polygons.tex:234-235`): for any
2-gon `Q` and point `x` not collinear with `{Q 0, Q 1}`, the forward orbit
`(outerLengthBilliard (Q.hull ℝ))^[n] x` converges in distance to `focalMajorAxis (Q 0) (Q 1)`. -/
theorem tendsto_infDist_focalMajorAxis_outerLengthBilliard_twoGon (Q : Polygon Plane 2)
    {x : Plane} (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) :
    Tendsto (fun n ↦ Metric.infDist ((outerLengthBilliard (Q.hull ℝ))^[n] x)
      (focalMajorAxis (Q 0) (Q 1) : Set Plane)) atTop (𝓝 0) := by
  set T := outerLengthBilliard (Q.hull ℝ)
  have hiter_nc : ∀ n : ℕ, ¬ Collinear ℝ ({Q 0, Q 1, T^[n] x} : Set Plane) := fun n ↦ by
    have hns := mem_nonsingularDomain_iff.mp (mem_nonsingularDomain_twoGon Q hx) n
    simpa [collinear_insert_twoGon_hull_iff] using hns.not_collinear
  have hmem : ∀ n : ℕ, T^[n] x ∈ focalEllipse (Q 0) (Q 1) ((dist (Q 0) x + dist (Q 1) x) / 2) :=
    fun n ↦ by
      rw [← focalEllipseThrough_def]
      exact iterate_outerLengthBilliard_mem_focalEllipseThrough_twoGon Q hx n
  have hfa : dist (Q 0) (Q 1) < 2 * ((dist (Q 0) x + dist (Q 1) x) / 2) := by
    linarith [dist_lt_dist_add_dist_of_not_collinear hx]
  have hstep_pos : ∀ y : Plane,
      (0 < areaForm (Q 1 - Q 0) (y - Q 0) →
        Sbtw ℝ y (Q 0) (T y) ∧ areaForm (Q 1 - Q 0) (T y - Q 0) < 0) ∧
      (areaForm (Q 1 - Q 0) (y - Q 0) < 0 →
        Sbtw ℝ y (Q 1) (T y) ∧ 0 < areaForm (Q 1 - Q 0) (T y - Q 0)) :=
    sbtw_outerLengthBilliard_twoGon_step Q
  rcases lt_or_gt_of_ne (not_collinear_triple_iff_areaForm_ne_zero.mp hx) with hneg | hpos
  · have halt : ∀ k : ℕ,
        areaForm (Q 1 - Q 0) (T^[2 * k] x - Q 0) < 0 ∧
        0 < areaForm (Q 1 - Q 0) (T^[2 * k + 1] x - Q 0) ∧
        Sbtw ℝ (T^[2 * k] x) (Q 1) (T^[2 * k + 1] x) ∧
        Sbtw ℝ (T^[2 * k + 1] x) (Q 0) (T^[2 * k + 2] x) := by
      intro k; induction k with
      | zero =>
        obtain ⟨hs0, hpos0⟩ := (hstep_pos x).2 hneg
        obtain ⟨hs1, -⟩ := (hstep_pos (T x)).1 hpos0
        exact ⟨hneg, hpos0, hs0, hs1⟩
      | succ k ih =>
        have hstep1 : T (T^[2 * k + 1] x) = T^[2 * k + 2] x :=
          (Function.iterate_succ_apply' T (2 * k + 1) x).symm
        have hstep2 : T (T^[2 * k + 2] x) = T^[2 * k + 3] x :=
          (Function.iterate_succ_apply' T (2 * k + 2) x).symm
        have hstep3 : T (T^[2 * k + 3] x) = T^[2 * k + 4] x :=
          (Function.iterate_succ_apply' T (2 * k + 3) x).symm
        have h2k2_neg : areaForm (Q 1 - Q 0) (T^[2 * k + 2] x - Q 0) < 0 := by
          rw [← hstep1]; exact ((hstep_pos (T^[2 * k + 1] x)).1 ih.2.1).2
        obtain ⟨hs0, hpos0⟩ := (hstep_pos (T^[2 * k + 2] x)).2 h2k2_neg
        rw [hstep2] at hs0 hpos0
        obtain ⟨hs1, -⟩ := (hstep_pos (T^[2 * k + 3] x)).1 hpos0
        rw [hstep3] at hs1
        exact ⟨h2k2_neg, hpos0, hs0, hs1⟩
    rw [← focalMajorAxis_comm (Q 0) (Q 1)]
    exact tendsto_infDist_focalMajorAxis_of_alternating_sbtw (Q 1) (Q 0)
      (ne_of_not_collinear_triple hx).symm (by rwa [dist_comm]) (fun n ↦ T^[n] x)
      (fun n ↦ by simpa [mem_focalEllipse_iff, add_comm] using hmem n)
      (fun n ↦ not_collinear_twoGon_swap (hiter_nc n))
      (fun k ↦ (halt k).2.2.1) (fun k ↦ (halt k).2.2.2)
  · have halt : ∀ k : ℕ,
        0 < areaForm (Q 1 - Q 0) (T^[2 * k] x - Q 0) ∧
        areaForm (Q 1 - Q 0) (T^[2 * k + 1] x - Q 0) < 0 ∧
        Sbtw ℝ (T^[2 * k] x) (Q 0) (T^[2 * k + 1] x) ∧
        Sbtw ℝ (T^[2 * k + 1] x) (Q 1) (T^[2 * k + 2] x) := by
      intro k; induction k with
      | zero =>
        obtain ⟨hs0, hneg0⟩ := (hstep_pos x).1 hpos
        obtain ⟨hs1, -⟩ := (hstep_pos (T x)).2 hneg0
        exact ⟨hpos, hneg0, hs0, hs1⟩
      | succ k ih =>
        have hstep1 : T (T^[2 * k + 1] x) = T^[2 * k + 2] x :=
          (Function.iterate_succ_apply' T (2 * k + 1) x).symm
        have hstep2 : T (T^[2 * k + 2] x) = T^[2 * k + 3] x :=
          (Function.iterate_succ_apply' T (2 * k + 2) x).symm
        have hstep3 : T (T^[2 * k + 3] x) = T^[2 * k + 4] x :=
          (Function.iterate_succ_apply' T (2 * k + 3) x).symm
        have h2k2_pos : 0 < areaForm (Q 1 - Q 0) (T^[2 * k + 2] x - Q 0) := by
          rw [← hstep1]; exact ((hstep_pos (T^[2 * k + 1] x)).2 ih.2.1).2
        obtain ⟨hs0, hneg0⟩ := (hstep_pos (T^[2 * k + 2] x)).1 h2k2_pos
        rw [hstep2] at hs0 hneg0
        obtain ⟨hs1, -⟩ := (hstep_pos (T^[2 * k + 3] x)).2 hneg0
        rw [hstep3] at hs1
        exact ⟨h2k2_pos, hneg0, hs0, hs1⟩
    exact tendsto_infDist_focalMajorAxis_of_alternating_sbtw (Q 0) (Q 1)
      (ne_of_not_collinear_triple hx) hfa (fun n ↦ T^[n] x) hmem hiter_nc
      (fun k ↦ (halt k).2.2.1) (fun k ↦ (halt k).2.2.2)

/-- **Reverse attraction to the major axis** (`prop:2-gon`, `fourth_polygons.tex:234-235`): for any
2-gon `Q` and point `x` not collinear with `{Q 0, Q 1}`, the reverse orbit `(twoGonInverse Q)^[n] x`
converges in distance to `focalMajorAxis (Q 0) (Q 1)`. -/
theorem tendsto_infDist_focalMajorAxis_twoGonInverse (Q : Polygon Plane 2) {x : Plane}
    (hx : ¬ Collinear ℝ ({Q 0, Q 1, x} : Set Plane)) :
    Tendsto (fun n ↦ Metric.infDist ((twoGonInverse Q)^[n] x)
      (focalMajorAxis (Q 0) (Q 1) : Set Plane)) atTop (𝓝 0) := by
  set S := twoGonInverse Q
  have hiter_nc : ∀ n : ℕ, ¬ Collinear ℝ ({Q 0, Q 1, S^[n] x} : Set Plane) := fun n ↦ by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact not_collinear_twoGonInverse Q ih
  have hmem : ∀ n : ℕ, S^[n] x ∈ focalEllipse (Q 0) (Q 1) ((dist (Q 0) x + dist (Q 1) x) / 2) :=
    fun n ↦ by
      rw [← focalEllipseThrough_def]
      exact iterate_twoGonInverse_mem_focalEllipseThrough Q hx n
  have hfa : dist (Q 0) (Q 1) < 2 * ((dist (Q 0) x + dist (Q 1) x) / 2) := by
    linarith [dist_lt_dist_add_dist_of_not_collinear hx]
  rcases lt_or_gt_of_ne (not_collinear_triple_iff_areaForm_ne_zero.mp hx) with hneg | hpos
  · have halt : ∀ k : ℕ,
        areaForm (Q 1 - Q 0) (S^[2 * k] x - Q 0) < 0 ∧
        0 < areaForm (Q 1 - Q 0) (S^[2 * k + 1] x - Q 0) ∧
        Sbtw ℝ (S^[2 * k] x) (Q 0) (S^[2 * k + 1] x) ∧
        Sbtw ℝ (S^[2 * k + 1] x) (Q 1) (S^[2 * k + 2] x) := by
      intro k; induction k with
      | zero =>
        obtain ⟨hs0, hpos0⟩ := (sbtw_twoGonInverse_step Q hx).2 hneg
        obtain ⟨hs1, -⟩ := (sbtw_twoGonInverse_step Q (hiter_nc 1)).1 hpos0
        exact ⟨hneg, hpos0, hs0, hs1⟩
      | succ k ih =>
        have hstep1 : S (S^[2 * k + 1] x) = S^[2 * k + 2] x :=
          (Function.iterate_succ_apply' S (2 * k + 1) x).symm
        have hstep2 : S (S^[2 * k + 2] x) = S^[2 * k + 3] x :=
          (Function.iterate_succ_apply' S (2 * k + 2) x).symm
        have hstep3 : S (S^[2 * k + 3] x) = S^[2 * k + 4] x :=
          (Function.iterate_succ_apply' S (2 * k + 3) x).symm
        dsimp only [S] at hstep1 hstep2 hstep3
        have h2k2_neg : areaForm (Q 1 - Q 0) (S^[2 * k + 2] x - Q 0) < 0 := by
          rw [← hstep1]; exact ((sbtw_twoGonInverse_step Q (hiter_nc (2 * k + 1))).1 ih.2.1).2
        obtain ⟨hs0, hpos0⟩ := (sbtw_twoGonInverse_step Q (hiter_nc (2 * k + 2))).2 h2k2_neg
        rw [hstep2] at hs0 hpos0
        obtain ⟨hs1, -⟩ := (sbtw_twoGonInverse_step Q (hiter_nc (2 * k + 3))).1 hpos0
        rw [hstep3] at hs1
        exact ⟨h2k2_neg, hpos0, hs0, hs1⟩
    exact tendsto_infDist_focalMajorAxis_of_alternating_sbtw (Q 0) (Q 1)
      (ne_of_not_collinear_triple hx) hfa (fun n ↦ S^[n] x) hmem hiter_nc
      (fun k ↦ (halt k).2.2.1) (fun k ↦ (halt k).2.2.2)
  · have halt : ∀ k : ℕ,
        0 < areaForm (Q 1 - Q 0) (S^[2 * k] x - Q 0) ∧
        areaForm (Q 1 - Q 0) (S^[2 * k + 1] x - Q 0) < 0 ∧
        Sbtw ℝ (S^[2 * k] x) (Q 1) (S^[2 * k + 1] x) ∧
        Sbtw ℝ (S^[2 * k + 1] x) (Q 0) (S^[2 * k + 2] x) := by
      intro k; induction k with
      | zero =>
        obtain ⟨hs0, hneg0⟩ := (sbtw_twoGonInverse_step Q hx).1 hpos
        obtain ⟨hs1, -⟩ := (sbtw_twoGonInverse_step Q (hiter_nc 1)).2 hneg0
        exact ⟨hpos, hneg0, hs0, hs1⟩
      | succ k ih =>
        have hstep1 : S (S^[2 * k + 1] x) = S^[2 * k + 2] x :=
          (Function.iterate_succ_apply' S (2 * k + 1) x).symm
        have hstep2 : S (S^[2 * k + 2] x) = S^[2 * k + 3] x :=
          (Function.iterate_succ_apply' S (2 * k + 2) x).symm
        have hstep3 : S (S^[2 * k + 3] x) = S^[2 * k + 4] x :=
          (Function.iterate_succ_apply' S (2 * k + 3) x).symm
        dsimp only [S] at hstep1 hstep2 hstep3
        have h2k2_pos : 0 < areaForm (Q 1 - Q 0) (S^[2 * k + 2] x - Q 0) := by
          rw [← hstep1]; exact ((sbtw_twoGonInverse_step Q (hiter_nc (2 * k + 1))).2 ih.2.1).2
        obtain ⟨hs0, hneg0⟩ := (sbtw_twoGonInverse_step Q (hiter_nc (2 * k + 2))).1 h2k2_pos
        rw [hstep2] at hs0 hneg0
        obtain ⟨hs1, -⟩ := (sbtw_twoGonInverse_step Q (hiter_nc (2 * k + 3))).2 hneg0
        rw [hstep3] at hs1
        exact ⟨h2k2_pos, hneg0, hs0, hs1⟩
    rw [← focalMajorAxis_comm (Q 0) (Q 1)]
    exact tendsto_infDist_focalMajorAxis_of_alternating_sbtw (Q 1) (Q 0)
      (ne_of_not_collinear_triple hx).symm (by rwa [dist_comm]) (fun n ↦ S^[n] x)
      (fun n ↦ by simpa [mem_focalEllipse_iff, add_comm] using hmem n)
      (fun n ↦ not_collinear_twoGon_swap (hiter_nc n))
      (fun k ↦ (halt k).2.2.1) (fun k ↦ (halt k).2.2.2)

end Papers.arxiv_2510_11869
