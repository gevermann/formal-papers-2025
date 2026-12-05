module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Kenderov, Oleg Mushkarov, Nikolai
   Nikolov, "A Generalization of a Classical Geometric Extremum Problem", arXiv:2506.07252,
   https://arxiv.org/abs/2506.07252. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2506_07252.PlaneReductions

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Planar Strip and Angle Reduction Lemmas

This module collects the planar parallel-strip and angle-section reduction lemmas in `E2` used
across Section 3 and Section 4 of Kenderov, Mushkarov, and Nikolov (`arXiv:2506.07252`):

- Trapezoid interior containment `trapezoid_midpoint_mem_interior`.
- Strip perpendicularity at local minima (`strip_localMin_interior_perp`,
  `strip_localMin_exterior_perp`) and at smooth local maxima with parallel tangents
  (`strip_smooth_localMax_interior_perp`, `strip_smooth_localMax_exterior_perp`).
- Impossibility of local maxima when two parallel boundary segments surround the chord endpoints
  (`interior_segments_no_localMax`, `exterior_segments_no_localMax`).
- Angle-section impossibility (`interior_angle_no_localMax`), acuteness from exterior CPP
  (`angle_exterior_cpp_acute`), and exterior angle CPP + acuteness transfer
  (`exterior_angle_localMax_cpp`).
-/

public section

open Set Filter Topology
open scoped Real InnerProductSpace

namespace Papers.arxiv_2506_07252

/-! ### Shared planar line-ray and trapezoid helpers -/

section PlanarHelpers

private lemma smul_unitDir_zero_sa (r : ℝ) : r • unitDir 0 = !₂[r, 0] := by
  ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one]

private lemma e2_ortho_decomp_sa {e : E2} (he : ‖e‖ = 1) (w : E2) :
    w = ⟪e, w⟫_ℝ • e + ⟪rot90 e, w⟫_ℝ • rot90 e := by
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h1 : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    linarith [sq (e 0), sq (e 1)]
  ext i; fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, rot90_apply_zero, rot90_apply_one, Fin.zero_eta]
    conv_lhs => rw [← mul_one (w 0), ← he_sq]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, rot90_apply_zero, rot90_apply_one, Fin.mk_one]
    conv_lhs => rw [← mul_one (w 1), ← he_sq]
    ring

private lemma unit_perp_pos0 {v : E2} (hv1 : v 1 ≠ 0) :
    ∃ n : E2, ‖n‖ = 1 ∧ 0 < n 0 ∧ ⟪n, v⟫_ℝ = 0 := by
  set w : E2 := if 0 < (rot90 v) 0 then rot90 v else -rot90 v
  have hw0 : 0 < w 0 := by
    dsimp [w]; split_ifs with hp
    · exact hp
    · have hne : (rot90 v) 0 ≠ 0 := by rw [rot90_apply_zero]; exact neg_ne_zero.mpr hv1
      simp only [PiLp.neg_apply]; linarith [lt_of_le_of_ne (not_lt.mp hp) hne]
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw0
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_norm_pos.le),
      inv_mul_cancel₀ hw_norm_pos.ne']
  · simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.mpr hw_norm_pos) hw0
  · rw [inner_smul_left, conj_trivial]
    have hrot : ⟪w, v⟫_ℝ = 0 := by dsimp [w]; split_ifs <;> simp
    rw [hrot, mul_zero]

private lemma line_ray_inter_eq {r₀ : ℝ} {n v : E2} (hn : ‖n‖ = 1) (hn0 : 0 < n 0)
    (hvn : ⟪n, v⟫_ℝ = 0) (hv_ne : v ≠ 0) :
    let α := Complex.arg ⟨n 0, n 1⟩
    let d := r₀ * n 0
    α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
    unitDir α = n ∧
    (∀ φ : ℝ, φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      let s := polarLineRadius d (φ - α)
      ⟪n, s • unitDir φ - !₂[r₀, 0]⟫_ℝ = 0 ∧
      ∃ c : ℝ, s • unitDir φ = !₂[r₀, 0] + c • v) ∧
    ContinuousAt (fun φ ↦ ⟪rot90 n, polarLineRadius d (φ - α) • unitDir φ - !₂[r₀, 0]⟫_ℝ /
      ⟪rot90 n, v⟫_ℝ) 0 ∧
    ⟪rot90 n, polarLineRadius d (0 - α) • unitDir 0 - !₂[r₀, 0]⟫_ℝ / ⟪rot90 n, v⟫_ℝ = 0 := by
  intro α d
  have hsq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have h1 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    linarith [sq (n 0), sq (n 1)]
  have hz_norm : ‖(⟨n 0, n 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]; linarith
  have hz_ne : (⟨n 0, n 1⟩ : ℂ) ≠ 0 := fun h0 ↦ by simp [h0] at hz_norm
  have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < (⟨n 0, n 1⟩ : ℂ).re from hn0))
  have hα_mem : α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
    rw [abs_lt] at harg; exact ⟨by linarith [harg.1], harg.2⟩
  have hα_dir : unitDir α = n := by
    ext i; fin_cases i
    · simpa [α, unitDir_apply_zero, hz_norm] using Complex.cos_arg hz_ne
    · simpa [α, unitDir_apply_one, hz_norm] using Complex.sin_arg ⟨n 0, n 1⟩
  have hcos_α : Real.cos α = n 0 := by rw [← unitDir_apply_zero α, hα_dir]
  have h_orth : ∀ φ : ℝ, φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      ⟪n, polarLineRadius d (φ - α) • unitDir φ - !₂[r₀, 0]⟫_ℝ = 0 := by
    intro φ hφ
    have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
    have hn_r0 : ⟪n, !₂[r₀, 0]⟫_ℝ = d := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      dsimp [d]; ring
    rw [inner_sub_right, inner_smul_right, hn_r0, ← hα_dir, inner_unitDir,
      show α - φ = -(φ - α) by ring, Real.cos_neg, polarLineRadius_def, mul_assoc,
      inv_mul_cancel₀ hcos_pos.ne', mul_one, sub_self]
  have h0_mem : 0 - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hα_mem.2], by linarith [hα_mem.1]⟩
  have h0_eq : polarLineRadius d (0 - α) • unitDir 0 = !₂[r₀, 0] := by
    rw [polarLineRadius_def, zero_sub, Real.cos_neg, hcos_α, show d = r₀ * n 0 from rfl,
      mul_assoc, mul_inv_cancel₀ hn0.ne', mul_one, smul_unitDir_zero_sa]
  refine ⟨hα_mem, hα_dir, fun φ hφ ↦ ⟨h_orth φ hφ, ?_⟩, ?_, ?_⟩
  · have hn_ne : n ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨c, hc⟩ := (inner_eq_zero_iff_rot90 hn_ne).mp (h_orth φ hφ)
    obtain ⟨t, ht⟩ := (inner_eq_zero_iff_rot90 hn_ne).mp hvn
    have ht0 : t ≠ 0 := by rintro rfl; exact hv_ne (by simpa using ht)
    refine ⟨c / t, eq_add_of_sub_eq' ?_⟩
    rw [hc, ht, smul_smul, div_mul_cancel₀ _ ht0]
  · have hsub_c : ContinuousAt (fun φ : ℝ ↦ φ - α) 0 := continuousAt_id.sub continuousAt_const
    have hcont_rad : ContinuousAt (fun φ ↦ polarLineRadius d (φ - α)) 0 :=
      ContinuousAt.comp (f := fun φ : ℝ ↦ φ - α) (x := 0)
        (lemma_L1_deriv h0_mem).continuousAt hsub_c
    have hcont_unit : ContinuousAt unitDir 0 := by
      have hcu : unitDir = fun φ ↦ Real.cos φ • unitDir 0 + Real.sin φ • rot90 (unitDir 0) := by
        funext φ; ext i; fin_cases i <;>
          simp [unitDir_apply_zero, unitDir_apply_one, Real.cos_zero, Real.sin_zero]
      rw [hcu]; fun_prop
    exact ((continuousAt_const.inner ((hcont_rad.smul hcont_unit).sub continuousAt_const)).div_const
      _).congr (Eventually.of_forall fun _ ↦ rfl)
  · rw [h0_eq, sub_self, inner_zero_right, zero_div]

private lemma line_ray_inter_coeff {r₀ : ℝ} {n v : E2} (hn : ‖n‖ = 1) (hn0 : 0 < n 0)
    (hvn : ⟪n, v⟫_ℝ = 0) (hv_ne : v ≠ 0) :
    let α := Complex.arg ⟨n 0, n 1⟩
    let d := r₀ * n 0
    ∃ c : ℝ → ℝ, ContinuousAt c 0 ∧ c 0 = 0 ∧
      ∀ φ : ℝ, φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
        polarLineRadius d (φ - α) • unitDir φ = !₂[r₀, 0] + c φ • v := by
  intro α d
  obtain ⟨_, _, hray, hc_cont, hc_0⟩ := line_ray_inter_eq (r₀ := r₀) hn hn0 hvn hv_ne
  have hrot_v : ⟪rot90 n, v⟫_ℝ ≠ 0 := fun h0 ↦ by
    obtain ⟨t, ht⟩ := (inner_rot90_eq_zero_iff (by rintro rfl; simp at hn : n ≠ 0)).mp h0
    have h1 : ⟪n, v⟫_ℝ = t := by
      rw [ht, inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    rw [hvn] at h1; exact hv_ne (by simp [ht, ← h1])
  refine ⟨fun φ ↦ ⟪rot90 n, polarLineRadius d (φ - α) • unitDir φ - !₂[r₀, 0]⟫_ℝ /
      ⟪rot90 n, v⟫_ℝ, hc_cont, hc_0, fun φ hφ ↦ ?_⟩
  rcases (hray φ hφ).2 with ⟨c', hc'⟩
  have h1 := congr_arg (⟪rot90 n, · - !₂[r₀, 0]⟫_ℝ) hc'
  simp only [add_sub_cancel_left, inner_smul_right] at h1
  dsimp only [d, α] at h1 ⊢
  rw [h1, mul_div_cancel_right₀ _ hrot_v]
  exact hc'

lemma trapezoid_midpoint_mem_interior {S : Set E2} (hS : Convex ℝ S) {rA rB t₁ t₂ : ℝ}
    (hne : rA ≠ rB) {v : E2} (hv : v 1 ≠ 0) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsegA : ∀ t ∈ Icc (-t₁) t₁, !₂[rA, 0] + t • v ∈ S)
    (hsegB : ∀ t ∈ Icc (-t₂) t₂, !₂[rB, 0] + t • v ∈ S) :
    !₂[(rA + rB) / 2, 0] ∈ interior S := by
  set t₀ : ℝ := min t₁ t₂
  have ht₀ : 0 < t₀ := lt_min ht₁ ht₂
  set s_fn : E2 → ℝ := fun X ↦ (rA - (X 0 - (X 1 / v 1) * v 0)) / (rA - rB)
  set t_fn : E2 → ℝ := fun X ↦ X 1 / v 1
  set M : E2 := !₂[(rA + rB) / 2, 0]
  have hM_s : s_fn M = 1 / 2 := by
    dsimp [s_fn, M]
    rw [zero_div, zero_mul, sub_zero]
    field_simp [sub_ne_zero.mpr hne]; ring
  have hM_t : t_fn M = 0 := by
    dsimp [t_fn, M]; rw [zero_div]
  have hs_cont : ContinuousAt s_fn M := by
    have h0 : ContinuousAt (fun X : E2 ↦ X 0) M :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).continuousAt
    have h1 : ContinuousAt (fun X : E2 ↦ X 1) M :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).continuousAt
    exact ((continuousAt_const.sub (h0.sub ((h1.div_const _).mul continuousAt_const))).div_const
      _).congr (Eventually.of_forall fun _ ↦ rfl)
  have ht_cont : ContinuousAt t_fn M :=
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).continuousAt.div_const _).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hev : ∀ᶠ X in 𝓝 M, X ∈ S := by
    filter_upwards
      [hs_cont.eventually (Ioo_mem_nhds (show (0 : ℝ) < s_fn M by linarith [hM_s])
        (show s_fn M < 1 by linarith [hM_s])),
       ht_cont.eventually (Ioo_mem_nhds (show -t₀ < t_fn M by linarith [hM_t])
        (show t_fn M < t₀ by linarith [hM_t]))] with
      X hs_mem ht_mem
    have hX_eq : X =
        (1 - s_fn X) • (!₂[rA, 0] + t_fn X • v) + s_fn X • (!₂[rB, 0] + t_fn X • v) := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero]
        dsimp [s_fn, t_fn]
        field_simp [sub_ne_zero.mpr hne, hv]; ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        dsimp [t_fn]; field_simp [hv]; ring
    rw [hX_eq]
    have ht1_mem : t_fn X ∈ Icc (-t₁) t₁ :=
      ⟨by linarith [ht_mem.1, min_le_left t₁ t₂], by linarith [ht_mem.2, min_le_left t₁ t₂]⟩
    have ht2_mem : t_fn X ∈ Icc (-t₂) t₂ :=
      ⟨by linarith [ht_mem.1, min_le_right t₁ t₂], by linarith [ht_mem.2, min_le_right t₁ t₂]⟩
    exact hS (hsegA _ ht1_mem) (hsegB _ ht2_mem) (by linarith [hs_mem.2]) hs_mem.1.le (by ring)
  exact mem_interior_iff_mem_nhds.mpr hev

private lemma exterior_endpoints_pos_ray_near {C₂ : Set E2}
    (h0_not : (0 : E2) ∉ C₂) {rA rB : ℝ} (hrBA : rB < rA)
    (h0_dom : (0 : ℝ) ∈ interior (exteriorChordDomain C₂ 0))
    (hfar : exteriorFarEndpoint C₂ 0 0 = !₂[rA, 0])
    (hnear : exteriorNearEndpoint C₂ 0 0 = !₂[rB, 0])
    (hmeet : (segment ℝ !₂[rA, 0] !₂[rB, 0] ∩ interior C₂).Nonempty) :
    ∃ rM : ℝ, rB < rM ∧ rM < rA ∧
      ∀ᶠ φ in 𝓝 (0 : ℝ), φ ∈ exteriorChordDomain C₂ 0 ∧
        rM • unitDir φ ∈ interior C₂ ∧
        exteriorFarEndpoint C₂ 0 φ = dist (0 : E2) (exteriorFarEndpoint C₂ 0 φ) • unitDir φ ∧
        exteriorNearEndpoint C₂ 0 φ = dist (0 : E2) (exteriorNearEndpoint C₂ 0 φ) • unitDir φ ∧
        exteriorChordLength C₂ 0 φ =
          dist (0 : E2) (exteriorFarEndpoint C₂ 0 φ) -
          dist (0 : E2) (exteriorNearEndpoint C₂ 0 φ) := by
  rcases hmeet with ⟨M, hM_seg, hM_int⟩
  rw [segment_eq_image] at hM_seg
  obtain ⟨t, ht, hM_eq⟩ := hM_seg
  dsimp only at hM_eq
  set rM : ℝ := (1 - t) * rA + t * rB
  have hM_vec : M = rM • unitDir 0 := by
    rw [← hM_eq, ← smul_unitDir_zero_sa rA, ← smul_unitDir_zero_sa rB]
    dsimp [rM]; module
  obtain ⟨_, hseg0, _⟩ := exteriorEndpoints_spec (interior_subset h0_dom)
  rw [hfar, hnear, ← smul_unitDir_zero_sa rA, ← smul_unitDir_zero_sa rB] at hseg0
  have hray_out : ∀ {s : ℝ}, (s < rB ∨ rA < s) → s • unitDir 0 ∉ C₂ := fun {s} hs hmem ↦ by
    have hm := (Set.ext_iff.mp hseg0 (s • unitDir 0)).mp
      ⟨mem_rayLine_iff.mpr ⟨s, (zero_add _).symm⟩, hmem⟩
    rcases hm with ⟨a, b, ha, hb, hab, heq⟩
    have hd := congr_arg (⟪unitDir 0, ·⟫_ℝ) heq
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDir,
      one_pow, mul_one] at hd
    have h1 : b * rB ≤ b * rA := mul_le_mul_of_nonneg_left hrBA.le hb
    have h2 : a * rB ≤ a * rA := mul_le_mul_of_nonneg_left hrBA.le ha
    have h3 : a * rA + b * rA = rA := by rw [← add_mul, hab, one_mul]
    have h4 : a * rB + b * rB = rB := by rw [← add_mul, hab, one_mul]
    rcases hs with hlt | hgt <;> linarith
  have hrM_ltA : rM < rA := by
    by_contra hge; push Not at hge
    have h1 : t = 0 := by nlinarith [ht.1, ht.2, hrBA]
    have hMA : M = rA • unitDir 0 := by rw [hM_vec]; dsimp [rM]; rw [h1]; ring_nf
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp (hMA ▸ hM_int))
    exact hray_out (Or.inr (lt_add_of_pos_right rA (half_pos hε))) (hball (by
      rw [Metric.mem_ball, dist_eq_norm, show (rA + ε / 2) • unitDir 0 - rA • unitDir 0 =
        (ε / 2) • unitDir 0 by module, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]; linarith))
  have hrB_ltM : rB < rM := by
    by_contra hle; push Not at hle
    have h1 : t = 1 := by nlinarith [ht.1, ht.2, hrBA]
    have hMB : M = rB • unitDir 0 := by rw [hM_vec]; dsimp [rM]; rw [h1]; ring_nf
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp (hMB ▸ hM_int))
    set δ := min (ε / 2) ((rA - rB) / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    exact hray_out (s := rB - δ) (Or.inl (by linarith)) (hball (by
      rw [Metric.mem_ball, dist_eq_norm, show (rB - δ) • unitDir 0 - rB • unitDir 0 =
        (-δ) • unitDir 0 by module, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos hδ]; linarith [min_le_left (ε / 2) ((rA - rB) / 2)]))
  have hrM_pos : 0 < rM := by
    have hM_seg' : rM • unitDir 0 ∈ segment ℝ (rA • unitDir 0) (rB • unitDir 0) :=
      hseg0 ▸ ⟨mem_rayLine_iff.mpr ⟨rM, (zero_add _).symm⟩,
        by rw [← hM_vec]; exact interior_subset hM_int⟩
    have hrB_pos : 0 < rB := by
      have hb_seg : rB • unitDir 0 ∈ segment ℝ 0 (rA • unitDir 0) := by
        have hs := (exteriorEndpoints_spec (interior_subset h0_dom)).2.2
        rwa [hfar, hnear, ← smul_unitDir_zero_sa rA, ← smul_unitDir_zero_sa rB] at hs
      rw [segment_eq_image] at hb_seg
      rcases hb_seg with ⟨u, hu, hu_eq⟩
      dsimp only at hu_eq
      have hd := congr_arg (⟪unitDir 0, ·⟫_ℝ) hu_eq
      simp only [smul_zero, zero_add, inner_smul_right, real_inner_self_eq_norm_sq,
        norm_unitDir, one_pow, mul_one] at hd
      have hu0 : u ≠ 0 := by
        rintro rfl; exact h0_not (by
          have hBC : !₂[rB, 0] ∈ C₂ := by
            rw [← smul_unitDir_zero_sa rB]
            exact (hseg0 ▸ right_mem_segment ℝ _ _).2
          rw [smul_zero, zero_add, zero_smul] at hu_eq
          rwa [← smul_unitDir_zero_sa rB, ← hu_eq] at hBC)
      have hu_pos : 0 < u := lt_of_le_of_ne hu.1 hu0.symm
      by_contra hrB_le; push Not at hrB_le
      have h1 : (1 - u) * rA = rA - rB := by linarith
      have hpos : 0 < (1 - u) * rA := by linarith
      have hrA_pos : 0 < rA := by nlinarith [hu.2]
      nlinarith
    linarith
  have hcont_ray : Continuous (fun φ : ℝ ↦ rM • unitDir φ) := by
    have hcu : unitDir = fun φ ↦ Real.cos φ • unitDir 0 + Real.sin φ • rot90 (unitDir 0) := by
      funext φ; ext i; fin_cases i <;>
        simp [unitDir_apply_zero, unitDir_apply_one, Real.cos_zero, Real.sin_zero]
    rw [hcu]; fun_prop
  refine ⟨rM, hrB_ltM, hrM_ltA, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp h0_dom,
    hcont_ray.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hM_vec ▸ hM_int))] with
    φ hφ hMφ
  obtain ⟨hABφ, hsegφ, hB_segφ⟩ := exteriorEndpoints_spec hφ
  set Aφ := exteriorFarEndpoint C₂ 0 φ
  set Bφ := exteriorNearEndpoint C₂ 0 φ
  have hA_ray : Aφ ∈ rayLine (0 : E2) φ := (hsegφ ▸ left_mem_segment ℝ Aφ Bφ).1
  obtain ⟨tA, htA⟩ := mem_rayLine_iff.mp hA_ray
  rw [zero_add] at htA
  rw [segment_eq_image] at hB_segφ
  obtain ⟨s, hs, hB_eq⟩ := hB_segφ
  dsimp only at hB_eq
  have hB_smul : Bφ = (s * tA) • unitDir φ := by rw [← hB_eq, htA, smul_zero, zero_add, smul_smul]
  have hM_segφ : rM • unitDir φ ∈ segment ℝ Aφ Bφ :=
    hsegφ ▸ ⟨mem_rayLine_iff.mpr ⟨rM, (zero_add _).symm⟩, interior_subset hMφ⟩
  rw [segment_eq_image] at hM_segφ
  obtain ⟨u, hu, hu_eq⟩ := hM_segφ
  dsimp only at hu_eq
  have hd := congr_arg (⟪unitDir φ, ·⟫_ℝ) hu_eq
  rw [htA, hB_smul, show (1 - u) • (tA • unitDir φ) + u • ((s * tA) • unitDir φ) =
    ((1 - u + u * s) * tA) • unitDir φ by module, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_unitDir, one_pow, mul_one, mul_one] at hd
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact h0_not (by
      have hBC : Bφ ∈ C₂ := (hsegφ ▸ right_mem_segment ℝ Aφ Bφ).2
      rwa [hB_smul, zero_mul, zero_smul] at hBC)
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 hs0.symm
  have hcomb_pos : 0 < 1 - u + u * s := by
    rcases hu.2.lt_or_eq with hlt | rfl
    · nlinarith [mul_nonneg hu.1 hs_pos.le]
    · linarith
  have htA_pos : 0 < tA := by nlinarith
  have hdistA : dist (0 : E2) Aφ = tA := by
    rw [htA, dist_zero_left, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
      abs_of_pos htA_pos]
  have hdistB : dist (0 : E2) Bφ = s * tA := by
    rw [hB_smul, dist_zero_left, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos hs_pos htA_pos)]
  exact ⟨hφ, hMφ, by rw [hdistA, htA], by rw [hdistB, hB_smul],
    by rw [exteriorChordLength_def, hdistA, hdistB]⟩

end PlanarHelpers

/-! ### Parallel-strip perpendicularity for local minima and smooth local maxima -/

section StripReductions

private lemma convexChordLength_eq_add_radii_sa {C₂ : Set E2}
    (h0_int : (0 : E2) ∈ interior C₂) {φ : ℝ} (hφ : φ ∈ finiteChordSet C₂ 0) :
    convexChordLength C₂ 0 φ = chordForwardRadius C₂ 0 φ + chordBackwardRadius C₂ 0 φ := by
  have hr₁ := chordForwardRadius_pos h0_int hφ
  have hr₂ := chordBackwardRadius_pos h0_int hφ
  have hcl : convexChordLength C₂ 0 φ =
      dist (chordForwardEndpoint C₂ 0 φ) (chordBackwardEndpoint C₂ 0 φ) := rfl
  have hfwd_def : chordForwardEndpoint C₂ 0 φ = 0 + chordForwardRadius C₂ 0 φ • unitDir φ := rfl
  have hbwd_def : chordBackwardEndpoint C₂ 0 φ = 0 - chordBackwardRadius C₂ 0 φ • unitDir φ := rfl
  rw [hcl, hfwd_def, hbwd_def, dist_eq_norm, zero_add, zero_sub, sub_neg_eq_add, ← add_smul,
    norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]

private lemma supporting_halfspace_cos_bound {C₂ : Set E2} {n₁ : E2} {r₀ α φ s sig : ℝ}
    (hn₁_dir : unitDir α = n₁)
    (hhalf : ∀ X ∈ C₂, ⟪sig • n₁, X - !₂[r₀, 0]⟫_ℝ ≤ 0)
    (hX : s • unitDir φ ∈ C₂) :
    sig * (s * Real.cos (φ - α) - r₀ * n₁ 0) ≤ 0 := by
  have hle := hhalf _ hX
  have hn_r0 : ⟪n₁, !₂[r₀, 0]⟫_ℝ = r₀ * n₁ 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    ring
  rw [inner_smul_left, conj_trivial, inner_sub_right, inner_smul_right, hn_r0, ← hn₁_dir,
    inner_unitDir, show α - φ = -(φ - α) by ring, Real.cos_neg, hn₁_dir] at hle
  exact hle

private lemma interior_radius_le_of_supporting {C₂ : Set E2} {n₁ : E2} {r₀ α : ℝ}
    (hn₁_dir : unitDir α = n₁)
    (hhalf : ∀ X ∈ C₂, ⟪n₁, X - !₂[r₀, 0]⟫_ℝ ≤ 0) {φ r : ℝ}
    (hφ : φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (hX : r • unitDir φ ∈ C₂) :
    r ≤ polarLineRadius (r₀ * n₁ 0) (φ - α) := by
  have hcos : 0 < Real.cos (φ - α) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
  have hle := supporting_halfspace_cos_bound hn₁_dir (sig := 1)
    (fun X hXC ↦ by simpa only [one_smul] using hhalf X hXC) hX
  rw [polarLineRadius_def, le_mul_inv_iff₀ hcos]; linarith

private lemma backward_radius_le_of_supporting {C₂ : Set E2} {n₁ : E2} {r₀ α : ℝ}
    (hn₁_dir : unitDir α = n₁)
    (hhalf : ∀ X ∈ C₂, ⟪-n₁, X - !₂[r₀, 0]⟫_ℝ ≤ 0) {φ r : ℝ}
    (hφ : φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (hX : -(r • unitDir φ) ∈ C₂) :
    r ≤ polarLineRadius ((-r₀) * n₁ 0) (φ - α) := by
  have hcos : 0 < Real.cos (φ - α) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
  have hle := supporting_halfspace_cos_bound hn₁_dir (sig := -1)
    (fun X hXC ↦ by simpa only [neg_one_smul] using hhalf X hXC)
    (by rwa [neg_smul] : (-r) • unitDir φ ∈ C₂)
  rw [polarLineRadius_def, le_mul_inv_iff₀ hcos]; linarith

private lemma exterior_radius_ge_of_supporting {C₂ : Set E2} {n₁ : E2} {r₀ α : ℝ}
    (hn₁_dir : unitDir α = n₁)
    (hhalf : ∀ X ∈ C₂, ⟪-n₁, X - !₂[r₀, 0]⟫_ℝ ≤ 0) {φ r : ℝ}
    (hφ : φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (hX : r • unitDir φ ∈ C₂) :
    polarLineRadius (r₀ * n₁ 0) (φ - α) ≤ r := by
  have hcos : 0 < Real.cos (φ - α) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩
  have hle := supporting_halfspace_cos_bound hn₁_dir (sig := -1)
    (fun X hXC ↦ by simpa only [neg_one_smul] using hhalf X hXC) hX
  rw [polarLineRadius_def, mul_inv_le_iff₀ hcos]; linarith

private lemma polarLineRadius_deriv_zero_forces_alpha_zero {d α : ℝ} (hd : 0 < d)
    (hα : α ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    (hmin : IsLocalMin (fun φ ↦ polarLineRadius d (φ - α)) 0) : α = 0 := by
  have h0_mem : 0 - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hderiv : HasDerivAt (fun φ ↦ polarLineRadius d (φ - α))
      (polarLineRadius d (0 - α) * Real.tan (0 - α)) 0 := by
    convert (lemma_L1_deriv (d := d) h0_mem).comp 0 ((hasDerivAt_id (0 : ℝ)).sub_const α) using 1
    · rfl
    · ring
  have h0 := hmin.deriv_eq_zero
  rw [hderiv.deriv, mul_eq_zero] at h0
  have hpos : 0 < polarLineRadius d (0 - α) := polarLineRadius_pos hd h0_mem
  have htan0 : Real.tan (-α) = 0 := by simpa [zero_sub] using h0.resolve_left hpos.ne'
  rw [Real.tan_neg, neg_eq_zero, Real.tan_eq_sin_div_cos, div_eq_zero_iff] at htan0
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], hα.2⟩
  exact Real.sin_eq_zero_iff_of_lt_of_lt
    (by linarith [hα.1, Real.pi_pos]) (by linarith [hα.2, Real.pi_pos]) |>.mp
    (htan0.resolve_right hcos.ne')

lemma strip_localMin_interior_perp {C₂ : Set E2} (hC₂_closed : IsClosed C₂)
    (hC₂_conv : Convex ℝ C₂) (h0_int : (0 : E2) ∈ interior C₂)
    {rA rB : ℝ} (hrA : 0 < rA) (hrB : rB < 0)
    (hfin : (0 : ℝ) ∈ finiteChordSet C₂ 0)
    (hfwd : chordForwardEndpoint C₂ 0 0 = !₂[rA, 0])
    (hbwd : chordBackwardEndpoint C₂ 0 0 = !₂[rB, 0])
    (hmin : IsLocalMin (convexChordLength C₂ 0) 0)
    {v : E2} (hv_ne : v ≠ 0) (hn₁ : ∃ n₁ : E2, n₁ ≠ 0 ∧ ⟪n₁, v⟫_ℝ = 0 ∧
      ∀ X ∈ C₂, ⟪n₁, X - !₂[rA, 0]⟫_ℝ ≤ 0)
    (hn₂ : ∃ n₂ : E2, n₂ ≠ 0 ∧ ⟪n₂, v⟫_ℝ = 0 ∧ ∀ X ∈ C₂, ⟪n₂, X - !₂[rB, 0]⟫_ℝ ≤ 0) :
    ⟪unitDir 0, v⟫_ℝ = 0 := by
  rcases hn₁ with ⟨n₁, hn₁_ne, hn₁_v, hn₁_le⟩
  rcases hn₂ with ⟨n₂, hn₂_ne, hn₂_v, hn₂_le⟩
  obtain ⟨r₀, hr₀, hball0⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  have hinner_pos0 : ∀ {n : E2} {r : ℝ}, n ≠ 0 → (∀ X ∈ C₂, ⟪n, X - !₂[r, 0]⟫_ℝ ≤ 0) →
      0 < n 0 * r := by
    intro n r hn hle
    have hmem : (r₀ / (2 * ‖n‖)) • n ∈ C₂ := hball0 (by
      have hnorm : r₀ / (2 * ‖n‖) * ‖n‖ = r₀ / 2 := by field_simp [norm_ne_zero_iff.mpr hn]
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), hnorm]
      linarith)
    have h1 := hle _ hmem
    rw [inner_sub_right, inner_smul_right,
      show ⟪n, !₂[r, 0]⟫_ℝ = n 0 * r by
        simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring] at h1
    have hnn : 0 < (r₀ / (2 * ‖n‖)) * ⟪n, n⟫_ℝ :=
      mul_pos (div_pos hr₀ (mul_pos two_pos (norm_pos_iff.mpr hn))) (real_inner_self_pos.mpr hn)
    linarith
  have hn₁_0 : 0 < n₁ 0 := pos_of_mul_pos_left (hinner_pos0 hn₁_ne hn₁_le) hrA.le
  have hn₂_0 : n₂ 0 < 0 := by
    have h := hinner_pos0 hn₂_ne hn₂_le; nlinarith
  have hv1 : v 1 ≠ 0 := fun hv1 ↦ by
    have h0 : n₁ 0 * v 0 = 0 := by
      have h := hn₁_v
      rw [PiLp.inner_apply, Fin.sum_univ_two, hv1] at h
      simp only [RCLike.inner_apply, conj_trivial] at h; linarith
    have hv0 : v 0 = 0 := (mul_eq_zero.mp h0).resolve_left hn₁_0.ne'
    exact hv_ne (by ext i; fin_cases i <;> [exact hv0; exact hv1])
  set u₁ : E2 := ‖n₁‖⁻¹ • n₁
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn₁_ne)]
  have hu₁_0 : 0 < u₁ 0 := by
    simp only [u₁, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn₁_ne)) hn₁_0
  have hu₁_v : ⟪u₁, v⟫_ℝ = 0 := by rw [inner_smul_left, conj_trivial, hn₁_v, mul_zero]
  have hu₁_le : ∀ X ∈ C₂, ⟪u₁, X - !₂[rA, 0]⟫_ℝ ≤ 0 := fun X hX ↦ by
    rw [inner_smul_left, conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hn₁_le X hX)
  have hu₂_le : ∀ X ∈ C₂, ⟪-u₁, X - !₂[rB, 0]⟫_ℝ ≤ 0 := fun X hX ↦ by
    set c : ℝ := n₂ 0 / u₁ 0
    have hc : c < 0 := div_neg_of_neg_of_pos hn₂_0 hu₁_0
    have hn₂_eq : n₂ = c • u₁ := by
      have hdiff0 : (n₂ - c • u₁) 0 = 0 := by
        simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, c, div_mul_cancel₀ _ hu₁_0.ne']
      have hdiff_v : ⟪n₂ - c • u₁, v⟫_ℝ = 0 := by
        rw [inner_sub_left, hn₂_v, inner_smul_left, conj_trivial, hu₁_v, mul_zero, sub_zero]
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hdiff_v
      simp only [RCLike.inner_apply, conj_trivial, hdiff0] at hdiff_v
      have hmul : (n₂ - c • u₁) 1 * v 1 = 0 := by linarith
      have hdiff1 : (n₂ - c • u₁) 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hv1
      exact sub_eq_zero.mp (by ext i; fin_cases i <;> [exact hdiff0; exact hdiff1])
    have h1 := hn₂_le X hX
    rw [hn₂_eq, inner_smul_left, conj_trivial] at h1
    rw [inner_neg_left]
    nlinarith
  obtain ⟨hα_mem, hα_dir, _, _, _⟩ := line_ray_inter_eq (r₀ := rA) hu₁ hu₁_0 hu₁_v hv_ne
  set α := Complex.arg ⟨u₁ 0, u₁ 1⟩
  have h0_sub : 0 - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hα_mem.2], by linarith [hα_mem.1]⟩
  have hcos_sub : 0 < Real.cos (0 - α) := Real.cos_pos_of_mem_Ioo ⟨by linarith [h0_sub.1], h0_sub.2⟩
  have hcos_eq : Real.cos (0 - α) = u₁ 0 := by
    rw [zero_sub, Real.cos_neg, ← unitDir_apply_zero α, hα_dir]
  have hbound : IsLocalMin (fun φ ↦ polarLineRadius ((rA - rB) * u₁ 0) (φ - α)) 0 := by
    have h0_eq : convexChordLength C₂ 0 0 =
        polarLineRadius ((rA - rB) * u₁ 0) (0 - α) := by
      have hcl : convexChordLength C₂ 0 0 =
          dist (chordForwardEndpoint C₂ 0 0) (chordBackwardEndpoint C₂ 0 0) := rfl
      rw [hcl, hfwd, hbwd, polarLineRadius_def, hcos_eq, mul_assoc,
        mul_inv_cancel₀ hu₁_0.ne', mul_one, dist_eq_norm]
      have hdiff : !₂[rA, 0] - !₂[rB, 0] = (rA - rB) • unitDir 0 := by
        ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one]
      rw [hdiff, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    filter_upwards [hmin, (isOpen_finiteChordSet hC₂_closed hC₂_conv h0_int).mem_nhds hfin,
      (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h0_sub)]
      with φ hle hφ_fin hφ_ioo
    change φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) at hφ_ioo
    have hA_C : chordForwardEndpoint C₂ 0 φ ∈ C₂ :=
      (hC₂_closed.frontier_eq ▸ chordForwardEndpoint_mem_frontier hC₂_closed h0_int hφ_fin).1
    have hB_C : chordBackwardEndpoint C₂ 0 φ ∈ C₂ :=
      (hC₂_closed.frontier_eq ▸ chordBackwardEndpoint_mem_frontier hC₂_closed h0_int hφ_fin).1
    have hfwd_def : chordForwardEndpoint C₂ 0 φ = 0 + chordForwardRadius C₂ 0 φ • unitDir φ := rfl
    have hbwd_def :
        chordBackwardEndpoint C₂ 0 φ = 0 - chordBackwardRadius C₂ 0 φ • unitDir φ := rfl
    have hr1_le := interior_radius_le_of_supporting hα_dir hu₁_le hφ_ioo (by
      rwa [hfwd_def, zero_add] at hA_C)
    have hr2_le := backward_radius_le_of_supporting hα_dir hu₂_le hφ_ioo (by
      rwa [hbwd_def, zero_sub] at hB_C)
    have hlen := convexChordLength_eq_add_radii_sa h0_int hφ_fin
    have hsum : polarLineRadius (rA * u₁ 0) (φ - α) + polarLineRadius ((-rB) * u₁ 0) (φ - α) =
        polarLineRadius ((rA - rB) * u₁ 0) (φ - α) := by
      simp only [polarLineRadius_def]; ring
    linarith [hle]
  have hα0 := polarLineRadius_deriv_zero_forces_alpha_zero (by nlinarith) hα_mem hbound
  rw [← hα_dir, hα0] at hu₁_v
  exact hu₁_v

lemma strip_localMin_exterior_perp {C₂ : Set E2} (h0_not : (0 : E2) ∉ C₂) {rA rB : ℝ}
    (hrBA : rB < rA)
    (h0_dom : (0 : ℝ) ∈ interior (exteriorChordDomain C₂ 0))
    (hfar : exteriorFarEndpoint C₂ 0 0 = !₂[rA, 0])
    (hnear : exteriorNearEndpoint C₂ 0 0 = !₂[rB, 0])
    (hmeet : (segment ℝ !₂[rA, 0] !₂[rB, 0] ∩ interior C₂).Nonempty)
    (hmin : IsLocalMin (exteriorChordLength C₂ 0) 0)
    {v : E2} (hv_ne : v ≠ 0) (hn₁ : ∃ n₁ : E2, n₁ ≠ 0 ∧ ⟪n₁, v⟫_ℝ = 0 ∧
      ∀ X ∈ C₂, ⟪n₁, X - !₂[rA, 0]⟫_ℝ ≤ 0)
    (hn₂ : ∃ n₂ : E2, n₂ ≠ 0 ∧ ⟪n₂, v⟫_ℝ = 0 ∧ ∀ X ∈ C₂, ⟪n₂, X - !₂[rB, 0]⟫_ℝ ≤ 0) :
    ⟪unitDir 0, v⟫_ℝ = 0 := by
  rcases hn₁ with ⟨n₁, hn₁_ne, hn₁_v, hn₁_le⟩
  rcases hn₂ with ⟨n₂, hn₂_ne, hn₂_v, hn₂_le⟩
  obtain ⟨rM, hrB_M, hrM_A, hpos_ev⟩ :=
    exterior_endpoints_pos_ray_near h0_not hrBA h0_dom hfar hnear hmeet
  have hM_int : rM • unitDir 0 ∈ interior C₂ := hpos_ev.self_of_nhds.2.1
  have hinner_lt : ∀ {n : E2} {r : ℝ}, n ≠ 0 → (∀ X ∈ C₂, ⟪n, X - !₂[r, 0]⟫_ℝ ≤ 0) →
      (rM - r) * n 0 < 0 := by
    intro n r hn hle
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hM_int)
    have hmem : rM • unitDir 0 + (ε / (2 * ‖n‖)) • n ∈ C₂ := hball (by
      have hnorm : ε / (2 * ‖n‖) * ‖n‖ = ε / 2 := by field_simp [norm_ne_zero_iff.mpr hn]
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hnorm]; linarith)
    have h1 := hle _ hmem
    have hsub : rM • unitDir 0 - !₂[r, 0] = !₂[rM - r, 0] := by
      ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one]
    rw [add_sub_right_comm, hsub, inner_add_right, inner_smul_right,
      show ⟪n, !₂[rM - r, 0]⟫_ℝ = (rM - r) * n 0 by
        simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]] at h1
    have hnn : 0 < (ε / (2 * ‖n‖)) * ⟪n, n⟫_ℝ :=
      mul_pos (div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hn))) (real_inner_self_pos.mpr hn)
    linarith
  have hn₁_0 : 0 < n₁ 0 := by have h := hinner_lt hn₁_ne hn₁_le; nlinarith
  have hn₂_0 : n₂ 0 < 0 := by have h := hinner_lt hn₂_ne hn₂_le; nlinarith
  have hv1 : v 1 ≠ 0 := fun hv1 ↦ by
    have h0 : n₁ 0 * v 0 = 0 := by
      have h := hn₁_v
      rw [PiLp.inner_apply, Fin.sum_univ_two, hv1] at h
      simp only [RCLike.inner_apply, conj_trivial] at h; linarith
    have hv0 : v 0 = 0 := (mul_eq_zero.mp h0).resolve_left hn₁_0.ne'
    exact hv_ne (by ext i; fin_cases i <;> [exact hv0; exact hv1])
  set u₁ : E2 := ‖n₁‖⁻¹ • n₁
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn₁_ne)]
  have hu₁_0 : 0 < u₁ 0 := by
    simp only [u₁, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn₁_ne)) hn₁_0
  have hu₁_v : ⟪u₁, v⟫_ℝ = 0 := by rw [inner_smul_left, conj_trivial, hn₁_v, mul_zero]
  have hu₁_le : ∀ X ∈ C₂, ⟪u₁, X - !₂[rA, 0]⟫_ℝ ≤ 0 := fun X hX ↦ by
    rw [inner_smul_left, conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hn₁_le X hX)
  have hu₂_le : ∀ X ∈ C₂, ⟪-u₁, X - !₂[rB, 0]⟫_ℝ ≤ 0 := fun X hX ↦ by
    set c : ℝ := n₂ 0 / u₁ 0
    have hc : c < 0 := div_neg_of_neg_of_pos hn₂_0 hu₁_0
    have hn₂_eq : n₂ = c • u₁ := by
      have hdiff0 : (n₂ - c • u₁) 0 = 0 := by
        simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, c, div_mul_cancel₀ _ hu₁_0.ne']
      have hdiff_v : ⟪n₂ - c • u₁, v⟫_ℝ = 0 := by
        rw [inner_sub_left, hn₂_v, inner_smul_left, conj_trivial, hu₁_v, mul_zero, sub_zero]
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hdiff_v
      simp only [RCLike.inner_apply, conj_trivial, hdiff0] at hdiff_v
      have hmul : (n₂ - c • u₁) 1 * v 1 = 0 := by linarith
      have hdiff1 : (n₂ - c • u₁) 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hv1
      exact sub_eq_zero.mp (by ext i; fin_cases i <;> [exact hdiff0; exact hdiff1])
    have h1 := hn₂_le X hX
    rw [hn₂_eq, inner_smul_left, conj_trivial] at h1
    rw [inner_neg_left]; nlinarith
  obtain ⟨hα_mem, hα_dir, _, _, _⟩ := line_ray_inter_eq (r₀ := rA) hu₁ hu₁_0 hu₁_v hv_ne
  set α := Complex.arg ⟨u₁ 0, u₁ 1⟩
  have h0_sub : 0 - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hα_mem.2], by linarith [hα_mem.1]⟩
  have hcos_eq : Real.cos (0 - α) = u₁ 0 := by
    rw [zero_sub, Real.cos_neg, ← unitDir_apply_zero α, hα_dir]
  have hbound : IsLocalMin (fun φ ↦ polarLineRadius ((rA - rB) * u₁ 0) (φ - α)) 0 := by
    have h0_eq : exteriorChordLength C₂ 0 0 =
        polarLineRadius ((rA - rB) * u₁ 0) (0 - α) := by
      rw [exteriorChordLength_eq_dist h0_not (interior_subset h0_dom), hfar, hnear,
        polarLineRadius_def, hcos_eq, mul_assoc, mul_inv_cancel₀ hu₁_0.ne', mul_one, dist_eq_norm]
      have hdiff : !₂[rA, 0] - !₂[rB, 0] = (rA - rB) • unitDir 0 := by
        ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one]
      rw [hdiff, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    filter_upwards [hmin, hpos_ev,
      (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h0_sub)]
      with φ hle ⟨hφ, _, hAeq, hBeq, hlen⟩ hφ_ioo
    change φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) at hφ_ioo
    obtain ⟨_, hsegφ, _⟩ := exteriorEndpoints_spec hφ
    have hA_C : dist (0 : E2) (exteriorFarEndpoint C₂ 0 φ) • unitDir φ ∈ C₂ := by
      rw [← hAeq]; exact (hsegφ ▸ left_mem_segment ℝ _ _).2
    have hB_C : dist (0 : E2) (exteriorNearEndpoint C₂ 0 φ) • unitDir φ ∈ C₂ := by
      rw [← hBeq]; exact (hsegφ ▸ right_mem_segment ℝ _ _).2
    have hrA_le := interior_radius_le_of_supporting hα_dir hu₁_le hφ_ioo hA_C
    have hrB_ge := exterior_radius_ge_of_supporting hα_dir hu₂_le hφ_ioo hB_C
    have hsub_eq : polarLineRadius (rA * u₁ 0) (φ - α) - polarLineRadius (rB * u₁ 0) (φ - α) =
        polarLineRadius ((rA - rB) * u₁ 0) (φ - α) := by
      simp only [polarLineRadius_def]; ring
    linarith [hle]
  have hα0 := polarLineRadius_deriv_zero_forces_alpha_zero (by nlinarith) hα_mem hbound
  rw [← hα_dir, hα0] at hu₁_v
  exact hu₁_v

lemma strip_smooth_localMax_interior_perp {C₂ : Set E2} (hC₂_closed : IsClosed C₂)
    (hC₂_smooth : IsSmoothConvex2D C₂) (h0_int : (0 : E2) ∈ interior C₂)
    (hfin : (0 : ℝ) ∈ finiteChordSet C₂ 0)
    (hmax : IsLocalMax (convexChordLength C₂ 0) 0)
    {l₁ l₂ : AffineSubspace ℝ E2}
    (hl₁ : IsSupportingLine2D C₂ (chordForwardEndpoint C₂ 0 0) l₁)
    (hl₂ : IsSupportingLine2D C₂ (chordBackwardEndpoint C₂ 0 0) l₂)
    (hpar : l₁.direction = l₂.direction) :
    ∀ v ∈ l₁.direction, ⟪unitDir 0, v⟫_ℝ = 0 := by
  have hC₂_conv := (isSmoothConvex2D_iff.mp hC₂_smooth).1
  have hcurve := (isSmoothConvex2D_iff.mp hC₂_smooth).2
  have hA_fr := chordForwardEndpoint_mem_frontier hC₂_closed h0_int hfin
  have hB_fr := chordBackwardEndpoint_mem_frontier hC₂_closed h0_int hfin
  obtain ⟨t₁, ht₁⟩ := isSmoothCurve2D_iff.mp hcurve _ hA_fr
  obtain ⟨t₂, ht₂⟩ := isSmoothCurve2D_iff.mp hcurve _ hB_fr
  have ht₁_eq : l₁ = t₁ :=
    ((isTangentLine2D_frontier_iff_unique_isSupportingLine2D hC₂_closed hC₂_conv
      ⟨0, h0_int⟩ hA_fr).mp ht₁).2 l₁ hl₁
  have ht₂_eq : l₂ = t₂ :=
    ((isTangentLine2D_frontier_iff_unique_isSupportingLine2D hC₂_closed hC₂_conv
      ⟨0, h0_int⟩ hB_fr).mp ht₂).2 l₂ hl₂
  have hperp := (lemma_smooth_convex_localMax_parallel_tangents hC₂_closed hC₂_smooth h0_int hfin
    hmax (ht₁_eq ▸ ht₁) (ht₂_eq ▸ ht₂) hpar).1
  intro v hv
  have hu : unitDir 0 ∈ (rayLine (0 : E2) 0).direction := by
    rw [← AffineSubspace.vadd_mem_iff_mem_direction _ (self_mem_rayLine 0 0), vadd_eq_add,
      add_comm]
    exact mem_rayLine_iff.mpr ⟨1, by simp⟩
  rw [real_inner_comm]
  exact (hperp hu) v hv

lemma strip_smooth_localMax_exterior_perp {C₂ : Set E2} (hC₂_closed : IsClosed C₂)
    (hC₂_smooth : IsSmoothPlaneConvex C₂) (hC₂_int : (interior C₂).Nonempty)
    (h0_not : (0 : E2) ∉ C₂) (h0_dom : (0 : ℝ) ∈ interior (exteriorChordDomain C₂ 0))
    (hmax : IsLocalMax (exteriorChordLength C₂ 0) 0)
    {l₁ l₂ : AffineSubspace ℝ E2}
    (hl₁ : IsPlaneSupportingLine C₂ (exteriorFarEndpoint C₂ 0 0) l₁)
    (hl₂ : IsPlaneSupportingLine C₂ (exteriorNearEndpoint C₂ 0 0) l₂)
    (hpar : l₁.direction = l₂.direction) :
    ∀ v ∈ l₁.direction, ⟪unitDir 0, v⟫_ℝ = 0 := by
  have hl₁_2d := isPlaneSupportingLine_iff_isSupportingLine2D.mp hl₁
  have hl₂_2d := isPlaneSupportingLine_iff_isSupportingLine2D.mp hl₂
  have hA_fr : exteriorFarEndpoint C₂ 0 0 ∈ frontier C₂ :=
    hC₂_closed.frontier_eq ▸ ⟨hl₁_2d.mem_set, hl₁_2d.not_mem_interior hl₁_2d.mem_line⟩
  have hB_fr : exteriorNearEndpoint C₂ 0 0 ∈ frontier C₂ :=
    hC₂_closed.frontier_eq ▸ ⟨hl₂_2d.mem_set, hl₂_2d.not_mem_interior hl₂_2d.mem_line⟩
  obtain ⟨t₁, ht₁⟩ := (isSmoothPlaneConvex_iff.mp hC₂_smooth).2 _ hA_fr
  obtain ⟨t₂, ht₂⟩ := (isSmoothPlaneConvex_iff.mp hC₂_smooth).2 _ hB_fr
  have ht₁_eq : t₁ = l₁ := isPlaneTangentLine_eq_supportingLine hC₂_closed ht₁ hl₁
  have ht₂_eq : t₂ = l₂ := isPlaneTangentLine_eq_supportingLine hC₂_closed ht₂ hl₂
  have hperp := (lemma_exterior_parallel_tangents_perp hC₂_closed hC₂_smooth hC₂_int h0_not
    h0_dom hmax (ht₁_eq ▸ ht₁) (ht₂_eq ▸ ht₂) hpar).1
  intro v hv
  have hu : unitDir 0 ∈ (rayLine (0 : E2) 0).direction := by
    rw [← AffineSubspace.vadd_mem_iff_mem_direction _ (self_mem_rayLine 0 0), vadd_eq_add,
      add_comm]
    exact mem_rayLine_iff.mpr ⟨1, by simp⟩
  rw [hperp] at hu
  rw [real_inner_comm]
  exact hu v hv

end StripReductions

/-! ### Parallel-segment and angle-section impossibility and exterior CPP transfer -/

section SegmentAndAngleImpossibility

private lemma strictConvex_polarLineRadius_no_localMax {d₁ d₂ α₁ α₂ : ℝ} (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hα₁ : α₁ ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    (hα₂ : α₂ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) {g : ℝ → ℝ}
    (hle : ∀ᶠ φ in 𝓝 (0 : ℝ),
      polarLineRadius d₁ (φ - α₁) + polarLineRadius d₂ (φ - α₂) ≤ g φ)
    (heq : g 0 = polarLineRadius d₁ (0 - α₁) + polarLineRadius d₂ (0 - α₂))
    (hmax : IsLocalMax g 0) : False := by
  have h1_0 : 0 - α₁ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hα₁.2], by linarith [hα₁.1]⟩
  have h2_0 : 0 - α₂ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hα₂.2], by linarith [hα₂.1]⟩
  have hev : ∀ᶠ φ in 𝓝 (0 : ℝ),
      polarLineRadius d₁ (φ - α₁) + polarLineRadius d₂ (φ - α₂) ≤ g φ ∧ g φ ≤ g 0 ∧
      φ - α₁ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      φ - α₂ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
    filter_upwards [hle, hmax,
      (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h1_0),
      (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h2_0)] with
      φ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
  set η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ
  obtain ⟨hm_le, hm_max, hm1, hm2⟩ := hball (y := -η)
    (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη]; dsimp [η]; linarith)
  obtain ⟨hp_le, hp_max, hp1, hp2⟩ := hball (y := η)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hη]; dsimp [η]; linarith)
  have hs1 := (strictConvexOn_polarLineRadius hd₁).2 hm1 hp1 (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hs2 := (strictConvexOn_polarLineRadius hd₂).2 hm2 hp2 (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul,
    show (1 / 2 : ℝ) * (-η - α₁) + (1 / 2) * (η - α₁) = 0 - α₁ by ring,
    show (1 / 2 : ℝ) * (-η - α₂) + (1 / 2) * (η - α₂) = 0 - α₂ by ring] at hs1 hs2
  linarith

private lemma v_coord_one_ne_zero_of_interior_fwd {C₂ : Set E2} {rA t₁ : ℝ}
    (h0_int : (0 : E2) ∈ interior C₂) (hfin : (0 : ℝ) ∈ finiteChordSet C₂ 0)
    (hfwd : chordForwardEndpoint C₂ 0 0 = !₂[rA, 0])
    {v : E2} (hv_ne : v ≠ 0) (ht₁ : 0 < t₁)
    (hsegA : ∀ t ∈ Icc (-t₁) t₁, !₂[rA, 0] + t • v ∈ C₂) : v 1 ≠ 0 := by
  intro hv1
  have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv_ne (by ext i; fin_cases i <;> [exact hv0; exact hv1])
  set s : ℝ := if 0 < v 0 then t₁ else -t₁
  have hs_mem : s ∈ Icc (-t₁) t₁ := by dsimp [s]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hsv_pos : 0 < s * v 0 := by
    dsimp [s]; split_ifs with hp
    · exact mul_pos ht₁ hp
    · have hneg : v 0 < 0 := lt_of_le_of_ne (not_lt.mp hp) hv0
      nlinarith
  have hrA_val : chordForwardRadius C₂ 0 0 = rA := by
    have h1 := congr_arg (fun X : E2 ↦ X 0) hfwd
    have hdef : chordForwardEndpoint C₂ 0 0 = 0 + chordForwardRadius C₂ 0 0 • unitDir 0 := rfl
    rw [hdef] at h1
    simpa [unitDir_apply_zero] using h1
  have hrA_pos : 0 < rA := hrA_val ▸ chordForwardRadius_pos h0_int hfin
  have hpt : (0 : E2) + (rA + s * v 0) • unitDir 0 ∈ C₂ := by
    have heq : (0 : E2) + (rA + s * v 0) • unitDir 0 = !₂[rA, 0] + s • v := by
      ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one, hv1]
    rw [heq]; exact hsegA s hs_mem
  have hle := le_csSup (chordForwardRadius_bddAbove hfin) ⟨by linarith, hpt⟩
  change rA + s * v 0 ≤ chordForwardRadius C₂ 0 0 at hle
  linarith

private lemma v_coord_one_ne_zero_of_exterior_fwd {C₂ : Set E2} {rA rB t₁ : ℝ}
    (hrBA : rB < rA) (h0_dom : (0 : ℝ) ∈ interior (exteriorChordDomain C₂ 0))
    (hfar : exteriorFarEndpoint C₂ 0 0 = !₂[rA, 0])
    (hnear : exteriorNearEndpoint C₂ 0 0 = !₂[rB, 0])
    {v : E2} (hv_ne : v ≠ 0) (ht₁ : 0 < t₁)
    (hsegA : ∀ t ∈ Icc (-t₁) t₁, !₂[rA, 0] + t • v ∈ C₂) : v 1 ≠ 0 := by
  intro hv1
  have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv_ne (by ext i; fin_cases i <;> [exact hv0; exact hv1])
  set s : ℝ := if 0 < v 0 then t₁ else -t₁
  have hs_mem : s ∈ Icc (-t₁) t₁ := by dsimp [s]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hsv_pos : 0 < s * v 0 := by
    dsimp [s]; split_ifs with hp
    · exact mul_pos ht₁ hp
    · have hneg : v 0 < 0 := lt_of_le_of_ne (not_lt.mp hp) hv0
      nlinarith
  obtain ⟨_, hseg0, _⟩ := exteriorEndpoints_spec (interior_subset h0_dom)
  rw [hfar, hnear] at hseg0
  have hpt : (rA + s * v 0) • unitDir 0 ∈ (rayLine (0 : E2) 0 : Set E2) ∩ C₂ := by
    refine ⟨mem_rayLine_iff.mpr ⟨_, (zero_add _).symm⟩, ?_⟩
    have heq : (rA + s * v 0) • unitDir 0 = !₂[rA, 0] + s • v := by
      ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one, hv1]
    rw [heq]; exact hsegA s hs_mem
  rw [hseg0] at hpt
  rcases hpt with ⟨a, b, ha, hb, hab, heq⟩
  have h0 := congr_arg (fun X : E2 ↦ X 0) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero,
    Real.cos_zero, mul_one, Matrix.cons_val_zero] at h0
  have h1 : b * rB ≤ b * rA := mul_le_mul_of_nonneg_left hrBA.le hb
  have h2 : a * rA + b * rA = rA := by rw [← add_mul, hab, one_mul]
  linarith

lemma interior_segments_no_localMax {C₂ : Set E2} (hC₂_closed : IsClosed C₂)
    (hC₂_conv : Convex ℝ C₂) (h0_int : (0 : E2) ∈ interior C₂)
    {rA rB t₁ t₂ : ℝ} (hrA : 0 < rA) (hrB : rB < 0)
    (hfin : (0 : ℝ) ∈ finiteChordSet C₂ 0)
    (hfwd : chordForwardEndpoint C₂ 0 0 = !₂[rA, 0])
    (hbwd : chordBackwardEndpoint C₂ 0 0 = !₂[rB, 0])
    {v : E2} (hv_ne : v ≠ 0) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsegA : ∀ t ∈ Icc (-t₁) t₁, !₂[rA, 0] + t • v ∈ C₂)
    (hsegB : ∀ t ∈ Icc (-t₂) t₂, !₂[rB, 0] + t • v ∈ C₂)
    (hmax : IsLocalMax (convexChordLength C₂ 0) 0) : False := by
  have hv1 := v_coord_one_ne_zero_of_interior_fwd h0_int hfin hfwd hv_ne ht₁ hsegA
  obtain ⟨n, hn, hn0, hnv⟩ := unit_perp_pos0 hv1
  set α := Complex.arg ⟨n 0, n 1⟩
  have hα_mem := (line_ray_inter_eq (r₀ := rA) hn hn0 hnv hv_ne).1
  obtain ⟨cA, hcA_cont, hcA_0, hcA_eq⟩ := line_ray_inter_coeff (r₀ := rA) hn hn0 hnv hv_ne
  obtain ⟨cB, hcB_cont, hcB_0, hcB_eq⟩ := line_ray_inter_coeff (r₀ := rB) hn hn0 hnv hv_ne
  have h0_sub : 0 - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hα_mem.2], by linarith [hα_mem.1]⟩
  have hα_dir := (line_ray_inter_eq (r₀ := rA) hn hn0 hnv hv_ne).2.1
  have hcos_eq : Real.cos (0 - α) = n 0 := by
    rw [zero_sub, Real.cos_neg, ← unitDir_apply_zero α, hα_dir]
  have heq0 : convexChordLength C₂ 0 0 =
      polarLineRadius (rA * n 0) (0 - α) + polarLineRadius ((-rB) * n 0) (0 - α) := by
    have hcl : convexChordLength C₂ 0 0 =
        dist (chordForwardEndpoint C₂ 0 0) (chordBackwardEndpoint C₂ 0 0) := rfl
    rw [hcl, hfwd, hbwd, polarLineRadius_def, polarLineRadius_def, hcos_eq,
      mul_assoc, mul_inv_cancel₀ hn0.ne', mul_assoc, mul_inv_cancel₀ hn0.ne', mul_one, mul_one,
      dist_eq_norm]
    have hdiff : !₂[rA, 0] - !₂[rB, 0] = (rA - rB) • unitDir 0 := by
      ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one]
    rw [hdiff, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    ring
  have hle : ∀ᶠ φ in 𝓝 (0 : ℝ),
      polarLineRadius (rA * n 0) (φ - α) + polarLineRadius ((-rB) * n 0) (φ - α) ≤
        convexChordLength C₂ 0 φ := by
    filter_upwards [(isOpen_finiteChordSet hC₂_closed hC₂_conv h0_int).mem_nhds hfin,
      (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h0_sub),
      hcA_cont.eventually (Icc_mem_nhds (show -t₁ < cA 0 by linarith [hcA_0])
        (show cA 0 < t₁ by linarith [hcA_0])),
      hcB_cont.eventually (Icc_mem_nhds (show -t₂ < cB 0 by linarith [hcB_0])
        (show cB 0 < t₂ by linarith [hcB_0]))] with
      φ hφ hφ_ioo hcA_mem hcB_mem
    change φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) at hφ_ioo
    have hA_C : (0 : E2) + polarLineRadius (rA * n 0) (φ - α) • unitDir φ ∈ C₂ := by
      rw [zero_add, hcA_eq φ hφ_ioo]; exact hsegA _ hcA_mem
    have hB_C : (0 : E2) - polarLineRadius ((-rB) * n 0) (φ - α) • unitDir φ ∈ C₂ := by
      have hneg : polarLineRadius ((-rB) * n 0) (φ - α) =
          -(polarLineRadius (rB * n 0) (φ - α)) := by simp [polarLineRadius_def]
      rw [zero_sub, hneg, neg_smul, neg_neg, hcB_eq φ hφ_ioo]; exact hsegB _ hcB_mem
    have hr1 : polarLineRadius (rA * n 0) (φ - α) ≤ chordForwardRadius C₂ 0 φ :=
      le_csSup (chordForwardRadius_bddAbove hφ)
        ⟨(polarLineRadius_pos (mul_pos hrA hn0) hφ_ioo).le, hA_C⟩
    have hr2 : polarLineRadius ((-rB) * n 0) (φ - α) ≤ chordBackwardRadius C₂ 0 φ :=
      le_csSup (chordBackwardRadius_bddAbove hφ)
        ⟨(polarLineRadius_pos (mul_pos (by linarith) hn0) hφ_ioo).le, hB_C⟩
    have hlen := convexChordLength_eq_add_radii_sa h0_int hφ
    linarith
  exact strictConvex_polarLineRadius_no_localMax (mul_pos hrA hn0) (mul_pos (by linarith) hn0)
    hα_mem hα_mem hle heq0 hmax

lemma exterior_segments_no_localMax {C₂ : Set E2} (h0_not : (0 : E2) ∉ C₂) {rA rB t₁ t₂ : ℝ}
    (hrBA : rB < rA)
    (h0_dom : (0 : ℝ) ∈ interior (exteriorChordDomain C₂ 0))
    (hfar : exteriorFarEndpoint C₂ 0 0 = !₂[rA, 0])
    (hnear : exteriorNearEndpoint C₂ 0 0 = !₂[rB, 0])
    (hmeet : (segment ℝ !₂[rA, 0] !₂[rB, 0] ∩ interior C₂).Nonempty)
    {v : E2} (hv_ne : v ≠ 0) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsegA : ∀ t ∈ Icc (-t₁) t₁, !₂[rA, 0] + t • v ∈ C₂)
    (hsegB : ∀ t ∈ Icc (-t₂) t₂, !₂[rB, 0] + t • v ∈ C₂)
    (hmax : IsLocalMax (exteriorChordLength C₂ 0) 0) : False := by
  have hv1 := v_coord_one_ne_zero_of_exterior_fwd hrBA h0_dom hfar hnear hv_ne ht₁ hsegA
  obtain ⟨n, hn, hn0, hnv⟩ := unit_perp_pos0 hv1
  set α := Complex.arg ⟨n 0, n 1⟩
  have hα_mem := (line_ray_inter_eq (r₀ := rA) hn hn0 hnv hv_ne).1
  have hα_dir := (line_ray_inter_eq (r₀ := rA) hn hn0 hnv hv_ne).2.1
  obtain ⟨cA, hcA_cont, hcA_0, hcA_eq⟩ := line_ray_inter_coeff (r₀ := rA) hn hn0 hnv hv_ne
  obtain ⟨cB, hcB_cont, hcB_0, hcB_eq⟩ := line_ray_inter_coeff (r₀ := rB) hn hn0 hnv hv_ne
  obtain ⟨rM, hrB_M, hrM_A, hpos_ev⟩ :=
    exterior_endpoints_pos_ray_near h0_not hrBA h0_dom hfar hnear hmeet
  have h0_sub : 0 - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hα_mem.2], by linarith [hα_mem.1]⟩
  have hcos_eq : Real.cos (0 - α) = n 0 := by
    rw [zero_sub, Real.cos_neg, ← unitDir_apply_zero α, hα_dir]
  have heq0 : exteriorChordLength C₂ 0 0 = polarLineRadius ((rA - rB) * n 0) (0 - α) := by
    rw [exteriorChordLength_eq_dist h0_not (interior_subset h0_dom), hfar, hnear,
      polarLineRadius_def, hcos_eq, mul_assoc, mul_inv_cancel₀ hn0.ne', mul_one, dist_eq_norm]
    have hdiff : !₂[rA, 0] - !₂[rB, 0] = (rA - rB) • unitDir 0 := by
      ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one]
    rw [hdiff, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hle : ∀ᶠ φ in 𝓝 (0 : ℝ),
      polarLineRadius ((rA - rB) * n 0) (φ - α) ≤ exteriorChordLength C₂ 0 φ := by
    filter_upwards [hpos_ev,
      (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h0_sub),
      hcA_cont.eventually (Icc_mem_nhds (show -t₁ < cA 0 by linarith [hcA_0])
        (show cA 0 < t₁ by linarith [hcA_0])),
      hcB_cont.eventually (Icc_mem_nhds (show -t₂ < cB 0 by linarith [hcB_0])
        (show cB 0 < t₂ by linarith [hcB_0]))] with
      φ ⟨hφ, _, hAeq, hBeq, hlen⟩ hφ_ioo hcA_mem hcB_mem
    change φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) at hφ_ioo
    obtain ⟨_, hsegφ, _⟩ := exteriorEndpoints_spec hφ
    have hA_seg : polarLineRadius (rA * n 0) (φ - α) • unitDir φ ∈
        segment ℝ (exteriorFarEndpoint C₂ 0 φ) (exteriorNearEndpoint C₂ 0 φ) :=
      hsegφ ▸ ⟨mem_rayLine_iff.mpr ⟨_, (zero_add _).symm⟩,
        by rw [hcA_eq φ hφ_ioo]; exact hsegA _ hcA_mem⟩
    have hB_seg : polarLineRadius (rB * n 0) (φ - α) • unitDir φ ∈
        segment ℝ (exteriorFarEndpoint C₂ 0 φ) (exteriorNearEndpoint C₂ 0 φ) :=
      hsegφ ▸ ⟨mem_rayLine_iff.mpr ⟨_, (zero_add _).symm⟩,
        by rw [hcB_eq φ hφ_ioo]; exact hsegB _ hcB_mem⟩
    have hbound_seg : ∀ {r : ℝ},
        r • unitDir φ ∈ segment ℝ (exteriorFarEndpoint C₂ 0 φ) (exteriorNearEndpoint C₂ 0 φ) →
        dist (0 : E2) (exteriorNearEndpoint C₂ 0 φ) ≤ r ∧
          r ≤ dist (0 : E2) (exteriorFarEndpoint C₂ 0 φ) := by
      intro r hr_seg
      rw [segment_eq_image] at hr_seg
      obtain ⟨u, hu, hu_eq⟩ := hr_seg
      dsimp only at hu_eq
      have hd := congr_arg (⟪unitDir φ, ·⟫_ℝ) hu_eq
      conv_lhs at hd => rw [hAeq, hBeq]
      rw [show (1 - u) • (dist (0 : E2) (exteriorFarEndpoint C₂ 0 φ) • unitDir φ) +
          u • (dist (0 : E2) (exteriorNearEndpoint C₂ 0 φ) • unitDir φ) =
          ((1 - u) * dist (0 : E2) (exteriorFarEndpoint C₂ 0 φ) +
            u * dist (0 : E2) (exteriorNearEndpoint C₂ 0 φ)) • unitDir φ by module,
        inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDir, one_pow,
        mul_one, mul_one] at hd
      have hnb : dist (0 : E2) (exteriorNearEndpoint C₂ 0 φ) ≤
          dist (0 : E2) (exteriorFarEndpoint C₂ 0 φ) := by
        have hB_segφ := (exteriorEndpoints_spec hφ).2.2
        rw [segment_eq_image] at hB_segφ
        obtain ⟨w, hw, hw_eq⟩ := hB_segφ
        dsimp only at hw_eq
        rw [smul_zero, zero_add] at hw_eq
        rw [← hw_eq, dist_zero_left, norm_smul, Real.norm_of_nonneg hw.1, ← dist_zero_left]
        exact mul_le_of_le_one_left dist_nonneg hw.2
      exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    have hA_le := (hbound_seg hA_seg).2
    have hB_ge := (hbound_seg hB_seg).1
    have hsub_eq : polarLineRadius (rA * n 0) (φ - α) - polarLineRadius (rB * n 0) (φ - α) =
        polarLineRadius ((rA - rB) * n 0) (φ - α) := by
      simp only [polarLineRadius_def]; ring
    linarith [hlen]
  have h1_0 : 0 - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := h0_sub
  have hev : ∀ᶠ φ in 𝓝 (0 : ℝ),
      polarLineRadius ((rA - rB) * n 0) (φ - α) ≤ exteriorChordLength C₂ 0 φ ∧
      exteriorChordLength C₂ 0 φ ≤ exteriorChordLength C₂ 0 0 ∧
      φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
    filter_upwards [hle, hmax,
      (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h1_0)] with
      φ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
  set η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ
  obtain ⟨hm_le, hm_max, hm1⟩ := hball (y := -η)
    (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη]; dsimp [η]; linarith)
  obtain ⟨hp_le, hp_max, hp1⟩ := hball (y := η)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hη]; dsimp [η]; linarith)
  have hd_pos : 0 < (rA - rB) * n 0 := mul_pos (by linarith) hn0
  have hs := (strictConvexOn_polarLineRadius hd_pos).2 hm1 hp1 (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul,
    show (1 / 2 : ℝ) * (-η - α) + (1 / 2) * (η - α) = 0 - α by ring] at hs
  linarith

lemma interior_angle_no_localMax {C₂ : Set E2} (hC₂_closed : IsClosed C₂)
    (hC₂_conv : Convex ℝ C₂) (h0_int : (0 : E2) ∈ interior C₂)
    {rA rB t₁ t₂ : ℝ} (hrA : 0 < rA) (hrB : rB < 0)
    (hfin : (0 : ℝ) ∈ finiteChordSet C₂ 0)
    (hfwd : chordForwardEndpoint C₂ 0 0 = !₂[rA, 0])
    (hbwd : chordBackwardEndpoint C₂ 0 0 = !₂[rB, 0])
    {Ept : E2} (hE1 : Ept 1 ≠ 0) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsegA : ∀ t ∈ Icc (-t₁) t₁, !₂[rA, 0] + t • (Ept - !₂[rA, 0]) ∈ C₂)
    (hsegB : ∀ t ∈ Icc (-t₂) t₂, !₂[rB, 0] + t • (Ept - !₂[rB, 0]) ∈ C₂)
    (hmax : IsLocalMax (convexChordLength C₂ 0) 0) : False := by
  set v₁ : E2 := Ept - !₂[rA, 0]
  set v₂ : E2 := Ept - !₂[rB, 0]
  have hv₁_1 : v₁ 1 ≠ 0 := by simpa [v₁] using hE1
  have hv₂_1 : v₂ 1 ≠ 0 := by simpa [v₂] using hE1
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hv₁_1 (by simp [h0])
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hv₂_1 (by simp [h0])
  obtain ⟨n₁, hn₁, hn₁0, hn₁v⟩ := unit_perp_pos0 hv₁_1
  obtain ⟨n₂, hn₂, hn₂0, hn₂v⟩ := unit_perp_pos0 hv₂_1
  set α₁ := Complex.arg ⟨n₁ 0, n₁ 1⟩
  set α₂ := Complex.arg ⟨n₂ 0, n₂ 1⟩
  have hα₁_mem := (line_ray_inter_eq (r₀ := rA) hn₁ hn₁0 hn₁v hv₁_ne).1
  have hα₂_mem := (line_ray_inter_eq (r₀ := rB) hn₂ hn₂0 hn₂v hv₂_ne).1
  have hα₁_dir := (line_ray_inter_eq (r₀ := rA) hn₁ hn₁0 hn₁v hv₁_ne).2.1
  have hα₂_dir := (line_ray_inter_eq (r₀ := rB) hn₂ hn₂0 hn₂v hv₂_ne).2.1
  obtain ⟨cA, hcA_cont, hcA_0, hcA_eq⟩ := line_ray_inter_coeff (r₀ := rA) hn₁ hn₁0 hn₁v hv₁_ne
  obtain ⟨cB, hcB_cont, hcB_0, hcB_eq⟩ := line_ray_inter_coeff (r₀ := rB) hn₂ hn₂0 hn₂v hv₂_ne
  have h0_sub1 : 0 - α₁ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hα₁_mem.2], by linarith [hα₁_mem.1]⟩
  have h0_sub2 : 0 - α₂ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hα₂_mem.2], by linarith [hα₂_mem.1]⟩
  have hcos1_eq : Real.cos (0 - α₁) = n₁ 0 := by
    rw [zero_sub, Real.cos_neg, ← unitDir_apply_zero α₁, hα₁_dir]
  have hcos2_eq : Real.cos (0 - α₂) = n₂ 0 := by
    rw [zero_sub, Real.cos_neg, ← unitDir_apply_zero α₂, hα₂_dir]
  have heq0 : convexChordLength C₂ 0 0 =
      polarLineRadius (rA * n₁ 0) (0 - α₁) + polarLineRadius ((-rB) * n₂ 0) (0 - α₂) := by
    have hcl : convexChordLength C₂ 0 0 =
        dist (chordForwardEndpoint C₂ 0 0) (chordBackwardEndpoint C₂ 0 0) := rfl
    rw [hcl, hfwd, hbwd, polarLineRadius_def, polarLineRadius_def,
      hcos1_eq, hcos2_eq, mul_assoc, mul_inv_cancel₀ hn₁0.ne', mul_assoc,
      mul_inv_cancel₀ hn₂0.ne', mul_one, mul_one, dist_eq_norm]
    have hdiff : !₂[rA, 0] - !₂[rB, 0] = (rA - rB) • unitDir 0 := by
      ext i; fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one]
    rw [hdiff, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    ring
  have hle : ∀ᶠ φ in 𝓝 (0 : ℝ),
      polarLineRadius (rA * n₁ 0) (φ - α₁) + polarLineRadius ((-rB) * n₂ 0) (φ - α₂) ≤
        convexChordLength C₂ 0 φ := by
    filter_upwards [(isOpen_finiteChordSet hC₂_closed hC₂_conv h0_int).mem_nhds hfin,
      (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h0_sub1),
      (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h0_sub2),
      hcA_cont.eventually (Icc_mem_nhds (show -t₁ < cA 0 by linarith [hcA_0])
        (show cA 0 < t₁ by linarith [hcA_0])),
      hcB_cont.eventually (Icc_mem_nhds (show -t₂ < cB 0 by linarith [hcB_0])
        (show cB 0 < t₂ by linarith [hcB_0]))] with
      φ hφ hφ_ioo1 hφ_ioo2 hcA_mem hcB_mem
    change φ - α₁ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) at hφ_ioo1
    change φ - α₂ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) at hφ_ioo2
    have hA_C : (0 : E2) + polarLineRadius (rA * n₁ 0) (φ - α₁) • unitDir φ ∈ C₂ := by
      rw [zero_add, hcA_eq φ hφ_ioo1]; exact hsegA _ hcA_mem
    have hB_C : (0 : E2) - polarLineRadius ((-rB) * n₂ 0) (φ - α₂) • unitDir φ ∈ C₂ := by
      have hneg : polarLineRadius ((-rB) * n₂ 0) (φ - α₂) =
          -(polarLineRadius (rB * n₂ 0) (φ - α₂)) := by simp [polarLineRadius_def]
      rw [zero_sub, hneg, neg_smul, neg_neg, hcB_eq φ hφ_ioo2]; exact hsegB _ hcB_mem
    have hr1 : polarLineRadius (rA * n₁ 0) (φ - α₁) ≤ chordForwardRadius C₂ 0 φ :=
      le_csSup (chordForwardRadius_bddAbove hφ)
        ⟨(polarLineRadius_pos (mul_pos hrA hn₁0) hφ_ioo1).le, hA_C⟩
    have hr2 : polarLineRadius ((-rB) * n₂ 0) (φ - α₂) ≤ chordBackwardRadius C₂ 0 φ :=
      le_csSup (chordBackwardRadius_bddAbove hφ)
        ⟨(polarLineRadius_pos (mul_pos (by linarith) hn₂0) hφ_ioo2).le, hB_C⟩
    have hlen := convexChordLength_eq_add_radii_sa h0_int hφ
    linarith
  exact strictConvex_polarLineRadius_no_localMax (mul_pos hrA hn₁0) (mul_pos (by linarith) hn₂0)
    hα₁_mem hα₂_mem hle heq0 hmax

private lemma inner_ortho_pair {e₁ e₂ : E2} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) (a b c d : ℝ) :
    ⟪a • e₁ + b • e₂, c • e₁ + d • e₂⟫_ℝ = a * c + b * d := by
  have he1 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have he2 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, h12]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    he1, he2, h12, h21]
  ring

private lemma inner_ortho_pair_left {e₁ e₂ : E2} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) (a b : ℝ) : ⟪a • e₁ + b • e₂, e₁⟫_ℝ = a := by
  simpa using inner_ortho_pair h1 h2 h12 a b 1 0

private lemma inner_ortho_pair_right {e₁ e₂ : E2} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) (a b : ℝ) : ⟪a • e₁ + b • e₂, e₂⟫_ℝ = b := by
  simpa using inner_ortho_pair h1 h2 h12 a b 0 1

lemma angle_exterior_cpp_acute {A B O Ept : E2}
    (hB_seg : B ∈ segment ℝ O A) (hBO : B ≠ O) (hAB : A ≠ B)
    (hE_off : Ept ∉ AffineSubspace.mk' O (Submodule.span ℝ {A - O}))
    (hcpp : ConcurrentPerpendiculars
      (AffineSubspace.mk' Ept (Submodule.span ℝ {A - Ept}))
      (AffineSubspace.mk' Ept (Submodule.span ℝ {B - Ept}))
      (AffineSubspace.mk' O (Submodule.span ℝ {A - O})) A B O) :
    0 < InnerProductGeometry.angle (A - Ept) (B - Ept) ∧
      InnerProductGeometry.angle (A - Ept) (B - Ept) < Real.pi / 2 := by
  have hAO : A ≠ O := fun h ↦ hBO (by rw [h, segment_same] at hB_seg; exact hB_seg)
  have hEA : Ept ≠ A := fun h ↦ hE_off (by
    rw [h, AffineSubspace.mem_mk', vsub_eq_sub]; exact Submodule.subset_span (Set.mem_singleton _))
  have hEB : Ept ≠ B := fun h ↦ hE_off (by
    rw [h]; rw [segment_eq_image] at hB_seg; rcases hB_seg with ⟨t, _, rfl⟩
    rw [AffineSubspace.mem_mk', vsub_eq_sub, show (1 - t) • O + t • A - O = t • (A - O) by module]
    exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton _)))
  rw [segment_eq_image] at hB_seg
  rcases hB_seg with ⟨t, ht, hB_eq⟩
  dsimp only at hB_eq
  have ht0 : t ≠ 0 := by rintro rfl; apply hBO; simpa using hB_eq.symm
  have ht1 : t ≠ 1 := by rintro rfl; apply hAB; simpa using hB_eq
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
  set rA : ℝ := ‖A - O‖
  have hrA : 0 < rA := norm_pos_iff.mpr (sub_ne_zero.mpr hAO)
  set rB : ℝ := t * rA
  have hrB : 0 < rB := mul_pos ht_pos hrA
  have hrBA : rB < rA := by dsimp [rB]; nlinarith
  set e₁ : E2 := rA⁻¹ • (A - O)
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrA.le), inv_mul_cancel₀ hrA.ne']
  have he₁_sq : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  set e₂ : E2 := rot90 e₁
  have he₂ : ‖e₂‖ = 1 := by dsimp [e₂]; rw [norm_rot90, he₁]
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by dsimp [e₂]; simp
  have hAO_vec : A - O = rA • e₁ := by
    dsimp [e₁]; rw [smul_smul, mul_inv_cancel₀ hrA.ne', one_smul]
  have hBO_vec : B - O = rB • e₁ := by
    dsimp [rB]; rw [← hB_eq, show (1 - t) • O + t • A - O = t • (A - O) by module,
      hAO_vec, smul_smul]
  set xE : ℝ := ⟪e₁, Ept - O⟫_ℝ
  set yE : ℝ := ⟪e₂, Ept - O⟫_ℝ
  have hE_vec : Ept - O = xE • e₁ + yE • e₂ := e2_ortho_decomp_sa he₁ (Ept - O)
  have hyE : yE ≠ 0 := fun hy0 ↦ hE_off (by
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
    refine ⟨xE * rA⁻¹, ?_⟩
    rw [hE_vec, hy0, zero_smul, add_zero, hAO_vec, smul_smul, mul_assoc,
      inv_mul_cancel₀ hrA.ne', mul_one])
  set φ : ℝ := Complex.arg ⟨e₁ 0, e₁ 1⟩
  have hφ_dir : unitDir φ = e₁ := by
    have hsq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
      have h1 := he₁_sq
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
      simp only [RCLike.inner_apply, conj_trivial] at h1
      linarith [sq (e₁ 0), sq (e₁ 1)]
    have hnorm_z : ‖(⟨e₁ 0, e₁ 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]; linarith
    have hz_ne : (⟨e₁ 0, e₁ 1⟩ : ℂ) ≠ 0 := fun h0 ↦ by simp [h0] at hnorm_z
    ext i; fin_cases i
    · simpa [φ, unitDir_apply_zero, hnorm_z] using Complex.cos_arg hz_ne
    · simpa [φ, unitDir_apply_one, hnorm_z] using Complex.sin_arg ⟨e₁ 0, e₁ 1⟩
  have hray_eq : AffineSubspace.mk' O (Submodule.span ℝ {A - O}) = rayLine O φ := by
    refine AffineSubspace.ext_of_direction_eq ?_
      ⟨O, AffineSubspace.self_mem_mk' _ _, self_mem_rayLine O φ⟩
    rw [AffineSubspace.direction_mk', show (rayLine O φ).direction = Submodule.span ℝ {unitDir φ} by
      ext v; rw [Submodule.mem_span_singleton, ← AffineSubspace.vadd_mem_iff_mem_direction _
        (self_mem_rayLine O φ), vadd_eq_add, add_comm, mem_rayLine_iff]
      exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, add_left_cancel hs.symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, by rw [hs]⟩⟩,
      hφ_dir, hAO_vec]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 rA hrA.ne') e₁
  have hAE_vec : A - Ept = (rA - xE) • e₁ + (-yE) • e₂ := by
    rw [show A - Ept = (A - O) - (Ept - O) by abel, hAO_vec, hE_vec]; module
  have hBE_vec : B - Ept = (rB - xE) • e₁ + (-yE) • e₂ := by
    rw [show B - Ept = (B - O) - (Ept - O) by abel, hBO_vec, hE_vec]; module
  have hrot_dir : rot90 (unitDir φ) = e₂ := by rw [hφ_dir]
  have h1_rot : ⟪A - Ept, rot90 (unitDir φ)⟫_ℝ = -yE := by
    rw [hrot_dir, hAE_vec, inner_ortho_pair_right he₁ he₂ he₁₂]
  have h2_rot : ⟪B - Ept, rot90 (unitDir φ)⟫_ℝ = -yE := by
    rw [hrot_dir, hBE_vec, inner_ortho_pair_right he₁ he₂ he₁₂]
  rw [hray_eq] at hcpp
  have heq := ((concurrentPerpendiculars_iff_perp_points_eq
    (P₁ := Ept) (P₂ := Ept) (A₀ := A) (B₀ := B) (O := O) (φ := φ)
    (by rw [h1_rot]; exact neg_ne_zero.mpr hyE)
    (by rw [h2_rot]; exact neg_ne_zero.mpr hyE)).mp hcpp)
  rw [h1_rot, h2_rot, div_left_inj₀ (neg_ne_zero.mpr hyE)] at heq
  have hA_in : ⟪A - Ept, A - O⟫_ℝ = (rA - xE) * rA := by
    rw [hAE_vec, hAO_vec, inner_smul_right, inner_ortho_pair_left he₁ he₂ he₁₂]; ring
  have hB_in : ⟪B - Ept, B - O⟫_ℝ = (rB - xE) * rB := by
    rw [hBE_vec, hBO_vec, inner_smul_right, inner_ortho_pair_left he₁ he₂ he₁₂]; ring
  rw [hA_in, hB_in] at heq
  have hxE : xE = rA + rB := by nlinarith
  have hAB_in : ⟪A - Ept, B - Ept⟫_ℝ = (rA - xE) * (rB - xE) + yE ^ 2 := by
    rw [hAE_vec, hBE_vec, inner_ortho_pair he₁ he₂ he₁₂]; ring
  have hinner_pos : 0 < ⟪A - Ept, B - Ept⟫_ℝ := by
    rw [hAB_in, hxE]
    have hy_sq : 0 < yE ^ 2 := sq_pos_of_ne_zero hyE
    nlinarith
  have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle (A - Ept) (B - Ept)) := by
    have hnorm : 0 < ‖A - Ept‖ * ‖B - Ept‖ :=
      mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hEA.symm))
        (norm_pos_iff.mpr (sub_ne_zero.mpr hEB.symm))
    have hdef := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - Ept) (B - Ept)
    nlinarith
  have hθ_lt : InnerProductGeometry.angle (A - Ept) (B - Ept) < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hle := InnerProductGeometry.angle_le_pi (A - Ept) (B - Ept)
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hle, Real.pi_pos])]
  have hθ_ne0 : InnerProductGeometry.angle (A - Ept) (B - Ept) ≠ 0 := by
    intro h0
    have hcos1 : Real.cos (InnerProductGeometry.angle (A - Ept) (B - Ept)) = 1 := by
      rw [h0, Real.cos_zero]
    have hcs := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - Ept) (B - Ept)
    rw [hcos1, one_mul] at hcs
    have hcol_det : (rA - xE) * (-yE) = (rB - xE) * (-yE) := by
      have hsq1 : ‖A - Ept‖ ^ 2 = (rA - xE) ^ 2 + (-yE) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hAE_vec, inner_ortho_pair he₁ he₂ he₁₂]; ring
      have hsq2 : ‖B - Ept‖ ^ 2 = (rB - xE) ^ 2 + (-yE) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hBE_vec, inner_ortho_pair he₁ he₂ he₁₂]; ring
      have hcs2 := congr_arg (· ^ 2) hcs
      rw [mul_pow, hsq1, hsq2] at hcs2
      have h_eq : ((rA - xE) * (-yE) - (rB - xE) * (-yE)) ^ 2 = 0 := by
        rw [hAB_in] at hcs2; linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h_eq)
    have h3 : (rA - rB) * (-yE) = 0 := by linarith
    exact (mul_ne_zero (by linarith) (neg_ne_zero.mpr hyE)) h3
  exact ⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) hθ_ne0.symm, hθ_lt⟩

lemma exterior_angle_localMax_cpp {C₂ : Set E2} (h0_not : (0 : E2) ∉ C₂) {rA rB t₁ t₂ : ℝ}
    (hrB : 0 < rB) (hrBA : rB < rA)
    (h0_dom : (0 : ℝ) ∈ interior (exteriorChordDomain C₂ 0))
    (hfar : exteriorFarEndpoint C₂ 0 0 = !₂[rA, 0])
    (hnear : exteriorNearEndpoint C₂ 0 0 = !₂[rB, 0])
    (hmeet : (segment ℝ !₂[rA, 0] !₂[rB, 0] ∩ interior C₂).Nonempty)
    {Ept : E2} (hE1 : Ept 1 ≠ 0) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsegA : ∀ t ∈ Icc (-t₁) t₁, !₂[rA, 0] + t • (Ept - !₂[rA, 0]) ∈ C₂)
    (hsegB : ∀ t ∈ Icc (-t₂) t₂, !₂[rB, 0] + t • (Ept - !₂[rB, 0]) ∈ C₂)
    (hmax : IsLocalMax (exteriorChordLength C₂ 0) 0) :
    0 < InnerProductGeometry.angle (!₂[rA, 0] - Ept) (!₂[rB, 0] - Ept) ∧
    InnerProductGeometry.angle (!₂[rA, 0] - Ept) (!₂[rB, 0] - Ept) < Real.pi / 2 ∧
    ConcurrentPerpendiculars
      (AffineSubspace.mk' Ept (Submodule.span ℝ {!₂[rA, 0] - Ept}))
      (AffineSubspace.mk' Ept (Submodule.span ℝ {!₂[rB, 0] - Ept}))
      (AffineSubspace.mk' 0 (Submodule.span ℝ {!₂[rA, 0] - 0}))
      !₂[rA, 0] !₂[rB, 0] 0 := by
  set A₀ : E2 := !₂[rA, 0]
  set B₀ : E2 := !₂[rB, 0]
  set v₁ : E2 := Ept - A₀
  set v₂ : E2 := Ept - B₀
  have hv₁_1 : v₁ 1 ≠ 0 := by simpa [v₁, A₀] using hE1
  have hv₂_1 : v₂ 1 ≠ 0 := by simpa [v₂, B₀] using hE1
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hv₁_1 (by simp [h0])
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hv₂_1 (by simp [h0])
  obtain ⟨n₁, hn₁, hn₁0, hn₁v⟩ := unit_perp_pos0 hv₁_1
  obtain ⟨n₂, hn₂, hn₂0, hn₂v⟩ := unit_perp_pos0 hv₂_1
  set α₁ := Complex.arg ⟨n₁ 0, n₁ 1⟩
  set α₂ := Complex.arg ⟨n₂ 0, n₂ 1⟩
  have hα₁_mem := (line_ray_inter_eq (r₀ := rA) hn₁ hn₁0 hn₁v hv₁_ne).1
  have hα₂_mem := (line_ray_inter_eq (r₀ := rB) hn₂ hn₂0 hn₂v hv₂_ne).1
  have hα₁_dir := (line_ray_inter_eq (r₀ := rA) hn₁ hn₁0 hn₁v hv₁_ne).2.1
  have hα₂_dir := (line_ray_inter_eq (r₀ := rB) hn₂ hn₂0 hn₂v hv₂_ne).2.1
  obtain ⟨cA, hcA_cont, hcA_0, hcA_eq⟩ := line_ray_inter_coeff (r₀ := rA) hn₁ hn₁0 hn₁v hv₁_ne
  obtain ⟨cB, hcB_cont, hcB_0, hcB_eq⟩ := line_ray_inter_coeff (r₀ := rB) hn₂ hn₂0 hn₂v hv₂_ne
  obtain ⟨rM, hrB_M, hrM_A, hpos_ev⟩ :=
    exterior_endpoints_pos_ray_near h0_not hrBA h0_dom hfar hnear hmeet
  have h0_sub1 : 0 - α₁ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hα₁_mem.2], by linarith [hα₁_mem.1]⟩
  have h0_sub2 : 0 - α₂ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hα₂_mem.2], by linarith [hα₂_mem.1]⟩
  have hcos1_eq : Real.cos (0 - α₁) = n₁ 0 := by
    rw [zero_sub, Real.cos_neg, ← unitDir_apply_zero α₁, hα₁_dir]
  have hcos2_eq : Real.cos (0 - α₂) = n₂ 0 := by
    rw [zero_sub, Real.cos_neg, ← unitDir_apply_zero α₂, hα₂_dir]
  set g_ang : ℝ → ℝ := fun φ ↦
    polarLineRadius (rA * n₁ 0) (φ - α₁) - polarLineRadius (rB * n₂ 0) (φ - α₂)
  have hg_max : IsLocalMax g_ang 0 := by
    have h0_eq : g_ang 0 = exteriorChordLength C₂ 0 0 := by
      dsimp [g_ang]
      rw [exteriorChordLength_eq_dist h0_not (interior_subset h0_dom), hfar, hnear,
        polarLineRadius_def, polarLineRadius_def, hcos1_eq, hcos2_eq, mul_assoc,
        mul_inv_cancel₀ hn₁0.ne', mul_assoc, mul_inv_cancel₀ hn₂0.ne', mul_one, mul_one,
        dist_eq_norm]
      have hdiff : A₀ - B₀ = (rA - rB) • unitDir 0 := by
        ext i; fin_cases i <;> simp [A₀, B₀, unitDir_apply_zero, unitDir_apply_one]
      rw [hdiff, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    filter_upwards [hmax, hpos_ev,
      (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h0_sub1),
      (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h0_sub2),
      hcA_cont.eventually (Icc_mem_nhds (show -t₁ < cA 0 by linarith [hcA_0])
        (show cA 0 < t₁ by linarith [hcA_0])),
      hcB_cont.eventually (Icc_mem_nhds (show -t₂ < cB 0 by linarith [hcB_0])
        (show cB 0 < t₂ by linarith [hcB_0]))] with
      φ hge ⟨hφ, _, hAeq, hBeq, hlen⟩ hφ1 hφ2 hcA_mem hcB_mem
    change φ - α₁ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) at hφ1
    change φ - α₂ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) at hφ2
    obtain ⟨_, hsegφ, _⟩ := exteriorEndpoints_spec hφ
    have hA_seg : polarLineRadius (rA * n₁ 0) (φ - α₁) • unitDir φ ∈
        segment ℝ (exteriorFarEndpoint C₂ 0 φ) (exteriorNearEndpoint C₂ 0 φ) :=
      hsegφ ▸ ⟨mem_rayLine_iff.mpr ⟨_, (zero_add _).symm⟩,
        by rw [hcA_eq φ hφ1]; exact hsegA _ hcA_mem⟩
    have hB_seg : polarLineRadius (rB * n₂ 0) (φ - α₂) • unitDir φ ∈
        segment ℝ (exteriorFarEndpoint C₂ 0 φ) (exteriorNearEndpoint C₂ 0 φ) :=
      hsegφ ▸ ⟨mem_rayLine_iff.mpr ⟨_, (zero_add _).symm⟩,
        by rw [hcB_eq φ hφ2]; exact hsegB _ hcB_mem⟩
    have hbound_seg : ∀ {r : ℝ},
        r • unitDir φ ∈ segment ℝ (exteriorFarEndpoint C₂ 0 φ) (exteriorNearEndpoint C₂ 0 φ) →
        dist (0 : E2) (exteriorNearEndpoint C₂ 0 φ) ≤ r ∧
          r ≤ dist (0 : E2) (exteriorFarEndpoint C₂ 0 φ) := by
      intro r hr_seg
      rw [segment_eq_image] at hr_seg
      obtain ⟨u, hu, hu_eq⟩ := hr_seg
      dsimp only at hu_eq
      have hd := congr_arg (⟪unitDir φ, ·⟫_ℝ) hu_eq
      conv_lhs at hd => rw [hAeq, hBeq]
      rw [show (1 - u) • (dist (0 : E2) (exteriorFarEndpoint C₂ 0 φ) • unitDir φ) +
          u • (dist (0 : E2) (exteriorNearEndpoint C₂ 0 φ) • unitDir φ) =
          ((1 - u) * dist (0 : E2) (exteriorFarEndpoint C₂ 0 φ) +
            u * dist (0 : E2) (exteriorNearEndpoint C₂ 0 φ)) • unitDir φ by module,
        inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDir, one_pow,
        mul_one, mul_one] at hd
      have hnb : dist (0 : E2) (exteriorNearEndpoint C₂ 0 φ) ≤
          dist (0 : E2) (exteriorFarEndpoint C₂ 0 φ) := by
        have hB_segφ := (exteriorEndpoints_spec hφ).2.2
        rw [segment_eq_image] at hB_segφ
        obtain ⟨w, hw, hw_eq⟩ := hB_segφ
        dsimp only at hw_eq
        rw [smul_zero, zero_add] at hw_eq
        rw [← hw_eq, dist_zero_left, norm_smul, Real.norm_of_nonneg hw.1, ← dist_zero_left]
        exact mul_le_of_le_one_left dist_nonneg hw.2
      exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    have hA_le := (hbound_seg hA_seg).2
    have hB_ge := (hbound_seg hB_seg).1
    dsimp [g_ang] at *
    linarith [hge]
  have hg_deriv : HasDerivAt g_ang
      (polarLineRadius (rA * n₁ 0) (0 - α₁) * Real.tan (0 - α₁) -
        polarLineRadius (rB * n₂ 0) (0 - α₂) * Real.tan (0 - α₂)) 0 := by
    have hd1 := (lemma_L1_deriv (d := rA * n₁ 0) h0_sub1).comp 0
      ((hasDerivAt_id (0 : ℝ)).sub_const α₁)
    have hd2 := (lemma_L1_deriv (d := rB * n₂ 0) h0_sub2).comp 0
      ((hasDerivAt_id (0 : ℝ)).sub_const α₂)
    convert hd1.sub hd2 using 1
    · rfl
    · ring
  have hderiv_zero : polarLineRadius (rA * n₁ 0) (0 - α₁) * Real.tan (0 - α₁) =
      polarLineRadius (rB * n₂ 0) (0 - α₂) * Real.tan (0 - α₂) := by
    have h0 := hg_max.deriv_eq_zero; rw [hg_deriv.deriv] at h0; linarith
  have hl_mk : ∀ {A' n : E2}, ‖n‖ = 1 → A' - Ept ≠ 0 → ⟪n, Ept - A'⟫_ℝ = 0 →
      AffineSubspace.mk' Ept (Submodule.span ℝ {A' - Ept}) =
        AffineSubspace.mk' A' (Submodule.span ℝ {rot90 n}) := by
    intro A' n hn_norm hne horth
    obtain ⟨c, hc⟩ := (inner_eq_zero_iff_rot90 (fun h0 ↦ by simp [h0] at hn_norm)).mp horth
    have hc_ne : c ≠ 0 := fun h0 ↦ hne (by rw [← neg_sub, hc, h0, zero_smul, neg_zero])
    refine AffineSubspace.ext_of_direction_eq ?_
      ⟨A', by
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
        exact ⟨1, by simp⟩, AffineSubspace.self_mem_mk' _ _⟩
    rw [AffineSubspace.direction_mk', AffineSubspace.direction_mk',
      show A' - Ept = (-c) • rot90 n by rw [← neg_sub, hc, neg_smul]]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (-c) (neg_ne_zero.mpr hc_ne)) (rot90 n)
  have hl₁_eq := hl_mk hn₁ (fun h0 ↦ hv₁_ne (by dsimp [v₁]; rw [← neg_sub, h0, neg_zero])) hn₁v
  have hl₂_eq := hl_mk hn₂ (fun h0 ↦ hv₂_ne (by dsimp [v₂]; rw [← neg_sub, h0, neg_zero])) hn₂v
  have hray_eq : AffineSubspace.mk' 0 (Submodule.span ℝ {A₀ - 0}) = rayLine 0 0 := by
    refine AffineSubspace.ext_of_direction_eq ?_
      ⟨0, AffineSubspace.self_mem_mk' _ _, self_mem_rayLine 0 0⟩
    rw [AffineSubspace.direction_mk', show (rayLine (0 : E2) 0).direction =
      Submodule.span ℝ {unitDir 0} by
        ext v; rw [Submodule.mem_span_singleton, ← AffineSubspace.vadd_mem_iff_mem_direction _
          (self_mem_rayLine 0 0), vadd_eq_add, add_comm, mem_rayLine_iff]
        exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, add_left_cancel hs.symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, by rw [hs]⟩⟩,
      sub_zero, show A₀ = rA • unitDir 0 from (smul_unitDir_zero_sa rA).symm]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 rA (by linarith)) (unitDir 0)
  have h1_rot : ⟪rot90 n₁, rot90 (unitDir 0)⟫_ℝ ≠ 0 := by
    rw [inner_rot90_rot90, ← hα₁_dir, inner_unitDir, show α₁ - 0 = α₁ by ring,
      show Real.cos α₁ = n₁ 0 by rw [← unitDir_apply_zero α₁, hα₁_dir]]
    exact hn₁0.ne'
  have h2_rot : ⟪rot90 n₂, rot90 (unitDir 0)⟫_ℝ ≠ 0 := by
    rw [inner_rot90_rot90, ← hα₂_dir, inner_unitDir, show α₂ - 0 = α₂ by ring,
      show Real.cos α₂ = n₂ 0 by rw [← unitDir_apply_zero α₂, hα₂_dir]]
    exact hn₂0.ne'
  have hs1 : ⟪rot90 n₁, A₀ - 0⟫_ℝ / ⟪rot90 n₁, rot90 (unitDir 0)⟫_ℝ =
      polarLineRadius (rA * n₁ 0) (0 - α₁) * Real.tan (0 - α₁) := by
    have hcos1_pos : Real.cos α₁ ≠ 0 := by
      rw [← unitDir_apply_zero α₁, hα₁_dir]; exact hn₁0.ne'
    dsimp [A₀]
    rw [sub_zero, ← smul_unitDir_zero_sa rA, inner_smul_right, inner_rot90_rot90, ← hα₁_dir,
      inner_rot90_unitDir, inner_unitDir, polarLineRadius_def, zero_sub, Real.cos_neg,
      Real.tan_neg, Real.tan_eq_sin_div_cos, Real.sin_neg, unitDir_apply_zero, sub_zero]
    field_simp [hcos1_pos]
  have hs2 : ⟪rot90 n₂, B₀ - 0⟫_ℝ / ⟪rot90 n₂, rot90 (unitDir 0)⟫_ℝ =
      polarLineRadius (rB * n₂ 0) (0 - α₂) * Real.tan (0 - α₂) := by
    have hcos2_pos : Real.cos α₂ ≠ 0 := by
      rw [← unitDir_apply_zero α₂, hα₂_dir]; exact hn₂0.ne'
    dsimp [B₀]
    rw [sub_zero, ← smul_unitDir_zero_sa rB, inner_smul_right, inner_rot90_rot90, ← hα₂_dir,
      inner_rot90_unitDir, inner_unitDir, polarLineRadius_def, zero_sub, Real.cos_neg,
      Real.tan_neg, Real.tan_eq_sin_div_cos, Real.sin_neg, unitDir_apply_zero, sub_zero]
    field_simp [hcos2_pos]
  have hcpp : ConcurrentPerpendiculars
      (AffineSubspace.mk' Ept (Submodule.span ℝ {A₀ - Ept}))
      (AffineSubspace.mk' Ept (Submodule.span ℝ {B₀ - Ept}))
      (AffineSubspace.mk' 0 (Submodule.span ℝ {A₀ - 0})) A₀ B₀ 0 := by
    rw [hl₁_eq, hl₂_eq, hray_eq]
    exact (concurrentPerpendiculars_iff_perp_points_eq
      (P₁ := A₀) (P₂ := B₀) (A₀ := A₀) (B₀ := B₀) (O := 0) (φ := 0) h1_rot h2_rot).mpr
      (by rw [hs1, hs2, hderiv_zero])
  have hB_seg : B₀ ∈ segment ℝ 0 A₀ := by
    refine ⟨1 - rB / rA, rB / rA, sub_nonneg.mpr ((div_le_one (by linarith)).mpr hrBA.le),
      div_nonneg hrB.le (by linarith), by ring, ?_⟩
    dsimp [A₀, B₀]
    rw [smul_zero, zero_add, ← smul_unitDir_zero_sa rA, ← smul_unitDir_zero_sa rB, smul_smul,
      div_mul_cancel₀ _ (by linarith)]
  have hE_off : Ept ∉ AffineSubspace.mk' 0 (Submodule.span ℝ {A₀ - 0}) := fun hmem ↦ by
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub, sub_zero,
      sub_zero] at hmem
    rcases hmem with ⟨t, ht⟩
    have h1 := congr_arg (fun X : E2 ↦ X 1) ht
    dsimp [A₀] at h1
    rw [mul_zero] at h1
    exact hE1 h1.symm
  have hAB : A₀ ≠ B₀ := fun h ↦ by
    have h0 := congr_arg (fun X : E2 ↦ X 0) h
    simp only [A₀, B₀, Matrix.cons_val_zero] at h0
    linarith
  have hBO : B₀ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun X : E2 ↦ X 0) h
    simp only [B₀, PiLp.zero_apply, Matrix.cons_val_zero] at h0
    linarith
  obtain ⟨hθ_pos, hθ_lt⟩ := angle_exterior_cpp_acute hB_seg hBO hAB hE_off hcpp
  exact ⟨hθ_pos, hθ_lt, hcpp⟩

end SegmentAndAngleImpossibility

end Papers.arxiv_2506_07252
