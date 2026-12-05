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

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2506_07252.PlanarGeometry

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Planar Chords Through an Interior Point of Convex and Smooth Sets

Section 2.1 (lines 366–673) of Kenderov, Mushkarov, and Nikolov (`arXiv:2506.07252`):
supporting lines, chord endpoints/length, Prop. 5 & Cor. 6, Prop. 7, Def. 8 & Rockafellar's
criterion, Lemma 9,
Prop. 10 & Cor. 11 & Rem. 12 (ii), and Lemma 13.

## Formalization Notes

None.
-/

public section

open Set Filter Topology
open scoped Real InnerProductSpace

namespace Papers.arxiv_2506_07252

/-! ### Helper geometry lemmas in `E2` -/

private lemma ne_zero_of_norm_one {v : E2} (hv : ‖v‖ = 1) : v ≠ 0 := by
  rintro rfl; norm_num at hv

private lemma unitDir_add_eq (α φ : ℝ) :
    unitDir (α + φ) = Real.cos φ • unitDir α + Real.sin φ • rot90 (unitDir α) := by
  ext i; fin_cases i <;>
    simp [unitDir_apply_zero, unitDir_apply_one, Real.cos_add, Real.sin_add] <;> ring

@[fun_prop] lemma continuous_unitDir : Continuous unitDir := by
  rw [show unitDir = fun φ ↦ Real.cos φ • unitDir 0 + Real.sin φ • rot90 (unitDir 0) from
    funext fun φ ↦ by simpa using unitDir_add_eq 0 φ]; fun_prop

lemma unitDir_add_pi (φ : ℝ) : unitDir (φ + Real.pi) = -unitDir φ := by rw [unitDir_add_eq]; simp

private lemma rayLine_add_pi (O : E2) (φ : ℝ) : rayLine O (φ + Real.pi) = rayLine O φ := by
  ext X; simp only [mem_rayLine_iff, unitDir_add_pi, smul_neg]
  exact ⟨fun ⟨t, h⟩ ↦ ⟨-t, by simpa using h⟩, fun ⟨t, h⟩ ↦ ⟨-t, by simpa using h⟩⟩

private lemma inner_unitDir_symm (α φ : ℝ) : ⟪unitDir α, unitDir φ⟫_ℝ = Real.cos (φ - α) := by
  rw [inner_unitDir, show α - φ = -(φ - α) by ring, Real.cos_neg]

private lemma cos_pos_ioo {x : ℝ} (hx : x ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩

private lemma eventually_sub_mem_ioo {φ α : ℝ} (h : φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    ∀ᶠ θ in 𝓝 φ, θ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
  (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds h)

private lemma eventually_add_pi_sub_ioo {φ α : ℝ}
    (h : (φ + Real.pi) - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    ∀ᶠ θ in 𝓝 φ, (θ + Real.pi) - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
  (by fun_prop : ContinuousAt (fun θ ↦ θ + Real.pi) φ).tendsto.eventually
    (eventually_sub_mem_ioo h)

private lemma basis_decomp_e2 {e : E2} (he : ‖e‖ = 1) (v : E2) :
    v = ⟪e, v⟫_ℝ • e + ⟪rot90 e, v⟫_ℝ • rot90 e := by
  have h1 := congr_arg (· ^ 2) he
  rw [one_pow, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two] at h1
  simp only [RCLike.inner_apply, conj_trivial, ← sq] at h1
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, rot90_apply_zero, rot90_apply_one, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial] <;>
    first | linear_combination -v 0 * h1 | linear_combination -v 1 * h1

private lemma inner_basis_right {e : E2} (he : ‖e‖ = 1) (x y : ℝ) :
    ⟪rot90 e, x • e + y • rot90 e⟫_ℝ = y := by simp [inner_add_right, inner_smul_right, he]

private lemma exists_unitDir_near {v : E2} (hv : ‖v‖ = 1) {φ : ℝ} (hpos : 0 < ⟪unitDir φ, v⟫_ℝ) :
    ∃ α : ℝ, unitDir α = v ∧ φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
  have hv_eq := basis_decomp_e2 (norm_unitDir φ) v
  have h1 := congr_arg (⟪·, v⟫_ℝ) hv_eq
  rw [real_inner_self_eq_norm_sq, hv, one_pow, inner_add_left, inner_smul_left, inner_smul_left,
    conj_trivial, conj_trivial] at h1
  set z : ℂ := ⟨⟪unitDir φ, v⟫_ℝ, ⟪rot90 (unitDir φ), v⟫_ℝ⟩
  have hzn : ‖z‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]; dsimp [z]; linarith
  have hzne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hzn; norm_num at hzn
  have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (show 0 < z.re from hpos))
  refine ⟨φ + z.arg, ?_, by rw [abs_lt] at harg; exact ⟨by linarith, by linarith⟩⟩
  rw [unitDir_add_eq, show Real.cos z.arg = z.re by rw [Complex.cos_arg hzne, hzn, div_one],
    show Real.sin z.arg = z.im by rw [Complex.sin_arg z, hzn, div_one], ← hv_eq]

private lemma mem_mk'_span_iff {P v X : E2} :
    X ∈ AffineSubspace.mk' P (Submodule.span ℝ {v}) ↔ ∃ t : ℝ, X - P = t • v := by
  simp only [AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub, eq_comm]

private lemma dist_add_smul_unitDir (O : E2) {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    dist O (O + r • unitDir φ) = r := by
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_unitDir, mul_one,
    Real.norm_of_nonneg hr]

private lemma span_smul_eq {v : E2} {s : ℝ} (hs : s ≠ 0) :
    Submodule.span ℝ {s • v} = Submodule.span ℝ {v} :=
  Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs) v

private lemma affineSubspace_eq_mk'_rot90 {P : E2} {p : AffineSubspace ℝ E2} {n : E2}
    (hP : P ∈ p) (hdim : Module.finrank ℝ p.direction = 1) (hn : ‖n‖ = 1)
    (hmem : rot90 n ∈ p.direction) :
    p = AffineSubspace.mk' P (Submodule.span ℝ {rot90 n}) :=
  AffineSubspace.ext_of_direction_eq (by
    rw [AffineSubspace.direction_mk']
    exact (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
      (by rw [hdim, finrank_span_singleton fun h0 ↦ by
        rw [← norm_rot90, h0, norm_zero] at hn; norm_num at hn])).symm)
    ⟨P, hP, AffineSubspace.self_mem_mk' _ _⟩

private lemma affine_combo_plane {P₀ e n : E2} {a b x₁ x₂ y₁ y₂ : ℝ} (hab : a + b = 1) :
    a • (P₀ + x₁ • e + y₁ • n) + b • (P₀ + x₂ • e + y₂ • n) =
      P₀ + (a * x₁ + b * x₂) • e + (a * y₁ + b * y₂) • n := by
  nth_rw 3 [← one_smul ℝ P₀]; rw [← hab]; module

private lemma exists_half_ball_step_of_interior {C : Set E2} {X : E2} (hX : X ∈ interior C) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : E2, ‖v‖ = 1 → X + (r / 2) • v ∈ C := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hX) with ⟨r, hr, hball⟩
  exact ⟨r, hr, fun v hv ↦ hball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg (by positivity), hv, mul_one]; linarith)⟩

private lemma linear_le_of_interior_lt {C : Set E2} (hC_conv : Convex ℝ C)
    (hC_int : (interior C).Nonempty) {f : E2 →L[ℝ] ℝ} {u : ℝ}
    (hf : ∀ z ∈ interior C, f z < u) {X : E2} (hX : X ∈ C) : f X ≤ u :=
  (isClosed_Iic.preimage f.continuous).closure_subset_iff.mpr (fun z hz ↦ (hf z hz).le)
    (hC_conv.closure_interior_eq_closure_of_nonempty_interior hC_int ▸ subset_closure hX)

/-! ### Supporting lines in `E2` -/

/-- A line `l` in `E2` is **supporting** for `C` at `A` if `A ∈ C ∩ l`, `dim l = 1`, and `C`
lies in a closed half-plane bounded by `l` (lines 366–367). -/
def IsSupportingLine2D (C : Set E2) (A : E2) (l : AffineSubspace ℝ E2) : Prop :=
  A ∈ C ∧ A ∈ l ∧ Module.finrank ℝ l.direction = 1 ∧
    ∃ n : E2, n ≠ 0 ∧ (∀ v ∈ l.direction, ⟪n, v⟫_ℝ = 0) ∧ ∀ X ∈ C, ⟪n, X - A⟫_ℝ ≤ 0

lemma isSupportingLine2D_iff {C : Set E2} {A : E2} {l : AffineSubspace ℝ E2} :
    IsSupportingLine2D C A l ↔ A ∈ C ∧ A ∈ l ∧ Module.finrank ℝ l.direction = 1 ∧
      ∃ n : E2, n ≠ 0 ∧ (∀ v ∈ l.direction, ⟪n, v⟫_ℝ = 0) ∧ ∀ X ∈ C, ⟪n, X - A⟫_ℝ ≤ 0 := Iff.rfl

lemma IsSupportingLine2D.mem_set {C : Set E2} {A : E2} {l : AffineSubspace ℝ E2}
    (h : IsSupportingLine2D C A l) : A ∈ C := h.1
lemma IsSupportingLine2D.mem_line {C : Set E2} {A : E2} {l : AffineSubspace ℝ E2}
    (h : IsSupportingLine2D C A l) : A ∈ l := h.2.1
lemma IsSupportingLine2D.finrank_direction {C : Set E2} {A : E2} {l : AffineSubspace ℝ E2}
    (h : IsSupportingLine2D C A l) : Module.finrank ℝ l.direction = 1 := h.2.2.1

private lemma isSupportingLine2D_mk'_rot90 {C : Set E2} {A n : E2} (hA : A ∈ C) (hn : n ≠ 0)
    (hhalf : ∀ X ∈ C, ⟪n, X - A⟫_ℝ ≤ 0) :
    IsSupportingLine2D C A (AffineSubspace.mk' A (Submodule.span ℝ {rot90 n})) := by
  refine ⟨hA, AffineSubspace.self_mem_mk' _ _, ?_, n, hn, ?_, hhalf⟩
  · rw [AffineSubspace.direction_mk', finrank_span_singleton]
    exact fun h0 ↦ hn (by simpa using congr_arg rot90 h0)
  · intro v hv; rw [AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hv
    rcases hv with ⟨t, rfl⟩; rw [inner_smul_right, inner_self_rot90, mul_zero]

lemma IsSupportingLine2D.exists_unit_normal {C : Set E2} {A : E2} {l : AffineSubspace ℝ E2}
    (h : IsSupportingLine2D C A l) :
    ∃ n : E2, ‖n‖ = 1 ∧ l = AffineSubspace.mk' A (Submodule.span ℝ {rot90 n}) ∧
      ∀ X ∈ C, ⟪n, X - A⟫_ℝ ≤ 0 := by
  rcases h with ⟨_, hAl, hdim, n₀, hn₀, horth, hhalf⟩; set n := (‖n₀‖)⁻¹ • n₀
  have hn : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn₀)]
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := l.direction)
    (fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega)
  obtain ⟨t, ht⟩ := (inner_eq_zero_iff_rot90 (ne_zero_of_norm_one hn)).mp
    (by rw [inner_smul_left, conj_trivial, horth v hv, mul_zero])
  have ht0 : t ≠ 0 := by rintro rfl; simp [ht] at hv0
  refine ⟨n, hn, affineSubspace_eq_mk'_rot90 hAl hdim hn
    (by rw [← inv_smul_smul₀ ht0 (rot90 n), ← ht]; exact l.direction.smul_mem t⁻¹ hv),
    fun X hX ↦ ?_⟩
  rw [inner_smul_left, conj_trivial]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hhalf X hX)

lemma IsSupportingLine2D.not_mem_interior {C : Set E2} {A : E2} {l : AffineSubspace ℝ E2}
    (h : IsSupportingLine2D C A l) {X : E2} (hXl : X ∈ l) : X ∉ interior C := fun hXint ↦ by
  rcases h.exists_unit_normal with ⟨n, hn, rfl, hhalf⟩
  rcases mem_mk'_span_iff.mp hXl with ⟨t, ht⟩
  rcases exists_half_ball_step_of_interior hXint with ⟨r, _, hstep⟩
  have hle := hhalf _ (hstep n hn)
  rw [add_sub_right_comm, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn,
    one_pow, mul_one, ht, inner_smul_right, inner_self_rot90, mul_zero, zero_add] at hle; linarith

/-- Existence of a supporting line at every boundary point of a closed convex set in `E2` with
nonempty interior (lines 368–370). -/
theorem exists_isSupportingLine2D_of_mem_frontier {C : Set E2} {A : E2}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty)
    (hA : A ∈ frontier C) : ∃ l : AffineSubspace ℝ E2, IsSupportingLine2D C A l := by
  rw [hC_closed.frontier_eq] at hA
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC_conv.interior isOpen_interior hA.2
  set n : E2 := (InnerProductSpace.toDual ℝ E2).symm f
  have hfn : ∀ x : E2, ⟪n, x⟫_ℝ = f x := fun _ ↦ InnerProductSpace.toDual_symm_apply
  rcases hC_int with ⟨y₀, hy₀⟩
  refine ⟨_, isSupportingLine2D_mk'_rot90 (n := n) hA.1 (fun h0 ↦ ?_) fun X hX ↦ ?_⟩
  · have hlt := hf y₀ hy₀
    simp only [← hfn, h0, inner_zero_left] at hlt
    exact lt_irrefl (0 : ℝ) hlt
  · rw [inner_sub_right, sub_nonpos, hfn, hfn]
    exact linear_le_of_interior_lt hC_conv ⟨y₀, hy₀⟩ hf hX

/-! ### Chords through an interior point of a closed convex set -/

/-- Set of rotation angles `φ` for which `rayLine O φ ∩ C` is bounded (lines 441–444). -/
@[expose] def finiteChordSet (C : Set E2) (O : E2) : Set ℝ :=
  {φ : ℝ | Bornology.IsBounded ((rayLine O φ : Set E2) ∩ C)}

lemma mem_finiteChordSet_iff {C : Set E2} {O : E2} {φ : ℝ} :
    φ ∈ finiteChordSet C O ↔ Bornology.IsBounded ((rayLine O φ : Set E2) ∩ C) := Iff.rfl
lemma finiteChordSet_eq_univ_of_isCompact {C : Set E2} (hC : IsCompact C) (O : E2) :
    finiteChordSet C O = univ := eq_univ_of_forall fun _ ↦ hC.isBounded.subset inter_subset_right

/-- Forward radial distance `|OÃ(φ)|` along `rayLine O φ`. -/
@[expose] noncomputable def chordForwardRadius (C : Set E2) (O : E2) (φ : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ O + t • unitDir φ ∈ C}

/-- Backward radial distance `|OB̃(φ)|` along `rayLine O φ`. -/
@[expose] noncomputable def chordBackwardRadius (C : Set E2) (O : E2) (φ : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ O - t • unitDir φ ∈ C}

/-- Forward chord endpoint `Ã(φ) = O + chordForwardRadius C O φ • unitDir φ`. -/
@[expose] noncomputable def chordForwardEndpoint (C : Set E2) (O : E2) (φ : ℝ) : E2 :=
  O + chordForwardRadius C O φ • unitDir φ

/-- Backward chord endpoint `B̃(φ) = O - chordBackwardRadius C O φ • unitDir φ`. -/
@[expose] noncomputable def chordBackwardEndpoint (C : Set E2) (O : E2) (φ : ℝ) : E2 :=
  O - chordBackwardRadius C O φ • unitDir φ

/-- Chord length `f̃(φ) = dist (Ã φ) (B̃ φ)` cut by `rayLine O φ` from `C` (line 373). -/
@[expose] noncomputable def convexChordLength (C : Set E2) (O : E2) (φ : ℝ) : ℝ :=
  dist (chordForwardEndpoint C O φ) (chordBackwardEndpoint C O φ)

lemma chordBackwardRadius_eq_forward_add_pi (C : Set E2) (O : E2) (φ : ℝ) :
    chordBackwardRadius C O φ = chordForwardRadius C O (φ + Real.pi) := by
  simp only [chordBackwardRadius, chordForwardRadius, unitDir_add_pi, smul_neg, sub_eq_add_neg]
lemma chordBackwardEndpoint_eq_forward_add_pi (C : Set E2) (O : E2) (φ : ℝ) :
    chordBackwardEndpoint C O φ = chordForwardEndpoint C O (φ + Real.pi) := by
  simp only [chordBackwardEndpoint, chordForwardEndpoint, chordBackwardRadius_eq_forward_add_pi,
    unitDir_add_pi, smul_neg, sub_eq_add_neg]
lemma finiteChordSet_add_pi_iff {C : Set E2} {O : E2} {φ : ℝ} :
    φ + Real.pi ∈ finiteChordSet C O ↔ φ ∈ finiteChordSet C O := by
  simp [finiteChordSet, rayLine_add_pi]

private lemma mem_set_of_mem_ray_segment {C : Set E2} {O : E2} (hC_conv : Convex ℝ C)
    (hO : O ∈ interior C) {v : E2} {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : O + t • v ∈ C) : O + s • v ∈ C := by
  rcases eq_or_lt_of_le hst with rfl | hlt; · exact ht
  have ht_pos : 0 < t := lt_of_le_of_lt hs hlt
  rw [show O + s • v = (1 - s / t) • O + (s / t) • (O + t • v) by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ ht_pos.ne', sub_smul, one_smul]; abel]
  exact hC_conv (interior_subset hO) ht (sub_nonneg.mpr ((div_le_one ht_pos).mpr hlt.le))
    (div_nonneg hs ht_pos.le) (by ring)

lemma chordForwardRadius_bddAbove {C : Set E2} {O : E2} {φ : ℝ}
    (hφ : φ ∈ finiteChordSet C O) : BddAbove {t : ℝ | 0 ≤ t ∧ O + t • unitDir φ ∈ C} := by
  rcases (mem_finiteChordSet_iff.mp hφ).subset_closedBall O with ⟨R, hR⟩
  refine ⟨max R 0, fun t ⟨ht0, htC⟩ ↦ ?_⟩
  have hd := hR ⟨mem_rayLine_iff.mpr ⟨t, rfl⟩, htC⟩
  rw [Metric.mem_closedBall, dist_comm, dist_add_smul_unitDir O ht0] at hd
  exact hd.trans (le_max_left _ _)

lemma chordBackwardRadius_bddAbove {C : Set E2} {O : E2} {φ : ℝ}
    (hφ : φ ∈ finiteChordSet C O) : BddAbove {t : ℝ | 0 ≤ t ∧ O - t • unitDir φ ∈ C} := by
  simpa only [unitDir_add_pi, smul_neg, sub_eq_add_neg] using
    chordForwardRadius_bddAbove (finiteChordSet_add_pi_iff.mpr hφ)

lemma chordForwardRadius_pos {C : Set E2} {O : E2} (hO : O ∈ interior C)
    {φ : ℝ} (hφ : φ ∈ finiteChordSet C O) : 0 < chordForwardRadius C O φ := by
  rcases exists_half_ball_step_of_interior hO with ⟨r, _, hstep⟩
  exact lt_of_lt_of_le (by positivity)
    (le_csSup (chordForwardRadius_bddAbove hφ) ⟨by positivity, hstep _ (norm_unitDir φ)⟩)

lemma chordBackwardRadius_pos {C : Set E2} {O : E2} (hO : O ∈ interior C)
    {φ : ℝ} (hφ : φ ∈ finiteChordSet C O) : 0 < chordBackwardRadius C O φ :=
  chordBackwardRadius_eq_forward_add_pi C O φ ▸
    chordForwardRadius_pos hO (finiteChordSet_add_pi_iff.mpr hφ)

lemma chordForwardEndpoint_mem_frontier {C : Set E2} {O : E2} (hC_closed : IsClosed C)
    (hO : O ∈ interior C) {φ : ℝ} (hφ : φ ∈ finiteChordSet C O) :
    chordForwardEndpoint C O φ ∈ frontier C := by
  have hmem := (isClosed_Ici.inter (hC_closed.preimage (by fun_prop))).csSup_mem
    ⟨0, le_rfl, by simpa using interior_subset hO⟩ (chordForwardRadius_bddAbove hφ)
  refine hC_closed.frontier_eq ▸ ⟨hmem.2, fun hint ↦ ?_⟩
  rcases exists_half_ball_step_of_interior hint with ⟨r, _, hstep⟩
  have hmem' := hstep (unitDir φ) (norm_unitDir φ)
  rw [chordForwardEndpoint, add_assoc, ← add_smul] at hmem'
  have hle := le_csSup (chordForwardRadius_bddAbove hφ) ⟨add_nonneg hmem.1 (by positivity), hmem'⟩
  change chordForwardRadius C O φ + r / 2 ≤ chordForwardRadius C O φ at hle; linarith

lemma chordBackwardEndpoint_mem_frontier {C : Set E2} {O : E2} (hC_closed : IsClosed C)
    (hO : O ∈ interior C) {φ : ℝ} (hφ : φ ∈ finiteChordSet C O) :
    chordBackwardEndpoint C O φ ∈ frontier C :=
  chordBackwardEndpoint_eq_forward_add_pi C O φ ▸
    chordForwardEndpoint_mem_frontier hC_closed hO (finiteChordSet_add_pi_iff.mpr hφ)

lemma rayLine_inter_eq_segment {C : Set E2} {O : E2} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hO : O ∈ interior C) {φ : ℝ} (hφ : φ ∈ finiteChordSet C O) :
    (rayLine O φ : Set E2) ∩ C =
      segment ℝ (chordForwardEndpoint C O φ) (chordBackwardEndpoint C O φ) := by
  have hA := (hC_closed.frontier_eq ▸ chordForwardEndpoint_mem_frontier hC_closed hO hφ).1
  have hB := (hC_closed.frontier_eq ▸ chordBackwardEndpoint_mem_frontier hC_closed hO hφ).1
  set r₁ := chordForwardRadius C O φ; set r₂ := chordBackwardRadius C O φ
  have hr₁ := chordForwardRadius_pos hO hφ; have hr₂ := chordBackwardRadius_pos hO hφ
  ext X; constructor
  · rintro ⟨hXl, hXC⟩; rcases mem_rayLine_iff.mp hXl with ⟨t, rfl⟩
    have ht_le : t ≤ r₁ := (le_total t 0).elim (fun _ ↦ by linarith)
      (fun h ↦ le_csSup (chordForwardRadius_bddAbove hφ) ⟨h, hXC⟩)
    have ht_ge : -r₂ ≤ t := (le_total 0 t).elim (fun _ ↦ by linarith) fun h ↦ neg_le.mp
      (le_csSup (chordBackwardRadius_bddAbove hφ) ⟨neg_nonneg.mpr h, by simpa [sub_eq_add_neg]⟩)
    rw [segment_eq_image]; set s := (r₁ - t) / (r₁ + r₂); have hne : r₁ + r₂ ≠ 0 := by linarith
    refine ⟨s, ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    dsimp only [chordForwardEndpoint, chordBackwardEndpoint]
    rw [show (1 - s) • (O + r₁ • unitDir φ) + s • (O - r₂ • unitDir φ) =
        O + ((1 - s) * r₁ - s * r₂) • unitDir φ by module,
      show (1 - s) * r₁ - s * r₂ = t by dsimp [s]; field_simp [hne]; ring]
  · intro hX; refine ⟨?_, hC_conv.segment_subset hA hB hX⟩
    rw [segment_eq_image] at hX; rcases hX with ⟨s, _, rfl⟩
    exact mem_rayLine_iff.mpr ⟨(1 - s) * r₁ - s * r₂,
      by dsimp only [chordForwardEndpoint, chordBackwardEndpoint]; module⟩

private lemma convexChordLength_eq_add_radii {C : Set E2} {O : E2} (hO : O ∈ interior C)
    {φ : ℝ} (hφ : φ ∈ finiteChordSet C O) :
    convexChordLength C O φ = chordForwardRadius C O φ + chordBackwardRadius C O φ := by
  have hr₁ := chordForwardRadius_pos hO hφ; have hr₂ := chordBackwardRadius_pos hO hφ
  rw [convexChordLength, chordForwardEndpoint, chordBackwardEndpoint, dist_eq_norm,
    add_sub_sub_cancel, ← add_smul, norm_smul, norm_unitDir, mul_one,
    Real.norm_of_nonneg (by linarith)]

lemma convexChordLength_eq_add {C : Set E2} {O : E2} (hO : O ∈ interior C)
    {φ : ℝ} (hφ : φ ∈ finiteChordSet C O) :
    convexChordLength C O φ =
      dist O (chordForwardEndpoint C O φ) + dist O (chordBackwardEndpoint C O φ) := by
  rw [convexChordLength_eq_add_radii hO hφ, chordForwardEndpoint,
    dist_add_smul_unitDir O (chordForwardRadius_pos hO hφ).le,
    chordBackwardEndpoint_eq_forward_add_pi, chordForwardEndpoint,
    ← chordBackwardRadius_eq_forward_add_pi,
    dist_add_smul_unitDir O (chordBackwardRadius_pos hO hφ).le]

lemma isOpen_finiteChordSet {C : Set E2} {O : E2} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hO : O ∈ interior C) : IsOpen (finiteChordSet C O) := by
  rw [isOpen_iff_mem_nhds]; intro φ₀ hφ₀
  rcases (mem_finiteChordSet_iff.mp hφ₀).subset_closedBall O with ⟨R₀, hR₀⟩
  set R : ℝ := max R₀ 0 + 1; have hR_pos : 0 < R := by positivity
  have hnot : ∀ s : ℝ, |s| = R → O + s • unitDir φ₀ ∉ C := fun s hs hmem ↦ by
    have hd := hR₀ ⟨mem_rayLine_iff.mpr ⟨s, rfl⟩, hmem⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitDir, mul_one,
      Real.norm_eq_abs, hs] at hd; linarith [le_max_left R₀ 0]
  filter_upwards [(by fun_prop : ContinuousAt (fun φ ↦ O + R • unitDir φ) φ₀).preimage_mem_nhds
      (hC_closed.isOpen_compl.mem_nhds (hnot R (abs_of_pos hR_pos))),
    (by fun_prop : ContinuousAt (fun φ ↦ O - R • unitDir φ) φ₀).preimage_mem_nhds
      (hC_closed.isOpen_compl.mem_nhds (by
        simpa [sub_eq_add_neg, neg_smul] using hnot (-R) (by simp [abs_of_pos hR_pos])))] with
    φ hn1 hn2
  refine mem_finiteChordSet_iff.mpr (Metric.isBounded_iff_subset_closedBall O |>.mpr ⟨R, ?_⟩)
  rintro X ⟨hXl, hXC⟩; rcases mem_rayLine_iff.mp hXl with ⟨t, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitDir, mul_one,
    Real.norm_eq_abs, abs_le]
  refine ⟨by_contra fun hlt ↦ hn2 ?_, by_contra fun hlt ↦ hn1 ?_⟩ <;> push Not at hlt
  · simpa [sub_eq_add_neg, smul_neg] using mem_set_of_mem_ray_segment hC_conv hO hR_pos.le
      (by linarith) (by simpa [smul_neg, neg_smul] using hXC : O + (-t) • (-unitDir φ) ∈ C)
  · exact mem_set_of_mem_ray_segment hC_conv hO hR_pos.le hlt.le hXC

lemma continuousAt_chordForwardRadius {C : Set E2} {O : E2} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hO : O ∈ interior C) {φ₀ : ℝ} (hφ₀ : φ₀ ∈ finiteChordSet C O) :
    ContinuousAt (chordForwardRadius C O) φ₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  set r₀ := chordForwardRadius C O φ₀; have hr₀ : 0 < r₀ := chordForwardRadius_pos hO hφ₀
  set δ := min (ε / 2) (r₀ / 2); have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hnot_out : O + (r₀ + δ) • unitDir φ₀ ∉ C := fun hmem ↦ by
    have hle := le_csSup (chordForwardRadius_bddAbove hφ₀) ⟨by linarith, hmem⟩
    change r₀ + δ ≤ r₀ at hle; linarith
  have hin_int : O + (r₀ - δ) • unitDir φ₀ ∈ interior C := by
    have hA_mem := (hC_closed.frontier_eq ▸ chordForwardEndpoint_mem_frontier hC_closed hO hφ₀).1
    rw [show O + (r₀ - δ) • unitDir φ₀ = (δ / r₀) • O + (1 - δ / r₀) • (O + r₀ • unitDir φ₀) by
      rw [smul_add, smul_smul, sub_mul, one_mul, div_mul_cancel₀ _ hr₀.ne']
      simp [sub_smul]; module]
    exact hC_conv.combo_interior_self_mem_interior hO hA_mem (div_pos hδ hr₀)
      (sub_nonneg.mpr ((div_le_one hr₀).mpr (by linarith [min_le_right (ε / 2) (r₀ / 2)])))
      (by ring)
  filter_upwards [(isOpen_finiteChordSet hC_closed hC_conv hO).mem_nhds hφ₀,
    (by fun_prop : ContinuousAt (fun φ ↦ O + (r₀ + δ) • unitDir φ) φ₀).preimage_mem_nhds
      (hC_closed.isOpen_compl.mem_nhds hnot_out),
    (by fun_prop : ContinuousAt (fun φ ↦ O + (r₀ - δ) • unitDir φ) φ₀).preimage_mem_nhds
      (isOpen_interior.mem_nhds hin_int)] with φ hφ_fin hn_out hn_in
  have hge : r₀ - δ ≤ chordForwardRadius C O φ := le_csSup (chordForwardRadius_bddAbove hφ_fin)
    ⟨by linarith [min_le_right (ε / 2) (r₀ / 2)], interior_subset hn_in⟩
  have hle : chordForwardRadius C O φ ≤ r₀ + δ := by_contra fun hgt ↦ by
    push Not at hgt; exact hn_out (mem_set_of_mem_ray_segment hC_conv hO (by linarith) hgt.le
      (hC_closed.frontier_eq ▸ chordForwardEndpoint_mem_frontier hC_closed hO hφ_fin).1)
  rw [Real.dist_eq, abs_lt]; have := min_le_left (ε / 2) (r₀ / 2); exact ⟨by linarith, by linarith⟩

lemma continuousAt_chordBackwardRadius {C : Set E2} {O : E2} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hO : O ∈ interior C) {φ₀ : ℝ} (hφ₀ : φ₀ ∈ finiteChordSet C O) :
    ContinuousAt (chordBackwardRadius C O) φ₀ := by
  rw [show chordBackwardRadius C O = fun φ ↦ chordForwardRadius C O (φ + Real.pi) from
    funext (chordBackwardRadius_eq_forward_add_pi C O)]
  exact ContinuousAt.comp (g := chordForwardRadius C O) (f := (· + Real.pi))
    (continuousAt_chordForwardRadius hC_closed hC_conv hO (finiteChordSet_add_pi_iff.mpr hφ₀))
    (by fun_prop)

lemma continuousAt_chordForwardEndpoint {C : Set E2} {O : E2} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hO : O ∈ interior C) {φ₀ : ℝ} (hφ₀ : φ₀ ∈ finiteChordSet C O) :
    ContinuousAt (chordForwardEndpoint C O) φ₀ :=
  continuousAt_const.add ((continuousAt_chordForwardRadius hC_closed hC_conv hO hφ₀).smul
    (continuous_unitDir.continuousAt (x := φ₀)))

lemma continuousAt_chordBackwardEndpoint {C : Set E2} {O : E2} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hO : O ∈ interior C) {φ₀ : ℝ} (hφ₀ : φ₀ ∈ finiteChordSet C O) :
    ContinuousAt (chordBackwardEndpoint C O) φ₀ :=
  continuousAt_const.sub ((continuousAt_chordBackwardRadius hC_closed hC_conv hO hφ₀).smul
    (continuous_unitDir.continuousAt (x := φ₀)))

lemma continuousAt_convexChordLength {C : Set E2} {O : E2} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hO : O ∈ interior C) {φ₀ : ℝ} (hφ₀ : φ₀ ∈ finiteChordSet C O) :
    ContinuousAt (convexChordLength C O) φ₀ :=
  (continuousAt_chordForwardEndpoint hC_closed hC_conv hO hφ₀).dist
    (continuousAt_chordBackwardEndpoint hC_closed hC_conv hO hφ₀)

/-! ### Tangent lines, smooth curves, and Rockafellar's equivalence -/

/-- A line `p` is **tangent** to `γ ⊂ E2` at `P₀` if `P₀ ∈ γ ∩ p`, `dim p = 1`, and on some
disk `Metric.ball P₀ r`, `γ ∩ Metric.ball P₀ r` is the graph over `p` of a continuous function
differentiable at `P₀` with derivative `0` (Definition 8, lines 477–486). -/
def IsTangentLine2D (γ : Set E2) (P₀ : E2) (p : AffineSubspace ℝ E2) : Prop :=
  P₀ ∈ γ ∧ P₀ ∈ p ∧ Module.finrank ℝ p.direction = 1 ∧
    ∃ (r : ℝ) (e : E2) (h : ℝ → ℝ),
      0 < r ∧ ‖e‖ = 1 ∧ p = AffineSubspace.mk' P₀ (Submodule.span ℝ {e}) ∧
      Continuous h ∧ HasDerivAt h 0 0 ∧
      γ ∩ Metric.ball P₀ r =
        {X : E2 | X ∈ Metric.ball P₀ r ∧ ⟪rot90 e, X - P₀⟫_ℝ = h ⟪e, X - P₀⟫_ℝ}

lemma isTangentLine2D_iff {γ : Set E2} {P₀ : E2} {p : AffineSubspace ℝ E2} :
    IsTangentLine2D γ P₀ p ↔ P₀ ∈ γ ∧ P₀ ∈ p ∧ Module.finrank ℝ p.direction = 1 ∧
      ∃ (r : ℝ) (e : E2) (h : ℝ → ℝ),
        0 < r ∧ ‖e‖ = 1 ∧ p = AffineSubspace.mk' P₀ (Submodule.span ℝ {e}) ∧
        Continuous h ∧ HasDerivAt h 0 0 ∧
        γ ∩ Metric.ball P₀ r =
          {X : E2 | X ∈ Metric.ball P₀ r ∧ ⟪rot90 e, X - P₀⟫_ℝ = h ⟪e, X - P₀⟫_ℝ} := Iff.rfl

/-- A curve `γ ⊂ E2` is **smooth** if it admits a tangent line at every point (line 487). -/
def IsSmoothCurve2D (γ : Set E2) : Prop :=
  ∀ P ∈ γ, ∃ p : AffineSubspace ℝ E2, IsTangentLine2D γ P p

lemma isSmoothCurve2D_iff {γ : Set E2} :
    IsSmoothCurve2D γ ↔ ∀ P ∈ γ, ∃ p : AffineSubspace ℝ E2, IsTangentLine2D γ P p := Iff.rfl

/-- A convex set `C ⊂ E2` is **smooth** if `frontier C` has a tangent at every point
(lines 591–593). -/
def IsSmoothConvex2D (C : Set E2) : Prop := Convex ℝ C ∧ IsSmoothCurve2D (frontier C)

lemma isSmoothConvex2D_iff {C : Set E2} :
    IsSmoothConvex2D C ↔ Convex ℝ C ∧ IsSmoothCurve2D (frontier C) := Iff.rfl

lemma IsTangentLine2D.exists_graph_from_origin {γ : Set E2} {P₀ O' : E2}
    {p : AffineSubspace ℝ E2} (htan : IsTangentLine2D γ P₀ p) (hO' : O' ∈ p)
    {u : E2} (hu : ‖u‖ = 1) (horth : ∀ v ∈ p.direction, ⟪u, v⟫_ℝ = 0) :
    ∃ (r p₀ : ℝ) (h : ℝ → ℝ),
      0 < r ∧ P₀ = O' + p₀ • rot90 u ∧ Continuous h ∧ HasDerivAt h 0 p₀ ∧
      γ ∩ Metric.ball P₀ r =
        {X : E2 | X ∈ Metric.ball P₀ r ∧ ⟪u, X - O'⟫_ℝ = h ⟪rot90 u, X - O'⟫_ℝ} := by
  rcases htan with ⟨_, hP₀p, _, r, e, h₀, hr, he, hp_eq, _, hderiv₀, hgraph₀⟩
  have hu_ne := ne_zero_of_norm_one hu
  obtain ⟨s, hs⟩ := (inner_eq_zero_iff_rot90 hu_ne).mp (horth e
    (by rw [hp_eq, AffineSubspace.direction_mk']
        exact Submodule.subset_span (Set.mem_singleton e)))
  have hs_pm : s = 1 ∨ s = -1 := by
    have h1 : ‖s • rot90 u‖ = 1 := by rwa [← hs]
    rwa [norm_smul, norm_rot90, hu, mul_one, Real.norm_eq_abs, abs_eq zero_le_one] at h1
  obtain ⟨p₀, hp₀⟩ := (inner_eq_zero_iff_rot90 hu_ne).mp (horth (P₀ - O')
    (by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hP₀p hO'))
  have hP₀_eq : P₀ = O' + p₀ • rot90 u := eq_add_of_sub_eq' hp₀
  set h : ℝ → ℝ := fun t ↦ -s * h₀ (s * (t - p₀))
  refine ⟨r, p₀, h, hr, hP₀_eq, by fun_prop, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t ↦ s * (t - p₀)) s p₀ := by
      simpa using ((hasDerivAt_id p₀).sub_const p₀).const_mul s
    exact (((show HasDerivAt h₀ 0 (s * (p₀ - p₀)) by simpa using hderiv₀).comp p₀ h1).const_mul
      (-s)).congr_deriv (by ring)
  · rw [hgraph₀]; ext X; simp only [mem_ofPred_eq, and_congr_right_iff]; intro _
    have hsub : X - P₀ = (X - O') - p₀ • rot90 u := by rw [hP₀_eq]; abel
    have h1 : ⟪rot90 e, X - P₀⟫_ℝ = -s * ⟪u, X - O'⟫_ℝ := by
      simp only [hsub, hs, rot90_smul, rot90_rot90, smul_neg, inner_sub_right, inner_smul_right,
        inner_self_rot90, mul_zero, inner_neg_left, inner_smul_left, conj_trivial]; ring
    have h2 : ⟪e, X - P₀⟫_ℝ = s * (⟪rot90 u, X - O'⟫_ℝ - p₀) := by
      simp only [hsub, hs, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow, mul_one]; ring
    rw [h1, h2]; dsimp [h]
    rcases hs_pm with rfl | rfl <;> exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma hasDerivAt_zero_of_concave_on_Icc {h : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hh_conc : ConcaveOn ℝ (Icc (-r₀) r₀) h) (hh_zero : h 0 = 0)
    (hunique_slope : ∀ m : ℝ, (∀ t ∈ Ioo (-r₀) r₀, h t ≤ m * t) → m = 0) :
    HasDerivAt h 0 0 := by
  have h0_int : (0 : ℝ) ∈ interior (Icc (-r₀) r₀) := by rw [interior_Icc]; exact ⟨by linarith, hr₀⟩
  have hneg := hh_conc.neg
  set dR := derivWithin (-h) (Ioi 0) 0; set dL := derivWithin (-h) (Iio 0) 0
  have hm_zero : ∀ m ∈ Icc (-dR) (-dL), m = 0 := fun m hm ↦ hunique_slope m fun t ht ↦ by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hs := hneg.slope_le_leftDeriv_of_mem_interior ⟨ht.1.le, ht.2.le⟩ h0_int hlt
      simp only [slope_def_field, Pi.neg_apply, hh_zero, neg_zero, zero_sub, neg_neg,
        div_neg] at hs
      exact (le_div_iff_of_neg hlt).mp (by linarith [hm.2])
    · simp [hh_zero]
    · have hs := hneg.rightDeriv_le_slope_of_mem_interior h0_int ⟨ht.1.le, ht.2.le⟩ hgt
      simp only [slope_def_field, Pi.neg_apply, hh_zero, neg_zero, sub_zero, neg_div] at hs
      exact (div_le_iff₀ hgt).mp (by linarith [hm.1])
  have hle := hneg.leftDeriv_le_rightDeriv_of_mem_interior h0_int
  have h_union := ((hneg.hasDerivWithinAt_leftDeriv_of_mem_interior h0_int).Iic_of_Iio.congr_deriv
    (neg_eq_zero.mp (hm_zero (-dL) ⟨by linarith, le_rfl⟩))).union
    ((hneg.hasDerivWithinAt_rightDeriv_of_mem_interior h0_int).Ici_of_Ioi.congr_deriv
      (neg_eq_zero.mp (hm_zero (-dR) ⟨le_rfl, by linarith⟩)))
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at h_union; simpa [neg_zero] using h_union.neg

private lemma exists_inward_point_of_unique_supporting {C : Set E2} {P₀ n : E2}
    {p : AffineSubspace ℝ E2} (hC_conv : Convex ℝ C) (hC_int : (interior C).Nonempty)
    (hp_supp : IsSupportingLine2D C P₀ p) (hn : ‖n‖ = 1)
    (hp_eq : p = AffineSubspace.mk' P₀ (Submodule.span ℝ {rot90 n}))
    (hhalf : ∀ X ∈ C, ⟪n, X - P₀⟫_ℝ ≤ 0)
    (hp_uniq : ∀ l : AffineSubspace ℝ E2, IsSupportingLine2D C P₀ l → l = p) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ P₀ - s₀ • n ∈ interior C := by
  by_contra hnone; push Not at hnone
  have hconv_ray : Convex ℝ ((fun s : ℝ ↦ P₀ - s • n) '' Ioi 0) := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ a b ha hb hab
    refine ⟨a * s₁ + b * s₂, ?_, by nth_rw 1 [← one_smul ℝ P₀, ← hab]; module⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos; · simpa [show b = 1 by linarith] using hs₂
    exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hs₁) (mul_nonneg hb hs₂.out.le)
  obtain ⟨f, u, hf_int, hf_ray⟩ := geometric_hahn_banach_open hC_conv.interior isOpen_interior
    hconv_ray (Set.disjoint_left.mpr (by rintro _ hX ⟨s, hs, rfl⟩; exact hnone s hs hX))
  have hle_u : ∀ X ∈ C, f X ≤ u := fun X hX ↦ linear_le_of_interior_lt hC_conv hC_int hf_int hX
  have hfP₀_eq : f P₀ = u := le_antisymm (hle_u P₀ hp_supp.mem_set) (ge_of_tendsto (by
    simpa using ((by fun_prop : Continuous fun s : ℝ ↦ f (P₀ - s • n)).tendsto 0).mono_left
      nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun s hs ↦ hf_ray _ ⟨s, hs, rfl⟩))
  have hfn_nonpos : f n ≤ 0 := by
    have h1 := hf_ray (P₀ - 1 • n) ⟨1, zero_lt_one, rfl⟩; simp only [one_smul, map_sub] at h1
    linarith
  rcases hC_int with ⟨y₀, hy₀⟩; set m : E2 := (InnerProductSpace.toDual ℝ E2).symm f
  have hfm : ∀ x : E2, ⟪m, x⟫_ℝ = f x := fun _ ↦ InnerProductSpace.toDual_symm_apply
  have hlt := hf_int y₀ hy₀; rw [← hfP₀_eq] at hlt
  have hmem_l : P₀ + rot90 m ∈ p := by
    rw [← hp_uniq _ (isSupportingLine2D_mk'_rot90 (n := m) hp_supp.mem_set (fun h0 ↦ by
        rw [← hfm, ← hfm, h0, inner_zero_left, inner_zero_left] at hlt; exact lt_irrefl (0 : ℝ) hlt)
      fun X hX ↦ by rw [inner_sub_right, sub_nonpos, hfm, hfm, hfP₀_eq]; exact hle_u X hX),
      mem_mk'_span_iff, add_sub_cancel_left]; exact ⟨1, by simp⟩
  rcases mem_mk'_span_iff.mp (hp_eq ▸ hmem_l) with ⟨t, ht⟩
  have hmn : m = t • n := neg_inj.mp (by
    rw [add_sub_cancel_left] at ht; simpa [smul_neg] using congr_arg rot90 ht)
  have hfn_eq : f n = t := by
    rw [← hfm, hmn, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  have hy₀_lt : ⟪n, y₀ - P₀⟫_ℝ < 0 := lt_of_le_of_ne (hhalf y₀ (interior_subset hy₀)) fun heq0 ↦
    hp_supp.not_mem_interior (X := y₀) (hp_eq ▸ mem_mk'_span_iff.mpr
      ((inner_eq_zero_iff_rot90 (ne_zero_of_norm_one hn)).mp heq0)) hy₀
  have hlt_y₀ : t * ⟪n, y₀ - P₀⟫_ℝ < 0 := by
    simp only [← hfm, hmn, inner_smul_left, conj_trivial] at hlt; rw [inner_sub_right]; linarith
  nlinarith

private lemma isSupportingLine2D_unique_of_isTangentLine2D {C : Set E2} {P₀ : E2}
    {p : AffineSubspace ℝ E2} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_int : (interior C).Nonempty) (hP₀ : P₀ ∈ frontier C)
    (htan : IsTangentLine2D (frontier C) P₀ p) :
    IsSupportingLine2D C P₀ p ∧ ∀ l : AffineSubspace ℝ E2, IsSupportingLine2D C P₀ l → l = p := by
  rcases htan with ⟨_, _, _, r, e, h, hr, he, hp_eq, hcont, hderiv, hgraph⟩
  have hh0 : h 0 = 0 := by
    have hm : P₀ ∈ frontier C ∩ Metric.ball P₀ r := ⟨hP₀, Metric.mem_ball_self hr⟩
    rw [hgraph] at hm; simpa using hm.2.symm
  have hcurve_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), P₀ + t • e + h t • rot90 e ∈ C := by
    refine Filter.eventually_of_mem ((by fun_prop : ContinuousAt (fun t : ℝ ↦
      P₀ + t • e + h t • rot90 e) 0).preimage_mem_nhds
      (by simpa [hh0] using Metric.ball_mem_nhds P₀ hr)) fun t hball ↦ ?_
    have hm : P₀ + t • e + h t • rot90 e ∈
        {X : E2 | X ∈ Metric.ball P₀ r ∧ ⟪rot90 e, X - P₀⟫_ℝ = h ⟪e, X - P₀⟫_ℝ} :=
      ⟨hball, by rw [show P₀ + t • e + h t • rot90 e - P₀ = t • e + h t • rot90 e by abel,
        show ⟪e, t • e + h t • rot90 e⟫_ℝ = t by simp [inner_add_right, inner_smul_right, he],
        inner_basis_right he]⟩
    rw [← hgraph] at hm; exact (hC_closed.frontier_eq ▸ hm.1).1
  have hl_eq_p : ∀ l : AffineSubspace ℝ E2, IsSupportingLine2D C P₀ l → l = p := fun l hl ↦ by
    rcases hl.exists_unit_normal with ⟨n, hn, hl_eq, hhalf⟩
    set g : ℝ → ℝ := fun t ↦ ⟪n, t • e + h t • rot90 e⟫_ℝ
    have hg_deriv : HasDerivAt g ⟪n, e⟫_ℝ 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ⟪n, e⟫_ℝ).add
        (hderiv.mul_const ⟪n, rot90 e⟫_ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
          dsimp only [g]; rw [inner_add_right, inner_smul_right, inner_smul_right]; rfl)
    have hg_max : IsLocalMax g 0 := hcurve_nhds.mono fun t ht ↦ by
      dsimp only [g]; rw [hh0, zero_smul, zero_smul, add_zero, inner_zero_right]
      have hi := hhalf _ ht
      rwa [show P₀ + t • e + h t • rot90 e - P₀ = t • e + h t • rot90 e by abel] at hi
    obtain ⟨s, hs⟩ := (inner_eq_zero_iff_rot90 (ne_zero_of_norm_one he)).mp
      (by rw [real_inner_comm]; exact hg_deriv.deriv ▸ hg_max.deriv_eq_zero)
    have hs0 : -s ≠ 0 := fun h0 ↦ by
      rw [hs, neg_eq_zero.mp h0, zero_smul, norm_zero] at hn; norm_num at hn
    rw [hl_eq, hp_eq, hs, rot90_smul, rot90_rot90, smul_neg, ← neg_smul, span_smul_eq hs0]
  obtain ⟨l₀, hl₀⟩ := exists_isSupportingLine2D_of_mem_frontier hC_closed hC_conv hC_int hP₀
  exact ⟨hl_eq_p l₀ hl₀ ▸ hl₀, hl_eq_p⟩

private lemma isTangentLine2D_of_unique_isSupportingLine2D {C : Set E2} {P₀ : E2}
    {p : AffineSubspace ℝ E2} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_int : (interior C).Nonempty) (hP₀ : P₀ ∈ frontier C) (hp_supp : IsSupportingLine2D C P₀ p)
    (hp_uniq : ∀ l : AffineSubspace ℝ E2, IsSupportingLine2D C P₀ l → l = p) :
    IsTangentLine2D (frontier C) P₀ p := by
  rcases hp_supp.exists_unit_normal with ⟨n, hn, hp_eq, hhalf⟩
  set e : E2 := -rot90 n; have he : ‖e‖ = 1 := by simp [e, hn]
  have hrot_e : rot90 e = n := by simp [e]
  have hp_eq' : p = AffineSubspace.mk' P₀ (Submodule.span ℝ {e}) := by
    rw [hp_eq, show rot90 n = (-1 : ℝ) • e by simp [e], span_smul_eq (by norm_num)]
  have hdecomp (X : E2) : X = P₀ + ⟪e, X - P₀⟫_ℝ • e + ⟪n, X - P₀⟫_ℝ • n := by
    have hd := basis_decomp_e2 he (X - P₀); rw [hrot_e] at hd
    nth_rw 1 [← sub_add_cancel X P₀, hd]; abel
  obtain ⟨s₀, hs₀, hY₁⟩ :=
    exists_inward_point_of_unique_supporting hC_conv hC_int hp_supp hn hp_eq hhalf hp_uniq
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hY₁) with ⟨r₁, hr₁, hballY₁⟩
  set r₀ : ℝ := r₁ / 4; have hr₀ : 0 < r₀ := by positivity
  have hbase : ∀ t ∈ Icc (-2 * r₀) (2 * r₀), P₀ + t • e + (-s₀) • n ∈ interior C := fun t ht ↦
    interior_maximal hballY₁ Metric.isOpen_ball (by
      have hr₁' : 2 * r₀ < r₁ := by dsimp [r₀]; linarith
      rw [Metric.mem_ball, dist_eq_norm, show P₀ + t • e + (-s₀) • n - (P₀ - s₀ • n) =
        t • e by module, norm_smul, he, mul_one, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set S_slice : ℝ → Set ℝ := fun t ↦ {y : ℝ | P₀ + t • e + y • n ∈ C}
  have hS_bound : ∀ t y, y ∈ S_slice t → y ≤ 0 := fun t y hy ↦ by
    have hle := hhalf _ hy
    rwa [show P₀ + t • e + y • n - P₀ = t • e + y • n by abel, ← hrot_e, inner_basis_right he]
      at hle
  have hS_bdd : ∀ t, BddAbove (S_slice t) := fun t ↦ ⟨0, hS_bound t⟩
  set h₀ : ℝ → ℝ := fun t ↦ sSup (S_slice t)
  have hh₀_mem : ∀ t ∈ Icc (-2 * r₀) (2 * r₀), h₀ t ∈ S_slice t := fun t ht ↦
    (hC_closed.preimage (by fun_prop)).csSup_mem
      ⟨-s₀, (interior_subset (hbase t ht) : P₀ + t • e + (-s₀) • n ∈ C)⟩ (hS_bdd t)
  have hh₀_zero : h₀ 0 = 0 := le_antisymm
    (csSup_le ⟨-s₀, (interior_subset (hbase 0 ⟨by linarith, by linarith⟩) :
      P₀ + (0 : ℝ) • e + (-s₀) • n ∈ C)⟩ (hS_bound 0))
    (le_csSup (hS_bdd 0) (by simpa [S_slice] using hp_supp.mem_set))
  have hh₀_conc : ConcaveOn ℝ (Icc (-2 * r₀) (2 * r₀)) h₀ :=
    ⟨convex_Icc _ _, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ le_csSup (hS_bdd _) (by
      change P₀ + (a * t₁ + b * t₂) • e + (a * h₀ t₁ + b * h₀ t₂) • n ∈ C
      rw [← affine_combo_plane hab]; exact hC_conv (hh₀_mem t₁ ht₁) (hh₀_mem t₂ ht₂) ha hb hab)⟩
  set h : ℝ → ℝ := fun t ↦ h₀ (max (-r₀) (min r₀ t))
  have hh_eq : ∀ t ∈ Icc (-r₀) r₀, h t = h₀ t := fun t ht ↦ by
    dsimp [h]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hh_cont : Continuous h := ((ConcaveOn.continuousOn isOpen_Ioo
      (hh₀_conc.subset Ioo_subset_Icc_self (convex_Ioo _ _))).mono
      (Icc_subset_Ioo (by linarith) (by linarith))).comp_continuous
      (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hderiv_h : HasDerivAt h 0 0 := hasDerivAt_zero_of_concave_on_Icc hr₀
    ((hh₀_conc.subset (Icc_subset_Icc (by linarith) (by linarith)) (convex_Icc _ _)).congr
      fun t ht ↦ (hh_eq t ht).symm)
    (by rw [hh_eq 0 ⟨by linarith, by linarith⟩, hh₀_zero]) fun m hmt ↦ by
      set nm : E2 := n - m • e
      have hnm_ne : nm ≠ 0 := fun h0 ↦ by
        have h1 := congr_arg (⟪n, ·⟫_ℝ) (sub_eq_zero.mp h0)
        rw [real_inner_self_eq_norm_sq, hn, one_pow, inner_smul_right, ← hrot_e,
          inner_rot90_self, mul_zero] at h1; norm_num at h1
      have hsupp_nm := isSupportingLine2D_mk'_rot90 (n := nm) hp_supp.mem_set hnm_ne fun X hX ↦ by
        set tx := ⟪e, X - P₀⟫_ℝ; set yx := ⟪n, X - P₀⟫_ℝ
        rw [show ⟪nm, X - P₀⟫_ℝ = yx - m * tx by simp [nm, tx, yx, inner_sub_left, inner_smul_left],
          sub_nonpos]
        set s : ℝ := min 1 (r₀ / (2 * (|tx| + 1)))
        have hs_pos : 0 < s := lt_min zero_lt_one (by positivity)
        have hmem_s : P₀ + (s * tx) • e + (s * yx) • n ∈ C := by
          rw [show P₀ + (s * tx) • e + (s * yx) • n = (1 - s) • P₀ + s • X by
            nth_rw 1 [hdecomp X]; dsimp only [tx, yx]; module]
          exact hC_conv hp_supp.mem_set hX (sub_nonneg.mpr (min_le_left _ _)) hs_pos.le (by ring)
        have hstx_mem : s * tx ∈ Ioo (-r₀) r₀ := by
          have hle := (le_div_iff₀ (by positivity)).mp (min_le_right 1 (r₀ / (2 * (|tx| + 1))))
          exact abs_lt.mp (by rw [abs_mul, abs_of_pos hs_pos]; nlinarith [abs_nonneg tx])
        have hyx_le_h : s * yx ≤ h (s * tx) :=
          hh_eq (s * tx) ⟨hstx_mem.1.le, hstx_mem.2.le⟩ ▸ le_csSup (hS_bdd _) hmem_s
        nlinarith [hmt (s * tx) hstx_mem]
      have hmem_p : P₀ + rot90 nm ∈ p := by
        rw [← hp_uniq _ hsupp_nm, mem_mk'_span_iff, add_sub_cancel_left]; exact ⟨1, by simp⟩
      rw [hp_eq', mem_mk'_span_iff, add_sub_cancel_left] at hmem_p; rcases hmem_p with ⟨t, ht⟩
      have h0 : ⟪e, nm⟫_ℝ = 0 := by
        rw [← inner_rot90_rot90, hrot_e, ht, inner_smul_right, ← hrot_e, inner_rot90_self, mul_zero]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
        ← hrot_e, inner_self_rot90, zero_sub, neg_eq_zero] at h0; linarith
  set r : ℝ := min (r₀ / 2) (s₀ / 2)
  refine ⟨hP₀, hp_supp.mem_line, hp_supp.finrank_direction, r, e, h,
    lt_min (by positivity) (by positivity), he, hp_eq', hh_cont, hderiv_h, ?_⟩
  rw [inter_comm]; ext X; simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
  intro hXball; rw [Metric.mem_ball, dist_eq_norm] at hXball
  set tx := ⟪e, X - P₀⟫_ℝ; set yx := ⟪n, X - P₀⟫_ℝ
  have htx_abs : |tx| < r :=
    lt_of_le_of_lt (by simpa [he] using abs_real_inner_le_norm e (X - P₀)) hXball
  have hyx_abs : |yx| < r :=
    lt_of_le_of_lt (by simpa [hn] using abs_real_inner_le_norm n (X - P₀)) hXball
  have htx_mem : tx ∈ Icc (-r₀) r₀ :=
    ⟨by linarith [(abs_lt.mp htx_abs).1, min_le_left (r₀ / 2) (s₀ / 2)],
     by linarith [(abs_lt.mp htx_abs).2, min_le_left (r₀ / 2) (s₀ / 2)]⟩
  have htx_2 : tx ∈ Icc (-2 * r₀) (2 * r₀) := ⟨by linarith [htx_mem.1], by linarith [htx_mem.2]⟩
  have hX_eq : X = P₀ + tx • e + yx • n := hdecomp X
  rw [hC_closed.frontier_eq, Set.mem_sdiff, hrot_e, hh_eq tx htx_mem]
  refine ⟨fun ⟨_, h2⟩ ↦ le_antisymm
    (le_csSup (hS_bdd tx) (by change P₀ + tx • e + yx • n ∈ C; rwa [← hX_eq]))
    (not_lt.mp fun hlt ↦ h2 ?_), fun (heq : yx = h₀ tx) ↦
      ⟨by rw [hX_eq, heq]; exact hh₀_mem tx htx_2, fun hXint ↦ ?_⟩⟩
  · have hyx_gt : -s₀ < yx := by linarith [(abs_lt.mp hyx_abs).1, min_le_right (r₀ / 2) (s₀ / 2)]
    have hden : 0 < h₀ tx - (-s₀) := by linarith
    set b : ℝ := (h₀ tx - yx) / (h₀ tx - (-s₀))
    rw [hX_eq, show yx = b * (-s₀) + (1 - b) * h₀ tx by dsimp [b]; field_simp [hden.ne']; ring,
      show P₀ + tx • e + (b * -s₀ + (1 - b) * h₀ tx) • n =
        b • (P₀ + tx • e + (-s₀) • n) + (1 - b) • (P₀ + tx • e + h₀ tx • n) by
        rw [affine_combo_plane (by ring), show b * tx + (1 - b) * tx = tx by ring]]
    exact hC_conv.combo_interior_self_mem_interior (hbase tx htx_2) (hh₀_mem tx htx_2)
      (div_pos (by linarith) hden) (sub_nonneg.mpr ((div_lt_one hden).mpr (by linarith)).le)
      (by ring)
  · rcases exists_half_ball_step_of_interior (C := C) (X := X) hXint with ⟨ε, _, hstep⟩
    have hmem := hstep n hn; rw [hX_eq, heq, add_assoc, ← add_smul] at hmem
    have hle := le_csSup (hS_bdd tx) hmem; change h₀ tx + ε / 2 ≤ h₀ tx at hle; linarith

/-- **Rockafellar's criterion in `E2`** (line 576): at `P₀ ∈ frontier C` of a closed convex set
`C` with nonempty interior, a line `p` is tangent to `frontier C` if and only if `p` is the unique
supporting line of `C` at `P₀`. -/
theorem isTangentLine2D_frontier_iff_unique_isSupportingLine2D {C : Set E2} {P₀ : E2}
    {p : AffineSubspace ℝ E2} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_int : (interior C).Nonempty) (hP₀ : P₀ ∈ frontier C) :
    IsTangentLine2D (frontier C) P₀ p ↔
      IsSupportingLine2D C P₀ p ∧ ∀ l : AffineSubspace ℝ E2, IsSupportingLine2D C P₀ l → l = p :=
  ⟨isSupportingLine2D_unique_of_isTangentLine2D hC_closed hC_conv hC_int hP₀,
   fun ⟨h1, h2⟩ ↦ isTangentLine2D_of_unique_isSupportingLine2D hC_closed hC_conv hC_int hP₀ h1 h2⟩

/-! ### Lemma 9: Radial derivative linearization along a tangent line -/

private lemma hasDerivAt_polarLineRadius_sub {d α φ : ℝ}
    (hψ : φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (fun θ ↦ polarLineRadius d (θ - α)) (deriv (polarLineRadius d) (φ - α)) φ := by
  change HasDerivAt (polarLineRadius d ∘ fun θ ↦ θ - α) _ φ
  rw [(lemma_L1_deriv (d := d) hψ).deriv]
  simpa using (lemma_L1_deriv (d := d) hψ).comp φ ((hasDerivAt_id φ).sub_const α)

private lemma polarRadius_mem_mk' {O : E2} {d α θ : ℝ}
    (hθ : θ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    O + polarLineRadius d (θ - α) • unitDir θ ∈
      AffineSubspace.mk' (O + d • unitDir α) (Submodule.span ℝ {rot90 (unitDir α)}) := by
  rw [mem_mk'_span_iff, add_sub_add_left_eq_sub,
    show unitDir θ = unitDir (α + (θ - α)) by ring_nf, unitDir_add_eq, smul_add, smul_smul,
    polarLineRadius_def, inv_mul_cancel_right₀ (cos_pos_ioo hθ).ne' d]
  exact ⟨polarLineRadius d (θ - α) * Real.sin (θ - α), by rw [polarLineRadius_def]; module⟩

private lemma exists_polarLineRep {O P₀ : E2} {p : AffineSubspace ℝ E2}
    (hP₀p : P₀ ∈ p) (hOp : O ∉ p) (hdim : Module.finrank ℝ p.direction = 1)
    {r₀ ψ₀ : ℝ} (hr₀ : 0 < r₀) (hP₀_ray : P₀ = O + r₀ • unitDir ψ₀) :
    ∃ (d α : ℝ), 0 < d ∧ ψ₀ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      p = AffineSubspace.mk' (O + d • unitDir α) (Submodule.span ℝ {rot90 (unitDir α)}) ∧
      (∀ X ∈ p, ⟪unitDir α, X - O⟫_ℝ = d) ∧ polarLineRadius d (ψ₀ - α) = r₀ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := p.direction)
    (fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega)
  set n₀ : E2 := rot90 ((‖v‖)⁻¹ • v)
  have hn₀ : ‖n₀‖ = 1 := by
    rw [norm_rot90, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hp_eq₀ := affineSubspace_eq_mk'_rot90 hP₀p hdim hn₀
    (by simpa [n₀] using p.direction.smul_mem (-(‖v‖)⁻¹) hv)
  have hne0 : ⟪n₀, P₀ - O⟫_ℝ ≠ 0 := fun h0 ↦ hOp (hp_eq₀ ▸ mem_mk'_span_iff.mpr (by
    obtain ⟨t, ht⟩ := (inner_eq_zero_iff_rot90 (ne_zero_of_norm_one hn₀)).mp h0
    exact ⟨-t, by rw [← neg_sub, ht]; module⟩))
  set n : E2 := if 0 < ⟪n₀, P₀ - O⟫_ℝ then n₀ else -n₀
  have hn : ‖n‖ = 1 := by dsimp [n]; split_ifs <;> simp [hn₀]
  set d : ℝ := ⟪n, P₀ - O⟫_ℝ
  have hd : 0 < d := by
    dsimp [d, n]; split_ifs with hp; · exact hp
    rw [inner_neg_left]; push Not at hp; exact neg_pos.mpr (lt_of_le_of_ne hp hne0)
  have hcos_pos : 0 < ⟪unitDir ψ₀, n⟫_ℝ := by
    have : d = r₀ * ⟪unitDir ψ₀, n⟫_ℝ := by
      dsimp [d]; rw [hP₀_ray, add_sub_cancel_left, inner_smul_right, real_inner_comm]
    nlinarith
  obtain ⟨α, hunit_α, hψ_mem⟩ := exists_unitDir_near hn hcos_pos
  have hp_eq_P₀ : p = AffineSubspace.mk' P₀ (Submodule.span ℝ {rot90 (unitDir α)}) := by
    rw [hp_eq₀, hunit_α]; dsimp [n]; split_ifs; · rfl
    rw [rot90_neg, ← neg_one_smul ℝ, span_smul_eq (by norm_num)]
  have hinner_p : ∀ X ∈ p, ⟪unitDir α, X - O⟫_ℝ = d := fun X hX ↦ by
    rcases mem_mk'_span_iff.mp (hp_eq_P₀ ▸ hX) with ⟨t, ht⟩
    rw [show X - O = (X - P₀) + (P₀ - O) by abel, inner_add_right, ht, inner_smul_right,
      inner_self_rot90, mul_zero, zero_add, hunit_α]
  have hp_eq : p = AffineSubspace.mk' (O + d • unitDir α)
      (Submodule.span ℝ {rot90 (unitDir α)}) :=
    AffineSubspace.ext_of_direction_eq (by rw [hp_eq_P₀]; simp) ⟨P₀, hP₀p, mem_mk'_span_iff.mpr <|
      (inner_eq_zero_iff_rot90 (unitDir_ne_zero α)).mp (by
        rw [show P₀ - (O + d • unitDir α) = (P₀ - O) - d • unitDir α by abel,
          inner_sub_right, hinner_p P₀ hP₀p, inner_smul_right, real_inner_self_eq_norm_sq,
          norm_unitDir, one_pow, mul_one, sub_self])⟩
  have hd_eq_r : d = r₀ * Real.cos (ψ₀ - α) := by
    have h1 := hinner_p P₀ hP₀p
    rw [hP₀_ray, add_sub_cancel_left, inner_smul_right, inner_unitDir_symm] at h1; exact h1.symm
  exact ⟨d, α, hd, hψ_mem, hp_eq, hinner_p, by
    rw [polarLineRadius_def, hd_eq_r, mul_assoc, mul_inv_cancel₀ (cos_pos_ioo hψ_mem).ne', mul_one]⟩

/-- **Lemma 9** (`\label{linearization}`, lines 532–572): if line `p` is tangent to `γ` at `P₀`
and `O ∉ p`, then the radial distance functions `ρ̃(φ) = dist O (Ã φ)` along `γ` (continuous at
`φ₀` with `Ã φ₀ = P₀`) and `ρ(φ) = dist O (A φ)` along `p` are differentiable at `φ₀` and satisfy
`HasDerivAt (fun φ ↦ dist O (A_tilde φ)) (deriv (fun φ ↦ dist O (A φ)) φ₀) φ₀`. -/
theorem lemma_radial_linearization {γ : Set E2} {P₀ O : E2} {p : AffineSubspace ℝ E2}
    (htan : IsTangentLine2D γ P₀ p) (hOp : O ∉ p)
    {A_tilde A : ℝ → E2} {φ₀ : ℝ}
    (hA_tilde_cont : ContinuousAt A_tilde φ₀) (hA_tilde_0 : A_tilde φ₀ = P₀)
    (hA_tilde_mem : ∀ᶠ φ in 𝓝 φ₀, A_tilde φ ∈ γ ∧ A_tilde φ ∈ rayLine O φ)
    (hA_0 : A φ₀ = P₀) (hA_mem : ∀ᶠ φ in 𝓝 φ₀, A φ ∈ p ∧ A φ ∈ rayLine O φ) :
    DifferentiableAt ℝ (fun φ ↦ dist O (A_tilde φ)) φ₀ ∧
    DifferentiableAt ℝ (fun φ ↦ dist O (A φ)) φ₀ ∧
    HasDerivAt (fun φ ↦ dist O (A_tilde φ)) (deriv (fun φ ↦ dist O (A φ)) φ₀) φ₀ := by
  have hP₀γ := htan.1; have hP₀p := htan.2.1
  obtain ⟨_, hP₀_ray0⟩ := hA_mem.self_of_nhds; rw [hA_0] at hP₀_ray0
  rcases mem_rayLine_iff.mp hP₀_ray0 with ⟨s₀, hs₀_eq⟩
  have hs₀_ne : s₀ ≠ 0 := by
    rintro rfl; simp only [zero_smul, add_zero] at hs₀_eq; exact hOp (hs₀_eq ▸ hP₀p)
  set σ_off : ℝ := if 0 < s₀ then 0 else Real.pi
  set ψ : ℝ → ℝ := (· + σ_off); set r₀ : ℝ := |s₀|; have hr₀ : 0 < r₀ := abs_pos.mpr hs₀_ne
  have hP₀_ray : P₀ = O + r₀ • unitDir (ψ φ₀) := by
    dsimp [ψ, σ_off, r₀]; split_ifs with hpos
    · rw [add_zero, abs_of_pos hpos, hs₀_eq]
    · push Not at hpos; rw [abs_of_neg (lt_of_le_of_ne hpos hs₀_ne), unitDir_add_pi,
        neg_smul, smul_neg, neg_neg, hs₀_eq]
  have hray_ψ (φ : ℝ) : rayLine O (ψ φ) = rayLine O φ := by
    dsimp [ψ, σ_off]; split_ifs <;> simp [rayLine_add_pi]
  obtain ⟨d, α, hd, hψ_mem, hp_eq, hinner_p, hrad_eq⟩ :=
    exists_polarLineRep hP₀p hOp htan.2.2.1 hr₀ hP₀_ray
  have horth_α : ∀ v ∈ p.direction, ⟪unitDir α, v⟫_ℝ = 0 := fun v hv ↦ by
    rw [hp_eq, AffineSubspace.direction_mk', Submodule.mem_span_singleton] at hv
    rcases hv with ⟨t, rfl⟩; rw [inner_smul_right, inner_self_rot90, mul_zero]
  obtain ⟨r, p₀, h, hr, hP₀_O', _, hderiv_h, hgraph⟩ := IsTangentLine2D.exists_graph_from_origin
    htan (hp_eq ▸ AffineSubspace.self_mem_mk' _ _) (norm_unitDir α) horth_α
  have hhp₀ : h p₀ = 0 := by
    have hm : P₀ ∈ γ ∩ Metric.ball P₀ r := ⟨hP₀γ, Metric.mem_ball_self hr⟩
    rw [hgraph] at hm; simpa [hP₀_O', inner_smul_right, real_inner_self_eq_norm_sq] using hm.2.symm
  set ρ_line : ℝ → ℝ := fun φ ↦ polarLineRadius d (ψ φ - α)
  have hψ_deriv : HasDerivAt (fun φ ↦ ψ φ - α) 1 φ₀ := by
    simpa [ψ] using ((hasDerivAt_id φ₀).add_const σ_off).sub_const α
  have hρ_line_deriv : HasDerivAt ρ_line (polarLineRadius d (ψ φ₀ - α) * Real.tan (ψ φ₀ - α))
      φ₀ := by
    change HasDerivAt (polarLineRadius d ∘ fun φ ↦ ψ φ - α) _ φ₀
    simpa using (lemma_L1_deriv (d := d) hψ_mem).comp φ₀ hψ_deriv
  have hIoo_nhds : ∀ᶠ φ in 𝓝 φ₀, ψ φ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    hψ_deriv.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hψ_mem)
  have hdist_A_eq : (fun φ ↦ dist O (A φ)) =ᶠ[𝓝 φ₀] ρ_line := by
    filter_upwards [hA_mem, hIoo_nhds] with φ ⟨hAp, hAray⟩ hφ_mem
    rcases mem_rayLine_iff.mp (hray_ψ φ ▸ hAray) with ⟨s, hs⟩
    have hinner := hinner_p (A φ) hAp
    rw [hs, add_sub_cancel_left, inner_smul_right, inner_unitDir_symm] at hinner
    have hs_eq : s = ρ_line φ := by
      dsimp [ρ_line]; rw [polarLineRadius_def, ← hinner, mul_assoc,
        mul_inv_cancel₀ (cos_pos_ioo hφ_mem).ne', mul_one]
    rw [hs, hs_eq, dist_add_smul_unitDir O (polarLineRadius_pos hd hφ_mem).le]
  set s_tilde : ℝ → ℝ := fun φ ↦ ⟪unitDir (ψ φ), A_tilde φ - O⟫_ℝ
  have hs_tilde_cont : ContinuousAt s_tilde φ₀ :=
    (continuous_unitDir.comp (by fun_prop : Continuous ψ)).continuousAt.inner
      (hA_tilde_cont.sub continuousAt_const)
  set t_fn : ℝ → ℝ := fun φ ↦ ⟪rot90 (unitDir α), A_tilde φ - (O + d • unitDir α)⟫_ℝ
  have hs_tilde_formula : ∀ᶠ φ in 𝓝 φ₀, dist O (A_tilde φ) = s_tilde φ ∧
      s_tilde φ = ρ_line φ + h (t_fn φ) / Real.cos (ψ φ - α) ∧
      t_fn φ = s_tilde φ * Real.sin (ψ φ - α) := by
    filter_upwards [hA_tilde_mem,
      hA_tilde_cont.preimage_mem_nhds (by rw [hA_tilde_0]; exact Metric.ball_mem_nhds P₀ hr),
      hs_tilde_cont.eventually (lt_mem_nhds (by
        simpa [s_tilde, hA_tilde_0, hP₀_ray, inner_smul_right] using hr₀)),
      hIoo_nhds] with φ ⟨hγ, hray⟩ hball hs_pos hφ_mem
    rcases mem_rayLine_iff.mp (hray_ψ φ ▸ hray) with ⟨s, hs⟩
    have hA_eq : A_tilde φ = O + s_tilde φ • unitDir (ψ φ) := by
      simp [s_tilde, hs, inner_smul_right]
    have hmem_g : A_tilde φ ∈ γ ∩ Metric.ball P₀ r := ⟨hγ, hball⟩; rw [hgraph] at hmem_g
    have hsub_O' : A_tilde φ - (O + d • unitDir α) =
        s_tilde φ • unitDir (ψ φ) - d • unitDir α := by rw [hA_eq]; abel
    have hlin : s_tilde φ * Real.cos (ψ φ - α) = d + h (t_fn φ) := by
      have h2 := hmem_g.2
      rw [hsub_O', inner_sub_right, inner_smul_right, inner_smul_right, inner_unitDir_symm,
        real_inner_self_eq_norm_sq, norm_unitDir, one_pow, mul_one] at h2
      dsimp [t_fn]; rw [← hsub_O'] at h2; linarith
    refine ⟨by rw [hA_eq, dist_add_smul_unitDir O hs_pos.le], ?_, ?_⟩
    · dsimp [ρ_line]; rw [polarLineRadius_def]; field_simp [(cos_pos_ioo hφ_mem).ne']; linarith
    · dsimp [t_fn]; rw [hsub_O', inner_sub_right, inner_smul_right, inner_smul_right,
        inner_rot90_unitDir, inner_rot90_self, mul_zero, sub_zero]
  have ht_fn_0 : t_fn φ₀ = p₀ := by simp [t_fn, hA_tilde_0, hP₀_O', inner_smul_right]
  have hp₀_tan : p₀ = d * Real.tan (ψ φ₀ - α) := by
    have h0 := ht_fn_0
    rw [show t_fn φ₀ = ⟪rot90 (unitDir α), r₀ • unitDir (ψ φ₀) - d • unitDir α⟫_ℝ by
      simp [t_fn, hA_tilde_0, hP₀_ray, add_sub_add_left_eq_sub]] at h0
    simp only [inner_sub_right, inner_smul_right, inner_rot90_unitDir, inner_rot90_self,
      mul_zero, sub_zero, ← hrad_eq, polarLineRadius_def] at h0
    rw [← h0, Real.tan_eq_sin_div_cos]; ring
  have hc₀ := cos_pos_ioo hψ_mem
  set slope_h : ℝ → ℝ := Function.update (slope h p₀) p₀ 0
  have hq_lim : Tendsto (fun φ ↦ slope_h (t_fn φ)) (𝓝 φ₀) (𝓝 0) := by
    have ht_c : ContinuousAt t_fn φ₀ :=
      (continuousAt_const (y := rot90 (unitDir α))).inner (hA_tilde_cont.sub continuousAt_const)
    simpa [slope_h, Function.comp_def] using (continuousAt_update_same.mpr
      (hasDerivAt_iff_tendsto_slope.mp hderiv_h)).tendsto.comp (ht_fn_0 ▸ ht_c.tendsto)
  have htan_d := (Real.hasDerivAt_tan hc₀.ne').comp φ₀ hψ_deriv
  have hden_lim : Tendsto (fun φ ↦ 1 - slope_h (t_fn φ) * Real.tan (ψ φ - α)) (𝓝[≠] φ₀) (𝓝 1) :=
    by simpa using tendsto_const_nhds.sub ((hq_lim.mono_left nhdsWithin_le_nhds).mul
      (htan_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have hquot_lim : Tendsto (fun φ ↦ slope_h (t_fn φ) *
      ((d * (Real.tan (ψ φ - α) - Real.tan (ψ φ₀ - α))) / (φ - φ₀)) /
      (1 - slope_h (t_fn φ) * Real.tan (ψ φ - α))) (𝓝[≠] φ₀) (𝓝 0) := by
    have hu_slope : Tendsto (fun φ ↦ (d * (Real.tan (ψ φ - α) - Real.tan (ψ φ₀ - α))) /
        (φ - φ₀)) (𝓝[≠] φ₀) (𝓝 (d * (1 / Real.cos (ψ φ₀ - α) ^ 2 * 1))) :=
      (hasDerivAt_iff_tendsto_slope.mp
        ((htan_d.sub_const (Real.tan (ψ φ₀ - α))).const_mul d)).congr
        fun φ ↦ by simp [slope_def_field]
    simpa [Pi.div_def] using
      ((hq_lim.mono_left nhdsWithin_le_nhds).mul hu_slope).div hden_lim one_ne_zero
  have hht_deriv : HasDerivAt (fun φ ↦ h (t_fn φ)) 0 φ₀ := by
    rw [hasDerivAt_iff_tendsto_slope]; refine hquot_lim.congr' ?_
    filter_upwards [hs_tilde_formula.filter_mono nhdsWithin_le_nhds,
      hIoo_nhds.filter_mono nhdsWithin_le_nhds,
      hden_lim.eventually (isOpen_ne.mem_nhds one_ne_zero), self_mem_nhdsWithin] with
      φ ⟨_, hs_dec, ht_eq⟩ hφ_mem hden hne
    have hrel_t : t_fn φ - p₀ =
        d * (Real.tan (ψ φ - α) - Real.tan (ψ φ₀ - α)) + h (t_fn φ) * Real.tan (ψ φ - α) := by
      conv_lhs => rw [ht_eq, hs_dec, hp₀_tan]
      dsimp [ρ_line]; rw [polarLineRadius_def]; simp only [Real.tan_eq_sin_div_cos]
      field_simp [(cos_pos_ioo hφ_mem).ne']; ring
    have hslope_eq : h (t_fn φ) = slope_h (t_fn φ) * (t_fn φ - p₀) := by
      by_cases hy : t_fn φ = p₀; · rw [hy, hhp₀, sub_self, mul_zero]
      simp [slope_h, hy, slope_def_field, hhp₀, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    rw [slope_def_field, ht_fn_0, hhp₀, sub_zero, eq_comm]; field_simp [sub_ne_zero.mpr hne, hden]
    rw [mul_sub, mul_one]; nth_rw 1 [hslope_eq]; rw [hrel_t]; ring
  have hquot_deriv : HasDerivAt (fun φ ↦ h (t_fn φ) / Real.cos (ψ φ - α)) 0 φ₀ := by
    have hcos : HasDerivAt (fun φ ↦ Real.cos (ψ φ - α)) (-Real.sin (ψ φ₀ - α) * 1) φ₀ := by
      change HasDerivAt (Real.cos ∘ fun φ ↦ ψ φ - α) _ φ₀
      exact (Real.hasDerivAt_cos (ψ φ₀ - α)).comp φ₀ hψ_deriv
    convert hht_deriv.div hcos hc₀.ne' using 1; simp [ht_fn_0, hhp₀]
  have hs_tilde_deriv : HasDerivAt s_tilde (deriv ρ_line φ₀) φ₀ := by
    simpa using (hρ_line_deriv.differentiableAt.hasDerivAt.add hquot_deriv).congr_of_eventuallyEq
      (hs_tilde_formula.mono fun _ h ↦ h.2.1)
  have hdist_tilde_deriv := (hdist_A_eq.deriv_eq ▸ hs_tilde_deriv).congr_of_eventuallyEq
    (hs_tilde_formula.mono fun _ h ↦ h.1)
  exact ⟨hdist_tilde_deriv.differentiableAt,
    hρ_line_deriv.differentiableAt.congr_of_eventuallyEq hdist_A_eq, hdist_tilde_deriv⟩

private lemma hasDerivAt_radial_along_tangent {C : Set E2} {O : E2}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hO : O ∈ interior C)
    {ψ d α : ℝ} (hψ : ψ ∈ finiteChordSet C O) (hd : 0 < d)
    (hψ_mem : ψ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) {l : AffineSubspace ℝ E2}
    (hl_eq : l = AffineSubspace.mk' (O + d • unitDir α) (Submodule.span ℝ {rot90 (unitDir α)}))
    (htan : IsTangentLine2D (frontier C) (chordForwardEndpoint C O ψ) l)
    (hOl : O ∉ l) (hpt : O + polarLineRadius d (ψ - α) • unitDir ψ = chordForwardEndpoint C O ψ) :
    HasDerivAt (fun θ ↦ dist O (chordForwardEndpoint C O θ))
      (deriv (polarLineRadius d) (ψ - α)) ψ := by
  have hnhds := eventually_sub_mem_ioo hψ_mem
  have hfin := (isOpen_finiteChordSet hC_closed hC_conv hO).mem_nhds hψ
  have hlin := lemma_radial_linearization
    (A := fun θ ↦ O + polarLineRadius d (θ - α) • unitDir θ) htan hOl
    (continuousAt_chordForwardEndpoint hC_closed hC_conv hO hψ) rfl
    (Filter.Eventually.mono hfin fun θ hθ ↦
      ⟨chordForwardEndpoint_mem_frontier hC_closed hO hθ, mem_rayLine_iff.mpr ⟨_, rfl⟩⟩)
    hpt (hnhds.mono fun θ hθ ↦ ⟨hl_eq ▸ polarRadius_mem_mk' hθ, mem_rayLine_iff.mpr ⟨_, rfl⟩⟩)
  have hdist_eq : (fun θ ↦ dist O (O + polarLineRadius d (θ - α) • unitDir θ)) =ᶠ[𝓝 ψ]
      fun θ ↦ polarLineRadius d (θ - α) :=
    hnhds.mono fun θ hθ ↦ dist_add_smul_unitDir O (polarLineRadius_pos hd hθ).le θ
  have hres := hlin.2.2
  rwa [hdist_eq.deriv_eq, (hasDerivAt_polarLineRadius_sub hψ_mem).deriv] at hres

/-! ### Proposition 5 and Corollary 6: Local minimizers of chord length -/

private lemma chordForwardRadius_le_polar {C : Set E2} {O : E2} (hC_closed : IsClosed C)
    (hO : O ∈ interior C) {d α θ : ℝ} (hθ : θ ∈ finiteChordSet C O)
    (hθ_ioo : θ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    (hhalf : ∀ X ∈ C, ⟪unitDir α, X - O⟫_ℝ ≤ d) :
    chordForwardRadius C O θ ≤ polarLineRadius d (θ - α) := by
  have h1 := hhalf _ (hC_closed.frontier_eq ▸ chordForwardEndpoint_mem_frontier hC_closed hO hθ).1
  rw [chordForwardEndpoint, add_sub_cancel_left, inner_smul_right, inner_unitDir_symm] at h1
  rw [polarLineRadius_def, le_mul_inv_iff₀ (cos_pos_ioo hθ_ioo)]; linarith

private lemma deriv_polarSum_eq_zero_iff_cpp {O A_star B_star : E2} {φ r₁ r₂ d₁ d₂ α₁ α₂ : ℝ}
    (hA_eq : A_star = O + r₁ • unitDir φ) (hB_eq : B_star = O - r₂ • unitDir φ)
    (hψ₁ : φ - α₁ ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    (hψ₂ : (φ + Real.pi) - α₂ ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    (hrad₁ : polarLineRadius d₁ (φ - α₁) = r₁)
    (hrad₂ : polarLineRadius d₂ ((φ + Real.pi) - α₂) = r₂) :
    let l₁ := AffineSubspace.mk' (O + d₁ • unitDir α₁) (Submodule.span ℝ {rot90 (unitDir α₁)})
    let l₂ := AffineSubspace.mk' (O + d₂ • unitDir α₂) (Submodule.span ℝ {rot90 (unitDir α₂)})
    let g := fun θ ↦ polarLineRadius d₁ (θ - α₁) + polarLineRadius d₂ ((θ + Real.pi) - α₂)
    HasDerivAt g (deriv (polarLineRadius d₁) (φ - α₁) +
      deriv (polarLineRadius d₂) ((φ + Real.pi) - α₂)) φ ∧
    (deriv g φ = 0 ↔ ConcurrentPerpendiculars l₁ l₂ (rayLine O φ) A_star B_star O) := by
  intro l₁ l₂ g
  have hgd : HasDerivAt g (deriv (polarLineRadius d₁) (φ - α₁) +
      deriv (polarLineRadius d₂) ((φ + Real.pi) - α₂)) φ := by
    have h2 := (hasDerivAt_polarLineRadius_sub (d := d₂) hψ₂).comp φ ((hasDerivAt_id φ).add_const _)
    rw [mul_one] at h2; exact (hasDerivAt_polarLineRadius_sub (d := d₁) hψ₁).add h2
  have hcos_sub : Real.cos (α₂ - φ) = -Real.cos ((φ + Real.pi) - α₂) := by
    rw [show α₂ - φ = -((φ + Real.pi) - α₂) + Real.pi by ring, Real.cos_add_pi, Real.cos_neg]
  have h1_rot : ⟪rot90 (unitDir α₁), rot90 (unitDir φ)⟫_ℝ ≠ 0 := by
    rw [inner_rot90_rot90, inner_unitDir_symm]; exact (cos_pos_ioo hψ₁).ne'
  have h2_rot : ⟪rot90 (unitDir α₂), rot90 (unitDir φ)⟫_ℝ ≠ 0 := by
    rw [inner_rot90_rot90, inner_unitDir, hcos_sub, neg_ne_zero]; exact (cos_pos_ioo hψ₂).ne'
  have hr₁ : ⟪rot90 (unitDir α₁), A_star - O⟫_ℝ / ⟪rot90 (unitDir α₁), rot90 (unitDir φ)⟫_ℝ =
      polarLineRadius d₁ (φ - α₁) * Real.tan (φ - α₁) := by
    rw [hA_eq, add_sub_cancel_left, inner_smul_right, inner_rot90_unitDir, inner_rot90_rot90,
      inner_unitDir_symm, ← hrad₁, Real.tan_eq_sin_div_cos, mul_div_assoc]
  have hr₂ : ⟪rot90 (unitDir α₂), B_star - O⟫_ℝ / ⟪rot90 (unitDir α₂), rot90 (unitDir φ)⟫_ℝ =
      -(polarLineRadius d₂ ((φ + Real.pi) - α₂) * Real.tan ((φ + Real.pi) - α₂)) := by
    rw [show B_star - O = r₂ • unitDir (φ + Real.pi) by
        rw [hB_eq, sub_sub_cancel_left, unitDir_add_pi, smul_neg],
      inner_smul_right, inner_rot90_unitDir, inner_rot90_rot90, inner_unitDir, hcos_sub,
      ← hrad₂, Real.tan_eq_sin_div_cos]; field_simp [(cos_pos_ioo hψ₂).ne']
  refine ⟨hgd, ?_⟩
  rw [hgd.deriv, (lemma_L1_deriv (d := d₁) hψ₁).deriv, (lemma_L1_deriv (d := d₂) hψ₂).deriv,
    (concurrentPerpendiculars_iff_perp_points_eq h1_rot h2_rot).trans (by rw [hr₁, hr₂])]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma hasDerivAt_convexChordLength_of_tangents {C : Set E2} {O : E2}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hO : O ∈ interior C)
    {φ : ℝ} (hφ : φ ∈ finiteChordSet C O) {t₁ t₂ : AffineSubspace ℝ E2}
    (ht₁ : IsTangentLine2D (frontier C) (chordForwardEndpoint C O φ) t₁)
    (ht₂ : IsTangentLine2D (frontier C) (chordBackwardEndpoint C O φ) t₂)
    (hOt₁ : O ∉ t₁) (hOt₂ : O ∉ t₂) :
    DifferentiableAt ℝ (convexChordLength C O) φ ∧
    (deriv (convexChordLength C O) φ = 0 ↔
      ConcurrentPerpendiculars t₁ t₂ (rayLine O φ)
        (chordForwardEndpoint C O φ) (chordBackwardEndpoint C O φ) O) := by
  obtain ⟨d₁, α₁, hd₁, hψ₁, ht₁_eq, _, hrad₁⟩ :=
    exists_polarLineRep ht₁.2.1 hOt₁ ht₁.2.2.1 (chordForwardRadius_pos hO hφ) rfl
  obtain ⟨d₂, α₂, hd₂, hψ₂, ht₂_eq, _, hrad₂⟩ :=
    exists_polarLineRep ht₂.2.1 hOt₂ ht₂.2.2.1 (chordBackwardRadius_pos hO hφ)
      (by dsimp [chordBackwardEndpoint]; rw [unitDir_add_pi, smul_neg, sub_eq_add_neg])
  have hderiv₁ := hasDerivAt_radial_along_tangent hC_closed hC_conv hO hφ hd₁ hψ₁ ht₁_eq ht₁ hOt₁
    (by dsimp [chordForwardEndpoint]; rw [hrad₁])
  have hderiv₂ : HasDerivAt (fun θ ↦ dist O (chordBackwardEndpoint C O θ))
      (deriv (polarLineRadius d₂) ((φ + Real.pi) - α₂)) φ := by
    have hB_eq := chordBackwardEndpoint_eq_forward_add_pi C O φ
    have h_add := hasDerivAt_radial_along_tangent hC_closed hC_conv hO
      (finiteChordSet_add_pi_iff.mpr hφ) hd₂ hψ₂ ht₂_eq (hB_eq ▸ ht₂) hOt₂
      (hB_eq ▸ (by dsimp [chordBackwardEndpoint]
                   rw [hrad₂, unitDir_add_pi, smul_neg, sub_eq_add_neg]))
    rw [show (fun θ ↦ dist O (chordBackwardEndpoint C O θ)) =
      (fun θ ↦ dist O (chordForwardEndpoint C O θ)) ∘ (· + Real.pi) from
      funext fun θ ↦ by simp [chordBackwardEndpoint_eq_forward_add_pi]]
    simpa using h_add.comp φ ((hasDerivAt_id φ).add_const Real.pi)
  have hfin : ∀ᶠ θ in 𝓝 φ, θ ∈ finiteChordSet C O :=
    (isOpen_finiteChordSet hC_closed hC_conv hO).mem_nhds hφ
  have hlen := (hderiv₁.add hderiv₂).congr_of_eventuallyEq
    (hfin.mono fun _ hθ ↦ convexChordLength_eq_add hO hθ)
  obtain ⟨hgd, hiff⟩ := deriv_polarSum_eq_zero_iff_cpp rfl rfl hψ₁ hψ₂ hrad₁ hrad₂
  exact ⟨hlen.differentiableAt, by rw [hlen.deriv, ← hgd.deriv, ht₁_eq, ht₂_eq]; exact hiff⟩

private lemma supporting_polar_rep {C : Set E2} {O P : E2} {r ψ : ℝ} {l : AffineSubspace ℝ E2}
    (hO : O ∈ interior C) (hr : 0 < r) (hP : P = O + r • unitDir ψ)
    (hl : IsSupportingLine2D C P l) :
    ∃ d α : ℝ, ψ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      l = AffineSubspace.mk' (O + d • unitDir α) (Submodule.span ℝ {rot90 (unitDir α)}) ∧
      polarLineRadius d (ψ - α) = r ∧ ∀ X ∈ C, ⟪unitDir α, X - O⟫_ℝ ≤ d := by
  obtain ⟨d, α, hd, hψ, hl_eq, hinner, hrad⟩ := exists_polarLineRep hl.mem_line
    (fun h ↦ hl.not_mem_interior h hO) hl.finrank_direction hr hP
  refine ⟨d, α, hψ, hl_eq, hrad, fun X hX ↦ ?_⟩
  rcases hl.exists_unit_normal with ⟨n, hn, hl_n, hle⟩
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (by
    have := congr_arg AffineSubspace.direction (hl_n.symm.trans hl_eq)
    rw [AffineSubspace.direction_mk', AffineSubspace.direction_mk'] at this
    exact this ▸ Submodule.subset_span (Set.mem_singleton _))
  have hn_eq : n = s • unitDir α := by
    have h1 := congr_arg rot90 hs; rw [rot90_smul, rot90_rot90, rot90_rot90, smul_neg] at h1
    exact (neg_inj.mp h1).symm
  have hs_pm : s = 1 ∨ s = -1 := by
    have h1 : ‖s • unitDir α‖ = 1 := hn_eq ▸ hn
    rwa [norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs, abs_eq zero_le_one] at h1
  have hs1 : s = 1 := hs_pm.resolve_right fun hneg ↦ by
    have h1 := hle O (interior_subset hO)
    rw [hn_eq, hneg, neg_one_smul, inner_neg_left, show O - P = -(P - O) by abel,
      inner_neg_right, neg_neg, hinner P hl.mem_line] at h1; linarith
  have h1 := hle X hX
  rw [hn_eq, hs1, one_smul, show X - P = (X - O) - (P - O) by abel, inner_sub_right,
    hinner P hl.mem_line] at h1; linarith

/-- **Corollary 6** (lines 443–446) & **Proposition 5** (`\label{dim2prop}`, lines 390–437) for
closed convex sets: if `φ_star ∈ finiteChordSet C O` is a local minimizer of `convexChordLength C O`
for a closed convex set `C` with `O ∈ interior C`, then CPP holds for every supporting pair
`(l₁, l₂)` at `(A*, B*)`, supporting lines at `A*` and `B*` are unique, and `convexChordLength C O`
is differentiable at `φ_star` with derivative `0`. -/
theorem cor_closed_convex_localMin_chord {C : Set E2} {O : E2}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hO : O ∈ interior C)
    {φ_star : ℝ} (hφ_fin : φ_star ∈ finiteChordSet C O)
    (hmin : IsLocalMin (convexChordLength C O) φ_star) :
    let A_star := chordForwardEndpoint C O φ_star
    let B_star := chordBackwardEndpoint C O φ_star
    (∀ l₁ l₂ : AffineSubspace ℝ E2,
      IsSupportingLine2D C A_star l₁ → IsSupportingLine2D C B_star l₂ →
        ConcurrentPerpendiculars l₁ l₂ (rayLine O φ_star) A_star B_star O) ∧
    (∃! l₁ : AffineSubspace ℝ E2, IsSupportingLine2D C A_star l₁) ∧
    (∃! l₂ : AffineSubspace ℝ E2, IsSupportingLine2D C B_star l₂) ∧
    (DifferentiableAt ℝ (convexChordLength C O) φ_star ∧
      HasDerivAt (convexChordLength C O) 0 φ_star) := by
  intro A_star B_star; have hC_int : (interior C).Nonempty := ⟨O, hO⟩
  have hA_fr := chordForwardEndpoint_mem_frontier hC_closed hO hφ_fin
  have hB_fr := chordBackwardEndpoint_mem_frontier hC_closed hO hφ_fin
  set r₁ := chordForwardRadius C O φ_star; set r₂ := chordBackwardRadius C O φ_star
  have hr₁ := chordForwardRadius_pos hO hφ_fin; have hr₂ := chordBackwardRadius_pos hO hφ_fin
  have hB_ray : B_star = O + r₂ • unitDir (φ_star + Real.pi) := by
    dsimp [B_star, chordBackwardEndpoint, r₂]; rw [unitDir_add_pi, smul_neg, sub_eq_add_neg]
  have hpair : ∀ {d₁ α₁ d₂ α₂ : ℝ},
      φ_star - α₁ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      (φ_star + Real.pi) - α₂ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      polarLineRadius d₁ (φ_star - α₁) = r₁ →
      polarLineRadius d₂ ((φ_star + Real.pi) - α₂) = r₂ →
      (∀ X ∈ C, ⟪unitDir α₁, X - O⟫_ℝ ≤ d₁) → (∀ X ∈ C, ⟪unitDir α₂, X - O⟫_ℝ ≤ d₂) →
      r₁ * Real.tan (φ_star - α₁) + r₂ * Real.tan ((φ_star + Real.pi) - α₂) = 0 ∧
      ConcurrentPerpendiculars
        (AffineSubspace.mk' (O + d₁ • unitDir α₁) (Submodule.span ℝ {rot90 (unitDir α₁)}))
        (AffineSubspace.mk' (O + d₂ • unitDir α₂) (Submodule.span ℝ {rot90 (unitDir α₂)}))
        (rayLine O φ_star) A_star B_star O := by
    intro d₁ α₁ d₂ α₂ hψ₁ hψ₂ hrad₁ hrad₂ hhalf₁ hhalf₂
    set g : ℝ → ℝ := fun θ ↦ polarLineRadius d₁ (θ - α₁) + polarLineRadius d₂ ((θ + Real.pi) - α₂)
    have hg_min : IsLocalMin g φ_star := by
      filter_upwards [hmin, (isOpen_finiteChordSet hC_closed hC_conv hO).mem_nhds hφ_fin,
        eventually_sub_mem_ioo hψ₁, eventually_add_pi_sub_ioo hψ₂] with θ hle_f hθ_fin hθ₁ hθ₂
      have hr₁_le := chordForwardRadius_le_polar hC_closed hO hθ_fin hθ₁ hhalf₁
      have hr₂_le : chordBackwardRadius C O θ ≤ polarLineRadius d₂ ((θ + Real.pi) - α₂) := by
        rw [chordBackwardRadius_eq_forward_add_pi]
        exact chordForwardRadius_le_polar hC_closed hO (finiteChordSet_add_pi_iff.mpr hθ_fin)
          hθ₂ hhalf₂
      have := convexChordLength_eq_add_radii hO hθ_fin
      have := convexChordLength_eq_add_radii hO hφ_fin; dsimp [g] at *; linarith
    obtain ⟨hgd, hiff⟩ := deriv_polarSum_eq_zero_iff_cpp rfl rfl hψ₁ hψ₂ hrad₁ hrad₂
    have h0 := hg_min.deriv_eq_zero
    rw [hgd.deriv, (lemma_L1_deriv (d := d₁) hψ₁).deriv, (lemma_L1_deriv (d := d₂) hψ₂).deriv,
      hrad₁, hrad₂] at h0
    exact ⟨h0, hiff.mp hg_min.deriv_eq_zero⟩
  have hcpp : ∀ l₁ l₂ : AffineSubspace ℝ E2,
      IsSupportingLine2D C A_star l₁ → IsSupportingLine2D C B_star l₂ →
        ConcurrentPerpendiculars l₁ l₂ (rayLine O φ_star) A_star B_star O := fun l₁ l₂ hl₁ hl₂ ↦ by
    obtain ⟨d₁, α₁, hψ₁, hl₁_eq, hrad₁, hhalf₁⟩ := supporting_polar_rep hO hr₁ rfl hl₁
    obtain ⟨d₂, α₂, hψ₂, hl₂_eq, hrad₂, hhalf₂⟩ := supporting_polar_rep hO hr₂ hB_ray hl₂
    rw [hl₁_eq, hl₂_eq]; exact (hpair hψ₁ hψ₂ hrad₁ hrad₂ hhalf₁ hhalf₂).2
  have hl_eq_tan : ∀ {A' : E2} {l l₀ : AffineSubspace ℝ E2} {r ψ d d₀ α α₀ : ℝ}, 0 < r →
      A' ∈ l → A' ∈ l₀ → ψ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      ψ - α₀ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
      l = AffineSubspace.mk' (O + d • unitDir α) (Submodule.span ℝ {rot90 (unitDir α)}) →
      l₀ = AffineSubspace.mk' (O + d₀ • unitDir α₀) (Submodule.span ℝ {rot90 (unitDir α₀)}) →
      r * Real.tan (ψ - α) = r * Real.tan (ψ - α₀) → l = l₀ := by
    intro A' l l₀ r ψ d d₀ α α₀ hr hA hA₀ hψ hψ₀ hl hl₀ ht
    have heq := Real.strictMonoOn_tan.injOn ⟨by linarith [hψ.1], hψ.2⟩
      ⟨by linarith [hψ₀.1], hψ₀.2⟩ (mul_left_cancel₀ hr.ne' ht)
    exact AffineSubspace.ext_of_direction_eq (by
      rw [hl, hl₀, show α = α₀ by linarith, AffineSubspace.direction_mk',
        AffineSubspace.direction_mk']) ⟨A', hA, hA₀⟩
  obtain ⟨l₁₀, hl₁₀⟩ := exists_isSupportingLine2D_of_mem_frontier hC_closed hC_conv hC_int hA_fr
  obtain ⟨l₂₀, hl₂₀⟩ := exists_isSupportingLine2D_of_mem_frontier hC_closed hC_conv hC_int hB_fr
  obtain ⟨d₁₀, α₁₀, hψ₁₀, hl₁₀_eq, hrad₁₀, hhalf₁₀⟩ := supporting_polar_rep hO hr₁ rfl hl₁₀
  obtain ⟨d₂₀, α₂₀, hψ₂₀, hl₂₀_eq, hrad₂₀, hhalf₂₀⟩ := supporting_polar_rep hO hr₂ hB_ray hl₂₀
  have htan₀ := (hpair hψ₁₀ hψ₂₀ hrad₁₀ hrad₂₀ hhalf₁₀ hhalf₂₀).1
  have hl₁_u : ∀ l₁, IsSupportingLine2D C A_star l₁ → l₁ = l₁₀ := fun l₁ hl₁ ↦ by
    obtain ⟨d₁, α₁, hψ₁, hl₁_eq, hrad₁, hhalf₁⟩ := supporting_polar_rep hO hr₁ rfl hl₁
    exact hl_eq_tan hr₁ hl₁.mem_line hl₁₀.mem_line hψ₁ hψ₁₀ hl₁_eq hl₁₀_eq
      (by linarith [(hpair hψ₁ hψ₂₀ hrad₁ hrad₂₀ hhalf₁ hhalf₂₀).1])
  have hl₂_u : ∀ l₂, IsSupportingLine2D C B_star l₂ → l₂ = l₂₀ := fun l₂ hl₂ ↦ by
    obtain ⟨d₂, α₂, hψ₂, hl₂_eq, hrad₂, hhalf₂⟩ := supporting_polar_rep hO hr₂ hB_ray hl₂
    exact hl_eq_tan hr₂ hl₂.mem_line hl₂₀.mem_line hψ₂ hψ₂₀ hl₂_eq hl₂₀_eq
      (by linarith [(hpair hψ₁₀ hψ₂ hrad₁₀ hrad₂ hhalf₁₀ hhalf₂).1])
  have hdiff := (hasDerivAt_convexChordLength_of_tangents hC_closed hC_conv hO hφ_fin
    ((isTangentLine2D_frontier_iff_unique_isSupportingLine2D hC_closed hC_conv hC_int hA_fr).mpr
      ⟨hl₁₀, hl₁_u⟩)
    ((isTangentLine2D_frontier_iff_unique_isSupportingLine2D hC_closed hC_conv hC_int hB_fr).mpr
      ⟨hl₂₀, hl₂_u⟩)
    (fun h ↦ hl₁₀.not_mem_interior h hO) (fun h ↦ hl₂₀.not_mem_interior h hO)).1
  exact ⟨hcpp, ⟨l₁₀, hl₁₀, hl₁_u⟩, ⟨l₂₀, hl₂₀, hl₂_u⟩,
    hdiff, by simpa [hmin.deriv_eq_zero] using hdiff.hasDerivAt⟩

/-- **Proposition 5** (`\label{dim2prop}`, lines 390–437): for a compact convex set `C ⊂ E2`
with `O ∈ interior C`, at any local minimizer `φ_star` of `convexChordLength C O`, CPP holds for
every supporting pair at `A*` and `B*`, supporting lines at `A*` and `B*` are unique, and
`convexChordLength C O` is differentiable at `φ_star` with derivative `0`. -/
theorem prop_compact_convex_localMin_chord {C : Set E2} {O : E2}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hO : O ∈ interior C)
    {φ_star : ℝ} (hmin : IsLocalMin (convexChordLength C O) φ_star) :
    let A_star := chordForwardEndpoint C O φ_star
    let B_star := chordBackwardEndpoint C O φ_star
    (∀ l₁ l₂ : AffineSubspace ℝ E2,
      IsSupportingLine2D C A_star l₁ → IsSupportingLine2D C B_star l₂ →
        ConcurrentPerpendiculars l₁ l₂ (rayLine O φ_star) A_star B_star O) ∧
    (∃! l₁ : AffineSubspace ℝ E2, IsSupportingLine2D C A_star l₁) ∧
    (∃! l₂ : AffineSubspace ℝ E2, IsSupportingLine2D C B_star l₂) ∧
    (DifferentiableAt ℝ (convexChordLength C O) φ_star ∧
      HasDerivAt (convexChordLength C O) 0 φ_star) :=
  cor_closed_convex_localMin_chord hC_comp.isClosed hC_conv hO
    (finiteChordSet_eq_univ_of_isCompact hC_comp O ▸ mem_univ _) hmin

/-! ### Proposition 7: Local maximizers for convex polygons -/

private lemma exists_polar_along_not_extreme {C : Set E2} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {O A : E2} {r ψ : ℝ} (hO : O ∈ interior C) (hA_fr : A ∈ frontier C)
    (hA_ne : A ∉ C.extremePoints ℝ) (hr : 0 < r) (hA_eq : A = O + r • unitDir ψ) :
    ∃ d α : ℝ, 0 < d ∧ ψ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      polarLineRadius d (ψ - α) = r ∧
      ∀ᶠ θ in 𝓝 ψ, O + polarLineRadius d (θ - α) • unitDir θ ∈ C ∧
        θ - α ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
  have h := mem_extremePoints_iff_left.not.mp hA_ne; push Not at h
  obtain ⟨x₁, hx₁, x₂, hx₂, ⟨a, b, ha, hb, hab, hAx⟩, hx₁_ne⟩ :=
    h (hC_closed.frontier_eq ▸ hA_fr).1
  set v := x₁ - x₂; set ε := min a b
  have hv : v ≠ 0 := fun h0 ↦ hx₁_ne (by rw [← hAx, sub_eq_zero.mp h0, ← add_smul, hab, one_smul])
  have hε : 0 < ε := lt_min ha hb
  have hseg : ∀ t ∈ Ioo (-ε) ε, A + t • v ∈ C := fun t ht ↦ by
    rw [← hAx, show a • x₁ + b • x₂ + t • (x₁ - x₂) = (a + t) • x₁ + (b - t) • x₂ by module]
    exact hC_conv hx₁ hx₂ (by linarith [ht.1, min_le_left a b])
      (by linarith [ht.2, min_le_right a b]) (by linarith)
  have hOl : O ∉ AffineSubspace.mk' A (Submodule.span ℝ {v}) := fun hO_mem ↦ by
    rcases mem_mk'_span_iff.mp hO_mem with ⟨t₀, ht₀⟩
    have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ (hC_closed.frontier_eq ▸ hA_fr).2
      (sub_eq_zero.mp (by simpa [h0] using ht₀) ▸ hO)
    set k := ε / (2 * |t₀|); have hk : 0 < k := div_pos hε (by positivity)
    have hmem := hseg (-(k * t₀)) (abs_lt.mp <| by
      rw [abs_neg, abs_mul, abs_of_pos hk, show k * |t₀| = ε / 2 by dsimp [k]; field_simp]
      linarith)
    have hA_c : A = (k / (1 + k)) • O + (1 / (1 + k)) • (A + (-(k * t₀)) • v) := by
      rw [eq_add_of_sub_eq' ht₀]; simp only [smul_add, smul_smul]; rw [add_add_add_comm,
        ← add_smul, ← add_smul, show k / (1 + k) + 1 / (1 + k) = 1 by field_simp; ring, one_smul,
        show k / (1 + k) * t₀ + 1 / (1 + k) * -(k * t₀) = 0 by field_simp; ring, zero_smul,
        add_zero]
    exact (hC_closed.frontier_eq ▸ hA_fr).2 (hA_c ▸ hC_conv.combo_interior_self_mem_interior hO
      hmem (by positivity) (by positivity) (by field_simp; ring))
  obtain ⟨d, α, hd, hψ, hl_eq, _, hrad⟩ := exists_polarLineRep (AffineSubspace.self_mem_mk' _ _)
    hOl (by rw [AffineSubspace.direction_mk', finrank_span_singleton hv]) hr hA_eq
  refine ⟨d, α, hd, hψ, hrad, ?_⟩
  have hcont : ContinuousAt (fun θ ↦ O + polarLineRadius d (θ - α) • unitDir θ) ψ :=
    continuousAt_const.add ((hasDerivAt_polarLineRadius_sub hψ).continuousAt.smul
      (continuous_unitDir.continuousAt (x := ψ)))
  have hball_mem : Metric.ball A (ε * ‖v‖) ∈ 𝓝 (O + polarLineRadius d (ψ - α) • unitDir ψ) := by
    rw [hrad, ← hA_eq]; exact Metric.ball_mem_nhds _ (mul_pos hε (norm_pos_iff.mpr hv))
  filter_upwards [hcont.preimage_mem_nhds hball_mem, eventually_sub_mem_ioo hψ] with θ hball hθ'
  rcases mem_mk'_span_iff.mp (hl_eq ▸ polarRadius_mem_mk' hθ') with ⟨t, ht⟩
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ht, norm_smul, Real.norm_eq_abs] at hball
  exact ⟨eq_add_of_sub_eq' ht ▸ hseg t (abs_lt.mp
    ((mul_lt_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp (by linarith))), hθ'⟩

/-- **Proposition 7** (`\label{polygon}`, lines 451–470): for a convex polygon
`Convex.IsCompactPolyhedron C` in `E2` with `O ∈ interior C`, at any local maximizer `φ_star` of
`convexChordLength C O`, at least one endpoint of the chord `(rayLine O φ_star) ∩ C` is a vertex
(`C.extremePoints ℝ`). -/
theorem prop_convex_polygon_localMax_chord {C : Set E2} {O : E2}
    (hC : Convex.IsCompactPolyhedron C) (hO : O ∈ interior C)
    {φ_star : ℝ} (hmax : IsLocalMax (convexChordLength C O) φ_star) :
    chordForwardEndpoint C O φ_star ∈ C.extremePoints ℝ ∨
      chordBackwardEndpoint C O φ_star ∈ C.extremePoints ℝ := by
  by_contra hboth; push Not at hboth
  have hfin_all : ∀ θ, θ ∈ finiteChordSet C O := fun _ ↦
    finiteChordSet_eq_univ_of_isCompact hC.isCompact O ▸ mem_univ _
  have hφ_fin := hfin_all φ_star
  obtain ⟨d₁, α₁, hd₁, hψ₁, hrad₁, hmem₁⟩ := exists_polar_along_not_extreme hC.isClosed hC.convex hO
    (chordForwardEndpoint_mem_frontier hC.isClosed hO hφ_fin) hboth.1
    (chordForwardRadius_pos hO hφ_fin) rfl
  obtain ⟨d₂, α₂, hd₂, hψ₂, hrad₂, hmem₂_raw⟩ := exists_polar_along_not_extreme hC.isClosed
    hC.convex hO (chordBackwardEndpoint_mem_frontier hC.isClosed hO hφ_fin) hboth.2
    (chordBackwardRadius_pos hO hφ_fin)
    (by dsimp [chordBackwardEndpoint]; rw [unitDir_add_pi, smul_neg, sub_eq_add_neg])
  have hmem₂ := ((by fun_prop : ContinuousAt (fun θ ↦ θ + Real.pi) φ_star).tendsto).eventually
    hmem₂_raw
  set g : ℝ → ℝ := fun θ ↦ polarLineRadius d₁ (θ - α₁) + polarLineRadius d₂ ((θ + Real.pi) - α₂)
  have hg_max : IsLocalMax g φ_star := by
    filter_upwards [hmax, hmem₁, hmem₂] with θ hle_f ⟨hAθ, hθ₁⟩ ⟨hBθ, hθ₂⟩
    have hr₁ : polarLineRadius d₁ (θ - α₁) ≤ chordForwardRadius C O θ :=
      le_csSup (chordForwardRadius_bddAbove (hfin_all θ)) ⟨(polarLineRadius_pos hd₁ hθ₁).le, hAθ⟩
    have hr₂ : polarLineRadius d₂ ((θ + Real.pi) - α₂) ≤ chordBackwardRadius C O θ :=
      le_csSup (chordBackwardRadius_bddAbove (hfin_all θ))
        ⟨(polarLineRadius_pos hd₂ hθ₂).le,
          by rwa [unitDir_add_pi, smul_neg, ← sub_eq_add_neg] at hBθ⟩
    have := convexChordLength_eq_add_radii hO (hfin_all θ)
    have := convexChordLength_eq_add_radii hO hφ_fin; dsimp [g] at *; linarith
  rcases Metric.eventually_nhds_iff.mp
    (hg_max.and ((eventually_sub_mem_ioo hψ₁).and (eventually_add_pi_sub_ioo hψ₂))) with
    ⟨δ, hδ, hball⟩
  set η : ℝ := δ / 2; have hη : 0 < η := half_pos hδ
  obtain ⟨hle_m, hm1, hm2⟩ := hball (y := φ_star - η)
    (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη]; dsimp [η]; linarith)
  obtain ⟨hle_p, hp1, hp2⟩ := hball (y := φ_star + η)
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]; dsimp [η]; linarith)
  have hs1 := (strictConvexOn_polarLineRadius hd₁).2 hm1 hp1 (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hs2 := (strictConvexOn_polarLineRadius hd₂).2 hm2 hp2 (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * (φ_star - η - α₁) + (1 / 2) * (φ_star + η - α₁) =
    φ_star - α₁ by ring, show (1 / 2 : ℝ) * (φ_star - η + Real.pi - α₂) +
    (1 / 2) * (φ_star + η + Real.pi - α₂) = φ_star + Real.pi - α₂ by ring] at hs1 hs2
  dsimp [g] at hle_m hle_p; linarith

/-! ### Proposition 10, Corollary 11, Remark 12 (ii),
and Lemma 13 -/

private lemma isSupporting_of_tangent_frontier {D : Set E2} (hD_closed : IsClosed D)
    (hD_conv : Convex ℝ D) {P : E2} (hP : P ∈ frontier D) (hO : (interior D).Nonempty)
    {t : AffineSubspace ℝ E2} (ht : IsTangentLine2D (frontier D) P t) : IsSupportingLine2D D P t :=
  ((isTangentLine2D_frontier_iff_unique_isSupportingLine2D hD_closed hD_conv hO hP).mp ht).1

/-- **Proposition 10** (`\label{max}`, lines 595–623) & **Remark 12 (ii)** (lines 644–645):
for a smooth closed convex set `D ⊂ E2` with `O ∈ interior D` and `φ ∈ finiteChordSet D O`,
`convexChordLength D O` is differentiable at `φ`, and `deriv (convexChordLength D O) φ = 0` iff
CPP holds for the tangent lines `t₁, t₂`, `rayLine O φ`, and `Ã(φ), B̃(φ), O`. -/
theorem prop_smooth_closed_convex_chord {D : Set E2} {O : E2}
    (hD_closed : IsClosed D) (hD_smooth : IsSmoothConvex2D D) (hO : O ∈ interior D)
    {φ : ℝ} (hφ : φ ∈ finiteChordSet D O) {t₁ t₂ : AffineSubspace ℝ E2}
    (ht₁ : IsTangentLine2D (frontier D) (chordForwardEndpoint D O φ) t₁)
    (ht₂ : IsTangentLine2D (frontier D) (chordBackwardEndpoint D O φ) t₂) :
    DifferentiableAt ℝ (convexChordLength D O) φ ∧
    (deriv (convexChordLength D O) φ = 0 ↔
      ConcurrentPerpendiculars t₁ t₂ (rayLine O φ)
        (chordForwardEndpoint D O φ) (chordBackwardEndpoint D O φ) O) :=
  hasDerivAt_convexChordLength_of_tangents hD_closed hD_smooth.1 hO hφ ht₁ ht₂
    (fun h ↦ (isSupporting_of_tangent_frontier hD_closed hD_smooth.1
      (chordForwardEndpoint_mem_frontier hD_closed hO hφ) ⟨O, hO⟩ ht₁).not_mem_interior h hO)
    (fun h ↦ (isSupporting_of_tangent_frontier hD_closed hD_smooth.1
      (chordBackwardEndpoint_mem_frontier hD_closed hO hφ) ⟨O, hO⟩ ht₂).not_mem_interior h hO)

/-- **Proposition 10** (`\label{max}`, lines 595–623) for smooth compact convex sets:
`convexChordLength D O` is everywhere differentiable and its derivative vanishes at `φ` iff CPP
holds for the tangent lines at `Ã(φ)` and `B̃(φ)`. -/
theorem prop_smooth_compact_convex_chord {D : Set E2} {O : E2}
    (hD_comp : IsCompact D) (hD_smooth : IsSmoothConvex2D D) (hO : O ∈ interior D) (φ : ℝ)
    {t₁ t₂ : AffineSubspace ℝ E2}
    (ht₁ : IsTangentLine2D (frontier D) (chordForwardEndpoint D O φ) t₁)
    (ht₂ : IsTangentLine2D (frontier D) (chordBackwardEndpoint D O φ) t₂) :
    DifferentiableAt ℝ (convexChordLength D O) φ ∧
    (deriv (convexChordLength D O) φ = 0 ↔
      ConcurrentPerpendiculars t₁ t₂ (rayLine O φ)
        (chordForwardEndpoint D O φ) (chordBackwardEndpoint D O φ) O) :=
  prop_smooth_closed_convex_chord hD_comp.isClosed hD_smooth hO
    (finiteChordSet_eq_univ_of_isCompact hD_comp O ▸ mem_univ _) ht₁ ht₂

/-- **Corollary 11** (lines 628–632): for a smooth closed convex set `D ⊂ E2` with
`O ∈ interior D`, CPP holds at every local minimizer and every local maximizer of
`convexChordLength D O` in `finiteChordSet D O`. -/
theorem cor_smooth_convex_extremum_cpp {D : Set E2} {O : E2}
    (hD_closed : IsClosed D) (hD_smooth : IsSmoothConvex2D D) (hO : O ∈ interior D)
    {φ : ℝ} (hφ : φ ∈ finiteChordSet D O)
    (hext : IsLocalMin (convexChordLength D O) φ ∨ IsLocalMax (convexChordLength D O) φ)
    {t₁ t₂ : AffineSubspace ℝ E2}
    (ht₁ : IsTangentLine2D (frontier D) (chordForwardEndpoint D O φ) t₁)
    (ht₂ : IsTangentLine2D (frontier D) (chordBackwardEndpoint D O φ) t₂) :
    ConcurrentPerpendiculars t₁ t₂ (rayLine O φ)
      (chordForwardEndpoint D O φ) (chordBackwardEndpoint D O φ) O :=
  ((prop_smooth_closed_convex_chord hD_closed hD_smooth hO hφ ht₁ ht₂).2).mp
    (hext.elim IsLocalMin.deriv_eq_zero IsLocalMax.deriv_eq_zero)

/-- **Lemma 13** (`\label{observe}`, lines 650–673): if `φ^*` is a local maximizer of
`convexChordLength D O` for a smooth closed convex set `D ⊂ E2` with `O ∈ interior D`, and the
tangent lines `t₁, t₂` to `frontier D` at `Ã(φ^*)` and `B̃(φ^*)` are parallel
(`t₁.direction = t₂.direction`), then `rayLine O φ^*` is perpendicular to `t₁` and `t₂`. -/
theorem lemma_smooth_convex_localMax_parallel_tangents {D : Set E2} {O : E2}
    (hD_closed : IsClosed D) (hD_smooth : IsSmoothConvex2D D) (hO : O ∈ interior D)
    {φ : ℝ} (hφ : φ ∈ finiteChordSet D O) (hmax : IsLocalMax (convexChordLength D O) φ)
    {t₁ t₂ : AffineSubspace ℝ E2}
    (ht₁ : IsTangentLine2D (frontier D) (chordForwardEndpoint D O φ) t₁)
    (ht₂ : IsTangentLine2D (frontier D) (chordBackwardEndpoint D O φ) t₂)
    (hpar : t₁.direction = t₂.direction) :
    (rayLine O φ).direction ≤ t₁.directionᗮ ∧ (rayLine O φ).direction ≤ t₂.directionᗮ := by
  have hsup₁ := isSupporting_of_tangent_frontier hD_closed hD_smooth.1
    (chordForwardEndpoint_mem_frontier hD_closed hO hφ) ⟨O, hO⟩ ht₁
  have hsup₂ := isSupporting_of_tangent_frontier hD_closed hD_smooth.1
    (chordBackwardEndpoint_mem_frontier hD_closed hO hφ) ⟨O, hO⟩ ht₂
  rcases hsup₁.exists_unit_normal with ⟨n₁, hn₁, hl₁, _⟩
  rcases hsup₂.exists_unit_normal with ⟨n₂, hn₂, hl₂, _⟩
  have hnot0 : ∀ {P n : E2} {l : AffineSubspace ℝ E2}, ‖n‖ = 1 →
      IsSupportingLine2D D P l → l = AffineSubspace.mk' P (Submodule.span ℝ {rot90 n}) →
      ∀ r : ℝ, P - O = r • unitDir φ → ⟪rot90 n, rot90 (unitDir φ)⟫_ℝ ≠ 0 := by
    intro P n l hn hl hl_eq r hP h0; rw [inner_rot90_rot90] at h0
    obtain ⟨t, ht⟩ := (inner_eq_zero_iff_rot90 (norm_ne_zero_iff.mp (by rw [hn]; norm_num))).mp h0
    exact hl.not_mem_interior (X := O) (hl_eq ▸ mem_mk'_span_iff.mpr
      ⟨-r * t, by rw [show O - P = -(P - O) by abel, hP, ← neg_smul, ht]; module⟩) hO
  have h1 := hnot0 hn₁ hsup₁ hl₁ (chordForwardRadius D O φ) (by simp [chordForwardEndpoint])
  have h2 := hnot0 hn₂ hsup₂ hl₂ (-chordBackwardRadius D O φ)
    (by simp [chordBackwardEndpoint, neg_smul])
  have hcpp := (concurrentPerpendiculars_iff_perp_points_eq h1 h2).mp (hl₁ ▸ hl₂ ▸
    cor_smooth_convex_extremum_cpp hD_closed hD_smooth hO hφ (Or.inr hmax) ht₁ ht₂)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by
    have hv : rot90 n₂ ∈ t₂.direction := by
      rw [hl₂, AffineSubspace.direction_mk']; exact Submodule.subset_span (Set.mem_singleton _)
    rwa [← hpar, hl₁, AffineSubspace.direction_mk'] at hv)
  have hc0 : c ≠ 0 := by
    rintro rfl; simp only [zero_smul] at hc; rw [← norm_rot90 n₂, ← hc, norm_zero] at hn₂
    norm_num at hn₂
  rw [← hc, inner_smul_left, conj_trivial, inner_smul_left, conj_trivial,
    mul_div_mul_left _ _ hc0, div_left_inj₀ h1, ← sub_eq_zero, ← inner_sub_right] at hcpp
  have horth : ⟪rot90 n₁, unitDir φ⟫_ℝ = 0 := by
    rw [show chordForwardEndpoint D O φ - O - (chordBackwardEndpoint D O φ - O) =
        (chordForwardRadius D O φ + chordBackwardRadius D O φ) • unitDir φ by
      simp [chordForwardEndpoint, chordBackwardEndpoint]; module, inner_smul_right] at hcpp
    exact (mul_eq_zero.mp hcpp).resolve_left
      (add_pos (chordForwardRadius_pos hO hφ) (chordBackwardRadius_pos hO hφ)).ne'
  have hle : (rayLine O φ).direction ≤ t₁.directionᗮ := fun u hu ↦ by
    rcases mem_rayLine_iff.mp (by simpa [vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction hu (self_mem_rayLine O φ)) with ⟨t, ht⟩
    rw [Submodule.mem_orthogonal]; intro v hv
    rcases Submodule.mem_span_singleton.mp (by rwa [hl₁, AffineSubspace.direction_mk'] at hv) with
      ⟨a, rfl⟩
    rw [add_left_cancel ht, inner_smul_left, inner_smul_right, conj_trivial, horth,
      mul_zero, mul_zero]
  exact ⟨hle, hpar ▸ hle⟩

end Papers.arxiv_2506_07252
