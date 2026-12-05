module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Tombinski, "Characterisation of
   geodesic-preserving functions", arXiv:2509.17814, https://arxiv.org/abs/2509.17814. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17814.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Geodesic-Preserving Mappings for Boundary Intersection Points in the Unit Disc

Formalization of Section 2 (boundary and mixed interior/boundary cases) of arXiv:2509.17814,
together with a counterexample demonstrating why nonconstancy is required in Theorems 2 and 8:

* `Papers.arxiv_2509_17814.const_of_gp_disc_interior_to_boundary`: any geodesic-preserving map
  from an interior geodesic family $\mathfrak{G}^{\mathbb{D}}_a$ ($a \in \mathbb{D}$) to a
  boundary geodesic family $\mathfrak{G}^{\mathbb{D}}_b$ ($b \in \partial\mathbb{D}$) is constant.
* `Papers.arxiv_2509_17814.mem_gp_disc_one_nonconst_iff`,
  `Papers.arxiv_2509_17814.discCayleyInv_linear_cayley_eq`, and
  `Papers.arxiv_2509_17814.mem_gp_disc_boundary_self_nonconst_iff`: characterization of
  nonconstant self-maps in $GP(\mathfrak{G}^{\mathbb{D}}_a)$ ($a \in \partial\mathbb{D}$) as
  Möbius self-maps of $\mathbb{D}$ fixing $a$.
* `Papers.arxiv_2509_17814.mem_gp_disc_boundary_nonconst_iff`: characterization of
  nonconstant maps in $GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$
  ($a, b \in \partial\mathbb{D}$) as $\sigma \circ T_a$ where $\sigma(z) = (b / a) z$.
* `Papers.arxiv_2509_17814.mem_gp_disc_one_to_zero_nonconst_iff`: characterization of
  nonconstant maps in $GP(\mathfrak{G}^{\mathbb{D}}_1, \mathfrak{G}^{\mathbb{D}}_0)$ as
  $z \mapsto \exp(a C(z) - \beta)$ with $a < 0$ and $\mathrm{Re}(\beta) \ge 0$.
* `Papers.arxiv_2509_17814.counterexample_thm2_thm8_constant` and
  `Papers.arxiv_2509_17814.not_exists_moebius_fixing_boundary_eq_zero`: the constant zero map
  belongs to $GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$ for all
  $a, b \in \partial\mathbb{D}$ and is not of the fractional-linear form $\sigma \circ T_a$.

## Source correspondence

* Introduction (`main__3_.tex:80-82`): `mem_gp_disc_boundary_nonconst_iff`.
* Section 2 (`main__3_.tex:156-186`): `mem_gp_disc_one_nonconst_iff`,
  `discCayleyInv_linear_cayley_eq`, `mem_gp_disc_boundary_self_nonconst_iff`.
* Section 2 (`main__3_.tex:189-190`): `const_of_gp_disc_interior_to_boundary`.
* Section 2 (`main__3_.tex:208-213`): `mem_gp_disc_one_to_zero_nonconst_iff`.

## Formalization Notes

* Section 1 (`main__3_.tex:80-82`, Theorem 2) and Section 2 (`main__3_.tex:156-158`, Theorem 8):
  constant maps $z \mapsto c$ ($c \in \mathbb{D}$) belong to
  $GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$ for every
  $a, b \in \partial\mathbb{D}$ (`counterexample_thm2_thm8_constant`), whereas the
  fractional-linear classification applies to nonconstant maps (`mem_gp_disc_one_nonconst_iff`,
  `mem_gp_disc_boundary_nonconst_iff`).
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2509_17814

/-! ### 1. Rotation action on boundary geodesic families and interior-to-boundary collapse -/

private theorem mem_rightHalfPlane_iff {w : ℂ} : w ∈ rightHalfPlane ↔ 0 < w.re :=
  Iff.rfl

private theorem mem_discGeodesicsThrough_iff {a : ℂ} {γ : Set ℂ} :
    γ ∈ discGeodesicsThrough a ↔ γ ∈ discGeodesicLines ∧ a ∈ closure γ :=
  Iff.rfl

private theorem discCayley_apply (z : ℂ) : discCayley z = (1 + z) / (1 - z) :=
  rfl

private theorem discCayleyInv_apply (w : ℂ) : discCayleyInv w = (w - 1) / (w + 1) :=
  rfl

private lemma conj_circle_mul (u : Circle) :
    starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
  rw [mul_comm, Complex.mul_conj]
  norm_cast
  rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]

private lemma circle_mul_conj (u : Circle) :
    (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
  rw [mul_comm, conj_circle_mul]

private lemma discGeodesicLines_rotation_image (b : Circle) {γ : Set ℂ}
    (hγ : γ ∈ discGeodesicLines) :
    ((fun z : ℂ ↦ (b : ℂ) * z) '' γ) ∈ discGeodesicLines := by
  have hb_ne : (b : ℂ) ≠ 0 := Circle.coe_ne_zero b
  have hconj_ne : starRingEnd ℂ (b : ℂ) ≠ 0 := star_ne_zero.mpr hb_ne
  rcases (TauCeti.PoincareDisc.exists_isometry_range_coe_toUnitDisc_eq_iff).mp hγ with
    ⟨v, hv, rfl⟩ | ⟨c, R, hR, horth, rfl⟩
  · refine (TauCeti.PoincareDisc.exists_isometry_range_coe_toUnitDisc_eq_iff).mpr
      (Or.inl ⟨v * starRingEnd ℂ (b : ℂ), ?_, ?_⟩)
    · rw [norm_mul, hv, norm_conj, Circle.norm_coe, mul_one]
    · ext z
      simp only [mem_image, mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨w, ⟨hw, hvw⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [norm_mul, Circle.norm_coe, one_mul]; exact hw
        · have hassoc : v * starRingEnd ℂ (b : ℂ) * ((b : ℂ) * w) =
              v * (starRingEnd ℂ (b : ℂ) * (b : ℂ)) * w := by ring
          rw [hassoc, conj_circle_mul, mul_one]; exact hvw
      · rintro ⟨hz, hvw⟩
        refine ⟨starRingEnd ℂ (b : ℂ) * z, ⟨?_, ?_⟩, ?_⟩
        · rw [norm_mul, norm_conj, Circle.norm_coe, one_mul]; exact hz
        · have hassoc : v * (starRingEnd ℂ (b : ℂ) * z) = v * starRingEnd ℂ (b : ℂ) * z := by ring
          rw [hassoc]; exact hvw
        · rw [← mul_assoc, circle_mul_conj, one_mul]
  · refine (TauCeti.PoincareDisc.exists_isometry_range_coe_toUnitDisc_eq_iff).mpr
      (Or.inr ⟨(b : ℂ) * c, R, hR, ?_, ?_⟩)
    · rw [norm_mul, Circle.norm_coe, one_mul]; exact horth
    · ext z
      simp only [mem_image, mem_inter_iff, mem_ball_zero_iff, mem_sphere_iff_norm]
      constructor
      · rintro ⟨w, ⟨hw, hwc⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [norm_mul, Circle.norm_coe, one_mul]; exact hw
        · rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]; exact hwc
      · rintro ⟨hz, hzc⟩
        refine ⟨starRingEnd ℂ (b : ℂ) * z, ⟨?_, ?_⟩, ?_⟩
        · rw [norm_mul, norm_conj, Circle.norm_coe, one_mul]; exact hz
        · have hsub :
              starRingEnd ℂ (b : ℂ) * z - c = starRingEnd ℂ (b : ℂ) * (z - (b : ℂ) * c) := by
            rw [mul_sub, ← mul_assoc, conj_circle_mul, one_mul]
          rw [hsub, norm_mul, norm_conj, Circle.norm_coe, one_mul]; exact hzc
        · rw [← mul_assoc, circle_mul_conj, one_mul]

/-- Rotation by `b : Circle` maps `discGeodesicsThrough 1` bijectively onto
`discGeodesicsThrough (b : ℂ)`. -/
theorem discGeodesicsThrough_circle (b : Circle) :
    discGeodesicsThrough (b : ℂ) =
      imageFamily (fun z : ℂ ↦ (b : ℂ) * z) (discGeodesicsThrough 1) := by
  let bInv : Circle := ⟨starRingEnd ℂ (b : ℂ),
    mem_sphere_zero_iff_norm.mpr (by rw [norm_conj, Circle.norm_coe])⟩
  let hhomeo : Homeomorph ℂ ℂ := Homeomorph.mulLeft₀ (b : ℂ) (Circle.coe_ne_zero b)
  ext γ
  simp only [mem_discGeodesicsThrough_iff, mem_imageFamily_iff]
  constructor
  · rintro ⟨hγ, hb_cl⟩
    let γ₀ : Set ℂ := (fun z : ℂ ↦ (bInv : ℂ) * z) '' γ
    have hγ₀_line : γ₀ ∈ discGeodesicLines := discGeodesicLines_rotation_image bInv hγ
    have himg : (fun z : ℂ ↦ (b : ℂ) * z) '' γ₀ = γ := by
      ext z
      simp only [γ₀, mem_image, bInv]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        rw [← mul_assoc, circle_mul_conj, one_mul]
        exact hw
      · intro hz
        refine ⟨starRingEnd ℂ (b : ℂ) * z, ⟨z, hz, rfl⟩, ?_⟩
        rw [← mul_assoc, circle_mul_conj, one_mul]
    have h1_cl : (1 : ℂ) ∈ closure γ₀ := by
      have hcl_eq : closure γ = (hhomeo : ℂ → ℂ) '' closure γ₀ := by
        rw [← himg]
        exact (hhomeo.image_closure γ₀).symm
      rw [hcl_eq] at hb_cl
      obtain ⟨w, hw, hw_eq⟩ := hb_cl
      change (b : ℂ) * w = (b : ℂ) at hw_eq
      have hw1 : (b : ℂ) * w = (b : ℂ) * 1 := by rw [hw_eq, mul_one]
      have : w = 1 := mul_left_cancel₀ (Circle.coe_ne_zero b) hw1
      rwa [this] at hw
    exact ⟨γ₀, ⟨hγ₀_line, h1_cl⟩, himg⟩
  · rintro ⟨γ₀, ⟨hγ₀, h1_cl⟩, rfl⟩
    refine ⟨discGeodesicLines_rotation_image b hγ₀, ?_⟩
    have hcl_eq : closure ((fun z : ℂ ↦ (b : ℂ) * z) '' γ₀) =
        (hhomeo : ℂ → ℂ) '' closure γ₀ :=
      (hhomeo.image_closure γ₀).symm
    rw [hcl_eq]
    exact ⟨1, h1_cl, by change (b : ℂ) * 1 = (b : ℂ); exact mul_one _⟩

private lemma mem_ball_zero_exists_discDiameter {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ u : Circle, z ∈ discDiameter u := by
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨1, zero_mem_discDiameter 1⟩
  · let u : Circle := ⟨z / ‖z‖, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hz0)])⟩
    refine ⟨u, ‖z‖, ⟨?_, mem_ball_zero_iff.mp hz⟩, ?_⟩
    · linarith [norm_nonneg z]
    · have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz0
      simp only [u]
      field_simp [hzn]

/-- **Mixed interior-to-boundary collapse**: if $a \in \mathbb{D}$ and $b \in \partial\mathbb{D}$,
every geodesic-preserving map $f \in GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$
is constant on $\mathbb{D}$. -/
theorem const_of_gp_disc_interior_to_boundary {a b : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ sphere (0 : ℂ) 1) {f : ℂ → ℂ}
    (hf : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough a) (discGeodesicsThrough b) f) :
    ∃ c ∈ ball (0 : ℂ) 1, EqOn f (fun _ ↦ c) (ball (0 : ℂ) 1) := by
  let ub : Circle := ⟨b, hb⟩
  let rot : ℂ → ℂ := fun z ↦ (ub : ℂ) * z
  let rotInv : ℂ → ℂ := fun z ↦ starRingEnd ℂ (ub : ℂ) * z
  have hrot_d : DifferentiableOn ℂ rot (ball (0 : ℂ) 1) :=
    ((differentiable_const (ub : ℂ)).mul differentiable_id).differentiableOn
  have hrot_m : MapsTo rot (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    simp [rot, Circle.norm_coe, hz]
  have hrotInv_d : DifferentiableOn ℂ rotInv (ball (0 : ℂ) 1) :=
    ((differentiable_const (starRingEnd ℂ (ub : ℂ))).mul differentiable_id).differentiableOn
  have hrotInv_m : MapsTo rotInv (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    simp [rotInv, Circle.norm_coe, hz]
  have hrot_L : LeftInvOn rotInv rot (ball (0 : ℂ) 1) := fun z _ ↦ by
    simp only [rot, rotInv, ← mul_assoc, conj_circle_mul, one_mul]
  have hrot_R : RightInvOn rotInv rot (ball (0 : ℂ) 1) := fun z _ ↦ by
    simp only [rot, rotInv, ← mul_assoc, circle_mul_conj, one_mul]
  have hf' : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (imageFamily (discMoebius a) (discGeodesicsThrough 0))
      (imageFamily rot (discGeodesicsThrough 1)) f := by
    rwa [← discGeodesicsThrough_interior ha, ← discGeodesicsThrough_circle ub]
  have hh : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough 0) (discGeodesicsThrough 1) (rotInv ∘ f ∘ discMoebius a) :=
    (isGeodesicPreserving_conj_iff
      (differentiableOn_discMoebius ha) (mapsTo_ball_discMoebius ha)
      (differentiableOn_discMoebiusInv ha) (mapsTo_ball_discMoebiusInv ha)
      (rightInvOn_discMoebius ha)
      hrot_d hrotInv_d hrotInv_m hrot_L hrot_R
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball 0 hγ)
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball 1 hγ)
      hf.2.1).mp hf'
  let h : ℂ → ℂ := rotInv ∘ f ∘ discMoebius a
  let H : ℂ → ℂ := discCayley ∘ h
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) :=
    differentiableOn_discCayley.comp hh.1 hh.2.1
  have hH_im : ∀ z ∈ ball (0 : ℂ) 1, (H z).im = (H 0).im := by
    intro z hz
    obtain ⟨u, hzu⟩ := mem_ball_zero_exists_discDiameter hz
    obtain ⟨γ₂, hγ₂, hsub⟩ :=
      hh.2.2 (discDiameter u) ((mem_discGeodesicsThrough_zero_iff _).mpr ⟨u, rfl⟩)
    rw [discGeodesicsThrough_one_eq, mem_imageFamily_iff] at hγ₂
    obtain ⟨_, ⟨y₀, rfl⟩, rfl⟩ := hγ₂
    obtain ⟨w₀, ⟨t₀, ht₀, rfl⟩, hw₀_eq⟩ := hsub ⟨0, zero_mem_discDiameter u, rfl⟩
    obtain ⟨wz, ⟨tz, htz, rfl⟩, hwz_eq⟩ := hsub ⟨z, hzu, rfl⟩
    have hw₀_mem : ((t₀ : ℂ) + (y₀ : ℂ) * I) ∈ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff]; simpa using ht₀
    have hwz_mem : ((tz : ℂ) + (y₀ : ℂ) * I) ∈ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff]; simpa using htz
    have hH0 : H 0 = (t₀ : ℂ) + (y₀ : ℂ) * I := by
      change discCayley ((rotInv ∘ f ∘ discMoebius a) 0) = (t₀ : ℂ) + (y₀ : ℂ) * I
      rw [← hw₀_eq]
      exact rightInvOn_discCayley hw₀_mem
    have hHz : H z = (tz : ℂ) + (y₀ : ℂ) * I := by
      change discCayley ((rotInv ∘ f ∘ discMoebius a) z) = (tz : ℂ) + (y₀ : ℂ) * I
      rw [← hwz_eq]
      exact rightInvOn_discCayley hwz_mem
    rw [hH0, hHz]
    simp
  obtain ⟨c₀, hc₀⟩ := AnalyticOnNhd.eq_const_of_im_eq_const
    (hH_diff.analyticOnNhd isOpen_ball) hH_im isOpen_ball
    ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
  have hh_const : ∀ z ∈ ball (0 : ℂ) 1, h z = h 0 := by
    intro z hz
    have hHeq : H z = H 0 := (hc₀ z hz).trans (hc₀ 0 (mem_ball_self zero_lt_one)).symm
    have hinv := congrArg discCayleyInv hHeq
    simp only [H, Function.comp_apply] at hinv
    rwa [leftInvOn_discCayley (hh.2.1 hz),
      leftInvOn_discCayley (hh.2.1 (mem_ball_self zero_lt_one))] at hinv
  refine ⟨f a, hf.2.1 ha, fun w hw ↦ ?_⟩
  have hinv_mem : discMoebiusInv a w ∈ ball (0 : ℂ) 1 := mapsTo_ball_discMoebiusInv ha hw
  have hstep : h (discMoebiusInv a w) = h 0 := hh_const _ hinv_mem
  have hrot_eq : rot (h (discMoebiusInv a w)) = rot (h 0) := congrArg rot hstep
  simp only [h, Function.comp_apply, rightInvOn_discMoebius ha hw,
    discMoebius_zero_arg] at hrot_eq
  rwa [hrot_R (hf.2.1 hw), hrot_R (hf.2.1 ha)] at hrot_eq

/-! ### 2. Boundary-to-boundary geodesic-preserving maps (Theorems 2 and 8) -/

private lemma convex_rightHalfPlane : Convex ℝ rightHalfPlane := by
  intro x hx y hy a b ha hb hab
  rw [mem_rightHalfPlane_iff] at hx hy ⊢
  simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    rw [hab, zero_mul, zero_add, one_mul]
    exact hy
  · have h1 : 0 < a * x.re := mul_pos ha_pos hx
    have h2 : 0 ≤ b * y.re := mul_nonneg hb hy.le
    linarith

private lemma isConnected_rightHalfPlane : IsConnected rightHalfPlane :=
  ⟨⟨1, by rw [mem_rightHalfPlane_iff]; simp⟩, convex_rightHalfPlane.isPreconnected⟩

private lemma eqOn_const_of_deriv_eq_zero_rightHalfPlane {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g rightHalfPlane)
    (hderiv : ∀ z ∈ rightHalfPlane, deriv g z = 0) :
    ∀ z ∈ rightHalfPlane, g z = g 1 := by
  have h1 : (1 : ℂ) ∈ rightHalfPlane := by rw [mem_rightHalfPlane_iff]; simp
  intro z hz
  refine convex_rightHalfPlane.is_const_of_fderivWithin_eq_zero hg (fun w hw ↦ ?_) hz h1
  rw [fderivWithin_of_isOpen isOpen_rightHalfPlane hw]
  ext
  simp [hderiv w hw]

private lemma rightHalfPlaneHorizRay_subset (y₀ : ℝ) :
    rightHalfPlaneHorizRay y₀ ⊆ rightHalfPlane := by
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_rightHalfPlane_iff]; simpa using ht

private lemma mem_gp_disc_one_iff_rightHalfPlane (f : ℂ → ℂ) :
    IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough 1) (discGeodesicsThrough 1) f ↔
      MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      IsGeodesicPreserving rightHalfPlane rightHalfPlane
        (range rightHalfPlaneHorizRay) (range rightHalfPlaneHorizRay)
        (discCayley ∘ f ∘ discCayleyInv) := by
  rw [discGeodesicsThrough_one_eq]
  refine ⟨fun hf ↦ ⟨hf.2.1, ?_⟩, fun ⟨hfm, hconj⟩ ↦ ?_⟩
  · exact (isGeodesicPreserving_conj_iff
      differentiableOn_discCayleyInv mapsTo_discCayleyInv
      differentiableOn_discCayley mapsTo_discCayley
      leftInvOn_discCayley
      differentiableOn_discCayleyInv
      differentiableOn_discCayley mapsTo_discCayley
      rightInvOn_discCayley leftInvOn_discCayley
      (by rintro _ ⟨y₀, rfl⟩; exact rightHalfPlaneHorizRay_subset y₀)
      (by rintro _ ⟨y₀, rfl⟩; exact rightHalfPlaneHorizRay_subset y₀)
      hf.2.1).mp hf
  · exact (isGeodesicPreserving_conj_iff
      differentiableOn_discCayleyInv mapsTo_discCayleyInv
      differentiableOn_discCayley mapsTo_discCayley
      leftInvOn_discCayley
      differentiableOn_discCayleyInv
      differentiableOn_discCayley mapsTo_discCayley
      rightInvOn_discCayley leftInvOn_discCayley
      (by rintro _ ⟨y₀, rfl⟩; exact rightHalfPlaneHorizRay_subset y₀)
      (by rintro _ ⟨y₀, rfl⟩; exact rightHalfPlaneHorizRay_subset y₀)
      hfm).mpr hconj

private lemma mem_gp_rightHalfPlane_nonconst_iff {F : ℂ → ℂ}
    (hFnc : ¬ ∃ c : ℂ, EqOn F (fun _ ↦ c) rightHalfPlane) :
    IsGeodesicPreserving rightHalfPlane rightHalfPlane
      (range rightHalfPlaneHorizRay) (range rightHalfPlaneHorizRay) F ↔
      ∃ (m : ℝ) (β : ℂ), 0 < m ∧ 0 ≤ β.re ∧
        EqOn F (fun w ↦ (m : ℂ) * w + β) rightHalfPlane := by
  constructor
  · rintro ⟨hFd, hFm, hGP⟩
    have hderiv_im : ∀ w ∈ rightHalfPlane, (deriv F w).im = 0 := by
      intro w hw
      rw [mem_rightHalfPlane_iff] at hw
      obtain ⟨_, ⟨y₁, rfl⟩, hsub⟩ := hGP (rightHalfPlaneHorizRay w.im) ⟨w.im, rfl⟩
      have hline_im : ∀ x : ℝ, 0 < x → (F ((x : ℂ) + (w.im : ℂ) * I)).im = y₁ := by
        intro x hx
        obtain ⟨t, -, ht⟩ := hsub ⟨(x : ℂ) + (w.im : ℂ) * I, ⟨x, hx, rfl⟩, rfl⟩
        rw [ht]
        simp
      let φ : ℂ → ℂ := fun z ↦ F (z + (w.im : ℂ) * I)
      have hφ_diff : DifferentiableAt ℂ φ (w.re : ℂ) := by
        have hadd : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
        have hF_at : DifferentiableAt ℂ F ((w.re : ℂ) + (w.im : ℂ) * I) := by
          rw [hadd]
          exact hFd.differentiableAt (isOpen_rightHalfPlane.mem_nhds hw)
        exact hF_at.comp (w.re : ℂ) (differentiableAt_id.add (differentiableAt_const _))
      have hφ_deriv : HasDerivAt φ (deriv F w) (w.re : ℂ) := by
        have hadd : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
        have hF_has : HasDerivAt F (deriv F w) ((w.re : ℂ) + (w.im : ℂ) * I) := by
          rw [hadd]
          exact (hFd.differentiableAt (isOpen_rightHalfPlane.mem_nhds hw)).hasDerivAt
        have hcomp : HasDerivAt (F ∘ fun z : ℂ ↦ z + (w.im : ℂ) * I) (deriv F w * 1) (w.re : ℂ) :=
          hF_has.comp (w.re : ℂ) ((hasDerivAt_id (w.re : ℂ)).add_const ((w.im : ℂ) * I))
        rw [mul_one] at hcomp
        exact hcomp
      have hreal_has : HasDerivAt (fun x : ℝ ↦ (F ((x : ℂ) + (w.im : ℂ) * I)).im)
          (deriv F w).im w.re := by
        have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt w.re hφ_deriv.comp_ofReal
        simpa [Function.comp_def, φ] using hcomp
      have hconst_has : HasDerivAt (fun x : ℝ ↦ (F ((x : ℂ) + (w.im : ℂ) * I)).im) 0 w.re := by
        refine (hasDerivAt_const w.re y₁).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hw] with x hx
        exact hline_im x hx
      exact hreal_has.unique hconst_has
    have hderiv_holo : DifferentiableOn ℂ (deriv F) rightHalfPlane :=
      hFd.deriv isOpen_rightHalfPlane
    obtain ⟨c, hc⟩ := AnalyticOnNhd.eq_const_of_im_eq_const
      (hderiv_holo.analyticOnNhd isOpen_rightHalfPlane) hderiv_im
      isOpen_rightHalfPlane isConnected_rightHalfPlane
    have h1_mem : (1 : ℂ) ∈ rightHalfPlane := by rw [mem_rightHalfPlane_iff]; simp
    have hc_im : c.im = 0 := by
      rw [← hc 1 h1_mem]
      exact hderiv_im 1 h1_mem
    let m : ℝ := c.re
    have hc_eq : c = (m : ℂ) := by
      apply Complex.ext
      · rfl
      · exact hc_im
    let G : ℂ → ℂ := fun w ↦ F w - (m : ℂ) * w
    have hGd : DifferentiableOn ℂ G rightHalfPlane :=
      hFd.sub ((differentiable_const (m : ℂ)).mul differentiable_id).differentiableOn
    have hGderiv : ∀ w ∈ rightHalfPlane, deriv G w = 0 := by
      intro w hw
      have hFw : DifferentiableAt ℂ F w :=
        hFd.differentiableAt (isOpen_rightHalfPlane.mem_nhds hw)
      have hlin : HasDerivAt (fun z : ℂ ↦ (m : ℂ) * z) (m : ℂ) w := by
        simpa using (hasDerivAt_id w).const_mul (m : ℂ)
      have hsub := hFw.hasDerivAt.sub hlin
      change deriv (F - fun z : ℂ ↦ (m : ℂ) * z) w = 0
      rw [hsub.deriv, hc w hw, hc_eq, sub_self]
    let β : ℂ := G 1
    have hF_aff : ∀ w ∈ rightHalfPlane, F w = (m : ℂ) * w + β := by
      intro w hw
      have hGw := eqOn_const_of_deriv_eq_zero_rightHalfPlane hGd hGderiv w hw
      dsimp only [G, β] at hGw
      linear_combination hGw
    have hm_ne : m ≠ 0 := by
      intro hm0
      refine hFnc ⟨β, fun w hw ↦ ?_⟩
      have hw_eq := hF_aff w hw
      rw [hm0] at hw_eq
      simpa using hw_eq
    have hβ_re : 0 ≤ β.re := by
      have htend : Tendsto (fun n : ℕ ↦ m * (1 / ((n : ℝ) + 1)) + β.re) atTop
          (𝓝 (m * 0 + β.re)) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact (tendsto_const_nhds.mul h0).add tendsto_const_nhds
      have hge : 0 ≤ m * 0 + β.re := by
        refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
        have hx_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hx_mem : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ∈ rightHalfPlane := by
          rw [mem_rightHalfPlane_iff, Complex.ofReal_re]
          exact hx_pos
        have hpos : 0 < (F ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re := hFm hx_mem
        rw [hF_aff _ hx_mem] at hpos
        simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hpos
        exact hpos.le
      linarith
    have hm_pos : 0 < m := by
      refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) hm_ne.symm
      let x : ℝ := (|β.re| + 1) / (-m)
      have hx_pos : 0 < x := div_pos (by positivity) (neg_pos.mpr hlt)
      have hx_mem : (x : ℂ) ∈ rightHalfPlane := by
        rw [mem_rightHalfPlane_iff]; simpa using hx_pos
      have hpos : 0 < (F (x : ℂ)).re := hFm hx_mem
      rw [hF_aff _ hx_mem] at hpos
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hpos
      have hmx : m * x = -(|β.re| + 1) := by
        dsimp only [x]
        have hm0 : m ≠ 0 := hlt.ne
        field_simp [hm0]
      linarith [le_abs_self β.re]
    exact ⟨m, β, hm_pos, hβ_re, hF_aff⟩
  · rintro ⟨m, β, hm, hβ, heq⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (((differentiable_const (m : ℂ)).mul differentiable_id).add
        (differentiable_const β)).differentiableOn.congr fun w hw ↦ heq hw
    · intro w hw
      rw [mem_rightHalfPlane_iff] at hw ⊢
      rw [heq hw]
      simp only [Complex.add_re, Complex.re_ofReal_mul]
      nlinarith
    · rintro _ ⟨y₀, rfl⟩
      refine ⟨rightHalfPlaneHorizRay (m * y₀ + β.im), ⟨m * y₀ + β.im, rfl⟩, ?_⟩
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hw_mem : ((t : ℂ) + (y₀ : ℂ) * I) ∈ rightHalfPlane := by
        rw [mem_rightHalfPlane_iff]; simpa using ht
      rw [heq hw_mem]
      refine ⟨m * t + β.re, by nlinarith, ?_⟩
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- **Theorem 8 (at boundary point `1`)**: nonconstant maps in
$GP(\mathfrak{G}^{\mathbb{D}}_1)$ are precisely the Möbius self-maps
$z \mapsto C^{-1}(m C(z) + \beta)$ with $m > 0$ and $\mathrm{Re}(\beta) \ge 0$. -/
theorem mem_gp_disc_one_nonconst_iff {f : ℂ → ℂ}
    (hfnc : ¬ ∃ c : ℂ, EqOn f (fun _ ↦ c) (ball (0 : ℂ) 1)) :
    IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough 1) (discGeodesicsThrough 1) f ↔
      ∃ (m : ℝ) (β : ℂ), 0 < m ∧ 0 ≤ β.re ∧
        EqOn f (fun z ↦ discCayleyInv ((m : ℂ) * discCayley z + β)) (ball (0 : ℂ) 1) := by
  let F : ℂ → ℂ := discCayley ∘ f ∘ discCayleyInv
  have hFnc (hfm : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
      ¬ ∃ c : ℂ, EqOn F (fun _ ↦ c) rightHalfPlane := by
    rintro ⟨c, hc⟩
    refine hfnc ⟨discCayleyInv c, fun z hz ↦ ?_⟩
    have hstep := hc (mapsTo_discCayley hz)
    simp only [F, Function.comp_apply, leftInvOn_discCayley hz] at hstep
    have hinv := congrArg discCayleyInv hstep
    rwa [leftInvOn_discCayley (hfm hz)] at hinv
  constructor
  · intro hf
    obtain ⟨hfm, hF⟩ := (mem_gp_disc_one_iff_rightHalfPlane f).mp hf
    obtain ⟨m, β, hm, hβ, heqF⟩ := (mem_gp_rightHalfPlane_nonconst_iff (hFnc hfm)).mp hF
    refine ⟨m, β, hm, hβ, fun z hz ↦ ?_⟩
    have hstep := heqF (mapsTo_discCayley hz)
    simp only [F, Function.comp_apply, leftInvOn_discCayley hz] at hstep
    have hinv := congrArg discCayleyInv hstep
    rwa [leftInvOn_discCayley (hfm hz)] at hinv
  · rintro ⟨m, β, hm, hβ, heq⟩
    have hfm : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro z hz
      rw [heq hz]
      refine mapsTo_discCayleyInv ?_
      have hcz : discCayley z ∈ rightHalfPlane := mapsTo_discCayley hz
      rw [mem_rightHalfPlane_iff] at hcz ⊢
      simp only [Complex.add_re, Complex.re_ofReal_mul]
      nlinarith
    have hFeq : EqOn F (fun w ↦ (m : ℂ) * w + β) rightHalfPlane := by
      intro w hw
      have hcw : discCayleyInv w ∈ ball (0 : ℂ) 1 := mapsTo_discCayleyInv hw
      simp only [F, Function.comp_apply, heq hcw, rightInvOn_discCayley hw]
      have hlin_mem : ((m : ℂ) * w + β) ∈ rightHalfPlane := by
        rw [mem_rightHalfPlane_iff] at hw ⊢
        simp only [Complex.add_re, Complex.re_ofReal_mul]
        nlinarith
      exact rightInvOn_discCayley hlin_mem
    have hF_gp : IsGeodesicPreserving rightHalfPlane rightHalfPlane
        (range rightHalfPlaneHorizRay) (range rightHalfPlaneHorizRay) F := by
      have hlin_gp := (mem_gp_rightHalfPlane_nonconst_iff (hFnc hfm)).mpr ⟨m, β, hm, hβ, hFeq⟩
      exact hlin_gp
    exact (mem_gp_disc_one_iff_rightHalfPlane f).mpr ⟨hfm, hF_gp⟩

/-- Explicit fractional-linear formula for $C^{-1}(m C(z) + \beta)$ fixing $1$. -/
theorem discCayleyInv_linear_cayley_eq (m : ℝ) (β : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    discCayleyInv ((m : ℂ) * discCayley z + β) =
      (((m : ℂ) + β - 1) + ((m : ℂ) - β + 1) * z) /
        (((m : ℂ) + β + 1) + ((m : ℂ) - β - 1) * z) := by
  have h1z : 1 - z ≠ 0 := by
    intro h0
    have : z = 1 := (sub_eq_zero.mp h0).symm
    subst this
    rw [mem_ball_zero_iff, norm_one] at hz
    exact lt_irrefl 1 hz
  simp only [discCayley_apply, discCayleyInv_apply]
  have hden₁ : (m : ℂ) * ((1 + z) / (1 - z)) + β + 1 =
      (((m : ℂ) + β + 1) + ((m : ℂ) - β - 1) * z) / (1 - z) := by
    field_simp [h1z]
    ring
  have hnum₁ : (m : ℂ) * ((1 + z) / (1 - z)) + β - 1 =
      (((m : ℂ) + β - 1) + ((m : ℂ) - β + 1) * z) / (1 - z) := by
    field_simp [h1z]
    ring
  rw [hnum₁, hden₁, div_div_div_cancel_right₀ h1z]

/-- **Theorem 8 (arbitrary boundary point)**: for $a \in \partial\mathbb{D}$, nonconstant maps
$f \in GP(\mathfrak{G}^{\mathbb{D}}_a)$ are characterized by conjugation with rotation
$z \mapsto a z$. -/
theorem mem_gp_disc_boundary_self_nonconst_iff {a : ℂ} (ha : a ∈ sphere (0 : ℂ) 1) {f : ℂ → ℂ}
    (hfnc : ¬ ∃ c : ℂ, EqOn f (fun _ ↦ c) (ball (0 : ℂ) 1)) :
    IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough a) (discGeodesicsThrough a) f ↔
      ∃ (m : ℝ) (β : ℂ), 0 < m ∧ 0 ≤ β.re ∧
        EqOn f (fun z ↦ a * discCayleyInv ((m : ℂ) * discCayley (starRingEnd ℂ a * z) + β))
          (ball (0 : ℂ) 1) := by
  let ua : Circle := ⟨a, ha⟩
  let rot : ℂ → ℂ := fun z ↦ (ua : ℂ) * z
  let rotInv : ℂ → ℂ := fun z ↦ starRingEnd ℂ (ua : ℂ) * z
  have hrot_d : DifferentiableOn ℂ rot (ball (0 : ℂ) 1) :=
    ((differentiable_const (ua : ℂ)).mul differentiable_id).differentiableOn
  have hrot_m : MapsTo rot (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    simp [rot, Circle.norm_coe, hz]
  have hrotInv_d : DifferentiableOn ℂ rotInv (ball (0 : ℂ) 1) :=
    ((differentiable_const (starRingEnd ℂ (ua : ℂ))).mul differentiable_id).differentiableOn
  have hrotInv_m : MapsTo rotInv (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    simp [rotInv, Circle.norm_coe, hz]
  have hrot_L : LeftInvOn rotInv rot (ball (0 : ℂ) 1) := fun z _ ↦ by
    simp only [rot, rotInv, ← mul_assoc, conj_circle_mul, one_mul]
  have hrot_R : RightInvOn rotInv rot (ball (0 : ℂ) 1) := fun z _ ↦ by
    simp only [rot, rotInv, ← mul_assoc, circle_mul_conj, one_mul]
  let g : ℂ → ℂ := rotInv ∘ f ∘ rot
  have hrot_cancel : ∀ w : ℂ, rot (rotInv w) = w := fun w ↦ by
    simp only [rot, rotInv, ← mul_assoc, circle_mul_conj, one_mul]
  have hgnc : ¬ ∃ c : ℂ, EqOn g (fun _ ↦ c) (ball (0 : ℂ) 1) := by
    rintro ⟨c, hc⟩
    refine hfnc ⟨rot c, fun z hz ↦ ?_⟩
    have hstep := hc (hrotInv_m hz)
    simp only [g, Function.comp_apply, hrot_R hz] at hstep
    have hrot_eq := congrArg rot hstep
    rwa [hrot_cancel (f z)] at hrot_eq
  constructor
  · intro hf
    have hf' : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
        (imageFamily rot (discGeodesicsThrough 1))
        (imageFamily rot (discGeodesicsThrough 1)) f := by
      have hcirc : discGeodesicsThrough a = imageFamily rot (discGeodesicsThrough 1) :=
        discGeodesicsThrough_circle ua
      rwa [hcirc] at hf
    have hg : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
        (discGeodesicsThrough 1) (discGeodesicsThrough 1) g :=
      (isGeodesicPreserving_conj_iff hrot_d hrot_m hrotInv_d hrotInv_m hrot_R
        hrot_d hrotInv_d hrotInv_m hrot_L hrot_R
        (fun _ hγ ↦ discGeodesicsThrough_subset_ball 1 hγ)
        (fun _ hγ ↦ discGeodesicsThrough_subset_ball 1 hγ)
        hf.2.1).mp hf'
    obtain ⟨m, β, hm, hβ, heq⟩ := (mem_gp_disc_one_nonconst_iff hgnc).mp hg
    refine ⟨m, β, hm, hβ, fun z hz ↦ ?_⟩
    have hstep := heq (hrotInv_m hz)
    simp only [g, Function.comp_apply, hrot_R hz] at hstep
    have hrot_eq := congrArg rot hstep
    rwa [hrot_R (hf.2.1 hz)] at hrot_eq
  · rintro ⟨m, β, hm, hβ, heq⟩
    have hfm : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro z hz
      rw [heq hz]
      have hsub : discCayley (starRingEnd ℂ a * z) ∈ rightHalfPlane :=
        mapsTo_discCayley (hrotInv_m hz)
      rw [mem_rightHalfPlane_iff] at hsub
      have hlin : ((m : ℂ) * discCayley (starRingEnd ℂ a * z) + β) ∈ rightHalfPlane := by
        rw [mem_rightHalfPlane_iff]
        simp only [Complex.add_re, Complex.re_ofReal_mul]
        nlinarith
      exact hrot_m (mapsTo_discCayleyInv hlin)
    have hgeq : EqOn g (fun w ↦ discCayleyInv ((m : ℂ) * discCayley w + β)) (ball (0 : ℂ) 1) := by
      intro w hw
      have hconj_a : starRingEnd ℂ a * a = 1 := conj_circle_mul ua
      simp only [g, Function.comp_apply, heq (hrot_m hw), rot, rotInv, ua,
        ← mul_assoc, hconj_a, one_mul]
    have hg : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
        (discGeodesicsThrough 1) (discGeodesicsThrough 1) g :=
      (mem_gp_disc_one_nonconst_iff hgnc).mpr ⟨m, β, hm, hβ, hgeq⟩
    have hf' : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
        (imageFamily rot (discGeodesicsThrough 1))
        (imageFamily rot (discGeodesicsThrough 1)) f :=
      (isGeodesicPreserving_conj_iff hrot_d hrot_m hrotInv_d hrotInv_m hrot_R
        hrot_d hrotInv_d hrotInv_m hrot_L hrot_R
        (fun _ hγ ↦ discGeodesicsThrough_subset_ball 1 hγ)
        (fun _ hγ ↦ discGeodesicsThrough_subset_ball 1 hγ)
        hfm).mpr hg
    have hcirc : discGeodesicsThrough a = imageFamily rot (discGeodesicsThrough 1) :=
      discGeodesicsThrough_circle ua
    rwa [hcirc]

private lemma gp_circle_mul_boundary {a b : ℂ}
    (ha : a ∈ sphere (0 : ℂ) 1) (hb : b ∈ sphere (0 : ℂ) 1) :
    IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough a) (discGeodesicsThrough b) (fun z ↦ (b / a) * z) := by
  let ua : Circle := ⟨a, ha⟩
  let ub : Circle := ⟨b, hb⟩
  have ha_ne : a ≠ 0 := Circle.coe_ne_zero ua
  have hnorm : ‖b / a‖ = 1 := by
    rw [norm_div, mem_sphere_zero_iff_norm.mp hb, mem_sphere_zero_iff_norm.mp ha, div_one]
  refine ⟨((differentiable_const (b / a)).mul differentiable_id).differentiableOn, ?_, ?_⟩
  · intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, hnorm, one_mul]
    exact hz
  · intro γ₁ hγ₁
    have hγ₁' : γ₁ ∈ discGeodesicsThrough (ua : ℂ) := hγ₁
    rw [discGeodesicsThrough_circle ua, mem_imageFamily_iff] at hγ₁'
    obtain ⟨γ₀, hγ₀, rfl⟩ := hγ₁'
    have hmem_b : ((fun z : ℂ ↦ (ub : ℂ) * z) '' γ₀) ∈ discGeodesicsThrough (ub : ℂ) := by
      rw [discGeodesicsThrough_circle ub, mem_imageFamily_iff]
      exact ⟨γ₀, hγ₀, rfl⟩
    refine ⟨(fun z : ℂ ↦ (ub : ℂ) * z) '' γ₀, hmem_b, ?_⟩
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨w, hw, ?_⟩
    dsimp only [ua, ub]
    field_simp [ha_ne]

/-- **Theorem 2 (rotation reduction)**: for boundary points $a, b \in \partial\mathbb{D}$,
$f \in GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$ if and only if
$f(z) = (b / a) g(z)$ on $\mathbb{D}$ for some $g \in GP(\mathfrak{G}^{\mathbb{D}}_a)$. -/
theorem mem_gp_disc_boundary_iff {a b : ℂ}
    (ha : a ∈ sphere (0 : ℂ) 1) (hb : b ∈ sphere (0 : ℂ) 1) (f : ℂ → ℂ) :
    IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough a) (discGeodesicsThrough b) f ↔
      ∃ g : ℂ → ℂ, IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
        (discGeodesicsThrough a) (discGeodesicsThrough a) g ∧
        EqOn f (fun z ↦ (b / a) * g z) (ball (0 : ℂ) 1) := by
  have ha_ne : a ≠ 0 := by
    intro h0; subst h0; norm_num at ha
  have hb_ne : b ≠ 0 := by
    intro h0; subst h0; norm_num at hb
  constructor
  · intro hf
    refine ⟨fun z ↦ (a / b) * f z, ?_, fun z _ ↦ ?_⟩
    · exact (gp_circle_mul_boundary hb ha).comp hf
    · field_simp [ha_ne, hb_ne]
  · rintro ⟨g, hg, heq⟩
    have hcomp := (gp_circle_mul_boundary ha hb).comp hg
    refine ⟨hcomp.1.congr fun z hz ↦ heq hz, ?_, ?_⟩
    · intro z hz
      rw [heq hz]
      exact hcomp.2.1 hz
    · intro γ₁ hγ₁
      obtain ⟨γ₂, hγ₂, hsub⟩ := hcomp.2.2 γ₁ hγ₁
      refine ⟨γ₂, hγ₂, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [heq (discGeodesicsThrough_subset_ball a hγ₁ hz)]
      exact hsub ⟨z, hz, rfl⟩

/-- **Theorem 2 (explicit fractional-linear characterization)**: for boundary points
$a, b \in \partial\mathbb{D}$, a nonconstant map $f : \mathbb{C} \to \mathbb{C}$ belongs to
$GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$ if and only if
$f(z) = (b / a) \bigl(a C^{-1}(m C(\bar{a} z) + \beta)\bigr)$ on $\mathbb{D}$ for some
$m > 0$ and $\beta \in \mathbb{C}$ with $\mathrm{Re}(\beta) \ge 0$. -/
theorem mem_gp_disc_boundary_nonconst_iff {a b : ℂ}
    (ha : a ∈ sphere (0 : ℂ) 1) (hb : b ∈ sphere (0 : ℂ) 1) {f : ℂ → ℂ}
    (hfnc : ¬ ∃ c : ℂ, EqOn f (fun _ ↦ c) (ball (0 : ℂ) 1)) :
    IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough a) (discGeodesicsThrough b) f ↔
      ∃ (m : ℝ) (β : ℂ), 0 < m ∧ 0 ≤ β.re ∧
        EqOn f (fun z ↦ (b / a) *
            (a * discCayleyInv ((m : ℂ) * discCayley (starRingEnd ℂ a * z) + β)))
          (ball (0 : ℂ) 1) := by
  constructor
  · intro hf
    obtain ⟨g, hg, heq⟩ := (mem_gp_disc_boundary_iff ha hb f).mp hf
    have hgnc : ¬ ∃ c : ℂ, EqOn g (fun _ ↦ c) (ball (0 : ℂ) 1) := by
      rintro ⟨c, hc⟩
      refine hfnc ⟨(b / a) * c, fun z hz ↦ ?_⟩
      rw [heq hz]
      dsimp only
      rw [hc hz]
    obtain ⟨m, β, hm, hβ, hgeq⟩ := (mem_gp_disc_boundary_self_nonconst_iff ha hgnc).mp hg
    exact ⟨m, β, hm, hβ, fun z hz ↦ by rw [heq hz]; dsimp only; rw [hgeq hz]⟩
  · rintro ⟨m, β, hm, hβ, heq⟩
    let g : ℂ → ℂ := fun z ↦ a * discCayleyInv ((m : ℂ) * discCayley (starRingEnd ℂ a * z) + β)
    have hgnc : ¬ ∃ c : ℂ, EqOn g (fun _ ↦ c) (ball (0 : ℂ) 1) := by
      rintro ⟨c, hc⟩
      refine hfnc ⟨(b / a) * c, fun z hz ↦ ?_⟩
      rw [heq hz]
      dsimp only
      rw [show a * discCayleyInv ((m : ℂ) * discCayley (starRingEnd ℂ a * z) + β) = g z from rfl,
        hc hz]
    have hg : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
        (discGeodesicsThrough a) (discGeodesicsThrough a) g :=
      (mem_gp_disc_boundary_self_nonconst_iff ha hgnc).mpr ⟨m, β, hm, hβ, fun _ _ ↦ rfl⟩
    exact (mem_gp_disc_boundary_iff ha hb f).mpr ⟨g, hg, heq⟩

/-! ### 3. Boundary-to-interior case (Theorem 9) and Errata counterexample -/

private lemma mem_gp_disc_one_to_zero_iff_rightHalfPlane (f : ℂ → ℂ) :
    IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough 1) (discGeodesicsThrough 0) f ↔
      MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      IsGeodesicPreserving rightHalfPlane (ball (0 : ℂ) 1)
        (range rightHalfPlaneHorizRay) (discGeodesicsThrough 0)
        (f ∘ discCayleyInv) := by
  rw [discGeodesicsThrough_one_eq]
  have hid_fam : imageFamily id (discGeodesicsThrough 0) = discGeodesicsThrough 0 := by
    ext γ; simp
  refine ⟨fun hf ↦ ⟨hf.2.1, ?_⟩, fun ⟨hfm, hconj⟩ ↦ ?_⟩
  · have hf' : IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
        (imageFamily discCayleyInv (range rightHalfPlaneHorizRay))
        (imageFamily id (discGeodesicsThrough 0)) f := by
      rwa [hid_fam]
    exact (isGeodesicPreserving_conj_iff
      differentiableOn_discCayleyInv mapsTo_discCayleyInv
      differentiableOn_discCayley mapsTo_discCayley
      leftInvOn_discCayley
      differentiableOn_id
      differentiableOn_id (mapsTo_id _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (by rintro _ ⟨y₀, rfl⟩; exact rightHalfPlaneHorizRay_subset y₀)
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball 0 hγ)
      hf.2.1).mp hf'
  · have hf' := (isGeodesicPreserving_conj_iff
      differentiableOn_discCayleyInv mapsTo_discCayleyInv
      differentiableOn_discCayley mapsTo_discCayley
      leftInvOn_discCayley
      differentiableOn_id
      differentiableOn_id (mapsTo_id _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (by rintro _ ⟨y₀, rfl⟩; exact rightHalfPlaneHorizRay_subset y₀)
      (fun _ hγ ↦ discGeodesicsThrough_subset_ball 0 hγ)
      hfm).mpr hconj
    rwa [hid_fam] at hf'

private lemma quotient_im_eq_zero_of_gp_rightHalfPlane_to_zero {F : ℂ → ℂ}
    (hGP : ∀ γ₁ ∈ range rightHalfPlaneHorizRay, ∃ γ₂ ∈ discGeodesicsThrough 0, F '' γ₁ ⊆ γ₂)
    {z : ℂ} (hz : z ∈ rightHalfPlane) {t : ℝ} (ht : 0 < t) :
    (F (z + (t : ℂ)) / F z).im = 0 := by
  rw [mem_rightHalfPlane_iff] at hz
  obtain ⟨γ₂, hγ₂, hsub⟩ := hGP (rightHalfPlaneHorizRay z.im) ⟨z.im, rfl⟩
  obtain ⟨u, rfl⟩ := (mem_discGeodesicsThrough_zero_iff γ₂).mp hγ₂
  have hz_ray : z ∈ rightHalfPlaneHorizRay z.im :=
    ⟨z.re, hz, Complex.re_add_im z |>.symm⟩
  have hzt_ray : z + (t : ℂ) ∈ rightHalfPlaneHorizRay z.im := by
    refine ⟨z.re + t, by linarith, ?_⟩
    apply Complex.ext <;> simp
  obtain ⟨r₁, -, hr₁⟩ := hsub ⟨z, hz_ray, rfl⟩
  obtain ⟨r₂, -, hr₂⟩ := hsub ⟨z + (t : ℂ), hzt_ray, rfl⟩
  have h1 : starRingEnd ℂ (u : ℂ) * F z = (r₁ : ℂ) := by
    rw [hr₁, ← mul_assoc, conj_circle_mul, one_mul]
  have h2 : starRingEnd ℂ (u : ℂ) * F (z + (t : ℂ)) = (r₂ : ℂ) := by
    rw [hr₂, ← mul_assoc, conj_circle_mul, one_mul]
  have hu_ne : starRingEnd ℂ (u : ℂ) ≠ 0 := star_ne_zero.mpr (Circle.coe_ne_zero u)
  have hdiv : F (z + (t : ℂ)) / F z =
      (starRingEnd ℂ (u : ℂ) * F (z + (t : ℂ))) / (starRingEnd ℂ (u : ℂ) * F z) :=
    (mul_div_mul_left (F (z + (t : ℂ))) (F z) hu_ne).symm
  rw [hdiv, h1, h2]
  norm_cast

private lemma ne_zero_on_rightHalfPlane_of_gp_to_zero {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F rightHalfPlane)
    (hGP : ∀ γ₁ ∈ range rightHalfPlaneHorizRay, ∃ γ₂ ∈ discGeodesicsThrough 0, F '' γ₁ ⊆ γ₂)
    (hFnc : ¬ ∃ c : ℂ, EqOn F (fun _ ↦ c) rightHalfPlane) :
    ∀ z ∈ rightHalfPlane, F z ≠ 0 := by
  intro z₀ hz₀ hFz₀
  have hFan : AnalyticOnNhd ℂ F rightHalfPlane := hFd.analyticOnNhd isOpen_rightHalfPlane
  have hev : ∀ᶠ z in 𝓝[≠] z₀, F z ≠ F z₀ := by
    rcases (hFan z₀ hz₀).eventually_eq_or_eventually_ne analyticAt_const with hconst | hne
    · exfalso
      refine hFnc ⟨F z₀, fun z hz ↦ ?_⟩
      exact hFan.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        isConnected_rightHalfPlane.isPreconnected hz₀
        (hconst.filter_mono nhdsWithin_le_nhds).frequently hz
    · exact hne
  rw [hFz₀] at hev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₁, hr₁_pos, hr₁_ne⟩ := hev
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_rightHalfPlane.mem_nhds hz₀)
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  let U_pos : Set ℂ := ball z₀ r ∩ {z : ℂ | z₀.im < z.im}
  have hU_pos_open : IsOpen U_pos :=
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hU_pos_conv : Convex ℝ U_pos := by
    refine (convex_ball z₀ r).inter fun x hx y hy a b ha hb hab ↦ ?_
    rw [mem_ofPred_eq] at hx hy ⊢
    simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact hy
    · have h1 : 0 < a * (x.im - z₀.im) := mul_pos ha_pos (sub_pos.mpr hx)
      have h2 : 0 ≤ b * (y.im - z₀.im) := mul_nonneg hb (sub_nonneg.mpr hy.le)
      have hsum : a * x.im + b * y.im - z₀.im =
          a * (x.im - z₀.im) + b * (y.im - z₀.im) := by
        calc a * x.im + b * y.im - z₀.im = a * x.im + b * y.im - (a + b) * z₀.im := by
              rw [hab, one_mul]
          _ = a * (x.im - z₀.im) + b * (y.im - z₀.im) := by ring
      linarith
  have hU_pos_sub : U_pos ⊆ rightHalfPlane := fun z hz ↦
    hr₂_sub (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hz.1) (min_le_right _ _)))
  have hU_pos_ne : ∀ z ∈ U_pos, F z ≠ 0 := by
    intro z hz
    have hzne : z ≠ z₀ := fun h ↦ lt_irrefl z₀.im (h ▸ hz.2)
    exact hr₁_ne (lt_of_lt_of_le (mem_ball.mp hz.1) (min_le_left _ _)) hzne
  have hw₀_mem : z₀ + ((r / 2 : ℝ) : ℂ) * I ∈ U_pos := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hr_pos), Complex.norm_I, mul_one]
      linarith
    · simp [half_pos hr_pos]
  have hU_pos_conn : IsConnected U_pos := ⟨⟨_, hw₀_mem⟩, hU_pos_conv.isPreconnected⟩
  have hvanish_ray : ∀ t : ℝ, 0 < t → F (z₀ + (t : ℂ)) = 0 := by
    intro t ht
    have hq_diff : DifferentiableOn ℂ (fun z : ℂ ↦ F (z + (t : ℂ)) / F z) U_pos := by
      intro z hz
      have hz_rhp : z ∈ rightHalfPlane := hU_pos_sub hz
      have hzt_rhp : z + (t : ℂ) ∈ rightHalfPlane := by
        rw [mem_rightHalfPlane_iff] at hz_rhp ⊢
        simp only [Complex.add_re, Complex.ofReal_re]
        linarith
      exact ((hFd.differentiableAt (isOpen_rightHalfPlane.mem_nhds hzt_rhp)).comp z
        (differentiableAt_id.add (differentiableAt_const _)) |>.div
        (hFd.differentiableAt (isOpen_rightHalfPlane.mem_nhds hz_rhp))
        (hU_pos_ne z hz)).differentiableWithinAt
    have hq_im : ∀ z ∈ U_pos, (F (z + (t : ℂ)) / F z).im = 0 :=
      fun z hz ↦ quotient_im_eq_zero_of_gp_rightHalfPlane_to_zero hGP (hU_pos_sub hz) ht
    obtain ⟨c, hc⟩ := AnalyticOnNhd.eq_const_of_im_eq_const
      (hq_diff.analyticOnNhd hU_pos_open) hq_im hU_pos_open hU_pos_conn
    have heq_mul : ∀ z ∈ U_pos, F (z + (t : ℂ)) = c * F z := by
      intro z hz
      have := hc z hz
      exact (div_eq_iff (hU_pos_ne z hz)).mp this
    let seq : ℕ → ℂ := fun n ↦ z₀ + ((r / ((n : ℝ) + 2) : ℝ) : ℂ) * I
    have hseq_mem : ∀ n : ℕ, seq n ∈ U_pos := by
      intro n
      have hpos : 0 < r / ((n : ℝ) + 2) := by positivity
      refine ⟨?_, ?_⟩
      · rw [mem_ball_iff_norm]
        simp only [seq, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos, Complex.norm_I, mul_one]
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      · rw [mem_ofPred_eq]
        simp only [seq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, lt_add_iff_pos_right]
        exact hpos
    have hseq_tend : Tendsto seq atTop (𝓝 z₀) := by
      have h0 : Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun n : ℕ ↦ r * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul h1
        refine h2.congr fun n ↦ ?_
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      have h0c : Tendsto (fun n : ℕ ↦ ((r / ((n : ℝ) + 2) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp h0).mul tendsto_const_nhds
      simpa [seq] using tendsto_const_nhds.add h0c
    have hzt₀_rhp : z₀ + (t : ℂ) ∈ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff] at hz₀ ⊢
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith
    have hcontL : ContinuousAt (fun z : ℂ ↦ F (z + (t : ℂ))) z₀ :=
      ContinuousAt.comp (g := F) (f := fun z : ℂ ↦ z + (t : ℂ))
        (hFd.continuousOn.continuousAt (isOpen_rightHalfPlane.mem_nhds hzt₀_rhp))
        (continuous_id.add continuous_const).continuousAt
    have hcontR : ContinuousAt (fun z : ℂ ↦ c * F z) z₀ :=
      continuous_const.continuousAt.mul
        (hFd.continuousOn.continuousAt (isOpen_rightHalfPlane.mem_nhds hz₀))
    have hlim : F (z₀ + (t : ℂ)) = c * F z₀ :=
      tendsto_nhds_unique (hcontL.tendsto.comp hseq_tend)
        ((hcontR.tendsto.comp hseq_tend).congr fun n ↦ (heq_mul _ (hseq_mem n)).symm)
    rw [hlim, hFz₀, mul_zero]
  have hz₁_rhp : z₀ + 1 ∈ rightHalfPlane := by
    rw [mem_rightHalfPlane_iff] at hz₀ ⊢
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (z₀ + 1), F z = 0 := by
    rw [frequently_nhdsWithin_iff]
    rw [Filter.frequently_iff_seq_forall]
    refine ⟨fun n : ℕ ↦ z₀ + ((1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ), ?_, fun n ↦ ⟨?_, ?_⟩⟩
    · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        refine h1.congr fun n ↦ ?_
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      have h1 : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
        have h1r : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 2)) atTop (𝓝 ((1 : ℝ) + 0)) :=
          tendsto_const_nhds.add h0
        rw [add_zero] at h1r
        exact (Complex.continuous_ofReal.tendsto 1).comp h1r
      simpa using tendsto_const_nhds.add h1
    · have hpos : 0 < 1 + 1 / ((n : ℝ) + 2) := by positivity
      exact hvanish_ray _ hpos
    · intro heq1
      simp only [mem_singleton_iff, add_right_inj] at heq1
      have hre := congrArg Complex.re heq1
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  refine hFnc ⟨0, fun z hz ↦ ?_⟩
  exact hFan.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    isConnected_rightHalfPlane.isPreconnected hz₁_rhp hfreq hz

/-- **Theorem 9**: nonconstant geodesic-preserving maps from $\mathfrak{G}^{\mathbb{D}}_1$ to
$\mathfrak{G}^{\mathbb{D}}_0$ are precisely $f(z) = \exp(a C(z) - \beta)$ with $a < 0$ and
$\mathrm{Re}(\beta) \ge 0$. -/
theorem mem_gp_disc_one_to_zero_nonconst_iff {f : ℂ → ℂ}
    (hfnc : ¬ ∃ c : ℂ, EqOn f (fun _ ↦ c) (ball (0 : ℂ) 1)) :
    IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough 1) (discGeodesicsThrough 0) f ↔
      ∃ (a : ℝ) (β : ℂ), a < 0 ∧ 0 ≤ β.re ∧
        EqOn f (fun z ↦ Complex.exp ((a : ℂ) * discCayley z - β)) (ball (0 : ℂ) 1) := by
  let F : ℂ → ℂ := f ∘ discCayleyInv
  have hFnc : ¬ ∃ c : ℂ, EqOn F (fun _ ↦ c) rightHalfPlane := by
    rintro ⟨c, hc⟩
    refine hfnc ⟨c, fun z hz ↦ ?_⟩
    have hstep := hc (mapsTo_discCayley hz)
    simpa only [F, Function.comp_apply, leftInvOn_discCayley hz] using hstep
  constructor
  · intro hf
    obtain ⟨_, hFd, hFm, hGP⟩ := (mem_gp_disc_one_to_zero_iff_rightHalfPlane f).mp hf
    have hF_ne : ∀ z ∈ rightHalfPlane, F z ≠ 0 :=
      ne_zero_on_rightHalfPlane_of_gp_to_zero hFd hGP hFnc
    have hshift :
        ∀ t : ℝ, 0 < t → ∃ c : ℝ, ∀ z ∈ rightHalfPlane, F (z + (t : ℂ)) = (c : ℂ) * F z := by
      intro t ht
      have hq_diff : DifferentiableOn ℂ (fun z : ℂ ↦ F (z + (t : ℂ)) / F z) rightHalfPlane := by
        intro z hz
        have hzt : z + (t : ℂ) ∈ rightHalfPlane := by
          rw [mem_rightHalfPlane_iff] at hz ⊢
          simp only [Complex.add_re, Complex.ofReal_re]
          linarith
        exact ((hFd.differentiableAt (isOpen_rightHalfPlane.mem_nhds hzt)).comp z
          (differentiableAt_id.add (differentiableAt_const _)) |>.div
          (hFd.differentiableAt (isOpen_rightHalfPlane.mem_nhds hz))
          (hF_ne z hz)).differentiableWithinAt
      have hq_im : ∀ z ∈ rightHalfPlane, (F (z + (t : ℂ)) / F z).im = 0 :=
        fun z hz ↦ quotient_im_eq_zero_of_gp_rightHalfPlane_to_zero hGP hz ht
      obtain ⟨c₀, hc₀⟩ := AnalyticOnNhd.eq_const_of_im_eq_const
        (hq_diff.analyticOnNhd isOpen_rightHalfPlane) hq_im
        isOpen_rightHalfPlane isConnected_rightHalfPlane
      have h1_mem : (1 : ℂ) ∈ rightHalfPlane := by rw [mem_rightHalfPlane_iff]; simp
      have hc₀_im : c₀.im = 0 := by
        rw [← hc₀ 1 h1_mem]
        exact hq_im 1 h1_mem
      refine ⟨c₀.re, fun z hz ↦ ?_⟩
      have hc₀_eq : c₀ = (c₀.re : ℂ) := Complex.ext rfl hc₀_im
      rw [← hc₀_eq]
      exact (div_eq_iff (hF_ne z hz)).mp (hc₀ z hz)
    let G : ℂ → ℂ := fun z ↦ deriv F z / F z
    have hGd : DifferentiableOn ℂ G rightHalfPlane := by
      intro z hz
      exact ((hFd.deriv isOpen_rightHalfPlane).differentiableAt
        (isOpen_rightHalfPlane.mem_nhds hz)
        |>.div (hFd.differentiableAt (isOpen_rightHalfPlane.mem_nhds hz))
        (hF_ne z hz)).differentiableWithinAt
    have hG_shift : ∀ (z : ℂ) (t : ℝ), z ∈ rightHalfPlane → 0 < t → G (z + (t : ℂ)) = G z := by
      intro z t hz ht
      obtain ⟨c, hc⟩ := hshift t ht
      have hzt : z + (t : ℂ) ∈ rightHalfPlane := by
        rw [mem_rightHalfPlane_iff] at hz ⊢
        simp only [Complex.add_re, Complex.ofReal_re]
        linarith
      have hc_ne : (c : ℂ) ≠ 0 := by
        intro hc0
        have := hc z hz
        rw [hc0, zero_mul] at this
        exact hF_ne _ hzt this
      have hev : (fun w ↦ F (w + (t : ℂ))) =ᶠ[𝓝 z] (fun w ↦ (c : ℂ) * F w) := by
        filter_upwards [isOpen_rightHalfPlane.mem_nhds hz] with w hw
        exact hc w hw
      have hder_eq : deriv F (z + (t : ℂ)) = (c : ℂ) * deriv F z := by
        have h1 : deriv (fun w ↦ F (w + (t : ℂ))) z = deriv (fun w ↦ (c : ℂ) * F w) z :=
          hev.deriv_eq
        have hFz : DifferentiableAt ℂ F z :=
          hFd.differentiableAt (isOpen_rightHalfPlane.mem_nhds hz)
        have hFzt : DifferentiableAt ℂ F (z + (t : ℂ)) :=
          hFd.differentiableAt (isOpen_rightHalfPlane.mem_nhds hzt)
        have hcomp_d : deriv (fun w ↦ F (w + (t : ℂ))) z = deriv F (z + (t : ℂ)) := by
          have hcomp : HasDerivAt (F ∘ fun w : ℂ ↦ w + (t : ℂ)) (deriv F (z + (t : ℂ)) * 1) z :=
            hFzt.hasDerivAt.comp z ((hasDerivAt_id z).add_const (t : ℂ))
          rw [mul_one] at hcomp
          exact hcomp.deriv
        rw [hcomp_d, deriv_const_mul _ hFz] at h1
        exact h1
      dsimp only [G]
      rw [hder_eq, hc z hz]
      exact mul_div_mul_left _ _ hc_ne
    have hG_deriv : ∀ z ∈ rightHalfPlane, deriv G z = 0 := by
      intro z hz
      have hz1 : z + 1 ∈ rightHalfPlane := by
        rw [mem_rightHalfPlane_iff] at hz ⊢
        simp only [Complex.add_re, Complex.one_re]
        linarith
      have hGz1 : DifferentiableAt ℂ G (z + 1) :=
        hGd.differentiableAt (isOpen_rightHalfPlane.mem_nhds hz1)
      have hev : (fun t : ℝ ↦ G (z + (t : ℂ))) =ᶠ[𝓝 (1 : ℝ)] (fun _ ↦ G z) := by
        filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
        exact hG_shift z t hz ht
      have hd_const : HasDerivAt (fun t : ℝ ↦ G (z + (t : ℂ))) 0 (1 : ℝ) :=
        (hasDerivAt_const (1 : ℝ) (G z)).congr_of_eventuallyEq hev
      have hd_chain : HasDerivAt (fun t : ℝ ↦ G (z + (t : ℂ))) (deriv G (z + 1)) (1 : ℝ) := by
        have h1 : HasDerivAt (fun w : ℂ ↦ G (z + w)) (deriv G (z + 1)) (1 : ℂ) := by
          have hcomp : HasDerivAt (G ∘ fun w : ℂ ↦ z + w) (deriv G (z + 1) * 1) (1 : ℂ) :=
            hGz1.hasDerivAt.comp (1 : ℂ) ((hasDerivAt_id (1 : ℂ)).const_add z)
          rw [mul_one] at hcomp
          exact hcomp
        simpa using h1.comp_ofReal
      have hd_eq : deriv G (z + 1) = 0 := hd_chain.unique hd_const
      have hev_z : (fun w ↦ G (w + 1)) =ᶠ[𝓝 z] G := by
        filter_upwards [isOpen_rightHalfPlane.mem_nhds hz] with w hw
        simpa using hG_shift w 1 hw zero_lt_one
      rw [← hev_z.deriv_eq]
      have hcomp_d : deriv (fun w ↦ G (w + 1)) z = deriv G (z + 1) := by
        have hcomp : HasDerivAt (G ∘ fun w : ℂ ↦ w + 1) (deriv G (z + 1) * 1) z :=
          hGz1.hasDerivAt.comp z ((hasDerivAt_id z).add_const (1 : ℂ))
        rw [mul_one] at hcomp
        exact hcomp.deriv
      rw [hcomp_d, hd_eq]
    let α : ℂ := G 1
    have hG_const : ∀ z ∈ rightHalfPlane, G z = α :=
      eqOn_const_of_deriv_eq_zero_rightHalfPlane hGd hG_deriv
    let H : ℂ → ℂ := fun z ↦ F z * Complex.exp (-α * z)
    have hHd : DifferentiableOn ℂ H rightHalfPlane :=
      hFd.mul ((differentiable_const (-α)).mul differentiable_id).cexp.differentiableOn
    have hH_deriv : ∀ z ∈ rightHalfPlane, deriv H z = 0 := by
      intro z hz
      have hFz : DifferentiableAt ℂ F z :=
        hFd.differentiableAt (isOpen_rightHalfPlane.mem_nhds hz)
      have hexp_d : HasDerivAt (fun w ↦ Complex.exp (-α * w)) (-α * Complex.exp (-α * z)) z := by
        have hcomp : HasDerivAt (Complex.exp ∘ fun w : ℂ ↦ -α * w)
            (Complex.exp (-α * z) * (-α * 1)) z :=
          (Complex.hasDerivAt_exp (-α * z)).comp z ((hasDerivAt_id z).const_mul (-α))
        have heq_mul : Complex.exp (-α * z) * (-α * 1) = -α * Complex.exp (-α * z) := by ring
        rw [heq_mul] at hcomp
        exact hcomp
      have hprod := hFz.hasDerivAt.mul hexp_d
      have hd_eq : deriv H z = (deriv F z - α * F z) * Complex.exp (-α * z) := by
        change deriv (F * fun w ↦ Complex.exp (-α * w)) z = _
        rw [hprod.deriv]
        ring
      have hGz : deriv F z = α * F z := (div_eq_iff (hF_ne z hz)).mp (hG_const z hz)
      rw [hd_eq, hGz, sub_self, zero_mul]
    have hH_const : ∀ z ∈ rightHalfPlane, H z = H 1 :=
      eqOn_const_of_deriv_eq_zero_rightHalfPlane hHd hH_deriv
    have h1_mem : (1 : ℂ) ∈ rightHalfPlane := by rw [mem_rightHalfPlane_iff]; simp
    have hH1_ne : H 1 ≠ 0 := mul_ne_zero (hF_ne 1 h1_mem) (Complex.exp_ne_zero _)
    let γ : ℂ := Complex.log (H 1)
    have hF_exp : ∀ z ∈ rightHalfPlane, F z = Complex.exp (α * z + γ) := by
      intro z hz
      have hHz := hH_const z hz
      dsimp only [H] at hHz
      calc F z = F z * Complex.exp (-α * z) * Complex.exp (α * z) := by
            rw [mul_assoc, ← Complex.exp_add]
            simp
        _ = H 1 * Complex.exp (α * z) := by rw [hHz]
        _ = Complex.exp γ * Complex.exp (α * z) := by rw [Complex.exp_log hH1_ne]
        _ = Complex.exp (α * z + γ) := by rw [← Complex.exp_add, add_comm]
    have hα_im : α.im = 0 := by
      have hexp_im : ∀ t : ℝ, 0 < t → (Complex.exp (α * (t : ℂ))).im = 0 := by
        intro t ht
        obtain ⟨c, hc⟩ := hshift t ht
        have hstep := hc 1 h1_mem
        have h1t_mem : 1 + (t : ℂ) ∈ rightHalfPlane := by
          rw [mem_rightHalfPlane_iff]
          simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
          linarith
        rw [hF_exp (1 + (t : ℂ)) h1t_mem, hF_exp 1 h1_mem] at hstep
        have hmul_exp : Complex.exp (α * (1 + (t : ℂ)) + γ) =
            Complex.exp (α * (t : ℂ)) * Complex.exp (α * 1 + γ) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        rw [hmul_exp] at hstep
        have heq_c : Complex.exp (α * (t : ℂ)) = (c : ℂ) :=
          mul_right_cancel₀ (Complex.exp_ne_zero _) hstep
        rw [heq_c]
        simp
      have hd_zero :
          HasDerivWithinAt (fun t : ℝ ↦ (Complex.exp (α * (t : ℂ))).im) 0 (Ioi 0) 0 := by
        refine (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (0 : ℝ)).congr_of_eventuallyEq ?_ (by simp)
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hexp_im t ht
      have hd_exp : HasDerivAt (fun t : ℝ ↦ (Complex.exp (α * (t : ℂ))).im) α.im 0 := by
        have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (α * w)) α 0 := by
          have hcomp : HasDerivAt (Complex.exp ∘ fun w : ℂ ↦ α * w)
              (Complex.exp (α * 0) * (α * 1)) 0 :=
            (Complex.hasDerivAt_exp (α * 0)).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul α)
          have heq_val : Complex.exp (α * 0) * (α * 1) = α := by simp
          rw [heq_val] at hcomp
          exact hcomp
        have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1.comp_ofReal
        simpa [Function.comp_def] using h2
      have hclm := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq hd_exp.hasDerivWithinAt hd_zero
      simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hclm
    let a : ℝ := α.re
    have hα_eq : α = (a : ℂ) := Complex.ext rfl hα_im
    let β : ℂ := -γ
    have hbound : ∀ x : ℝ, 0 < x → a * x + γ.re < 0 := by
      intro x hx
      have hx_mem : (x : ℂ) ∈ rightHalfPlane := by rw [mem_rightHalfPlane_iff]; simpa using hx
      have hlt1 : ‖F (x : ℂ)‖ < 1 := mem_ball_zero_iff.mp (hFm hx_mem)
      rw [hF_exp _ hx_mem, hα_eq, Complex.norm_exp] at hlt1
      have hre : ((a : ℂ) * (x : ℂ) + γ).re = a * x + γ.re := by simp
      rw [hre] at hlt1
      exact Real.exp_lt_one_iff.mp hlt1
    have hβ_re : 0 ≤ β.re := by
      have htend : Tendsto (fun n : ℕ ↦ a * (1 / ((n : ℝ) + 1)) + γ.re) atTop
          (𝓝 (a * 0 + γ.re)) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact (tendsto_const_nhds.mul h0).add tendsto_const_nhds
      have hγ_le : a * 0 + γ.re ≤ 0 :=
        le_of_tendsto htend (Eventually.of_forall fun n ↦ (hbound _ (by positivity)).le)
      dsimp only [β]
      simp only [Complex.neg_re]
      linarith
    have ha_ne : a ≠ 0 := by
      intro ha0
      refine hFnc ⟨Complex.exp γ, fun z hz ↦ ?_⟩
      rw [hF_exp z hz, hα_eq, ha0]
      simp
    have ha_neg : a < 0 := by
      refine lt_of_le_of_ne (not_lt.mp fun hgt ↦ ?_) ha_ne
      let x : ℝ := (|γ.re| + 1) / a
      have hx_pos : 0 < x := div_pos (by positivity) hgt
      have hlt := hbound x hx_pos
      have hax : a * x = |γ.re| + 1 := by
        dsimp only [x]
        field_simp [ha_ne]
      linarith [neg_abs_le γ.re]
    refine ⟨a, β, ha_neg, hβ_re, fun z hz ↦ ?_⟩
    have hstep := hF_exp (discCayley z) (mapsTo_discCayley hz)
    simp only [F, Function.comp_apply, leftInvOn_discCayley hz] at hstep
    rw [hstep, hα_eq]
    congr 1
    dsimp only [β]
    ring
  · rintro ⟨a, β, ha, hβ, heq⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (((differentiableOn_const (a : ℂ)).mul differentiableOn_discCayley).sub
        (differentiableOn_const β)).cexp.congr fun z hz ↦ heq hz
    · intro z hz
      rw [mem_ball_zero_iff, heq hz, Complex.norm_exp, Real.exp_lt_one_iff]
      have hcz : 0 < (discCayley z).re := mapsTo_discCayley hz
      simp only [Complex.sub_re, Complex.re_ofReal_mul]
      nlinarith
    · intro γ₁ hγ₁
      rw [discGeodesicsThrough_one_eq, mem_imageFamily_iff] at hγ₁
      obtain ⟨_, ⟨y₀, rfl⟩, rfl⟩ := hγ₁
      let v : Circle := Circle.exp (a * y₀ - β.im)
      refine ⟨discDiameter v, (mem_discGeodesicsThrough_zero_iff _).mpr ⟨v, rfl⟩, ?_⟩
      rintro _ ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      have hw_mem : ((t : ℂ) + (y₀ : ℂ) * I) ∈ rightHalfPlane := by
        rw [mem_rightHalfPlane_iff]
        simpa using ht
      have hz_mem : discCayleyInv ((t : ℂ) + (y₀ : ℂ) * I) ∈ ball (0 : ℂ) 1 :=
        mapsTo_discCayleyInv hw_mem
      rw [heq hz_mem]
      dsimp only
      rw [rightInvOn_discCayley hw_mem]
      let r : ℝ := Real.exp (a * t - β.re)
      have hr_pos : 0 < r := Real.exp_pos _
      have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      refine ⟨r, ⟨by linarith, hr_lt⟩, ?_⟩
      dsimp only [r, v]
      rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- **Errata counterexample (Theorems 2 and 8)**: for any point $a \in \mathbb{C}$ (in particular
any $a \in \partial\mathbb{D}$) and boundary point $b \in \partial\mathbb{D}$, the constant zero map
belongs to $GP(\mathfrak{G}^{\mathbb{D}}_a, \mathfrak{G}^{\mathbb{D}}_b)$. -/
theorem counterexample_thm2_thm8_constant (a : ℂ) {b : ℂ} (hb : b ∈ sphere (0 : ℂ) 1) :
    IsGeodesicPreserving (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
      (discGeodesicsThrough a) (discGeodesicsThrough b) (fun _ ↦ (0 : ℂ)) := by
  let ub : Circle := ⟨b, hb⟩
  have hmem_geo : discDiameter ub ∈ discGeodesicsThrough b := by
    refine ⟨discDiameter_mem_discGeodesicLines ub, ?_⟩
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ (ub : ℂ) * ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ), fun n ↦ ?_, ?_⟩
    · refine ⟨1 - 1 / ((n : ℝ) + 2), ⟨?_, ?_⟩, rfl⟩
      · have : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        linarith
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
    · have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
          refine h1.congr fun n ↦ ?_
          simp only [Nat.cast_add, Nat.cast_one]
          ring
        simpa using tendsto_const_nhds.sub h0
      have hctend : Tendsto (fun n : ℕ ↦ (ub : ℂ) * ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ))
          atTop (𝓝 ((ub : ℂ) * (1 : ℂ))) :=
        tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto 1).comp htend)
      simpa [ub] using hctend
  exact isGeodesicPreserving_const (mem_ball_self zero_lt_one) hmem_geo (zero_mem_discDiameter ub)

/-- No fractional-linear transformation fixing a boundary point $a \in \partial\mathbb{D}$
vanishes identically on $\mathbb{D}$. -/
theorem not_exists_moebius_fixing_boundary_eq_zero {a : ℂ} (ha : a ∈ sphere (0 : ℂ) 1) :
    ¬ ∃ (p q r s : ℂ), (p * a + q) / (r * a + s) = a ∧ r * a + s ≠ 0 ∧
      ∀ z ∈ ball (0 : ℂ) 1, (p * z + q) / (r * z + s) = 0 := by
  rintro ⟨p, q, r, s, hfix, hden_a, hzero⟩
  have ha_ne : a ≠ 0 := by
    intro h0; subst h0; norm_num at ha
  have h0 : q / s = 0 := by
    simpa using hzero 0 (mem_ball_self zero_lt_one)
  rcases div_eq_zero_iff.mp h0 with rfl | rfl
  · have h12 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have hval := hzero (1 / 2) h12
    simp only [add_zero, div_eq_zero_iff, mul_eq_zero, one_div, inv_eq_zero,
      OfNat.ofNat_ne_zero, or_false] at hval
    rcases hval with rfl | hden12
    · simp only [zero_mul, add_zero, zero_div] at hfix
      exact ha_ne hfix.symm
    · have hs0 : s = 0 := by
        have hm12 : (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]; norm_num
        have hval2 := hzero (-1 / 2) hm12
        simp only [add_zero, div_eq_zero_iff, mul_eq_zero] at hval2
        rcases hval2 with (rfl | hneg) | hdenm12
        · simp only [zero_mul, add_zero, zero_div] at hfix
          exact False.elim (ha_ne hfix.symm)
        · norm_num at hneg
        · linear_combination (hden12 + hdenm12) / 2
      rw [hs0, add_zero] at hden12
      have hr0 : r = 0 := by
        rcases mul_eq_zero.mp hden12 with rfl | h
        · rfl
        · simp at h
      exact hden_a (by simp [hr0, hs0])
  · simp only [add_zero] at hzero
    have h12 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have hm12 : (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have hval1 := hzero (1 / 2) h12
    have hval2 := hzero (-1 / 2) hm12
    rw [add_zero] at hfix hden_a
    have hr_ne : r ≠ 0 := left_ne_zero_of_mul hden_a
    have hnum1 : p * (1 / 2 : ℂ) + q = 0 :=
      (div_eq_zero_iff.mp hval1).resolve_right (mul_ne_zero hr_ne (by norm_num))
    have hnum2 : p * (-1 / 2 : ℂ) + q = 0 :=
      (div_eq_zero_iff.mp hval2).resolve_right (mul_ne_zero hr_ne (by norm_num))
    have hp0 : p = 0 := by linear_combination hnum1 - hnum2
    have hq0 : q = 0 := by linear_combination (hnum1 + hnum2) / 2
    simp only [hp0, zero_mul, hq0, add_zero, zero_div] at hfix
    exact ha_ne hfix.symm

end Papers.arxiv_2509_17814
