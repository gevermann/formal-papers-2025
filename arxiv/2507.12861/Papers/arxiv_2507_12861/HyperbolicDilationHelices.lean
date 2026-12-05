module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A note on helices in the
   Euclidean space and in the hyperbolic space", arXiv:2507.12861 (v1),
   https://arxiv.org/abs/2507.12861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12861.HyperbolicGeometry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperbolic Helices Associated to Hyperbolic Rotations (Dilations)

Formalization of Subsection 3.1 (`Theorem \ref{t31}`, `\eqref{h0}`, `\eqref{h01}`, and Killing
cylinders `\mathcal{C}_c`) of Rafael López, *"A note on helices in the Euclidean space and in the
hyperbolic space"* (`arXiv:2507.12861v1`), classifying general helices in the upper half-space
model `ℍ³` whose axis is the hyperbolic dilation Killing vector field `V = x ∂_x + y ∂_y + z ∂_z`
(under standard Lean axioms; Boyadzhiev curves `\eqref{h1}` are formalized in
`Papers.arxiv_2507_12861.HyperbolicBoyadzhiev`).

## Main declarations

* `Papers.arxiv_2507_12861.hypKillingCylinderFn` and
  `Papers.arxiv_2507_12861.hypKillingCylinder`: defining function `x² + y² - c² z²` and Killing
  cylinder `C_c = {(x, y, z) ∈ ℍ³ : x² + y² = c² z²}`.
* `Papers.arxiv_2507_12861.hypRotHelix` and `Papers.arxiv_2507_12861.hypRotHelixGeneral`:
  arc-length-parametrized helices (`\eqref{h0}`) for `V = x ∂_x + y ∂_y + z ∂_z`, together with
  their curvature and torsion (`\eqref{h01}`), axis decomposition `V / |V| = cos θ T + sin θ B`,
  and geodesic property in `C_c`.
* `Papers.arxiv_2507_12861.theorem_t31_classification`, `Papers.arxiv_2507_12861.theorem_t31`,
  `Papers.arxiv_2507_12861.theorem_t31_full`,
  `Papers.arxiv_2507_12861.theorem_t31_exists_all_angles`, and
  `Papers.arxiv_2507_12861.exists_nondegenerate_t31_helix`: complete classification
  (`Theorem \ref{t31}`) of `C²` general helices on `(a, b)` with axis `V`, existence for all
  angles `θ`, and an explicit non-degenerate witness.

## Source correspondence

* Subsection 3.1 (`\label{t31}`, `\eqref{h0}`, `\eqref{h01}`, and Killing cylinders `\mathcal{C}_c`)
  of `helix-space-for-arxiv.tex` (`arXiv:2507.12861v1`).

## Formalization notes

None.
-/

public section

open Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2507_12861

/-! ### Private Calculus, ODE, and Cylindrical Frame Helpers -/

private lemma coordX_eq_fst_zero (p : H3) : coordX p = (p : ModelH3).fst 0 := by
  have h := congrArg (fun v : ModelH3 ↦ v.fst 0) (mkModel_coord p); rwa [fst_mkModel_zero] at h

private lemma coordY_eq_fst_one (p : H3) : coordY p = (p : ModelH3).fst 1 := by
  have h := congrArg (fun v : ModelH3 ↦ v.fst 1) (mkModel_coord p); rwa [fst_mkModel_one] at h

private def projX : ModelH3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

private def projY : ModelH3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (1 : Fin 2)).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

private def projZ : ModelH3 →L[ℝ] ℝ := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ

private lemma hasDerivAt_proj {L : ModelH3 →L[ℝ] ℝ} {γ : ℝ → H3} {s : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s) :
    HasDerivAt (L ∘ (TauCeti.UpperHalfSpace.coe ∘ γ))
      (L (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s)) s :=
  L.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt

private lemma continuousOn_deriv_proj {L : ModelH3 →L[ℝ] ℝ} {γ : ℝ → H3} {a b : ℝ}
    (hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) (Ioo a b)) :
    ContinuousOn (deriv (L ∘ (TauCeti.UpperHalfSpace.coe ∘ γ))) (Ioo a b) := by
  have hd := hcd.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)
  refine (L.continuous.comp_continuousOn hd.continuousOn).congr fun s hs ↦ ?_
  dsimp only [Function.comp_apply]
  exact ((hasDerivAt_proj (L := L) ((hcd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
    (by norm_num))).deriv)

private lemma comp_projX (γ : ℝ → H3) : coordX ∘ γ = projX ∘ (TauCeti.UpperHalfSpace.coe ∘ γ) :=
  funext fun t ↦ coordX_eq_fst_zero (γ t)

private lemma comp_projY (γ : ℝ → H3) : coordY ∘ γ = projY ∘ (TauCeti.UpperHalfSpace.coe ∘ γ) :=
  funext fun t ↦ coordY_eq_fst_one (γ t)

private lemma comp_projZ (γ : ℝ → H3) : coordZ ∘ γ = projZ ∘ (TauCeti.UpperHalfSpace.coe ∘ γ) :=
  funext fun t ↦ (snd_coe_eq_coordZ (γ t)).symm

private lemma hasDerivAt_coordX {γ : ℝ → H3} {s : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s) :
    HasDerivAt (coordX ∘ γ) ((deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s).fst 0) s :=
  comp_projX γ ▸ hasDerivAt_proj hγ

private lemma hasDerivAt_coordY {γ : ℝ → H3} {s : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s) :
    HasDerivAt (coordY ∘ γ) ((deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s).fst 1) s :=
  comp_projY γ ▸ hasDerivAt_proj hγ

private lemma hasDerivAt_coordZ {γ : ℝ → H3} {s : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s) :
    HasDerivAt (coordZ ∘ γ) ((deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s).snd) s :=
  comp_projZ γ ▸ hasDerivAt_proj hγ

private lemma deriv_coe_eq_mkModel {γ : ℝ → H3} {s : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s) :
    deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s =
      mkModel (deriv (coordX ∘ γ) s) (deriv (coordY ∘ γ) s) (deriv (coordZ ∘ γ) s) :=
  ext_model (by rw [fst_mkModel_zero]; exact (hasDerivAt_coordX hγ).deriv.symm)
    (by rw [fst_mkModel_one]; exact (hasDerivAt_coordY hγ).deriv.symm)
    (by rw [snd_mkModel]; exact (hasDerivAt_coordZ hγ).deriv.symm)

private lemma continuousOn_coordX {γ : ℝ → H3} {s : Set ℝ}
    (hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) s) : ContinuousOn (coordX ∘ γ) s :=
  comp_projX γ ▸ projX.continuous.comp_continuousOn hcd.continuousOn

private lemma continuousOn_coordY {γ : ℝ → H3} {s : Set ℝ}
    (hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) s) : ContinuousOn (coordY ∘ γ) s :=
  comp_projY γ ▸ projY.continuous.comp_continuousOn hcd.continuousOn

private lemma continuousOn_coordZ {γ : ℝ → H3} {s : Set ℝ}
    (hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) s) : ContinuousOn (coordZ ∘ γ) s :=
  comp_projZ γ ▸ projZ.continuous.comp_continuousOn hcd.continuousOn

private lemma continuousOn_deriv_coordX {γ : ℝ → H3} {a b : ℝ}
    (hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) (Ioo a b)) :
    ContinuousOn (deriv (coordX ∘ γ)) (Ioo a b) := comp_projX γ ▸ continuousOn_deriv_proj hcd

private lemma continuousOn_deriv_coordY {γ : ℝ → H3} {a b : ℝ}
    (hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) (Ioo a b)) :
    ContinuousOn (deriv (coordY ∘ γ)) (Ioo a b) := comp_projY γ ▸ continuousOn_deriv_proj hcd

private lemma continuousOn_deriv_coordZ {γ : ℝ → H3} {a b : ℝ}
    (hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) (Ioo a b)) :
    ContinuousOn (deriv (coordZ ∘ γ)) (Ioo a b) := comp_projZ γ ▸ continuousOn_deriv_proj hcd

private lemma deriv_eq_of_eqOn_Ioo {γ γ₀ : ℝ → H3} {a b s : ℝ} (hs : s ∈ Ioo a b)
    (heq : ∀ t ∈ Ioo a b, γ t = γ₀ t) :
    deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s = deriv (TauCeti.UpperHalfSpace.coe ∘ γ₀) s :=
  Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦
    congrArg TauCeti.UpperHalfSpace.coe (heq t ht))

private lemma mkModel_eq_linear (a b c : ℝ) :
    mkModel a b c = a • e1Model + b • e2Model + c • e3Model := by apply ext_model <;> simp

private lemma hasDerivAt_mkModel {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ s : ℝ}
    (h₀ : HasDerivAt f₀ a₀ s) (h₁ : HasDerivAt f₁ a₁ s) (h₂ : HasDerivAt f₂ a₂ s) :
    HasDerivAt (fun t ↦ mkModel (f₀ t) (f₁ t) (f₂ t)) (mkModel a₀ a₁ a₂) s := by
  simp only [mkModel_eq_linear]
  exact ((h₀.smul_const e1Model).add (h₁.smul_const e2Model)).add (h₂.smul_const e3Model)

private lemma contDiff_mkModel {n : WithTop ℕ∞} {f₀ f₁ f₂ : ℝ → ℝ}
    (h₀ : ContDiff ℝ n f₀) (h₁ : ContDiff ℝ n f₁) (h₂ : ContDiff ℝ n f₂) :
    ContDiff ℝ n (fun t ↦ mkModel (f₀ t) (f₁ t) (f₂ t)) := by
  simp only [mkModel_eq_linear]
  exact ((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add (h₂.smul contDiff_const)

private lemma hypInner_hypFieldVModel (p : H3) (v : ModelH3) :
    hypInner p (hypFieldVModel p) v =
      (coordX p * v.fst 0 + coordY p * v.fst 1 + coordZ p * v.snd) / coordZ p ^ 2 := by
  rw [hypInner_def, hypFieldVModel_def, inner_model_eq, snd_coe_eq_coordZ,
    ← coordX_eq_fst_zero, ← coordY_eq_fst_one]

private lemma speed_sq_of_hypNorm_one {γ : ℝ → H3} {s : ℝ}
    (hdiff : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s)
    (hspd : hypNorm (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) = 1) :
    deriv (coordX ∘ γ) s ^ 2 + deriv (coordY ∘ γ) s ^ 2 + deriv (coordZ ∘ γ) s ^ 2 =
      coordZ (γ s) ^ 2 := by
  have h1 : hypNorm (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) ^ 2 = 1 := by
    rw [hspd, one_pow]
  rw [← hypInner_self, hypInner_def, deriv_coe_eq_mkModel hdiff, inner_mkModel] at h1
  have hz : coordZ (γ s) ≠ 0 := coordZ_ne_zero (γ s)
  field_simp [hz] at h1; linarith

private lemma horth_of_cone {γ : ℝ → H3} {a b c s : ℝ} (hs : s ∈ Ioo a b)
    (hdiff : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s)
    (hxy_c : ∀ t ∈ Ioo a b, coordX (γ t) ^ 2 + coordY (γ t) ^ 2 = c ^ 2 * coordZ (γ t) ^ 2) :
    coordX (γ s) * deriv (coordX ∘ γ) s + coordY (γ s) * deriv (coordY ∘ γ) s =
      c ^ 2 * coordZ (γ s) * deriv (coordZ ∘ γ) s := by
  have hx : HasDerivAt (coordX ∘ γ) (deriv (coordX ∘ γ) s) s := by
    have h := hasDerivAt_coordX hdiff; rwa [h.deriv]
  have hy : HasDerivAt (coordY ∘ γ) (deriv (coordY ∘ γ) s) s := by
    have h := hasDerivAt_coordY hdiff; rwa [h.deriv]
  have hz : HasDerivAt (coordZ ∘ γ) (deriv (coordZ ∘ γ) s) s := by
    have h := hasDerivAt_coordZ hdiff; rwa [h.deriv]
  have hd1 : HasDerivAt (fun t ↦ coordX (γ t) ^ 2 + coordY (γ t) ^ 2)
      (2 * coordX (γ s) * deriv (coordX ∘ γ) s + 2 * coordY (γ s) * deriv (coordY ∘ γ) s) s :=
    ((hx.pow 2).add (hy.pow 2)).congr_deriv (by dsimp only [Function.comp_apply]; ring)
  have hd2 : HasDerivAt (fun t ↦ c ^ 2 * coordZ (γ t) ^ 2)
      (c ^ 2 * (2 * coordZ (γ s) * deriv (coordZ ∘ γ) s)) s :=
    ((hz.pow 2).const_mul (c ^ 2)).congr_deriv (by dsimp only [Function.comp_apply]; ring)
  have heq := hd1.unique (hd2.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hxy_c))
  linarith

private lemma eq_of_hasDerivAt_zero_on_Ioo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a b : ℝ} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]; ext; simp [(hf s hs).deriv]

private lemma eq_const_of_sq_eq_sq_on_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Ioo a b)) (hsq : ∀ s ∈ Ioo a b, f s ^ 2 = c ^ 2) :
    ∃ σ ∈ ({-1, 1} : Set ℝ), ∀ s ∈ Ioo a b, f s = σ * c := by
  by_cases hc0 : c = 0
  · refine ⟨1, by simp, fun s hs ↦ ?_⟩
    have h0 := hsq s hs; rw [hc0, zero_pow two_ne_zero] at h0
    simp [hc0, sq_eq_zero_iff.mp h0]
  · let s₀ : ℝ := (a + b) / 2
    have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have hor : ∀ s ∈ Ioo a b, f s = c ∨ f s = -c := fun s hs ↦
      sq_eq_sq_iff_eq_or_eq_neg.mp (hsq s hs)
    have hno : ∀ s₁ ∈ Ioo a b, ∀ s₂ ∈ Ioo a b, f s₁ = c → f s₂ = -c → False := by
      intro s₁ hs₁ s₂ hs₂ h1 h2
      have h0_mem : (0 : ℝ) ∈ Icc (f s₂) (f s₁) ∨ (0 : ℝ) ∈ Icc (f s₁) (f s₂) := by
        rw [h1, h2]; rcases le_total c 0 with hle | hge
        · right; exact ⟨hle, by linarith⟩
        · left; exact ⟨by linarith, hge⟩
      obtain ⟨t, ht, hft0⟩ : (0 : ℝ) ∈ f '' Ioo a b := by
        rcases h0_mem with h0 | h0
        · exact (isPreconnected_Ioo.intermediate_value hs₂ hs₁ hcont) h0
        · exact (isPreconnected_Ioo.intermediate_value hs₁ hs₂ hcont) h0
      have ht0 := hsq t ht; rw [hft0, zero_pow two_ne_zero] at ht0
      exact hc0 (sq_eq_zero_iff.mp ht0.symm)
    rcases hor s₀ hs₀ with hpos0 | hneg0
    · refine ⟨1, by simp, fun s hs ↦ ?_⟩
      rw [one_mul]; rcases hor s hs with h | h
      · exact h
      · exact False.elim (hno s₀ hs₀ s hs hpos0 h)
    · refine ⟨-1, by simp, fun s hs ↦ ?_⟩
      rcases hor s hs with h | h
      · exact False.elim (hno s hs s₀ hs₀ h hneg0)
      · linarith

private lemma exp_ode_on_Ioo {z : ℝ → ℝ} {a b k : ℝ} (hab : a < b)
    (hz : ∀ s ∈ Ioo a b, HasDerivAt z (k * z s) s) (hz_pos : ∀ s ∈ Ioo a b, 0 < z s) :
    ∃ m > 0, ∀ s ∈ Ioo a b, z s = m * Real.exp (k * s) := by
  let g : ℝ → ℝ := fun s ↦ z s * Real.exp (-k * s)
  have hg : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := fun s hs ↦
    ((hz s hs).mul (((hasDerivAt_id s).const_mul (-k)).exp)).congr_deriv
      (by dsimp only [id_eq]; ring)
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  refine ⟨g s₀, mul_pos (hz_pos s₀ hs₀) (Real.exp_pos _), fun s hs ↦ ?_⟩
  have heq := eq_of_hasDerivAt_zero_on_Ioo hg hs hs₀; dsimp [g] at heq
  rw [← mul_one (z s), ← Real.exp_zero, ← neg_add_cancel (k * s), Real.exp_add, ← neg_mul,
    ← mul_assoc, heq]

private lemma exists_cos_sin_eq_of_sq_add_sq_eq_one {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = u ∧ Real.sin φ = v := by
  by_cases hu : u = 0
  · subst hu; rcases sq_eq_one_iff.mp (by linarith : v ^ 2 = 1) with rfl | rfl
    · exact ⟨Real.pi / 2, Real.cos_pi_div_two, Real.sin_pi_div_two⟩
    · exact ⟨-(Real.pi / 2), by simp, by simp⟩
  · have hu1 : -1 ≤ u := by nlinarith [sq_nonneg v]
    have hu2 : u ≤ 1 := by nlinarith [sq_nonneg v]
    have hpos : 0 ≤ Real.sin (Real.arccos u) :=
      Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg u, Real.arccos_le_pi u⟩
    have hsq : Real.sin (Real.arccos u) ^ 2 = v ^ 2 := by
      rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]; linarith
    refine ⟨if 0 ≤ v then Real.arccos u else -Real.arccos u,
      by split_ifs <;> simp [Real.cos_arccos hu1 hu2], ?_⟩
    split_ifs with hv
    · exact (sq_eq_sq₀ hpos hv).mp hsq
    · push Not at hv; rw [Real.sin_neg]
      linarith [(sq_eq_sq₀ hpos (by linarith)).mp
        (by linarith : Real.sin (Real.arccos u) ^ 2 = (-v) ^ 2)]

private lemma harmonic_ode_on_Ioo {u v : ℝ → ℝ} {a b c freq : ℝ} (hab : a < b) (hc : 0 < c)
    (hu : ∀ s ∈ Ioo a b, HasDerivAt u (-freq * v s) s)
    (hv : ∀ s ∈ Ioo a b, HasDerivAt v (freq * u s) s)
    (hsq : ∀ s ∈ Ioo a b, u s ^ 2 + v s ^ 2 = c ^ 2) :
    ∃ φ₀ : ℝ, ∀ s ∈ Ioo a b,
      u s = c * Real.cos (φ₀ + freq * s) ∧ v s = c * Real.sin (φ₀ + freq * s) := by
  let p : ℝ → ℝ := fun s ↦ u s * Real.cos (freq * s) + v s * Real.sin (freq * s)
  let q : ℝ → ℝ := fun s ↦ -u s * Real.sin (freq * s) + v s * Real.cos (freq * s)
  have harg : ∀ s, HasDerivAt (fun t : ℝ ↦ freq * t) freq s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul freq
  have hp : ∀ s ∈ Ioo a b, HasDerivAt p 0 s := fun s hs ↦
    (((hu s hs).mul ((Real.hasDerivAt_cos (freq * s)).comp s (harg s))).add
      ((hv s hs).mul ((Real.hasDerivAt_sin (freq * s)).comp s (harg s)))).congr_deriv
      (by dsimp only [Function.comp_apply]; ring)
  have hq : ∀ s ∈ Ioo a b, HasDerivAt q 0 s := fun s hs ↦
    ((((hu s hs).neg).mul ((Real.hasDerivAt_sin (freq * s)).comp s (harg s))).add
      ((hv s hs).mul ((Real.hasDerivAt_cos (freq * s)).comp s (harg s)))).congr_deriv
      (by dsimp only [Function.comp_apply, Pi.neg_apply]; ring)
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hpq_sq : (p s₀ / c) ^ 2 + (q s₀ / c) ^ 2 = 1 := by
    have hid : p s₀ ^ 2 + q s₀ ^ 2 = u s₀ ^ 2 + v s₀ ^ 2 := by
      dsimp [p, q]; linear_combination (u s₀ ^ 2 + v s₀ ^ 2) * Real.cos_sq_add_sin_sq (freq * s₀)
    field_simp [hc.ne']; linarith [hsq s₀ hs₀]
  obtain ⟨φ₀, hcosφ₀, hsinφ₀⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hpq_sq
  have hp₀ : p s₀ = c * Real.cos φ₀ := by rw [hcosφ₀]; field_simp [hc.ne']
  have hq₀ : q s₀ = c * Real.sin φ₀ := by rw [hsinφ₀]; field_simp [hc.ne']
  refine ⟨φ₀, fun s hs ↦ ?_⟩
  have h1 := (eq_of_hasDerivAt_zero_on_Ioo hp hs hs₀).trans hp₀
  have h2 := (eq_of_hasDerivAt_zero_on_Ioo hq hs hs₀).trans hq₀
  dsimp [p, q] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [Real.cos_add]; linear_combination Real.cos (freq * s) * h1 - Real.sin (freq * s) * h2 -
      u s * Real.cos_sq_add_sin_sq (freq * s)
  · rw [Real.sin_add]; linear_combination Real.sin (freq * s) * h1 + Real.cos (freq * s) * h2 -
      v s * Real.cos_sq_add_sin_sq (freq * s)

private lemma cone_curve_param_on_Ioo {γ : ℝ → H3} {a b c α freq : ℝ} (hab : a < b) (hc : 0 < c)
    (hdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s)
    (hxy_c : ∀ s ∈ Ioo a b, coordX (γ s) ^ 2 + coordY (γ s) ^ 2 = c ^ 2 * coordZ (γ s) ^ 2)
    (hdz_ode : ∀ s ∈ Ioo a b, deriv (coordZ ∘ γ) s = α * coordZ (γ s))
    (hrot_ode : ∀ s ∈ Ioo a b,
      -coordY (γ s) * deriv (coordX ∘ γ) s + coordX (γ s) * deriv (coordY ∘ γ) s =
        c ^ 2 * freq * coordZ (γ s) ^ 2) :
    ∃ (m : ℝ) (hm : 0 < m) (φ₀ : ℝ), ∀ s ∈ Ioo a b,
      γ s = mkH3
        (c * (m * Real.exp (α * s)) * Real.cos (φ₀ + freq * s))
        (c * (m * Real.exp (α * s)) * Real.sin (φ₀ + freq * s))
        (m * Real.exp (α * s)) (mul_pos hm (Real.exp_pos _)) := by
  let x : ℝ → ℝ := coordX ∘ γ; let y : ℝ → ℝ := coordY ∘ γ; let z : ℝ → ℝ := coordZ ∘ γ
  have hx_has : ∀ s ∈ Ioo a b, HasDerivAt x (deriv x s) s := fun s hs ↦ by
    have h := hasDerivAt_coordX (hdiff s hs); rwa [h.deriv]
  have hy_has : ∀ s ∈ Ioo a b, HasDerivAt y (deriv y s) s := fun s hs ↦ by
    have h := hasDerivAt_coordY (hdiff s hs); rwa [h.deriv]
  have hz_has : ∀ s ∈ Ioo a b, HasDerivAt z (deriv z s) s := fun s hs ↦ by
    have h := hasDerivAt_coordZ (hdiff s hs); rwa [h.deriv]
  obtain ⟨m, hm, hz_sol⟩ := exp_ode_on_Ioo (z := coordZ ∘ γ) (k := α) hab
    (fun s hs ↦ (hz_has s hs).congr_deriv (hdz_ode s hs)) (fun s _ ↦ coordZ_pos (γ s))
  let u : ℝ → ℝ := fun s ↦ x s / z s; let v : ℝ → ℝ := fun s ↦ y s / z s
  have huv_sq : ∀ s ∈ Ioo a b, u s ^ 2 + v s ^ 2 = c ^ 2 := fun s hs ↦ by
    have hz : coordZ (γ s) ≠ 0 := coordZ_ne_zero (γ s)
    dsimp only [u, v, x, y, z, Function.comp_apply]
    rw [div_pow, div_pow, ← add_div, hxy_c s hs, mul_div_cancel_right₀ _ (pow_ne_zero 2 hz)]
  have hu_has : ∀ s ∈ Ioo a b, HasDerivAt u (-freq * v s) s := fun s hs ↦ by
    have hz : z s ≠ 0 := coordZ_ne_zero (γ s)
    refine ((hx_has s hs).div (hz_has s hs) hz).congr_deriv ?_
    have h1 : x s * deriv x s + y s * deriv y s = c ^ 2 * z s * deriv z s :=
      horth_of_cone hs (hdiff s hs) hxy_c
    have h2 : -y s * deriv x s + x s * deriv y s = c ^ 2 * freq * z s ^ 2 := hrot_ode s hs
    have h3 : x s ^ 2 + y s ^ 2 = c ^ 2 * z s ^ 2 := hxy_c s hs
    have hcomb : (x s ^ 2 + y s ^ 2) * deriv x s =
        c ^ 2 * z s * (x s * deriv z s - freq * y s * z s) := by
      calc (x s ^ 2 + y s ^ 2) * deriv x s
          = x s * (x s * deriv x s + y s * deriv y s) -
              y s * (-y s * deriv x s + x s * deriv y s) := by ring
        _ = x s * (c ^ 2 * z s * deriv z s) - y s * (c ^ 2 * freq * z s ^ 2) := by rw [h1, h2]
        _ = c ^ 2 * z s * (x s * deriv z s - freq * y s * z s) := by ring
    rw [h3] at hcomb
    have hlin : z s * deriv x s = x s * deriv z s - freq * y s * z s :=
      mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hc.ne') hz)
        (by linear_combination hcomb)
    dsimp only [v]; field_simp [hz]; linear_combination hlin
  have hv_has : ∀ s ∈ Ioo a b, HasDerivAt v (freq * u s) s := fun s hs ↦ by
    have hz : z s ≠ 0 := coordZ_ne_zero (γ s)
    refine ((hy_has s hs).div (hz_has s hs) hz).congr_deriv ?_
    have h1 : x s * deriv x s + y s * deriv y s = c ^ 2 * z s * deriv z s :=
      horth_of_cone hs (hdiff s hs) hxy_c
    have h2 : -y s * deriv x s + x s * deriv y s = c ^ 2 * freq * z s ^ 2 := hrot_ode s hs
    have h3 : x s ^ 2 + y s ^ 2 = c ^ 2 * z s ^ 2 := hxy_c s hs
    have hcomb : (x s ^ 2 + y s ^ 2) * deriv y s =
        c ^ 2 * z s * (y s * deriv z s + freq * x s * z s) := by
      calc (x s ^ 2 + y s ^ 2) * deriv y s
          = y s * (x s * deriv x s + y s * deriv y s) +
              x s * (-y s * deriv x s + x s * deriv y s) := by ring
        _ = y s * (c ^ 2 * z s * deriv z s) + x s * (c ^ 2 * freq * z s ^ 2) := by rw [h1, h2]
        _ = c ^ 2 * z s * (y s * deriv z s + freq * x s * z s) := by ring
    rw [h3] at hcomb
    have hlin : z s * deriv y s = y s * deriv z s + freq * x s * z s :=
      mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hc.ne') hz)
        (by linear_combination hcomb)
    dsimp only [u]; field_simp [hz]; linear_combination hlin
  obtain ⟨φ₀, huv_sol⟩ := harmonic_ode_on_Ioo hab hc hu_has hv_has huv_sq
  refine ⟨m, hm, φ₀, fun s hs ↦ ?_⟩
  have hz : z s ≠ 0 := coordZ_ne_zero (γ s)
  have hzs : z s = m * Real.exp (α * s) := hz_sol s hs
  obtain ⟨hu_s, hv_s⟩ := huv_sol s hs; dsimp [u, v] at hu_s hv_s; rw [div_eq_iff hz] at hu_s hv_s
  exact ext_h3 (by rw [coordX_mkH3]; change x s = _; rw [hu_s, hzs]; ring)
    (by rw [coordY_mkH3]; change y s = _; rw [hv_s, hzs]; ring)
    (by rw [coordZ_mkH3]; exact hzs)

private def cylModel (ψ a b d : ℝ) : ModelH3 :=
  mkModel (a * Real.cos ψ - b * Real.sin ψ) (a * Real.sin ψ + b * Real.cos ψ) d

private lemma inner_cylModel (ψ a₁ b₁ d₁ a₂ b₂ d₂ : ℝ) :
    ⟪cylModel ψ a₁ b₁ d₁, cylModel ψ a₂ b₂ d₂⟫ = a₁ * a₂ + b₁ * b₂ + d₁ * d₂ := by
  simp only [cylModel, inner_mkModel]
  linear_combination (a₁ * a₂ + b₁ * b₂) * Real.cos_sq_add_sin_sq ψ

private lemma norm_sq_cylModel (ψ a b d : ℝ) : ‖cylModel ψ a b d‖ ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cylModel]; ring

private lemma smul_cylModel (r ψ a b d : ℝ) :
    r • cylModel ψ a b d = cylModel ψ (r * a) (r * b) (r * d) := by
  apply ext_model <;> simp only [cylModel, WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply,
    smul_eq_mul, fst_mkModel_zero, fst_mkModel_one, snd_mkModel] <;> ring

private lemma add_cylModel (ψ a₁ b₁ d₁ a₂ b₂ d₂ : ℝ) :
    cylModel ψ a₁ b₁ d₁ + cylModel ψ a₂ b₂ d₂ = cylModel ψ (a₁ + a₂) (b₁ + b₂) (d₁ + d₂) := by
  apply ext_model <;> simp only [cylModel, WithLp.add_fst, WithLp.add_snd, PiLp.add_apply,
    fst_mkModel_zero, fst_mkModel_one, snd_mkModel] <;> ring

private lemma sub_cylModel (ψ a₁ b₁ d₁ a₂ b₂ d₂ : ℝ) :
    cylModel ψ a₁ b₁ d₁ - cylModel ψ a₂ b₂ d₂ = cylModel ψ (a₁ - a₂) (b₁ - b₂) (d₁ - d₂) := by
  apply ext_model <;> simp only [cylModel, WithLp.sub_fst, WithLp.sub_snd, PiLp.sub_apply,
    fst_mkModel_zero, fst_mkModel_one, snd_mkModel] <;> ring

@[simp] private lemma snd_cylModel (ψ a b d : ℝ) : (cylModel ψ a b d).snd = d := snd_mkModel _ _ _

private lemma hypCross_cylModel (p : H3) (ψ a₁ b₁ d₁ a₂ b₂ d₂ : ℝ) :
    hypCross p (cylModel ψ a₁ b₁ d₁) (cylModel ψ a₂ b₂ d₂) =
      (coordZ p)⁻¹ • cylModel ψ (b₁ * d₂ - d₁ * b₂) (d₁ * a₂ - a₁ * d₂) (a₁ * b₂ - b₁ * a₂) := by
  rw [hypCross_def]; congr 1
  apply ext_model <;> simp only [cylModel, fst_mkModel_zero, fst_mkModel_one, snd_mkModel]
  · ring
  · ring
  · linear_combination (a₁ * b₂ - b₁ * a₂) * Real.cos_sq_add_sin_sq ψ

private lemma hasDerivAt_exp_cylModel (m α φ₀ freq a b d s : ℝ) :
    HasDerivAt (fun t ↦ (m * Real.exp (α * t)) • cylModel (φ₀ + freq * t) a b d)
      ((m * Real.exp (α * s)) •
        cylModel (φ₀ + freq * s) (α * a - freq * b) (α * b + freq * a) (α * d)) s := by
  have hz : HasDerivAt (fun t ↦ m * Real.exp (α * t)) (α * (m * Real.exp (α * s))) s :=
    ((((hasDerivAt_id s).const_mul α).exp).const_mul m).congr_deriv (by dsimp only [id_eq]; ring)
  have hψ : HasDerivAt (fun t : ℝ ↦ φ₀ + freq * t) freq s := by
    simpa using ((hasDerivAt_id s).const_mul freq).const_add φ₀
  have hc : HasDerivAt (fun t ↦ cylModel (φ₀ + freq * t) a b d)
      (cylModel (φ₀ + freq * s) (-freq * b) (freq * a) 0) s :=
    hasDerivAt_mkModel (((hψ.cos.const_mul a).sub (hψ.sin.const_mul b)).congr_deriv (by ring))
      (((hψ.sin.const_mul a).add (hψ.cos.const_mul b)).congr_deriv (by ring)) (hasDerivAt_const s d)
  refine (hz.smul hc).congr_deriv ?_
  rw [smul_cylModel, smul_cylModel, add_cylModel, smul_cylModel]; congr 1 <;> ring

/-! ### Killing Cylinder `x² + y² - c² z² = 0` -/

/-- Implicit defining function `f(x, y, z) = x² + y² - c² z²` of the Killing cylinder `C_c` in
upper half-space coordinates (`Section 3.1`). -/
def hypKillingCylinderFn (c : ℝ) (x : ModelH3) : ℝ :=
  (x.fst 0) ^ 2 + (x.fst 1) ^ 2 - c ^ 2 * x.snd ^ 2

/-- The Killing cylinder `C_c = {(x, y, z) ∈ ℍ³ : x² + y² = c² z²}` of points at constant
hyperbolic distance from the `z`-axis. -/
def hypKillingCylinder (c : ℝ) : Set H3 := {p | hypKillingCylinderFn c p = 0}

theorem hypKillingCylinderFn_def (c : ℝ) (x : ModelH3) :
    hypKillingCylinderFn c x = (x.fst 0) ^ 2 + (x.fst 1) ^ 2 - c ^ 2 * x.snd ^ 2 := (rfl)

@[simp]
theorem mem_hypKillingCylinder_iff (c : ℝ) (p : H3) :
    p ∈ hypKillingCylinder c ↔ coordX p ^ 2 + coordY p ^ 2 - c ^ 2 * coordZ p ^ 2 = 0 := by
  simp only [hypKillingCylinder, Set.mem_ofPred_eq, hypKillingCylinderFn_def, snd_coe_eq_coordZ,
    coordX_eq_fst_zero, coordY_eq_fst_one]

/-- Euclidean gradient `∇ᵉ(x² + y² - c² z²) = (2x, 2y, -2c² z)` (`Section 3.1`). -/
theorem gradient_hypKillingCylinderFn (c : ℝ) (x : ModelH3) :
    gradient (hypKillingCylinderFn c) x =
      mkModel (2 * x.fst 0) (2 * x.fst 1) (-2 * c ^ 2 * x.snd) := by
  refine gradient_eq_mkModel fun v ↦ ?_
  have hx0 : HasFDerivAt (fun y : ModelH3 ↦ (y.fst 0) ^ 2) ((2 * x.fst 0) • projX) x := by
    simpa [projX, two_mul, mul_assoc] using (projX.hasFDerivAt (x := x)).pow 2
  have hy0 : HasFDerivAt (fun y : ModelH3 ↦ (y.fst 1) ^ 2) ((2 * x.fst 1) • projY) x := by
    simpa [projY, two_mul, mul_assoc] using (projY.hasFDerivAt (x := x)).pow 2
  have hz0 : HasFDerivAt (fun y : ModelH3 ↦ c ^ 2 * y.snd ^ 2)
      ((c ^ 2 * (2 * x.snd)) • projZ) x := by
    simpa [projZ, two_mul, mul_assoc, smul_smul] using
      ((projZ.hasFDerivAt (x := x)).pow 2).const_mul (c ^ 2)
  have hf : HasFDerivAt (hypKillingCylinderFn c)
      ((2 * x.fst 0) • projX + (2 * x.fst 1) • projY - (c ^ 2 * (2 * x.snd)) • projZ) x :=
    (hx0.add hy0).sub hz0
  rw [hf.fderiv]
  simp [projX, projY, projZ]
  ring

/-! ### Subsection 3.1: Helices for `V = x ∂_x + y ∂_y + z ∂_z` (`Theorem \ref{t31}`) -/

/-- Explicit parametrization (`\eqref{h0}`) of a helix in `ℍ³` with axis
`V = x ∂_x + y ∂_y + z ∂_z` making angle `θ` with `V`. -/
def hypRotHelix (m c θ s : ℝ) (hm : 0 < m) (_hc : 0 < c) : H3 :=
  let z := m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)
  mkH3 (c * z * Real.cos (s * Real.sin θ / c)) (c * z * Real.sin (s * Real.sin θ / c)) z
    (mul_pos hm (Real.exp_pos _))

/-- Phase-shifted and signed parametrization (`σ ∈ {-1, 1}`) of helices with axis `V`. -/
def hypRotHelixGeneral (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (_hc : 0 < c) : H3 :=
  let z := m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)
  mkH3 (c * z * Real.cos (φ₀ + σ * (s * Real.sin θ / c)))
    (c * z * Real.sin (φ₀ + σ * (s * Real.sin θ / c))) z
    (mul_pos hm (Real.exp_pos _))

theorem hypRotHelix_eq_general (m c θ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    hypRotHelix m c θ s hm hc = hypRotHelixGeneral m c θ 0 1 s hm hc := by
  simp [hypRotHelix, hypRotHelixGeneral]

@[simp]
theorem coordX_hypRotHelixGeneral (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    coordX (hypRotHelixGeneral m c θ φ₀ σ s hm hc) =
      c * (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) *
        Real.cos (φ₀ + σ * (s * Real.sin θ / c)) :=
  coordX_mkH3 _ _ _ _

@[simp]
theorem coordY_hypRotHelixGeneral (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    coordY (hypRotHelixGeneral m c θ φ₀ σ s hm hc) =
      c * (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) *
        Real.sin (φ₀ + σ * (s * Real.sin θ / c)) :=
  coordY_mkH3 _ _ _ _

@[simp]
theorem coordZ_hypRotHelixGeneral (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    coordZ (hypRotHelixGeneral m c θ φ₀ σ s hm hc) =
      m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s) :=
  coordZ_mkH3 _ _ _ _

@[simp]
theorem coordX_hypRotHelix (m c θ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    coordX (hypRotHelix m c θ s hm hc) =
      c * (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) *
        Real.cos (s * Real.sin θ / c) :=
  coordX_mkH3 _ _ _ _

@[simp]
theorem coordY_hypRotHelix (m c θ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    coordY (hypRotHelix m c θ s hm hc) =
      c * (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) *
        Real.sin (s * Real.sin θ / c) :=
  coordY_mkH3 _ _ _ _

@[simp]
theorem coordZ_hypRotHelix (m c θ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    coordZ (hypRotHelix m c θ s hm hc) =
      m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s) :=
  coordZ_mkH3 _ _ _ _

private lemma coe_hypRotHelixGeneral_eq_cylModel (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    (hypRotHelixGeneral m c θ φ₀ σ s hm hc : ModelH3) =
      (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) •
        cylModel (φ₀ + σ * (Real.sin θ / c) * s) c 0 1 := by
  have hang : φ₀ + σ * (s * Real.sin θ / c) = φ₀ + σ * (Real.sin θ / c) * s := by ring
  rw [hypRotHelixGeneral, coe_mkH3, hang]
  apply ext_model <;>
    simp only [cylModel, WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, smul_eq_mul,
      fst_mkModel_zero, fst_mkModel_one, snd_mkModel] <;> ring

/-- Smoothness (`C^n`) of `hypRotHelixGeneral` in `H3`. -/
theorem contMDiff_hypRotHelixGeneral {n : WithTop ℕ∞} (m c θ φ₀ σ : ℝ) (hm : 0 < m) (hc : 0 < c) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) n (fun s ↦ hypRotHelixGeneral m c θ φ₀ σ s hm hc) := by
  refine TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.mp (contMDiff_iff_contDiff.mpr ?_)
  have heq : TauCeti.UpperHalfSpace.coe ∘ (fun s ↦ hypRotHelixGeneral m c θ φ₀ σ s hm hc) =
      fun s ↦ mkModel
        (c * (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) *
          Real.cos (φ₀ + σ * (s * Real.sin θ / c)))
        (c * (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) *
          Real.sin (φ₀ + σ * (s * Real.sin θ / c)))
        (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) := funext fun s ↦ coe_mkH3 _ _ _ _
  rw [heq]
  have hz : ContDiff ℝ n (fun s ↦ m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hφ : ContDiff ℝ n (fun s ↦ φ₀ + σ * (s * Real.sin θ / c)) :=
    contDiff_const.add (contDiff_const.mul ((contDiff_id.mul contDiff_const).div_const c))
  exact contDiff_mkModel ((contDiff_const.mul hz).mul (Real.contDiff_cos.comp hφ))
    ((contDiff_const.mul hz).mul (Real.contDiff_sin.comp hφ)) hz

private lemma contDiffOn_hypRotHelixGeneral (m c θ φ₀ σ : ℝ) (hm : 0 < m) (hc : 0 < c)
    (I : Set ℝ) :
    ContDiffOn ℝ 2
      (TauCeti.UpperHalfSpace.coe ∘ (fun s ↦ hypRotHelixGeneral m c θ φ₀ σ s hm hc)) I :=
  (contMDiff_iff_contDiff.mp (TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.mpr
    (contMDiff_hypRotHelixGeneral (n := 2) m c θ φ₀ σ hm hc))).contDiffOn

private lemma deriv_hypRotHelixGeneral (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    deriv (TauCeti.UpperHalfSpace.coe ∘ (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s =
      (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) •
        cylModel (φ₀ + σ * (Real.sin θ / c) * s)
          (c * (Real.cos θ / Real.sqrt (1 + c ^ 2)))
          (c * (σ * (Real.sin θ / c)))
          (Real.cos θ / Real.sqrt (1 + c ^ 2)) := by
  have heq : TauCeti.UpperHalfSpace.coe ∘ (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc) =
      fun t ↦ (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * t)) •
        cylModel (φ₀ + σ * (Real.sin θ / c) * t) c 0 1 :=
    funext (coe_hypRotHelixGeneral_eq_cylModel m c θ φ₀ σ · hm hc)
  rw [heq, (hasDerivAt_exp_cylModel m (Real.cos θ / Real.sqrt (1 + c ^ 2))
    φ₀ (σ * (Real.sin θ / c)) c 0 1 s).deriv]
  congr 2 <;> ring

/-- Every `hypRotHelixGeneral` (`σ ∈ {-1, 1}`) is parametrized by hyperbolic arc-length. -/
theorem hypNorm_deriv_hypRotHelixGeneral (m c θ φ₀ : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypNorm (hypRotHelixGeneral m c θ φ₀ σ s hm hc)
      (deriv (TauCeti.UpperHalfSpace.coe ∘
        (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s) = 1 := by
  have h1c : (Real.sqrt (1 + c ^ 2)) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have hsq : hypNorm (hypRotHelixGeneral m c θ φ₀ σ s hm hc)
      (deriv (TauCeti.UpperHalfSpace.coe ∘ (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s) ^ 2 =
      1 := by
    rw [hypNorm_def, div_pow, deriv_hypRotHelixGeneral, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, norm_sq_cylModel, coordZ_hypRotHelixGeneral]
    set z := m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)
    have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
    have hnum : (c * (Real.cos θ / Real.sqrt (1 + c ^ 2))) ^ 2 +
        (c * (σ * (Real.sin θ / c))) ^ 2 + (Real.cos θ / Real.sqrt (1 + c ^ 2)) ^ 2 = 1 := by
      field_simp [hc.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 + c ^ 2)).ne']
      rw [hσ2, h1c, hcos2]; ring
    rw [hnum, mul_one, div_self (pow_ne_zero 2 hz)]
  nlinarith [hypNorm_nonneg (hypRotHelixGeneral m c θ φ₀ σ s hm hc)
    (deriv (TauCeti.UpperHalfSpace.coe ∘ (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s)]

private lemma hypNorm_deriv_congr {γ γ₀ : ℝ → H3} (h : ∀ t, γ t = γ₀ t) (s : ℝ) :
    hypNorm (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) =
      hypNorm (γ₀ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ₀) s) := by rw [funext h]

private lemma isHypGeneralHelixOn_congr {γ γ₀ : ℝ → H3} {X : H3 → ModelH3} {I : Set ℝ} {θ : ℝ}
    (h : ∀ t, γ t = γ₀ t) : IsHypGeneralHelixOn γ X I θ ↔ IsHypGeneralHelixOn γ₀ X I θ := by
  rw [funext h]

private lemma hypCurvature_congr {γ γ₀ : ℝ → H3} (h : ∀ t, γ t = γ₀ t) (s : ℝ) :
    hypCurvature γ s = hypCurvature γ₀ s := by rw [funext h]

private lemma hypTorsion_congr {γ γ₀ : ℝ → H3} (h : ∀ t, γ t = γ₀ t) (s : ℝ) :
    hypTorsion γ s = hypTorsion γ₀ s := by rw [funext h]

private lemma isGeodesic_congr {γ γ₀ : ℝ → H3} {f : ModelH3 → ℝ} {I : Set ℝ}
    (h : ∀ t, γ t = γ₀ t) :
    IsGeodesicInImplicitSurfaceOn γ f I ↔ IsGeodesicInImplicitSurfaceOn γ₀ f I := by rw [funext h]

/-- Every `hypRotHelix` (`\eqref{h0}`) is parametrized by hyperbolic arc-length. -/
theorem hypNorm_deriv_hypRotHelix (m c θ : ℝ) (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypNorm (hypRotHelix m c θ s hm hc)
      (deriv (TauCeti.UpperHalfSpace.coe ∘ (fun t ↦ hypRotHelix m c θ t hm hc)) s) = 1 :=
  (hypNorm_deriv_congr (hypRotHelix_eq_general m c θ · hm hc) s).trans
    (hypNorm_deriv_hypRotHelixGeneral m c θ 0 (by simp) hm hc s)

/-- The dilation Killing field `V` has constant hyperbolic length `√(1 + c²)` along
`hypRotHelixGeneral`. -/
theorem hypNorm_hypFieldVModel_hypRotHelixGeneral (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    hypNorm (hypRotHelixGeneral m c θ φ₀ σ s hm hc)
      (hypFieldVModel (hypRotHelixGeneral m c θ φ₀ σ s hm hc)) = Real.sqrt (1 + c ^ 2) := by
  refine (sq_eq_sq₀ (hypNorm_nonneg _ _) (Real.sqrt_nonneg _)).mp ?_
  rw [← hypInner_self, hypInner_hypFieldVModel_self, Real.sq_sqrt (by positivity),
    hypRotHelixGeneral, coordX_mkH3, coordY_mkH3, coordZ_mkH3]
  set z := m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)
  have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
  field_simp [hz]
  linear_combination c ^ 2 * Real.cos_sq_add_sin_sq ((c * φ₀ + σ * s * Real.sin θ) / c)

/-- `hypRotHelixGeneral` is a general helix on `I` with axis `V` and angle `θ`. -/
theorem isHypGeneralHelixOn_hypRotHelixGeneral (m c θ φ₀ : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hm : 0 < m) (hc : 0 < c) (I : Set ℝ) :
    IsHypGeneralHelixOn (fun s ↦ hypRotHelixGeneral m c θ φ₀ σ s hm hc) hypFieldVModel I θ := by
  rw [isHypGeneralHelixOn_iff]
  refine ⟨contDiffOn_hypRotHelixGeneral m c θ φ₀ σ hm hc I,
    fun s _ ↦ hypNorm_deriv_hypRotHelixGeneral m c θ φ₀ hσ hm hc s,
    ⟨Real.sqrt (1 + c ^ 2), Real.sqrt_nonneg _,
      fun s _ ↦ hypNorm_hypFieldVModel_hypRotHelixGeneral m c θ φ₀ σ s hm hc⟩,
    fun s _ ↦ ?_⟩
  rw [hypNorm_hypFieldVModel_hypRotHelixGeneral, hypInner_def, hypFieldVModel_def,
    coe_hypRotHelixGeneral_eq_cylModel, deriv_hypRotHelixGeneral, real_inner_smul_left,
    real_inner_smul_right, inner_cylModel, coordZ_hypRotHelixGeneral]
  set z := m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)
  have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
  have h1c : (Real.sqrt (1 + c ^ 2)) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hs1c : Real.sqrt (1 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hz, hs1c]; rw [h1c]; ring

/-- `hypRotHelix` (`\eqref{h0}`) is a general helix on `Set.univ` with axis `V` and angle `θ`. -/
theorem isHypGeneralHelixOn_hypRotHelix (m c θ : ℝ) (hm : 0 < m) (hc : 0 < c) :
    IsHypGeneralHelixOn (fun s ↦ hypRotHelix m c θ s hm hc) hypFieldVModel Set.univ θ :=
  (isHypGeneralHelixOn_congr (hypRotHelix_eq_general m c θ · hm hc)).mpr
    (isHypGeneralHelixOn_hypRotHelixGeneral m c θ 0 (by simp) hm hc Set.univ)

private lemma e3Model_eq_cylModel (ψ : ℝ) : e3Model = cylModel ψ 0 0 1 := by
  apply ext_model <;> simp [cylModel]

private lemma differentiableAt_hypRotHelixGeneral
    (m c θ φ₀ σ : ℝ) (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    DifferentiableAt ℝ
      (TauCeti.UpperHalfSpace.coe ∘ (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s :=
  ((contMDiff_iff_contDiff.mp (TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.mpr
    (contMDiff_hypRotHelixGeneral (n := 2) m c θ φ₀ σ hm hc))).differentiable (by norm_num)) s

private lemma hypAccel_hypRotHelixGeneral (m c θ φ₀ : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypAccel (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc) s =
      ((m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) *
          ((c ^ 2 + Real.sin θ ^ 2) / (1 + c ^ 2))) •
        cylModel (φ₀ + σ * (Real.sin θ / c) * s) (-(1 / c)) 0 1 := by
  have hdT : deriv (deriv (TauCeti.UpperHalfSpace.coe ∘
      (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc))) s =
      (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) •
        cylModel (φ₀ + σ * (Real.sin θ / c) * s)
          (Real.cos θ / Real.sqrt (1 + c ^ 2) * (c * (Real.cos θ / Real.sqrt (1 + c ^ 2))) -
            σ * (Real.sin θ / c) * (c * (σ * (Real.sin θ / c))))
          (Real.cos θ / Real.sqrt (1 + c ^ 2) * (c * (σ * (Real.sin θ / c))) +
            σ * (Real.sin θ / c) * (c * (Real.cos θ / Real.sqrt (1 + c ^ 2))))
          (Real.cos θ / Real.sqrt (1 + c ^ 2) * (Real.cos θ / Real.sqrt (1 + c ^ 2))) := by
    rw [funext (deriv_hypRotHelixGeneral m c θ φ₀ σ · hm hc)]
    exact (hasDerivAt_exp_cylModel m (Real.cos θ / Real.sqrt (1 + c ^ 2))
      φ₀ (σ * (Real.sin θ / c)) _ _ _ s).deriv
  have hz' : deriv (coordZ ∘ (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s =
      (deriv (TauCeti.UpperHalfSpace.coe ∘
        (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s).snd :=
    (hasDerivAt_coordZ (differentiableAt_hypRotHelixGeneral m c θ φ₀ σ hm hc s)).deriv
  have hpos1c : (0 : ℝ) < 1 + c ^ 2 := by positivity
  have h1c : (Real.sqrt (1 + c ^ 2)) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt hpos1c.le
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have hcsin : c * (σ * (Real.sin θ / c)) = σ * Real.sin θ := by field_simp [hc.ne']
  rw [hypAccel_def, hypCovDerivAlong_def, hz', hdT, deriv_hypRotHelixGeneral,
    real_inner_smul_left, real_inner_smul_right, inner_cylModel, coordZ_hypRotHelixGeneral, hcsin,
    e3Model_eq_cylModel (φ₀ + σ * (Real.sin θ / c) * s)]
  simp only [smul_cylModel, sub_cylModel, add_cylModel, snd_cylModel]
  set z := m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)
  have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
  congr 1 <;>
    field_simp [hz, hc.ne', hpos1c.ne', (Real.sqrt_pos.mpr hpos1c).ne'] <;>
    rw [hσ2, h1c, hcos2] <;> ring

/-- Hyperbolic curvature `κ = (c² + sin² θ) / (c √(1 + c²))` (`\eqref{h01}`) of
`hypRotHelixGeneral`. -/
theorem hypCurvature_hypRotHelixGeneral (m c θ φ₀ : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypCurvature (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc) s =
      (c ^ 2 + Real.sin θ ^ 2) / (c * Real.sqrt (1 + c ^ 2)) := by
  have hpos1c : (0 : ℝ) < 1 + c ^ 2 := by positivity
  have h1c : (Real.sqrt (1 + c ^ 2)) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt hpos1c.le
  have hsq : hypCurvature (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc) s ^ 2 =
      ((c ^ 2 + Real.sin θ ^ 2) / (c * Real.sqrt (1 + c ^ 2))) ^ 2 := by
    rw [hypCurvature_def, hypNorm_def, div_pow, hypAccel_hypRotHelixGeneral m c θ φ₀ hσ hm hc,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_cylModel, coordZ_hypRotHelixGeneral]
    set z := m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)
    have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
    field_simp [hz, hc.ne', hpos1c.ne', (Real.sqrt_pos.mpr hpos1c).ne']; rw [h1c]; ring
  exact (sq_eq_sq₀ (hypCurvature_nonneg _ _) (by positivity)).mp hsq

/-- Hyperbolic curvature `κ = (c² + sin² θ) / (c √(1 + c²))` (`\eqref{h01}`) of `hypRotHelix`. -/
theorem hypCurvature_hypRotHelix (m c θ : ℝ) (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypCurvature (fun t ↦ hypRotHelix m c θ t hm hc) s =
      (c ^ 2 + Real.sin θ ^ 2) / (c * Real.sqrt (1 + c ^ 2)) :=
  (hypCurvature_congr (hypRotHelix_eq_general m c θ · hm hc) s).trans
    (hypCurvature_hypRotHelixGeneral m c θ 0 (by simp) hm hc s)

private lemma hypNormal_hypRotHelixGeneral (m c θ φ₀ : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypNormal (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc) s =
      ((m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) / Real.sqrt (1 + c ^ 2)) •
        cylModel (φ₀ + σ * (Real.sin θ / c) * s) (-1) 0 c := by
  have hpos1c : (0 : ℝ) < 1 + c ^ 2 := by positivity
  have hnum : c ^ 2 + Real.sin θ ^ 2 ≠ 0 := (by positivity : 0 < c ^ 2 + Real.sin θ ^ 2).ne'
  rw [hypNormal_def, hypCurvature_hypRotHelixGeneral m c θ φ₀ hσ hm hc,
    hypAccel_hypRotHelixGeneral m c θ φ₀ hσ hm hc, smul_smul, smul_cylModel, smul_cylModel]
  congr 1 <;> simp only [inv_div] <;>
    field_simp [hc.ne', hnum, hpos1c.ne', (Real.sqrt_pos.mpr hpos1c).ne'] <;>
    rw [Real.sq_sqrt hpos1c.le]; ring

private lemma hypBinormal_hypRotHelixGeneral (m c θ φ₀ : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypBinormal (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc) s =
      (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) •
        cylModel (φ₀ + σ * (Real.sin θ / c) * s)
          (σ * c * Real.sin θ / Real.sqrt (1 + c ^ 2))
          (-Real.cos θ)
          (σ * Real.sin θ / Real.sqrt (1 + c ^ 2)) := by
  have hpos1c : (0 : ℝ) < 1 + c ^ 2 := by positivity
  have h1c : (Real.sqrt (1 + c ^ 2)) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt hpos1c.le
  have hs1c : Real.sqrt (1 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos1c).ne'
  rw [hypBinormal_def, deriv_hypRotHelixGeneral, hypNormal_hypRotHelixGeneral m c θ φ₀ hσ hm hc,
    hypCross_smul_left, hypCross_smul_right, hypCross_cylModel, coordZ_hypRotHelixGeneral,
    smul_smul, smul_smul, smul_cylModel, smul_cylModel]
  set z := m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)
  have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
  congr 1 <;> field_simp [hz, hc.ne', hs1c] <;> (try rw [h1c]) <;> ring

/-- Hyperbolic torsion `τ = σ sin θ cos θ / (c √(1 + c²))` of
`hypRotHelixGeneral` (`σ ∈ {-1, 1}`). -/
theorem hypTorsion_hypRotHelixGeneral (m c θ φ₀ : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypTorsion (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc) s =
      σ * (Real.sin θ * Real.cos θ / (c * Real.sqrt (1 + c ^ 2))) := by
  have hpos1c : (0 : ℝ) < 1 + c ^ 2 := by positivity
  have h1c : (Real.sqrt (1 + c ^ 2)) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt hpos1c.le
  have h1c3 : Real.sqrt (1 + c ^ 2) ^ 3 = (1 + c ^ 2) * Real.sqrt (1 + c ^ 2) := by
    rw [pow_succ, h1c]
  have hs1c : Real.sqrt (1 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos1c).ne'
  have hN : hypNormal (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc) =
      fun t ↦ (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * t)) •
        cylModel (φ₀ + σ * (Real.sin θ / c) * t)
          (-(1 / Real.sqrt (1 + c ^ 2))) 0 (c / Real.sqrt (1 + c ^ 2)) := by
    ext t; rw [hypNormal_hypRotHelixGeneral m c θ φ₀ hσ hm hc t, smul_cylModel, smul_cylModel]
    congr 1 <;> ring
  have hdN : deriv (hypNormal (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s =
      (m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)) •
        cylModel (φ₀ + σ * (Real.sin θ / c) * s)
          (Real.cos θ / Real.sqrt (1 + c ^ 2) * (-(1 / Real.sqrt (1 + c ^ 2))))
          (σ * (Real.sin θ / c) * (-(1 / Real.sqrt (1 + c ^ 2))))
          (Real.cos θ / Real.sqrt (1 + c ^ 2) * (c / Real.sqrt (1 + c ^ 2))) := by
    rw [hN]
    exact (hasDerivAt_exp_cylModel m (Real.cos θ / Real.sqrt (1 + c ^ 2))
      φ₀ (σ * (Real.sin θ / c)) _ _ _ s).deriv.trans (by congr 2 <;> ring)
  have hz' : deriv (coordZ ∘ (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s =
      (deriv (TauCeti.UpperHalfSpace.coe ∘
        (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s).snd :=
    (hasDerivAt_coordZ (differentiableAt_hypRotHelixGeneral m c θ φ₀ σ hm hc s)).deriv
  have hcsin : c * (σ * (Real.sin θ / c)) = σ * Real.sin θ := by field_simp [hc.ne']
  set z := m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)
  have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
  suffices hcov : hypCovDerivAlong (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)
      (hypNormal (fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc)) s =
      z • cylModel (φ₀ + σ * (Real.sin θ / c) * s)
        (-c ^ 2 * Real.cos θ / (1 + c ^ 2))
        (-σ * Real.sin θ * Real.sqrt (1 + c ^ 2) / c)
        (-c * Real.cos θ / (1 + c ^ 2)) by
    rw [hypTorsion_def, hcov, hypBinormal_hypRotHelixGeneral m c θ φ₀ hσ hm hc,
      hypInner_def, real_inner_smul_left, real_inner_smul_right, inner_cylModel,
      coordZ_hypRotHelixGeneral]
    dsimp only [z]; field_simp [hz, hc.ne', hs1c]; simp only [h1c]; ring
  rw [hypCovDerivAlong_def, hz', hdN, hypNormal_hypRotHelixGeneral m c θ φ₀ hσ hm hc,
    deriv_hypRotHelixGeneral, real_inner_smul_left, real_inner_smul_right,
    inner_cylModel, coordZ_hypRotHelixGeneral, hcsin,
    e3Model_eq_cylModel (φ₀ + σ * (Real.sin θ / c) * s)]
  simp only [smul_cylModel, sub_cylModel, add_cylModel, snd_cylModel]
  dsimp only [z]
  congr 1 <;> field_simp [hz, hc.ne', hs1c] <;> simp only [h1c, h1c3] <;> ring

/-- Hyperbolic torsion `τ = sin θ cos θ / (c √(1 + c²))` (`\eqref{h01}`) of `hypRotHelix`. -/
theorem hypTorsion_hypRotHelix (m c θ : ℝ) (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypTorsion (fun t ↦ hypRotHelix m c θ t hm hc) s =
      Real.sin θ * Real.cos θ / (c * Real.sqrt (1 + c ^ 2)) := by
  rw [hypTorsion_congr (hypRotHelix_eq_general m c θ · hm hc) s,
    hypTorsion_hypRotHelixGeneral m c θ 0 (by simp) hm hc s, one_mul]

/-- Axis decomposition (`Section 3.1`, line 269) for `hypRotHelixGeneral`:
`V(s) / |V(s)| = cos θ T(s) + σ sin θ B(s)`. -/
theorem hypRotHelixGeneral_axis_decomp (m c θ φ₀ : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    let γ : ℝ → H3 := fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc
    (Real.sqrt (1 + c ^ 2))⁻¹ • hypFieldVModel (γ s) =
      Real.cos θ • deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s +
        (σ * Real.sin θ) • hypBinormal γ s := by
  dsimp only
  have hs1c : Real.sqrt (1 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [hypFieldVModel_def, coe_hypRotHelixGeneral_eq_cylModel, deriv_hypRotHelixGeneral,
    hypBinormal_hypRotHelixGeneral m c θ φ₀ hσ hm hc, smul_smul]
  simp only [smul_cylModel, add_cylModel]
  congr 1
  · field_simp [hc.ne', hs1c]; simp only [hσ2, hcos2]; ring
  · field_simp [hc.ne', hs1c]; ring
  · field_simp [hc.ne', hs1c]; simp only [hσ2, hcos2]; ring

/-- Axis decomposition (`Section 3.1`, line 269) for `hypRotHelix`:
`V(s) / |V(s)| = cos θ T(s) + sin θ B(s)`. -/
theorem hypRotHelix_axis_decomp (m c θ : ℝ) (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    let γ : ℝ → H3 := fun t ↦ hypRotHelix m c θ t hm hc
    (Real.sqrt (1 + c ^ 2))⁻¹ • hypFieldVModel (γ s) =
      Real.cos θ • deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s + Real.sin θ • hypBinormal γ s := by
  dsimp only
  have heq : (fun t ↦ hypRotHelix m c θ t hm hc) = (fun t ↦ hypRotHelixGeneral m c θ 0 1 t hm hc) :=
    funext (hypRotHelix_eq_general m c θ · hm hc)
  have h0 := hypRotHelix_eq_general m c θ s hm hc
  rw [heq, h0, hypRotHelixGeneral_axis_decomp (σ := 1) m c θ 0 (by simp) hm hc s, one_mul]

/-- Every `hypRotHelixGeneral` lies on the Killing cylinder `C_c` (`x² + y² = c² z²`). -/
theorem hypRotHelixGeneral_mem_killingCylinder (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    hypRotHelixGeneral m c θ φ₀ σ s hm hc ∈ hypKillingCylinder c := by
  simp only [mem_hypKillingCylinder_iff, hypRotHelixGeneral, coordX_mkH3, coordY_mkH3, coordZ_mkH3]
  set z := m * Real.exp (Real.cos θ / Real.sqrt (1 + c ^ 2) * s)
  linear_combination c ^ 2 * z ^ 2 * Real.cos_sq_add_sin_sq (φ₀ + σ * (s * Real.sin θ / c))

/-- Every `hypRotHelixGeneral` (`σ ∈ {-1, 1}`) is a geodesic in the Killing cylinder `C_c`. -/
theorem isGeodesicInImplicitSurfaceOn_hypRotHelixGeneral (m c θ φ₀ : ℝ)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hm : 0 < m) (hc : 0 < c) (I : Set ℝ) :
    IsGeodesicInImplicitSurfaceOn (fun s ↦ hypRotHelixGeneral m c θ φ₀ σ s hm hc)
      (hypKillingCylinderFn c) I := by
  rw [isGeodesicInImplicitSurfaceOn_iff]
  refine ⟨contDiffOn_hypRotHelixGeneral m c θ φ₀ σ hm hc I,
    fun s _ ↦ hypRotHelixGeneral_mem_killingCylinder m c θ φ₀ σ s hm hc, fun s _ ↦ ?_⟩
  refine ⟨-(c ^ 2 + Real.sin θ ^ 2) / (2 * c ^ 2 * (1 + c ^ 2)), ?_⟩
  rw [hypAccel_hypRotHelixGeneral m c θ φ₀ hσ hm hc, gradient_hypKillingCylinderFn,
    coe_hypRotHelixGeneral_eq_cylModel]
  apply ext_model <;>
    simp only [cylModel, WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, smul_eq_mul,
      fst_mkModel_zero, fst_mkModel_one, snd_mkModel] <;>
    field_simp [hc.ne'] <;> ring

/-- Every `hypRotHelix` (`\eqref{h0}`) is a geodesic in the Killing cylinder `C_c`. -/
theorem isGeodesicInImplicitSurfaceOn_hypRotHelix (m c θ : ℝ) (hm : 0 < m) (hc : 0 < c) :
    IsGeodesicInImplicitSurfaceOn (fun s ↦ hypRotHelix m c θ s hm hc)
      (hypKillingCylinderFn c) Set.univ :=
  (isGeodesic_congr (hypRotHelix_eq_general m c θ · hm hc)).mpr
    (isGeodesicInImplicitSurfaceOn_hypRotHelixGeneral m c θ 0 (by simp) hm hc Set.univ)

/-- **Theorem `\ref{t31}` (Forward classification)**: a `C²` general helix `γ` on `(a, b)` (`a < b`)
with axis `V = x ∂_x + y ∂_y + z ∂_z` and angle `θ` either lies on the `z`-axis `{x = 0, y = 0}`
(with `sin θ = 0` and `γ(s) = (0, 0, m e^{s cos θ})`) or agrees on `(a, b)` with
`hypRotHelixGeneral m c θ φ₀ σ` for some `m > 0`, `c > 0`, `φ₀ : ℝ`, and `σ ∈ {-1, 1}`. -/
theorem theorem_t31_classification {γ : ℝ → H3} {a b θ : ℝ} (hab : a < b)
    (hhel : IsHypGeneralHelixOn γ hypFieldVModel (Ioo a b) θ) :
    ((∀ s ∈ Ioo a b, coordX (γ s) = 0 ∧ coordY (γ s) = 0) ∧ Real.sin θ = 0 ∧
        ∃ (m : ℝ) (hm : 0 < m), ∀ s ∈ Ioo a b,
          γ s = mkH3 0 0 (m * Real.exp (Real.cos θ * s)) (mul_pos hm (Real.exp_pos _))) ∨
      ∃ (m c φ₀ σ : ℝ) (hm : 0 < m) (hc : 0 < c), σ ∈ ({-1, 1} : Set ℝ) ∧
        ∀ s ∈ Ioo a b, γ s = hypRotHelixGeneral m c θ φ₀ σ s hm hc := by
  rw [isHypGeneralHelixOn_iff] at hhel
  rcases hhel with ⟨hcd, hspd, ⟨r, _, hr_norm⟩, hang⟩
  let x : ℝ → ℝ := coordX ∘ γ; let y : ℝ → ℝ := coordY ∘ γ; let z : ℝ → ℝ := coordZ ∘ γ
  have hdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s := fun s hs ↦
    (hcd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
  have hz_has : ∀ s ∈ Ioo a b, HasDerivAt z (deriv z s) s := fun s hs ↦ by
    have h := hasDerivAt_coordZ (hdiff s hs); rwa [h.deriv]
  have hxyz_sq : ∀ s ∈ Ioo a b, x s ^ 2 + y s ^ 2 = (r ^ 2 - 1) * z s ^ 2 := fun s hs ↦ by
    have h1 : hypInner (γ s) (hypFieldVModel (γ s)) (hypFieldVModel (γ s)) = r ^ 2 := by
      rw [hypInner_self, hr_norm s hs]
    rw [hypInner_hypFieldVModel_self] at h1
    have hz : coordZ (γ s) ≠ 0 := coordZ_ne_zero (γ s)
    dsimp only [x, y, z, Function.comp_apply] at h1 ⊢
    field_simp [hz] at h1; ring_nf at h1 ⊢; linarith
  have hr_ge : 1 ≤ r := by
    let s₀ : ℝ := (a + b) / 2
    have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have hz2 : 0 < z s₀ ^ 2 := sq_pos_of_ne_zero (coordZ_ne_zero (γ s₀))
    have hnonneg : 0 ≤ (r ^ 2 - 1) * z s₀ ^ 2 := by rw [← hxyz_sq s₀ hs₀]; positivity
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    nlinarith
  rcases eq_or_lt_of_le hr_ge with rfl | hr_gt
  · left
    have hxy0 : ∀ s ∈ Ioo a b, coordX (γ s) = 0 ∧ coordY (γ s) = 0 := fun s hs ↦ by
      have h0 := hxyz_sq s hs; dsimp only [x, y, Function.comp_apply] at h0; norm_num at h0
      exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (coordX (γ s)), sq_nonneg (coordY (γ s))]),
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (coordX (γ s)), sq_nonneg (coordY (γ s))])⟩
    have hdx0 : ∀ s ∈ Ioo a b, deriv x s = 0 := fun s hs ↦
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ (hxy0 t ht).1)).deriv
    have hdy0 : ∀ s ∈ Ioo a b, deriv y s = 0 := fun s hs ↦
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ (hxy0 t ht).2)).deriv
    have hdz_eq : ∀ s ∈ Ioo a b, deriv z s = Real.cos θ * z s := fun s hs ↦ by
      have ha := hang s hs
      rw [hr_norm s hs, one_mul, hypInner_hypFieldVModel, deriv_coe_eq_mkModel (hdiff s hs),
        fst_mkModel_zero, fst_mkModel_one, snd_mkModel, (hxy0 s hs).1, (hxy0 s hs).2] at ha
      ring_nf at ha; have hz : coordZ (γ s) ≠ 0 := coordZ_ne_zero (γ s); field_simp [hz] at ha
      dsimp only [z, Function.comp_apply]; linarith
    have hsin0 : Real.sin θ = 0 := by
      let s₀ : ℝ := (a + b) / 2
      have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
      have hspd0 := speed_sq_of_hypNorm_one (hdiff s₀ hs₀) (hspd s₀ hs₀)
      change deriv x s₀ ^ 2 + deriv y s₀ ^ 2 + deriv z s₀ ^ 2 = z s₀ ^ 2 at hspd0
      rw [hdx0 s₀ hs₀, hdy0 s₀ hs₀, hdz_eq s₀ hs₀] at hspd0; norm_num at hspd0
      have hz : z s₀ ≠ 0 := coordZ_ne_zero (γ s₀); field_simp [hz] at hspd0
      exact sq_eq_zero_iff.mp (by linarith [Real.sin_sq_add_cos_sq θ])
    have hz_ode : ∀ s ∈ Ioo a b, HasDerivAt (coordZ ∘ γ) (Real.cos θ * (coordZ ∘ γ) s) s :=
      fun s hs ↦ by
        have h := hz_has s hs; rw [hdz_eq s hs] at h; exact h
    obtain ⟨m, hm, hz_sol⟩ := exp_ode_on_Ioo (z := coordZ ∘ γ) hab hz_ode
      (fun s _ ↦ coordZ_pos (γ s))
    exact ⟨hxy0, hsin0, m, hm, fun s hs ↦
      ext_h3 (by simp [(hxy0 s hs).1]) (by simp [(hxy0 s hs).2])
        (by rw [coordZ_mkH3]; exact hz_sol s hs)⟩
  · right
    let c : ℝ := Real.sqrt (r ^ 2 - 1)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
    have hc2 : c ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have h1c2 : 1 + c ^ 2 = r ^ 2 := by linarith
    have hsqrt1c2 : Real.sqrt (1 + c ^ 2) = r := by rw [h1c2, Real.sqrt_sq (by linarith)]
    have hxy_c : ∀ s ∈ Ioo a b, coordX (γ s) ^ 2 + coordY (γ s) ^ 2 = c ^ 2 * coordZ (γ s) ^ 2 :=
      fun s hs ↦ by rw [hc2]; exact hxyz_sq s hs
    let α : ℝ := Real.cos θ / Real.sqrt (1 + c ^ 2)
    have hdz_ode : ∀ s ∈ Ioo a b, deriv (coordZ ∘ γ) s = α * coordZ (γ s) := fun s hs ↦ by
      have ha := hang s hs
      rw [hr_norm s hs, hypInner_hypFieldVModel, deriv_coe_eq_mkModel (hdiff s hs),
        fst_mkModel_zero, fst_mkModel_one, snd_mkModel, horth_of_cone hs (hdiff s hs) hxy_c] at ha
      have hz : coordZ (γ s) ≠ 0 := coordZ_ne_zero (γ s); field_simp [hz] at ha
      have hmul : r ^ 2 * deriv (coordZ ∘ γ) s = r * Real.cos θ * coordZ (γ s) := by
        rw [← h1c2]; linear_combination ha
      dsimp [α]; rw [hsqrt1c2]; field_simp [(by linarith : r ≠ 0)]
      apply mul_right_cancel₀ (by linarith : r ≠ 0); linear_combination hmul
    let q : ℝ → ℝ := fun s ↦ (-y s * deriv x s + x s * deriv y s) / (c * z s ^ 2)
    have hq_sq : ∀ s ∈ Ioo a b, q s ^ 2 = Real.sin θ ^ 2 := fun s hs ↦ by
      have hz : z s ≠ 0 := coordZ_ne_zero (γ s)
      have hspd_xyz : deriv x s ^ 2 + deriv y s ^ 2 + deriv z s ^ 2 = z s ^ 2 :=
        speed_sq_of_hypNorm_one (hdiff s hs) (hspd s hs)
      have hid : (-y s * deriv x s + x s * deriv y s) ^ 2 +
          (x s * deriv x s + y s * deriv y s) ^ 2 =
          (x s ^ 2 + y s ^ 2) * (deriv x s ^ 2 + deriv y s ^ 2) := by ring
      have horth_s : x s * deriv x s + y s * deriv y s = c ^ 2 * z s * deriv z s :=
        horth_of_cone hs (hdiff s hs) hxy_c
      have hxy' : x s ^ 2 + y s ^ 2 = c ^ 2 * z s ^ 2 := hxy_c s hs
      rw [horth_s, hxy'] at hid
      have hα2 : (1 + c ^ 2) * α ^ 2 = Real.cos θ ^ 2 := by
        have hpos1c : (0 : ℝ) < 1 + c ^ 2 := by positivity
        dsimp [α]; rw [div_pow, Real.sq_sqrt hpos1c.le]; field_simp [hpos1c.ne']
      have hdz2 : deriv z s ^ 2 = α ^ 2 * z s ^ 2 := by
        rw [show deriv z s = α * z s from hdz_ode s hs]; ring
      have hrot_sq : (-y s * deriv x s + x s * deriv y s) ^ 2 = (c * z s ^ 2 * Real.sin θ) ^ 2 := by
        have hsub : (-y s * deriv x s + x s * deriv y s) ^ 2 =
            c ^ 2 * z s ^ 4 * (1 - (1 + c ^ 2) * α ^ 2) := by
          linear_combination hid + c ^ 2 * z s ^ 2 * hspd_xyz -
            c ^ 2 * z s ^ 2 * hdz2 - c ^ 4 * z s ^ 2 * hdz2
        rw [hsub, hα2]; linear_combination -c ^ 2 * z s ^ 4 * Real.cos_sq_add_sin_sq θ
      dsimp [q]; rw [div_pow, hrot_sq]; field_simp [hc_pos.ne', hz]
    have hq_cont : ContinuousOn q (Ioo a b) :=
      ((((continuousOn_coordY hcd).neg.mul (continuousOn_deriv_coordX hcd)).add
        ((continuousOn_coordX hcd).mul (continuousOn_deriv_coordY hcd))).div
        (continuousOn_const.mul ((continuousOn_coordZ hcd).pow 2)) fun s _ ↦
          mul_ne_zero hc_pos.ne' (pow_ne_zero 2 (coordZ_ne_zero (γ s))))
    obtain ⟨σ, hσ, hq_eq⟩ := eq_const_of_sq_eq_sq_on_Ioo hab hq_cont hq_sq
    have hrot_ode : ∀ s ∈ Ioo a b,
        -coordY (γ s) * deriv (coordX ∘ γ) s + coordX (γ s) * deriv (coordY ∘ γ) s =
          c ^ 2 * (σ * (Real.sin θ / c)) * coordZ (γ s) ^ 2 := fun s hs ↦ by
      have hz : z s ≠ 0 := coordZ_ne_zero (γ s)
      have hq' := hq_eq s hs; dsimp [q] at hq'; field_simp [hc_pos.ne', hz] at hq'
      change -y s * deriv x s + x s * deriv y s = c ^ 2 * (σ * (Real.sin θ / c)) * z s ^ 2
      field_simp [hc_pos.ne']; linarith
    obtain ⟨m, hm, φ₀, hparam⟩ := cone_curve_param_on_Ioo hab hc_pos hdiff hxy_c hdz_ode hrot_ode
    refine ⟨m, c, φ₀, σ, hm, hc_pos, hσ, fun s hs ↦ ?_⟩
    rw [hparam s hs]
    exact ext_h3 (by simp only [hypRotHelixGeneral, coordX_mkH3, α]; congr 1; congr 1; ring)
      (by simp only [hypRotHelixGeneral, coordY_mkH3, α]; congr 1; congr 1; ring)
      (by simp only [hypRotHelixGeneral, coordZ_mkH3, α])

private lemma isHypGeneralHelixOn_congr_Ioo {γ γ₀ : ℝ → H3} {X : H3 → ModelH3} {a b θ : ℝ}
    (h : IsHypGeneralHelixOn γ₀ X (Ioo a b) θ) (heq : ∀ s ∈ Ioo a b, γ s = γ₀ s) :
    IsHypGeneralHelixOn γ X (Ioo a b) θ := by
  rw [isHypGeneralHelixOn_iff] at h ⊢
  rcases h with ⟨hcd, hspd, ⟨c, hc0, hc⟩, hang⟩
  exact ⟨hcd.congr fun s hs ↦ by simp only [Function.comp_apply, heq s hs],
    fun s hs ↦ by rw [heq s hs, deriv_eq_of_eqOn_Ioo hs heq]; exact hspd s hs,
    ⟨c, hc0, fun s hs ↦ by rw [heq s hs]; exact hc s hs⟩,
    fun s hs ↦ by rw [heq s hs, deriv_eq_of_eqOn_Ioo hs heq]; exact hang s hs⟩

/-- **Theorem `\ref{t31}` (Full equivalence)**: a `C²` curve `γ` on `(a, b)` (`a < b`) is a
general helix with axis `V = x ∂_x + y ∂_y + z ∂_z` and angle `θ` if and only if either `γ` lies on
the `z`-axis `{x = 0, y = 0}` (with `sin θ = 0` and `γ(s) = (0, 0, m e^{s cos θ})`) or `γ` agrees
on `(a, b)` with `hypRotHelixGeneral m c θ φ₀ σ`. -/
theorem theorem_t31 {γ : ℝ → H3} {a b θ : ℝ} (hab : a < b) :
    IsHypGeneralHelixOn γ hypFieldVModel (Ioo a b) θ ↔
      ((∀ s ∈ Ioo a b, coordX (γ s) = 0 ∧ coordY (γ s) = 0) ∧ Real.sin θ = 0 ∧
          ∃ (m : ℝ) (hm : 0 < m), ∀ s ∈ Ioo a b,
            γ s = mkH3 0 0 (m * Real.exp (Real.cos θ * s)) (mul_pos hm (Real.exp_pos _))) ∨
        ∃ (m c φ₀ σ : ℝ) (hm : 0 < m) (hc : 0 < c), σ ∈ ({-1, 1} : Set ℝ) ∧
          ∀ s ∈ Ioo a b, γ s = hypRotHelixGeneral m c θ φ₀ σ s hm hc := by
  refine ⟨theorem_t31_classification hab, fun h ↦ ?_⟩
  rcases h with ⟨_, hsin0, m, hm, heq⟩ | ⟨m, c, φ₀, σ, hm, hc, hσ, heq⟩
  · rw [isHypGeneralHelixOn_iff]
    let γ₀ : ℝ → H3 := fun s ↦
      mkH3 0 0 (m * Real.exp (Real.cos θ * s)) (mul_pos hm (Real.exp_pos _))
    have hcd0 : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) (Ioo a b) := by
      have h0 : ContDiff ℝ 2 (fun s ↦ mkModel 0 0 (m * Real.exp (Real.cos θ * s))) :=
        contDiff_mkModel contDiff_const contDiff_const
          (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
      exact h0.contDiffOn.congr fun s hs ↦ by rw [Function.comp_apply, heq s hs, coe_mkH3]
    have hcos2 : Real.cos θ ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq θ; rw [hsin0] at h; linarith
    have hd0 : ∀ s, deriv (TauCeti.UpperHalfSpace.coe ∘ γ₀) s =
        mkModel 0 0 (Real.cos θ * (m * Real.exp (Real.cos θ * s))) := fun s ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.cos θ * t) (Real.cos θ) s := by
        simpa using (hasDerivAt_id s).const_mul (Real.cos θ)
      have hz : HasDerivAt (fun t ↦ m * Real.exp (Real.cos θ * t))
          (Real.cos θ * (m * Real.exp (Real.cos θ * s))) s :=
        (((Real.hasDerivAt_exp (Real.cos θ * s)).comp s hlin).const_mul m).congr_deriv (by ring)
      rw [show TauCeti.UpperHalfSpace.coe ∘ γ₀ =
          fun t ↦ mkModel 0 0 (m * Real.exp (Real.cos θ * t)) from
        funext fun t ↦ coe_mkH3 _ _ _ _]
      exact (hasDerivAt_mkModel (hasDerivAt_const s (0 : ℝ)) (hasDerivAt_const s (0 : ℝ)) hz).deriv
    refine ⟨hcd0, fun s hs ↦ ?_, ⟨1, zero_le_one, fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
    · refine (sq_eq_sq₀ (hypNorm_nonneg _ _) zero_le_one).mp ?_
      rw [← hypInner_self, hypInner_def, deriv_eq_of_eqOn_Ioo hs heq, hd0 s, heq s hs,
        inner_mkModel, coordZ_mkH3]
      set z := m * Real.exp (Real.cos θ * s); have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
      field_simp [hz]; linear_combination z ^ 2 * hcos2
    · refine (sq_eq_sq₀ (hypNorm_nonneg _ _) zero_le_one).mp ?_
      rw [← hypInner_self, hypInner_hypFieldVModel_self, heq s hs, coordX_mkH3, coordY_mkH3,
        coordZ_mkH3]
      set z := m * Real.exp (Real.cos θ * s); have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
      field_simp [hz]; ring
    · rw [deriv_eq_of_eqOn_Ioo hs heq, hd0 s, heq s hs, hypInner_hypFieldVModel,
        fst_mkModel_zero, fst_mkModel_one, snd_mkModel, coordX_mkH3, coordY_mkH3, coordZ_mkH3]
      set z := m * Real.exp (Real.cos θ * s); have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
      have hV1 : hypNorm (mkH3 0 0 z (mul_pos hm (Real.exp_pos _)))
          (hypFieldVModel (mkH3 0 0 z (mul_pos hm (Real.exp_pos _)))) = 1 := by
        refine (sq_eq_sq₀ (hypNorm_nonneg _ _) zero_le_one).mp ?_
        rw [← hypInner_self, hypInner_hypFieldVModel_self, coordX_mkH3, coordY_mkH3, coordZ_mkH3]
        field_simp [hz]; ring
      rw [hV1]; field_simp [hz]; ring
  · exact isHypGeneralHelixOn_congr_Ioo
      (isHypGeneralHelixOn_hypRotHelixGeneral m c θ φ₀ hσ hm hc (Ioo a b)) heq

private lemma hypAccel_congr_of_eventuallyEq {γ γ₀ : ℝ → H3} {s : ℝ} (h : γ =ᶠ[𝓝 s] γ₀) :
    hypAccel γ s = hypAccel γ₀ s := by
  have h0 : γ s = γ₀ s := h.self_of_nhds
  have hcoe : TauCeti.UpperHalfSpace.coe ∘ γ =ᶠ[𝓝 s] TauCeti.UpperHalfSpace.coe ∘ γ₀ :=
    h.fun_comp TauCeti.UpperHalfSpace.coe
  have hz : coordZ ∘ γ =ᶠ[𝓝 s] coordZ ∘ γ₀ := h.fun_comp coordZ
  have hd1 : deriv (TauCeti.UpperHalfSpace.coe ∘ γ) =ᶠ[𝓝 s]
      deriv (TauCeti.UpperHalfSpace.coe ∘ γ₀) := Filter.EventuallyEq.deriv hcoe
  simp only [hypAccel_def, hypCovDerivAlong_def, h0, hcoe.deriv_eq, hd1.deriv_eq, hz.deriv_eq]

private lemma hypCurvature_congr_of_eventuallyEq {γ γ₀ : ℝ → H3} {s : ℝ} (h : γ =ᶠ[𝓝 s] γ₀) :
    hypCurvature γ s = hypCurvature γ₀ s := by
  rw [hypCurvature_def, hypCurvature_def, h.self_of_nhds, hypAccel_congr_of_eventuallyEq h]

private lemma hypNormal_congr_of_eventuallyEq {γ γ₀ : ℝ → H3} {s : ℝ} (h : γ =ᶠ[𝓝 s] γ₀) :
    hypNormal γ s = hypNormal γ₀ s := by
  rw [hypNormal_def, hypNormal_def, hypCurvature_congr_of_eventuallyEq h,
    hypAccel_congr_of_eventuallyEq h]

private lemma hypBinormal_congr_of_eventuallyEq {γ γ₀ : ℝ → H3} {s : ℝ} (h : γ =ᶠ[𝓝 s] γ₀) :
    hypBinormal γ s = hypBinormal γ₀ s := by
  rw [hypBinormal_def, hypBinormal_def, h.self_of_nhds,
    (h.fun_comp TauCeti.UpperHalfSpace.coe).deriv_eq, hypNormal_congr_of_eventuallyEq h]

private lemma hypTorsion_congr_of_eventuallyEq {γ γ₀ : ℝ → H3} {s : ℝ} (h : γ =ᶠ[𝓝 s] γ₀) :
    hypTorsion γ s = hypTorsion γ₀ s := by
  have hN_ev : hypNormal γ =ᶠ[𝓝 s] hypNormal γ₀ :=
    h.eventually_nhds.mono fun _ ht ↦ hypNormal_congr_of_eventuallyEq ht
  have hcov : hypCovDerivAlong γ (hypNormal γ) s = hypCovDerivAlong γ₀ (hypNormal γ₀) s := by
    simp only [hypCovDerivAlong_def, h.self_of_nhds,
      (h.fun_comp TauCeti.UpperHalfSpace.coe).deriv_eq, (h.fun_comp coordZ).deriv_eq,
      hN_ev.deriv_eq, hypNormal_congr_of_eventuallyEq h]
  rw [hypTorsion_def, hypTorsion_def, h.self_of_nhds, hcov, hypBinormal_congr_of_eventuallyEq h]

private lemma isGeodesicInImplicitSurfaceOn_congr_Ioo {γ γ₀ : ℝ → H3} {f : ModelH3 → ℝ}
    {a b : ℝ} (h : IsGeodesicInImplicitSurfaceOn γ₀ f (Ioo a b))
    (heq : ∀ s ∈ Ioo a b, γ s = γ₀ s) :
    IsGeodesicInImplicitSurfaceOn γ f (Ioo a b) := by
  rw [isGeodesicInImplicitSurfaceOn_iff] at h ⊢
  refine ⟨h.1.congr fun s hs ↦ by simp only [Function.comp_apply, heq s hs],
    fun s hs ↦ by rw [heq s hs]; exact h.2.1 s hs, fun s hs ↦ ?_⟩
  have hev : γ =ᶠ[𝓝 s] γ₀ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq
  rw [hypAccel_congr_of_eventuallyEq hev, heq s hs]
  exact h.2.2 s hs

private lemma hypAccel_zAxis_eq_zero (m k s : ℝ) (hm : 0 < m) :
    hypAccel (fun t ↦ mkH3 0 0 (m * Real.exp (k * t)) (mul_pos hm (Real.exp_pos _))) s = 0 := by
  let γ₀ : ℝ → H3 := fun t ↦ mkH3 0 0 (m * Real.exp (k * t)) (mul_pos hm (Real.exp_pos _))
  have hcoe : TauCeti.UpperHalfSpace.coe ∘ γ₀ =
      fun t ↦ (m * Real.exp (k * t)) • cylModel (0 + 0 * t) 0 0 1 := by
    ext t; apply ext_model <;> simp [γ₀, cylModel]
  have hd1 : ∀ t, deriv (TauCeti.UpperHalfSpace.coe ∘ γ₀) t =
      (m * Real.exp (k * t)) • cylModel (0 + 0 * t) 0 0 k := fun t ↦ by
    rw [hcoe]
    exact (hasDerivAt_exp_cylModel m k 0 0 0 0 1 t).deriv.trans (by congr 2 <;> ring)
  have hd2 : deriv (deriv (TauCeti.UpperHalfSpace.coe ∘ γ₀)) s =
      (m * Real.exp (k * s)) • cylModel (0 + 0 * s) 0 0 (k * k) := by
    rw [funext hd1]
    exact (hasDerivAt_exp_cylModel m k 0 0 0 0 k s).deriv.trans (by congr 2 <;> ring)
  have hz' : deriv (coordZ ∘ γ₀) s = (deriv (TauCeti.UpperHalfSpace.coe ∘ γ₀) s).snd := by
    have hdiff : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ₀) s := by
      rw [hcoe]; exact (hasDerivAt_exp_cylModel m k 0 0 0 0 1 s).differentiableAt
    exact (hasDerivAt_coordZ hdiff).deriv
  rw [hypAccel_def, hypCovDerivAlong_def, hz', hd2, hd1 s, real_inner_smul_left,
    real_inner_smul_right, inner_cylModel, e3Model_eq_cylModel (0 + 0 * s)]
  simp only [coordZ_mkH3, smul_cylModel, sub_cylModel, add_cylModel, snd_cylModel]
  set z := m * Real.exp (k * s)
  have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
  apply ext_model <;>
    simp only [cylModel, WithLp.zero_fst, WithLp.zero_snd, PiLp.zero_apply,
      fst_mkModel_zero, fst_mkModel_one, snd_mkModel] <;>
    field_simp [hz] <;> ring

private lemma hypCurvature_zAxis_eq_zero (m k s : ℝ) (hm : 0 < m) :
    hypCurvature (fun t ↦ mkH3 0 0 (m * Real.exp (k * t)) (mul_pos hm (Real.exp_pos _))) s = 0 := by
  rw [hypCurvature_def, hypAccel_zAxis_eq_zero m k s hm, hypNorm_eq_zero]

private lemma hypTorsion_zAxis_eq_zero (m k s : ℝ) (hm : 0 < m) :
    hypTorsion (fun t ↦ mkH3 0 0 (m * Real.exp (k * t)) (mul_pos hm (Real.exp_pos _))) s = 0 := by
  have hN : hypNormal (fun t ↦ mkH3 0 0 (m * Real.exp (k * t)) (mul_pos hm (Real.exp_pos _))) =
      fun _ ↦ (0 : ModelH3) := by
    ext t; rw [hypNormal_def, hypAccel_zAxis_eq_zero m k t hm, smul_zero]
  simp only [hypTorsion_def, hypCovDerivAlong_def, hN, deriv_const, smul_zero, zero_smul,
    sub_zero, WithLp.zero_snd, zero_div, inner_zero_right, add_zero, hypInner_zero_left]

/-- **Theorem `\ref{t31}` (Complete bundled statement)**: a `C²` general helix `γ` on `(a, b)`
(`a < b`) with axis `V = x ∂_x + y ∂_y + z ∂_z` and angle `θ` either lies on the `z`-axis with
`sin θ = 0`, `γ(s) = (0, 0, m e^{s cos θ})`, and `κ = τ = 0`, or agrees on `(a, b)` with
`hypRotHelixGeneral m c θ φ₀ σ` (`σ ∈ {-1, 1}`) having curvature and torsion `\eqref{h01}`,
lying in the Killing cylinder `C_c`, and forming a geodesic in `C_c`. -/
theorem theorem_t31_full {γ : ℝ → H3} {a b θ : ℝ} (hab : a < b)
    (hhel : IsHypGeneralHelixOn γ hypFieldVModel (Ioo a b) θ) :
    ((∀ s ∈ Ioo a b, coordX (γ s) = 0 ∧ coordY (γ s) = 0) ∧ Real.sin θ = 0 ∧
        (∃ (m : ℝ) (hm : 0 < m), ∀ s ∈ Ioo a b,
          γ s = mkH3 0 0 (m * Real.exp (Real.cos θ * s)) (mul_pos hm (Real.exp_pos _))) ∧
        ∀ s ∈ Ioo a b, hypCurvature γ s = 0 ∧ hypTorsion γ s = 0) ∨
      ∃ (m c φ₀ σ : ℝ) (hm : 0 < m) (hc : 0 < c), σ ∈ ({-1, 1} : Set ℝ) ∧
        (∀ s ∈ Ioo a b, γ s = hypRotHelixGeneral m c θ φ₀ σ s hm hc) ∧
        (∀ s ∈ Ioo a b, hypCurvature γ s = (c ^ 2 + Real.sin θ ^ 2) / (c * Real.sqrt (1 + c ^ 2))) ∧
        (∀ s ∈ Ioo a b, hypTorsion γ s =
          σ * (Real.sin θ * Real.cos θ / (c * Real.sqrt (1 + c ^ 2)))) ∧
        (∀ s ∈ Ioo a b, γ s ∈ hypKillingCylinder c) ∧
        IsGeodesicInImplicitSurfaceOn γ (hypKillingCylinderFn c) (Ioo a b) := by
  rcases theorem_t31_classification hab hhel with
    ⟨hxy, hsin0, m, hm, heq⟩ | ⟨m, c, φ₀, σ, hm, hc, hσ, heq⟩
  · left
    refine ⟨hxy, hsin0, ⟨m, hm, heq⟩, fun s hs ↦ ?_⟩
    have hev : γ =ᶠ[𝓝 s]
        fun t ↦ mkH3 0 0 (m * Real.exp (Real.cos θ * t)) (mul_pos hm (Real.exp_pos _)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq
    exact ⟨(hypCurvature_congr_of_eventuallyEq hev).trans (hypCurvature_zAxis_eq_zero _ _ s hm),
      (hypTorsion_congr_of_eventuallyEq hev).trans (hypTorsion_zAxis_eq_zero _ _ s hm)⟩
  · right
    refine ⟨m, c, φ₀, σ, hm, hc, hσ, heq, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, ?_⟩
    · have hev : γ =ᶠ[𝓝 s] fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq
      exact (hypCurvature_congr_of_eventuallyEq hev).trans
        (hypCurvature_hypRotHelixGeneral m c θ φ₀ hσ hm hc s)
    · have hev : γ =ᶠ[𝓝 s] fun t ↦ hypRotHelixGeneral m c θ φ₀ σ t hm hc :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq
      exact (hypTorsion_congr_of_eventuallyEq hev).trans
        (hypTorsion_hypRotHelixGeneral m c θ φ₀ hσ hm hc s)
    · rw [heq s hs]; exact hypRotHelixGeneral_mem_killingCylinder m c θ φ₀ σ s hm hc
    · exact isGeodesicInImplicitSurfaceOn_congr_Ioo
        (isGeodesicInImplicitSurfaceOn_hypRotHelixGeneral m c θ φ₀ hσ hm hc (Ioo a b)) heq

/-- For every angle `θ : ℝ`, there exists a general helix in `H3` with axis
`V = x ∂_x + y ∂_y + z ∂_z` and angle `θ` (`Section 3`, line 213). -/
theorem theorem_t31_exists_all_angles (θ : ℝ) :
    ∃ γ : ℝ → H3, IsHypGeneralHelixOn γ hypFieldVModel Set.univ θ :=
  ⟨fun s ↦ hypRotHelix 1 1 θ s zero_lt_one zero_lt_one,
    isHypGeneralHelixOn_hypRotHelix 1 1 θ zero_lt_one zero_lt_one⟩

/-- Unconditional non-degenerate witness for `Theorem \ref{t31}` (`m = 1, c = 1, θ = π / 4`):
exhibits a concrete non-geodesic general helix with axis `V`, strictly positive curvature `κ > 0`,
nonzero torsion `τ ≠ 0`, and geodesic trajectory in the Killing cylinder `C₁`. -/
theorem exists_nondegenerate_t31_helix :
    ∃ (γ : ℝ → H3) (c θ : ℝ), 0 < c ∧ Real.sin θ ≠ 0 ∧ Real.cos θ ≠ 0 ∧
      IsHypGeneralHelixOn γ hypFieldVModel Set.univ θ ∧
      (∀ s : ℝ, 0 < hypCurvature γ s) ∧
      (∀ s : ℝ, hypTorsion γ s ≠ 0) ∧
      (∀ s : ℝ, γ s ∈ hypKillingCylinder c) ∧
      IsGeodesicInImplicitSurfaceOn γ (hypKillingCylinderFn c) Set.univ := by
  refine ⟨fun s ↦ hypRotHelix 1 1 (Real.pi / 4) s zero_lt_one zero_lt_one, 1, Real.pi / 4,
    zero_lt_one, ?_, ?_,
    isHypGeneralHelixOn_hypRotHelix 1 1 (Real.pi / 4) zero_lt_one zero_lt_one,
    fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_,
    isGeodesicInImplicitSurfaceOn_hypRotHelix 1 1 (Real.pi / 4) zero_lt_one zero_lt_one⟩
  · rw [Real.sin_pi_div_four]; positivity
  · rw [Real.cos_pi_div_four]; positivity
  · rw [hypCurvature_hypRotHelix]; positivity
  · rw [hypTorsion_hypRotHelix, Real.sin_pi_div_four, Real.cos_pi_div_four]; positivity
  · dsimp only
    rw [hypRotHelix_eq_general]
    exact hypRotHelixGeneral_mem_killingCylinder 1 1 (Real.pi / 4) 0 1 s zero_lt_one zero_lt_one

end Papers.arxiv_2507_12861
end
end
