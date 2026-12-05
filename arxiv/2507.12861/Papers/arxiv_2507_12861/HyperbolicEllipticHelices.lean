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

public import Papers.arxiv_2507_12861.HyperbolicDilationHelices
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperbolic Helices Associated to Elliptic Rotations

Formalization of Subsection 3.2 (`Theorem \ref{t32}`, `\eqref{w0}`, and `\eqref{h00}`) of Rafael
López, *"A note on helices in the Euclidean space and in the hyperbolic space"*
(`arXiv:2507.12861v1`), classifying general helices in the upper half-space model `ℍ³` whose axis
is the elliptic rotation Killing vector field `W = -y ∂_x + x ∂_y` (the complementary-angle
equivalence `Corollary` on line 357, Frenet axis decomposition, sharpness witnesses, and torsion
counterexample are formalized in `Papers.arxiv_2507_12861.HyperbolicEllipticEquivalence`).

## Main declarations

* `Papers.arxiv_2507_12861.ellipticRotHelix` and
  `Papers.arxiv_2507_12861.ellipticRotHelixGeneral`: arc-length-parametrized helices
  (`\eqref{w0}`) for `W = -y ∂_x + x ∂_y`, together with their curvature and torsion
  (`\eqref{h00}`), identification with `hypRotHelix` at complementary angles, and geodesic
  property in the Killing cylinder `C_c`.
* `Papers.arxiv_2507_12861.theorem_t32_classification`, `Papers.arxiv_2507_12861.theorem_t32`,
  `Papers.arxiv_2507_12861.theorem_t32_full`, and
  `Papers.arxiv_2507_12861.theorem_t32_full_iff`: complete classification (`Theorem \ref{t32}`)
  of `C²` general helices on `(a, b)` with axis `W`.

## Source correspondence

* Subsection 3.2 (`\label{t32}`, `\eqref{w0}`, `\eqref{h00}`) of
  `helix-space-for-arxiv.tex` (`arXiv:2507.12861v1`).

## Formalization notes

* In `\eqref{h00}` (`helix-space-for-arxiv.tex:327`), the torsion is printed with a minus sign
  (`- sin θ cos θ / (c √(1 + c²))`), whereas under the positive Frenet frame `B = T ×_H N` it is
  `+ sin θ cos θ / (c √(1 + c²))` (see `hypTorsion_ellipticRotHelix` and
  `erratum_t32_eq_h00_torsion_sign` in `HyperbolicEllipticEquivalence`).
* In the proof of `Theorem \ref{t32}` (`helix-space-for-arxiv.tex:346`), replacing `θ` by
  `θ - π / 2` in `\eqref{h0}` produces `\eqref{w0}` when combined with negated angular orientation
  (`σ = -1`, `ellipticRotHelix_eq_hypRotHelixGeneral_sub_pi_div_two`), while replacing `θ` by
  `π / 2 - θ` gives `\eqref{w0}` with `σ = 1` (`ellipticRotHelix_eq_hypRotHelix`).
-/

public section

open Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2507_12861

/-! ### Private Local Calculus & Coordinate Helpers -/

private lemma coordX_eq_fst_zero' (p : H3) : coordX p = (p : ModelH3).fst 0 := by
  have h := congrArg (fun v : ModelH3 ↦ v.fst 0) (mkModel_coord p); rwa [fst_mkModel_zero] at h

private lemma coordY_eq_fst_one' (p : H3) : coordY p = (p : ModelH3).fst 1 := by
  have h := congrArg (fun v : ModelH3 ↦ v.fst 1) (mkModel_coord p); rwa [fst_mkModel_one] at h

private def projZ' : ModelH3 →L[ℝ] ℝ := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ

private lemma comp_projZ' (γ : ℝ → H3) : coordZ ∘ γ = projZ' ∘ (TauCeti.UpperHalfSpace.coe ∘ γ) :=
  funext fun t ↦ (snd_coe_eq_coordZ (γ t)).symm

private lemma hasDerivAt_proj' {L : ModelH3 →L[ℝ] ℝ} {γ : ℝ → H3} {s : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s) :
    HasDerivAt (L ∘ (TauCeti.UpperHalfSpace.coe ∘ γ))
      (L (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s)) s :=
  L.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt

private lemma hasDerivAt_coordX' {γ : ℝ → H3} {s : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s) :
    HasDerivAt (coordX ∘ γ) ((deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s).fst 0) s := by
  have hcomp : coordX ∘ γ =
      ((EuclideanSpace.proj (0 : Fin 2)).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) ∘
        (TauCeti.UpperHalfSpace.coe ∘ γ) :=
    funext fun t ↦ coordX_eq_fst_zero' (γ t)
  exact hcomp ▸ hasDerivAt_proj' hγ

private lemma hasDerivAt_coordY' {γ : ℝ → H3} {s : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s) :
    HasDerivAt (coordY ∘ γ) ((deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s).fst 1) s := by
  have hcomp : coordY ∘ γ =
      ((EuclideanSpace.proj (1 : Fin 2)).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) ∘
        (TauCeti.UpperHalfSpace.coe ∘ γ) :=
    funext fun t ↦ coordY_eq_fst_one' (γ t)
  exact hcomp ▸ hasDerivAt_proj' hγ

private lemma hasDerivAt_coordZ' {γ : ℝ → H3} {s : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s) :
    HasDerivAt (coordZ ∘ γ) ((deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s).snd) s :=
  comp_projZ' γ ▸ hasDerivAt_proj' hγ

private lemma deriv_coe_eq_mkModel' {γ : ℝ → H3} {s : ℝ}
    (hγ : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s) :
    deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s =
      mkModel (deriv (coordX ∘ γ) s) (deriv (coordY ∘ γ) s) (deriv (coordZ ∘ γ) s) :=
  ext_model (by rw [fst_mkModel_zero]; exact (hasDerivAt_coordX' hγ).deriv.symm)
    (by rw [fst_mkModel_one]; exact (hasDerivAt_coordY' hγ).deriv.symm)
    (by rw [snd_mkModel]; exact (hasDerivAt_coordZ' hγ).deriv.symm)

private lemma continuousOn_deriv_coordZ' {γ : ℝ → H3} {a b : ℝ}
    (hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) (Ioo a b)) :
    ContinuousOn (deriv (coordZ ∘ γ)) (Ioo a b) := by
  have hd := hcd.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)
  rw [comp_projZ']
  refine (projZ'.continuous.comp_continuousOn hd.continuousOn).congr fun s hs ↦ ?_
  dsimp only [Function.comp_apply]
  exact (hasDerivAt_proj' (L := projZ')
    ((hcd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num))).deriv

private lemma deriv_eq_of_eqOn_Ioo' {γ γ₀ : ℝ → H3} {a b s : ℝ} (hs : s ∈ Ioo a b)
    (heq : ∀ t ∈ Ioo a b, γ t = γ₀ t) :
    deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s = deriv (TauCeti.UpperHalfSpace.coe ∘ γ₀) s :=
  Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦
    congrArg TauCeti.UpperHalfSpace.coe (heq t ht))

private lemma hasDerivAt_mkModel' {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ s : ℝ}
    (h₀ : HasDerivAt f₀ a₀ s) (h₁ : HasDerivAt f₁ a₁ s) (h₂ : HasDerivAt f₂ a₂ s) :
    HasDerivAt (fun t ↦ mkModel (f₀ t) (f₁ t) (f₂ t)) (mkModel a₀ a₁ a₂) s := by
  refine (((h₀.smul_const e1Model).add (h₁.smul_const e2Model)).add
    (h₂.smul_const e3Model)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    |>.congr_deriv ?_ <;> exact ext_model (by simp) (by simp) (by simp)

private lemma hypInner_hypFieldWModel (p : H3) (v : ModelH3) :
    hypInner p (hypFieldWModel p) v =
      (-coordY p * v.fst 0 + coordX p * v.fst 1) / coordZ p ^ 2 := by
  rw [hypInner_def, hypFieldWModel_def, inner_model_eq, fst_mkModel_zero, fst_mkModel_one,
    snd_mkModel]
  ring

private lemma speed_sq_of_hypNorm_one' {γ : ℝ → H3} {s : ℝ}
    (hdiff : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s)
    (hspd : hypNorm (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) = 1) :
    deriv (coordX ∘ γ) s ^ 2 + deriv (coordY ∘ γ) s ^ 2 + deriv (coordZ ∘ γ) s ^ 2 =
      coordZ (γ s) ^ 2 := by
  have h1 : hypNorm (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) ^ 2 = 1 := by
    rw [hspd, one_pow]
  rw [← hypInner_self, hypInner_def, deriv_coe_eq_mkModel' hdiff, inner_mkModel] at h1
  have hz : coordZ (γ s) ≠ 0 := coordZ_ne_zero (γ s)
  field_simp [hz] at h1; linarith

private lemma horth_of_cone' {γ : ℝ → H3} {a b c s : ℝ} (hs : s ∈ Ioo a b)
    (hdiff : DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s)
    (hxy_c : ∀ t ∈ Ioo a b, coordX (γ t) ^ 2 + coordY (γ t) ^ 2 = c ^ 2 * coordZ (γ t) ^ 2) :
    coordX (γ s) * deriv (coordX ∘ γ) s + coordY (γ s) * deriv (coordY ∘ γ) s =
      c ^ 2 * coordZ (γ s) * deriv (coordZ ∘ γ) s := by
  have hx : HasDerivAt (coordX ∘ γ) (deriv (coordX ∘ γ) s) s := by
    have h := hasDerivAt_coordX' hdiff; rwa [h.deriv]
  have hy : HasDerivAt (coordY ∘ γ) (deriv (coordY ∘ γ) s) s := by
    have h := hasDerivAt_coordY' hdiff; rwa [h.deriv]
  have hz : HasDerivAt (coordZ ∘ γ) (deriv (coordZ ∘ γ) s) s := by
    have h := hasDerivAt_coordZ' hdiff; rwa [h.deriv]
  have hd1 : HasDerivAt (fun t ↦ coordX (γ t) ^ 2 + coordY (γ t) ^ 2)
      (2 * coordX (γ s) * deriv (coordX ∘ γ) s + 2 * coordY (γ s) * deriv (coordY ∘ γ) s) s :=
    ((hx.pow 2).add (hy.pow 2)).congr_deriv (by dsimp only [Function.comp_apply]; ring)
  have hd2 : HasDerivAt (fun t ↦ c ^ 2 * coordZ (γ t) ^ 2)
      (c ^ 2 * (2 * coordZ (γ s) * deriv (coordZ ∘ γ) s)) s :=
    ((hz.pow 2).const_mul (c ^ 2)).congr_deriv (by dsimp only [Function.comp_apply]; ring)
  have heq := hd1.unique (hd2.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hxy_c))
  linarith

private lemma eq_of_hasDerivAt_zero_on_Ioo' {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]; ext; simp [(hf s hs).deriv]

private lemma eq_const_of_sq_eq_sq_on_Ioo' {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Ioo a b)) (hsq : ∀ s ∈ Ioo a b, f s ^ 2 = c ^ 2) :
    ∃ σ ∈ ({-1, 1} : Set ℝ), ∀ s ∈ Ioo a b, f s = σ * c := by
  by_cases hc0 : c = 0
  · exact ⟨1, by simp, fun s hs ↦ by simpa [hc0] using hsq s hs⟩
  · let s₀ : ℝ := (a + b) / 2
    have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
    have hno : ∀ s₁ ∈ Ioo a b, ∀ s₂ ∈ Ioo a b, f s₁ = c → f s₂ = -c → False := by
      intro s₁ hs₁ s₂ hs₂ h1 h2
      have h0_mem : (0 : ℝ) ∈ Icc (f s₂) (f s₁) ∨ (0 : ℝ) ∈ Icc (f s₁) (f s₂) := by
        rw [h1, h2]; rcases le_total c 0 with h | h <;> [exact Or.inr ⟨h, by linarith⟩;
          exact Or.inl ⟨by linarith, h⟩]
      obtain ⟨t, ht, hft0⟩ : (0 : ℝ) ∈ f '' Ioo a b := by
        rcases h0_mem with h0 | h0
        · exact (isPreconnected_Ioo.intermediate_value hs₂ hs₁ hcont) h0
        · exact (isPreconnected_Ioo.intermediate_value hs₁ hs₂ hcont) h0
      have ht0 := hsq t ht; rw [hft0, zero_pow two_ne_zero] at ht0
      exact hc0 (sq_eq_zero_iff.mp ht0.symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq s₀ hs₀) with h0 | h0
    · refine ⟨1, by simp, fun s hs ↦ ?_⟩
      rw [one_mul]; rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq s hs) with h | h
      · exact h
      · exact False.elim (hno s₀ hs₀ s hs h0 h)
    · refine ⟨-1, by simp, fun s hs ↦ ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq s hs) with h | h
      · exact False.elim (hno s hs s₀ hs₀ h h0)
      · linarith

private lemma exp_ode_on_Ioo' {z : ℝ → ℝ} {a b k : ℝ} (hab : a < b)
    (hz : ∀ s ∈ Ioo a b, HasDerivAt z (k * z s) s) (hz_pos : ∀ s ∈ Ioo a b, 0 < z s) :
    ∃ m > 0, ∀ s ∈ Ioo a b, z s = m * Real.exp (k * s) := by
  let g : ℝ → ℝ := fun s ↦ z s * Real.exp (-k * s)
  have hg : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := fun s hs ↦
    ((hz s hs).mul (((hasDerivAt_id s).const_mul (-k)).exp)).congr_deriv
      (by dsimp only [id_eq]; ring)
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  refine ⟨g s₀, mul_pos (hz_pos s₀ hs₀) (Real.exp_pos _), fun s hs ↦ ?_⟩
  have heq := eq_of_hasDerivAt_zero_on_Ioo' hg hs hs₀; dsimp [g] at heq
  rw [← mul_one (z s), ← Real.exp_zero, ← neg_add_cancel (k * s), Real.exp_add, ← neg_mul,
    ← mul_assoc, heq]

private lemma exists_cos_sin_eq_of_sq_add_sq_eq_one' {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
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

private lemma harmonic_ode_on_Ioo' {u v : ℝ → ℝ} {a b c freq : ℝ} (hab : a < b) (hc : 0 < c)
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
  obtain ⟨φ₀, hcosφ₀, hsinφ₀⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one' hpq_sq
  have hp₀ : p s₀ = c * Real.cos φ₀ := by rw [hcosφ₀]; field_simp [hc.ne']
  have hq₀ : q s₀ = c * Real.sin φ₀ := by rw [hsinφ₀]; field_simp [hc.ne']
  refine ⟨φ₀, fun s hs ↦ ?_⟩
  have h1 := (eq_of_hasDerivAt_zero_on_Ioo' hp hs hs₀).trans hp₀
  have h2 := (eq_of_hasDerivAt_zero_on_Ioo' hq hs hs₀).trans hq₀
  dsimp [p, q] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [Real.cos_add]; linear_combination Real.cos (freq * s) * h1 - Real.sin (freq * s) * h2 -
      u s * Real.cos_sq_add_sin_sq (freq * s)
  · rw [Real.sin_add]; linear_combination Real.sin (freq * s) * h1 + Real.cos (freq * s) * h2 -
      v s * Real.cos_sq_add_sin_sq (freq * s)

private lemma cone_curve_param_on_Ioo' {γ : ℝ → H3} {a b c α freq : ℝ} (hab : a < b) (hc : 0 < c)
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
    have h := hasDerivAt_coordX' (hdiff s hs); rwa [h.deriv]
  have hy_has : ∀ s ∈ Ioo a b, HasDerivAt y (deriv y s) s := fun s hs ↦ by
    have h := hasDerivAt_coordY' (hdiff s hs); rwa [h.deriv]
  have hz_has : ∀ s ∈ Ioo a b, HasDerivAt z (deriv z s) s := fun s hs ↦ by
    have h := hasDerivAt_coordZ' (hdiff s hs); rwa [h.deriv]
  obtain ⟨m, hm, hz_sol⟩ := exp_ode_on_Ioo' (z := coordZ ∘ γ) (k := α) hab
    (fun s hs ↦ (hz_has s hs).congr_deriv (hdz_ode s hs)) (fun s _ ↦ coordZ_pos (γ s))
  let u : ℝ → ℝ := fun s ↦ x s / z s; let v : ℝ → ℝ := fun s ↦ y s / z s
  have huv_sq : ∀ s ∈ Ioo a b, u s ^ 2 + v s ^ 2 = c ^ 2 := fun s hs ↦ by
    have hz : coordZ (γ s) ≠ 0 := coordZ_ne_zero (γ s)
    dsimp only [u, v, x, y, z, Function.comp_apply]
    rw [div_pow, div_pow, ← add_div, hxy_c s hs, mul_div_cancel_right₀ _ (pow_ne_zero 2 hz)]
  have hdiv_d : ∀ {f : ℝ → ℝ} {rhs : ℝ} {s : ℝ}, s ∈ Ioo a b → HasDerivAt f (deriv f s) s →
      (x s ^ 2 + y s ^ 2) * deriv f s = c ^ 2 * z s * (f s * deriv z s + rhs * z s ^ 2) →
      HasDerivAt (fun t ↦ f t / z t) rhs s := by
    intro f rhs s hs hf hcomb
    have hz : z s ≠ 0 := coordZ_ne_zero (γ s)
    have hxy : x s ^ 2 + y s ^ 2 = c ^ 2 * z s ^ 2 := hxy_c s hs
    rw [hxy] at hcomb
    have hlin : z s * deriv f s = f s * deriv z s + rhs * z s ^ 2 :=
      mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hc.ne') hz) (by linear_combination hcomb)
    refine (hf.div (hz_has s hs) hz).congr_deriv ?_
    field_simp [hz]; linear_combination hlin
  have hu_has : ∀ s ∈ Ioo a b, HasDerivAt u (-freq * v s) s := fun s hs ↦ by
    have hz : z s ≠ 0 := coordZ_ne_zero (γ s)
    refine hdiv_d hs (hx_has s hs) ?_
    have h1 : x s * deriv x s + y s * deriv y s = c ^ 2 * z s * deriv z s :=
      horth_of_cone' hs (hdiff s hs) hxy_c
    have h2 : -y s * deriv x s + x s * deriv y s = c ^ 2 * freq * z s ^ 2 := hrot_ode s hs
    have h3 : -freq * v s * z s ^ 2 = -freq * y s * z s := by dsimp only [v]; field_simp [hz]
    rw [h3]; linear_combination x s * h1 - y s * h2
  have hv_has : ∀ s ∈ Ioo a b, HasDerivAt v (freq * u s) s := fun s hs ↦ by
    have hz : z s ≠ 0 := coordZ_ne_zero (γ s)
    refine hdiv_d hs (hy_has s hs) ?_
    have h1 : x s * deriv x s + y s * deriv y s = c ^ 2 * z s * deriv z s :=
      horth_of_cone' hs (hdiff s hs) hxy_c
    have h2 : -y s * deriv x s + x s * deriv y s = c ^ 2 * freq * z s ^ 2 := hrot_ode s hs
    have h3 : freq * u s * z s ^ 2 = freq * x s * z s := by dsimp only [u]; field_simp [hz]
    rw [h3]; linear_combination y s * h1 + x s * h2
  obtain ⟨φ₀, huv_sol⟩ := harmonic_ode_on_Ioo' hab hc hu_has hv_has huv_sq
  refine ⟨m, hm, φ₀, fun s hs ↦ ?_⟩
  have hz : z s ≠ 0 := coordZ_ne_zero (γ s)
  have hzs : z s = m * Real.exp (α * s) := hz_sol s hs
  obtain ⟨hu_s, hv_s⟩ := huv_sol s hs; dsimp [u, v] at hu_s hv_s; rw [div_eq_iff hz] at hu_s hv_s
  exact ext_h3 (by rw [coordX_mkH3]; change x s = _; rw [hu_s, hzs]; ring)
    (by rw [coordY_mkH3]; change y s = _; rw [hv_s, hzs]; ring)
    (by rw [coordZ_mkH3]; exact hzs)

private lemma hypNorm_deriv_congr' {γ γ₀ : ℝ → H3} (h : ∀ t, γ t = γ₀ t) (s : ℝ) :
    hypNorm (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) =
      hypNorm (γ₀ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ₀) s) := by rw [funext h]

private lemma isHypGeneralHelixOn_congr' {γ γ₀ : ℝ → H3} {X : H3 → ModelH3} {I : Set ℝ} {θ : ℝ}
    (h : ∀ t, γ t = γ₀ t) : IsHypGeneralHelixOn γ X I θ ↔ IsHypGeneralHelixOn γ₀ X I θ := by
  rw [funext h]

private lemma hypCurvature_congr' {γ γ₀ : ℝ → H3} (h : ∀ t, γ t = γ₀ t) (s : ℝ) :
    hypCurvature γ s = hypCurvature γ₀ s := by rw [funext h]

private lemma hypTorsion_congr' {γ γ₀ : ℝ → H3} (h : ∀ t, γ t = γ₀ t) (s : ℝ) :
    hypTorsion γ s = hypTorsion γ₀ s := by rw [funext h]

private lemma isGeodesic_congr' {γ γ₀ : ℝ → H3} {f : ModelH3 → ℝ} {I : Set ℝ}
    (h : ∀ t, γ t = γ₀ t) :
    IsGeodesicInImplicitSurfaceOn γ f I ↔ IsGeodesicInImplicitSurfaceOn γ₀ f I := by rw [funext h]

private lemma isHypGeneralHelixOn_congr_Ioo' {γ γ₀ : ℝ → H3} {X : H3 → ModelH3} {a b θ : ℝ}
    (h : IsHypGeneralHelixOn γ₀ X (Ioo a b) θ) (heq : ∀ s ∈ Ioo a b, γ s = γ₀ s) :
    IsHypGeneralHelixOn γ X (Ioo a b) θ := by
  rw [isHypGeneralHelixOn_iff] at h ⊢
  rcases h with ⟨hcd, hspd, ⟨c, hc0, hc⟩, hang⟩
  exact ⟨hcd.congr fun s hs ↦ by simp only [Function.comp_apply, heq s hs],
    fun s hs ↦ by rw [heq s hs, deriv_eq_of_eqOn_Ioo' hs heq]; exact hspd s hs,
    ⟨c, hc0, fun s hs ↦ by rw [heq s hs]; exact hc s hs⟩,
    fun s hs ↦ by rw [heq s hs, deriv_eq_of_eqOn_Ioo' hs heq]; exact hang s hs⟩

private lemma hypAccel_congr_of_eventuallyEq' {γ γ₀ : ℝ → H3} {s : ℝ} (h : γ =ᶠ[𝓝 s] γ₀) :
    hypAccel γ s = hypAccel γ₀ s := by
  have hcoe := h.fun_comp TauCeti.UpperHalfSpace.coe
  simp only [hypAccel_def, hypCovDerivAlong_def, h.self_of_nhds, hcoe.deriv_eq,
    (Filter.EventuallyEq.deriv hcoe).deriv_eq, (h.fun_comp coordZ).deriv_eq]

private lemma hypCurvature_congr_of_eventuallyEq' {γ γ₀ : ℝ → H3} {s : ℝ} (h : γ =ᶠ[𝓝 s] γ₀) :
    hypCurvature γ s = hypCurvature γ₀ s := by
  rw [hypCurvature_def, hypCurvature_def, h.self_of_nhds, hypAccel_congr_of_eventuallyEq' h]

private lemma hypNormal_congr_of_eventuallyEq' {γ γ₀ : ℝ → H3} {s : ℝ} (h : γ =ᶠ[𝓝 s] γ₀) :
    hypNormal γ s = hypNormal γ₀ s := by
  rw [hypNormal_def, hypNormal_def, hypCurvature_congr_of_eventuallyEq' h,
    hypAccel_congr_of_eventuallyEq' h]

private lemma hypTorsion_congr_of_eventuallyEq' {γ γ₀ : ℝ → H3} {s : ℝ} (h : γ =ᶠ[𝓝 s] γ₀) :
    hypTorsion γ s = hypTorsion γ₀ s := by
  have hN : hypNormal γ =ᶠ[𝓝 s] hypNormal γ₀ :=
    h.eventually_nhds.mono fun _ ht ↦ hypNormal_congr_of_eventuallyEq' ht
  have hB : hypBinormal γ s = hypBinormal γ₀ s := by
    rw [hypBinormal_def, hypBinormal_def, h.self_of_nhds,
      (h.fun_comp TauCeti.UpperHalfSpace.coe).deriv_eq, hypNormal_congr_of_eventuallyEq' h]
  have hcov : hypCovDerivAlong γ (hypNormal γ) s = hypCovDerivAlong γ₀ (hypNormal γ₀) s := by
    simp only [hypCovDerivAlong_def, h.self_of_nhds,
      (h.fun_comp TauCeti.UpperHalfSpace.coe).deriv_eq, (h.fun_comp coordZ).deriv_eq,
      hN.deriv_eq, hypNormal_congr_of_eventuallyEq' h]
  rw [hypTorsion_def, hypTorsion_def, h.self_of_nhds, hcov, hB]

private lemma isGeodesicInImplicitSurfaceOn_congr_Ioo' {γ γ₀ : ℝ → H3} {f : ModelH3 → ℝ}
    {a b : ℝ} (h : IsGeodesicInImplicitSurfaceOn γ₀ f (Ioo a b))
    (heq : ∀ s ∈ Ioo a b, γ s = γ₀ s) :
    IsGeodesicInImplicitSurfaceOn γ f (Ioo a b) := by
  rw [isGeodesicInImplicitSurfaceOn_iff] at h ⊢
  refine ⟨h.1.congr fun s hs ↦ by simp only [Function.comp_apply, heq s hs],
    fun s hs ↦ by rw [heq s hs]; exact h.2.1 s hs, fun s hs ↦ ?_⟩
  have hev : γ =ᶠ[𝓝 s] γ₀ := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq
  rw [hypAccel_congr_of_eventuallyEq' hev, heq s hs]; exact h.2.2 s hs

private def zAxisCurve (m k : ℝ) (hm : 0 < m) (t : ℝ) : H3 :=
  mkH3 0 0 (m * Real.exp (k * t)) (mul_pos hm (Real.exp_pos _))

private lemma coe_zAxisCurve (m k : ℝ) (hm : 0 < m) :
    TauCeti.UpperHalfSpace.coe ∘ zAxisCurve m k hm = fun t ↦ (m * Real.exp (k * t)) • e3Model :=
  funext fun t ↦ ext_model (by simp [zAxisCurve]) (by simp [zAxisCurve]) (by simp [zAxisCurve])

private lemma deriv_zAxisCurve (m k s : ℝ) (hm : 0 < m) :
    deriv (TauCeti.UpperHalfSpace.coe ∘ zAxisCurve m k hm) s =
      (k * (m * Real.exp (k * s))) • e3Model := by
  rw [coe_zAxisCurve]
  exact ((((Real.hasDerivAt_exp (k * s)).comp s ((hasDerivAt_id s).const_mul k)).const_mul
    m).congr_deriv (by ring) |>.smul_const e3Model).deriv

private lemma hypNorm_deriv_zAxisCurve (m : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hm : 0 < m) (s : ℝ) :
    hypNorm (zAxisCurve m σ hm s)
      (deriv (TauCeti.UpperHalfSpace.coe ∘ zAxisCurve m σ hm) s) = 1 := by
  rw [hypNorm_def, deriv_zAxisCurve, norm_smul, Real.norm_eq_abs, zAxisCurve, coordZ_mkH3]
  have he3 : ‖e3Model‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_e3Model_left, snd_e3Model, Real.sqrt_one]
  have hz : 0 < m * Real.exp (σ * s) := mul_pos hm (Real.exp_pos _)
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [he3, mul_one, abs_mul, hσ_abs, one_mul, abs_of_pos hz, div_self hz.ne']

private lemma hypCurvature_torsion_zAxisCurve_eq_zero (m k s : ℝ) (hm : 0 < m) :
    hypCurvature (zAxisCurve m k hm) s = 0 ∧ hypTorsion (zAxisCurve m k hm) s = 0 := by
  have hacc : ∀ t, hypAccel (zAxisCurve m k hm) t = 0 := fun t ↦ by
    have hd2 : deriv (deriv (TauCeti.UpperHalfSpace.coe ∘ zAxisCurve m k hm)) t =
        (k * (k * (m * Real.exp (k * t)))) • e3Model := by
      rw [funext (deriv_zAxisCurve m k · hm)]
      exact ((((Real.hasDerivAt_exp (k * t)).comp t ((hasDerivAt_id t).const_mul k)).const_mul
        m).const_mul k |>.congr_deriv (by ring) |>.smul_const e3Model).deriv
    have hz' : deriv (coordZ ∘ zAxisCurve m k hm) t = k * (m * Real.exp (k * t)) := by
      rw [show coordZ ∘ zAxisCurve m k hm = fun u ↦ m * Real.exp (k * u) from
        funext fun u ↦ coordZ_mkH3 _ _ _ _]
      exact ((((Real.hasDerivAt_exp (k * t)).comp t ((hasDerivAt_id t).const_mul k)).const_mul
        m).congr_deriv (by ring)).deriv
    rw [hypAccel_def, hypCovDerivAlong_def, hz', hd2, deriv_zAxisCurve]
    have hz : m * Real.exp (k * t) ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
    apply ext_model <;>
      simp only [zAxisCurve, coordZ_mkH3, WithLp.zero_fst, WithLp.zero_snd, PiLp.zero_apply,
        WithLp.add_fst, WithLp.add_snd, WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst,
        WithLp.smul_snd, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        fst_e3Model_zero, fst_e3Model_one, snd_e3Model, real_inner_smul_left,
        real_inner_smul_right, inner_e3Model_left] <;>
      field_simp [hz] <;> ring
  have hN : hypNormal (zAxisCurve m k hm) = fun _ ↦ (0 : ModelH3) :=
    funext fun t ↦ by rw [hypNormal_def, hacc t, smul_zero]
  refine ⟨by rw [hypCurvature_def, hacc s, hypNorm_eq_zero], ?_⟩
  simp only [hypTorsion_def, hypCovDerivAlong_def, hN, deriv_const, smul_zero, zero_smul,
    sub_zero, WithLp.zero_snd, zero_div, inner_zero_right, add_zero, hypInner_zero_left]

/-! ### Subsection 3.2: Helices for `W = -y ∂_x + x ∂_y` (`Theorem \ref{t32}`) -/

/-- Explicit parametrization (`\eqref{w0}`) of a helix in `ℍ³` with axis
`W = -y ∂_x + x ∂_y` making angle `θ` with `W`. -/
def ellipticRotHelix (m c θ s : ℝ) (hm : 0 < m) (_hc : 0 < c) : H3 :=
  let z := m * Real.exp (Real.sin θ / Real.sqrt (1 + c ^ 2) * s)
  mkH3 (c * z * Real.cos (s * Real.cos θ / c)) (c * z * Real.sin (s * Real.cos θ / c)) z
    (mul_pos hm (Real.exp_pos _))

/-- Phase-shifted and signed parametrization (`σ ∈ {-1, 1}`) of helices with axis `W`. -/
def ellipticRotHelixGeneral (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (_hc : 0 < c) : H3 :=
  let z := m * Real.exp (σ * (Real.sin θ / Real.sqrt (1 + c ^ 2)) * s)
  mkH3 (c * z * Real.cos (φ₀ + s * Real.cos θ / c)) (c * z * Real.sin (φ₀ + s * Real.cos θ / c)) z
    (mul_pos hm (Real.exp_pos _))

theorem ellipticRotHelix_def (m c θ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    ellipticRotHelix m c θ s hm hc =
      let z := m * Real.exp (Real.sin θ / Real.sqrt (1 + c ^ 2) * s)
      mkH3 (c * z * Real.cos (s * Real.cos θ / c)) (c * z * Real.sin (s * Real.cos θ / c)) z
        (mul_pos hm (Real.exp_pos _)) := (rfl)

theorem ellipticRotHelixGeneral_def (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    ellipticRotHelixGeneral m c θ φ₀ σ s hm hc =
      let z := m * Real.exp (σ * (Real.sin θ / Real.sqrt (1 + c ^ 2)) * s)
      mkH3 (c * z * Real.cos (φ₀ + s * Real.cos θ / c))
        (c * z * Real.sin (φ₀ + s * Real.cos θ / c)) z (mul_pos hm (Real.exp_pos _)) := (rfl)

@[simp] theorem coordX_ellipticRotHelixGeneral (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    coordX (ellipticRotHelixGeneral m c θ φ₀ σ s hm hc) =
      c * (m * Real.exp (σ * (Real.sin θ / Real.sqrt (1 + c ^ 2)) * s)) *
        Real.cos (φ₀ + s * Real.cos θ / c) := coordX_mkH3 _ _ _ _

@[simp] theorem coordY_ellipticRotHelixGeneral (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    coordY (ellipticRotHelixGeneral m c θ φ₀ σ s hm hc) =
      c * (m * Real.exp (σ * (Real.sin θ / Real.sqrt (1 + c ^ 2)) * s)) *
        Real.sin (φ₀ + s * Real.cos θ / c) := coordY_mkH3 _ _ _ _

@[simp] theorem coordZ_ellipticRotHelixGeneral (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    coordZ (ellipticRotHelixGeneral m c θ φ₀ σ s hm hc) =
      m * Real.exp (σ * (Real.sin θ / Real.sqrt (1 + c ^ 2)) * s) := coordZ_mkH3 _ _ _ _

@[simp] theorem coordX_ellipticRotHelix (m c θ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    coordX (ellipticRotHelix m c θ s hm hc) =
      c * (m * Real.exp (Real.sin θ / Real.sqrt (1 + c ^ 2) * s)) *
        Real.cos (s * Real.cos θ / c) := coordX_mkH3 _ _ _ _

@[simp] theorem coordY_ellipticRotHelix (m c θ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    coordY (ellipticRotHelix m c θ s hm hc) =
      c * (m * Real.exp (Real.sin θ / Real.sqrt (1 + c ^ 2) * s)) *
        Real.sin (s * Real.cos θ / c) := coordY_mkH3 _ _ _ _

@[simp] theorem coordZ_ellipticRotHelix (m c θ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    coordZ (ellipticRotHelix m c θ s hm hc) =
      m * Real.exp (Real.sin θ / Real.sqrt (1 + c ^ 2) * s) := coordZ_mkH3 _ _ _ _

theorem ellipticRotHelix_eq_general (m c θ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    ellipticRotHelix m c θ s hm hc = ellipticRotHelixGeneral m c θ 0 1 s hm hc := by
  simp [ellipticRotHelix, ellipticRotHelixGeneral]

/-- `ellipticRotHelix m c θ` coincides with `hypRotHelix m c (π/2 - θ)`. -/
theorem ellipticRotHelix_eq_hypRotHelix (m c θ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    ellipticRotHelix m c θ s hm hc = hypRotHelix m c (Real.pi / 2 - θ) s hm hc := by
  apply ext_h3
  · simp [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  · simp [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  · simp [Real.cos_pi_div_two_sub]

/-- Replacing `θ` by `θ - π / 2` in `\eqref{h0}` with negated phase orientation (`σ = -1`)
gives `ellipticRotHelix m c θ` (`helix-space-for-arxiv.tex:346`). -/
theorem ellipticRotHelix_eq_hypRotHelixGeneral_sub_pi_div_two (m c θ s : ℝ)
    (hm : 0 < m) (hc : 0 < c) :
    ellipticRotHelix m c θ s hm hc =
      hypRotHelixGeneral m c (θ - Real.pi / 2) 0 (-1) s hm hc := by
  have hcos : Real.cos (θ - Real.pi / 2) = Real.sin θ := by
    rw [← Real.cos_neg, neg_sub, Real.cos_pi_div_two_sub]
  have hsin : Real.sin (θ - Real.pi / 2) = -Real.cos θ := by
    rw [← neg_neg (θ - Real.pi / 2), Real.sin_neg, neg_sub, Real.sin_pi_div_two_sub]
  apply ext_h3 <;> simp [hcos, hsin, neg_div]

/-- `ellipticRotHelixGeneral m c θ φ₀ σ` (`σ ∈ {-1, 1}`) coincides with
`hypRotHelixGeneral m c (π/2 - σ θ) φ₀ 1`. -/
theorem ellipticRotHelixGeneral_eq_hypRotHelixGeneral (m c θ φ₀ : ℝ)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    ellipticRotHelixGeneral m c θ φ₀ σ s hm hc =
      hypRotHelixGeneral m c (Real.pi / 2 - σ * θ) φ₀ 1 s hm hc := by
  have hcos : Real.cos (Real.pi / 2 - σ * θ) = σ * Real.sin θ := by
    rw [Real.cos_pi_div_two_sub]; rcases hσ with rfl | rfl <;> simp
  have hsin : Real.sin (Real.pi / 2 - σ * θ) = Real.cos θ := by
    rw [Real.sin_pi_div_two_sub]; rcases hσ with rfl | rfl <;> simp
  apply ext_h3
  · simp only [coordX_ellipticRotHelixGeneral, coordX_hypRotHelixGeneral, hcos, hsin]; ring_nf
  · simp only [coordY_ellipticRotHelixGeneral, coordY_hypRotHelixGeneral, hcos, hsin]; ring_nf
  · simp only [coordZ_ellipticRotHelixGeneral, coordZ_hypRotHelixGeneral, hcos]; ring_nf

/-- Smoothness (`C^n`) of `ellipticRotHelixGeneral` (`σ ∈ {-1, 1}`) in `H3`. -/
theorem contMDiff_ellipticRotHelixGeneral {n : WithTop ℕ∞} (m c θ φ₀ : ℝ)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hm : 0 < m) (hc : 0 < c) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelH3) n
      (fun s ↦ ellipticRotHelixGeneral m c θ φ₀ σ s hm hc) := by
  have heq : (fun s ↦ ellipticRotHelixGeneral m c θ φ₀ σ s hm hc) =
      (fun s ↦ hypRotHelixGeneral m c (Real.pi / 2 - σ * θ) φ₀ 1 s hm hc) :=
    funext (ellipticRotHelixGeneral_eq_hypRotHelixGeneral m c θ φ₀ hσ hm hc)
  rw [heq]
  exact contMDiff_hypRotHelixGeneral m c (Real.pi / 2 - σ * θ) φ₀ 1 hm hc

/-- `C²` regularity of `TauCeti.UpperHalfSpace.coe ∘ ellipticRotHelixGeneral` on `I`. -/
theorem contDiffOn_ellipticRotHelixGeneral (m c θ φ₀ : ℝ)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hm : 0 < m) (hc : 0 < c) (I : Set ℝ) :
    ContDiffOn ℝ 2
      (TauCeti.UpperHalfSpace.coe ∘ (fun s ↦ ellipticRotHelixGeneral m c θ φ₀ σ s hm hc)) I :=
  (contMDiff_iff_contDiff.mp (TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.mpr
    (contMDiff_ellipticRotHelixGeneral m c θ φ₀ hσ hm hc))).contDiffOn

/-- Every `ellipticRotHelixGeneral` (`σ ∈ {-1, 1}`) is parametrized by hyperbolic arc-length. -/
theorem hypNorm_deriv_ellipticRotHelixGeneral (m c θ φ₀ : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypNorm (ellipticRotHelixGeneral m c θ φ₀ σ s hm hc)
      (deriv (TauCeti.UpperHalfSpace.coe ∘
        (fun t ↦ ellipticRotHelixGeneral m c θ φ₀ σ t hm hc)) s) = 1 :=
  (hypNorm_deriv_congr' (ellipticRotHelixGeneral_eq_hypRotHelixGeneral m c θ φ₀ hσ hm hc) s).trans
    (hypNorm_deriv_hypRotHelixGeneral (σ := 1) m c (Real.pi / 2 - σ * θ) φ₀ (by simp) hm hc s)

/-- Every `ellipticRotHelix` (`\eqref{w0}`) is parametrized by hyperbolic arc-length. -/
theorem hypNorm_deriv_ellipticRotHelix (m c θ : ℝ) (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypNorm (ellipticRotHelix m c θ s hm hc)
      (deriv (TauCeti.UpperHalfSpace.coe ∘ (fun t ↦ ellipticRotHelix m c θ t hm hc)) s) = 1 :=
  (hypNorm_deriv_congr' (ellipticRotHelix_eq_general m c θ · hm hc) s).trans
    (hypNorm_deriv_ellipticRotHelixGeneral m c θ 0 (by simp) hm hc s)

/-- The elliptic rotation Killing field `W = -y ∂_x + x ∂_y` has constant hyperbolic length `c`
along `ellipticRotHelixGeneral`. -/
theorem hypNorm_hypFieldWModel_ellipticRotHelixGeneral (m c θ φ₀ σ s : ℝ) (hm : 0 < m)
    (hc : 0 < c) :
    hypNorm (ellipticRotHelixGeneral m c θ φ₀ σ s hm hc)
      (hypFieldWModel (ellipticRotHelixGeneral m c θ φ₀ σ s hm hc)) = c := by
  refine (sq_eq_sq₀ (hypNorm_nonneg _ _) hc.le).mp ?_
  rw [← hypInner_self, hypInner_hypFieldWModel_self, coordX_ellipticRotHelixGeneral,
    coordY_ellipticRotHelixGeneral, coordZ_ellipticRotHelixGeneral]
  set z := m * Real.exp (σ * (Real.sin θ / Real.sqrt (1 + c ^ 2)) * s)
  have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
  field_simp [hz]
  exact Real.cos_sq_add_sin_sq _

/-- `ellipticRotHelixGeneral` (`σ ∈ {-1, 1}`) is a general helix on `I` with axis `W` and
angle `θ`. -/
theorem isHypGeneralHelixOn_ellipticRotHelixGeneral (m c θ φ₀ : ℝ)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hm : 0 < m) (hc : 0 < c) (I : Set ℝ) :
    IsHypGeneralHelixOn (fun s ↦ ellipticRotHelixGeneral m c θ φ₀ σ s hm hc)
      hypFieldWModel I θ := by
  rw [isHypGeneralHelixOn_iff]
  refine ⟨contDiffOn_ellipticRotHelixGeneral m c θ φ₀ hσ hm hc I,
    fun s _ ↦ hypNorm_deriv_ellipticRotHelixGeneral m c θ φ₀ hσ hm hc s,
    ⟨c, hc.le, fun s _ ↦ hypNorm_hypFieldWModel_ellipticRotHelixGeneral m c θ φ₀ σ s hm hc⟩,
    fun s _ ↦ ?_⟩
  rw [hypNorm_hypFieldWModel_ellipticRotHelixGeneral, hypInner_hypFieldWModel]
  let α := σ * (Real.sin θ / Real.sqrt (1 + c ^ 2))
  let β := Real.cos θ / c
  have hderiv : deriv (TauCeti.UpperHalfSpace.coe ∘
      (fun t ↦ ellipticRotHelixGeneral m c θ φ₀ σ t hm hc)) s =
      mkModel
        (α * (c * (m * Real.exp (α * s)) * Real.cos (φ₀ + s * β)) -
          β * (c * (m * Real.exp (α * s)) * Real.sin (φ₀ + s * β)))
        (α * (c * (m * Real.exp (α * s)) * Real.sin (φ₀ + s * β)) +
          β * (c * (m * Real.exp (α * s)) * Real.cos (φ₀ + s * β)))
        (α * (m * Real.exp (α * s))) := by
    have hz : HasDerivAt (fun t ↦ m * Real.exp (α * t)) (α * (m * Real.exp (α * s))) s :=
      (((Real.hasDerivAt_exp (α * s)).comp s ((hasDerivAt_id s).const_mul α)).const_mul
        m).congr_deriv (by ring)
    have harg : HasDerivAt (fun t : ℝ ↦ φ₀ + t * β) β s := by
      simpa using ((hasDerivAt_id s).mul_const β).const_add φ₀
    have hc_d : HasDerivAt (fun t ↦ Real.cos (φ₀ + t * β)) (-Real.sin (φ₀ + s * β) * β) s :=
      ((Real.hasDerivAt_cos _).comp s harg).congr_deriv (by ring)
    have hs_d : HasDerivAt (fun t ↦ Real.sin (φ₀ + t * β)) (Real.cos (φ₀ + s * β) * β) s :=
      ((Real.hasDerivAt_sin _).comp s harg).congr_deriv (by ring)
    have hcoe : TauCeti.UpperHalfSpace.coe ∘
        (fun t ↦ ellipticRotHelixGeneral m c θ φ₀ σ t hm hc) =
        fun t ↦ mkModel
          (c * (m * Real.exp (α * t)) * Real.cos (φ₀ + t * β))
          (c * (m * Real.exp (α * t)) * Real.sin (φ₀ + t * β))
          (m * Real.exp (α * t)) := funext fun t ↦ by
      rw [Function.comp_apply, ← mkModel_coord]
      apply ext_model
      · rw [fst_mkModel_zero, fst_mkModel_zero, coordX_ellipticRotHelixGeneral]
        dsimp only [α, β]; rw [mul_div_assoc]
      · rw [fst_mkModel_one, fst_mkModel_one, coordY_ellipticRotHelixGeneral]
        dsimp only [α, β]; rw [mul_div_assoc]
      · rw [snd_mkModel, snd_mkModel, coordZ_ellipticRotHelixGeneral]
    rw [hcoe]
    exact (hasDerivAt_mkModel' ((hz.const_mul c).mul hc_d) ((hz.const_mul c).mul hs_d)
      hz).congr_deriv (ext_model (by simp; ring) (by simp; ring) (by simp)) |>.deriv
  rw [hderiv, fst_mkModel_zero, fst_mkModel_one, coordX_ellipticRotHelixGeneral,
    coordY_ellipticRotHelixGeneral, coordZ_ellipticRotHelixGeneral]
  set z := m * Real.exp (α * s)
  have hz : z ≠ 0 := (mul_pos hm (Real.exp_pos _)).ne'
  dsimp only [α, β]
  field_simp [hz, hc.ne']
  linear_combination Real.cos θ * Real.sqrt (1 + c ^ 2) *
    Real.cos_sq_add_sin_sq ((c * φ₀ + s * Real.cos θ) / c)

/-- `ellipticRotHelix` (`\eqref{w0}`) is a general helix on `Set.univ` with axis `W` and
angle `θ`. -/
theorem isHypGeneralHelixOn_ellipticRotHelix (m c θ : ℝ) (hm : 0 < m) (hc : 0 < c) :
    IsHypGeneralHelixOn (fun s ↦ ellipticRotHelix m c θ s hm hc) hypFieldWModel Set.univ θ :=
  (isHypGeneralHelixOn_congr' (ellipticRotHelix_eq_general m c θ · hm hc)).mpr
    (isHypGeneralHelixOn_ellipticRotHelixGeneral m c θ 0 (by simp) hm hc Set.univ)

/-- Hyperbolic curvature `κ = (c² + cos² θ) / (c √(1 + c²))` (`\eqref{h00}`) of
`ellipticRotHelixGeneral`. -/
theorem hypCurvature_ellipticRotHelixGeneral (m c θ φ₀ : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypCurvature (fun t ↦ ellipticRotHelixGeneral m c θ φ₀ σ t hm hc) s =
      (c ^ 2 + Real.cos θ ^ 2) / (c * Real.sqrt (1 + c ^ 2)) := by
  have hsin : Real.sin (Real.pi / 2 - σ * θ) = Real.cos θ := by
    rw [Real.sin_pi_div_two_sub]; rcases hσ with rfl | rfl <;> simp
  rw [hypCurvature_congr' (ellipticRotHelixGeneral_eq_hypRotHelixGeneral m c θ φ₀ hσ hm hc) s,
    hypCurvature_hypRotHelixGeneral (σ := 1) m c (Real.pi / 2 - σ * θ) φ₀ (by simp) hm hc s, hsin]

/-- Hyperbolic curvature `κ = (c² + cos² θ) / (c √(1 + c²))` (`\eqref{h00}`) of
`ellipticRotHelix` (`\eqref{w0}`). -/
theorem hypCurvature_ellipticRotHelix (m c θ : ℝ) (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypCurvature (fun t ↦ ellipticRotHelix m c θ t hm hc) s =
      (c ^ 2 + Real.cos θ ^ 2) / (c * Real.sqrt (1 + c ^ 2)) :=
  (hypCurvature_congr' (ellipticRotHelix_eq_general m c θ · hm hc) s).trans
    (hypCurvature_ellipticRotHelixGeneral m c θ 0 (by simp) hm hc s)

/-- Hyperbolic torsion `τ = σ sin θ cos θ / (c √(1 + c²))` of
`ellipticRotHelixGeneral` (`σ ∈ {-1, 1}`). -/
theorem hypTorsion_ellipticRotHelixGeneral (m c θ φ₀ : ℝ) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    hypTorsion (fun t ↦ ellipticRotHelixGeneral m c θ φ₀ σ t hm hc) s =
      σ * (Real.sin θ * Real.cos θ / (c * Real.sqrt (1 + c ^ 2))) := by
  have hcos : Real.cos (Real.pi / 2 - σ * θ) = σ * Real.sin θ := by
    rw [Real.cos_pi_div_two_sub]; rcases hσ with rfl | rfl <;> simp
  have hsin : Real.sin (Real.pi / 2 - σ * θ) = Real.cos θ := by
    rw [Real.sin_pi_div_two_sub]; rcases hσ with rfl | rfl <;> simp
  rw [hypTorsion_congr' (ellipticRotHelixGeneral_eq_hypRotHelixGeneral m c θ φ₀ hσ hm hc) s,
    hypTorsion_hypRotHelixGeneral (σ := 1) m c (Real.pi / 2 - σ * θ) φ₀ (by simp) hm hc s,
    hcos, hsin]; ring

/-- Hyperbolic torsion `τ = sin θ cos θ / (c √(1 + c²))` of `ellipticRotHelix` (`\eqref{w0}`),
with `- sin θ cos θ / (c √(1 + c²))` (`\eqref{h00}`) under the opposite binormal orientation
`-hypBinormal`. -/
theorem hypTorsion_ellipticRotHelix (m c θ : ℝ) (hm : 0 < m) (hc : 0 < c) (s : ℝ) :
    let γ : ℝ → H3 := fun t ↦ ellipticRotHelix m c θ t hm hc
    hypTorsion γ s = Real.sin θ * Real.cos θ / (c * Real.sqrt (1 + c ^ 2)) ∧
      hypInner (γ s) (hypCovDerivAlong γ (hypNormal γ) s) (-hypBinormal γ s) =
        -(Real.sin θ * Real.cos θ / (c * Real.sqrt (1 + c ^ 2))) := by
  dsimp only
  have hτ : hypTorsion (fun t ↦ ellipticRotHelix m c θ t hm hc) s =
      Real.sin θ * Real.cos θ / (c * Real.sqrt (1 + c ^ 2)) :=
    (hypTorsion_congr' (ellipticRotHelix_eq_general m c θ · hm hc) s).trans
      (by rw [hypTorsion_ellipticRotHelixGeneral m c θ 0 (by simp) hm hc s, one_mul])
  refine ⟨hτ, ?_⟩
  rw [hypInner_neg_right]; congr 1; rw [hypTorsion_def] at hτ; exact hτ

/-- Every `ellipticRotHelixGeneral` lies on the Killing cylinder `C_c` (`x² + y² = c² z²`). -/
theorem ellipticRotHelixGeneral_mem_killingCylinder (m c θ φ₀ σ s : ℝ) (hm : 0 < m) (hc : 0 < c) :
    ellipticRotHelixGeneral m c θ φ₀ σ s hm hc ∈ hypKillingCylinder c := by
  simp only [mem_hypKillingCylinder_iff, coordX_ellipticRotHelixGeneral,
    coordY_ellipticRotHelixGeneral, coordZ_ellipticRotHelixGeneral]
  set z := m * Real.exp (σ * (Real.sin θ / Real.sqrt (1 + c ^ 2)) * s)
  linear_combination c ^ 2 * z ^ 2 * Real.cos_sq_add_sin_sq (φ₀ + s * Real.cos θ / c)

/-- Every `ellipticRotHelixGeneral` (`σ ∈ {-1, 1}`) is a geodesic in the Killing cylinder `C_c`. -/
theorem isGeodesicInImplicitSurfaceOn_ellipticRotHelixGeneral (m c θ φ₀ : ℝ)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hm : 0 < m) (hc : 0 < c) (I : Set ℝ) :
    IsGeodesicInImplicitSurfaceOn (fun s ↦ ellipticRotHelixGeneral m c θ φ₀ σ s hm hc)
      (hypKillingCylinderFn c) I :=
  (isGeodesic_congr' (ellipticRotHelixGeneral_eq_hypRotHelixGeneral m c θ φ₀ hσ hm hc)).mpr
    (isGeodesicInImplicitSurfaceOn_hypRotHelixGeneral (σ := 1) m c (Real.pi / 2 - σ * θ) φ₀
      (by simp) hm hc I)

/-- Every `ellipticRotHelix` (`\eqref{w0}`) is a geodesic in the Killing cylinder `C_c`. -/
theorem isGeodesicInImplicitSurfaceOn_ellipticRotHelix (m c θ : ℝ) (hm : 0 < m) (hc : 0 < c) :
    IsGeodesicInImplicitSurfaceOn (fun s ↦ ellipticRotHelix m c θ s hm hc)
      (hypKillingCylinderFn c) Set.univ :=
  (isGeodesic_congr' (ellipticRotHelix_eq_hypRotHelix m c θ · hm hc)).mpr
    (isGeodesicInImplicitSurfaceOn_hypRotHelix m c (Real.pi / 2 - θ) hm hc)

/-- **Theorem `\ref{t32}` (Forward classification)**: a `C²` general helix `γ` on `(a, b)` (`a < b`)
with axis `W = -y ∂_x + x ∂_y` and angle `θ` either lies on the `z`-axis `{x = 0, y = 0}` or
agrees on `(a, b)` with `ellipticRotHelixGeneral m c θ φ₀ σ` for some `m > 0`, `c > 0`, `φ₀ : ℝ`,
and `σ ∈ {-1, 1}`. -/
theorem theorem_t32_classification {γ : ℝ → H3} {a b θ : ℝ} (hab : a < b)
    (hhel : IsHypGeneralHelixOn γ hypFieldWModel (Ioo a b) θ) :
    (∀ s ∈ Ioo a b, coordX (γ s) = 0 ∧ coordY (γ s) = 0) ∨
      ∃ (m c φ₀ σ : ℝ) (hm : 0 < m) (hc : 0 < c), σ ∈ ({-1, 1} : Set ℝ) ∧
        ∀ s ∈ Ioo a b, γ s = ellipticRotHelixGeneral m c θ φ₀ σ s hm hc := by
  rw [isHypGeneralHelixOn_iff] at hhel
  rcases hhel with ⟨hcd, hspd, ⟨c, hc0, hc_norm⟩, hang⟩
  let x : ℝ → ℝ := coordX ∘ γ; let y : ℝ → ℝ := coordY ∘ γ; let z : ℝ → ℝ := coordZ ∘ γ
  have hdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s := fun s hs ↦
    (hcd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
  have hxy_c : ∀ s ∈ Ioo a b, coordX (γ s) ^ 2 + coordY (γ s) ^ 2 = c ^ 2 * coordZ (γ s) ^ 2 :=
    fun s hs ↦ by
      have h1 : hypInner (γ s) (hypFieldWModel (γ s)) (hypFieldWModel (γ s)) = c ^ 2 := by
        rw [hypInner_self, hc_norm s hs]
      rw [hypInner_hypFieldWModel_self] at h1
      have hz : coordZ (γ s) ≠ 0 := coordZ_ne_zero (γ s); field_simp [hz] at h1; linarith
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · left; intro s hs; have h0 := hxy_c s hs; norm_num at h0
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x s)]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y s)])⟩
  · right
    have hrot_ode : ∀ s ∈ Ioo a b,
        -coordY (γ s) * deriv (coordX ∘ γ) s + coordX (γ s) * deriv (coordY ∘ γ) s =
          c ^ 2 * (Real.cos θ / c) * coordZ (γ s) ^ 2 := fun s hs ↦ by
      have ha := hang s hs
      rw [hc_norm s hs, hypInner_hypFieldWModel, deriv_coe_eq_mkModel' (hdiff s hs),
        fst_mkModel_zero, fst_mkModel_one] at ha
      have hz : coordZ (γ s) ≠ 0 := coordZ_ne_zero (γ s); field_simp [hz] at ha
      field_simp [hc_pos.ne']; ring_nf at ha ⊢; linarith
    have hpos1c : (0 : ℝ) < 1 + c ^ 2 := by positivity
    have h1c : (Real.sqrt (1 + c ^ 2)) ^ 2 = 1 + c ^ 2 := Real.sq_sqrt hpos1c.le
    let q : ℝ → ℝ := fun s ↦ deriv z s / z s
    have hq_sq : ∀ s ∈ Ioo a b, q s ^ 2 = (Real.sin θ / Real.sqrt (1 + c ^ 2)) ^ 2 := fun s hs ↦ by
      have hz : z s ≠ 0 := coordZ_ne_zero (γ s)
      have hspd_xyz : deriv x s ^ 2 + deriv y s ^ 2 + deriv z s ^ 2 = z s ^ 2 :=
        speed_sq_of_hypNorm_one' (hdiff s hs) (hspd s hs)
      have hid : (-y s * deriv x s + x s * deriv y s) ^ 2 +
          (x s * deriv x s + y s * deriv y s) ^ 2 =
          (x s ^ 2 + y s ^ 2) * (deriv x s ^ 2 + deriv y s ^ 2) := by ring
      have hrot' : -y s * deriv x s + x s * deriv y s = c * z s ^ 2 * Real.cos θ := by
        have hr := hrot_ode s hs
        change -y s * deriv x s + x s * deriv y s = c ^ 2 * (Real.cos θ / c) * z s ^ 2 at hr
        field_simp [hc_pos.ne'] at hr; linarith
      have horth : x s * deriv x s + y s * deriv y s = c ^ 2 * z s * deriv z s :=
        horth_of_cone' hs (hdiff s hs) hxy_c
      have hxy : x s ^ 2 + y s ^ 2 = c ^ 2 * z s ^ 2 := hxy_c s hs
      rw [horth, hrot', hxy] at hid
      have hdz2 : (1 + c ^ 2) * deriv z s ^ 2 = Real.sin θ ^ 2 * z s ^ 2 := by
        have hsub : c ^ 2 * z s ^ 2 * ((1 + c ^ 2) * deriv z s ^ 2 - Real.sin θ ^ 2 * z s ^ 2) =
            c ^ 2 * z s ^ 4 * (1 - Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
          linear_combination hid + c ^ 2 * z s ^ 2 * hspd_xyz
        have hmul :
            c ^ 2 * z s ^ 2 * ((1 + c ^ 2) * deriv z s ^ 2 - Real.sin θ ^ 2 * z s ^ 2) = 0 := by
          rw [hsub]; linear_combination -c ^ 2 * z s ^ 4 * Real.sin_sq_add_cos_sq θ
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
          (mul_ne_zero (pow_ne_zero 2 hc_pos.ne') (pow_ne_zero 2 hz)))
      dsimp [q]; rw [div_pow, div_pow, h1c]; field_simp [hz, hpos1c.ne']; linarith
    have hq_cont : ContinuousOn q (Ioo a b) :=
      (continuousOn_deriv_coordZ' hcd).div
        (comp_projZ' γ ▸ projZ'.continuous.comp_continuousOn hcd.continuousOn :
          ContinuousOn (coordZ ∘ γ) (Ioo a b))
        fun s _ ↦ coordZ_ne_zero (γ s)
    obtain ⟨σ, hσ, hq_eq⟩ := eq_const_of_sq_eq_sq_on_Ioo' hab hq_cont hq_sq
    have hdz_ode : ∀ s ∈ Ioo a b,
        deriv (coordZ ∘ γ) s = (σ * (Real.sin θ / Real.sqrt (1 + c ^ 2))) * coordZ (γ s) :=
      fun s hs ↦ (div_eq_iff (coordZ_ne_zero (γ s))).1 (hq_eq s hs)
    obtain ⟨m, hm, φ₀, hparam⟩ := cone_curve_param_on_Ioo' hab hc_pos hdiff hxy_c hdz_ode hrot_ode
    refine ⟨m, c, φ₀, σ, hm, hc_pos, hσ, fun s hs ↦ ?_⟩
    rw [hparam s hs]
    apply ext_h3 <;> simp only [ellipticRotHelixGeneral, coordX_mkH3, coordY_mkH3, coordZ_mkH3]
    · congr 1; congr 1; ring
    · congr 1; congr 1; ring

/-- **Theorem `\ref{t32}` (Equivalence)**: a unit-speed `C²` curve `γ` on `(a, b)` (`a < b`) is a
general helix with axis `W = -y ∂_x + x ∂_y` and angle `θ` if and only if either `γ` lies on the
`z`-axis `{x = 0, y = 0}` or `γ` agrees on `(a, b)` with `ellipticRotHelixGeneral m c θ φ₀ σ`. -/
theorem theorem_t32 {γ : ℝ → H3} {a b θ : ℝ} (hab : a < b)
    (hcd : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) (Ioo a b))
    (hspd : ∀ s ∈ Ioo a b, hypNorm (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) = 1) :
    IsHypGeneralHelixOn γ hypFieldWModel (Ioo a b) θ ↔
      (∀ s ∈ Ioo a b, coordX (γ s) = 0 ∧ coordY (γ s) = 0) ∨
        ∃ (m c φ₀ σ : ℝ) (hm : 0 < m) (hc : 0 < c), σ ∈ ({-1, 1} : Set ℝ) ∧
          ∀ s ∈ Ioo a b, γ s = ellipticRotHelixGeneral m c θ φ₀ σ s hm hc := by
  refine ⟨theorem_t32_classification hab, fun h ↦ ?_⟩
  rcases h with hxy0 | ⟨m, c, φ₀, σ, hm, hc, hσ, heq⟩
  · rw [isHypGeneralHelixOn_iff]
    have hW0 : ∀ s ∈ Ioo a b, hypFieldWModel (γ s) = 0 := fun s hs ↦ by
      obtain ⟨hx0, hy0⟩ := hxy0 s hs; rw [hypFieldWModel_def]
      exact ext_model (by rw [fst_mkModel_zero, hy0, neg_zero]; rfl)
        (by rw [fst_mkModel_one, hx0]; rfl) (by rw [snd_mkModel]; rfl)
    exact ⟨hcd, hspd, ⟨0, le_rfl, fun s hs ↦ by simp [hW0 s hs]⟩,
      fun s hs ↦ by simp [hW0 s hs]⟩
  · exact isHypGeneralHelixOn_congr_Ioo'
      (isHypGeneralHelixOn_ellipticRotHelixGeneral m c θ φ₀ hσ hm hc (Ioo a b)) heq

/-- **Theorem `\ref{t32}` (Complete bundled statement)**: a curve `γ` on `(a, b)` (`a < b`) is a
general helix with axis `W = -y ∂_x + x ∂_y` and angle `θ` only if either `γ` lies on the `z`-axis
with `γ(s) = (0, 0, m e^{σ s})` (`σ ∈ {-1, 1}`) and `κ = τ = 0`, or `γ` agrees on `(a, b)` with
`ellipticRotHelixGeneral m c θ φ₀ σ` (`σ ∈ {-1, 1}`) having curvature and torsion `\eqref{h00}`,
lying in the Killing cylinder `C_c`, and forming a geodesic in `C_c`. -/
theorem theorem_t32_full {γ : ℝ → H3} {a b θ : ℝ} (hab : a < b)
    (hhel : IsHypGeneralHelixOn γ hypFieldWModel (Ioo a b) θ) :
    ((∀ s ∈ Ioo a b, coordX (γ s) = 0 ∧ coordY (γ s) = 0) ∧
        (∃ (m σ : ℝ) (hm : 0 < m), σ ∈ ({-1, 1} : Set ℝ) ∧ ∀ s ∈ Ioo a b,
          γ s = mkH3 0 0 (m * Real.exp (σ * s)) (mul_pos hm (Real.exp_pos _))) ∧
        ∀ s ∈ Ioo a b, hypCurvature γ s = 0 ∧ hypTorsion γ s = 0) ∨
      ∃ (m c φ₀ σ : ℝ) (hm : 0 < m) (hc : 0 < c), σ ∈ ({-1, 1} : Set ℝ) ∧
        (∀ s ∈ Ioo a b, γ s = ellipticRotHelixGeneral m c θ φ₀ σ s hm hc) ∧
        (∀ s ∈ Ioo a b, hypCurvature γ s =
          (c ^ 2 + Real.cos θ ^ 2) / (c * Real.sqrt (1 + c ^ 2))) ∧
        (∀ s ∈ Ioo a b, hypTorsion γ s =
          σ * (Real.sin θ * Real.cos θ / (c * Real.sqrt (1 + c ^ 2)))) ∧
        (∀ s ∈ Ioo a b, γ s ∈ hypKillingCylinder c) ∧
        IsGeodesicInImplicitSurfaceOn γ (hypKillingCylinderFn c) (Ioo a b) := by
  rcases theorem_t32_classification hab hhel with
    hxy0 | ⟨m, c, φ₀, σ, hm, hc, hσ, heq⟩
  · left
    have hcd := ((isHypGeneralHelixOn_iff _ _ _ _).mp hhel).1
    have hspd := ((isHypGeneralHelixOn_iff _ _ _ _).mp hhel).2.1
    have hdiff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ (TauCeti.UpperHalfSpace.coe ∘ γ) s :=
      fun s hs ↦ (hcd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
    have hderiv0 : ∀ {g : ℝ → ℝ}, (∀ t ∈ Ioo a b, g t = 0) → ∀ s ∈ Ioo a b, deriv g s = 0 :=
      fun hg s hs ↦ ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hg)).deriv
    let q : ℝ → ℝ := fun s ↦ deriv (coordZ ∘ γ) s / coordZ (γ s)
    have hq_sq : ∀ s ∈ Ioo a b, q s ^ 2 = (1 : ℝ) ^ 2 := fun s hs ↦ by
      have hz : coordZ (γ s) ≠ 0 := coordZ_ne_zero (γ s)
      have hspd_xyz := speed_sq_of_hypNorm_one' (hdiff s hs) (hspd s hs)
      rw [hderiv0 (g := coordX ∘ γ) (fun t ht ↦ (hxy0 t ht).1) s hs,
        hderiv0 (g := coordY ∘ γ) (fun t ht ↦ (hxy0 t ht).2) s hs] at hspd_xyz
      dsimp only [q]; rw [div_pow, one_pow, div_eq_one_iff_eq (pow_ne_zero 2 hz)]; linarith
    have hq_cont : ContinuousOn q (Ioo a b) :=
      (continuousOn_deriv_coordZ' hcd).div
        (comp_projZ' γ ▸ projZ'.continuous.comp_continuousOn hcd.continuousOn :
          ContinuousOn (coordZ ∘ γ) (Ioo a b))
        fun s _ ↦ coordZ_ne_zero (γ s)
    obtain ⟨σ, hσ, hq_eq⟩ := eq_const_of_sq_eq_sq_on_Ioo' hab hq_cont hq_sq
    have hz_ode : ∀ s ∈ Ioo a b, HasDerivAt (coordZ ∘ γ) (σ * (coordZ ∘ γ) s) s :=
      fun s hs ↦ by
        refine (hasDerivAt_coordZ' (hdiff s hs)).congr_deriv ?_
        rw [← (hasDerivAt_coordZ' (hdiff s hs)).deriv, Function.comp_apply]
        exact (div_eq_iff (coordZ_ne_zero (γ s))).1 (by simpa only [q, mul_one] using hq_eq s hs)
    obtain ⟨m, hm, hz_sol⟩ := exp_ode_on_Ioo' (z := coordZ ∘ γ) (k := σ) hab hz_ode
      (fun s _ ↦ coordZ_pos (γ s))
    have heq : ∀ s ∈ Ioo a b, γ s = zAxisCurve m σ hm s := fun s hs ↦
      ext_h3 (by simp [zAxisCurve, (hxy0 s hs).1]) (by simp [zAxisCurve, (hxy0 s hs).2])
        (by rw [zAxisCurve, coordZ_mkH3]; exact hz_sol s hs)
    refine ⟨hxy0, ⟨m, σ, hm, hσ, heq⟩, fun s hs ↦ ?_⟩
    have hev := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq
    exact ⟨(hypCurvature_congr_of_eventuallyEq' hev).trans
        (hypCurvature_torsion_zAxisCurve_eq_zero m σ s hm).1,
      (hypTorsion_congr_of_eventuallyEq' hev).trans
        (hypCurvature_torsion_zAxisCurve_eq_zero m σ s hm).2⟩
  · right
    refine ⟨m, c, φ₀, σ, hm, hc, hσ, heq, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, ?_⟩
    · exact (hypCurvature_congr_of_eventuallyEq'
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq)).trans
        (hypCurvature_ellipticRotHelixGeneral m c θ φ₀ hσ hm hc s)
    · exact (hypTorsion_congr_of_eventuallyEq'
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) heq)).trans
        (hypTorsion_ellipticRotHelixGeneral m c θ φ₀ hσ hm hc s)
    · rw [heq s hs]; exact ellipticRotHelixGeneral_mem_killingCylinder m c θ φ₀ σ s hm hc
    · exact isGeodesicInImplicitSurfaceOn_congr_Ioo'
        (isGeodesicInImplicitSurfaceOn_ellipticRotHelixGeneral m c θ φ₀ hσ hm hc (Ioo a b)) heq

/-- **Theorem `\ref{t32}` (Full equivalence with geometric invariants)**. -/
theorem theorem_t32_full_iff {γ : ℝ → H3} {a b θ : ℝ} (hab : a < b) :
    IsHypGeneralHelixOn γ hypFieldWModel (Ioo a b) θ ↔
      ((∀ s ∈ Ioo a b, coordX (γ s) = 0 ∧ coordY (γ s) = 0) ∧
          (∃ (m σ : ℝ) (hm : 0 < m), σ ∈ ({-1, 1} : Set ℝ) ∧ ∀ s ∈ Ioo a b,
            γ s = mkH3 0 0 (m * Real.exp (σ * s)) (mul_pos hm (Real.exp_pos _))) ∧
          ∀ s ∈ Ioo a b, hypCurvature γ s = 0 ∧ hypTorsion γ s = 0) ∨
        ∃ (m c φ₀ σ : ℝ) (hm : 0 < m) (hc : 0 < c), σ ∈ ({-1, 1} : Set ℝ) ∧
          (∀ s ∈ Ioo a b, γ s = ellipticRotHelixGeneral m c θ φ₀ σ s hm hc) ∧
          (∀ s ∈ Ioo a b, hypCurvature γ s =
            (c ^ 2 + Real.cos θ ^ 2) / (c * Real.sqrt (1 + c ^ 2))) ∧
          (∀ s ∈ Ioo a b, hypTorsion γ s =
            σ * (Real.sin θ * Real.cos θ / (c * Real.sqrt (1 + c ^ 2)))) ∧
          (∀ s ∈ Ioo a b, γ s ∈ hypKillingCylinder c) ∧
          IsGeodesicInImplicitSurfaceOn γ (hypKillingCylinderFn c) (Ioo a b) := by
  refine ⟨theorem_t32_full hab, fun h ↦ ?_⟩
  rcases h with ⟨hxy0, ⟨m, σ, hm, hσ, heq⟩, _⟩ | ⟨m, c, φ₀, σ, hm, hc, hσ, heq, _⟩
  · have hcd_z : ContDiffOn ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ γ) (Ioo a b) := by
      have h0 : ContDiff ℝ 2 (TauCeti.UpperHalfSpace.coe ∘ zAxisCurve m σ hm) := by
        rw [coe_zAxisCurve]
        exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).smul
          contDiff_const
      exact h0.contDiffOn.congr fun s hs ↦ by
        simp only [Function.comp_apply, heq s hs, zAxisCurve]
    have hspd : ∀ s ∈ Ioo a b,
        hypNorm (γ s) (deriv (TauCeti.UpperHalfSpace.coe ∘ γ) s) = 1 := fun s hs ↦ by
      rw [heq s hs, deriv_eq_of_eqOn_Ioo' hs heq]; exact hypNorm_deriv_zAxisCurve m hσ hm s
    exact (theorem_t32 hab hcd_z hspd).mpr (Or.inl hxy0)
  · exact isHypGeneralHelixOn_congr_Ioo'
      (isHypGeneralHelixOn_ellipticRotHelixGeneral m c θ φ₀ hσ hm hc (Ioo a b)) heq

end Papers.arxiv_2507_12861
end
end
