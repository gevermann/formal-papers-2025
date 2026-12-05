module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Svetlik, "A Strengthening of the
   Harnack Inequality", arXiv:2501.09880 (v1), https://arxiv.org/abs/2501.09880. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Length
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Hyperbolic Density, Curve-Length Distance, and the Schwarz–Pick Lemma

This module formalizes the geometric function theory foundations from Section 1 of Marek Svetlik,
"A Strengthening of the Harnack Inequality", `arXiv:2501.09880v1`, under standard Lean axioms.

Given a simply connected proper open subset $\Omega \subset \mathbb{C}$ (called a hyperbolic
domain in the source paper), the Riemann mapping theorem provides a conformal isomorphism
$\phi : \Omega \to \mathbb{U}$ onto the open unit disc
$\mathbb{U} = \{z \in \mathbb{C} : |z| < 1\}$. Pulling back the curvature $-1$ density
$\rho_{\mathbb{U}}(z) = 2 / (1 - |z|^2)$ defines a canonical conformal density
$\rho_\Omega(z) = \rho_{\mathbb{U}}(\phi(z)) |\phi'(z)|$ independent of the choice of $\phi$.
Integrating $\rho_\Omega$ along $C^1$ curves defines the hyperbolic distance
$d_\Omega(z_1, z_2) = \inf_\gamma \int_\gamma \rho_\Omega(z)\,|dz|$, turning $(\Omega, d_\Omega)$
into a metric space on which holomorphic maps contract both $\rho_\Omega$ and $d_\Omega$ and
conformal isomorphisms act as metric isometries.

## Main declarations

* `Papers.arxiv_2501_09880.IsConformalIso`: conformal isomorphism (holomorphic bijection) between
  subsets of $\mathbb{C}$, with composition, nonvanishing derivative, and holomorphic inverse API.
* `Papers.arxiv_2501_09880.discAut`: the disc automorphism $\varphi_c(z) = (z + c)/(1 + \bar c z)$
  together with its boundary degeneration $\varphi_1(z) = 1$ on $\mathbb{U}$.
* `Papers.arxiv_2501_09880.rightHalfPlane`, `Papers.arxiv_2501_09880.upperHalfPlaneSet`,
  `Papers.arxiv_2501_09880.IsSimplyConnectedHyperbolicDomain`: standard half-planes, hyperbolic
  domains, Riemann mapping existence, and the Cayley transforms `cayleyToDisc` and
  `cayleyToRightHalfPlane`.
* `Papers.arxiv_2501_09880.unitDiscDensity`, `Papers.arxiv_2501_09880.hyperbolicDensity`:
  hyperbolic density $\rho_\Omega$, independence of the conformal chart, positivity, and explicit
  formulas $\rho_{\mathbb{U}}(z) = 2/(1 - |z|^2)$ and $\rho_{\mathbb{K}}(z) = 1/\mathrm{Re}\,z$.
* `Papers.arxiv_2501_09880.IsC1CurveIn`, `Papers.arxiv_2501_09880.hyperbolicDist`,
  `Papers.arxiv_2501_09880.HyperbolicDomainSpace`: $C^1$ curve-length hyperbolic distance
  $d_\Omega$, attainment of the infimum, identification with $2 \cdot \mathrm{artanh}$ of the
  pseudo-hyperbolic distance on charts, closed forms on $\mathbb{U}$ and $\mathbb{K}$, and the
  `MetricSpace` instance.
* `Papers.arxiv_2501_09880.schwarz_pick_density`, `Papers.arxiv_2501_09880.schwarz_pick_dist`,
  `Papers.arxiv_2501_09880.IsConformalIso.toHyperbolicIsometryEquiv`: infinitesimal and
  integrated Schwarz–Pick inequalities across hyperbolic domains, equality for conformal
  isomorphisms, and the induced `IsometryEquiv`.

## Source correspondence

* `main.tex` lines 91–96: disc automorphisms $\varphi_c$ (`discAut`) and $\varphi_1 \equiv 1$ on
  $\mathbb{U}$ (`discAut_one_of_mem_ball`, `isConformalIso_discAut`).
* `main.tex` lines 120–133: unit-disc density $\rho_{\mathbb{U}}$ (`unitDiscDensity`), hyperbolic
  domains and $\rho_\Omega$ (`IsSimplyConnectedHyperbolicDomain`, `hyperbolicDensity`,
  `hyperbolicDensity_eq_of_isConformalIso`), Cayley map $\psi(z) = (z - 1)/(z + 1)$
  (`cayleyToDisc`), and $\rho_{\mathbb{K}}(z) = 1/\mathrm{Re}\,z$
  (`hyperbolicDensity_rightHalfPlane`).
* `main.tex` lines 135–143: $C^1$ curve-length hyperbolic distance $d_\Omega$ (`IsC1CurveIn`,
  `hyperbolicDist`) and closed forms
  $d_{\mathbb{U}}(z, 0) = \log((1+|z|)/(1-|z|)) = 2\,\mathrm{artanh}\,|z|$
  (`hyperbolicDist_ball_zero_right`).
* `main.tex` lines 145–154, equations `\label{SchwarzPickInequality1}` and
  `\label{SchwarzPickInequality2}`: Schwarz–Pick inequalities (`schwarz_pick_density`,
  `schwarz_pick_dist`) and conformal isometries (`hyperbolicDensity_comp_eq_of_isConformalIso`,
  `hyperbolicDist_map_eq_of_isConformalIso`, `IsConformalIso.toHyperbolicIsometryEquiv`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_09880

/-! ### Conformal Isomorphisms and Unit-Disc Automorphisms -/

/-- A conformal isomorphism from `Ω₁` onto `Ω₂` is a complex-differentiable bijection from `Ω₁`
onto `Ω₂`. -/
def IsConformalIso (f : ℂ → ℂ) (Ω₁ Ω₂ : Set ℂ) : Prop :=
  DifferentiableOn ℂ f Ω₁ ∧ Set.BijOn f Ω₁ Ω₂

/-- Unfolding lemma for `IsConformalIso`. -/
theorem isConformalIso_def (f : ℂ → ℂ) (Ω₁ Ω₂ : Set ℂ) :
    IsConformalIso f Ω₁ Ω₂ = (DifferentiableOn ℂ f Ω₁ ∧ Set.BijOn f Ω₁ Ω₂) := by rfl

/-- Characterization of `IsConformalIso` as holomorphy together with `Set.BijOn`. -/
@[simp, grind =]
theorem isConformalIso_iff {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ} :
    IsConformalIso f Ω₁ Ω₂ ↔ DifferentiableOn ℂ f Ω₁ ∧ Set.BijOn f Ω₁ Ω₂ := by rfl

/-- A conformal isomorphism is complex differentiable on its source domain. -/
theorem IsConformalIso.differentiableOn {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hf : IsConformalIso f Ω₁ Ω₂) : DifferentiableOn ℂ f Ω₁ := hf.1

/-- A conformal isomorphism restricts to a bijection between its source and target sets. -/
theorem IsConformalIso.bijOn {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hf : IsConformalIso f Ω₁ Ω₂) : Set.BijOn f Ω₁ Ω₂ := hf.2

/-- A conformal isomorphism maps its source domain into its target domain. -/
theorem IsConformalIso.mapsTo {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hf : IsConformalIso f Ω₁ Ω₂) : Set.MapsTo f Ω₁ Ω₂ := hf.2.mapsTo

/-- A conformal isomorphism is injective on its source domain. -/
theorem IsConformalIso.injOn {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hf : IsConformalIso f Ω₁ Ω₂) : Set.InjOn f Ω₁ := hf.2.injOn

/-- A conformal isomorphism is surjective onto its target domain. -/
theorem IsConformalIso.surjOn {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hf : IsConformalIso f Ω₁ Ω₂) : Set.SurjOn f Ω₁ Ω₂ := hf.2.surjOn

/-- The image of the source domain under a conformal isomorphism equals the target domain. -/
theorem IsConformalIso.image_eq {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hf : IsConformalIso f Ω₁ Ω₂) : f '' Ω₁ = Ω₂ := hf.2.image_eq

/-- The identity map is a conformal isomorphism on any set `Ω`. -/
theorem isConformalIso_id (Ω : Set ℂ) : IsConformalIso id Ω Ω :=
  ⟨differentiableOn_id, Set.bijOn_id Ω⟩

/-- Conformal isomorphisms are closed under composition. -/
theorem IsConformalIso.comp {f g : ℂ → ℂ} {Ω₁ Ω₂ Ω₃ : Set ℂ}
    (hg : IsConformalIso g Ω₂ Ω₃) (hf : IsConformalIso f Ω₁ Ω₂) :
    IsConformalIso (g ∘ f) Ω₁ Ω₃ :=
  ⟨hg.differentiableOn.comp hf.differentiableOn hf.mapsTo, hg.bijOn.comp hf.bijOn⟩

/-- On an open domain `Ω₁`, a conformal isomorphism has nonvanishing complex derivative. -/
theorem IsConformalIso.deriv_ne_zero {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁ : IsOpen Ω₁) (hf : IsConformalIso f Ω₁ Ω₂) {z : ℂ} (hz : z ∈ Ω₁) :
    deriv f z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn hΩ₁ hf.injOn hz

/-- If the source of a conformal isomorphism is open, then its target is also open. -/
theorem IsConformalIso.isOpen_target {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁ : IsOpen Ω₁) (hf : IsConformalIso f Ω₁ Ω₂) : IsOpen Ω₂ :=
  hf.image_eq ▸ TauCeti.isOpen_image_of_differentiableOn_of_injOn hΩ₁ hf.differentiableOn hf.injOn

/-- `Function.invFunOn f Ω₁` is a left inverse to `f` on `Ω₁`. -/
theorem IsConformalIso.leftInvOn_invFunOn {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hf : IsConformalIso f Ω₁ Ω₂) : Set.LeftInvOn (Function.invFunOn f Ω₁) f Ω₁ :=
  hf.injOn.leftInvOn_invFunOn

/-- `Function.invFunOn f Ω₁` is a right inverse to `f` on `Ω₂`. -/
theorem IsConformalIso.rightInvOn_invFunOn {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hf : IsConformalIso f Ω₁ Ω₂) : Set.RightInvOn (Function.invFunOn f Ω₁) f Ω₂ :=
  hf.surjOn.rightInvOn_invFunOn

/-- For an open source `Ω₁`, `Function.invFunOn f Ω₁` is a conformal isomorphism from `Ω₂` onto
`Ω₁`. -/
theorem IsConformalIso.symm {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁ : IsOpen Ω₁) (hf : IsConformalIso f Ω₁ Ω₂) :
    IsConformalIso (Function.invFunOn f Ω₁) Ω₂ Ω₁ := by
  refine ⟨?_, hf.bijOn.symm ⟨hf.rightInvOn_invFunOn, hf.leftInvOn_invFunOn⟩⟩
  have hdiff := DifferentiableOn.invFunOn hf.differentiableOn hΩ₁ hf.injOn
  rwa [hf.image_eq] at hdiff

/-- At `f z` (`z ∈ Ω₁` open), `Function.invFunOn f Ω₁` has complex derivative `(deriv f z)⁻¹`. -/
theorem IsConformalIso.hasDerivAt_invFunOn {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁ : IsOpen Ω₁) (hf : IsConformalIso f Ω₁ Ω₂) {z : ℂ} (hz : z ∈ Ω₁) :
    HasDerivAt (Function.invFunOn f Ω₁) (deriv f z)⁻¹ (f z) :=
  TauCeti.hasDerivAt_invFunOn hf.differentiableOn hΩ₁ hf.injOn hz

/-- Formula for the complex derivative of `Function.invFunOn f Ω₁` at `f z`. -/
theorem IsConformalIso.deriv_invFunOn {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁ : IsOpen Ω₁) (hf : IsConformalIso f Ω₁ Ω₂) {z : ℂ} (hz : z ∈ Ω₁) :
    deriv (Function.invFunOn f Ω₁) (f z) = (deriv f z)⁻¹ :=
  (hf.hasDerivAt_invFunOn hΩ₁ hz).deriv

/-- The Möbius map $\varphi_c(z) = (z + c) / (1 + \bar{c} z)$ on $\mathbb{C}$. For $|c| < 1$ this is
a conformal automorphism of the open unit disc sending $0$ to $c$, while for $c = 1$ it evaluates
identically to $1$ on the open unit disc. -/
noncomputable def discAut (c z : ℂ) : ℂ :=
  (z + c) / (1 + starRingEnd ℂ c * z)

/-- Unfolding lemma for `discAut`. -/
theorem discAut_def (c z : ℂ) : discAut c z = (z + c) / (1 + starRingEnd ℂ c * z) := by rfl

/-- Pointwise evaluation of `discAut`. -/
@[simp, grind =]
theorem discAut_apply (c z : ℂ) : discAut c z = (z + c) / (1 + starRingEnd ℂ c * z) := by rfl

private theorem discAut_eq_moebius_neg (c z : ℂ) :
    discAut c z = (z - (-c)) / (1 - starRingEnd ℂ (-c) * z) := by
  simp [sub_neg_eq_add]

/-- At parameter `c = 0`, `discAut 0` is the identity map. -/
theorem discAut_zero_left (z : ℂ) : discAut 0 z = z := by simp

/-- Every `discAut c` maps the origin `0` to `c`. -/
theorem discAut_zero_right (c : ℂ) : discAut c 0 = c := by simp

/-- The denominator `1 + conj c * z` of `discAut c z` is nonzero whenever `‖c‖ ≤ 1` and `z` lies in
the open unit disc. -/
theorem one_add_conj_mul_ne_zero_of_norm_le_one {c z : ℂ}
    (hc : ‖c‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + starRingEnd ℂ c * z ≠ 0 := by
  intro h
  have hcz : starRingEnd ℂ c * z = -1 := eq_neg_of_add_eq_zero_right h
  have hnorm : ‖starRingEnd ℂ c * z‖ = 1 := by rw [hcz, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_conj] at hnorm
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hle : ‖c‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg z)
  linarith

/-- At the boundary parameter `c = 1`, `discAut 1 z = 1` for every `z` in the open unit disc. -/
theorem discAut_one_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    discAut 1 z = 1 := by
  have hden : 1 + z ≠ 0 := by
    simpa using one_add_conj_mul_ne_zero_of_norm_le_one (c := 1) (by norm_num) hz
  rw [discAut_def, map_one, one_mul, add_comm z 1]
  exact div_self hden

/-- When `‖c‖ ≤ 1` and `z` lies in the open unit disc, `‖discAut c z‖ ≤ 1`. -/
theorem norm_discAut_le_one {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖discAut c z‖ ≤ 1 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 0 < ‖1 + starRingEnd ℂ c * z‖ :=
    norm_pos_iff.mpr (one_add_conj_mul_ne_zero_of_norm_le_one hc hz)
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z (-c)
  simp only [map_neg, neg_mul, sub_neg_eq_add, norm_neg] at hid
  have hprod : 0 ≤ (1 - ‖z‖ ^ 2) * (1 - ‖c‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg c])
  have hsq : ‖z + c‖ ^ 2 ≤ ‖1 + starRingEnd ℂ c * z‖ ^ 2 := by linarith
  have hle : ‖z + c‖ ≤ ‖1 + starRingEnd ℂ c * z‖ := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  rw [discAut_def, norm_div]
  exact (div_le_one hden).mpr hle

/-- When both `c` and `z` lie in the open unit disc, `discAut c z` lies in the open unit disc. -/
theorem discAut_mem_ball {c z : ℂ}
    (hc : c ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    discAut c z ∈ Metric.ball (0 : ℂ) 1 := by
  have hnc : ‖-c‖ < 1 := by simpa using mem_ball_zero_iff.mp hc
  rw [discAut_eq_moebius_neg]
  exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnc hz

/-- Complex derivative of `discAut c` at any point `z` where `1 + conj c * z ≠ 0`. -/
theorem hasDerivAt_discAut {c z : ℂ} (hden : 1 + starRingEnd ℂ c * z ≠ 0) :
    HasDerivAt (discAut c) ((1 - (‖c‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ c * z) ^ 2) z := by
  have hden' : 1 - starRingEnd ℂ (-c) * z ≠ 0 := by simpa [sub_neg_eq_add] using hden
  have h := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-c) z hden'
  have hfun : (fun w : ℂ ↦ (w - -c) / (1 - starRingEnd ℂ (-c) * w)) = discAut c := by
    funext w; exact (discAut_eq_moebius_neg c w).symm
  have hval : (1 - starRingEnd ℂ (-c) * -c) / (1 - starRingEnd ℂ (-c) * z) ^ 2 =
      (1 - (‖c‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ c * z) ^ 2 := by
    simp [sub_neg_eq_add, Complex.conj_mul']
  rwa [hfun, hval] at h

/-- Whenever `‖c‖ ≤ 1`, `discAut c` is holomorphic on the open unit disc. -/
theorem differentiableOn_discAut {c : ℂ} (hc : ‖c‖ ≤ 1) :
    DifferentiableOn ℂ (discAut c) (Metric.ball (0 : ℂ) 1) := fun _ hz ↦
  (hasDerivAt_discAut (one_add_conj_mul_ne_zero_of_norm_le_one hc hz)).differentiableAt
    |>.differentiableWithinAt

/-- For `c` in the open unit disc, `discAut (-c)` is a left inverse to `discAut c` on the disc. -/
theorem leftInvOn_discAut_neg {c : ℂ} (hc : c ∈ Metric.ball (0 : ℂ) 1) :
    Set.LeftInvOn (discAut (-c)) (discAut c) (Metric.ball (0 : ℂ) 1) := by
  have hnc : ‖-c‖ < 1 := by simpa using mem_ball_zero_iff.mp hc
  have h := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hnc
  intro z hz
  simpa [discAut_apply, sub_eq_add_neg, neg_mul] using h hz

/-- For every `c` in the open unit disc, `discAut c` is a conformal isomorphism of the open unit
disc onto itself. -/
theorem isConformalIso_discAut {c : ℂ} (hc : c ∈ Metric.ball (0 : ℂ) 1) :
    IsConformalIso (discAut c) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  have hc_le : ‖c‖ ≤ 1 := (mem_ball_zero_iff.mp hc).le
  have hnc : -c ∈ Metric.ball (0 : ℂ) 1 := by simpa using mem_ball_zero_iff.mp hc
  have hleft := leftInvOn_discAut_neg hc
  have hright : Set.RightInvOn (discAut (-c)) (discAut c) (Metric.ball (0 : ℂ) 1) := by
    simpa using leftInvOn_discAut_neg hnc
  exact ⟨differentiableOn_discAut hc_le, fun z hz ↦ discAut_mem_ball hc hz,
    hleft.injOn, hright.surjOn fun z hz ↦ discAut_mem_ball hnc hz⟩

/-! ### Simply Connected Hyperbolic Domains and Cayley Transforms -/

/-- The open right half-plane $\mathbb{K} = \{z \in \mathbb{C} : \mathrm{Re}\,z > 0\}$. -/
def rightHalfPlane : Set ℂ := {z : ℂ | 0 < z.re}

/-- Unfolding lemma for `rightHalfPlane`. -/
theorem rightHalfPlane_def : rightHalfPlane = {z : ℂ | 0 < z.re} := by rfl

/-- Membership in `rightHalfPlane` means strictly positive real part. -/
@[simp, grind =]
theorem mem_rightHalfPlane_iff {z : ℂ} : z ∈ rightHalfPlane ↔ 0 < z.re := by rfl

/-- The open right half-plane is an open subset of `ℂ`. -/
theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

/-- The open right half-plane is convex over `ℝ`. -/
theorem convex_rightHalfPlane : Convex ℝ rightHalfPlane := by
  intro z hz w hw a b ha hb hab
  simp only [mem_rightHalfPlane_iff, Complex.add_re, Complex.smul_re, smul_eq_mul] at *
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab; subst hab; linarith
  · nlinarith [mul_nonneg hb hw.le, mul_pos ha' hz]

/-- Every positive real number, coerced to `ℂ`, belongs to `rightHalfPlane`. -/
theorem ofReal_mem_rightHalfPlane {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ rightHalfPlane := by
  simpa using hx

/-- The open upper half-plane $\mathbb{H} = \{z \in \mathbb{C} : \mathrm{Im}\,z > 0\}$. -/
def upperHalfPlaneSet : Set ℂ := {z : ℂ | 0 < z.im}

/-- Unfolding lemma for `upperHalfPlaneSet`. -/
theorem upperHalfPlaneSet_def : upperHalfPlaneSet = {z : ℂ | 0 < z.im} := by rfl

/-- Membership in `upperHalfPlaneSet` means strictly positive imaginary part. -/
@[simp, grind =]
theorem mem_upperHalfPlaneSet_iff {z : ℂ} : z ∈ upperHalfPlaneSet ↔ 0 < z.im := by rfl

/-- The open upper half-plane is an open subset of `ℂ`. -/
theorem isOpen_upperHalfPlaneSet : IsOpen upperHalfPlaneSet :=
  isOpen_lt continuous_const Complex.continuous_im

/-- The open upper half-plane is convex over `ℝ`. -/
theorem convex_upperHalfPlaneSet : Convex ℝ upperHalfPlaneSet := by
  intro z hz w hw a b ha hb hab
  simp only [mem_upperHalfPlaneSet_iff, Complex.add_im, Complex.smul_im, smul_eq_mul] at *
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab; subst hab; linarith
  · nlinarith [mul_nonneg hb hw.le, mul_pos ha' hz]

/-- A simply connected hyperbolic domain in $\mathbb{C}$ (called a hyperbolic domain in the source
paper): an open, simply connected proper subset $\Omega \subsetneq \mathbb{C}$. -/
def IsSimplyConnectedHyperbolicDomain (Ω : Set ℂ) : Prop :=
  IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ Set.univ

/-- Unfolding lemma for `IsSimplyConnectedHyperbolicDomain`. -/
theorem isSimplyConnectedHyperbolicDomain_def (Ω : Set ℂ) :
    IsSimplyConnectedHyperbolicDomain Ω = (IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ Set.univ) := by rfl

/-- Characterization of `IsSimplyConnectedHyperbolicDomain`. -/
@[simp, grind =]
theorem isSimplyConnectedHyperbolicDomain_iff {Ω : Set ℂ} :
    IsSimplyConnectedHyperbolicDomain Ω ↔ IsOpen Ω ∧ IsSimplyConnected Ω ∧ Ω ≠ Set.univ := by rfl

/-- Every simply connected hyperbolic domain is open. -/
theorem IsSimplyConnectedHyperbolicDomain.isOpen {Ω : Set ℂ}
    (hΩ : IsSimplyConnectedHyperbolicDomain Ω) : IsOpen Ω := hΩ.1

/-- Every simply connected hyperbolic domain is simply connected. -/
theorem IsSimplyConnectedHyperbolicDomain.isSimplyConnected {Ω : Set ℂ}
    (hΩ : IsSimplyConnectedHyperbolicDomain Ω) : IsSimplyConnected Ω := hΩ.2.1

/-- Every simply connected hyperbolic domain is a proper subset of `ℂ`. -/
theorem IsSimplyConnectedHyperbolicDomain.ne_univ {Ω : Set ℂ}
    (hΩ : IsSimplyConnectedHyperbolicDomain Ω) : Ω ≠ Set.univ := hΩ.2.2

/-- Every simply connected hyperbolic domain is nonempty. -/
theorem IsSimplyConnectedHyperbolicDomain.nonempty {Ω : Set ℂ}
    (hΩ : IsSimplyConnectedHyperbolicDomain Ω) : Ω.Nonempty := hΩ.isSimplyConnected.nonempty

/-- Every simply connected hyperbolic domain is connected. -/
theorem IsSimplyConnectedHyperbolicDomain.isConnected {Ω : Set ℂ}
    (hΩ : IsSimplyConnectedHyperbolicDomain Ω) : IsConnected Ω :=
  hΩ.isSimplyConnected.isPathConnected.isConnected

/-- Riemann mapping theorem for simply connected hyperbolic domains: every simply connected
hyperbolic domain admits a conformal isomorphism onto the open unit disc. -/
theorem IsSimplyConnectedHyperbolicDomain.exists_isConformalIso_ball {Ω : Set ℂ}
    (hΩ : IsSimplyConnectedHyperbolicDomain Ω) :
    ∃ φ : ℂ → ℂ, IsConformalIso φ Ω (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨φ, hbij, hdiff, -⟩ :=
    TauCeti.riemannMapping hΩ.isOpen hΩ.isSimplyConnected hΩ.ne_univ
  exact ⟨φ, hdiff, hbij⟩

private theorem isSimplyConnected_of_convex {Ω : Set ℂ}
    (hconv : Convex ℝ Ω) (hne : Ω.Nonempty) : IsSimplyConnected Ω := by
  have _ : ContractibleSpace Ω := hconv.contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible Ω

/-- The open unit disc `Metric.ball (0 : ℂ) 1` is a simply connected hyperbolic domain. -/
theorem isSimplyConnectedHyperbolicDomain_ball_zero_one :
    IsSimplyConnectedHyperbolicDomain (Metric.ball (0 : ℂ) 1) := by
  refine ⟨Metric.isOpen_ball,
    isSimplyConnected_of_convex (convex_ball (0 : ℂ) 1) ⟨0, by simp⟩, ?_⟩
  intro huniv
  have hmem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := huniv ▸ Set.mem_univ (1 : ℂ)
  simp at hmem

/-- The open right half-plane `rightHalfPlane` is a simply connected hyperbolic domain. -/
theorem isSimplyConnectedHyperbolicDomain_rightHalfPlane :
    IsSimplyConnectedHyperbolicDomain rightHalfPlane := by
  refine ⟨isOpen_rightHalfPlane,
    isSimplyConnected_of_convex convex_rightHalfPlane ⟨1, by simp⟩, ?_⟩
  intro huniv
  have hmem : (0 : ℂ) ∈ rightHalfPlane := huniv ▸ Set.mem_univ (0 : ℂ)
  simp at hmem

/-- The open upper half-plane `upperHalfPlaneSet` is a simply connected hyperbolic domain. -/
theorem isSimplyConnectedHyperbolicDomain_upperHalfPlaneSet :
    IsSimplyConnectedHyperbolicDomain upperHalfPlaneSet := by
  refine ⟨isOpen_upperHalfPlaneSet,
    isSimplyConnected_of_convex convex_upperHalfPlaneSet ⟨Complex.I, by simp⟩, ?_⟩
  intro huniv
  have hmem : (0 : ℂ) ∈ upperHalfPlaneSet := huniv ▸ Set.mem_univ (0 : ℂ)
  simp at hmem

/-- The Cayley transform $\psi(z) = (z - 1)/(z + 1)$ carrying the open right half-plane onto the
open unit disc. -/
noncomputable def cayleyToDisc (z : ℂ) : ℂ := (z - 1) / (z + 1)

/-- Unfolding lemma for `cayleyToDisc`. -/
theorem cayleyToDisc_def (z : ℂ) : cayleyToDisc z = (z - 1) / (z + 1) := by rfl

/-- Pointwise evaluation of `cayleyToDisc`. -/
@[simp, grind =]
theorem cayleyToDisc_apply (z : ℂ) : cayleyToDisc z = (z - 1) / (z + 1) := by rfl

/-- The inverse Cayley transform $\kappa(w) = (1 + w)/(1 - w)$ carrying the open unit disc onto the
open right half-plane. -/
noncomputable def cayleyToRightHalfPlane (w : ℂ) : ℂ := (1 + w) / (1 - w)

/-- Unfolding lemma for `cayleyToRightHalfPlane`. -/
theorem cayleyToRightHalfPlane_def (w : ℂ) : cayleyToRightHalfPlane w = (1 + w) / (1 - w) := by rfl

/-- Pointwise evaluation of `cayleyToRightHalfPlane`. -/
@[simp, grind =]
theorem cayleyToRightHalfPlane_apply (w : ℂ) :
    cayleyToRightHalfPlane w = (1 + w) / (1 - w) := by rfl

private theorem norm_add_one_sq_sub_norm_sub_one_sq (z : ℂ) :
    ‖z + 1‖ ^ 2 - ‖z - 1‖ ^ 2 = 4 * z.re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

/-- On the open right half-plane, the denominator `z + 1` of `cayleyToDisc` does not vanish. -/
theorem add_one_ne_zero_of_mem_rightHalfPlane {z : ℂ} (hz : z ∈ rightHalfPlane) :
    z + 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  have hz' : 0 < z.re := hz
  linarith

/-- Complex derivative of `cayleyToDisc` away from its pole at `-1`. -/
theorem hasDerivAt_cayleyToDisc {z : ℂ} (hz : z + 1 ≠ 0) :
    HasDerivAt cayleyToDisc (2 / (z + 1) ^ 2) z := by
  refine (((hasDerivAt_id z).sub_const 1).div ((hasDerivAt_id z).add_const 1) hz).congr_deriv ?_
  congr 1; ring

/-- Complex derivative of `cayleyToRightHalfPlane` away from its pole at `1`. -/
theorem hasDerivAt_cayleyToRightHalfPlane {w : ℂ} (hw : 1 - w ≠ 0) :
    HasDerivAt cayleyToRightHalfPlane (2 / (1 - w) ^ 2) w := by
  refine (((hasDerivAt_id w).const_add 1).div ((hasDerivAt_id w).const_sub 1) hw).congr_deriv ?_
  congr 1; ring

/-- `cayleyToRightHalfPlane` is a left inverse to `cayleyToDisc` on `rightHalfPlane`. -/
theorem leftInvOn_cayleyToRightHalfPlane_cayleyToDisc :
    Set.LeftInvOn cayleyToRightHalfPlane cayleyToDisc rightHalfPlane := by
  intro z hz
  have hz1 : z + 1 ≠ 0 := add_one_ne_zero_of_mem_rightHalfPlane hz
  simp only [cayleyToRightHalfPlane_apply, cayleyToDisc_apply]
  have hnum : 1 + (z - 1) / (z + 1) = 2 * z / (z + 1) := by field_simp; ring
  have hden : 1 - (z - 1) / (z + 1) = 2 / (z + 1) := by field_simp; ring
  rw [hnum, hden]; field_simp

/-- `cayleyToRightHalfPlane` is a right inverse to `cayleyToDisc` on the open unit disc. -/
theorem rightInvOn_cayleyToRightHalfPlane_cayleyToDisc :
    Set.RightInvOn cayleyToRightHalfPlane cayleyToDisc (Metric.ball (0 : ℂ) 1) := by
  intro w hw
  have hw1 : 1 - w ≠ 0 := by
    intro h; have hw_eq : w = 1 := (sub_eq_zero.mp h).symm; subst hw_eq; simp at hw
  simp only [cayleyToRightHalfPlane_apply, cayleyToDisc_apply]
  have hnum : (1 + w) / (1 - w) - 1 = 2 * w / (1 - w) := by field_simp; ring
  have hden : (1 + w) / (1 - w) + 1 = 2 / (1 - w) := by field_simp; ring
  rw [hnum, hden]; field_simp

/-- `cayleyToDisc` is a conformal isomorphism from `rightHalfPlane` onto the open unit disc. -/
theorem isConformalIso_cayleyToDisc :
    IsConformalIso cayleyToDisc rightHalfPlane (Metric.ball (0 : ℂ) 1) := by
  have hmaps : Set.MapsTo cayleyToDisc rightHalfPlane (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hz1 : z + 1 ≠ 0 := add_one_ne_zero_of_mem_rightHalfPlane hz
    rw [mem_ball_zero_iff, cayleyToDisc_apply, norm_div,
      div_lt_one (norm_pos_iff.mpr hz1), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hid := norm_add_one_sq_sub_norm_sub_one_sq z
    have hzre : 0 < z.re := hz
    linarith
  have hmaps_inv : Set.MapsTo cayleyToRightHalfPlane (Metric.ball (0 : ℂ) 1) rightHalfPlane := by
    intro w hw
    have hw1 : 1 - w ≠ 0 := by
      intro h; have hw_eq : w = 1 := (sub_eq_zero.mp h).symm; subst hw_eq; simp at hw
    have hden : cayleyToRightHalfPlane w + 1 ≠ 0 := by
      have heq : cayleyToRightHalfPlane w + 1 = 2 / (1 - w) := by
        rw [cayleyToRightHalfPlane_apply]; field_simp; ring
      rw [heq]; exact div_ne_zero two_ne_zero hw1
    have hinv : cayleyToDisc (cayleyToRightHalfPlane w) = w :=
      rightInvOn_cayleyToRightHalfPlane_cayleyToDisc hw
    have hnorm : ‖cayleyToDisc (cayleyToRightHalfPlane w)‖ < 1 := by
      rw [hinv]; exact mem_ball_zero_iff.mp hw
    rw [cayleyToDisc_apply, norm_div, div_lt_one (norm_pos_iff.mpr hden),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)] at hnorm
    have hid := norm_add_one_sq_sub_norm_sub_one_sq (cayleyToRightHalfPlane w)
    rw [mem_rightHalfPlane_iff]; linarith
  refine ⟨fun z hz ↦ (hasDerivAt_cayleyToDisc
      (add_one_ne_zero_of_mem_rightHalfPlane hz)).differentiableAt.differentiableWithinAt,
    hmaps, leftInvOn_cayleyToRightHalfPlane_cayleyToDisc.injOn,
    rightInvOn_cayleyToRightHalfPlane_cayleyToDisc.surjOn hmaps_inv⟩

/-- `cayleyToRightHalfPlane` is a conformal isomorphism from the open unit disc onto
`rightHalfPlane`. -/
theorem isConformalIso_cayleyToRightHalfPlane :
    IsConformalIso cayleyToRightHalfPlane (Metric.ball (0 : ℂ) 1) rightHalfPlane := by
  have hdiff : DifferentiableOn ℂ cayleyToRightHalfPlane (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have hw1 : 1 - w ≠ 0 := by
      intro h; have hw_eq : w = 1 := (sub_eq_zero.mp h).symm; subst hw_eq; simp at hw
    exact (hasDerivAt_cayleyToRightHalfPlane hw1).differentiableAt.differentiableWithinAt
  exact ⟨hdiff, isConformalIso_cayleyToDisc.bijOn.symm
    ⟨rightInvOn_cayleyToRightHalfPlane_cayleyToDisc,
      leftInvOn_cayleyToRightHalfPlane_cayleyToDisc⟩⟩

/-- The Cayley transform $z \mapsto (z - i)/(z + i)$ carrying the open upper half-plane onto the
open unit disc. -/
noncomputable def upperHalfPlaneToDisc (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

/-- Unfolding lemma for `upperHalfPlaneToDisc`. -/
theorem upperHalfPlaneToDisc_def (z : ℂ) :
    upperHalfPlaneToDisc z = (z - Complex.I) / (z + Complex.I) := by rfl

/-- Pointwise evaluation of `upperHalfPlaneToDisc`. -/
@[simp, grind =]
theorem upperHalfPlaneToDisc_apply (z : ℂ) :
    upperHalfPlaneToDisc z = (z - Complex.I) / (z + Complex.I) := by rfl

/-- `upperHalfPlaneToDisc` is a conformal isomorphism from `upperHalfPlaneSet` onto the open unit
disc. -/
theorem isConformalIso_upperHalfPlaneToDisc :
    IsConformalIso upperHalfPlaneToDisc upperHalfPlaneSet (Metric.ball (0 : ℂ) 1) :=
  ⟨TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ hz ↦
      le_of_lt (mem_upperHalfPlaneSet_iff.mp hz),
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet⟩

/-- The inverse Cayley transform $w \mapsto i(1 + w)/(1 - w)$ is a conformal isomorphism from the
open unit disc onto `upperHalfPlaneSet`. -/
theorem isConformalIso_discToUpperHalfPlane :
    IsConformalIso (fun w : ℂ ↦ Complex.I * (1 + w) / (1 - w))
      (Metric.ball (0 : ℂ) 1) upperHalfPlaneSet := by
  refine ⟨?_, TauCeti.bijOn_I_mul_one_add_div_one_sub_ball⟩
  intro w hw
  have hw1 : w ≠ 1 := by rintro rfl; simp at hw
  exact (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hw1).differentiableAt.differentiableWithinAt

/-! ### Hyperbolic Density -/

/-- The curvature $-1$ hyperbolic density $\rho_{\mathbb{U}}(z) = 2 / (1 - |z|^2)$ on the open unit
disc. -/
noncomputable def unitDiscDensity (z : ℂ) : ℝ := 2 / (1 - ‖z‖ ^ 2)

/-- Unfolding lemma for `unitDiscDensity`. -/
theorem unitDiscDensity_def (z : ℂ) : unitDiscDensity z = 2 / (1 - ‖z‖ ^ 2) := by rfl

/-- Pointwise evaluation of `unitDiscDensity`. -/
@[simp, grind =]
theorem unitDiscDensity_apply (z : ℂ) : unitDiscDensity z = 2 / (1 - ‖z‖ ^ 2) := by rfl

/-- At the origin, the unit-disc hyperbolic density equals `2`. -/
theorem unitDiscDensity_zero : unitDiscDensity 0 = 2 := by simp

/-- `unitDiscDensity` is strictly positive on the open unit disc. -/
theorem unitDiscDensity_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < unitDiscDensity z := by
  rw [unitDiscDensity_def]
  exact div_pos two_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz))

/-- The hyperbolic density $\rho_\Omega(z) = \rho_{\mathbb{U}}(\phi(z)) |\phi'(z)|$ on an open
domain $\Omega \subset \mathbb{C}$ admitting a conformal isomorphism $\phi : \Omega \to \mathbb{U}$,
extended by $0$ outside $\Omega$ and on sets without such a chart. -/
noncomputable def hyperbolicDensity (Ω : Set ℂ) (z : ℂ) : ℝ := by
  classical
  exact if h : IsOpen Ω ∧ ∃ φ, IsConformalIso φ Ω (Metric.ball (0 : ℂ) 1) then
    if z ∈ Ω then unitDiscDensity (h.2.choose z) * ‖deriv h.2.choose z‖ else 0
  else 0

/-- Unfolding lemma for `hyperbolicDensity`. -/
theorem hyperbolicDensity_def (Ω : Set ℂ) (z : ℂ) :
    hyperbolicDensity Ω z = (by
      classical
      exact if h : IsOpen Ω ∧ ∃ φ, IsConformalIso φ Ω (Metric.ball (0 : ℂ) 1) then
        if z ∈ Ω then unitDiscDensity (h.2.choose z) * ‖deriv h.2.choose z‖ else 0
      else 0) := by rfl

/-- Outside `Ω`, `hyperbolicDensity Ω` vanishes by convention. -/
theorem hyperbolicDensity_of_notMem {Ω : Set ℂ} {z : ℂ} (hz : z ∉ Ω) :
    hyperbolicDensity Ω z = 0 := by
  classical
  rw [hyperbolicDensity_def]
  split_ifs <;> rfl

/-- Core chart-level Schwarz–Pick inequality between two open domains equipped with conformal
isomorphisms onto the open unit disc. -/
private theorem unitDiscDensity_comp_mul_norm_deriv_le
    {Ω₁ Ω₂ : Set ℂ} {φ₁ φ₂ f : ℂ → ℂ}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hφ₁ : IsConformalIso φ₁ Ω₁ (Metric.ball (0 : ℂ) 1))
    (hφ₂ : IsConformalIso φ₂ Ω₂ (Metric.ball (0 : ℂ) 1))
    (hf : DifferentiableOn ℂ f Ω₁) (hmaps : Set.MapsTo f Ω₁ Ω₂)
    {z : ℂ} (hz : z ∈ Ω₁) :
    unitDiscDensity (φ₂ (f z)) * ‖deriv φ₂ (f z)‖ * ‖deriv f z‖ ≤
      unitDiscDensity (φ₁ z) * ‖deriv φ₁ z‖ := by
  let g : ℂ → ℂ := φ₂ ∘ f ∘ Function.invFunOn φ₁ Ω₁
  have hinv : IsConformalIso (Function.invFunOn φ₁ Ω₁) (Metric.ball (0 : ℂ) 1) Ω₁ :=
    hφ₁.symm hΩ₁
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    hφ₂.differentiableOn.comp (hf.comp hinv.differentiableOn hinv.mapsTo)
      (hmaps.comp hinv.mapsTo)
  have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hφ₂.mapsTo.comp (hmaps.comp hinv.mapsTo)
  let w : ℂ := φ₁ z
  have hw : w ∈ Metric.ball (0 : ℂ) 1 := hφ₁.mapsTo hz
  have hinv_w : Function.invFunOn φ₁ Ω₁ w = z := hφ₁.leftInvOn_invFunOn hz
  have hgw : g w = φ₂ (f z) := by simp [g, w, hinv_w]
  have hd_inv : HasDerivAt (Function.invFunOn φ₁ Ω₁) (deriv φ₁ z)⁻¹ w :=
    hφ₁.hasDerivAt_invFunOn hΩ₁ hz
  have hd_f : HasDerivAt f (deriv f z) (Function.invFunOn φ₁ Ω₁ w) := by
    rw [hinv_w]; exact (hf.differentiableAt (hΩ₁.mem_nhds hz)).hasDerivAt
  have hd_φ₂ : HasDerivAt φ₂ (deriv φ₂ (f z)) ((f ∘ Function.invFunOn φ₁ Ω₁) w) := by
    simp only [Function.comp_apply, hinv_w]
    exact (hφ₂.differentiableOn.differentiableAt (hΩ₂.mem_nhds (hmaps hz))).hasDerivAt
  have hd_g : HasDerivAt g (deriv φ₂ (f z) * (deriv f z * (deriv φ₁ z)⁻¹)) w :=
    hd_φ₂.comp w (hd_f.comp w hd_inv)
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hg_diff hg_maps hw
  rw [hd_g.deriv, hgw, norm_mul, norm_mul, norm_inv] at hsp
  have hdφ₁_pos : 0 < ‖deriv φ₁ z‖ := norm_pos_iff.mpr (hφ₁.deriv_ne_zero hΩ₁ hz)
  have hmul := mul_le_mul_of_nonneg_left hsp (mul_pos two_pos hdφ₁_pos).le
  have hLHS : 2 * ‖deriv φ₁ z‖ *
        (‖deriv φ₂ (f z)‖ * (‖deriv f z‖ * ‖deriv φ₁ z‖⁻¹) / (1 - ‖φ₂ (f z)‖ ^ 2)) =
      unitDiscDensity (φ₂ (f z)) * ‖deriv φ₂ (f z)‖ * ‖deriv f z‖ := by
    rw [unitDiscDensity_def]
    have hd_ne : ‖deriv φ₁ z‖ ≠ 0 := hdφ₁_pos.ne'
    field_simp
  have hRHS : 2 * ‖deriv φ₁ z‖ * (1 / (1 - ‖w‖ ^ 2)) =
      unitDiscDensity (φ₁ z) * ‖deriv φ₁ z‖ := by
    simp only [w, unitDiscDensity_def]; ring
  rwa [hLHS, hRHS] at hmul

/-- Chart independence of `hyperbolicDensity`: for any open set `Ω` and any conformal isomorphism
`φ` from `Ω` onto the open unit disc, `hyperbolicDensity Ω z` equals
`unitDiscDensity (φ z) * ‖deriv φ z‖` at every `z ∈ Ω`. -/
theorem hyperbolicDensity_eq_of_isConformalIso {Ω : Set ℂ} {φ : ℂ → ℂ}
    (hΩo : IsOpen Ω) (hφ : IsConformalIso φ Ω (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Ω) :
    hyperbolicDensity Ω z = unitDiscDensity (φ z) * ‖deriv φ z‖ := by
  classical
  have hex : IsOpen Ω ∧ ∃ ψ, IsConformalIso ψ Ω (Metric.ball (0 : ℂ) 1) := ⟨hΩo, φ, hφ⟩
  rw [hyperbolicDensity_def]
  split_ifs
  have hφ₀ : IsConformalIso hex.2.choose Ω (Metric.ball (0 : ℂ) 1) := hex.2.choose_spec
  have hle₁ := unitDiscDensity_comp_mul_norm_deriv_le hΩo hΩo hφ hφ₀
    differentiableOn_id (Set.mapsTo_id Ω) hz
  have hle₂ := unitDiscDensity_comp_mul_norm_deriv_le hΩo hΩo hφ₀ hφ
    differentiableOn_id (Set.mapsTo_id Ω) hz
  rw [deriv_id] at hle₁ hle₂
  simp only [id_eq, norm_one, mul_one] at hle₁ hle₂
  exact le_antisymm hle₁ hle₂

/-- `hyperbolicDensity Ω z` is nonnegative for every `Ω : Set ℂ` and every `z : ℂ`. -/
theorem hyperbolicDensity_nonneg (Ω : Set ℂ) (z : ℂ) :
    0 ≤ hyperbolicDensity Ω z := by
  classical
  rw [hyperbolicDensity_def]
  split_ifs with h hz
  · exact mul_nonneg (unitDiscDensity_pos (h.2.choose_spec.mapsTo hz)).le (norm_nonneg _)
  · exact le_rfl
  · exact le_rfl

/-- On a simply connected hyperbolic domain `Ω`, `hyperbolicDensity Ω z` is strictly positive at
every `z ∈ Ω`. -/
theorem hyperbolicDensity_pos {Ω : Set ℂ} (hΩ : IsSimplyConnectedHyperbolicDomain Ω)
    {z : ℂ} (hz : z ∈ Ω) : 0 < hyperbolicDensity Ω z := by
  obtain ⟨φ, hφ⟩ := hΩ.exists_isConformalIso_ball
  rw [hyperbolicDensity_eq_of_isConformalIso hΩ.isOpen hφ hz]
  exact mul_pos (unitDiscDensity_pos (hφ.mapsTo hz))
    (norm_pos_iff.mpr (hφ.deriv_ne_zero hΩ.isOpen hz))

/-- On a simply connected hyperbolic domain `Ω`, `hyperbolicDensity Ω` is continuous on `Ω`. -/
theorem continuousOn_hyperbolicDensity {Ω : Set ℂ} (hΩ : IsSimplyConnectedHyperbolicDomain Ω) :
    ContinuousOn (hyperbolicDensity Ω) Ω := by
  obtain ⟨φ, hφ⟩ := hΩ.exists_isConformalIso_ball
  have hdφ : ContinuousOn (fun z ↦ deriv φ z) Ω :=
    (hφ.differentiableOn.analyticOnNhd hΩ.isOpen).deriv.continuousOn
  have hu : ContinuousOn (fun z ↦ unitDiscDensity (φ z)) Ω := by
    refine continuousOn_const.div
      (continuousOn_const.sub (hφ.differentiableOn.continuousOn.norm.pow 2)) fun z hz ↦ ?_
    exact (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hφ.mapsTo hz))).ne'
  exact (hu.mul hdφ.norm).congr fun z hz ↦
    hyperbolicDensity_eq_of_isConformalIso hΩ.isOpen hφ hz

/-- On the open unit disc, `hyperbolicDensity (Metric.ball 0 1)` agrees with `unitDiscDensity`. -/
theorem hyperbolicDensity_ball_zero_one_eq_unitDiscDensity {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hyperbolicDensity (Metric.ball (0 : ℂ) 1) z = unitDiscDensity z := by
  rw [hyperbolicDensity_eq_of_isConformalIso Metric.isOpen_ball (isConformalIso_id _) hz]
  simp

/-- Explicit formula $\rho_{\mathbb{U}}(z) = 2 / (1 - |z|^2)$ on the open unit disc. -/
theorem hyperbolicDensity_ball_zero_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hyperbolicDensity (Metric.ball (0 : ℂ) 1) z = 2 / (1 - ‖z‖ ^ 2) := by
  rw [hyperbolicDensity_ball_zero_one_eq_unitDiscDensity hz, unitDiscDensity_def]

/-- Explicit formula $\rho_{\mathbb{K}}(z) = 1 / \mathrm{Re}\,z$ on the open right half-plane. -/
theorem hyperbolicDensity_rightHalfPlane {z : ℂ} (hz : z ∈ rightHalfPlane) :
    hyperbolicDensity rightHalfPlane z = 1 / z.re := by
  rw [hyperbolicDensity_eq_of_isConformalIso isOpen_rightHalfPlane isConformalIso_cayleyToDisc hz]
  have hz1 : z + 1 ≠ 0 := add_one_ne_zero_of_mem_rightHalfPlane hz
  have hderiv : deriv cayleyToDisc z = 2 / (z + 1) ^ 2 := (hasDerivAt_cayleyToDisc hz1).deriv
  have hden_pos : 0 < ‖z + 1‖ := norm_pos_iff.mpr hz1
  have hzre : 0 < z.re := hz
  have hid := norm_add_one_sq_sub_norm_sub_one_sq z
  rw [unitDiscDensity_def, cayleyToDisc_apply, hderiv, norm_div, norm_div, Complex.norm_ofNat,
    norm_pow, div_pow]
  have hne : ‖z + 1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
  have h1 : 1 - ‖z - 1‖ ^ 2 / ‖z + 1‖ ^ 2 = (4 * z.re) / ‖z + 1‖ ^ 2 := by
    rw [one_sub_div hne, hid]
  rw [h1]
  have hzre_ne : z.re ≠ 0 := hzre.ne'
  field_simp
  ring

/-- Explicit formula $\rho_{\mathbb{H}}(z) = 1 / \mathrm{Im}\,z$ on the open upper half-plane. -/
theorem hyperbolicDensity_upperHalfPlaneSet {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    hyperbolicDensity upperHalfPlaneSet z = 1 / z.im := by
  rw [hyperbolicDensity_eq_of_isConformalIso isOpen_upperHalfPlaneSet
    isConformalIso_upperHalfPlaneToDisc hz]
  have hzI : z + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz)
  have hd : HasDerivAt upperHalfPlaneToDisc (2 * Complex.I / (z + Complex.I) ^ 2) z := by
    refine (((hasDerivAt_id z).sub_const Complex.I).div
      ((hasDerivAt_id z).add_const Complex.I) hzI).congr_deriv ?_
    congr 1; ring
  have hid : ‖z + Complex.I‖ ^ 2 - ‖z - Complex.I‖ ^ 2 = 4 * z.im := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
    ring
  have hden_pos : 0 < ‖z + Complex.I‖ := norm_pos_iff.mpr hzI
  have hzim : 0 < z.im := hz
  rw [unitDiscDensity_def, upperHalfPlaneToDisc_apply, hd.deriv, norm_div, norm_div, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, norm_pow, div_pow]
  have hne : ‖z + Complex.I‖ ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
  have h1 : 1 - ‖z - Complex.I‖ ^ 2 / ‖z + Complex.I‖ ^ 2 = (4 * z.im) / ‖z + Complex.I‖ ^ 2 := by
    rw [one_sub_div hne, hid]
  rw [h1]
  have hzim_ne : z.im ≠ 0 := hzim.ne'
  field_simp
  ring

/-! ### $C^1$ Curves and Curve-Length Hyperbolic Distance -/

/-- Predicate asserting that `γ : ℝ → ℂ` on the non-degenerate compact interval `[a, b]` (`a < b`)
is a $C^1$ curve in `Ω` connecting `z₁` to `z₂`. -/
def IsC1CurveIn (Ω : Set ℂ) (z₁ z₂ : ℂ) (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  a < b ∧ ContDiffOn ℝ 1 γ (Set.Icc a b) ∧
    Set.MapsTo γ (Set.Icc a b) Ω ∧ γ a = z₁ ∧ γ b = z₂

/-- Unfolding lemma for `IsC1CurveIn`. -/
theorem isC1CurveIn_def (Ω : Set ℂ) (z₁ z₂ : ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    IsC1CurveIn Ω z₁ z₂ γ a b =
      (a < b ∧ ContDiffOn ℝ 1 γ (Set.Icc a b) ∧
        Set.MapsTo γ (Set.Icc a b) Ω ∧ γ a = z₁ ∧ γ b = z₂) := by rfl

/-- Characterization of `IsC1CurveIn`. -/
@[simp, grind =]
theorem isC1CurveIn_iff {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ} :
    IsC1CurveIn Ω z₁ z₂ γ a b ↔
      a < b ∧ ContDiffOn ℝ 1 γ (Set.Icc a b) ∧
        Set.MapsTo γ (Set.Icc a b) Ω ∧ γ a = z₁ ∧ γ b = z₂ := by rfl

/-- Strict parameter ordering `a < b` of an `IsC1CurveIn`. -/
theorem IsC1CurveIn.lt {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) : a < b := hγ.1

/-- Weak parameter ordering `a ≤ b` of an `IsC1CurveIn`. -/
theorem IsC1CurveIn.le {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) : a ≤ b := hγ.1.le

/-- `ContDiffOn ℝ 1` regularity of an `IsC1CurveIn` on `Set.Icc a b`. -/
theorem IsC1CurveIn.contDiffOn {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) : ContDiffOn ℝ 1 γ (Set.Icc a b) := hγ.2.1

/-- Image inclusion of an `IsC1CurveIn` inside `Ω`. -/
theorem IsC1CurveIn.mapsTo {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) : Set.MapsTo γ (Set.Icc a b) Ω := hγ.2.2.1

/-- Initial endpoint value `γ a = z₁` of an `IsC1CurveIn`. -/
theorem IsC1CurveIn.apply_left {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) : γ a = z₁ := hγ.2.2.2.1

/-- Terminal endpoint value `γ b = z₂` of an `IsC1CurveIn`. -/
theorem IsC1CurveIn.apply_right {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) : γ b = z₂ := hγ.2.2.2.2

/-- Continuity of an `IsC1CurveIn` on `Set.Icc a b`. -/
theorem IsC1CurveIn.continuousOn {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) : ContinuousOn γ (Set.Icc a b) := hγ.contDiffOn.continuousOn

private theorem IsC1CurveIn.differentiableOn {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) : DifferentiableOn ℝ γ (Set.Icc a b) :=
  ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hγ.lt)).mp hγ.contDiffOn).1

private theorem IsC1CurveIn.continuousOn_derivWithin {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) :
    ContinuousOn (derivWithin γ (Set.Icc a b)) (Set.Icc a b) :=
  ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hγ.lt)).mp hγ.contDiffOn).2

private theorem IsC1CurveIn.hasDerivAt_of_mem_Ioo {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b t : ℝ}
    (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt γ (derivWithin γ (Set.Icc a b) t) t := by
  have hnhds : Set.Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hd : DifferentiableAt ℝ γ t :=
    (hγ.differentiableOn t (Set.Ioo_subset_Icc_self ht)).differentiableAt hnhds
  rw [derivWithin_of_mem_nhds hnhds]
  exact hd.hasDerivAt

/-- Post-composing a $C^1$ curve in an open set `Ω₁` with a holomorphic map `f : Ω₁ → Ω₂` yields a
$C^1$ curve in `Ω₂`. -/
theorem IsC1CurveIn.comp_differentiableOn {Ω₁ Ω₂ : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    {f : ℂ → ℂ} (hγ : IsC1CurveIn Ω₁ z₁ z₂ γ a b) (hΩ₁ : IsOpen Ω₁)
    (hf : DifferentiableOn ℂ f Ω₁) (hmaps : Set.MapsTo f Ω₁ Ω₂) :
    IsC1CurveIn Ω₂ (f z₁) (f z₂) (f ∘ γ) a b := by
  have hf_c1 : ContDiffOn ℝ 1 f Ω₁ :=
    ((hf.analyticOnNhd hΩ₁).contDiffOn_of_completeSpace (n := 1)).restrict_scalars ℝ
  exact ⟨hγ.lt, hf_c1.comp hγ.contDiffOn hγ.mapsTo, hmaps.comp hγ.mapsTo,
    congrArg f hγ.apply_left, congrArg f hγ.apply_right⟩

/-- The hyperbolic distance $d_\Omega(z_1, z_2) = \inf_\gamma \int_\gamma \rho_\Omega(z)\,|dz|$
defined as the infimum of the `hyperbolicDensity`-weighted lengths over all $C^1$ curves connecting
$z_1$ to $z_2$ in $\Omega$. -/
noncomputable def hyperbolicDist (Ω : Set ℂ) (z₁ z₂ : ℂ) : ℝ :=
  sInf {L : ℝ | ∃ (γ : ℝ → ℂ) (a b : ℝ),
    IsC1CurveIn Ω z₁ z₂ γ a b ∧
      L = TauCeti.densityLength (hyperbolicDensity Ω) γ a b}

/-- Unfolding lemma for `hyperbolicDist`. -/
theorem hyperbolicDist_def (Ω : Set ℂ) (z₁ z₂ : ℂ) :
    hyperbolicDist Ω z₁ z₂ =
      sInf {L : ℝ | ∃ (γ : ℝ → ℂ) (a b : ℝ),
        IsC1CurveIn Ω z₁ z₂ γ a b ∧
          L = TauCeti.densityLength (hyperbolicDensity Ω) γ a b} := by rfl

/-- The set of `hyperbolicDensity`-weighted $C^1$ curve lengths between any two points is bounded
below by `0`. -/
theorem bddBelow_c1CurveLengths (Ω : Set ℂ) (z₁ z₂ : ℂ) :
    BddBelow {L : ℝ | ∃ (γ : ℝ → ℂ) (a b : ℝ),
      IsC1CurveIn Ω z₁ z₂ γ a b ∧
        L = TauCeti.densityLength (hyperbolicDensity Ω) γ a b} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ, a, b, -, rfl⟩
  exact TauCeti.densityLength_nonneg fun t _ ↦ hyperbolicDensity_nonneg Ω (γ t)

/-- Every $C^1$ curve in `Ω` from `z₁` to `z₂` has `hyperbolicDensity`-weighted length at least
`hyperbolicDist Ω z₁ z₂`. -/
theorem hyperbolicDist_le_densityLength {Ω : Set ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) :
    hyperbolicDist Ω z₁ z₂ ≤ TauCeti.densityLength (hyperbolicDensity Ω) γ a b :=
  csInf_le (bddBelow_c1CurveLengths Ω z₁ z₂) ⟨γ, a, b, hγ, rfl⟩

/-- `hyperbolicDist Ω z₁ z₂` is nonnegative for all `Ω`, `z₁`, and `z₂`. -/
theorem hyperbolicDist_nonneg (Ω : Set ℂ) (z₁ z₂ : ℂ) :
    0 ≤ hyperbolicDist Ω z₁ z₂ := by
  rw [hyperbolicDist_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨γ, a, b, -, rfl⟩
  exact TauCeti.densityLength_nonneg fun t _ ↦ hyperbolicDensity_nonneg Ω (γ t)

/-- Under a conformal isomorphism `φ : Ω → Metric.ball 0 1` on an open set `Ω`, the
`hyperbolicDensity`-weighted length of any $C^1$ curve `γ` in `Ω` equals twice the Poincaré length
`TauCeti.hyperbolicLength (φ ∘ γ) a b` of its image in the unit disc. -/
theorem densityLength_hyperbolicDensity_eq_two_mul_hyperbolicLength
    {Ω : Set ℂ} {φ : ℂ → ℂ} {z₁ z₂ : ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hΩo : IsOpen Ω) (hφ : IsConformalIso φ Ω (Metric.ball (0 : ℂ) 1))
    (hγ : IsC1CurveIn Ω z₁ z₂ γ a b) :
    TauCeti.densityLength (hyperbolicDensity Ω) γ a b =
      2 * TauCeti.hyperbolicLength (φ ∘ γ) a b := by
  have hcongr : TauCeti.densityLength (hyperbolicDensity Ω) γ a b =
      TauCeti.densityLength (fun w : ℂ ↦ 2 * (1 - ‖w‖ ^ 2)⁻¹) (φ ∘ γ) a b := by
    refine TauCeti.densityLength_congr_of_eqOn fun t ht ↦ ?_
    rw [Set.uIoo_of_le hγ.le] at ht
    have hmem : γ t ∈ Ω := hγ.mapsTo (Set.Ioo_subset_Icc_self ht)
    have hdγ := hγ.hasDerivAt_of_mem_Ioo ht
    have hdφ : HasDerivAt φ (deriv φ (γ t)) (γ t) :=
      (hφ.differentiableOn.differentiableAt (hΩo.mem_nhds hmem)).hasDerivAt
    have hdcomp : HasDerivAt (φ ∘ γ) (derivWithin γ (Set.Icc a b) t * deriv φ (γ t)) t := by
      simpa [smul_eq_mul] using hdφ.scomp t hdγ
    dsimp only
    rw [hyperbolicDensity_eq_of_isConformalIso hΩo hφ hmem, unitDiscDensity_def,
      hdγ.deriv, hdcomp.deriv, Function.comp_apply, norm_mul]
    ring
  rw [hcongr, TauCeti.densityLength_def, TauCeti.hyperbolicLength_def]
  simp_rw [div_eq_inv_mul, mul_assoc]
  exact MeasureTheory.integral_const_mul 2 _

/-- Any two points in the open unit disc are joined by an explicit $C^1$ curve on `[0, 1]` whose
Poincaré length `TauCeti.hyperbolicLength` equals `TauCeti.hyperbolicDist z w`. -/
private theorem exists_isC1CurveIn_ball_hyperbolicLength_eq {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∃ δ : ℝ → ℂ, IsC1CurveIn (Metric.ball (0 : ℂ) 1) z w δ 0 1 ∧
      TauCeti.hyperbolicLength δ 0 1 = TauCeti.hyperbolicDist z w := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  let p : ℝ := TauCeti.pseudoHyperbolicExpr w z
  have hp0 : 0 ≤ p := TauCeti.pseudoHyperbolicExpr_nonneg w z
  have hp1 : p < 1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw' hz'
  let m : ℂ := (w - z) / (1 - starRingEnd ℂ z * w)
  have hmnorm : ‖m‖ = p := (TauCeti.pseudoHyperbolicExpr_def w z).symm
  let u : ℂ := Complex.exp ((m.arg : ℝ) * Complex.I)
  have hunorm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hup : u * (p : ℂ) = m := by
    dsimp only [u]; rw [← hmnorm, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  let lin : ℝ → ℂ := fun t ↦ u * ((p * t : ℝ) : ℂ)
  have hlin_c1 : ContDiff ℝ 1 lin :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))
  have hlin_maps : Set.MapsTo lin (Set.Icc (0 : ℝ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro t ht
    rw [mem_ball_zero_iff]
    dsimp only [lin]
    have hpt0 : 0 ≤ p * t := mul_nonneg hp0 ht.1
    have hpt1 : p * t ≤ p := by nlinarith [ht.2, hp0]
    rw [norm_mul, hunorm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpt0]
    exact lt_of_le_of_lt hpt1 hp1
  let δ₀ : ℝ → ℂ := fun s ↦ discAut z (u * (s : ℂ))
  let δ : ℝ → ℂ := discAut z ∘ lin
  have hdisc_c1 : ContDiffOn ℝ 1 (discAut z) (Metric.ball (0 : ℂ) 1) :=
    (((differentiableOn_discAut hz'.le).analyticOnNhd
      Metric.isOpen_ball).contDiffOn_of_completeSpace (n := 1)).restrict_scalars ℝ
  have hδ_curve : IsC1CurveIn (Metric.ball (0 : ℂ) 1) z w δ 0 1 := by
    refine ⟨zero_lt_one, hdisc_c1.comp hlin_c1.contDiffOn hlin_maps,
      fun t ht ↦ discAut_mem_ball hz (hlin_maps ht), ?_, ?_⟩
    · simp [δ, lin]
    · dsimp only [δ, lin, Function.comp_apply]
      rw [mul_one, hup, discAut_eq_moebius_neg]
      have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz' hw
      simpa [m] using hinv
  refine ⟨δ, hδ_curve, ?_⟩
  have hδ_eq : δ = fun t ↦ δ₀ (p * t + 0) := by funext t; simp [δ, δ₀, lin]
  have hnz : ‖-z‖ < 1 := by rwa [norm_neg]
  have hrderiv : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ u * (τ : ℂ)) u s := fun s ↦ by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul u
  have hrmem : ∀ s ∈ Set.uIoo (0 : ℝ) p, ‖u * (s : ℂ)‖ < 1 := by
    rw [Set.uIoo_of_le hp0]
    intro s hs
    rw [norm_mul, hunorm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
    exact lt_of_lt_of_le hs.2 hp1.le
  have hδ₀_eq : δ₀ =
      fun s : ℝ ↦ (u * (s : ℂ) - -z) / (1 - starRingEnd ℂ (-z) * (u * (s : ℂ))) := by
    funext s; exact discAut_eq_moebius_neg z _
  rw [hδ_eq, TauCeti.hyperbolicLength_comp_mul_add δ₀ p 0 0 1]
  simp only [mul_zero, add_zero, mul_one]
  rw [hδ₀_eq, TauCeti.hyperbolicLength_unitDiscMoebiusFormula_comp hnz (γ' := fun _ ↦ u)
      (fun s _ ↦ hrderiv s) hrmem,
    TauCeti.hyperbolicLength_ray hunorm hp0 hp1,
    ← TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_comm]

/-- For an open set `Ω` and a conformal isomorphism `φ` from `Ω` onto the open unit disc,
`2 * TauCeti.hyperbolicDist (φ z₁) (φ z₂)` is the least `hyperbolicDensity`-weighted length among
all $C^1$ curves in `Ω` from `z₁` to `z₂`. -/
private theorem isLeast_c1CurveLengths_of_isConformalIso
    {Ω : Set ℂ} {φ : ℂ → ℂ} (hΩo : IsOpen Ω)
    (hφ : IsConformalIso φ Ω (Metric.ball (0 : ℂ) 1))
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) :
    IsLeast {L : ℝ | ∃ (γ : ℝ → ℂ) (a b : ℝ),
      IsC1CurveIn Ω z₁ z₂ γ a b ∧
        L = TauCeti.densityLength (hyperbolicDensity Ω) γ a b}
      (2 * TauCeti.hyperbolicDist (φ z₁) (φ z₂)) := by
  constructor
  · obtain ⟨δ, hδ, hδ_len⟩ :=
      exists_isC1CurveIn_ball_hyperbolicLength_eq (hφ.mapsTo hz₁) (hφ.mapsTo hz₂)
    have hinv : IsConformalIso (Function.invFunOn φ Ω) (Metric.ball (0 : ℂ) 1) Ω := hφ.symm hΩo
    let γ : ℝ → ℂ := Function.invFunOn φ Ω ∘ δ
    have hγ_raw := hδ.comp_differentiableOn Metric.isOpen_ball hinv.differentiableOn hinv.mapsTo
    rw [hφ.leftInvOn_invFunOn hz₁, hφ.leftInvOn_invFunOn hz₂] at hγ_raw
    refine ⟨γ, 0, 1, hγ_raw, ?_⟩
    rw [densityLength_hyperbolicDensity_eq_two_mul_hyperbolicLength hΩo hφ hγ_raw]
    have hcongr : TauCeti.hyperbolicLength (φ ∘ γ) 0 1 = TauCeti.hyperbolicLength δ 0 1 := by
      refine TauCeti.hyperbolicLength_congr fun t ht ↦ ?_
      rw [Set.uIoo_of_le zero_le_one] at ht
      exact hφ.rightInvOn_invFunOn (hδ.mapsTo (Set.Ioo_subset_Icc_self ht))
    rw [hcongr, hδ_len]
  · rintro _ ⟨γ, a, b, hγ, rfl⟩
    rw [densityLength_hyperbolicDensity_eq_two_mul_hyperbolicLength hΩo hφ hγ]
    have hφγ := hγ.comp_differentiableOn hΩo hφ.differentiableOn hφ.mapsTo
    have hcont : ContinuousOn (φ ∘ γ) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hφγ.le]; exact hφγ.continuousOn
    have hcont' : ContinuousOn (derivWithin (φ ∘ γ) (Set.Icc a b)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hφγ.le]; exact hφγ.continuousOn_derivWithin
    have hderiv : ∀ t ∈ Set.uIoo a b,
        HasDerivAt (φ ∘ γ) (derivWithin (φ ∘ γ) (Set.Icc a b) t) t := by
      rw [Set.uIoo_of_le hφγ.le]; exact fun t ht ↦ hφγ.hasDerivAt_of_mem_Ioo ht
    have hmem : ∀ t ∈ Set.uIcc a b, ‖(φ ∘ γ) t‖ < 1 := by
      rw [Set.uIcc_of_le hφγ.le]; exact fun t ht ↦ mem_ball_zero_iff.mp (hφγ.mapsTo ht)
    have hle := TauCeti.hyperbolicDist_le_hyperbolicLength hcont hderiv hcont' hmem
    rw [hφγ.apply_left, hφγ.apply_right] at hle
    exact mul_le_mul_of_nonneg_left hle zero_le_two

/-- Fundamental chart formula for `hyperbolicDist`: for any open set `Ω` and any conformal
isomorphism `φ` from `Ω` onto the open unit disc, `hyperbolicDist Ω z₁ z₂` equals twice the
Poincaré distance `TauCeti.hyperbolicDist (φ z₁) (φ z₂)` of the chart images. -/
theorem hyperbolicDist_eq_two_mul_tauCeti_of_isConformalIso
    {Ω : Set ℂ} {φ : ℂ → ℂ} (hΩo : IsOpen Ω)
    (hφ : IsConformalIso φ Ω (Metric.ball (0 : ℂ) 1))
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) :
    hyperbolicDist Ω z₁ z₂ = 2 * TauCeti.hyperbolicDist (φ z₁) (φ z₂) :=
  (isLeast_c1CurveLengths_of_isConformalIso hΩo hφ hz₁ hz₂).csInf_eq

/-- On a simply connected hyperbolic domain `Ω`, `hyperbolicDist Ω z₁ z₂` is attained as the
minimum of the `hyperbolicDensity`-weighted lengths of $C^1$ curves in `Ω` from `z₁` to `z₂`. -/
theorem isLeast_c1CurveLengths {Ω : Set ℂ} (hΩ : IsSimplyConnectedHyperbolicDomain Ω)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) :
    IsLeast {L : ℝ | ∃ (γ : ℝ → ℂ) (a b : ℝ),
      IsC1CurveIn Ω z₁ z₂ γ a b ∧
        L = TauCeti.densityLength (hyperbolicDensity Ω) γ a b}
      (hyperbolicDist Ω z₁ z₂) := by
  obtain ⟨φ, hφ⟩ := hΩ.exists_isConformalIso_ball
  rw [hyperbolicDist_eq_two_mul_tauCeti_of_isConformalIso hΩ.isOpen hφ hz₁ hz₂]
  exact isLeast_c1CurveLengths_of_isConformalIso hΩ.isOpen hφ hz₁ hz₂

/-- On a simply connected hyperbolic domain `Ω`, the set of $C^1$ curve lengths between any two
points of `Ω` is nonempty. -/
theorem nonempty_c1CurveLengths {Ω : Set ℂ} (hΩ : IsSimplyConnectedHyperbolicDomain Ω)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) :
    {L : ℝ | ∃ (γ : ℝ → ℂ) (a b : ℝ),
      IsC1CurveIn Ω z₁ z₂ γ a b ∧
        L = TauCeti.densityLength (hyperbolicDensity Ω) γ a b}.Nonempty :=
  ⟨hyperbolicDist Ω z₁ z₂, (isLeast_c1CurveLengths hΩ hz₁ hz₂).1⟩

/-- Any two points of a simply connected hyperbolic domain `Ω` are joined by a $C^1$ curve on
`[0, 1]` whose `hyperbolicDensity`-weighted length equals `hyperbolicDist Ω z₁ z₂`. -/
theorem exists_isC1CurveIn_densityLength_eq_hyperbolicDist
    {Ω : Set ℂ} (hΩ : IsSimplyConnectedHyperbolicDomain Ω)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) :
    ∃ γ : ℝ → ℂ, IsC1CurveIn Ω z₁ z₂ γ 0 1 ∧
      TauCeti.densityLength (hyperbolicDensity Ω) γ 0 1 = hyperbolicDist Ω z₁ z₂ := by
  obtain ⟨φ, hφ⟩ := hΩ.exists_isConformalIso_ball
  obtain ⟨δ, hδ, hδ_len⟩ :=
    exists_isC1CurveIn_ball_hyperbolicLength_eq (hφ.mapsTo hz₁) (hφ.mapsTo hz₂)
  have hinv : IsConformalIso (Function.invFunOn φ Ω) (Metric.ball (0 : ℂ) 1) Ω := hφ.symm hΩ.isOpen
  let γ : ℝ → ℂ := Function.invFunOn φ Ω ∘ δ
  have hγ := hδ.comp_differentiableOn Metric.isOpen_ball hinv.differentiableOn hinv.mapsTo
  rw [hφ.leftInvOn_invFunOn hz₁, hφ.leftInvOn_invFunOn hz₂] at hγ
  refine ⟨γ, hγ, ?_⟩
  rw [densityLength_hyperbolicDensity_eq_two_mul_hyperbolicLength hΩ.isOpen hφ hγ,
    hyperbolicDist_eq_two_mul_tauCeti_of_isConformalIso hΩ.isOpen hφ hz₁ hz₂]
  have hcongr : TauCeti.hyperbolicLength (φ ∘ γ) 0 1 = TauCeti.hyperbolicLength δ 0 1 := by
    refine TauCeti.hyperbolicLength_congr fun t ht ↦ ?_
    rw [Set.uIoo_of_le zero_le_one] at ht
    exact hφ.rightInvOn_invFunOn (hδ.mapsTo (Set.Ioo_subset_Icc_self ht))
  rw [hcongr, hδ_len]

/-- On the open unit disc, `hyperbolicDist (Metric.ball 0 1) z₁ z₂` equals twice
`TauCeti.hyperbolicDist z₁ z₂`. -/
theorem hyperbolicDist_ball_zero_one {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1) (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) 1) :
    hyperbolicDist (Metric.ball (0 : ℂ) 1) z₁ z₂ = 2 * TauCeti.hyperbolicDist z₁ z₂ :=
  hyperbolicDist_eq_two_mul_tauCeti_of_isConformalIso Metric.isOpen_ball (isConformalIso_id _)
    hz₁ hz₂

/-- Inverse hyperbolic tangent closed form $d_{\mathbb{U}}(z, 0) = 2\,\mathrm{artanh}\,|z|$ on the
open unit disc. -/
theorem hyperbolicDist_ball_zero_right_eq_two_artanh {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0 = 2 * Real.artanh ‖z‖ := by
  rw [hyperbolicDist_ball_zero_one hz (by simp), TauCeti.hyperbolicDist_zero_right]

/-- Logarithmic closed form $d_{\mathbb{U}}(z, 0) = \log((1 + |z|) / (1 - |z|))$ on the open unit
disc. -/
theorem hyperbolicDist_ball_zero_right_eq_log {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0 = Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  rw [hyperbolicDist_ball_zero_one hz (by simp),
    TauCeti.hyperbolicDist_zero_right_eq_half_log (mem_ball_zero_iff.mp hz)]
  ring

/-- Combined logarithmic and inverse-hyperbolic-tangent closed forms
$d_{\mathbb{U}}(z, 0) = \log((1 + |z|)/(1 - |z|)) = 2\,\mathrm{artanh}\,|z|$ on the open unit
disc. -/
theorem hyperbolicDist_ball_zero_right {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0 = Real.log ((1 + ‖z‖) / (1 - ‖z‖)) ∧
      hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0 = 2 * Real.artanh ‖z‖ :=
  ⟨hyperbolicDist_ball_zero_right_eq_log hz, hyperbolicDist_ball_zero_right_eq_two_artanh hz⟩

/-- Closed form $\cosh d_{\mathbb{U}}(z, 0) = (1 + |z|^2)/(1 - |z|^2)$ on the open unit disc. -/
theorem cosh_hyperbolicDist_ball_zero_right {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Real.cosh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0) =
      (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz'
  rw [hyperbolicDist_ball_zero_one hz (by simp),
    TauCeti.cosh_two_mul_hyperbolicDist hz' (by norm_num)]
  simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_one]
  have hne : 1 - ‖z‖ ^ 2 ≠ 0 := hpos.ne'
  field_simp
  ring

/-- Closed form $\sinh d_{\mathbb{U}}(z, 0) = 2|z|/(1 - |z|^2)$ on the open unit disc. -/
theorem sinh_hyperbolicDist_ball_zero_right {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Real.sinh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0) =
      2 * ‖z‖ / (1 - ‖z‖ ^ 2) := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz'
  rw [hyperbolicDist_ball_zero_one hz (by simp), Real.sinh_two_mul,
    TauCeti.sinh_hyperbolicDist_zero_right hz', TauCeti.cosh_hyperbolicDist_zero_right hz']
  have hmul : 2 * (‖z‖ / Real.sqrt (1 - ‖z‖ ^ 2)) * (1 / Real.sqrt (1 - ‖z‖ ^ 2)) =
      2 * ‖z‖ / (Real.sqrt (1 - ‖z‖ ^ 2) * Real.sqrt (1 - ‖z‖ ^ 2)) := by ring
  rw [hmul, Real.mul_self_sqrt hpos.le]

/-- On the open right half-plane, `hyperbolicDist rightHalfPlane z₁ z₂` equals twice
`TauCeti.hyperbolicDist (cayleyToDisc z₁) (cayleyToDisc z₂)`. -/
theorem hyperbolicDist_rightHalfPlane {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ rightHalfPlane) (hz₂ : z₂ ∈ rightHalfPlane) :
    hyperbolicDist rightHalfPlane z₁ z₂ =
      2 * TauCeti.hyperbolicDist (cayleyToDisc z₁) (cayleyToDisc z₂) :=
  hyperbolicDist_eq_two_mul_tauCeti_of_isConformalIso isOpen_rightHalfPlane
    isConformalIso_cayleyToDisc hz₁ hz₂

/-- Along the positive real axis inside `rightHalfPlane`, the hyperbolic distance between `(a : ℂ)`
and `(b : ℂ)` (`0 < a`, `0 < b`) is `|Real.log (a / b)|`. -/
theorem hyperbolicDist_rightHalfPlane_ofReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    hyperbolicDist rightHalfPlane (a : ℂ) (b : ℂ) = |Real.log (a / b)| := by
  wlog hba : b ≤ a generalizing a b
  · have hsymm := this hb ha (le_of_not_ge hba)
    have hcomm : hyperbolicDist rightHalfPlane (a : ℂ) (b : ℂ) =
        hyperbolicDist rightHalfPlane (b : ℂ) (a : ℂ) := by
      rw [hyperbolicDist_rightHalfPlane (ofReal_mem_rightHalfPlane ha)
          (ofReal_mem_rightHalfPlane hb),
        hyperbolicDist_rightHalfPlane (ofReal_mem_rightHalfPlane hb)
          (ofReal_mem_rightHalfPlane ha), TauCeti.hyperbolicDist_comm]
    have hlog : Real.log (b / a) = -Real.log (a / b) := by rw [← inv_div, Real.log_inv]
    rw [hcomm, hsymm, hlog, abs_neg]
  rw [hyperbolicDist_rightHalfPlane (ofReal_mem_rightHalfPlane ha) (ofReal_mem_rightHalfPlane hb),
    TauCeti.hyperbolicDist_def]
  have ha1 : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : a + 1 ≠ 0)
  have hb1 : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : b + 1 ≠ 0)
  have hab_pos : 0 < a + b := by linarith
  have hab_c : (a : ℂ) + (b : ℂ) ≠ 0 := by exact_mod_cast hab_pos.ne'
  have hfrac : (cayleyToDisc (a : ℂ) - cayleyToDisc (b : ℂ)) /
        (1 - starRingEnd ℂ (cayleyToDisc (b : ℂ)) * cayleyToDisc (a : ℂ)) =
      (((a - b) / (a + b) : ℝ) : ℂ) := by
    have hcb : starRingEnd ℂ (cayleyToDisc (b : ℂ)) = cayleyToDisc (b : ℂ) := by
      simp [cayleyToDisc_apply]
    rw [hcb, cayleyToDisc_apply, cayleyToDisc_apply]
    have hnum : ((a : ℂ) - 1) / ((a : ℂ) + 1) - ((b : ℂ) - 1) / ((b : ℂ) + 1) =
        2 * ((a : ℂ) - (b : ℂ)) / (((a : ℂ) + 1) * ((b : ℂ) + 1)) := by
      rw [div_sub_div _ _ ha1 hb1]; ring
    have hden : 1 - ((b : ℂ) - 1) / ((b : ℂ) + 1) * (((a : ℂ) - 1) / ((a : ℂ) + 1)) =
        2 * ((a : ℂ) + (b : ℂ)) / (((a : ℂ) + 1) * ((b : ℂ) + 1)) := by
      rw [div_mul_div_comm, one_sub_div (mul_ne_zero hb1 ha1)]; congr 1 <;> ring
    have hden_ne : 2 * ((a : ℂ) + (b : ℂ)) / (((a : ℂ) + 1) * ((b : ℂ) + 1)) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hab_c) (mul_ne_zero ha1 hb1)
    rw [hnum, hden, div_eq_iff hden_ne]
    push_cast
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero ha1 hb1)
      (mul_ne_zero hab_c (mul_ne_zero ha1 hb1))]
    ring
  have hp_eq : TauCeti.pseudoHyperbolicExpr (cayleyToDisc (a : ℂ)) (cayleyToDisc (b : ℂ)) =
      (a - b) / (a + b) := by
    rw [TauCeti.pseudoHyperbolicExpr_def, hfrac, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith) hab_pos.le)]
  have hp_mem : (a - b) / (a + b) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hab_pos).mpr (by linarith), (div_le_one hab_pos).mpr (by linarith)⟩
  rw [hp_eq, Real.artanh_eq_half_log hp_mem]
  have hquot : (1 + (a - b) / (a + b)) / (1 - (a - b) / (a + b)) = a / b := by
    have hne : a + b ≠ 0 := hab_pos.ne'
    have h1 : 1 + (a - b) / (a + b) = 2 * a / (a + b) := by rw [one_add_div hne]; ring
    have h2 : 1 - (a - b) / (a + b) = 2 * b / (a + b) := by rw [one_sub_div hne]; ring
    rw [h1, h2, div_div_div_cancel_right₀ hne, mul_div_mul_left a b two_ne_zero]
  rw [hquot, abs_of_nonneg (Real.log_nonneg ((one_le_div hb).mpr hba))]
  ring

/-- The hyperbolic distance from any point of `Ω` to itself vanishes. -/
theorem hyperbolicDist_self {Ω : Set ℂ} {z : ℂ} (hz : z ∈ Ω) :
    hyperbolicDist Ω z z = 0 := by
  refine le_antisymm ?_ (hyperbolicDist_nonneg Ω z z)
  have hconst : IsC1CurveIn Ω z z (fun _ : ℝ ↦ z) 0 1 :=
    ⟨zero_lt_one, contDiffOn_const, fun _ _ ↦ hz, rfl, rfl⟩
  simpa using hyperbolicDist_le_densityLength hconst

/-- Symmetry of `hyperbolicDist` on a simply connected hyperbolic domain. -/
theorem hyperbolicDist_comm {Ω : Set ℂ} (hΩ : IsSimplyConnectedHyperbolicDomain Ω)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) :
    hyperbolicDist Ω z₁ z₂ = hyperbolicDist Ω z₂ z₁ := by
  obtain ⟨φ, hφ⟩ := hΩ.exists_isConformalIso_ball
  rw [hyperbolicDist_eq_two_mul_tauCeti_of_isConformalIso hΩ.isOpen hφ hz₁ hz₂,
    hyperbolicDist_eq_two_mul_tauCeti_of_isConformalIso hΩ.isOpen hφ hz₂ hz₁,
    TauCeti.hyperbolicDist_comm]

/-- Triangle inequality for `hyperbolicDist` on a simply connected hyperbolic domain. -/
theorem hyperbolicDist_triangle {Ω : Set ℂ} (hΩ : IsSimplyConnectedHyperbolicDomain Ω)
    {z₁ z₂ z₃ : ℂ} (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) (hz₃ : z₃ ∈ Ω) :
    hyperbolicDist Ω z₁ z₃ ≤ hyperbolicDist Ω z₁ z₂ + hyperbolicDist Ω z₂ z₃ := by
  obtain ⟨φ, hφ⟩ := hΩ.exists_isConformalIso_ball
  rw [hyperbolicDist_eq_two_mul_tauCeti_of_isConformalIso hΩ.isOpen hφ hz₁ hz₃,
    hyperbolicDist_eq_two_mul_tauCeti_of_isConformalIso hΩ.isOpen hφ hz₁ hz₂,
    hyperbolicDist_eq_two_mul_tauCeti_of_isConformalIso hΩ.isOpen hφ hz₂ hz₃, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (TauCeti.hyperbolicDist_triangle (hφ.mapsTo hz₁) (hφ.mapsTo hz₃) (hφ.mapsTo hz₂))
    zero_le_two

/-- Separation of points for `hyperbolicDist` on a simply connected hyperbolic domain. -/
theorem hyperbolicDist_eq_zero_iff {Ω : Set ℂ} (hΩ : IsSimplyConnectedHyperbolicDomain Ω)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) :
    hyperbolicDist Ω z₁ z₂ = 0 ↔ z₁ = z₂ := by
  obtain ⟨φ, hφ⟩ := hΩ.exists_isConformalIso_ball
  rw [hyperbolicDist_eq_two_mul_tauCeti_of_isConformalIso hΩ.isOpen hφ hz₁ hz₂,
    mul_eq_zero, or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0),
    TauCeti.hyperbolicDist_eq_zero_iff_of_mem_ball (hφ.mapsTo hz₁) (hφ.mapsTo hz₂),
    hφ.injOn.eq_iff hz₁ hz₂]

/-- Type carrier equipping a simply connected hyperbolic domain $\Omega$ with the hyperbolic metric
$d_\Omega$ without clashing with the Euclidean subspace metric on `↥Ω`. -/
@[expose]
def HyperbolicDomainSpace (Ω : Set ℂ) (_hΩ : IsSimplyConnectedHyperbolicDomain Ω) : Type := ↥Ω

/-- Canonical equivalence from the Euclidean subtype `↥Ω` to `HyperbolicDomainSpace Ω hΩ`. -/
@[expose]
def toHyperbolicDomainSpace (Ω : Set ℂ) (hΩ : IsSimplyConnectedHyperbolicDomain Ω) :
    ↥Ω ≃ HyperbolicDomainSpace Ω hΩ := Equiv.refl ↥Ω

/-- Canonical equivalence from `HyperbolicDomainSpace Ω hΩ` back to the subtype `↥Ω`. -/
@[expose]
def ofHyperbolicDomainSpace {Ω : Set ℂ} {hΩ : IsSimplyConnectedHyperbolicDomain Ω} :
    HyperbolicDomainSpace Ω hΩ ≃ ↥Ω := (toHyperbolicDomainSpace Ω hΩ).symm

/-- `ofHyperbolicDomainSpace` is a left inverse to `toHyperbolicDomainSpace`. -/
@[simp, grind =]
theorem ofHyperbolicDomainSpace_toHyperbolicDomainSpace
    {Ω : Set ℂ} {hΩ : IsSimplyConnectedHyperbolicDomain Ω} (z : ↥Ω) :
    ofHyperbolicDomainSpace (toHyperbolicDomainSpace Ω hΩ z) = z := rfl

/-- `toHyperbolicDomainSpace` is a left inverse to `ofHyperbolicDomainSpace`. -/
@[simp, grind =]
theorem toHyperbolicDomainSpace_ofHyperbolicDomainSpace
    {Ω : Set ℂ} {hΩ : IsSimplyConnectedHyperbolicDomain Ω} (z : HyperbolicDomainSpace Ω hΩ) :
    toHyperbolicDomainSpace Ω hΩ (ofHyperbolicDomainSpace z) = z := rfl

/-- Metric space structure `(Ω, d_Ω)` on a simply connected hyperbolic domain `Ω`. -/
noncomputable instance instMetricSpaceHyperbolicDomainSpace
    (Ω : Set ℂ) (hΩ : IsSimplyConnectedHyperbolicDomain Ω) :
    MetricSpace (HyperbolicDomainSpace Ω hΩ) where
  dist z w :=
    hyperbolicDist Ω (ofHyperbolicDomainSpace z).1 (ofHyperbolicDomainSpace w).1
  dist_self z := hyperbolicDist_self (ofHyperbolicDomainSpace z).2
  dist_comm z w :=
    hyperbolicDist_comm hΩ (ofHyperbolicDomainSpace z).2 (ofHyperbolicDomainSpace w).2
  dist_triangle z w u :=
    hyperbolicDist_triangle hΩ (ofHyperbolicDomainSpace z).2
      (ofHyperbolicDomainSpace w).2 (ofHyperbolicDomainSpace u).2
  eq_of_dist_eq_zero {z w} h :=
    ofHyperbolicDomainSpace.injective <| Subtype.ext <|
      (hyperbolicDist_eq_zero_iff hΩ
        (ofHyperbolicDomainSpace z).2 (ofHyperbolicDomainSpace w).2).mp h

/-- Distance evaluation in `HyperbolicDomainSpace Ω hΩ`. -/
@[simp, grind =]
theorem HyperbolicDomainSpace.dist_eq {Ω : Set ℂ} {hΩ : IsSimplyConnectedHyperbolicDomain Ω}
    (z w : HyperbolicDomainSpace Ω hΩ) :
    dist z w =
      hyperbolicDist Ω (ofHyperbolicDomainSpace z).1 (ofHyperbolicDomainSpace w).1 := rfl

/-! ### The Schwarz–Pick Lemma and Conformal Isometries -/

/-- Infinitesimal Schwarz–Pick inequality across simply connected hyperbolic domains: every
holomorphic map `f : Ω₁ → Ω₂` satisfies
$\rho_{\Omega_2}(f(z)) |f'(z)| \le \rho_{\Omega_1}(z)$ at every $z \in \Omega_1$. -/
theorem schwarz_pick_density {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁)
    (hΩ₂ : IsSimplyConnectedHyperbolicDomain Ω₂)
    (hf : DifferentiableOn ℂ f Ω₁) (hmaps : Set.MapsTo f Ω₁ Ω₂)
    {z : ℂ} (hz : z ∈ Ω₁) :
    hyperbolicDensity Ω₂ (f z) * ‖deriv f z‖ ≤ hyperbolicDensity Ω₁ z := by
  obtain ⟨φ₁, hφ₁⟩ := hΩ₁.exists_isConformalIso_ball
  obtain ⟨φ₂, hφ₂⟩ := hΩ₂.exists_isConformalIso_ball
  rw [hyperbolicDensity_eq_of_isConformalIso hΩ₂.isOpen hφ₂ (hmaps hz),
    hyperbolicDensity_eq_of_isConformalIso hΩ₁.isOpen hφ₁ hz]
  exact unitDiscDensity_comp_mul_norm_deriv_le hΩ₁.isOpen hΩ₂.isOpen hφ₁ hφ₂ hf hmaps hz

/-- Integrated Schwarz–Pick inequality across simply connected hyperbolic domains: every
holomorphic map `f : Ω₁ → Ω₂` contracts hyperbolic distance,
$d_{\Omega_2}(f(z_1), f(z_2)) \le d_{\Omega_1}(z_1, z_2)$ for all $z_1, z_2 \in \Omega_1$. -/
theorem schwarz_pick_dist {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁)
    (hΩ₂ : IsSimplyConnectedHyperbolicDomain Ω₂)
    (hf : DifferentiableOn ℂ f Ω₁) (hmaps : Set.MapsTo f Ω₁ Ω₂)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω₁) (hz₂ : z₂ ∈ Ω₁) :
    hyperbolicDist Ω₂ (f z₁) (f z₂) ≤ hyperbolicDist Ω₁ z₁ z₂ := by
  obtain ⟨γ, hγ, hlen⟩ := exists_isC1CurveIn_densityLength_eq_hyperbolicDist hΩ₁ hz₁ hz₂
  have hfγ : IsC1CurveIn Ω₂ (f z₁) (f z₂) (f ∘ γ) 0 1 :=
    hγ.comp_differentiableOn hΩ₁.isOpen hf hmaps
  refine (hyperbolicDist_le_densityLength hfγ).trans (hlen ▸ ?_)
  have hd_γ : ContinuousOn (derivWithin γ (Set.Icc 0 1)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact hγ.continuousOn_derivWithin
  have hd_fγ : ContinuousOn (derivWithin (f ∘ γ) (Set.Icc 0 1)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact hfγ.continuousOn_derivWithin
  have hcont_γ : ContinuousOn γ (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact hγ.continuousOn
  have hcont_fγ : ContinuousOn (f ∘ γ) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact hfγ.continuousOn
  have hint₁ : IntervalIntegrable
      (fun t ↦ hyperbolicDensity Ω₂ ((f ∘ γ) t) * ‖deriv (f ∘ γ) t‖)
      MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn
        (fun t ↦ hyperbolicDensity Ω₂ ((f ∘ γ) t) * ‖derivWithin (f ∘ γ) (Set.Icc 0 1) t‖)
        (Set.uIcc 0 1) :=
      ((continuousOn_hyperbolicDensity hΩ₂).comp hcont_fγ
        (by rw [Set.uIcc_of_le zero_le_one]; exact hfγ.mapsTo)).mul hd_fγ.norm
    refine hcont.intervalIntegrable.congr_uIoo fun t ht ↦ ?_
    rw [Set.uIoo_of_le zero_le_one] at ht
    rw [(hfγ.hasDerivAt_of_mem_Ioo ht).deriv]
  have hint₂ : IntervalIntegrable
      (fun t ↦ hyperbolicDensity Ω₁ (γ t) * ‖deriv γ t‖)
      MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn
        (fun t ↦ hyperbolicDensity Ω₁ (γ t) * ‖derivWithin γ (Set.Icc 0 1) t‖)
        (Set.uIcc 0 1) :=
      ((continuousOn_hyperbolicDensity hΩ₁).comp hcont_γ
        (by rw [Set.uIcc_of_le zero_le_one]; exact hγ.mapsTo)).mul hd_γ.norm
    refine hcont.intervalIntegrable.congr_uIoo fun t ht ↦ ?_
    rw [Set.uIoo_of_le zero_le_one] at ht
    rw [(hγ.hasDerivAt_of_mem_Ioo ht).deriv]
  refine TauCeti.densityLength_le_densityLength hint₁ hint₂ (.of_forall fun t ht ↦ ?_)
  rw [Set.uIoo_of_le zero_le_one] at ht
  have hmem : γ t ∈ Ω₁ := hγ.mapsTo (Set.Ioo_subset_Icc_self ht)
  have hdγ := hγ.hasDerivAt_of_mem_Ioo ht
  have hdf : HasDerivAt f (deriv f (γ t)) (γ t) :=
    (hf.differentiableAt (hΩ₁.isOpen.mem_nhds hmem)).hasDerivAt
  have hdfγ : HasDerivAt (f ∘ γ) (derivWithin γ (Set.Icc 0 1) t * deriv f (γ t)) t := by
    simpa [smul_eq_mul] using hdf.scomp t hdγ
  rw [hdγ.deriv, hdfγ.deriv, Function.comp_apply, norm_mul, mul_comm ‖_‖ ‖deriv f (γ t)‖,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (schwarz_pick_density hΩ₁ hΩ₂ hf hmaps hmem) (norm_nonneg _)

/-- Equality in the infinitesimal Schwarz–Pick lemma for conformal isomorphisms: if `f` is a
conformal isomorphism from `Ω₁` onto `Ω₂`, then
$\rho_{\Omega_2}(f(z)) |f'(z)| = \rho_{\Omega_1}(z)$ for all $z \in \Omega_1$. -/
theorem hyperbolicDensity_comp_eq_of_isConformalIso {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁)
    (hΩ₂ : IsSimplyConnectedHyperbolicDomain Ω₂)
    (hf : IsConformalIso f Ω₁ Ω₂) {z : ℂ} (hz : z ∈ Ω₁) :
    hyperbolicDensity Ω₂ (f z) * ‖deriv f z‖ = hyperbolicDensity Ω₁ z := by
  refine le_antisymm (schwarz_pick_density hΩ₁ hΩ₂ hf.differentiableOn hf.mapsTo hz) ?_
  have hinv := hf.symm hΩ₁.isOpen
  have hle := schwarz_pick_density hΩ₂ hΩ₁ hinv.differentiableOn hinv.mapsTo (hf.mapsTo hz)
  rw [hf.leftInvOn_invFunOn hz, hf.deriv_invFunOn hΩ₁.isOpen hz, norm_inv] at hle
  have hdf_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr (hf.deriv_ne_zero hΩ₁.isOpen hz)
  have hmul := mul_le_mul_of_nonneg_right hle hdf_pos.le
  rwa [mul_assoc, inv_mul_cancel₀ hdf_pos.ne', mul_one] at hmul

/-- Equality in the distance Schwarz–Pick lemma for conformal isomorphisms: if `f` is a conformal
isomorphism from `Ω₁` onto `Ω₂`, then $d_{\Omega_2}(f(z_1), f(z_2)) = d_{\Omega_1}(z_1, z_2)$ for
all $z_1, z_2 \in \Omega_1$. -/
theorem hyperbolicDist_map_eq_of_isConformalIso {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁)
    (hΩ₂ : IsSimplyConnectedHyperbolicDomain Ω₂)
    (hf : IsConformalIso f Ω₁ Ω₂) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Ω₁) (hz₂ : z₂ ∈ Ω₁) :
    hyperbolicDist Ω₂ (f z₁) (f z₂) = hyperbolicDist Ω₁ z₁ z₂ := by
  refine le_antisymm (schwarz_pick_dist hΩ₁ hΩ₂ hf.differentiableOn hf.mapsTo hz₁ hz₂) ?_
  have hinv := hf.symm hΩ₁.isOpen
  have hle :=
    schwarz_pick_dist hΩ₂ hΩ₁ hinv.differentiableOn hinv.mapsTo (hf.mapsTo hz₁) (hf.mapsTo hz₂)
  rwa [hf.leftInvOn_invFunOn hz₁, hf.leftInvOn_invFunOn hz₂] at hle

/-- Every conformal isomorphism `f` from `Ω₁` onto `Ω₂` induces a metric-space isometric
equivalence `(Ω₁, d_{Ω₁}) ≃ᵢ (Ω₂, d_{Ω₂})`. -/
noncomputable def IsConformalIso.toHyperbolicIsometryEquiv
    {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁)
    (hΩ₂ : IsSimplyConnectedHyperbolicDomain Ω₂)
    (hf : IsConformalIso f Ω₁ Ω₂) :
    HyperbolicDomainSpace Ω₁ hΩ₁ ≃ᵢ HyperbolicDomainSpace Ω₂ hΩ₂ where
  toEquiv :=
    { toFun := fun z ↦
        toHyperbolicDomainSpace Ω₂ hΩ₂
          ⟨f (ofHyperbolicDomainSpace z).1, hf.mapsTo (ofHyperbolicDomainSpace z).2⟩
      invFun := fun w ↦
        toHyperbolicDomainSpace Ω₁ hΩ₁
          ⟨Function.invFunOn f Ω₁ (ofHyperbolicDomainSpace w).1,
            (hf.symm hΩ₁.isOpen).mapsTo (ofHyperbolicDomainSpace w).2⟩
      left_inv := fun z ↦ by
        apply ofHyperbolicDomainSpace.injective
        ext
        simp [hf.leftInvOn_invFunOn (ofHyperbolicDomainSpace z).2]
      right_inv := fun w ↦ by
        apply ofHyperbolicDomainSpace.injective
        ext
        simp [hf.rightInvOn_invFunOn (ofHyperbolicDomainSpace w).2] }
  isometry_toFun := Isometry.of_dist_eq fun z₁ z₂ ↦ by
    simp only [HyperbolicDomainSpace.dist_eq, ofHyperbolicDomainSpace_toHyperbolicDomainSpace]
    exact hyperbolicDist_map_eq_of_isConformalIso hΩ₁ hΩ₂ hf
      (ofHyperbolicDomainSpace z₁).2 (ofHyperbolicDomainSpace z₂).2

/-- Pointwise evaluation of `IsConformalIso.toHyperbolicIsometryEquiv` in ambient `ℂ`
coordinates. -/
@[simp, grind =]
theorem IsConformalIso.coe_ofHyperbolicDomainSpace_toHyperbolicIsometryEquiv_apply
    {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁)
    (hΩ₂ : IsSimplyConnectedHyperbolicDomain Ω₂)
    (hf : IsConformalIso f Ω₁ Ω₂) (z : HyperbolicDomainSpace Ω₁ hΩ₁) :
    (ofHyperbolicDomainSpace (hf.toHyperbolicIsometryEquiv hΩ₁ hΩ₂ z)).1 =
      f (ofHyperbolicDomainSpace z).1 := by
  simp [IsConformalIso.toHyperbolicIsometryEquiv]

/-- Pointwise evaluation of the inverse of `IsConformalIso.toHyperbolicIsometryEquiv` in ambient
`ℂ` coordinates. -/
@[simp, grind =]
theorem IsConformalIso.coe_ofHyperbolicDomainSpace_toHyperbolicIsometryEquiv_symm_apply
    {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hΩ₁ : IsSimplyConnectedHyperbolicDomain Ω₁)
    (hΩ₂ : IsSimplyConnectedHyperbolicDomain Ω₂)
    (hf : IsConformalIso f Ω₁ Ω₂) (w : HyperbolicDomainSpace Ω₂ hΩ₂) :
    (ofHyperbolicDomainSpace ((hf.toHyperbolicIsometryEquiv hΩ₁ hΩ₂).symm w)).1 =
      Function.invFunOn f Ω₁ (ofHyperbolicDomainSpace w).1 := by
  simp [IsConformalIso.toHyperbolicIsometryEquiv, IsometryEquiv.symm]

end Papers.arxiv_2501_09880
