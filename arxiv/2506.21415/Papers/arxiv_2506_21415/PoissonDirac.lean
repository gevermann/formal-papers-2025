module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, D. A. Kaltsas, P. J. Morrison,
   E. Tassi, G. N. Throumoulopoulos, "Hamiltonian formulation of the quasineutral Vlasov-Poisson
   system", arXiv:2506.21415 (v2), https://arxiv.org/abs/2506.21415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21415.Collectivization
public import Papers.arxiv_2506_21415.MomentTransform

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Poisson-Dirac Submanifold Structure of the Slow Manifold $\Sigma$ and QNVP Bracket

This module formalizes Section III (`manuscript.tex:323-401`, Proposition 1 `PD_proposition`) of
`arXiv:2506.21415v2`, under standard Lean axioms:

1. **Slow manifold $\Sigma$, tangent space $T_\sigma\Sigma$, and annihilator
$T_\sigma\Sigma^\circ$**
   (`manuscript.tex:326-346`): `IsOnSlowManifold`, `isOnSlowManifold_const_iff`,
   `IsSlowManifoldTangent`, `IsSlowManifoldAnnihilator`, `sStarPairing_eq_zero_of_annihilator`, and
   `isSlowManifoldAnnihilator_iff_pairing_zero`.
2. **Poisson bivector image $\widehat{\pi}_E(T_\sigma\Sigma^\circ)$ and transversality**
   (`delta_n_biv`–`delta_varrho_biv`, `manuscript.tex:348, 370-374`):
   `slowManifoldAnnihilatorImage` and `slowManifold_poissonDirac_transverse` (Proposition 1 Part A).
3. **Unique transverse covector extension $\widetilde{dG_\sigma}$** (`manuscript.tex:366-386`):
   `IsSlowManifoldCovec`, `slowManifoldPsi`, `slowManifoldCovecExtension`,
   `IsRegularCovec.slowManifoldCovecExtension`, `sStarPairing_slowManifoldCovecExtension_tangent`,
   and `sStarPairing_slowManifoldCovecExtension_annihilator`.
4. **Induced QNVP Poisson bracket $\{\cdot, \cdot\}_\Sigma$ and Proposition 1 Part B**
   (`QNVP_cbracket`, `manuscript.tex:389-400`): `qnvpBracketCovec`, `qnvpBracket`,
   `qnvpBracketCovec_eq_centeredBracketCovec_extension`, and `qnvpBracketCovec_skew`.

-/

public section

noncomputable section

namespace Papers.arxiv_2506_21415

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Papers.arxiv_2506_21415

/-! ### 1. Slow Manifold $\Sigma$, Tangent Space $T_\sigma\Sigma$, and Annihilator -/

/-- Membership in the $\delta = 0$ slow manifold $\Sigma \subset \mathfrak{s}^*$ defined by
$\partial_{\bm{q}} n = 0$ and $\partial_{\bm{q}} \cdot \bm{P} = 0$ (`manuscript.tex:328`). -/
def IsOnSlowManifold (m : AmbientTriple) : Prop :=
  (∀ z, torusGrad m.1 z = 0) ∧ (∀ z, torusDiv m.2.1 z = 0)

theorem isOnSlowManifold_def (m : AmbientTriple) :
    IsOnSlowManifold m = ((∀ z, torusGrad m.1 z = 0) ∧ (∀ z, torusDiv m.2.1 z = 0)) := by rfl

theorem isOnSlowManifold_iff (m : AmbientTriple) :
    IsOnSlowManifold m ↔ (∀ z, torusGrad m.1 z = 0) ∧ (∀ z, torusDiv m.2.1 z = 0) := by rfl

/-- Characterization of `IsOnSlowManifold` for smooth densities $n$: $n(\bm{q}) \equiv n_0$ is
spatially constant and $\partial_{\bm{q}} \cdot \bm{P} = 0$ (`manuscript.tex:328, 340`). -/
theorem isOnSlowManifold_const_iff {m : AmbientTriple} (hm : IsSmoothTorus m.1) :
    IsOnSlowManifold m ↔ (∃ n₀ : ℝ, m.1 = fun _ ↦ n₀) ∧ (∀ z, torusDiv m.2.1 z = 0) := by
  rw [isOnSlowManifold_iff, torusGrad_eq_zero_iff_const hm]
  constructor
  · rintro ⟨⟨n₀, hn₀⟩, hdiv⟩
    exact ⟨⟨n₀, funext hn₀⟩, hdiv⟩
  · rintro ⟨⟨n₀, hn₀⟩, hdiv⟩
    exact ⟨⟨n₀, fun z ↦ congr_fun hn₀ z⟩, hdiv⟩

/-- Membership in the tangent space $T_\sigma\Sigma \subset T_\sigma\mathfrak{s}^*$ at
$\sigma \in \Sigma$: spatially constant $\delta n_0$ and divergence-free $\delta\bm{\pi}$
(`manuscript.tex:342`). -/
def IsSlowManifoldTangent (δz : AmbientTriple) : Prop :=
  IsOnSlowManifold δz

theorem isSlowManifoldTangent_def (δz : AmbientTriple) :
    IsSlowManifoldTangent δz = IsOnSlowManifold δz := by rfl

theorem isSlowManifoldTangent_iff (δz : AmbientTriple) :
    IsSlowManifoldTangent δz ↔ (∀ z, torusGrad δz.1 z = 0) ∧ (∀ z, torusDiv δz.2.1 z = 0) := by
  rfl

/-- Membership in the annihilator $T_\sigma\Sigma^\circ \subset T_\sigma^*\mathfrak{s}^*$:
$\int \delta n^*\,d\bm{q} = 0$, $\delta\bm{P}^* = \partial_{\bm{q}}\delta\Phi^*$ for a smooth
zero-mean $\delta\Phi^*$, and $\delta\varrho^* = 0$ (`manuscript.tex:346`). -/
def IsSlowManifoldAnnihilator (α : SemidirectAlg) : Prop :=
  (∫ z, α.1.1 z ∂torusMeasure = 0) ∧
    (∃ δΦ : Torus2 → ℝ, IsSmoothTorus δΦ ∧ (∫ z, δΦ z ∂torusMeasure = 0) ∧
      α.1.2 = torusGrad δΦ) ∧
    (α.2 = 0)

theorem isSlowManifoldAnnihilator_def (α : SemidirectAlg) :
    IsSlowManifoldAnnihilator α =
      ((∫ z, α.1.1 z ∂torusMeasure = 0) ∧
        (∃ δΦ : Torus2 → ℝ, IsSmoothTorus δΦ ∧ (∫ z, δΦ z ∂torusMeasure = 0) ∧
          α.1.2 = torusGrad δΦ) ∧
        (α.2 = 0)) := by rfl

theorem isSlowManifoldAnnihilator_iff (α : SemidirectAlg) :
    IsSlowManifoldAnnihilator α ↔
      (∫ z, α.1.1 z ∂torusMeasure = 0) ∧
        (∃ δΦ : Torus2 → ℝ, IsSmoothTorus δΦ ∧ (∫ z, δΦ z ∂torusMeasure = 0) ∧
          α.1.2 = torusGrad δΦ) ∧
        (α.2 = 0) := by rfl

/-- Every covector $\alpha \in T_\sigma\Sigma^\circ$ annihilates every tangent vector
$\delta z \in T_\sigma\Sigma$ under `sStarPairing` (`manuscript.tex:346`). -/
theorem sStarPairing_eq_zero_of_annihilator {α : SemidirectAlg} (_hα : IsRegularCovec α)
    (hα_ann : IsSlowManifoldAnnihilator α) {δz : AmbientTriple} (hδz : IsRegularAmbient δz)
    (hδz_tan : IsSlowManifoldTangent δz) :
    sStarPairing δz α = 0 := by
  rw [isRegularAmbient_iff] at hδz
  rw [isSlowManifoldTangent_iff] at hδz_tan
  rw [isSlowManifoldAnnihilator_iff] at hα_ann
  obtain ⟨n₀, hn₀⟩ := (torusGrad_eq_zero_iff_const hδz.1).mp hδz_tan.1
  obtain ⟨δΦ, hδΦ_sm, _, hα2_eq⟩ := hα_ann.2.1
  have h1 : (∫ z, α.1.1 z * δz.1 z ∂torusMeasure) = 0 := by
    have hpt : (fun z ↦ α.1.1 z * δz.1 z) = fun z ↦ n₀ * α.1.1 z := by
      ext z; rw [hn₀ z]; ring
    rw [hpt, integral_const_mul, hα_ann.1, mul_zero]
  have h2 : (∫ z, ⟪α.1.2 z, δz.2.1 z⟫_ℝ ∂torusMeasure) = 0 := by
    rw [hα2_eq]
    exact integral_torusGrad_inner_eq_zero_of_divFree hδΦ_sm hδz.2.1 hδz_tan.2
  have h3 : (∫ z, ∫ v, α.2 z v * δz.2.2 z v ∂volume ∂torusMeasure) = 0 := by
    simp [hα_ann.2.2]
  rw [sStarPairing_def, h1, h2, h3]
  ring

/-- Converse characterization of $T_\sigma\Sigma^\circ$: a regular covector $\alpha \in
\mathfrak{s}$ belongs to `IsSlowManifoldAnnihilator` if and only if it pairs to zero with every
regular `IsSlowManifoldTangent` vector (`manuscript.tex:346`). -/
theorem isSlowManifoldAnnihilator_iff_pairing_zero {α : SemidirectAlg} (hα : IsRegularCovec α) :
    IsSlowManifoldAnnihilator α ↔
      ∀ δz : AmbientTriple, IsRegularAmbient δz → IsSlowManifoldTangent δz →
        sStarPairing δz α = 0 := by
  refine ⟨fun hα_ann δz hδz hδz_tan ↦ sStarPairing_eq_zero_of_annihilator hα hα_ann hδz hδz_tan,
    fun hpair ↦ ?_⟩
  rw [isRegularCovec_iff] at hα
  refine ⟨?_, ?_, ?_⟩
  · have hreg : IsRegularAmbient ((fun _ ↦ (1 : ℝ)), (0 : Torus2 → Vec2), (0 : PhaseFn)) :=
      (isRegularAmbient_iff _).mpr
        ⟨isSmoothTorus_const 1, isSmoothTorusVec_const 0, isSchwartzPhase_zero⟩
    have htan : IsSlowManifoldTangent ((fun _ ↦ (1 : ℝ)), (0 : Torus2 → Vec2), (0 : PhaseFn)) :=
      (isSlowManifoldTangent_iff _).mpr ⟨fun z ↦ by simp, fun z ↦ by simp⟩
    have hp := hpair _ hreg htan
    simpa [sStarPairing_def] using hp
  · refine ⟨hodgePotential α.1.2, hα.2.1.hodgePotential, integral_hodgePotential_eq_zero hα.2.1,
      ?_⟩
    let w : Torus2 → Vec2 := lerayProj α.1.2
    have hw_sm : IsSmoothTorusVec w := hα.2.1.lerayProj
    have hw_div : ∀ z, torusDiv w z = 0 := torusDiv_lerayProj hα.2.1
    have hreg : IsRegularAmbient ((0 : Torus2 → ℝ), w, (0 : PhaseFn)) :=
      (isRegularAmbient_iff _).mpr ⟨isSmoothTorus_const 0, hw_sm, isSchwartzPhase_zero⟩
    have htan : IsSlowManifoldTangent ((0 : Torus2 → ℝ), w, (0 : PhaseFn)) :=
      (isSlowManifoldTangent_iff _).mpr ⟨fun z ↦ by simp [torusGrad_def], hw_div⟩
    have hp := hpair _ hreg htan
    have h_inner_αw : (∫ z, ⟪α.1.2 z, w z⟫_ℝ ∂torusMeasure) = 0 := by
      simpa [sStarPairing_def] using hp
    have h_inner_ww : (∫ z, ⟪w z, w z⟫_ℝ ∂torusMeasure) = 0 := by
      have hproj := integral_inner_lerayProj_of_divFree hα.2.1 hw_sm hw_div
      rw [hproj, h_inner_αw]
    have hnonneg : 0 ≤ᵐ[torusMeasure] fun z ↦ ⟪w z, w z⟫_ℝ :=
      Eventually.of_forall fun z ↦ real_inner_self_nonneg
    have hae : (fun z ↦ ⟪w z, w z⟫_ℝ) =ᵐ[torusMeasure] (0 : Torus2 → ℝ) :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg (hw_sm.inner_fun hw_sm).integrable).mp h_inner_ww
    have heq : (fun z ↦ ⟪w z, w z⟫_ℝ) = (0 : Torus2 → ℝ) :=
      ((hw_sm.inner_fun hw_sm).continuous.ae_eq_iff_eq torusMeasure continuous_const).mp hae
    ext z i
    have hwz : w z = 0 := inner_self_eq_zero.mp (congr_fun heq z)
    have hd := congrArg (fun v : Vec2 ↦ v i) (hodge_decomp_eq α.1.2 z)
    have hwi : w z i = 0 := congrArg (fun v : Vec2 ↦ v i) hwz
    dsimp only [w] at hwi
    simp only [PiLp.add_apply] at hd
    linarith
  · ext z v
    refine eq_zero_of_phase_integral_mul_eq_zero hα.2.2 (fun δϱ hδϱ ↦ ?_) z v
    have hreg : IsRegularAmbient ((0 : Torus2 → ℝ), (0 : Torus2 → Vec2), δϱ) :=
      (isRegularAmbient_iff _).mpr ⟨isSmoothTorus_const 0, isSmoothTorusVec_const 0, hδϱ⟩
    have htan : IsSlowManifoldTangent ((0 : Torus2 → ℝ), (0 : Torus2 → Vec2), δϱ) :=
      (isSlowManifoldTangent_iff _).mpr
        ⟨fun w ↦ by simp [torusGrad_def], fun w ↦ by simp [torusDiv_def]⟩
    have hp := hpair _ hreg htan
    simpa [sStarPairing_def] using hp

/-! ### 2. Poisson Bivector Image $\widehat{\pi}_E(T_\sigma\Sigma^\circ)$ and Part A Transversality
-/

/-- Image $\widehat{\pi}_E(\delta n^*, \partial_{\bm{q}}\delta\Phi^*, 0) \in T_\sigma\mathfrak{s}^*$
of an annihilator covector under the transformed Poisson tensor at $\sigma = (n_0, \bm{\pi},
\varrho) \in \Sigma$ (`delta_n_biv`–`delta_varrho_biv`, `manuscript.tex:370-374`). -/
def slowManifoldAnnihilatorImage (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (δnStar δΦStar : Torus2 → ℝ) : AmbientTriple :=
  ((fun z ↦ -ε * n₀ * torusLaplacian δΦStar z),
   (fun z ↦ -ε • torusGrad (fun w ↦ ⟪vField w, torusGrad δΦStar w⟫_ℝ) z -
     (ε * torusLaplacian δΦStar z) • vField z -
     (ε * n₀ * fluidVorticity (fun _ ↦ n₀) vField z) • rotJ (torusGrad δΦStar z) -
     (ε * n₀) • torusGrad δnStar z +
     (n₀ * B z) • rotJ (torusGrad δΦStar z)),
   (fun z ξ ↦ -ε * ⟪torusGrad δΦStar z, phaseSpatialGrad ϱ z ξ⟫_ℝ +
     velDiv (fun w η ↦ (ε * ϱ w η) • torusGrad (fun y ↦ ⟪η, torusGrad δΦStar y⟫_ℝ) w) z ξ))

theorem slowManifoldAnnihilatorImage_def (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ)
    (vField : Torus2 → Vec2) (ϱ : PhaseFn) (δnStar δΦStar : Torus2 → ℝ) :
    slowManifoldAnnihilatorImage ε B n₀ vField ϱ δnStar δΦStar =
      ((fun z ↦ -ε * n₀ * torusLaplacian δΦStar z),
       (fun z ↦ -ε • torusGrad (fun w ↦ ⟪vField w, torusGrad δΦStar w⟫_ℝ) z -
         (ε * torusLaplacian δΦStar z) • vField z -
         (ε * n₀ * fluidVorticity (fun _ ↦ n₀) vField z) • rotJ (torusGrad δΦStar z) -
         (ε * n₀) • torusGrad δnStar z +
         (n₀ * B z) • rotJ (torusGrad δΦStar z)),
       (fun z ξ ↦ -ε * ⟪torusGrad δΦStar z, phaseSpatialGrad ϱ z ξ⟫_ℝ +
         velDiv (fun w η ↦ (ε * ϱ w η) • torusGrad (fun y ↦ ⟪η,
           torusGrad δΦStar y⟫_ℝ) w) z ξ)) := by
  rfl

/-- **Proposition 1 Part A** (`PD_proposition`, `manuscript.tex:348`): Poisson-Dirac transversality
$T_\sigma\Sigma \cap \widehat{\pi}_E(T_\sigma\Sigma^\circ) = \{0\}$ at every $\sigma = (n_0,
\bm{\pi},
\varrho) \in \Sigma$ with $n_0 \neq 0$ and $\epsilon \neq 0$. -/
theorem slowManifold_poissonDirac_transverse {ε n₀ : ℝ} (hε : ε ≠ 0) (hn₀ : n₀ ≠ 0)
    (B : Torus2 → ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn)
    {δnStar δΦStar : Torus2 → ℝ}
    (hδn : IsSmoothTorus δnStar) (hδn_mean : ∫ z, δnStar z ∂torusMeasure = 0)
    (hδΦ : IsSmoothTorus δΦStar) (hδΦ_mean : ∫ z, δΦStar z ∂torusMeasure = 0)
    (htan : IsSlowManifoldTangent
      (slowManifoldAnnihilatorImage ε B n₀ vField ϱ δnStar δΦStar)) :
    δΦStar = 0 ∧ δnStar = 0 ∧
      slowManifoldAnnihilatorImage ε B n₀ vField ϱ δnStar δΦStar = 0 := by
  rw [isSlowManifoldTangent_iff, slowManifoldAnnihilatorImage_def] at htan
  have h1_sm : IsSmoothTorus (fun z ↦ -ε * n₀ * torusLaplacian δΦStar z) :=
    hδΦ.torusLaplacian.const_mul (-ε * n₀)
  obtain ⟨c, hc⟩ := (torusGrad_eq_zero_iff_const h1_sm).mp htan.1
  have hc_zero : c = 0 := by
    have hint_c : (∫ z, (-ε * n₀ * torusLaplacian δΦStar z) ∂torusMeasure) =
        (2 * Real.pi) ^ 2 * c := by
      have hfun : (fun z ↦ -ε * n₀ * torusLaplacian δΦStar z) = fun _ ↦ c := funext hc
      rw [hfun, integral_torusMeasure_const]
    have hint_0 : (∫ z, (-ε * n₀ * torusLaplacian δΦStar z) ∂torusMeasure) = 0 := by
      rw [integral_const_mul, integral_torusLaplacian_eq_zero hδΦ, mul_zero]
    have hpi : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp (hint_c.symm.trans hint_0)).resolve_left hpi
  have hcoef_ne : -ε * n₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hε) hn₀
  have hlapΦ : ∀ z, torusLaplacian δΦStar z = 0 := fun z ↦ by
    have hz := hc z
    rw [hc_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left hcoef_ne
  have hΦ_zero : δΦStar = 0 :=
    funext (eq_zero_of_torusLaplacian_eq_zero hδΦ hδΦ_mean hlapΦ)
  have hP_eq : (fun z ↦
      -ε • torusGrad (fun w ↦ ⟪vField w, torusGrad δΦStar w⟫_ℝ) z -
        (ε * torusLaplacian δΦStar z) • vField z -
        (ε * n₀ * fluidVorticity (fun _ ↦ n₀) vField z) • rotJ (torusGrad δΦStar z) -
        (ε * n₀) • torusGrad δnStar z +
        (n₀ * B z) • rotJ (torusGrad δΦStar z)) =
      fun z ↦ -((ε * n₀) • torusGrad δnStar z) := by
    ext z
    simp [hΦ_zero, torusGrad_def, torusLaplacian_def]
  have hcoef_ne' : -(ε * n₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hε hn₀)
  have hlap_n : ∀ z, torusLaplacian δnStar z = 0 := fun z ↦ by
    have hdivz := htan.2 z
    rw [hP_eq] at hdivz
    have hdiv_neg : torusDiv (fun w ↦ -((ε * n₀) • torusGrad δnStar w)) z =
        -(ε * n₀) * torusLaplacian δnStar z := by
      simp only [torusDiv_def, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        torusPartial_neg, torusPartial_const_mul, torusLaplacian_def, torusGrad_apply]
      ring
    rw [hdiv_neg] at hdivz
    exact (mul_eq_zero.mp hdivz).resolve_left hcoef_ne'
  have hn_zero : δnStar = 0 :=
    funext (eq_zero_of_torusLaplacian_eq_zero hδn hδn_mean hlap_n)
  refine ⟨hΦ_zero, hn_zero, ?_⟩
  rw [slowManifoldAnnihilatorImage_def, hΦ_zero, hn_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext z; simp [torusLaplacian_def]
  · ext z i; simp [torusLaplacian_def, torusGrad_def]
  · ext z ξ; simp [torusGrad_def, velDiv_def]

/-! ### 3. Transverse Covector Extension $\widetilde{dG_\sigma}$ -/

/-- Covector condition on $\delta G = ((\delta G/\delta n_0, \delta G/\delta\bm{\pi}),
\delta G/\delta\varrho) \in \mathfrak{s}$ representing a cotangent vector in $T_\sigma^*\Sigma$:
$\delta G/\delta n_0$ is spatially constant and $\partial_{\bm{q}} \cdot (\delta G/\delta\bm{\pi}) =
0$
(`manuscript.tex:359`). -/
def IsSlowManifoldCovec (δG : SemidirectAlg) : Prop :=
  (∀ z, torusGrad δG.1.1 z = 0) ∧ (∀ z, torusDiv δG.1.2 z = 0)

theorem isSlowManifoldCovec_def (δG : SemidirectAlg) :
    IsSlowManifoldCovec δG = ((∀ z, torusGrad δG.1.1 z = 0) ∧ (∀ z, torusDiv δG.1.2 z = 0)) := by
  rfl

theorem isSlowManifoldCovec_iff (δG : SemidirectAlg) :
    IsSlowManifoldCovec δG ↔ (∀ z, torusGrad δG.1.1 z = 0) ∧ (∀ z, torusDiv δG.1.2 z = 0) := by
  rfl

/-- Zero-mean scalar correction $\psi_G : \mathbb{T}^2 \to \mathbb{R}$ in the unique transverse
covector extension $\widetilde{dG_\sigma}$ (`manuscript.tex:379, 383`). -/
def slowManifoldPsi (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (δG : SemidirectAlg) : Torus2 → ℝ :=
  invLaplacian (fun z ↦
    ε⁻¹ * torusDiv
        (fun w ↦ (B w - ε * fluidVorticity (fun _ ↦ n₀) vField w) • rotJ (δG.1.2 w)) z -
      torusLaplacian (fun w ↦ ⟪n₀⁻¹ • vField w, δG.1.2 w⟫_ℝ) z -
      torusDoubleDiv (fun w ↦ Matrix.of fun i j ↦
        velMoment (fun y ξ ↦ velPartial i (fun a b ↦ n₀⁻¹ * δG.2 a b) y ξ * ξ j) ϱ w) z +
      torusLaplacian (velMoment (fun a b ↦ n₀⁻¹ * δG.2 a b) ϱ) z -
      torusDiv (velVecMoment (phaseSpatialGrad (fun a b ↦ n₀⁻¹ * δG.2 a b)) ϱ) z)

theorem slowManifoldPsi_def (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (δG : SemidirectAlg) :
    slowManifoldPsi ε B n₀ vField ϱ δG =
      invLaplacian (fun z ↦
        ε⁻¹ * torusDiv
            (fun w ↦ (B w - ε * fluidVorticity (fun _ ↦ n₀) vField w) • rotJ (δG.1.2 w)) z -
          torusLaplacian (fun w ↦ ⟪n₀⁻¹ • vField w, δG.1.2 w⟫_ℝ) z -
          torusDoubleDiv (fun w ↦ Matrix.of fun i j ↦
            velMoment (fun y ξ ↦ velPartial i (fun a b ↦ n₀⁻¹ * δG.2 a b) y ξ * ξ j) ϱ w) z +
          torusLaplacian (velMoment (fun a b ↦ n₀⁻¹ * δG.2 a b) ϱ) z -
          torusDiv (velVecMoment (phaseSpatialGrad (fun a b ↦ n₀⁻¹ * δG.2 a b)) ϱ) z) := by
  rfl

/-- Unique transverse covector extension $\widetilde{dG_\sigma} = ((\delta G/\delta n_0 + \psi_G,
\delta G/\delta\bm{\pi}), \delta G/\delta\varrho) \in T_\sigma^*\mathfrak{s}^*$ satisfying
$\widetilde{dG_\sigma}|_{T_\sigma\Sigma} = dG_\sigma$ and
$\widetilde{dG_\sigma}|_{\widehat{\pi}_E(T_\sigma\Sigma^\circ)} = 0$ (`manuscript.tex:352-353,
366-386`). -/
def slowManifoldCovecExtension (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (δG : SemidirectAlg) : SemidirectAlg :=
  ((fun z ↦ δG.1.1 z + slowManifoldPsi ε B n₀ vField ϱ δG z, δG.1.2), δG.2)

theorem slowManifoldCovecExtension_def (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (δG : SemidirectAlg) :
    slowManifoldCovecExtension ε B n₀ vField ϱ δG =
      ((fun z ↦ δG.1.1 z + slowManifoldPsi ε B n₀ vField ϱ δG z, δG.1.2), δG.2) := by rfl

private def slowManifoldPsiRhs (ε : ℝ) (B : Torus2 → ℝ) (n₀ : ℝ) (vField : Torus2 → Vec2)
    (ϱ : PhaseFn) (δG : SemidirectAlg) : Torus2 → ℝ :=
  fun z ↦
    ε⁻¹ * torusDiv
        (fun w ↦ (B w - ε * fluidVorticity (fun _ ↦ n₀) vField w) • rotJ (δG.1.2 w)) z -
      torusLaplacian (fun w ↦ ⟪n₀⁻¹ • vField w, δG.1.2 w⟫_ℝ) z -
      torusDoubleDiv (fun w ↦ Matrix.of fun i j ↦
        velMoment (fun y ξ ↦ velPartial i (fun a b ↦ n₀⁻¹ * δG.2 a b) y ξ * ξ j) ϱ w) z +
      torusLaplacian (velMoment (fun a b ↦ n₀⁻¹ * δG.2 a b) ϱ) z -
      torusDiv (velVecMoment (phaseSpatialGrad (fun a b ↦ n₀⁻¹ * δG.2 a b)) ϱ) z

private lemma isSmoothTorus_slowManifoldPsiRhs (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {δG : SemidirectAlg} (hδG : IsRegularCovec δG) :
    IsSmoothTorus (slowManifoldPsiRhs ε B n₀ vField ϱ δG) := by
  rw [isRegularCovec_iff] at hδG
  have hΩ : IsSmoothTorus (fluidVorticity (fun _ ↦ n₀) vField) :=
    (isSmoothTorus_const n₀).fluidVorticity (fun _ ↦ hn₀) hv
  have ht1 : IsSmoothTorus (fun z ↦ ε⁻¹ * torusDiv
      (fun w ↦ (B w - ε * fluidVorticity (fun _ ↦ n₀) vField w) • rotJ (δG.1.2 w)) z) :=
    ((IsSmoothTorusVec.smul_fun (hB.sub_fun (hΩ.const_mul ε)) hδG.2.1.rotJ).torusDiv).const_mul ε⁻¹
  have ht2 : IsSmoothTorus (torusLaplacian (fun w ↦ ⟪n₀⁻¹ • vField w, δG.1.2 w⟫_ℝ)) :=
    ((hv.const_smul n₀⁻¹).inner_fun hδG.2.1).torusLaplacian
  have hhG : IsPolyGrowthPhase (fun a b ↦ n₀⁻¹ * δG.2 a b) := hδG.2.2.const_mul n₀⁻¹
  have hT : IsSmoothTorusMat (fun w ↦ Matrix.of fun i j ↦
      velMoment (fun y ξ ↦ velPartial i (fun a b ↦ n₀⁻¹ * δG.2 a b) y ξ * ξ j) ϱ w) :=
    (isSmoothTorusMat_iff _).mpr fun i j ↦
      (((hhG.velPartial i).mul (isPolyGrowthPhase_velCoord j)).isSmoothTorus_velMoment hϱ)
  have ht3 : IsSmoothTorus (torusDoubleDiv (fun w ↦ Matrix.of fun i j ↦
      velMoment (fun y ξ ↦ velPartial i (fun a b ↦ n₀⁻¹ * δG.2 a b) y ξ * ξ j) ϱ w)) :=
    hT.torusDoubleDiv
  have ht4 : IsSmoothTorus (torusLaplacian (velMoment (fun a b ↦ n₀⁻¹ * δG.2 a b) ϱ)) :=
    (hhG.isSmoothTorus_velMoment hϱ).torusLaplacian
  have ht5 : IsSmoothTorus
      (torusDiv (velVecMoment (phaseSpatialGrad (fun a b ↦ n₀⁻¹ * δG.2 a b)) ϱ)) :=
    (hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
      simpa only [phaseSpatialGrad_apply] using hhG.phaseSpatialPartial i).torusDiv
  exact (((ht1.sub_fun ht2).sub_fun ht3).add_fun ht4).sub_fun ht5

private lemma integral_slowManifoldPsiRhs_eq_zero (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {δG : SemidirectAlg} (hδG : IsRegularCovec δG) :
    ∫ z, slowManifoldPsiRhs ε B n₀ vField ϱ δG z ∂torusMeasure = 0 := by
  rw [isRegularCovec_iff] at hδG
  have hΩ : IsSmoothTorus (fluidVorticity (fun _ ↦ n₀) vField) :=
    (isSmoothTorus_const n₀).fluidVorticity (fun _ ↦ hn₀) hv
  have hv1 : IsSmoothTorusVec
      (fun w ↦ (B w - ε * fluidVorticity (fun _ ↦ n₀) vField w) • rotJ (δG.1.2 w)) :=
    IsSmoothTorusVec.smul_fun (hB.sub_fun (hΩ.const_mul ε)) hδG.2.1.rotJ
  have hs2 : IsSmoothTorus (fun w ↦ ⟪n₀⁻¹ • vField w, δG.1.2 w⟫_ℝ) :=
    (hv.const_smul n₀⁻¹).inner_fun hδG.2.1
  have hhG : IsPolyGrowthPhase (fun a b ↦ n₀⁻¹ * δG.2 a b) := hδG.2.2.const_mul n₀⁻¹
  have hT : IsSmoothTorusMat (fun w ↦ Matrix.of fun i j ↦
      velMoment (fun y ξ ↦ velPartial i (fun a b ↦ n₀⁻¹ * δG.2 a b) y ξ * ξ j) ϱ w) :=
    (isSmoothTorusMat_iff _).mpr fun i j ↦
      (((hhG.velPartial i).mul (isPolyGrowthPhase_velCoord j)).isSmoothTorus_velMoment hϱ)
  have hs4 : IsSmoothTorus (velMoment (fun a b ↦ n₀⁻¹ * δG.2 a b) ϱ) :=
    hhG.isSmoothTorus_velMoment hϱ
  have hv5 : IsSmoothTorusVec (velVecMoment (phaseSpatialGrad (fun a b ↦ n₀⁻¹ * δG.2 a b)) ϱ) :=
    hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
      simpa only [phaseSpatialGrad_apply] using hhG.phaseSpatialPartial i
  dsimp only [slowManifoldPsiRhs]
  rw [integral_sub (((hv1.torusDiv.const_mul ε⁻¹).sub_fun hs2.torusLaplacian).sub_fun
        hT.torusDoubleDiv |>.add_fun hs4.torusLaplacian).integrable
      hv5.torusDiv.integrable,
    integral_add (((hv1.torusDiv.const_mul ε⁻¹).sub_fun hs2.torusLaplacian).sub_fun
        hT.torusDoubleDiv).integrable
      hs4.torusLaplacian.integrable,
    integral_sub ((hv1.torusDiv.const_mul ε⁻¹).sub_fun hs2.torusLaplacian).integrable
      hT.torusDoubleDiv.integrable,
    integral_sub (hv1.torusDiv.const_mul ε⁻¹).integrable hs2.torusLaplacian.integrable,
    integral_const_mul, integral_torusDiv_eq_zero hv1, integral_torusLaplacian_eq_zero hs2,
    integral_torusDoubleDiv_eq_zero hT, integral_torusLaplacian_eq_zero hs4,
    integral_torusDiv_eq_zero hv5]
  ring

/-- Regularity of the transverse covector extension `slowManifoldCovecExtension`. -/
theorem IsRegularCovec.slowManifoldCovecExtension (ε : ℝ) {B : Torus2 → ℝ}
    (hB : IsSmoothTorus B) {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2}
    (hv : IsSmoothTorusVec vField) {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {δG : SemidirectAlg} (hδG : IsRegularCovec δG) :
    IsRegularCovec
      (Papers.arxiv_2506_21415.slowManifoldCovecExtension ε B n₀ vField ϱ δG) := by
  have hψ : IsSmoothTorus (slowManifoldPsi ε B n₀ vField ϱ δG) :=
    (isSmoothTorus_slowManifoldPsiRhs ε hB hn₀ hv hϱ hδG).invLaplacian
  rw [isRegularCovec_iff] at hδG ⊢
  rw [slowManifoldCovecExtension_def]
  exact ⟨hδG.1.add_fun hψ, hδG.2.1, hδG.2.2⟩

/-- Restriction property (`extension_property`, `manuscript.tex:352`): $\widetilde{dG_\sigma}$
agrees with $dG_\sigma$ on every tangent vector $\delta z \in T_\sigma\Sigma$. -/
theorem sStarPairing_slowManifoldCovecExtension_tangent (ε : ℝ) {B : Torus2 → ℝ}
    (hB : IsSmoothTorus B) {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2}
    (hv : IsSmoothTorusVec vField) {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {δG : SemidirectAlg} (hδG : IsRegularCovec δG)
    {δz : AmbientTriple} (hδz : IsRegularAmbient δz) (htan : IsSlowManifoldTangent δz) :
    sStarPairing δz (slowManifoldCovecExtension ε B n₀ vField ϱ δG) = sStarPairing δz δG := by
  have hψ_sm : IsSmoothTorus (slowManifoldPsi ε B n₀ vField ϱ δG) :=
    (isSmoothTorus_slowManifoldPsiRhs ε hB hn₀ hv hϱ hδG).invLaplacian
  let diff : SemidirectAlg :=
    ((slowManifoldPsi ε B n₀ vField ϱ δG, (0 : Torus2 → Vec2)), (0 : PhaseFn))
  have hdiff_reg : IsRegularCovec diff :=
    (isRegularCovec_iff _).mpr ⟨hψ_sm, isSmoothTorusVec_const 0, isPolyGrowthPhase_zero⟩
  have hdiff_ann : IsSlowManifoldAnnihilator diff := by
    rw [isSlowManifoldAnnihilator_iff]
    refine ⟨integral_invLaplacian_eq_zero (isSmoothTorus_slowManifoldPsiRhs ε hB hn₀ hv hϱ hδG),
      ⟨0, isSmoothTorus_const 0, by simp, by ext z i; simp [diff]⟩, rfl⟩
  have hext_eq : slowManifoldCovecExtension ε B n₀ vField ϱ δG = δG + diff := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · ext z; simp [slowManifoldCovecExtension_def, diff]
    · ext z i; simp [slowManifoldCovecExtension_def, diff]
    · ext z v; simp [slowManifoldCovecExtension_def, diff]
  rw [hext_eq, sStarPairing_add_right hδz hδG hdiff_reg,
    sStarPairing_eq_zero_of_annihilator hdiff_reg hdiff_ann hδz htan, add_zero]

private lemma integral_torusLaplacian_mul {u v : Torus2 → ℝ} (hu : IsSmoothTorus u)
    (hv : IsSmoothTorus v) :
    ∫ z, u z * torusLaplacian v z ∂torusMeasure =
      ∫ z, torusLaplacian u z * v z ∂torusMeasure := by
  simp only [torusLaplacian_def]
  have h1 := integral_torusGrad_inner hu hv.torusGrad
  have h2 := integral_torusGrad_inner hv hu.torusGrad
  have hcomm : (∫ z, ⟪torusGrad u z, torusGrad v z⟫_ℝ ∂torusMeasure) =
      ∫ z, ⟪torusGrad v z, torusGrad u z⟫_ℝ ∂torusMeasure := by
    congr 1; ext z; exact real_inner_comm _ _
  simp only [torusDiv_def, torusGrad_apply] at h1 h2
  have h1' : (∫ z, ⟪torusGrad u z, torusGrad v z⟫_ℝ ∂torusMeasure) =
      -∫ z, u z * (torusPartial 0 (torusPartial 0 v) z +
        torusPartial 1 (torusPartial 1 v) z) ∂torusMeasure := h1
  have h2' : (∫ z, ⟪torusGrad v z, torusGrad u z⟫_ℝ ∂torusMeasure) =
      -∫ z, v z * (torusPartial 0 (torusPartial 0 u) z +
        torusPartial 1 (torusPartial 1 u) z) ∂torusMeasure := h2
  have hmul : (∫ z, v z * (torusPartial 0 (torusPartial 0 u) z +
        torusPartial 1 (torusPartial 1 u) z) ∂torusMeasure) =
      ∫ z, (torusPartial 0 (torusPartial 0 u) z +
        torusPartial 1 (torusPartial 1 u) z) * v z ∂torusMeasure := by
    congr 1; ext z; ring
  linarith

/-- Transversality property (`transverse_property`, `manuscript.tex:353`): $\widetilde{dG_\sigma}$
annihilates $\widehat{\pi}_E(\alpha)$ for every $\alpha \in T_\sigma\Sigma^\circ$. -/
theorem sStarPairing_slowManifoldCovecExtension_annihilator {ε : ℝ} (hε : ε ≠ 0)
    {B : Torus2 → ℝ} (hB : IsSmoothTorus B) {n₀ : ℝ} (hn₀ : n₀ ≠ 0)
    {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {δG : SemidirectAlg} (hδG : IsRegularCovec δG) (hδG_cov : IsSlowManifoldCovec δG)
    {δnStar δΦStar : Torus2 → ℝ}
    (hδn : IsSmoothTorus δnStar) (hδΦ : IsSmoothTorus δΦStar) :
    sStarPairing (slowManifoldAnnihilatorImage ε B n₀ vField ϱ δnStar δΦStar)
      (slowManifoldCovecExtension ε B n₀ vField ϱ δG) = 0 := by
  have hδG_r := (isRegularCovec_iff δG).mp hδG
  rw [isSlowManifoldCovec_iff] at hδG_cov
  let ψG := slowManifoldPsi ε B n₀ vField ϱ δG
  let rhsG := slowManifoldPsiRhs ε B n₀ vField ϱ δG
  have hrhs_sm : IsSmoothTorus rhsG := isSmoothTorus_slowManifoldPsiRhs ε hB hn₀ hv hϱ hδG
  have hrhs_mean : ∫ z, rhsG z ∂torusMeasure = 0 :=
    integral_slowManifoldPsiRhs_eq_zero ε hB hn₀ hv hϱ hδG
  have hψ_sm : IsSmoothTorus ψG := hrhs_sm.invLaplacian
  have hlap_ψ : ∀ z, torusLaplacian ψG z = rhsG z :=
    torusLaplacian_invLaplacian_of_integral_eq_zero hrhs_sm hrhs_mean
  let Ω₀ : Torus2 → ℝ := fluidVorticity (fun _ ↦ n₀) vField
  have hΩ₀ : IsSmoothTorus Ω₀ := (isSmoothTorus_const n₀).fluidVorticity (fun _ ↦ hn₀) hv
  let hG : PhaseFn := fun w ξ ↦ n₀⁻¹ * δG.2 w ξ
  have hhG : IsPolyGrowthPhase hG := hδG_r.2.2.const_mul n₀⁻¹
  have hT_sm : IsSmoothTorusMat (fun w ↦ Matrix.of fun i j ↦
      velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ w) :=
    (isSmoothTorusMat_iff _).mpr fun i j ↦
      (((hhG.velPartial i).mul (isPolyGrowthPhase_velCoord j)).isSmoothTorus_velMoment hϱ)
  have hm0_sm : IsSmoothTorus (velMoment hG ϱ) := hhG.isSmoothTorus_velMoment hϱ
  have hQ_sm : IsSmoothTorusVec (velVecMoment (phaseSpatialGrad hG) ϱ) :=
    hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
      simpa only [phaseSpatialGrad_apply] using hhG.phaseSpatialPartial i
  have hv1_sm : IsSmoothTorusVec (fun w ↦ (B w - ε * Ω₀ w) • rotJ (δG.1.2 w)) :=
    IsSmoothTorusVec.smul_fun (hB.sub_fun (hΩ₀.const_mul ε)) hδG_r.2.1.rotJ
  have hs2_sm : IsSmoothTorus (fun w ↦ ⟪n₀⁻¹ • vField w, δG.1.2 w⟫_ℝ) :=
    (hv.const_smul n₀⁻¹).inner_fun hδG_r.2.1
  -- Term 1: ∫ (δG.1.1 + ψG) * (-ε * n₀ * Δ δΦStar)
  obtain ⟨cG, hcG⟩ := (torusGrad_eq_zero_iff_const hδG_r.1).mp hδG_cov.1
  have hT1_const : (∫ z, δG.1.1 z * (-ε * n₀ * torusLaplacian δΦStar z) ∂torusMeasure) = 0 := by
    have hpt : (fun z ↦ δG.1.1 z * (-ε * n₀ * torusLaplacian δΦStar z)) =
        fun z ↦ (cG * (-ε * n₀)) * torusLaplacian δΦStar z := by
      ext z; rw [hcG z]; ring
    rw [hpt, integral_const_mul, integral_torusLaplacian_eq_zero hδΦ, mul_zero]
  have hT1_ψ : (∫ z, ψG z * (-ε * n₀ * torusLaplacian δΦStar z) ∂torusMeasure) =
      -ε * n₀ * ∫ z, rhsG z * δΦStar z ∂torusMeasure := by
    have hpt1 : (fun z ↦ ψG z * (-ε * n₀ * torusLaplacian δΦStar z)) =
        fun z ↦ (-ε * n₀) * (ψG z * torusLaplacian δΦStar z) := by ext z; ring
    rw [hpt1, integral_const_mul, integral_torusLaplacian_mul hψ_sm hδΦ]
    congr 1; congr 1; ext z; rw [hlap_ψ z]
  have hT1_ibp : -ε * n₀ * (∫ z, rhsG z * δΦStar z ∂torusMeasure) =
      -(n₀ * ∫ z, (B z - ε * Ω₀ z) * ⟪δG.1.2 z, rotJ (torusGrad δΦStar z)⟫_ℝ ∂torusMeasure) +
      ε * (∫ z, ⟪vField z, δG.1.2 z⟫_ℝ * torusLaplacian δΦStar z ∂torusMeasure) +
      ε * n₀ * (∫ z, (∑ i : Fin 2, ∑ j : Fin 2,
        torusPartial i (fun w ↦ torusGrad δΦStar w j) z *
          velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ z) ∂torusMeasure) -
      ε * n₀ * (∫ z, velMoment hG ϱ z * torusLaplacian δΦStar z ∂torusMeasure) -
      ε * n₀ * (∫ z, ⟪velVecMoment (phaseSpatialGrad hG) ϱ z, torusGrad δΦStar z⟫_ℝ
        ∂torusMeasure) := by
    let g1 : Torus2 → ℝ := fun z ↦
        (ε⁻¹ * torusDiv (fun w ↦ (B w - ε * Ω₀ w) • rotJ (δG.1.2 w)) z) * δΦStar z
    let g2 : Torus2 → ℝ := fun z ↦
        torusLaplacian (fun w ↦ ⟪n₀⁻¹ • vField w, δG.1.2 w⟫_ℝ) z * δΦStar z
    let g3 : Torus2 → ℝ := fun z ↦
        torusDoubleDiv (fun w ↦ Matrix.of fun i j ↦
          velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ w) z * δΦStar z
    let g4 : Torus2 → ℝ := fun z ↦ torusLaplacian (velMoment hG ϱ) z * δΦStar z
    let g5 : Torus2 → ℝ := fun z ↦
        torusDiv (velVecMoment (phaseSpatialGrad hG) ϱ) z * δΦStar z
    have hg1 : IsSmoothTorus g1 := (hv1_sm.torusDiv.const_mul ε⁻¹).mul_fun hδΦ
    have hg2 : IsSmoothTorus g2 := hs2_sm.torusLaplacian.mul_fun hδΦ
    have hg3 : IsSmoothTorus g3 := hT_sm.torusDoubleDiv.mul_fun hδΦ
    have hg4 : IsSmoothTorus g4 := hm0_sm.torusLaplacian.mul_fun hδΦ
    have hg5 : IsSmoothTorus g5 := hQ_sm.torusDiv.mul_fun hδΦ
    have hpt_rhs : (fun z ↦ rhsG z * δΦStar z) =
        fun z ↦ (((g1 z - g2 z) - g3 z) + g4 z) - g5 z := by
      ext z; dsimp [g1, g2, g3, g4, g5, rhsG, slowManifoldPsiRhs, Ω₀, hG]; ring
    rw [hpt_rhs,
      integral_sub (((hg1.sub_fun hg2).sub_fun hg3).add_fun hg4).integrable hg5.integrable,
      integral_add ((hg1.sub_fun hg2).sub_fun hg3).integrable hg4.integrable,
      integral_sub (hg1.sub_fun hg2).integrable hg3.integrable,
      integral_sub hg1.integrable hg2.integrable]
    dsimp only [g1, g2, g3, g4, g5]
    -- IBP on each of the 5 integrals
    have hi1 : (∫ z, (ε⁻¹ * torusDiv (fun w ↦ (B w - ε * Ω₀ w) • rotJ (δG.1.2 w)) z) *
        δΦStar z ∂torusMeasure) =
        ε⁻¹ * ∫ z, (B z - ε * Ω₀ z) * ⟪δG.1.2 z, rotJ (torusGrad δΦStar z)⟫_ℝ ∂torusMeasure := by
      have h1a : (fun z ↦ (ε⁻¹ * torusDiv (fun w ↦ (B w - ε * Ω₀ w) • rotJ (δG.1.2 w)) z) *
          δΦStar z) =
          fun z ↦ ε⁻¹ * (δΦStar z *
            torusDiv (fun w ↦ (B w - ε * Ω₀ w) • rotJ (δG.1.2 w)) z) := by ext z; ring
      rw [h1a, integral_const_mul]
      have hibp := integral_torusGrad_inner hδΦ hv1_sm
      have hcomm : (∫ z, ⟪torusGrad δΦStar z,
          (B z - ε * Ω₀ z) • rotJ (δG.1.2 z)⟫_ℝ ∂torusMeasure) =
          -∫ z, (B z - ε * Ω₀ z) * ⟪δG.1.2 z, rotJ (torusGrad δΦStar z)⟫_ℝ ∂torusMeasure := by
        have hpt : (fun z ↦ ⟪torusGrad δΦStar z,
            (B z - ε * Ω₀ z) • rotJ (δG.1.2 z)⟫_ℝ) =
            fun z ↦ -((B z - ε * Ω₀ z) * ⟪δG.1.2 z, rotJ (torusGrad δΦStar z)⟫_ℝ) := by
          ext z
          rw [inner_smul_right, inner_rotJ_right (torusGrad δΦStar z) (δG.1.2 z),
            real_inner_comm (rotJ (torusGrad δΦStar z)) (δG.1.2 z)]
          ring
        rw [hpt, integral_neg]
      exact congrArg (ε⁻¹ * ·) (by linarith)
    have hi2 : (∫ z, torusLaplacian (fun w ↦ ⟪n₀⁻¹ • vField w, δG.1.2 w⟫_ℝ) z *
        δΦStar z ∂torusMeasure) =
        n₀⁻¹ * ∫ z, ⟪vField z, δG.1.2 z⟫_ℝ * torusLaplacian δΦStar z ∂torusMeasure := by
      rw [← integral_torusLaplacian_mul hs2_sm hδΦ]
      have hpt : (fun z ↦ ⟪n₀⁻¹ • vField z, δG.1.2 z⟫_ℝ * torusLaplacian δΦStar z) =
          fun z ↦ n₀⁻¹ * (⟪vField z, δG.1.2 z⟫_ℝ * torusLaplacian δΦStar z) := by
        ext z; rw [inner_smul_left, RCLike.conj_to_real]; ring
      rw [hpt, integral_const_mul]
    have hi3 : (∫ z, torusDoubleDiv (fun w ↦ Matrix.of fun i j ↦
          velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ w) z * δΦStar z ∂torusMeasure) =
        ∫ z, (∑ i : Fin 2, ∑ j : Fin 2,
          torusPartial i (fun w ↦ torusGrad δΦStar w j) z *
            velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ z) ∂torusMeasure := by
      have hdd : ∀ z, torusDoubleDiv (fun w ↦ Matrix.of fun i j ↦
            velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ w) z * δΦStar z =
          δΦStar z * torusDiv (torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
            velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ w)) z := fun z ↦ by
        rw [torusDoubleDiv_def]; ring
      rw [funext hdd]
      have hibp1 := integral_torusGrad_inner hδΦ hT_sm.torusTensorDiv
      have hibp2 := integral_torusTensorDiv_inner hδΦ.torusGrad hT_sm
      have hcomm : (∫ z, ⟪torusGrad δΦStar z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
          velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ w) z⟫_ℝ ∂torusMeasure) =
          -∫ z, (∑ i : Fin 2, ∑ j : Fin 2,
            torusPartial i (fun w ↦ torusGrad δΦStar w j) z *
              velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ z) ∂torusMeasure := by
        simpa using hibp2
      linarith
    have hi4 : (∫ z, torusLaplacian (velMoment hG ϱ) z * δΦStar z ∂torusMeasure) =
        ∫ z, velMoment hG ϱ z * torusLaplacian δΦStar z ∂torusMeasure :=
      (integral_torusLaplacian_mul hm0_sm hδΦ).symm
    have hi5 : (∫ z, torusDiv (velVecMoment (phaseSpatialGrad hG) ϱ) z *
        δΦStar z ∂torusMeasure) =
        -∫ z, ⟪velVecMoment (phaseSpatialGrad hG) ϱ z, torusGrad δΦStar z⟫_ℝ ∂torusMeasure := by
      have hpt : (fun z ↦ torusDiv (velVecMoment (phaseSpatialGrad hG) ϱ) z * δΦStar z) =
          fun z ↦ δΦStar z * torusDiv (velVecMoment (phaseSpatialGrad hG) ϱ) z := funext fun z ↦ by
        ring
      rw [hpt]
      have hibp := integral_torusGrad_inner hδΦ hQ_sm
      have hcomm : (∫ z, ⟪torusGrad δΦStar z, velVecMoment (phaseSpatialGrad hG) ϱ z⟫_ℝ
          ∂torusMeasure) =
          ∫ z, ⟪velVecMoment (phaseSpatialGrad hG) ϱ z, torusGrad δΦStar z⟫_ℝ
            ∂torusMeasure := by
        congr 1; ext z; exact real_inner_comm _ _
      linarith
    rw [hi1, hi2, hi3, hi4, hi5]
    have hε_cancel : -ε * n₀ * (ε⁻¹ * ∫ z, (B z - ε * Ω₀ z) *
        ⟪δG.1.2 z, rotJ (torusGrad δΦStar z)⟫_ℝ ∂torusMeasure) =
        -(n₀ * ∫ z, (B z - ε * Ω₀ z) *
          ⟪δG.1.2 z, rotJ (torusGrad δΦStar z)⟫_ℝ ∂torusMeasure) := by
      calc _ = -(ε * ε⁻¹) * (n₀ * ∫ z, (B z - ε * Ω₀ z) *
            ⟪δG.1.2 z, rotJ (torusGrad δΦStar z)⟫_ℝ ∂torusMeasure) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hε]; ring
    have hn₀_cancel : -ε * n₀ * (n₀⁻¹ * ∫ z, ⟪vField z, δG.1.2 z⟫_ℝ *
        torusLaplacian δΦStar z ∂torusMeasure) =
        -(ε * ∫ z, ⟪vField z, δG.1.2 z⟫_ℝ * torusLaplacian δΦStar z ∂torusMeasure) := by
      calc _ = -ε * (n₀ * n₀⁻¹) * ∫ z, ⟪vField z, δG.1.2 z⟫_ℝ *
            torusLaplacian δΦStar z ∂torusMeasure := by ring
        _ = _ := by rw [mul_inv_cancel₀ hn₀]; ring
    linarith [hε_cancel, hn₀_cancel]
  -- Term 2: ∫ ⟪δG.1.2, δz.2.1⟫
  have hT2 : (∫ z, ⟪δG.1.2 z,
      -ε • torusGrad (fun w ↦ ⟪vField w, torusGrad δΦStar w⟫_ℝ) z -
        (ε * torusLaplacian δΦStar z) • vField z -
        (ε * n₀ * Ω₀ z) • rotJ (torusGrad δΦStar z) -
        (ε * n₀) • torusGrad δnStar z +
        (n₀ * B z) • rotJ (torusGrad δΦStar z)⟫_ℝ ∂torusMeasure) =
      n₀ * (∫ z, (B z - ε * Ω₀ z) * ⟪δG.1.2 z, rotJ (torusGrad δΦStar z)⟫_ℝ ∂torusMeasure) -
      ε * (∫ z, ⟪vField z, δG.1.2 z⟫_ℝ * torusLaplacian δΦStar z ∂torusMeasure) := by
    have horth1 := integral_torusGrad_inner_eq_zero_of_divFree
      (hv.inner_fun hδΦ.torusGrad) hδG_r.2.1 hδG_cov.2
    have hcomm1 : (∫ z, ⟪δG.1.2 z, torusGrad (fun w ↦ ⟪vField w, torusGrad δΦStar w⟫_ℝ) z⟫_ℝ
        ∂torusMeasure) = 0 := by
      have hc : (∫ z, ⟪δG.1.2 z, torusGrad (fun w ↦ ⟪vField w, torusGrad δΦStar w⟫_ℝ) z⟫_ℝ
          ∂torusMeasure) =
          ∫ z, ⟪torusGrad (fun w ↦ ⟪vField w, torusGrad δΦStar w⟫_ℝ) z, δG.1.2 z⟫_ℝ
            ∂torusMeasure := by
        congr 1; ext z; exact real_inner_comm _ _
      rw [hc, horth1]
    have horth2 := integral_torusGrad_inner_eq_zero_of_divFree hδn hδG_r.2.1 hδG_cov.2
    have hcomm2 : (∫ z, ⟪δG.1.2 z, torusGrad δnStar z⟫_ℝ ∂torusMeasure) = 0 := by
      have hc : (∫ z, ⟪δG.1.2 z, torusGrad δnStar z⟫_ℝ ∂torusMeasure) =
          ∫ z, ⟪torusGrad δnStar z, δG.1.2 z⟫_ℝ ∂torusMeasure := by
        congr 1; ext z; exact real_inner_comm _ _
      rw [hc, horth2]
    let p1 : Torus2 → ℝ :=
      fun z ↦ ⟪δG.1.2 z, torusGrad (fun w ↦ ⟪vField w, torusGrad δΦStar w⟫_ℝ) z⟫_ℝ
    let p2 : Torus2 → ℝ := fun z ↦ ⟪vField z, δG.1.2 z⟫_ℝ * torusLaplacian δΦStar z
    let p3 : Torus2 → ℝ := fun z ↦ (B z - ε * Ω₀ z) * ⟪δG.1.2 z, rotJ (torusGrad δΦStar z)⟫_ℝ
    let p4 : Torus2 → ℝ := fun z ↦ ⟪δG.1.2 z, torusGrad δnStar z⟫_ℝ
    have hp1 : IsSmoothTorus p1 := hδG_r.2.1.inner_fun (hv.inner_fun hδΦ.torusGrad).torusGrad
    have hp2 : IsSmoothTorus p2 := (hv.inner_fun hδG_r.2.1).mul_fun hδΦ.torusLaplacian
    have hp3 : IsSmoothTorus p3 :=
      (hB.sub_fun (hΩ₀.const_mul ε)).mul_fun (hδG_r.2.1.inner_fun hδΦ.torusGrad.rotJ)
    have hp4 : IsSmoothTorus p4 := hδG_r.2.1.inner_fun hδn.torusGrad
    have hpt : (fun z ↦ ⟪δG.1.2 z,
        -ε • torusGrad (fun w ↦ ⟪vField w, torusGrad δΦStar w⟫_ℝ) z -
          (ε * torusLaplacian δΦStar z) • vField z -
          (ε * n₀ * Ω₀ z) • rotJ (torusGrad δΦStar z) -
          (ε * n₀) • torusGrad δnStar z +
          (n₀ * B z) • rotJ (torusGrad δΦStar z)⟫_ℝ) =
        fun z ↦ (-ε) * p1 z + (-ε) * p2 z + n₀ * p3 z + (-(ε * n₀)) * p4 z := by
      ext z
      simp only [p1, p2, p3, p4, inner_add_right, inner_sub_right, inner_smul_right,
        real_inner_comm (vField z) (δG.1.2 z)]
      ring
    rw [hpt,
      integral_add (((hp1.const_mul (-ε)).add_fun (hp2.const_mul (-ε))).add_fun
          (hp3.const_mul n₀)).integrable
        (hp4.const_mul (-(ε * n₀))).integrable,
      integral_add ((hp1.const_mul (-ε)).add_fun (hp2.const_mul (-ε))).integrable
        (hp3.const_mul n₀).integrable,
      integral_add (hp1.const_mul (-ε)).integrable (hp2.const_mul (-ε)).integrable,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hcomm1, hcomm2]
    dsimp only [p2, p3]
    ring
  -- Term 3: ∫∫ δG.2 * δz.2.2
  have hspatial_inner : ∀ {X : Torus2 → Vec2}, IsSmoothTorusVec X → ∀ (i : Fin 2) (w : Torus2)
      (η : Vec2), torusPartial i (fun y ↦ ⟪η, X y⟫_ℝ) w =
        η 0 * torusPartial i (fun y ↦ X y 0) w + η 1 * torusPartial i (fun y ↦ X y 1) w := by
    intro X hX i w η
    rw [isSmoothTorusVec_iff] at hX
    have hpt : (fun y ↦ ⟪η, X y⟫_ℝ) = fun y ↦ η 0 * X y 0 + η 1 * X y 1 := by
      ext y; exact inner_vec2_eq η (X y)
    rw [hpt, torusPartial_add ((hX 0).const_mul (η 0)) ((hX 1).const_mul (η 1)),
      torusPartial_const_mul, torusPartial_const_mul]
  have hT3 : (∫ z, ∫ ξ, δG.2 z ξ *
      (-ε * ⟪torusGrad δΦStar z, phaseSpatialGrad ϱ z ξ⟫_ℝ +
        velDiv (fun w η ↦ (ε * ϱ w η) • torusGrad (fun y ↦ ⟪η, torusGrad δΦStar y⟫_ℝ) w) z ξ)
      ∂volume ∂torusMeasure) =
      -(ε * n₀ * ∫ z, (∑ i : Fin 2, ∑ j : Fin 2,
        torusPartial i (fun w ↦ torusGrad δΦStar w j) z *
          velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ z) ∂torusMeasure) +
      ε * n₀ * (∫ z, velMoment hG ϱ z * torusLaplacian δΦStar z ∂torusMeasure) +
      ε * n₀ * (∫ z, ⟪velVecMoment (phaseSpatialGrad hG) ϱ z, torusGrad δΦStar z⟫_ℝ
        ∂torusMeasure) := by
    let W : PhaseVec := fun w η ↦ (ε * ϱ w η) • torusGrad (fun y ↦ ⟪η, torusGrad δΦStar y⟫_ℝ) w
    have hGs := (isSmoothTorusVec_iff _).mp hδΦ.torusGrad
    have hW_sch : ∀ j : Fin 2, IsSchwartzPhase (fun w η ↦ W w η j) := fun j ↦ by
      have heq : (fun w η ↦ W w η j) = fun w η ↦
          (ε * torusPartial j (fun y ↦ torusGrad δΦStar y 0) w) * (η 0 * ϱ w η) +
          (ε * torusPartial j (fun y ↦ torusGrad δΦStar y 1) w) * (η 1 * ϱ w η) := by
        ext w η
        simp only [W, PiLp.smul_apply, smul_eq_mul, torusGrad_apply,
          hspatial_inner hδΦ.torusGrad j w η]
        ring
      rw [heq]
      exact ((((hGs 0).torusPartial j).const_mul ε).mul_isSchwartzPhase
          ((isPolyGrowthPhase_velCoord 0).mul_isSchwartzPhase hϱ)).add
        ((((hGs 1).torusPartial j).const_mul ε).mul_isSchwartzPhase
          ((isPolyGrowthPhase_velCoord 1).mul_isSchwartzPhase hϱ))
    have hvel_ibp : ∀ z : Torus2,
        (∫ ξ, δG.2 z ξ * velDiv W z ξ) =
          -(ε * n₀ * ∑ i : Fin 2, ∑ j : Fin 2,
            torusPartial i (fun w ↦ torusGrad δΦStar w j) z *
              velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ z) := fun z ↦ by
      have hsplit : (fun ξ ↦ δG.2 z ξ * velDiv W z ξ) =
          fun ξ ↦ δG.2 z ξ * velPartial 0 (fun w η ↦ W w η 0) z ξ +
            δG.2 z ξ * velPartial 1 (fun w η ↦ W w η 1) z ξ := by
        ext ξ; simp only [velDiv_def, mul_add]
      have hi0 : Integrable (fun ξ ↦ δG.2 z ξ * velPartial 0 (fun w η ↦ W w η 0) z ξ) volume :=
        (hδG_r.2.2.mul_isSchwartzPhase ((hW_sch 0).velPartial 0)).integrable_vel z
      have hi1 : Integrable (fun ξ ↦ δG.2 z ξ * velPartial 1 (fun w η ↦ W w η 1) z ξ) volume :=
        (hδG_r.2.2.mul_isSchwartzPhase ((hW_sch 1).velPartial 1)).integrable_vel z
      have hibp0 := integral_velPartial_mul hδG_r.2.2 (hW_sch 0) 0 z
      have hibp1 := integral_velPartial_mul hδG_r.2.2 (hW_sch 1) 1 z
      have hterm : ∀ i : Fin 2,
          (∫ ξ, velPartial i δG.2 z ξ * (fun w η ↦ W w η i) z ξ) =
            n₀ * (ε * torusPartial i (fun w ↦ torusGrad δΦStar w 0) z *
                velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ 0) ϱ z +
              ε * torusPartial i (fun w ↦ torusGrad δΦStar w 1) z *
                velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ 1) ϱ z) := fun i ↦ by
        have hvG : ∀ ξ, velPartial i δG.2 z ξ = n₀ * velPartial i hG z ξ := fun ξ ↦ by
          simp only [hG, velPartial_def, deriv_const_mul_field]
          field_simp [hn₀]
        have hpt : (fun ξ ↦ velPartial i δG.2 z ξ * (fun w η ↦ W w η i) z ξ) =
            fun ξ ↦ (n₀ * ε * torusPartial i (fun w ↦ torusGrad δΦStar w 0) z) *
                ((velPartial i hG z ξ * ξ 0) * ϱ z ξ) +
              (n₀ * ε * torusPartial i (fun w ↦ torusGrad δΦStar w 1) z) *
                ((velPartial i hG z ξ * ξ 1) * ϱ z ξ) := by
          ext ξ
          rw [hvG ξ]
          simp only [W, PiLp.smul_apply, smul_eq_mul, torusGrad_apply,
            hspatial_inner hδΦ.torusGrad i z ξ]
          ring
        rw [hpt, integral_add
            ((((hhG.velPartial i).mul (isPolyGrowthPhase_velCoord 0)).mul_isSchwartzPhase
              hϱ).integrable_vel z |>.const_mul _)
            ((((hhG.velPartial i).mul (isPolyGrowthPhase_velCoord 1)).mul_isSchwartzPhase
              hϱ).integrable_vel z |>.const_mul _),
          integral_const_mul, integral_const_mul, velMoment_def, velMoment_def]
        ring
      have hterm0 := hterm 0
      have hterm1 := hterm 1
      have hcomb : (∫ ξ, δG.2 z ξ * velDiv W z ξ) =
          -((∫ ξ, velPartial 0 δG.2 z ξ * (fun w η ↦ W w η 0) z ξ) +
            (∫ ξ, velPartial 1 δG.2 z ξ * (fun w η ↦ W w η 1) z ξ)) := by
        rw [hsplit, integral_add hi0 hi1]
        linarith
      rw [hcomb, hterm0, hterm1]
      simp only [Fin.sum_univ_two]
      ring
    have hsp_vel : ∀ z : Torus2,
        (∫ ξ, δG.2 z ξ * (-ε * ⟪torusGrad δΦStar z, phaseSpatialGrad ϱ z ξ⟫_ℝ)) =
          -ε * n₀ * (⟪torusGrad δΦStar z, torusGrad (velMoment hG ϱ) z⟫_ℝ -
            ⟪velVecMoment (phaseSpatialGrad hG) ϱ z, torusGrad δΦStar z⟫_ℝ) := fun z ↦ by
      have hpt : (fun ξ ↦ δG.2 z ξ * (-ε * ⟪torusGrad δΦStar z, phaseSpatialGrad ϱ z ξ⟫_ℝ)) =
          fun ξ ↦ (-ε * n₀ * torusGrad δΦStar z 0) * (hG z ξ * phaseSpatialPartial 0 ϱ z ξ) +
            (-ε * n₀ * torusGrad δΦStar z 1) * (hG z ξ * phaseSpatialPartial 1 ϱ z ξ) := by
        ext ξ
        have hd : δG.2 z ξ = n₀ * hG z ξ := by dsimp [hG]; field_simp [hn₀]
        rw [hd, inner_vec2_eq]
        simp only [phaseSpatialGrad_apply]
        ring
      rw [hpt, integral_add
          ((hhG.mul_isSchwartzPhase (hϱ.phaseSpatialPartial 0)).integrable_vel z |>.const_mul _)
          ((hhG.mul_isSchwartzPhase (hϱ.phaseSpatialPartial 1)).integrable_vel z |>.const_mul _),
        integral_const_mul, integral_const_mul]
      have hm0 := torusPartial_velMoment hhG hϱ 0 z
      have hm1 := torusPartial_velMoment hhG hϱ 1 z
      rw [velMoment_def, velMoment_def] at hm0 hm1
      simp only [inner_vec2_eq, torusGrad_apply, velVecMoment_apply, phaseSpatialGrad_apply]
      rw [hm0, hm1]
      ring
    let f1 : Torus2 → ℝ := fun z ↦
      -ε * n₀ * (⟪torusGrad δΦStar z, torusGrad (velMoment hG ϱ) z⟫_ℝ -
        ⟪velVecMoment (phaseSpatialGrad hG) ϱ z, torusGrad δΦStar z⟫_ℝ)
    let f2 : Torus2 → ℝ := fun z ↦
      -(ε * n₀ * ∑ i : Fin 2, ∑ j : Fin 2,
        torusPartial i (fun w ↦ torusGrad δΦStar w j) z *
          velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ z)
    have hf1 : IsSmoothTorus f1 :=
      ((hδΦ.torusGrad.inner_fun hm0_sm.torusGrad).sub_fun
        (hQ_sm.inner_fun hδΦ.torusGrad)).const_mul (-ε * n₀)
    have hf2 : IsSmoothTorus f2 := by
      have hTs := (isSmoothTorusMat_iff _).mp hT_sm
      have hf2_eq : f2 = fun z ↦ -(ε * n₀) *
          ((torusPartial 0 (fun w ↦ torusGrad δΦStar w 0) z *
            velMoment (fun y ξ ↦ velPartial 0 hG y ξ * ξ 0) ϱ z +
           torusPartial 0 (fun w ↦ torusGrad δΦStar w 1) z *
            velMoment (fun y ξ ↦ velPartial 0 hG y ξ * ξ 1) ϱ z) +
          (torusPartial 1 (fun w ↦ torusGrad δΦStar w 0) z *
            velMoment (fun y ξ ↦ velPartial 1 hG y ξ * ξ 0) ϱ z +
           torusPartial 1 (fun w ↦ torusGrad δΦStar w 1) z *
            velMoment (fun y ξ ↦ velPartial 1 hG y ξ * ξ 1) ϱ z)) := by
        ext z; dsimp [f2]; simp only [Fin.sum_univ_two]; ring
      rw [hf2_eq]
      exact ((((hGs 0).torusPartial 0).mul_fun (hTs 0 0)).add_fun
          (((hGs 1).torusPartial 0).mul_fun (hTs 0 1))).add_fun
        ((((hGs 0).torusPartial 1).mul_fun (hTs 1 0)).add_fun
          (((hGs 1).torusPartial 1).mul_fun (hTs 1 1))) |>.const_mul (-(ε * n₀))
    have houter : (fun z ↦ ∫ ξ, δG.2 z ξ *
        (-ε * ⟪torusGrad δΦStar z, phaseSpatialGrad ϱ z ξ⟫_ℝ + velDiv W z ξ)) =
        fun z ↦ f1 z + f2 z := by
      ext z
      have hi_a : Integrable
          (fun ξ ↦ δG.2 z ξ * (-ε * ⟪torusGrad δΦStar z, phaseSpatialGrad ϱ z ξ⟫_ℝ)) volume := by
        have heq : (fun ξ ↦ δG.2 z ξ * (-ε * ⟪torusGrad δΦStar z, phaseSpatialGrad ϱ z ξ⟫_ℝ)) =
            fun ξ ↦ (-ε * torusGrad δΦStar z 0) * (δG.2 z ξ * phaseSpatialPartial 0 ϱ z ξ) +
              (-ε * torusGrad δΦStar z 1) * (δG.2 z ξ * phaseSpatialPartial 1 ϱ z ξ) := by
          ext ξ; simp only [inner_vec2_eq, phaseSpatialGrad_apply]; ring
        rw [heq]
        exact ((hδG_r.2.2.mul_isSchwartzPhase (hϱ.phaseSpatialPartial 0)).integrable_vel z
            |>.const_mul _).add
          ((hδG_r.2.2.mul_isSchwartzPhase (hϱ.phaseSpatialPartial 1)).integrable_vel z
            |>.const_mul _)
      have hi_b : Integrable (fun ξ ↦ δG.2 z ξ * velDiv W z ξ) volume := by
        have heq : (fun ξ ↦ δG.2 z ξ * velDiv W z ξ) =
            fun ξ ↦ δG.2 z ξ * (velPartial 0 (fun w η ↦ W w η 0) z ξ +
              velPartial 1 (fun w η ↦ W w η 1) z ξ) := by
          ext ξ; simp only [velDiv_def]
        rw [heq]
        exact (hδG_r.2.2.mul_isSchwartzPhase
          (((hW_sch 0).velPartial 0).add ((hW_sch 1).velPartial 1))).integrable_vel z
      have hpt : (fun ξ ↦ δG.2 z ξ *
          (-ε * ⟪torusGrad δΦStar z, phaseSpatialGrad ϱ z ξ⟫_ℝ + velDiv W z ξ)) =
          fun ξ ↦ δG.2 z ξ * (-ε * ⟪torusGrad δΦStar z, phaseSpatialGrad ϱ z ξ⟫_ℝ) +
            δG.2 z ξ * velDiv W z ξ := by ext ξ; ring
      rw [hpt, integral_add hi_a hi_b, hsp_vel z, hvel_ibp z]
    rw [houter, integral_add hf1.integrable hf2.integrable]
    have hf1_eq : (∫ z, f1 z ∂torusMeasure) =
        ε * n₀ * (∫ z, velMoment hG ϱ z * torusLaplacian δΦStar z ∂torusMeasure) +
        ε * n₀ * (∫ z, ⟪velVecMoment (phaseSpatialGrad hG) ϱ z, torusGrad δΦStar z⟫_ℝ
          ∂torusMeasure) := by
      have hpt : f1 = fun z ↦ (-ε * n₀) * ⟪torusGrad δΦStar z, torusGrad (velMoment hG ϱ) z⟫_ℝ +
          (ε * n₀) * ⟪velVecMoment (phaseSpatialGrad hG) ϱ z, torusGrad δΦStar z⟫_ℝ := by
        ext z; dsimp [f1]; ring
      rw [hpt, integral_add
          ((hδΦ.torusGrad.inner_fun hm0_sm.torusGrad).const_mul (-ε * n₀)).integrable
          ((hQ_sm.inner_fun hδΦ.torusGrad).const_mul (ε * n₀)).integrable,
        integral_const_mul, integral_const_mul,
        integral_torusGrad_inner hδΦ hm0_sm.torusGrad]
      have hcomm : (∫ z, δΦStar z * (torusPartial 0 (fun w ↦ torusPartial 0 (velMoment hG ϱ) w) z +
            torusPartial 1 (fun w ↦ torusPartial 1 (velMoment hG ϱ) w) z) ∂torusMeasure) =
          ∫ z, velMoment hG ϱ z * (torusPartial 0 (torusPartial 0 δΦStar) z +
            torusPartial 1 (torusPartial 1 δΦStar) z) ∂torusMeasure := by
        have hlap := integral_torusLaplacian_mul hδΦ hm0_sm
        simp only [torusLaplacian_def] at hlap
        exact hlap.trans (by congr 1; ext z; ring)
      simp only [torusLaplacian_def, torusDiv_def, torusGrad_apply] at hcomm ⊢
      rw [hcomm]
      ring
    have hf2_eq : (∫ z, f2 z ∂torusMeasure) =
        -(ε * n₀ * ∫ z, (∑ i : Fin 2, ∑ j : Fin 2,
          torusPartial i (fun w ↦ torusGrad δΦStar w j) z *
            velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ z) ∂torusMeasure) := by
      rw [show f2 = fun z ↦ -(ε * n₀) * ∑ i : Fin 2, ∑ j : Fin 2,
          torusPartial i (fun w ↦ torusGrad δΦStar w j) z *
            velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ z from funext fun z ↦ by
        dsimp [f2]; ring, integral_const_mul]
      ring
    rw [hf1_eq, hf2_eq]
    ring
  -- Combine Terms 1, 2, 3
  rw [sStarPairing_def, slowManifoldCovecExtension_def, slowManifoldAnnihilatorImage_def]
  have hT1 : (∫ z, (δG.1.1 z + ψG z) * (-ε * n₀ * torusLaplacian δΦStar z) ∂torusMeasure) =
      -ε * n₀ * ∫ z, rhsG z * δΦStar z ∂torusMeasure := by
    have hpt : (fun z ↦ (δG.1.1 z + ψG z) * (-ε * n₀ * torusLaplacian δΦStar z)) =
        fun z ↦ δG.1.1 z * (-ε * n₀ * torusLaplacian δΦStar z) +
          ψG z * (-ε * n₀ * torusLaplacian δΦStar z) := by ext z; ring
    rw [hpt, integral_add
        (hδG_r.1.mul_fun (hδΦ.torusLaplacian.const_mul (-ε * n₀))).integrable
        (hψ_sm.mul_fun (hδΦ.torusLaplacian.const_mul (-ε * n₀))).integrable,
      hT1_const, hT1_ψ, zero_add]
  change (∫ z, (δG.1.1 z + ψG z) * (-ε * n₀ * torusLaplacian δΦStar z) ∂torusMeasure) +
      (∫ z, ⟪δG.1.2 z,
        -ε • torusGrad (fun w ↦ ⟪vField w, torusGrad δΦStar w⟫_ℝ) z -
          (ε * torusLaplacian δΦStar z) • vField z -
          (ε * n₀ * Ω₀ z) • rotJ (torusGrad δΦStar z) -
          (ε * n₀) • torusGrad δnStar z +
          (n₀ * B z) • rotJ (torusGrad δΦStar z)⟫_ℝ ∂torusMeasure) +
      (∫ z, ∫ ξ, δG.2 z ξ *
        (-ε * ⟪torusGrad δΦStar z, phaseSpatialGrad ϱ z ξ⟫_ℝ +
          velDiv (fun w η ↦ (ε * ϱ w η) • torusGrad (fun y ↦ ⟪η, torusGrad δΦStar y⟫_ℝ) w) z ξ)
        ∂volume ∂torusMeasure) = 0
  rw [hT1, hT1_ibp, hT2, hT3]
  ring

/-! ### 4. Induced QNVP Poisson Bracket $\{\cdot, \cdot\}_\Sigma$ (`QNVP_cbracket`) and Part B -/

/-- Explicit induced QNVP Poisson bracket $\{F, G\}_\Sigma$ on $\Sigma$ evaluated on covectors
$\delta F, \delta G \in \mathfrak{s}$ at $(n_0, \bm{\pi}, \varrho) \in \Sigma$
(`QNVP_cbracket`, `manuscript.tex:389-397`). -/
def qnvpBracketCovec (ε : ℝ) (B : Torus2 → ℝ) (δF δG : SemidirectAlg)
    (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) : ℝ :=
  let hF : PhaseFn := fun w ξ ↦ n₀⁻¹ * δF.2 w ξ
  let hG : PhaseFn := fun w ξ ↦ n₀⁻¹ * δG.2 w ξ
  let Ω₀ : Torus2 → ℝ := fluidVorticity (fun _ ↦ n₀) vField
  let YF : Torus2 → Vec2 := velVecMoment (velGrad hF) ϱ
  let YG : Torus2 → Vec2 := velVecMoment (velGrad hG) ϱ
  let QF : Torus2 → Vec2 := velVecMoment (phaseSpatialGrad hF) ϱ
  let QG : Torus2 → Vec2 := velVecMoment (phaseSpatialGrad hG) ϱ
  let SF : Torus2 → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
    Matrix.of fun i j ↦ velMoment (fun w ξ ↦ velPartial i δF.2 w ξ * ξ j) ϱ z
  let SG : Torus2 → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
    Matrix.of fun i j ↦ velMoment (fun w ξ ↦ velPartial i δG.2 w ξ * ξ j) ϱ z
  (∫ z, (B z - ε * Ω₀ z) * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ * n₀ ∂torusMeasure) -
    (ε * ∫ z, (⟪δF.1.2 z, velVecMoment (phaseSpatialGrad δG.2) ϱ z⟫_ℝ -
        ⟪δG.1.2 z, velVecMoment (phaseSpatialGrad δF.2) ϱ z⟫_ℝ) ∂torusMeasure) -
    (ε * ∫ z, (⟪δF.1.2 z - YF z, torusTensorDiv SG z⟫_ℝ -
        ⟪δG.1.2 z - YG z, torusTensorDiv SF z⟫_ℝ) ∂torusMeasure) +
    (ε * ∫ z, ∫ ξ,
        (⟪phaseSpatialGrad hF z ξ, velGrad hG z ξ⟫_ℝ -
          ⟪phaseSpatialGrad hG z ξ, velGrad hF z ξ⟫_ℝ) *
        (n₀ * ϱ z ξ) ∂volume ∂torusMeasure) +
    (∫ z, ∫ ξ,
        (B z - ε * Ω₀ z) * ⟪velGrad hF z ξ, rotJ (velGrad hG z ξ)⟫_ℝ *
        (n₀ * ϱ z ξ) ∂volume ∂torusMeasure) -
    (ε * ∫ z, (⟪QF z, YG z⟫_ℝ - ⟪QG z, YF z⟫_ℝ) * n₀ ∂torusMeasure) -
    (∫ z, (B z - ε * Ω₀ z) * ⟪YF z, rotJ (YG z)⟫_ℝ * n₀ ∂torusMeasure)

theorem qnvpBracketCovec_def (ε : ℝ) (B : Torus2 → ℝ) (δF δG : SemidirectAlg)
    (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) :
    qnvpBracketCovec ε B δF δG n₀ vField ϱ =
      let hF : PhaseFn := fun w ξ ↦ n₀⁻¹ * δF.2 w ξ
      let hG : PhaseFn := fun w ξ ↦ n₀⁻¹ * δG.2 w ξ
      let Ω₀ : Torus2 → ℝ := fluidVorticity (fun _ ↦ n₀) vField
      let YF : Torus2 → Vec2 := velVecMoment (velGrad hF) ϱ
      let YG : Torus2 → Vec2 := velVecMoment (velGrad hG) ϱ
      let QF : Torus2 → Vec2 := velVecMoment (phaseSpatialGrad hF) ϱ
      let QG : Torus2 → Vec2 := velVecMoment (phaseSpatialGrad hG) ϱ
      let SF : Torus2 → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
        Matrix.of fun i j ↦ velMoment (fun w ξ ↦ velPartial i δF.2 w ξ * ξ j) ϱ z
      let SG : Torus2 → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
        Matrix.of fun i j ↦ velMoment (fun w ξ ↦ velPartial i δG.2 w ξ * ξ j) ϱ z
      (∫ z, (B z - ε * Ω₀ z) * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ * n₀ ∂torusMeasure) -
        (ε * ∫ z, (⟪δF.1.2 z, velVecMoment (phaseSpatialGrad δG.2) ϱ z⟫_ℝ -
            ⟪δG.1.2 z, velVecMoment (phaseSpatialGrad δF.2) ϱ z⟫_ℝ) ∂torusMeasure) -
        (ε * ∫ z, (⟪δF.1.2 z - YF z, torusTensorDiv SG z⟫_ℝ -
            ⟪δG.1.2 z - YG z, torusTensorDiv SF z⟫_ℝ) ∂torusMeasure) +
        (ε * ∫ z, ∫ ξ,
            (⟪phaseSpatialGrad hF z ξ, velGrad hG z ξ⟫_ℝ -
              ⟪phaseSpatialGrad hG z ξ, velGrad hF z ξ⟫_ℝ) *
            (n₀ * ϱ z ξ) ∂volume ∂torusMeasure) +
        (∫ z, ∫ ξ,
            (B z - ε * Ω₀ z) * ⟪velGrad hF z ξ, rotJ (velGrad hG z ξ)⟫_ℝ *
            (n₀ * ϱ z ξ) ∂volume ∂torusMeasure) -
        (ε * ∫ z, (⟪QF z, YG z⟫_ℝ - ⟪QG z, YF z⟫_ℝ) * n₀ ∂torusMeasure) -
        (∫ z, (B z - ε * Ω₀ z) * ⟪YF z, rotJ (YG z)⟫_ℝ * n₀ ∂torusMeasure) := by rfl

/-- Functional induced QNVP Poisson bracket $\{F, G\}_\Sigma(n_0, \bm{\pi}, \varrho)$ evaluated
via `qnvpBracketCovec` on covector-valued functional derivatives along $\Sigma$. -/
def qnvpBracket (ε : ℝ) (B : Torus2 → ℝ)
    (δF δG : ℝ × (Torus2 → Vec2) × PhaseFn → SemidirectAlg)
    (σ : ℝ × (Torus2 → Vec2) × PhaseFn) : ℝ :=
  qnvpBracketCovec ε B (δF σ) (δG σ) σ.1 σ.2.1 σ.2.2

theorem qnvpBracket_def (ε : ℝ) (B : Torus2 → ℝ)
    (δF δG : ℝ × (Torus2 → Vec2) × PhaseFn → SemidirectAlg)
    (σ : ℝ × (Torus2 → Vec2) × PhaseFn) :
    qnvpBracket ε B δF δG σ = qnvpBracketCovec ε B (δF σ) (δG σ) σ.1 σ.2.1 σ.2.2 := by rfl

/-- **Proposition 1 Part B (Explicit Induced Bracket Formula)** (`manuscript.tex:381-398`):
evaluating the ambient bracket `centeredBracketCovec` on the transverse covector extensions
$\widetilde{dF_\sigma}, \widetilde{dG_\sigma}$ at $\sigma = (n_0, \bm{\pi}, \varrho) \in \Sigma$
cancels all $\Delta^{-1}$ terms and reproduces `qnvpBracketCovec`. -/
theorem qnvpBracketCovec_eq_centeredBracketCovec_extension (ε : ℝ) {B : Torus2 → ℝ}
    (hB : IsSmoothTorus B) {n₀ : ℝ} (hn₀ : n₀ ≠ 0)
    {vField : Torus2 → Vec2} (hv : IsSmoothTorusVec vField)
    {ϱ : PhaseFn} (hϱ : IsSchwartzPhase ϱ)
    {δF δG : SemidirectAlg} (hδF : IsRegularCovec δF) (hδG : IsRegularCovec δG)
    (hδF_cov : IsSlowManifoldCovec δF) (hδG_cov : IsSlowManifoldCovec δG) :
    centeredBracketCovec ε B
        (slowManifoldCovecExtension ε B n₀ vField ϱ δF)
        (slowManifoldCovecExtension ε B n₀ vField ϱ δG)
        (fun _ ↦ n₀, vField, ϱ) =
      qnvpBracketCovec ε B δF δG n₀ vField ϱ := by
  have hδF_r := (isRegularCovec_iff δF).mp hδF
  have hδG_r := (isRegularCovec_iff δG).mp hδG
  rw [isSlowManifoldCovec_iff] at hδF_cov hδG_cov
  let ψF := slowManifoldPsi ε B n₀ vField ϱ δF
  let ψG := slowManifoldPsi ε B n₀ vField ϱ δG
  have hψF_sm : IsSmoothTorus ψF :=
    (isSmoothTorus_slowManifoldPsiRhs ε hB hn₀ hv hϱ hδF).invLaplacian
  have hψG_sm : IsSmoothTorus ψG :=
    (isSmoothTorus_slowManifoldPsiRhs ε hB hn₀ hv hϱ hδG).invLaplacian
  let Ω₀ : Torus2 → ℝ := fluidVorticity (fun _ ↦ n₀) vField
  have hΩ₀ : IsSmoothTorus Ω₀ := (isSmoothTorus_const n₀).fluidVorticity (fun _ ↦ hn₀) hv
  let hF : PhaseFn := fun w ξ ↦ n₀⁻¹ * δF.2 w ξ
  let hG : PhaseFn := fun w ξ ↦ n₀⁻¹ * δG.2 w ξ
  have hhF : IsPolyGrowthPhase hF := hδF_r.2.2.const_mul n₀⁻¹
  have hhG : IsPolyGrowthPhase hG := hδG_r.2.2.const_mul n₀⁻¹
  let YF : Torus2 → Vec2 := velVecMoment (velGrad hF) ϱ
  let YG : Torus2 → Vec2 := velVecMoment (velGrad hG) ϱ
  let QF : Torus2 → Vec2 := velVecMoment (phaseSpatialGrad hF) ϱ
  let QG : Torus2 → Vec2 := velVecMoment (phaseSpatialGrad hG) ϱ
  have hYF : IsSmoothTorusVec YF := hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
    simpa only [velGrad_apply] using hhF.velPartial i
  have hYG : IsSmoothTorusVec YG := hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
    simpa only [velGrad_apply] using hhG.velPartial i
  have hQF : IsSmoothTorusVec QF := hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
    simpa only [phaseSpatialGrad_apply] using hhF.phaseSpatialPartial i
  have hQG : IsSmoothTorusVec QG := hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
    simpa only [phaseSpatialGrad_apply] using hhG.phaseSpatialPartial i
  have hmF_sm : IsSmoothTorus (velMoment hF ϱ) := hhF.isSmoothTorus_velMoment hϱ
  have hmG_sm : IsSmoothTorus (velMoment hG ϱ) := hhG.isSmoothTorus_velMoment hϱ
  -- 1. First term in centeredBracketCovec: -ε * ∫ (...) * n₀
  have hterm1 : (-ε * ∫ z,
      (⟪δF.1.2 z, torusGrad (fun w ↦ δG.1.1 w + ψG w) z -
          torusGrad (velMoment hG ϱ) z + QG z⟫_ℝ -
        ⟪δG.1.2 z, torusGrad (fun w ↦ δF.1.1 w + ψF w) z -
          torusGrad (velMoment hF ϱ) z + QF z⟫_ℝ) * n₀ ∂torusMeasure) =
      -(ε * ∫ z, (⟪δF.1.2 z, velVecMoment (phaseSpatialGrad δG.2) ϱ z⟫_ℝ -
          ⟪δG.1.2 z, velVecMoment (phaseSpatialGrad δF.2) ϱ z⟫_ℝ) ∂torusMeasure) := by
    have horthF1 := integral_torusGrad_inner_eq_zero_of_divFree
      ((hδG_r.1.add_fun hψG_sm).sub_fun hmG_sm) hδF_r.2.1 hδF_cov.2
    have horthG1 := integral_torusGrad_inner_eq_zero_of_divFree
      ((hδF_r.1.add_fun hψF_sm).sub_fun hmF_sm) hδG_r.2.1 hδG_cov.2
    have hcommF1 : (∫ z, ⟪δF.1.2 z, torusGrad (fun w ↦ (δG.1.1 w + ψG w) -
          velMoment hG ϱ w) z⟫_ℝ ∂torusMeasure) = 0 := by
      have hc : (∫ z, ⟪δF.1.2 z, torusGrad (fun w ↦ (δG.1.1 w + ψG w) -
            velMoment hG ϱ w) z⟫_ℝ ∂torusMeasure) =
          ∫ z, ⟪torusGrad (fun w ↦ (δG.1.1 w + ψG w) - velMoment hG ϱ w) z,
            δF.1.2 z⟫_ℝ ∂torusMeasure := by
        congr 1; ext z; exact real_inner_comm _ _
      rw [hc, horthF1]
    have hcommG1 : (∫ z, ⟪δG.1.2 z, torusGrad (fun w ↦ (δF.1.1 w + ψF w) -
          velMoment hF ϱ w) z⟫_ℝ ∂torusMeasure) = 0 := by
      have hc : (∫ z, ⟪δG.1.2 z, torusGrad (fun w ↦ (δF.1.1 w + ψF w) -
            velMoment hF ϱ w) z⟫_ℝ ∂torusMeasure) =
          ∫ z, ⟪torusGrad (fun w ↦ (δF.1.1 w + ψF w) - velMoment hF ϱ w) z,
            δG.1.2 z⟫_ℝ ∂torusMeasure := by
        congr 1; ext z; exact real_inner_comm _ _
      rw [hc, horthG1]
    have hQG_eq : ∀ z, QG z = n₀⁻¹ • velVecMoment (phaseSpatialGrad δG.2) ϱ z := fun z ↦ by
      ext i
      simp only [QG, velVecMoment_apply, phaseSpatialGrad_apply, PiLp.smul_apply, smul_eq_mul]
      have hpt : (fun ξ ↦ phaseSpatialPartial i hG z ξ * ϱ z ξ) =
          fun ξ ↦ n₀⁻¹ * (phaseSpatialPartial i δG.2 z ξ * ϱ z ξ) := by
        ext ξ
        have hp : phaseSpatialPartial i hG z ξ = n₀⁻¹ * phaseSpatialPartial i δG.2 z ξ := by
          simp only [hG, phaseSpatialPartial_def, torusPartial_const_mul]
        rw [hp]; ring
      rw [hpt, integral_const_mul]
    have hQF_eq : ∀ z, QF z = n₀⁻¹ • velVecMoment (phaseSpatialGrad δF.2) ϱ z := fun z ↦ by
      ext i
      simp only [QF, velVecMoment_apply, phaseSpatialGrad_apply, PiLp.smul_apply, smul_eq_mul]
      have hpt : (fun ξ ↦ phaseSpatialPartial i hF z ξ * ϱ z ξ) =
          fun ξ ↦ n₀⁻¹ * (phaseSpatialPartial i δF.2 z ξ * ϱ z ξ) := by
        ext ξ
        have hp : phaseSpatialPartial i hF z ξ = n₀⁻¹ * phaseSpatialPartial i δF.2 z ξ := by
          simp only [hF, phaseSpatialPartial_def, torusPartial_const_mul]
        rw [hp]; ring
      rw [hpt, integral_const_mul]
    have hQ_smG : IsSmoothTorusVec (velVecMoment (phaseSpatialGrad δG.2) ϱ) :=
      hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
        simpa only [phaseSpatialGrad_apply] using hδG_r.2.2.phaseSpatialPartial i
    have hQ_smF : IsSmoothTorusVec (velVecMoment (phaseSpatialGrad δF.2) ϱ) :=
      hϱ.isSmoothTorusVec_velVecMoment fun i ↦ by
        simpa only [phaseSpatialGrad_apply] using hδF_r.2.2.phaseSpatialPartial i
    have hgradG : ∀ z, torusGrad (fun w ↦ δG.1.1 w + ψG w) z - torusGrad (velMoment hG ϱ) z =
        torusGrad (fun w ↦ (δG.1.1 w + ψG w) - velMoment hG ϱ w) z := fun z ↦
      (torusGrad_sub (hδG_r.1.add_fun hψG_sm) hmG_sm z).symm
    have hgradF : ∀ z, torusGrad (fun w ↦ δF.1.1 w + ψF w) z - torusGrad (velMoment hF ϱ) z =
        torusGrad (fun w ↦ (δF.1.1 w + ψF w) - velMoment hF ϱ w) z := fun z ↦
      (torusGrad_sub (hδF_r.1.add_fun hψF_sm) hmF_sm z).symm
    let k1 : Torus2 → ℝ := fun z ↦
      ⟪δF.1.2 z, torusGrad (fun w ↦ (δG.1.1 w + ψG w) - velMoment hG ϱ w) z⟫_ℝ
    let k2 : Torus2 → ℝ := fun z ↦ ⟪δF.1.2 z, velVecMoment (phaseSpatialGrad δG.2) ϱ z⟫_ℝ
    let k3 : Torus2 → ℝ := fun z ↦
      ⟪δG.1.2 z, torusGrad (fun w ↦ (δF.1.1 w + ψF w) - velMoment hF ϱ w) z⟫_ℝ
    let k4 : Torus2 → ℝ := fun z ↦ ⟪δG.1.2 z, velVecMoment (phaseSpatialGrad δF.2) ϱ z⟫_ℝ
    have hk1 : IsSmoothTorus k1 :=
      hδF_r.2.1.inner_fun ((hδG_r.1.add_fun hψG_sm).sub_fun hmG_sm).torusGrad
    have hk2 : IsSmoothTorus k2 := hδF_r.2.1.inner_fun hQ_smG
    have hk3 : IsSmoothTorus k3 :=
      hδG_r.2.1.inner_fun ((hδF_r.1.add_fun hψF_sm).sub_fun hmF_sm).torusGrad
    have hk4 : IsSmoothTorus k4 := hδG_r.2.1.inner_fun hQ_smF
    have hpt : (fun z ↦ (⟪δF.1.2 z, torusGrad (fun w ↦ δG.1.1 w + ψG w) z -
            torusGrad (velMoment hG ϱ) z + QG z⟫_ℝ -
          ⟪δG.1.2 z, torusGrad (fun w ↦ δF.1.1 w + ψF w) z -
            torusGrad (velMoment hF ϱ) z + QF z⟫_ℝ) * n₀) =
        fun z ↦ (n₀ * k1 z + k2 z) - (n₀ * k3 z + k4 z) := by
      ext z
      dsimp [k1, k2, k3, k4]
      rw [hgradG z, hgradF z, hQG_eq z, hQF_eq z]
      simp only [inner_add_right, inner_smul_right]
      have hn1 : n₀ * (n₀⁻¹ * ⟪δF.1.2 z, velVecMoment (phaseSpatialGrad δG.2) ϱ z⟫_ℝ) =
          ⟪δF.1.2 z, velVecMoment (phaseSpatialGrad δG.2) ϱ z⟫_ℝ := by
        field_simp [hn₀]
      have hn2 : n₀ * (n₀⁻¹ * ⟪δG.1.2 z, velVecMoment (phaseSpatialGrad δF.2) ϱ z⟫_ℝ) =
          ⟪δG.1.2 z, velVecMoment (phaseSpatialGrad δF.2) ϱ z⟫_ℝ := by
        field_simp [hn₀]
      linarith
    rw [hpt,
      integral_sub ((hk1.const_mul n₀).add_fun hk2).integrable
        ((hk3.const_mul n₀).add_fun hk4).integrable,
      integral_add (hk1.const_mul n₀).integrable hk2.integrable,
      integral_add (hk3.const_mul n₀).integrable hk4.integrable,
      integral_const_mul, integral_const_mul]
    have hk1_0 : ∫ z, k1 z ∂torusMeasure = 0 := hcommF1
    have hk3_0 : ∫ z, k3 z ∂torusMeasure = 0 := hcommG1
    rw [hk1_0, hk3_0, integral_sub hk2.integrable hk4.integrable]
    ring
  -- 2. Commutator + B term: -ε * ∫ ⟪[δF, δG], vField⟫ + ∫ B * ⟪δF, J δG⟫ * n₀
  have hterm2 : -(ε * ∫ z, ⟪vecBracket δF.1.2 δG.1.2 z, vField z⟫_ℝ ∂torusMeasure) +
      (∫ z, B z * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ * n₀ ∂torusMeasure) =
      ∫ z, (B z - ε * Ω₀ z) * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ * n₀ ∂torusMeasure := by
    have horthG := integral_torusGrad_inner_eq_zero_of_divFree
      (hv.inner_fun hδG_r.2.1) hδF_r.2.1 hδF_cov.2
    have hcommG : (∫ z, ⟪δF.1.2 z, torusGrad (fun w ↦ ⟪vField w, δG.1.2 w⟫_ℝ) z⟫_ℝ
        ∂torusMeasure) = 0 := by
      have hc : (∫ z, ⟪δF.1.2 z, torusGrad (fun w ↦ ⟪vField w, δG.1.2 w⟫_ℝ) z⟫_ℝ
          ∂torusMeasure) =
          ∫ z, ⟪torusGrad (fun w ↦ ⟪vField w, δG.1.2 w⟫_ℝ) z, δF.1.2 z⟫_ℝ
            ∂torusMeasure := by
        congr 1; ext z; exact real_inner_comm _ _
      rw [hc, horthG]
    have horthF := integral_torusGrad_inner_eq_zero_of_divFree
      (hv.inner_fun hδF_r.2.1) hδG_r.2.1 hδG_cov.2
    have hcommF : (∫ z, ⟪δG.1.2 z, torusGrad (fun w ↦ ⟪vField w, δF.1.2 w⟫_ℝ) z⟫_ℝ
        ∂torusMeasure) = 0 := by
      have hc : (∫ z, ⟪δG.1.2 z, torusGrad (fun w ↦ ⟪vField w, δF.1.2 w⟫_ℝ) z⟫_ℝ
          ∂torusMeasure) =
          ∫ z, ⟪torusGrad (fun w ↦ ⟪vField w, δF.1.2 w⟫_ℝ) z, δG.1.2 z⟫_ℝ
            ∂torusMeasure := by
        congr 1; ext z; exact real_inner_comm _ _
      rw [hc, horthF]
    have hΩ₀_eq : ∀ z, torusVorticity vField z = n₀ * Ω₀ z := fun z ↦ by
      simp only [Ω₀, fluidVorticity_def, torusVorticity_eq_curl, PiLp.smul_apply, smul_eq_mul,
        torusPartial_const_mul]
      field_simp [hn₀]
    have hbr_pt : (fun z ↦ ⟪vecBracket δF.1.2 δG.1.2 z, vField z⟫_ℝ) =
        fun z ↦ ⟪δF.1.2 z, torusGrad (fun w ↦ ⟪vField w, δG.1.2 w⟫_ℝ) z⟫_ℝ -
          ⟪δG.1.2 z, torusGrad (fun w ↦ ⟪vField w, δF.1.2 w⟫_ℝ) z⟫_ℝ +
          n₀ * (Ω₀ z * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ) := by
      ext z
      rw [vecBracket_inner_eq hδF_r.2.1 hδG_r.2.1 hv z, hΩ₀_eq z]
      ring
    have j1 : IsSmoothTorus (fun z ↦ ⟪δF.1.2 z, torusGrad (fun w ↦ ⟪vField w, δG.1.2 w⟫_ℝ) z⟫_ℝ) :=
      hδF_r.2.1.inner_fun (hv.inner_fun hδG_r.2.1).torusGrad
    have j2 : IsSmoothTorus (fun z ↦ ⟪δG.1.2 z, torusGrad (fun w ↦ ⟪vField w, δF.1.2 w⟫_ℝ) z⟫_ℝ) :=
      hδG_r.2.1.inner_fun (hv.inner_fun hδF_r.2.1).torusGrad
    have j3 : IsSmoothTorus (fun z ↦ Ω₀ z * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ) :=
      hΩ₀.mul_fun (hδF_r.2.1.inner_fun hδG_r.2.1.rotJ)
    have jB : IsSmoothTorus (fun z ↦ B z * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ * n₀) :=
      (hB.mul_fun (hδF_r.2.1.inner_fun hδG_r.2.1.rotJ)).mul_fun (isSmoothTorus_const n₀)
    have hbr_int : (∫ z, ⟪vecBracket δF.1.2 δG.1.2 z, vField z⟫_ℝ ∂torusMeasure) =
        n₀ * ∫ z, Ω₀ z * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ ∂torusMeasure := by
      rw [hbr_pt, integral_add (j1.sub_fun j2).integrable (j3.const_mul n₀).integrable,
        integral_sub j1.integrable j2.integrable, hcommG, hcommF, sub_self, zero_add,
        integral_const_mul]
    rw [hbr_int]
    have hpt_comb : (fun z ↦ (B z - ε * Ω₀ z) * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ * n₀) =
        fun z ↦ B z * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ * n₀ -
          (ε * n₀) * (Ω₀ z * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ) := by
      ext z; ring
    rw [hpt_comb, integral_sub jB.integrable (j3.const_mul (ε * n₀)).integrable,
      integral_const_mul]
    ring
  -- 3. Tensor divergence term: torusTensorDiv TG = torusTensorDiv SG
  have hTG_eq : ∀ z,
      torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
        n₀ * velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ w) z =
      torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
        velMoment (fun y ξ ↦ velPartial i δG.2 y ξ * ξ j) ϱ w) z := by
    intro z
    congr 1; ext w i j
    simp only [Matrix.of_apply, velMoment_def]
    have hpt : (fun ξ ↦ velPartial i hG w ξ * ξ j * ϱ w ξ) =
        fun ξ ↦ n₀⁻¹ * (velPartial i δG.2 w ξ * ξ j * ϱ w ξ) := by
      ext ξ
      have hv : velPartial i hG w ξ = n₀⁻¹ * velPartial i δG.2 w ξ := by
        simp only [hG, velPartial_def, deriv_const_mul_field]
      rw [hv]; ring
    rw [hpt, integral_const_mul]
    field_simp [hn₀]
  have hTF_eq : ∀ z,
      torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
        n₀ * velMoment (fun y ξ ↦ velPartial i hF y ξ * ξ j) ϱ w) z =
      torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
        velMoment (fun y ξ ↦ velPartial i δF.2 y ξ * ξ j) ϱ w) z := by
    intro z
    congr 1; ext w i j
    simp only [Matrix.of_apply, velMoment_def]
    have hpt : (fun ξ ↦ velPartial i hF w ξ * ξ j * ϱ w ξ) =
        fun ξ ↦ n₀⁻¹ * (velPartial i δF.2 w ξ * ξ j * ϱ w ξ) := by
      ext ξ
      have hv : velPartial i hF w ξ = n₀⁻¹ * velPartial i δF.2 w ξ := by
        simp only [hF, velPartial_def, deriv_const_mul_field]
      rw [hv]; ring
    rw [hpt, integral_const_mul]
    field_simp [hn₀]
  have hterm3 : (∫ z, (⟪δF.1.2 z - YF z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
          n₀ * velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ w) z⟫_ℝ -
        ⟪δG.1.2 z - YG z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
          n₀ * velMoment (fun y ξ ↦ velPartial i hF y ξ * ξ j) ϱ w) z⟫_ℝ) ∂torusMeasure) =
      ∫ z, (⟪δF.1.2 z - YF z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
          velMoment (fun y ξ ↦ velPartial i δG.2 y ξ * ξ j) ϱ w) z⟫_ℝ -
        ⟪δG.1.2 z - YG z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
          velMoment (fun y ξ ↦ velPartial i δF.2 y ξ * ξ j) ϱ w) z⟫_ℝ) ∂torusMeasure := by
    congr 1; ext z; rw [hTG_eq z, hTF_eq z]
  simp only [centeredBracketCovec_def, slowManifoldCovecExtension_def, qnvpBracketCovec_def]
  change (-ε * ∫ z,
      (⟪δF.1.2 z, torusGrad (fun w ↦ δG.1.1 w + ψG w) z -
          torusGrad (velMoment hG ϱ) z + QG z⟫_ℝ -
        ⟪δG.1.2 z, torusGrad (fun w ↦ δF.1.1 w + ψF w) z -
          torusGrad (velMoment hF ϱ) z + QF z⟫_ℝ) * n₀ ∂torusMeasure) -
    (ε * ∫ z, ⟪vecBracket δF.1.2 δG.1.2 z, vField z⟫_ℝ ∂torusMeasure) +
    (∫ z, B z * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ * n₀ ∂torusMeasure) + _ + _ - _ - _ -
    (ε * ∫ z, (⟪δF.1.2 z - YF z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
          n₀ * velMoment (fun y ξ ↦ velPartial i hG y ξ * ξ j) ϱ w) z⟫_ℝ -
        ⟪δG.1.2 z - YG z, torusTensorDiv (fun w ↦ Matrix.of fun i j ↦
          n₀ * velMoment (fun y ξ ↦ velPartial i hF y ξ * ξ j) ϱ w) z⟫_ℝ) ∂torusMeasure) = _
  rw [hterm3]
  have h12 : (-ε * ∫ z,
      (⟪δF.1.2 z, torusGrad (fun w ↦ δG.1.1 w + ψG w) z -
          torusGrad (velMoment hG ϱ) z + QG z⟫_ℝ -
        ⟪δG.1.2 z, torusGrad (fun w ↦ δF.1.1 w + ψF w) z -
          torusGrad (velMoment hF ϱ) z + QF z⟫_ℝ) * n₀ ∂torusMeasure) -
      (ε * ∫ z, ⟪vecBracket δF.1.2 δG.1.2 z, vField z⟫_ℝ ∂torusMeasure) +
      (∫ z, B z * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ * n₀ ∂torusMeasure) =
      (∫ z, (B z - ε * Ω₀ z) * ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ * n₀ ∂torusMeasure) -
      (ε * ∫ z, (⟪δF.1.2 z, velVecMoment (phaseSpatialGrad δG.2) ϱ z⟫_ℝ -
          ⟪δG.1.2 z, velVecMoment (phaseSpatialGrad δF.2) ϱ z⟫_ℝ) ∂torusMeasure) := by
    linarith [hterm1, hterm2]
  linarith [h12]

/-- Skew-symmetry of the induced QNVP bracket `qnvpBracketCovec`. -/
theorem qnvpBracketCovec_skew (ε : ℝ) (B : Torus2 → ℝ) (δF δG : SemidirectAlg)
    (n₀ : ℝ) (vField : Torus2 → Vec2) (ϱ : PhaseFn) :
    qnvpBracketCovec ε B δF δG n₀ vField ϱ =
      -qnvpBracketCovec ε B δG δF n₀ vField ϱ := by
  simp only [qnvpBracketCovec_def]
  have hneg_t : ∀ f : Torus2 → ℝ,
      (∫ z, f z ∂torusMeasure) = -∫ z, -f z ∂torusMeasure := fun f ↦ by
    rw [integral_neg, neg_neg]
  have hneg_p : ∀ f : PhaseFn,
      (∫ z, ∫ ξ, f z ξ ∂volume ∂torusMeasure) =
        -∫ z, ∫ ξ, -f z ξ ∂volume ∂torusMeasure := fun f ↦ by
    simp only [integral_neg, neg_neg]
  rw [hneg_t (fun z ↦ (B z - ε * fluidVorticity (fun _ ↦ n₀) vField z) *
        ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ * n₀),
    hneg_t (fun z ↦ ⟪δF.1.2 z, velVecMoment (phaseSpatialGrad δG.2) ϱ z⟫_ℝ -
        ⟪δG.1.2 z, velVecMoment (phaseSpatialGrad δF.2) ϱ z⟫_ℝ),
    hneg_t (fun z ↦ ⟪δF.1.2 z - _, _⟫_ℝ - ⟪δG.1.2 z - _, _⟫_ℝ),
    hneg_p (fun z ξ ↦ (⟪phaseSpatialGrad _ z ξ, _⟫_ℝ - _) * (n₀ * ϱ z ξ)),
    hneg_p (fun z ξ ↦ (B z - ε * fluidVorticity (fun _ ↦ n₀) vField z) * _ * (n₀ * ϱ z ξ)),
    hneg_t (fun z ↦ (⟪velVecMoment (phaseSpatialGrad _) ϱ z, _⟫_ℝ - _) * n₀),
    hneg_t (fun z ↦ (B z - ε * fluidVorticity (fun _ ↦ n₀) vField z) *
        ⟪velVecMoment (velGrad _) ϱ z, _⟫_ℝ * n₀)]
  have e1 : ∀ z : Torus2,
      -((B z - ε * fluidVorticity (fun _ ↦ n₀) vField z) *
          ⟪δF.1.2 z, rotJ (δG.1.2 z)⟫_ℝ * n₀) =
        (B z - ε * fluidVorticity (fun _ ↦ n₀) vField z) *
          ⟪δG.1.2 z, rotJ (δF.1.2 z)⟫_ℝ * n₀ := fun z ↦ by
    rw [inner_rotJ_right (δF.1.2 z) (δG.1.2 z),
      real_inner_comm (rotJ (δF.1.2 z)) (δG.1.2 z)]; ring
  have e5 : ∀ (z : Torus2) (ξ : Vec2),
      -((B z - ε * fluidVorticity (fun _ ↦ n₀) vField z) *
          ⟪velGrad (fun w ξ ↦ n₀⁻¹ * δF.2 w ξ) z ξ,
            rotJ (velGrad (fun w ξ ↦ n₀⁻¹ * δG.2 w ξ) z ξ)⟫_ℝ *
          (n₀ * ϱ z ξ)) =
        (B z - ε * fluidVorticity (fun _ ↦ n₀) vField z) *
          ⟪velGrad (fun w ξ ↦ n₀⁻¹ * δG.2 w ξ) z ξ,
            rotJ (velGrad (fun w ξ ↦ n₀⁻¹ * δF.2 w ξ) z ξ)⟫_ℝ *
          (n₀ * ϱ z ξ) := fun z ξ ↦ by
    rw [inner_rotJ_right, real_inner_comm (rotJ _) _]; ring
  have e7 : ∀ z : Torus2,
      -((B z - ε * fluidVorticity (fun _ ↦ n₀) vField z) *
          ⟪velVecMoment (velGrad (fun w ξ ↦ n₀⁻¹ * δF.2 w ξ)) ϱ z,
            rotJ (velVecMoment (velGrad (fun w ξ ↦ n₀⁻¹ * δG.2 w ξ)) ϱ z)⟫_ℝ *
          n₀) =
        (B z - ε * fluidVorticity (fun _ ↦ n₀) vField z) *
          ⟪velVecMoment (velGrad (fun w ξ ↦ n₀⁻¹ * δG.2 w ξ)) ϱ z,
            rotJ (velVecMoment (velGrad (fun w ξ ↦ n₀⁻¹ * δF.2 w ξ)) ϱ z)⟫_ℝ *
          n₀ := fun z ↦ by
    rw [inner_rotJ_right, real_inner_comm (rotJ _) _]; ring
  have hsub : ∀ a b c : ℝ, -((a - b) * c) = (b - a) * c := fun _ _ _ ↦ by ring
  simp_rw [e1, e5, e7, hsub, neg_sub]
  ring

end Papers.arxiv_2506_21415

