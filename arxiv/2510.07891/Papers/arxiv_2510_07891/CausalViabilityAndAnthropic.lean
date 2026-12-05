module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Bermudez, "Metric Signature as an
   Auxiliary Order Parameter: A Causal Viability Criterion", arXiv:2510.07891 (v1),
   https://arxiv.org/abs/2510.07891v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.RobertsonWalker.WarpedProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2510_07891.CauchyEvolutionAndEnergy
public import Papers.arxiv_2510_07891.CraigWeinsteinConstraint
public import Papers.arxiv_2510_07891.CurvatureViability
public import Papers.arxiv_2510_07891.PdeSymbolAndCauchy
public import Papers.arxiv_2510_07891.SignatureAction
public import Papers.arxiv_2510_07891.StarobinskySpectralTest

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Causal & Spectral Viability Synthesis, Anthropic Conditioning, and Prior Dependence

Formalizes Sections 3, 3.1, and 4 (`signature_order_parameter_note.tex`, lines 311–413,
Equations `(25)`–`(26)`) of Miguel Bermudez, *Metric Signature as an Auxiliary Order Parameter:
A Causal Viability Criterion* (`arXiv:2510.07891v1`), under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_07891

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Manifold
open scoped ContDiff Finset Manifold Topology

/-! ### 1. Five-Branch Causal Viability and PDE/Cauchy Synthesis -/
section CausalViability

/-- Causal viability of a 4D signature branch `p : Fin 5`: hyperbolic principal symbol. -/
def IsCausallyViableBranch4 (p : Fin 5) : Prop := IsHyperbolicSymbol (signatureRep 4 p.val)

/-- Unfolding formula for `IsCausallyViableBranch4`. -/
theorem isCausallyViableBranch4_def :
    IsCausallyViableBranch4 = fun p : Fin 5 ↦ IsHyperbolicSymbol (signatureRep 4 p.val) := by rfl

/-- Exactly `p = 1` (`(1, 3)`) and `p = 3` (`(3, 1)`) are causally viable in four dimensions. -/
@[simp] theorem isCausallyViableBranch4_iff (p : Fin 5) :
    IsCausallyViableBranch4 p ↔ p = 1 ∨ p = 3 := by
  have h2 := ((isUltrahyperbolicSymbol_iff _).mp isUltrahyperbolicSymbol_signatureRep_four_two).2.2
  rw [isCausallyViableBranch4_def]; fin_cases p <;> simp only [Fin.isValue, Fin.reduceFinMk,
    Fin.reduceEq, or_self, or_false, false_or, iff_true, iff_false]
  exacts [not_isHyperbolicSymbol_of_isEllipticSymbol isEllipticSymbol_signatureRep_four_zero,
    isHyperbolicSymbol_signatureRep_four_one, h2, isHyperbolicSymbol_signatureRep_four_three,
    not_isHyperbolicSymbol_of_isEllipticSymbol isEllipticSymbol_signatureRep_four_four]

/-- Exactly the Euclidean branches `p = 0` (`(0, 4)`) and `p = 4` (`(4, 0)`) are elliptic. -/
theorem isEllipticSymbol_signatureRep_four_iff (p : Fin 5) :
    IsEllipticSymbol (signatureRep 4 p.val) ↔ p = 0 ∨ p = 4 := by
  have h2 := ((isUltrahyperbolicSymbol_iff _).mp isUltrahyperbolicSymbol_signatureRep_four_two).2.1
  fin_cases p <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, or_self, or_false,
    false_or, iff_true, iff_false]
  exacts [isEllipticSymbol_signatureRep_four_zero,
    fun h ↦ not_isHyperbolicSymbol_of_isEllipticSymbol h isHyperbolicSymbol_signatureRep_four_one,
    h2, fun h ↦ not_isHyperbolicSymbol_of_isEllipticSymbol h
      isHyperbolicSymbol_signatureRep_four_three, isEllipticSymbol_signatureRep_four_four]

/-- Exactly the split-signature branch `p = 2` (`(2, 2)`) is ultrahyperbolic. -/
theorem isUltrahyperbolicSymbol_signatureRep_four_iff (p : Fin 5) :
    IsUltrahyperbolicSymbol (signatureRep 4 p.val) ↔ p = 2 := by
  fin_cases p <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, iff_false, iff_true]
  exacts [fun h ↦ ((isUltrahyperbolicSymbol_iff _).mp h).2.1
    isEllipticSymbol_signatureRep_four_zero,
    fun h ↦ ((isUltrahyperbolicSymbol_iff _).mp h).2.2
      isHyperbolicSymbol_signatureRep_four_one,
    isUltrahyperbolicSymbol_signatureRep_four_two,
    fun h ↦ ((isUltrahyperbolicSymbol_iff _).mp h).2.2
      isHyperbolicSymbol_signatureRep_four_three,
    fun h ↦ ((isUltrahyperbolicSymbol_iff _).mp h).2.1
      isEllipticSymbol_signatureRep_four_four]

/-- **Full five-branch 4D PDE and Cauchy synthesis (`p = 0..4`).** -/
theorem five_branch_pde_cauchy_synthesis :
    (∀ p : Fin 5, (p = 0 ∨ p = 4) → IsEllipticSymbol (signatureRep 4 p.val) ∧
      ¬ IsCausallyViableBranch4 p ∧
      ∀ n : Fin 4 → ℝ, principalSymbol (signatureRep 4 p.val) n ≠ 0 →
        ∃ u : ℕ → (Fin 4 → ℝ) → ℂ, (∀ k : ℕ, ContDiff ℝ ∞ (u k)) ∧
          (∀ k : ℕ, 1 ≤ k → ∀ x, waveOp (signatureRep 4 p.val) (u k) x = 0) ∧
          (∀ x, n ⬝ᵥ x = 0 → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop (nhds 0) ∧
            Tendsto (fun k : ℕ ↦ ‖fderiv ℝ (u (k + 1)) x n‖) atTop (nhds 0)) ∧
          (∀ x, 0 < n ⬝ᵥ x → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop atTop)) ∧
    (IsUltrahyperbolicSymbol (signatureRep 4 2) ∧ ¬ IsCausallyViableBranch4 2 ∧
      (∀ n : Fin 4 → ℝ, principalSymbol (signatureRep 4 2) n ≠ 0 →
        ∃ u : ℕ → (Fin 4 → ℝ) → ℂ, (∀ k : ℕ, ContDiff ℝ ∞ (u k)) ∧
          (∀ k : ℕ, 1 ≤ k → ∀ x, waveOp (signatureRep 4 2) (u k) x = 0) ∧
          (∀ x, n ⬝ᵥ x = 0 → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop (nhds 0) ∧
            Tendsto (fun k : ℕ ↦ ‖fderiv ℝ (u (k + 1)) x n‖) atTop (nhds 0)) ∧
          (∀ x, 0 < n ⬝ᵥ x → Tendsto (fun k : ℕ ↦ ‖u (k + 1) x‖) atTop atTop)) ∧
      (∀ {f g : EuclideanSpace ℝ (Fin 3) → ℂ}, Continuous f → HasCompactSupport f →
        Continuous g → HasCompactSupport g → ∀ uHat uHat' : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ,
        (∀ η, uHat 0 η = FourierTransform.fourier f η ∧
          uHat' 0 η = FourierTransform.fourier g η) →
        (∀ η t₂, HasDerivAt (fun t ↦ uHat t η) (uHat' t₂ η) t₂ ∧ HasDerivAt (fun t ↦ uHat' t η)
          (((2 * Real.pi) ^ 2 * (η 0 ^ 2 - η 1 ^ 2 - η 2 ^ 2) : ℝ) • uHat t₂ η) t₂) →
        (∀ η, ∃ C : ℝ, ∀ t₂, ‖uHat t₂ η‖ ≤ C) → f = 0 ∧ g = 0)) ∧
    (IsCausallyViableBranch4 1 ∧ IsCausallyViableBranch4 3 ∧
      (∀ {R T : ℝ}, 0 < R → 0 < T → ∀ {U₁ U₂ : (Fin 4 → ℝ) → ℝ},
        ContDiff ℝ 2 U₁ → ContDiff ℝ 2 U₂ →
        (∀ y : Fin 4 → ℝ, y 0 ∈ Set.Icc (-T) T →
          (∃ j : Fin 3, R ≤ |y j.succ|) → U₁ y = 0) →
        (∀ y : Fin 4 → ℝ, y 0 ∈ Set.Icc (-T) T →
          (∃ j : Fin 3, R ≤ |y j.succ|) → U₂ y = 0) →
        (∀ y : Fin 4 → ℝ, y 0 ∈ Set.Icc (-T) T → waveOpReal (signatureRep 4 1) U₁ y = 0) →
        (∀ y : Fin 4 → ℝ, y 0 ∈ Set.Icc (-T) T → waveOpReal (signatureRep 4 1) U₂ y = 0) →
        (∀ x, U₁ (Fin.cons 0 x) = U₂ (Fin.cons 0 x)) → (∀ x,
          fderiv ℝ U₁ (Fin.cons 0 x) (Pi.single 0 1) =
            fderiv ℝ U₂ (Fin.cons 0 x) (Pi.single 0 1)) →
        ∀ y : Fin 4 → ℝ, y 0 ∈ Set.Icc (-T) T → U₁ y = U₂ y) ∧
      (∀ {R T : ℝ}, 0 < R → 0 < T → ∀ {U₁ U₂ : (Fin 4 → ℝ) → ℝ},
        ContDiff ℝ 2 U₁ → ContDiff ℝ 2 U₂ →
        (∀ y : Fin 4 → ℝ, y 3 ∈ Set.Icc (-T) T →
          (∃ j : Fin 3, R ≤ |y j.castSucc|) → U₁ y = 0) →
        (∀ y : Fin 4 → ℝ, y 3 ∈ Set.Icc (-T) T →
          (∃ j : Fin 3, R ≤ |y j.castSucc|) → U₂ y = 0) →
        (∀ y : Fin 4 → ℝ, y 3 ∈ Set.Icc (-T) T → waveOpReal (signatureRep 4 3) U₁ y = 0) →
        (∀ y : Fin 4 → ℝ, y 3 ∈ Set.Icc (-T) T → waveOpReal (signatureRep 4 3) U₂ y = 0) →
        (∀ x, U₁ (Fin.snoc x 0) = U₂ (Fin.snoc x 0)) → (∀ x,
          fderiv ℝ U₁ (Fin.snoc x 0) (Pi.single 3 1) =
            fderiv ℝ U₂ (Fin.snoc x 0) (Pi.single 3 1)) →
        ∀ y : Fin 4 → ℝ, y 3 ∈ Set.Icc (-T) T → U₁ y = U₂ y)) :=
  ⟨fun _ hp ↦ hp.elim (fun h ↦ h ▸ ⟨isEllipticSymbol_signatureRep_four_zero, by simp,
      hadamard_blowup_four_zero⟩) (fun h ↦ h ▸ ⟨isEllipticSymbol_signatureRep_four_four, by simp,
      hadamard_blowup_four_four⟩),
    ⟨isUltrahyperbolicSymbol_signatureRep_four_two, by simp, hadamard_blowup_four_two,
      fun hf1 hf2 hg1 hg2 uHat uHat' h0 hode hbd ↦
        craigWeinstein_cauchy_data_vanishes_if_compactSupport
          hf1 hf2 hg1 hg2 uHat uHat' h0 hode hbd⟩,
    ⟨by simp, by simp, fun hR hT _ _ ↦ cauchy_uniqueness_four_one hR hT,
      fun hR hT _ _ ↦ cauchy_uniqueness_four_three hR hT⟩⟩

/-- On any 4D manifold, `metricMatrixAt g x b` is hyperbolic iff `g.signature x` realizes a
causally viable branch `p : Fin 5` (`(3, 1)` or `(1, 3)`). -/
theorem isHyperbolicSymbol_metricMatrixAt_iff_causalBranch
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hd : Module.finrank ℝ E = 4)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)) :
    IsHyperbolicSymbol (metricMatrixAt g x b) ↔
      ∃ p : Fin 5, g.signature x = (4 - p.val, p.val) ∧ IsCausallyViableBranch4 p := by
  rw [← (five_branch_pde_classification_at hd g x b).2.2.1]
  refine ⟨fun h ↦ h.elim (fun hs ↦ ⟨1, by simpa using hs, by simp⟩)
    (fun hs ↦ ⟨3, by simpa using hs, by simp⟩), fun ⟨p, hsig, hp⟩ ↦ ?_⟩
  rcases (isCausallyViableBranch4_iff p).mp hp with rfl | rfl
  exacts [Or.inl (by simpa using hsig), Or.inr (by simpa using hsig)]

end CausalViability

/-! ### 2. Spectral Viability, Combined Viability, and Manifold Criterion -/
section SpectralAndCombinedViability

/-- Spectral viability on the causally viable (Lorentzian) 4D branches in the `(-+++)`
convention: `(1, 3)` (`p = 1`) carries `L_g = σ R + α R²`, while under $g \mapsto -g$ (Eqs.
`(22)`–`(24)`) the opposite branch `(3, 1)` (`p = 3`) carries `L_{-g} = -σ R + α R²`, requiring
`f'(0) > 0` and `m₀² > 0`. -/
def IsSpectrallyViableBranch4 (sigma alpha : ℝ) (p : Fin 5) : Prop :=
  (p = 1 ∧ 0 < starobinskyPolyDeriv sigma alpha 0 ∧ 0 < scalaronMassSq sigma alpha) ∨
    (p = 3 ∧ 0 < starobinskyPolyDeriv (-sigma) alpha 0 ∧ 0 < scalaronMassSq (-sigma) alpha)

/-- Unfolding formula for `IsSpectrallyViableBranch4`. -/
theorem isSpectrallyViableBranch4_def (sigma alpha : ℝ) (p : Fin 5) :
    IsSpectrallyViableBranch4 sigma alpha p ↔
      (p = 1 ∧ 0 < starobinskyPolyDeriv sigma alpha 0 ∧ 0 < scalaronMassSq sigma alpha) ∨
        (p = 3 ∧ 0 < starobinskyPolyDeriv (-sigma) alpha 0 ∧
          0 < scalaronMassSq (-sigma) alpha) := by rfl

/-- Spectral viability implies causal viability (`p = 1 ∨ p = 3`). -/
theorem isSpectrallyViableBranch4_imp_isCausallyViableBranch4 {sigma alpha : ℝ} {p : Fin 5}
    (h : IsSpectrallyViableBranch4 sigma alpha p) : IsCausallyViableBranch4 p := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

/-- For `0 < sigma, 0 < alpha`, only `p = 1` (`(1, 3)`) is spectrally viable among the
causally viable branches. -/
@[simp] theorem isSpectrallyViableBranch4_iff {sigma alpha : ℝ} (hσ : 0 < sigma)
    (hα : 0 < alpha) (p : Fin 5) : IsSpectrallyViableBranch4 sigma alpha p ↔ p = 1 := by
  have hdic := branchwise_spectral_dichotomy hσ hα
  refine ⟨fun h ↦ ?_, fun hp ↦ Or.inl ⟨hp, hdic.1.1, hdic.1.2⟩⟩
  rcases h with ⟨rfl, _⟩ | ⟨rfl, hderiv, _⟩
  · rfl
  · linarith [hdic.2.1]

/-- Combined causal and spectral viability of 4D signature branch `p : Fin 5`. -/
def IsViableBranch4 (sigma alpha : ℝ) (p : Fin 5) : Prop :=
  IsCausallyViableBranch4 p ∧ IsSpectrallyViableBranch4 sigma alpha p

/-- Unfolding formula for `IsViableBranch4`. -/
theorem isViableBranch4_def (sigma alpha : ℝ) (p : Fin 5) : IsViableBranch4 sigma alpha p ↔
    IsCausallyViableBranch4 p ∧ IsSpectrallyViableBranch4 sigma alpha p := by rfl

/-- **Unique selection of `(1, 3)` (`p = 1`)** for `0 < sigma, 0 < alpha`. -/
@[simp] theorem isViableBranch4_iff {sigma alpha : ℝ} (hσ : 0 < sigma) (hα : 0 < alpha)
    (p : Fin 5) : IsViableBranch4 sigma alpha p ↔ p = 1 := by
  rw [isViableBranch4_def, isSpectrallyViableBranch4_iff hσ hα]
  exact ⟨fun h ↦ h.2, fun hp ↦ ⟨by simp [hp], hp⟩⟩

/-- Spectral rescaling obstruction and tachyonic Minkowski mode on `(3, 1)` (`p = 3`). -/
theorem opposite_branch_spectral_obstruction {sigma alpha : ℝ} (hσ : 0 < sigma) (hα : 0 < alpha) :
    ¬ IsSpectrallyViableBranch4 sigma alpha 3 ∧
      (¬ ∃ c : ℝ, c ≠ 0 ∧ 0 < c * (-sigma) ∧ 0 < scalaronMassSq (-c * sigma) (c * alpha)) ∧
      (∃ ψ : EuclideanSpace ℝ (Fin 4) → ℝ, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ ψ ∧
        (∀ x, minkowskiMetric4.dalembertian ψ x = scalaronMassSq (-sigma) alpha * ψ x) ∧
        Tendsto (fun t : ℝ ↦ ψ (t • EuclideanSpace.basisFun (Fin 4) ℝ 0)) atTop atTop ∧
        (∀ B : ℝ, ∃ x, B < ψ x)) :=
  ⟨(isSpectrallyViableBranch4_iff hσ hα 3).not.mpr (by decide),
    not_exists_rescaling_viable hσ hα, exists_tachyonic_scalaron_mode_opposite_branch hσ hα⟩

section ManifoldViability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Causal and spectral viability of a smooth nondegenerate metric `g` on `M`. -/
def IsCausallySpectrallyViableMetric (sigma alpha : ℝ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ x : M, ∃ p : Fin 5, g.signature x = (4 - p.val, p.val) ∧ IsViableBranch4 sigma alpha p

/-- Unfolding formula for `IsCausallySpectrallyViableMetric`. -/
theorem isCausallySpectrallyViableMetric_def (sigma alpha : ℝ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsCausallySpectrallyViableMetric sigma alpha g ↔
      ∀ x : M, ∃ p : Fin 5, g.signature x = (4 - p.val, p.val) ∧
        IsViableBranch4 sigma alpha p := by rfl

/-- **Manifold-level equivalence**: for `0 < sigma, 0 < alpha`, `g` is causally and spectrally
viable iff `g` is a 4D Lorentzian metric of signature `(3, 1)` (`IsLorentzianMetric 3 g`). -/
@[simp] theorem isCausallySpectrallyViableMetric_iff {sigma alpha : ℝ} (hσ : 0 < sigma)
    (hα : 0 < alpha) (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsCausallySpectrallyViableMetric sigma alpha g ↔ IsLorentzianMetric 3 g := by
  rw [isCausallySpectrallyViableMetric_def, isLorentzianMetric_iff]
  exact ⟨fun hg x ↦ by obtain ⟨p, hs, hp⟩ := hg x; obtain rfl :=
      (isViableBranch4_iff hσ hα p).mp hp; simpa using hs,
    fun hg x ↦ ⟨1, by simpa using hg x, by simp [hσ, hα]⟩⟩

/-- A nonempty manifold carrying a viable metric has dimension `4` and hyperbolic symbol. -/
theorem isCausallySpectrallyViableMetric_hyperbolic_and_dim [Nonempty M] {sigma alpha : ℝ}
    (hσ : 0 < sigma) (hα : 0 < alpha) {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsCausallySpectrallyViableMetric sigma alpha g) :
    Module.finrank ℝ E = 4 ∧ ∀ (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I x)),
      IsHyperbolicSymbol (metricMatrixAt g x b) := by
  have hlor := (isLorentzianMetric_iff 3 g).1 ((isCausallySpectrallyViableMetric_iff hσ hα g).1 hg)
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hdim : Module.finrank ℝ E = 4 := by
    have h := signature_fst_add_snd g x₀; rw [hlor x₀] at h; omega
  exact ⟨hdim, fun x b ↦ (five_branch_pde_classification_at hdim g x b).2.2.1.mp (Or.inl (hlor x))⟩

/-- On any nonempty manifold, `negNondegenerateMetric g` fails viability whenever `g` is
viable. -/
theorem not_isCausallySpectrallyViableMetric_negNondegenerateMetric [Nonempty M]
    {sigma alpha : ℝ} (hσ : 0 < sigma) (hα : 0 < alpha)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsCausallySpectrallyViableMetric sigma alpha g) :
    ¬ IsCausallySpectrallyViableMetric sigma alpha (negNondegenerateMetric g) := by
  rw [isCausallySpectrallyViableMetric_iff hσ hα] at hg ⊢
  intro hneg
  obtain ⟨x⟩ := ‹Nonempty M›
  have hx := (negNondegenerateMetric_isLorentzianMetric_swap g).1 hg x
  rw [(isLorentzianMetric_iff 3 (negNondegenerateMetric g)).1 hneg x] at hx
  cases hx

/-- On a preconnected manifold, single-point causal–spectral viability propagates globally. -/
theorem isCausallySpectrallyViableMetric_of_point [FiniteDimensional ℝ E] [PreconnectedSpace M]
    {sigma alpha : ℝ} (hσ : 0 < sigma) (hα : 0 < alpha)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {x₀ : M}
    (hx₀ : ∃ p : Fin 5, g.signature x₀ = (4 - p.val, p.val) ∧ IsViableBranch4 sigma alpha p) :
    IsCausallySpectrallyViableMetric sigma alpha g := by
  obtain ⟨p, hsig, hp⟩ := hx₀; obtain rfl := (isViableBranch4_iff hσ hα p).mp hp
  rw [isCausallySpectrallyViableMetric_iff hσ hα]
  exact isLorentzianMetric_of_signature_eq (by simpa using hsig)

/-- Single-point characterization on a preconnected manifold when `0 < sigma, 0 < alpha`. -/
theorem isCausallySpectrallyViableMetric_iff_at [FiniteDimensional ℝ E] [PreconnectedSpace M]
    {sigma alpha : ℝ} (hσ : 0 < sigma) (hα : 0 < alpha)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M) :
    IsCausallySpectrallyViableMetric sigma alpha g ↔ g.signature x₀ = (3, 1) :=
  ⟨fun hg ↦ (isLorentzianMetric_iff 3 g).1 ((isCausallySpectrallyViableMetric_iff hσ hα g).1 hg) x₀,
   fun hx₀ ↦ isCausallySpectrallyViableMetric_of_point hσ hα
     ⟨1, by simpa using hx₀, by simp [hσ, hα]⟩⟩

end ManifoldViability
end SpectralAndCombinedViability

/-! ### 3. Concrete 4D Smooth Nondegenerate Metric Witnesses -/
section FourDimMetricWitnesses

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "R4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
local notation "e4" => EuclideanSpace.basisFun (Fin 4) ℝ

/-- For `0 < sigma, 0 < alpha`, `curvedMetric4` is causally and spectrally viable. -/
theorem isCausallySpectrallyViableMetric_curvedMetric4 {sigma alpha : ℝ} (hσ : 0 < sigma)
    (hα : 0 < alpha) : IsCausallySpectrallyViableMetric sigma alpha curvedMetric4 :=
  (isCausallySpectrallyViableMetric_iff hσ hα curvedMetric4).2 isLorentzianMetric_curvedMetric4

/-- `negNondegenerateMetric curvedMetric4` has `(1, 3)` hyperbolic symbol everywhere, `R(0) = -2`,
distinct Starobinsky Lagrangian at `0`, and fails combined viability for `0 < sigma, 0 < alpha`.
-/
theorem negNondegenerateMetric_curvedMetric4_witness {sigma alpha : ℝ}
    (hσ : 0 < sigma) (hα : 0 < alpha) :
    (∀ x : E4, (negNondegenerateMetric curvedMetric4).signature x = (1, 3)) ∧
      (∀ (x : E4) (b : Module.Basis (Fin 4) ℝ (TangentSpace R4 x)),
        IsHyperbolicSymbol (metricMatrixAt (negNondegenerateMetric curvedMetric4) x b)) ∧
      (negNondegenerateMetric curvedMetric4).scalarCurvature
          (negNondegenerateMetric curvedMetric4).leviCivitaConnection 0 = -2 ∧
      starobinskyLagrangian sigma alpha (negNondegenerateMetric curvedMetric4) 0 =
        -2 * sigma + 4 * alpha ∧
      starobinskyLagrangian sigma alpha (negNondegenerateMetric curvedMetric4) 0 ≠
        starobinskyLagrangian sigma alpha curvedMetric4 0 ∧
      ¬ IsCausallySpectrallyViableMetric sigma alpha (negNondegenerateMetric curvedMetric4) :=
  ⟨negNondegenerateMetric_curvedMetric4_signature,
    fun x b ↦ (five_branch_pde_classification_at
      finrank_euclideanSpace_fin (negNondegenerateMetric curvedMetric4) x b).2.2.1.mp
      (Or.inr (negNondegenerateMetric_curvedMetric4_signature x)),
    by rw [negNondegenerateMetric_scalarCurvature_leviCivita, curvedMetric4_scalarCurvature_zero],
    by rw [starobinskyLagrangian_negNondegenerateMetric, starobinskyLagrangian_apply,
      starobinskyPoly_apply, curvedMetric4_scalarCurvature_zero]; ring,
    starobinskyLagrangian_negNondegenerateMetric_curvedMetric4_ne hσ.ne',
    not_isCausallySpectrallyViableMetric_negNondegenerateMetric hσ hα
      (isCausallySpectrallyViableMetric_curvedMetric4 hσ hα)⟩

/-- For `0 < sigma, 0 < alpha`, `minkowskiMetric4` is causally and spectrally viable. -/
theorem isCausallySpectrallyViableMetric_minkowskiMetric4 {sigma alpha : ℝ} (hσ : 0 < sigma)
    (hα : 0 < alpha) : IsCausallySpectrallyViableMetric sigma alpha minkowskiMetric4 :=
  (isCausallySpectrallyViableMetric_iff hσ hα minkowskiMetric4).2
    isLorentzianMetric_minkowskiMetric4

/-- `negNondegenerateMetric minkowskiMetric4` has signature `(1, 3)` yet fails causal–spectral
viability. -/
theorem not_isCausallySpectrallyViableMetric_negNondegenerateMetric_minkowskiMetric4
    {sigma alpha : ℝ} (hσ : 0 < sigma) (hα : 0 < alpha) :
    (∀ x : E4, (negNondegenerateMetric minkowskiMetric4).signature x = (1, 3)) ∧
      ¬ IsCausallySpectrallyViableMetric sigma alpha (negNondegenerateMetric minkowskiMetric4) :=
  ⟨negNondegenerateMetric_minkowskiMetric4_signature,
    not_isCausallySpectrallyViableMetric_negNondegenerateMetric hσ hα
      (isCausallySpectrallyViableMetric_minkowskiMetric4 hσ hα)⟩

/-- Continuous bilinear form on `E4` representing `signatureRep 4 p.val` for `p : Fin 5`. -/
def signatureRepBilin4CLM (p : Fin 5) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  ∑ i : Fin 4, (if i.val < p.val then (-1 : ℝ) else 1) •
    (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj i)

/-- Unfolding formula for `signatureRepBilin4CLM`. -/
theorem signatureRepBilin4CLM_def (p : Fin 5) : signatureRepBilin4CLM p = ∑ i : Fin 4,
    (if i.val < p.val then (-1 : ℝ) else 1) •
      (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj i) := by rfl

/-- Coordinate evaluation of `signatureRepBilin4CLM`. -/
@[simp] theorem signatureRepBilin4CLM_apply (p : Fin 5) (u v : E4) :
    signatureRepBilin4CLM p u v =
      ∑ i : Fin 4, (if i.val < p.val then -(u i * v i) else u i * v i) := by
  rw [signatureRepBilin4CLM_def]; simp only [sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, PiLp.proj_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

/-- Symmetry of `signatureRepBilin4CLM p`. -/
theorem signatureRepBilin4CLM_isSymm (p : Fin 5) :
    (signatureRepBilin4CLM p).toBilinForm.IsSymm := ⟨fun u v ↦ by
  simp only [ContinuousLinearMap.toBilinForm_apply, signatureRepBilin4CLM_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring⟩

/-- Nondegeneracy of `signatureRepBilin4CLM p`. -/
theorem signatureRepBilin4CLM_nondegenerate (p : Fin 5) :
    (signatureRepBilin4CLM p).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : E4, (∀ v, (signatureRepBilin4CLM p).toBilinForm u v = 0) → u = 0 := by
    intro u hu; ext i; have hi : signatureRepBilin4CLM p u (e4 i) = 0 := hu _
    rw [signatureRepBilin4CLM_apply, Finset.sum_eq_single i] at hi
    · simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, ↓reduceIte, mul_one,
        PiLp.zero_apply] at hi ⊢; split_ifs at hi <;> linarith
    · exact fun j _ hj ↦ by simp [EuclideanSpace.basisFun_apply, hj.symm]
    · exact fun hm ↦ absurd (Finset.mem_univ i) hm
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ (signatureRepBilin4CLM_isSymm p).eq v u ▸ hv u⟩

/-- Smooth nondegenerate constant 4D metric on `E4` realizing signature branch `p : Fin 5`. -/
def signatureRepMetric4 (p : Fin 5) : ContMDiffNondegenerateMetric (I := R4) (M := E4) :=
  constNondegenerateMetric (signatureRepBilin4CLM p)
    (signatureRepBilin4CLM_isSymm p) (signatureRepBilin4CLM_nondegenerate p)

/-- Unfolding formula for `signatureRepMetric4`. -/
theorem signatureRepMetric4_def (p : Fin 5) : signatureRepMetric4 p =
    constNondegenerateMetric (signatureRepBilin4CLM p)
      (signatureRepBilin4CLM_isSymm p) (signatureRepBilin4CLM_nondegenerate p) := by rfl

/-- Pointwise evaluation of `signatureRepMetric4`. -/
@[simp] theorem signatureRepMetric4_apply (p : Fin 5) (x : E4) (u v : TangentSpace R4 x) :
    signatureRepMetric4 p x u v = signatureRepBilin4CLM p
      (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v) := by rfl

/-- Exact signature of `signatureRepMetric4 p` at every point `x : E4`: `(4 - p.val, p.val)`. -/
theorem signatureRepMetric4_signature (p : Fin 5) (x : E4) :
    (signatureRepMetric4 p).signature x = (4 - p.val, p.val) := by
  let φ : E4 ≃ₗ[ℝ] (Fin 4 → ℝ) := (EuclideanSpace.equiv (Fin 4) ℝ).toLinearEquiv
  let e : ((signatureRepMetric4 p x).toBilinForm.toQuadraticMap).IsometryEquiv
      (signatureRep 4 p.val).toQuadraticForm' :=
    { toLinearEquiv := (NormedSpace.fromTangentSpace x).toLinearEquiv.trans φ
      map_app' := fun v ↦ by
        let w : E4 := NormedSpace.fromTangentSpace x v
        change (signatureRep 4 p.val).toQuadraticForm' (φ w) = signatureRepMetric4 p x v v
        rw [Matrix.toQuadraticForm'_apply, ← principalSymbol_apply, principalSymbol_signatureRep,
          signatureRepMetric4_apply, signatureRepBilin4CLM_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change (if i.val < p.val then -(w i ^ 2) else w i ^ 2) = _; split_ifs <;> ring }
  have hsig := sigNeg_signatureRep_eq (Nat.le_of_lt_succ p.isLt)
  exact Prod.ext (by rw [ContMDiffNondegenerateMetric.signature_fst,
    QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, hsig.2]) (by rw [
    ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, hsig.1])

/-- For `0 < sigma, 0 < alpha`, `signatureRepMetric4 p` is viable iff `p = 1`. -/
theorem isCausallySpectrallyViableMetric_signatureRepMetric4_iff
    {sigma alpha : ℝ} (hσ : 0 < sigma) (hα : 0 < alpha) (p : Fin 5) :
    IsCausallySpectrallyViableMetric sigma alpha (signatureRepMetric4 p) ↔ p = 1 := by
  rw [isCausallySpectrallyViableMetric_iff hσ hα, isLorentzianMetric_iff]
  exact ⟨fun h ↦ Fin.ext (Prod.mk.inj (by simpa [signatureRepMetric4_signature] using h 0)).2,
    fun hp x ↦ hp ▸ signatureRepMetric4_signature 1 x⟩

/-- Five-branch manifold classification for `signatureRepMetric4 p`. -/
theorem signatureRepMetric4_branch_characterization
    {sigma alpha : ℝ} (hσ : 0 < sigma) (hα : 0 < alpha) (x : E4)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace R4 x)) :
    (∀ p : Fin 5, (p = 0 ∨ p = 4) →
      IsEllipticSymbol (metricMatrixAt (signatureRepMetric4 p) x b) ∧
        ¬ IsCausallyViableBranch4 p ∧
        ¬ IsCausallySpectrallyViableMetric sigma alpha (signatureRepMetric4 p)) ∧
    (IsUltrahyperbolicSymbol (metricMatrixAt (signatureRepMetric4 2) x b) ∧
      ¬ IsCausallyViableBranch4 2 ∧
      ¬ IsCausallySpectrallyViableMetric sigma alpha (signatureRepMetric4 2)) ∧
    (IsHyperbolicSymbol (metricMatrixAt (signatureRepMetric4 3) x b) ∧
      IsCausallyViableBranch4 3 ∧ ¬ IsSpectrallyViableBranch4 sigma alpha 3 ∧
      ¬ IsCausallySpectrallyViableMetric sigma alpha (signatureRepMetric4 3)) ∧
    (IsHyperbolicSymbol (metricMatrixAt (signatureRepMetric4 1) x b) ∧
      IsCausallyViableBranch4 1 ∧ IsSpectrallyViableBranch4 sigma alpha 1 ∧
      IsCausallySpectrallyViableMetric sigma alpha (signatureRepMetric4 1)) := by
  have hcls (p : Fin 5) :=
    five_branch_pde_classification_at finrank_euclideanSpace_fin (signatureRepMetric4 p) x b
  have hnv (p : Fin 5) (hp : p ≠ 1) :=
    (isCausallySpectrallyViableMetric_signatureRepMetric4_iff hσ hα p).not.mpr hp
  refine ⟨fun p hp ↦ hp.elim
      (fun h ↦ h ▸ ⟨(hcls 0).2.1.mp (Or.inl (signatureRepMetric4_signature 0 x)),
        by simp, hnv 0 (by decide)⟩)
      (fun h ↦ h ▸ ⟨(hcls 4).2.1.mp (Or.inr (signatureRepMetric4_signature 4 x)),
        by simp, hnv 4 (by decide)⟩),
    ⟨(hcls 2).2.2.2.mp (signatureRepMetric4_signature 2 x), by simp, hnv 2 (by decide)⟩,
    ⟨(hcls 3).2.2.1.mp (Or.inr (signatureRepMetric4_signature 3 x)), by simp,
      (isSpectrallyViableBranch4_iff hσ hα 3).not.mpr (by decide), hnv 3 (by decide)⟩,
    ⟨(hcls 1).2.2.1.mp (Or.inl (signatureRepMetric4_signature 1 x)), by simp, by simp [hσ, hα],
      (isCausallySpectrallyViableMetric_signatureRepMetric4_iff hσ hα 1).mpr rfl⟩⟩

end FourDimMetricWitnesses

/-! ### 4. Anthropic Conditioning (Section 3.1, Equations `(25)`–`(26)`) -/
section AnthropicConditioning

/-- Event `B_p` corresponding to signature branch `p : Fin 5`. -/
def branchEvent {Ω : Type*} (branch : Ω → Fin 5) (p : Fin 5) : Set Ω := branch ⁻¹' {p}

/-- Unfolding formula for `branchEvent`. -/
theorem branchEvent_def {Ω : Type*} (branch : Ω → Fin 5) :
    branchEvent branch = fun p : Fin 5 ↦ branch ⁻¹' {p} := by rfl

/-- Membership characterization for `branchEvent`. -/
@[simp] theorem mem_branchEvent {Ω : Type*} (branch : Ω → Fin 5) (p : Fin 5) (x : Ω) :
    x ∈ branchEvent branch p ↔ branch x = p := by rfl

private lemma measurableSet_branchEvent {Ω : Type*} [MeasurableSpace Ω] {branch : Ω → Fin 5}
    (hbranch : Measurable branch) (p : Fin 5) : MeasurableSet (branchEvent branch p) :=
  hbranch (.singleton p)
private lemma pairwise_disjoint_branchEvent {Ω : Type*} (branch : Ω → Fin 5) :
    Pairwise (Function.onFun Disjoint (branchEvent branch)) := fun _ _ hpq ↦
  Set.disjoint_left.2 fun _ hp hq ↦ hpq (hp.symm.trans hq)
private lemma iUnion_branchEvent {Ω : Type*} (branch : Ω → Fin 5) :
    (⋃ p : Fin 5, branchEvent branch p) = Set.univ := by ext x; simp [mem_branchEvent]

section BayesAndFilter
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- **Bayes formula (Eq. `(25)`)** for conditioning on observer existence `obs`. -/
theorem anthropic_bayes_formula {branch : Ω → Fin 5} (hbranch : Measurable branch)
    {obs : Set Ω} (hobs : MeasurableSet obs) (p : Fin 5) :
    P[branchEvent branch p | obs] =
      (P obs)⁻¹ * P[obs | branchEvent branch p] * P (branchEvent branch p) :=
  cond_eq_inv_mul_cond_mul hobs (measurableSet_branchEvent hbranch p) P

/-- **Proportionality form of Eq. `(25)`**: pairwise likelihood–prior proportionality. -/
theorem anthropic_bayes_proportional {branch : Ω → Fin 5} (hbranch : Measurable branch)
    {obs : Set Ω} (hobs : MeasurableSet obs) (p₁ p₂ : Fin 5) :
    P[branchEvent branch p₁ | obs] *
        (P[obs | branchEvent branch p₂] * P (branchEvent branch p₂)) =
      P[branchEvent branch p₂ | obs] *
        (P[obs | branchEvent branch p₁] * P (branchEvent branch p₁)) := by
  rw [cond_apply hobs, cond_apply hobs, cond_mul_eq_inter (measurableSet_branchEvent hbranch p₂),
    cond_mul_eq_inter (measurableSet_branchEvent hbranch p₁),
    Set.inter_comm (branchEvent branch p₂), Set.inter_comm (branchEvent branch p₁)]; ring

/-- **Law of total probability** over the five 4D signature branches. -/
theorem total_probability_branches {branch : Ω → Fin 5} (hbranch : Measurable branch)
    (obs : Set Ω) :
    P obs = ∑ p : Fin 5, P[obs | branchEvent branch p] * P (branchEvent branch p) := by
  have hsum := congrArg (fun μ : Measure Ω ↦ μ obs) (sum_meas_smul_cond_fiber hbranch P)
  simpa only [sum_apply, smul_apply, smul_eq_mul, mul_comm, branchEvent_def] using hsum.symm

/-- **Unique anthropic selection (Eq. `(26)`)**: vanishing conditional observer weight on all
non-viable branches selects `p = 1` with probability `1`. -/
theorem anthropic_unique_selection_of_filter
    {sigma alpha : ℝ} (hσ : 0 < sigma) (hα : 0 < alpha)
    {branch : Ω → Fin 5} (hbranch : Measurable branch) {obs : Set Ω} (hobs : MeasurableSet obs)
    (hprior1 : P (branchEvent branch 1) ≠ 0) (hobs1 : P[obs | branchEvent branch 1] ≠ 0)
    (hfilter : ∀ p : Fin 5, ¬ IsViableBranch4 sigma alpha p →
      P (branchEvent branch p) ≠ 0 → P[obs | branchEvent branch p] = 0) :
    P[branchEvent branch 1 | obs] = 1 ∧
      ∀ p : Fin 5, p ≠ 1 → P[branchEvent branch p | obs] = 0 := by
  have hterm (p : Fin 5) (hp : p ≠ 1) :
      P[obs | branchEvent branch p] * P (branchEvent branch p) = 0 := by
    by_cases hp0 : P (branchEvent branch p) = 0
    · simp [hp0]
    · rw [hfilter p ((isViableBranch4_iff hσ hα p).not.mpr hp) hp0, zero_mul]
  have hPobs : P obs = P[obs | branchEvent branch 1] * P (branchEvent branch 1) := by
    rw [total_probability_branches P hbranch obs]
    exact Finset.sum_eq_single 1 (fun p _ hp ↦ hterm p hp) (by simp)
  exact ⟨by rw [anthropic_bayes_formula P hbranch hobs 1, hPobs, mul_assoc,
      ENNReal.inv_mul_cancel (mul_ne_zero hobs1 hprior1) (hPobs ▸ measure_ne_top P obs)],
    fun p hp ↦ by rw [anthropic_bayes_formula P hbranch hobs p, mul_assoc, hterm p hp, mul_zero]⟩

/-- **Anthropic prior independence**: differing nonzero priors with identical vanishing
non-viable observer likelihoods yield identical posteriors. -/
theorem anthropic_prior_independence
    (P₁ P₂ : Measure Ω) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {sigma alpha : ℝ} (hσ : 0 < sigma) (hα : 0 < alpha)
    {branch : Ω → Fin 5} (hbranch : Measurable branch) {obs : Set Ω} (hobs : MeasurableSet obs)
    (hprior₁ : P₁ (branchEvent branch 1) ≠ 0) (hprior₂ : P₂ (branchEvent branch 1) ≠ 0)
    (hobs₁ : P₁[obs | branchEvent branch 1] ≠ 0)
    (hfilter₁ : ∀ p : Fin 5, ¬ IsViableBranch4 sigma alpha p →
      P₁ (branchEvent branch p) ≠ 0 → P₁[obs | branchEvent branch p] = 0)
    (hlike : ∀ p : Fin 5, P₁[obs | branchEvent branch p] = P₂[obs | branchEvent branch p]) :
    ∀ p : Fin 5, P₁[branchEvent branch p | obs] = P₂[branchEvent branch p | obs] := by
  have hsel₁ := anthropic_unique_selection_of_filter P₁ hσ hα hbranch hobs hprior₁ hobs₁ hfilter₁
  have hsel₂ := anthropic_unique_selection_of_filter P₂ hσ hα hbranch hobs hprior₂
    ((hlike 1).symm ▸ hobs₁) fun p hnv _ ↦ by
      rw [← hlike p]; by_cases hp1 : P₁ (branchEvent branch p) = 0
      · simp [cond_eq_zero_of_meas_eq_zero hp1]
      · exact hfilter₁ p hnv hp1
  intro p; by_cases hp : p = 1
  · subst hp; exact hsel₁.1.trans hsel₂.1.symm
  · exact (hsel₁.2 p hp).trans (hsel₂.2 p hp).symm

/-- **Quantitative `≃ 0` stability bound for Eq. `(26)`**: if `0 < P.real obs` and
`(P[|branchEvent branch p]).real obs ≤ ε` for `p ≠ 1`, posterior leakage onto `p ≠ 1` is bounded
linearly by `ε * (1 - P.real (branchEvent branch 1)) / P.real obs ≤ ε / P.real obs`. -/
theorem anthropic_approx_zero_stability {branch : Ω → Fin 5} (hbranch : Measurable branch)
    {obs : Set Ω} (hobs : MeasurableSet obs) (hobs_pos : 0 < P.real obs) {ε : ℝ}
    (hε : ∀ p : Fin 5, p ≠ 1 → (P[|branchEvent branch p]).real obs ≤ ε) :
    1 - (P[|obs]).real (branchEvent branch 1) =
        ∑ p ∈ Finset.univ.erase 1, (P[|obs]).real (branchEvent branch p) ∧
      ∑ p ∈ Finset.univ.erase 1, (P[|obs]).real (branchEvent branch p) ≤
        ε * (1 - P.real (branchEvent branch 1)) / P.real obs ∧
      ∑ p ∈ Finset.univ.erase 1, (P[|obs]).real (branchEvent branch p) ≤ ε / P.real obs ∧
      1 - (P[|obs]).real (branchEvent branch 1) ≤ ε / P.real obs := by
  have : IsProbabilityMeasure (P[|obs]) := cond_isProbabilityMeasure
    ((measureReal_ne_zero_iff (measure_ne_top P obs)).1 hobs_pos.ne')
  have hsum (μ : Measure Ω) [IsProbabilityMeasure μ] : μ.real (branchEvent branch 1) +
      ∑ p ∈ Finset.univ.erase 1, μ.real (branchEvent branch p) = 1 := by
    have huni := measureReal_iUnion_fintype (μ := μ)
      (pairwise_disjoint_branchEvent branch) (measurableSet_branchEvent hbranch)
    rw [iUnion_branchEvent, probReal_univ] at huni
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 1)).trans huni.symm
  have hleak : 1 - (P[|obs]).real (branchEvent branch 1) =
      ∑ p ∈ Finset.univ.erase 1, (P[|obs]).real (branchEvent branch p) := by
    linarith [hsum (P[|obs])]
  have hle (p : Fin 5) (hp : p ∈ Finset.univ.erase 1) :
      (P[|obs]).real (branchEvent branch p) ≤ ε * P.real (branchEvent branch p) / P.real obs := by
    have hr : (P[|obs]).real (branchEvent branch p) =
        (P[|branchEvent branch p]).real obs * P.real (branchEvent branch p) / P.real obs := by
      change (P[branchEvent branch p | obs]).toReal = _
      rw [anthropic_bayes_formula P hbranch hobs p, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_inv]; simp only [← measureReal_def]; ring
    exact hr ▸ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hε p (Finset.mem_erase.mp hp).1) measureReal_nonneg) hobs_pos.le
  have hb1 : ∑ p ∈ Finset.univ.erase 1, (P[|obs]).real (branchEvent branch p) ≤
      ε * (1 - P.real (branchEvent branch 1)) / P.real obs :=
    (Finset.sum_le_sum hle).trans_eq <| by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      rw [show ∑ p ∈ Finset.univ.erase 1, P.real (branchEvent branch p) =
        1 - P.real (branchEvent branch 1) by linarith [hsum P]]
  have hb2 : ε * (1 - P.real (branchEvent branch 1)) / P.real obs ≤ ε / P.real obs :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (measureReal_nonneg.trans (hε 0 (by decide)))
      (by linarith [measureReal_nonneg (μ := P) (s := branchEvent branch 1)])) hobs_pos.le
  exact ⟨hleak, hb1, hb1.trans hb2, hleak ▸ hb1.trans hb2⟩

end BayesAndFilter
end AnthropicConditioning

/-! ### 5. Section 4: Multi-Branch Prior Dependence and Full Non-Vacuity Witnesses -/
section MultiBranchWitnesses

private lemma bool_branch_sum {a b : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∑ x : Bool, ENNReal.ofReal (a * if x then b else 1 - b) = ENNReal.ofReal a := by
  rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add (mul_nonneg ha hb0) (mul_nonneg ha (sub_nonneg.mpr hb1))]
  congr 1; ring

section
variable (π lik : Fin 5 → ℝ) (hπ_nn : ∀ p, 0 ≤ π p) (hπ_sum : ∑ p, π p = 1)
  (hlik_nn : ∀ p, 0 ≤ lik p) (hlik_le : ∀ p, lik p ≤ 1)

/-- Joint probability mass function on `Fin 5 × Bool` with prior `π` and likelihood `lik`. -/
def branchObsPMF : PMF (Fin 5 × Bool) := PMF.ofFintype
  (fun x : Fin 5 × Bool ↦ ENNReal.ofReal (π x.1 * if x.2 then lik x.1 else 1 - lik x.1)) (by
    rw [Fintype.sum_prod_type]
    simp_rw [fun p ↦ bool_branch_sum (hπ_nn p) (hlik_nn p) (hlik_le p),
      ← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hπ_nn p), hπ_sum, ENNReal.ofReal_one])

/-- Evaluation of `branchObsPMF`. -/
@[simp] theorem branchObsPMF_apply (x : Fin 5 × Bool) :
    branchObsPMF π lik hπ_nn hπ_sum hlik_nn hlik_le x =
      ENNReal.ofReal (π x.1 * if x.2 then lik x.1 else 1 - lik x.1) := by rfl

/-- Joint probability measure on `Fin 5 × Bool` generated by `branchObsPMF`. -/
def branchObsMeasure : Measure (Fin 5 × Bool) :=
  (branchObsPMF π lik hπ_nn hπ_sum hlik_nn hlik_le).toMeasure

/-- Unfolding formula for `branchObsMeasure`. -/
theorem branchObsMeasure_def : branchObsMeasure π lik hπ_nn hπ_sum hlik_nn hlik_le =
    (branchObsPMF π lik hπ_nn hπ_sum hlik_nn hlik_le).toMeasure := by rfl

private lemma branchObsMeasure_branchEvent (p : Fin 5) :
    branchObsMeasure π lik hπ_nn hπ_sum hlik_nn hlik_le (branchEvent Prod.fst p) =
      ENNReal.ofReal (π p) := by
  rw [branchObsMeasure_def, PMF.toMeasure_apply_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single p]
  · simp only [mem_branchEvent, indicator_of_mem, branchObsPMF_apply]
    exact bool_branch_sum (hπ_nn p) (hlik_nn p) (hlik_le p)
  · exact fun q _ hq ↦ by simp [mem_branchEvent, hq]
  · exact fun hm ↦ absurd (Finset.mem_univ p) hm
end

private lemma branchObsMeasure_cond_obs {π lik : Fin 5 → ℝ} (hπ_pos : ∀ p, 0 < π p)
    (hπ_sum : ∑ p, π p = 1) (hlik_nn : ∀ p, 0 ≤ lik p) (hlik_le : ∀ p, lik p ≤ 1) (p : Fin 5) :
    cond (branchObsMeasure π lik (fun q ↦ (hπ_pos q).le) hπ_sum hlik_nn hlik_le)
        (branchEvent Prod.fst p) {x : Fin 5 × Bool | x.2 = true} = ENNReal.ofReal (lik p) := by
  have hinter : branchObsMeasure π lik (fun q ↦ (hπ_pos q).le) hπ_sum hlik_nn hlik_le
      (branchEvent Prod.fst p ∩ {x : Fin 5 × Bool | x.2 = true}) =
      ENNReal.ofReal (π p * lik p) := by
    rw [branchObsMeasure_def, PMF.toMeasure_apply_fintype, Fintype.sum_prod_type,
      Finset.sum_eq_single p]
    · rw [Fintype.sum_bool]; simp [mem_branchEvent]
    · exact fun q _ hq ↦ by simp [mem_branchEvent, hq]
    · exact fun hm ↦ absurd (Finset.mem_univ p) hm
  rw [cond_apply (measurableSet_branchEvent measurable_fst p), branchObsMeasure_branchEvent,
    hinter, ENNReal.ofReal_mul (hπ_pos p).le, ← mul_assoc, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr (hπ_pos p)) ENNReal.ofReal_ne_top, one_mul]

private lemma branchObsMeasure_post {π lik : Fin 5 → ℝ} (hπ_pos : ∀ p, 0 < π p)
    (hπ_sum : ∑ p, π p = 1) (hlik_nn : ∀ p, 0 ≤ lik p) (hlik_le : ∀ p, lik p ≤ 1)
    (hsum_pos : 0 < ∑ p, π p * lik p) (p : Fin 5) :
    cond (branchObsMeasure π lik (fun q ↦ (hπ_pos q).le) hπ_sum hlik_nn hlik_le)
        {x : Fin 5 × Bool | x.2 = true} (branchEvent Prod.fst p) =
      ENNReal.ofReal (π p * lik p / ∑ q, π q * lik q) := by
  let P := branchObsMeasure π lik (fun q ↦ (hπ_pos q).le) hπ_sum hlik_nn hlik_le
  have : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  have hobs : MeasurableSet {x : Fin 5 × Bool | x.2 = true} := measurable_snd (.singleton true)
  have hPobs : P {x : Fin 5 × Bool | x.2 = true} = ENNReal.ofReal (∑ q, π q * lik q) := by
    dsimp only [P]; rw [total_probability_branches _ measurable_fst]
    simp_rw [branchObsMeasure_cond_obs hπ_pos hπ_sum hlik_nn hlik_le,
      branchObsMeasure_branchEvent, ← ENNReal.ofReal_mul (hlik_nn _), mul_comm (lik _),
      ← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ mul_nonneg (hπ_pos q).le (hlik_nn q))]
  rw [anthropic_bayes_formula P measurable_fst hobs p, hPobs]
  dsimp only [P]
  rw [branchObsMeasure_cond_obs hπ_pos hπ_sum hlik_nn hlik_le, branchObsMeasure_branchEvent,
    ← ENNReal.ofReal_inv_of_pos hsum_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hsum_pos.le),
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hlik_nn p))]
  congr 1; ring

private lemma sum_fin5_two_pts {p₁ p₂ : Fin 5} (hp : p₁ ≠ p₂) (f : Fin 5 → ℝ) (c : ℝ)
    (hc : ∀ p, p ≠ p₁ → p ≠ p₂ → f p = c) : ∑ p : Fin 5, f p = f p₁ + f p₂ + 3 * c := by
  have hf (p : Fin 5) : f p = c + (if p = p₁ then f p₁ - c else 0) +
      (if p = p₂ then f p₂ - c else 0) := by
    by_cases h1 : p = p₁; · subst h1; simp [hp]
    by_cases h2 : p = p₂; · subst h2; simp [h1]
    simp [h1, h2, hc p h1 h2]
  rw [Finset.sum_congr rfl fun p _ ↦ hf p]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private lemma twoPt_pair {p₁ p₂ : Fin 5} (hp : p₁ ≠ p₂) {w₁ w₂ : ℝ}
    (hw1 : 0 ≤ w₁) (hw1_le : w₁ ≤ 1) (hw2 : 0 ≤ w₂) (hw2_le : w₂ ≤ 1) :
    let obs : Set (Fin 5 × Bool) := {x | x.2 = true}
    let lik : Fin 5 → ℝ := fun p ↦ if p = p₁ then w₁ else if p = p₂ then w₂ else 0
    ∃ P₁ P₂ : Measure (Fin 5 × Bool), IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      (∀ p, 0 < P₁ (branchEvent Prod.fst p) ∧ 0 < P₂ (branchEvent Prod.fst p)) ∧
      P₁ (branchEvent Prod.fst p₁) ≠ P₂ (branchEvent Prod.fst p₁) ∧
      (∀ p, P₁[obs | branchEvent Prod.fst p] = ENNReal.ofReal (lik p)) ∧
      (∀ p, P₂[obs | branchEvent Prod.fst p] = ENNReal.ofReal (lik p)) ∧
      (0 < w₁ → P₁[branchEvent Prod.fst p₁ | obs] = ENNReal.ofReal (w₁ / (w₁ + w₂)) ∧
        P₂[branchEvent Prod.fst p₁ | obs] = ENNReal.ofReal (w₁ / (w₁ + 3 * w₂))) := by
  intro obs lik
  let π₁ : Fin 5 → ℝ := fun _ ↦ 1 / 5
  let π₂ : Fin 5 → ℝ := fun p ↦ if p = p₁ then 1 / 10 else if p = p₂ then 3 / 10 else 1 / 5
  have h1p : ∀ p, 0 < π₁ p := fun _ ↦ by norm_num
  have h2p : ∀ p, 0 < π₂ p := fun p ↦ by dsimp only [π₂]; split_ifs <;> norm_num
  have h1s : ∑ p, π₁ p = 1 := by simp [π₁]
  have h2s : ∑ p, π₂ p = 1 := by
    rw [sum_fin5_two_pts hp π₂ (1 / 5) fun p h1 h2 ↦ by simp [π₂, h1, h2]]
    simp [π₂, hp.symm]; norm_num
  have hnn : ∀ p, 0 ≤ lik p := fun p ↦ by
    dsimp only [lik]; split_ifs <;> first | exact hw1 | exact hw2 | rfl
  have hle : ∀ p, lik p ≤ 1 := fun p ↦ by
    dsimp only [lik]; split_ifs <;> first | exact hw1_le | exact hw2_le | norm_num
  let P₁ := branchObsMeasure π₁ lik (fun p ↦ (h1p p).le) h1s hnn hle
  let P₂ := branchObsMeasure π₂ lik (fun p ↦ (h2p p).le) h2s hnn hle
  refine ⟨P₁, P₂, PMF.toMeasure.isProbabilityMeasure _, PMF.toMeasure.isProbabilityMeasure _,
    fun p ↦ by rw [branchObsMeasure_branchEvent, branchObsMeasure_branchEvent]; exact
      ⟨ENNReal.ofReal_pos.mpr (h1p p), ENNReal.ofReal_pos.mpr (h2p p)⟩,
    fun h ↦ by
      rw [branchObsMeasure_branchEvent, branchObsMeasure_branchEvent] at h
      have hv := congrArg ENNReal.toReal h; simp [π₁, π₂] at hv,
    branchObsMeasure_cond_obs h1p h1s hnn hle, branchObsMeasure_cond_obs h2p h2s hnn hle,
    fun hw1_pos ↦ ?_⟩
  have hs1 : ∑ p, π₁ p * lik p = (w₁ + w₂) / 5 := by
    rw [sum_fin5_two_pts hp _ 0 fun p h1 h2 ↦ by simp [lik, h1, h2]]; simp [π₁, lik, hp.symm]; ring
  have hs2 : ∑ p, π₂ p * lik p = (w₁ + 3 * w₂) / 10 := by
    rw [sum_fin5_two_pts hp _ 0 fun p h1 h2 ↦ by simp [lik, h1, h2]]; simp [π₂, lik, hp.symm]; ring
  have hp1 := branchObsMeasure_post h1p h1s hnn hle (hs1 ▸ by positivity) p₁
  have hp2 := branchObsMeasure_post h2p h2s hnn hle (hs2 ▸ by positivity) p₁
  rw [hs1] at hp1; rw [hs2] at hp2
  refine ⟨hp1.trans (congrArg ENNReal.ofReal ?_), hp2.trans (congrArg ENNReal.ofReal ?_)⟩
  · simp [π₁, lik]; field_simp
  · simp [π₂, lik]; field_simp

/-- **Section 4 multi-branch prior dependence**: whenever two distinct branches `p₁ ≠ p₂` both
retain positive conditional observer likelihood (`0 < w₁, w₂ ≤ 1`), there exist probability
measures `P₁, P₂` on `Fin 5 × Bool` with identical observer likelihoods, differing priors, and
strictly different posteriors `P₁[B_{p₁} | obs] ≠ P₂[B_{p₁} | obs]`. -/
theorem anthropic_multi_branch_prior_dependence {p₁ p₂ : Fin 5} (hp : p₁ ≠ p₂)
    {w₁ w₂ : ℝ} (hw₁_pos : 0 < w₁) (hw₁_le : w₁ ≤ 1) (hw₂_pos : 0 < w₂) (hw₂_le : w₂ ≤ 1) :
    let obs : Set (Fin 5 × Bool) := {x | x.2 = true}
    ∃ P₁ P₂ : Measure (Fin 5 × Bool),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      (∀ p : Fin 5, P₁[obs | branchEvent Prod.fst p] = P₂[obs | branchEvent Prod.fst p]) ∧
      P₁[obs | branchEvent Prod.fst p₁] = ENNReal.ofReal w₁ ∧
      P₁[obs | branchEvent Prod.fst p₂] = ENNReal.ofReal w₂ ∧
      P₁ (branchEvent Prod.fst p₁) ≠ P₂ (branchEvent Prod.fst p₁) ∧
      P₁[branchEvent Prod.fst p₁ | obs] ≠ P₂[branchEvent Prod.fst p₁ | obs] := by
  obtain ⟨P₁, P₂, hp1, hp2, hpos, hne, hl1, hl2, hpost⟩ :=
    twoPt_pair hp hw₁_pos.le hw₁_le hw₂_pos.le hw₂_le
  obtain ⟨hpost1, hpost2⟩ := hpost hw₁_pos
  refine ⟨P₁, P₂, hp1, hp2, fun p ↦ (hl1 p).trans (hl2 p).symm, by simp [hl1],
    by simp [hl1, hp.symm], hne, fun heq ↦ ?_⟩
  rw [hpost1, hpost2] at heq; have hv := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hv
  have hlt := div_lt_div_of_pos_left hw₁_pos (by positivity) (by linarith : w₁ + w₂ < w₁ + 3 * w₂)
  linarith

/-- **Non-vacuity witness for `anthropic_unique_selection_of_filter` and
`anthropic_prior_independence`**: `P₁, P₂` on `Fin 5 × Bool` assign strictly positive prior to all
5 branches with differing priors on `p = 1`, identical observer likelihood `w ∈ (0, 1]` on `p = 1`
and `0` on `p ≠ 1`, and select `p = 1` with conditional probability `1`. -/
theorem anthropic_filter_nonvacuous_witness
    {sigma alpha w : ℝ} (hσ : 0 < sigma) (hα : 0 < alpha) (hw_pos : 0 < w) (hw_le : w ≤ 1) :
    let obs : Set (Fin 5 × Bool) := {x | x.2 = true}
    ∃ P₁ P₂ : Measure (Fin 5 × Bool),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      (∀ p : Fin 5, 0 < P₁ (branchEvent Prod.fst p) ∧ 0 < P₂ (branchEvent Prod.fst p)) ∧
      P₁ (branchEvent Prod.fst 1) ≠ P₂ (branchEvent Prod.fst 1) ∧
      (∀ p : Fin 5, P₁[obs | branchEvent Prod.fst p] = P₂[obs | branchEvent Prod.fst p]) ∧
      P₁[obs | branchEvent Prod.fst 1] = ENNReal.ofReal w ∧
      P₁[obs | branchEvent Prod.fst 1] ≠ 0 ∧
      (∀ p : Fin 5, ¬ IsViableBranch4 sigma alpha p →
        P₁ (branchEvent Prod.fst p) ≠ 0 → P₁[obs | branchEvent Prod.fst p] = 0) ∧
      (P₁[branchEvent Prod.fst 1 | obs] = 1 ∧
        ∀ p : Fin 5, p ≠ 1 → P₁[branchEvent Prod.fst p | obs] = 0) ∧
      (P₂[branchEvent Prod.fst 1 | obs] = 1 ∧
        ∀ p : Fin 5, p ≠ 1 → P₂[branchEvent Prod.fst p | obs] = 0) := by
  intro obs
  obtain ⟨P₁, P₂, hp1, hp2, hpos, hne, hl1, hl2, _⟩ :=
    twoPt_pair (p₁ := 1) (p₂ := 0) (by decide) hw_pos.le hw_le le_rfl zero_le_one
  have hobs₁ : P₁[obs | branchEvent Prod.fst 1] ≠ 0 := by rw [hl1]; simp [hw_pos]
  have hfilt₁ : ∀ p : Fin 5, ¬ IsViableBranch4 sigma alpha p →
      P₁ (branchEvent Prod.fst p) ≠ 0 → P₁[obs | branchEvent Prod.fst p] = 0 := fun p hp _ ↦ by
    rw [isViableBranch4_iff hσ hα] at hp; rw [hl1]; simp [hp]
  have hmeas_obs : MeasurableSet obs := measurable_snd (.singleton true)
  have hsel₁ := anthropic_unique_selection_of_filter P₁ hσ hα measurable_fst hmeas_obs
    (hpos 1).1.ne' hobs₁ hfilt₁
  have hind := anthropic_prior_independence P₁ P₂ hσ hα measurable_fst hmeas_obs
    (hpos 1).1.ne' (hpos 1).2.ne' hobs₁ hfilt₁ fun p ↦ (hl1 p).trans (hl2 p).symm
  exact ⟨P₁, P₂, hp1, hp2, hpos, hne, fun p ↦ (hl1 p).trans (hl2 p).symm,
    by simpa [obs] using hl1 1, hobs₁, hfilt₁, hsel₁,
    ⟨by rw [← hind 1, hsel₁.1], fun p hp ↦ by rw [← hind p, hsel₁.2 p hp]⟩⟩

end MultiBranchWitnesses
end Papers.arxiv_2510_07891
end
