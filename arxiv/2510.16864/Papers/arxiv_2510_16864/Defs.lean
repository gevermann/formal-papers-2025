/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilard Csaba Laszlo, "Solving nonconvex optimization problems via a second order dynamical
system with unbounded damping", arXiv:2510.16864 (v1), https://arxiv.org/abs/2510.16864v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.QuasiFejer
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Preliminaries and Solution Concepts for the Unbounded-Damping Second-Order System

Definitions, API lemmas, and bridges to reusable ODE, smoothness, and variational-analysis
infrastructure for Szilárd Csaba László,
*Solving nonconvex optimization problems via a second order dynamical system with unbounded damping*
(`arXiv:2510.16864`, Section 2 and Definition 3.1).

## Main declarations

* `Papers.arxiv_2510_16864.criticalPoints`: the set `{x | gradient g x = 0}` of critical
  points of `g`.
* `Papers.arxiv_2510_16864.IsLocallyAbsContOn`: local absolute continuity on `[t₀, ∞)`.
* `Papers.arxiv_2510_16864.HasKLPotentialAt`, `Papers.arxiv_2510_16864.IsKLPotential`:
  smooth Kurdyka–Łojasiewicz property (`Definition \ref{KL-property}`) using
  `TauCeti.IsDesingularizingOn`.
* `Papers.arxiv_2510_16864.exists_uniform_kl_of_isCompact`: Bolte–Sabach–Teboulle uniformized KL
  lemma (`Lemma \ref{unif-KL-property}`) proved directly for differentiable potentials and bridged
  to `VariationalAnalysis.IsSubdiffKLFun` for `C¹` potentials (`isKLPotential_of_isSubdiffKLFun`).
* `Papers.arxiv_2510_16864.HasLojasiewiczExponentAt`: Łojasiewicz exponent property
  (`Definition \ref{Lexpo}`).
* `Papers.arxiv_2510_16864.IsStrongGlobalSolution`: strong global solution of the
  unbounded-damping second-order dynamical system (`Definition \ref{str-sol}`) on `[t₀, ∞)`.
* `Papers.arxiv_2510_16864.regEnergy`: the regularized energy
  `H(u, v) = g(u) + (1 / 2) * ‖u - v‖ ^ 2` on `WithLp 2 (H × H)`.

## Source correspondence

* `correctednewsys.tex`:
  - Section 2: `criticalPoints` (`crit(g)`), `IsLocallyAbsContOn` (`Definition \ref{abs-cont}`),
    `IsLocallyAbsContOn.comp_lipschitzWith`, `IsLocallyAbsContOn.ae_norm_deriv_comp_le`
    (`Remark \ref{rem-abs-cont}`), `HasKLPotentialAt` / `IsKLPotential`
    (`Definition \ref{KL-property}`), `exists_uniform_kl_of_isCompact`
    (`Lemma \ref{unif-KL-property}`), `HasLojasiewiczExponentAt` (`Definition \ref{Lexpo}`).
  - Section 3: `IsStrongGlobalSolution` (`Definition \ref{str-sol}`).
  - Sections 4–5: `regEnergy` (`H(x, y) = g(x) + 1/2 ‖x - y‖²`).

## Formalization Notes

None (the domain-interval wording `[0, b]` vs `[t₀, b]` in `Definition \ref{str-sol}` is an
unambiguous typographical slip treated as `[t₀, b]`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_16864

section HilbertDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The set of critical points `{x | gradient g x = 0}` of `g : H → ℝ`. -/
def criticalPoints (g : H → ℝ) : Set H :=
  {x : H | gradient g x = 0}

/-- Defining formula for `Papers.arxiv_2510_16864.criticalPoints`. -/
theorem criticalPoints_def (g : H → ℝ) :
    criticalPoints g = {x : H | gradient g x = 0} := rfl

/-- Membership characterization for `Papers.arxiv_2510_16864.criticalPoints`. -/
@[simp, grind =]
theorem mem_criticalPoints_iff {g : H → ℝ} {x : H} :
    x ∈ criticalPoints g ↔ gradient g x = 0 := Iff.rfl

/-- If `g` has Lipschitz gradient `grad` (`TauCeti.HasLipschitzGrad L g grad`), then
`gradient g x = grad x` for every `x`. -/
theorem gradient_eq_of_hasLipschitzGrad {L : ℝ} {g : H → ℝ} {grad : H → H}
    (hg : TauCeti.HasLipschitzGrad L g grad) (x : H) :
    gradient g x = grad x := by
  rw [gradient, (hg.hasFDerivAt x).fderiv]
  exact (InnerProductSpace.toDual ℝ H).symm_apply_eq.2 (by ext w; simp)

/-- Fermat's rule (local form): every local minimizer of a differentiable function belongs to
`criticalPoints g`. -/
theorem mem_criticalPoints_of_isLocalMin {g : H → ℝ} {x : H}
    (hg : DifferentiableAt ℝ g x) (hmin : IsLocalMin g x) :
    x ∈ criticalPoints g := by
  rw [mem_criticalPoints_iff, gradient, hmin.hasFDerivAt_eq_zero hg.hasFDerivAt, map_zero]

/-- Fermat's rule (global form): every global minimizer of an `L`-smooth function belongs to
`criticalPoints g`. -/
theorem mem_criticalPoints_of_isMinOn {L : ℝ} {g : H → ℝ} {grad : H → H}
    (hg : TauCeti.HasLipschitzGrad L g grad) {x : H} (hmin : IsMinOn g univ x) :
    x ∈ criticalPoints g := by
  rw [mem_criticalPoints_iff, gradient_eq_of_hasLipschitzGrad hg]
  exact hg.grad_eq_zero_of_isMin hmin

end HilbertDefs

section AbsCont

variable {E : Type*} [NormedAddCommGroup E]

/-- A curve `x : ℝ → E` is locally absolutely continuous on `[t₀, ∞)` if it is absolutely
continuous on every compact subinterval `[a, b]` with `t₀ ≤ a ≤ b`. -/
def IsLocallyAbsContOn (t₀ : ℝ) (x : ℝ → E) : Prop :=
  ∀ a b : ℝ, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b

/-- Defining formula for `Papers.arxiv_2510_16864.IsLocallyAbsContOn`. -/
theorem isLocallyAbsContOn_def (t₀ : ℝ) (x : ℝ → E) :
    IsLocallyAbsContOn t₀ x =
      (∀ a b : ℝ, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) := rfl

/-- Characterization of `Papers.arxiv_2510_16864.IsLocallyAbsContOn`. -/
@[simp, grind =]
theorem isLocallyAbsContOn_iff {t₀ : ℝ} {x : ℝ → E} :
    IsLocallyAbsContOn t₀ x ↔
      ∀ a b : ℝ, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b := Iff.rfl

/-- Local absolute continuity restricts to any larger starting time `t₀ ≤ t₁`. -/
theorem IsLocallyAbsContOn.mono_start {t₀ t₁ : ℝ} {x : ℝ → E}
    (hx : IsLocallyAbsContOn t₀ x) (ht : t₀ ≤ t₁) : IsLocallyAbsContOn t₁ x :=
  fun a b ha hab ↦ hx a b (ht.trans ha) hab

/-- Every locally absolutely continuous curve on `[t₀, ∞)` is continuous on `[t₀, ∞)`. -/
theorem IsLocallyAbsContOn.continuousOn {t₀ : ℝ} {x : ℝ → E} (hx : IsLocallyAbsContOn t₀ x) :
    ContinuousOn x (Ici t₀) := by
  intro t ht
  have hac := hx t₀ (t + 1) le_rfl (by linarith [mem_Ici.1 ht])
  have hIcc : ContinuousOn x (Icc t₀ (t + 1)) := by
    simpa [uIcc_of_le (show t₀ ≤ t + 1 by linarith [mem_Ici.1 ht])] using hac.continuousOn
  have hmem : Icc t₀ (t + 1) ∈ 𝓝[Ici t₀] t :=
    mem_of_superset (inter_mem_nhdsWithin (Ici t₀) (Iio_mem_nhds (by linarith)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩
  exact (hIcc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- `Remark \ref{rem-abs-cont}`(b): post-composing a locally absolutely continuous curve on
`[t₀, ∞)` with a globally `L`-Lipschitz map produces a locally absolutely continuous curve. -/
theorem IsLocallyAbsContOn.comp_lipschitzWith {F : Type*} [NormedAddCommGroup F]
    {t₀ : ℝ} {x : ℝ → E} {B : E → F} {L : NNReal} (hx : IsLocallyAbsContOn t₀ x)
    (hB : LipschitzWith L B) :
    IsLocallyAbsContOn t₀ (B ∘ x) :=
  fun a b ha hab ↦ hB.comp_absolutelyContinuousOnInterval (hx a b ha hab)

/-- `Remark \ref{rem-abs-cont}`(b): a.e. derivative bound `‖deriv (B ∘ x) t‖ ≤ L * ‖deriv x t‖`
on `[t₀, ∞)` for a globally `L`-Lipschitz map `B`. -/
theorem IsLocallyAbsContOn.ae_norm_deriv_comp_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {t₀ : ℝ} {x : ℝ → E} {B : E → F} {L : NNReal}
    (hx : IsLocallyAbsContOn t₀ x) (hB : LipschitzWith L B) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), ‖deriv (B ∘ x) t‖ ≤ (L : ℝ) * ‖deriv x t‖ := by
  have hinterval : ∀ b : ℝ, t₀ < b →
      ∀ᵐ t ∂volume.restrict (Ioo t₀ b), ‖deriv (B ∘ x) t‖ ≤ (L : ℝ) * ‖deriv x t‖ := by
    intro b hlt
    have hxN : AbsolutelyContinuousOnInterval x t₀ b := hx t₀ b le_rfl hlt.le
    have hBxN : AbsolutelyContinuousOnInterval (B ∘ x) t₀ b :=
      hB.comp_absolutelyContinuousOnInterval hxN
    have hdiff1 := hxN.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    have hdiff2 := hBxN.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hdiff1, hdiff2] with t hdx hdBx ht
    have htI : t ∈ uIcc t₀ b := by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self ht
    have hlim_x : Tendsto (fun s ↦ ‖slope x t s‖) (𝓝[≠] t) (𝓝 ‖deriv x t‖) :=
      (continuous_norm.tendsto _).comp (hasDerivAt_iff_tendsto_slope.1 (hdx htI).hasDerivAt)
    have hlim_Bx : Tendsto (fun s ↦ ‖slope (B ∘ x) t s‖) (𝓝[≠] t) (𝓝 ‖deriv (B ∘ x) t‖) :=
      (continuous_norm.tendsto _).comp (hasDerivAt_iff_tendsto_slope.1 (hdBx htI).hasDerivAt)
    refine le_of_tendsto_of_tendsto hlim_Bx (hlim_x.const_mul (L : ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [slope_def_module, slope_def_module, norm_smul, norm_smul, Function.comp_apply,
      Function.comp_apply]
    have hlip : ‖B (x s) - B (x t)‖ ≤ (L : ℝ) * ‖x s - x t‖ := by
      simpa [dist_eq_norm] using hB.dist_le_mul (x s) (x t)
    calc ‖(s - t)⁻¹‖ * ‖B (x s) - B (x t)‖
        ≤ ‖(s - t)⁻¹‖ * ((L : ℝ) * ‖x s - x t‖) :=
          mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
      _ = (L : ℝ) * (‖(s - t)⁻¹‖ * ‖x s - x t‖) := by ring
  have hae_Ioi : ∀ᵐ t ∂volume.restrict (Ioi t₀), ‖deriv (B ∘ x) t‖ ≤ (L : ℝ) * ‖deriv x t‖ := by
    have hS_eq : (⋃ N : ℕ, Ioo t₀ (t₀ + ((N : ℝ) + 1))) = Ioi t₀ := by
      ext t
      simp only [mem_iUnion, mem_Ioo, mem_Ioi]
      refine ⟨fun ⟨_, h1, _⟩ ↦ h1, fun ht ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (t - t₀)
      exact ⟨N, ht, by linarith⟩
    rw [← hS_eq, ae_restrict_iUnion_iff]
    intro N
    exact hinterval (t₀ + ((N : ℝ) + 1)) (by linarith [show (0 : ℝ) < (N : ℝ) + 1 by positivity])
  rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

end AbsCont

section KurdykaLojasiewicz

section KLDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `Definition \ref{KL-property}`: a differentiable function `f : H → ℝ` satisfies the
Kurdyka–Łojasiewicz property at `xBar` if there exist `η > 0`, a neighborhood `U ∈ 𝓝 xBar`, and
a concave desingularizing function `φ` on `[0, η)` (`TauCeti.IsDesingularizingOn η φ`) such that
`1 ≤ deriv φ (f x - f xBar) * ‖gradient f x‖` for all `x ∈ U` with
`f xBar < f x < f xBar + η`. -/
def HasKLPotentialAt (f : H → ℝ) (xBar : H) : Prop :=
  ∃ η > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ φ : ℝ → ℝ, TauCeti.IsDesingularizingOn η φ ∧
    ∀ x ∈ U, f xBar < f x → f x < f xBar + η → 1 ≤ deriv φ (f x - f xBar) * ‖gradient f x‖

/-- Defining formula for `Papers.arxiv_2510_16864.HasKLPotentialAt`. -/
theorem hasKLPotentialAt_def (f : H → ℝ) (xBar : H) :
    HasKLPotentialAt f xBar =
      (∃ η > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ φ : ℝ → ℝ, TauCeti.IsDesingularizingOn η φ ∧
        ∀ x ∈ U, f xBar < f x → f x < f xBar + η → 1 ≤ deriv φ (f x - f xBar) * ‖gradient f x‖) :=
  rfl

/-- Characterization of `Papers.arxiv_2510_16864.HasKLPotentialAt`. -/
@[simp, grind =]
theorem hasKLPotentialAt_iff {f : H → ℝ} {xBar : H} :
    HasKLPotentialAt f xBar ↔
      ∃ η > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ φ : ℝ → ℝ, TauCeti.IsDesingularizingOn η φ ∧
        ∀ x ∈ U, f xBar < f x → f x < f xBar + η → 1 ≤ deriv φ (f x - f xBar) * ‖gradient f x‖ :=
  Iff.rfl

/-- A function `f : H → ℝ` satisfies the global KL property (`Definition \ref{KL-property}`) if
`HasKLPotentialAt f xBar` holds at every point `xBar : H`. -/
def IsKLPotential (f : H → ℝ) : Prop :=
  ∀ xBar : H, HasKLPotentialAt f xBar

/-- Defining formula for `Papers.arxiv_2510_16864.IsKLPotential`. -/
theorem isKLPotential_def (f : H → ℝ) :
    IsKLPotential f = (∀ xBar : H, HasKLPotentialAt f xBar) := rfl

/-- Characterization of `Papers.arxiv_2510_16864.IsKLPotential`. -/
@[simp, grind =]
theorem isKLPotential_iff {f : H → ℝ} :
    IsKLPotential f ↔ ∀ xBar : H, HasKLPotentialAt f xBar := Iff.rfl

end KLDefs

private lemma continuousOn_finset_sum {ι : Type*} (s : Finset ι) {S : Set ℝ}
    {φ : ι → ℝ → ℝ} (h : ∀ i ∈ s, ContinuousOn (φ i) S) :
    ContinuousOn (fun r ↦ ∑ i ∈ s, φ i r) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun r _ ↦ by simp [Finset.sum_insert ha]

private lemma concaveOn_finset_sum {ι : Type*} (s : Finset ι) {S : Set ℝ}
    (hS : Convex ℝ S) {φ : ι → ℝ → ℝ} (h : ∀ i ∈ s, ConcaveOn ℝ S (φ i)) :
    ConcaveOn ℝ S (fun r ↦ ∑ i ∈ s, φ i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using concaveOn_const (0 : ℝ) hS
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun r _ ↦ by simp [Finset.sum_insert ha]

private lemma isDesingularizingOn_finset_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {η : ℝ} {φ : ι → ℝ → ℝ} (hη : 0 < η)
    (hφ : ∀ i ∈ s, TauCeti.IsDesingularizingOn η (φ i)) :
    TauCeti.IsDesingularizingOn η (fun r ↦ ∑ i ∈ s, φ i r) := by
  refine ⟨hη, Finset.sum_eq_zero fun i hi ↦ (hφ i hi).map_zero,
    continuousOn_finset_sum s fun i hi ↦ (hφ i hi).continuousOn,
    concaveOn_finset_sum s (convex_Ico 0 η) fun i hi ↦ (hφ i hi).concaveOn, fun r hr ↦ ?_⟩
  have hderiv : HasDerivAt (fun t ↦ ∑ i ∈ s, φ i t) (∑ i ∈ s, deriv (φ i) r) r :=
    HasDerivAt.fun_sum fun i hi ↦ ((hφ i hi).differentiableAt hr).hasDerivAt
  exact ⟨hderiv.differentiableAt,
    hderiv.deriv.symm ▸ Finset.sum_pos (fun i hi ↦ (hφ i hi).deriv_pos hr) hs⟩

section KLLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Uniformized Kurdyka–Łojasiewicz property (`Lemma \ref{unif-KL-property}`)**: if `Ω` is a
nonempty compact subset of a real Hilbert space `H` on which `f : H → ℝ` takes the constant value
`c_star` and `HasKLPotentialAt f x` holds at every `x ∈ Ω`, then there exist `ε > 0`, `η > 0`,
and a single concave desingularizing function `φ` on `[0, η)` such that
`1 ≤ deriv φ (f x - c_star) * ‖gradient f x‖` for all `x` with `Metric.infDist x Ω < ε` and
`c_star < f x < c_star + η`. -/
theorem exists_uniform_kl_of_isCompact {f : H → ℝ} {Ω : Set H} {c_star : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hconst : ∀ x ∈ Ω, f x = c_star) (hkl : ∀ x ∈ Ω, HasKLPotentialAt f x) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ φ : ℝ → ℝ, TauCeti.IsDesingularizingOn η φ ∧
      ∀ x : H, Metric.infDist x Ω < ε → c_star < f x → f x < c_star + η →
        1 ≤ deriv φ (f x - c_star) * ‖gradient f x‖ := by
  have hex : ∀ x : Ω, ∃ r η : ℝ, ∃ φ : ℝ → ℝ, 0 < r ∧ TauCeti.IsDesingularizingOn η φ ∧
      ∀ y ∈ Metric.ball x.1 r, c_star < f y → f y < c_star + η →
        1 ≤ deriv φ (f y - c_star) * ‖gradient f y‖ := fun x ↦ by
    obtain ⟨η, _, U, hU, φ, hdes, hineq⟩ := hkl x.1 x.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    rw [hconst x.1 x.2] at hineq
    exact ⟨r, η, φ, hr, hdes, fun y hy ↦ hineq y (hball hy)⟩
  choose r η φ hr_pos hdes hineq using hex
  have hcover : Ω ⊆ ⋃ x : Ω, Metric.ball x.1 (r x / 2) := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩
  obtain ⟨s, hs_cover⟩ := hΩ_comp.elim_finite_subcover
    (fun x : Ω ↦ Metric.ball x.1 (r x / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨w, hw⟩ := hΩ_ne
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.1 (hs_cover hw)
    exact ⟨x, hx⟩
  let ε : ℝ := s.inf' hs_ne fun x ↦ r x / 2
  let η₀ : ℝ := s.inf' hs_ne fun x ↦ η x
  let φ₀ : ℝ → ℝ := fun t ↦ ∑ x ∈ s, φ x t
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ half_pos (hr_pos x)
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ (hdes x).eta_pos
  have hdes₀ : TauCeti.IsDesingularizingOn η₀ φ₀ :=
    isDesingularizingOn_finset_sum hs_ne hη₀_pos fun x hx ↦
      (hdes x).mono hη₀_pos (Finset.inf'_le (f := fun z ↦ η z) hx)
  refine ⟨ε, hε_pos, η₀, hη₀_pos, φ₀, hdes₀, fun y hy hgt hlt ↦ ?_⟩
  obtain ⟨w, hwΩ, hyw⟩ := (Metric.infDist_lt_iff hΩ_ne).1 hy
  obtain ⟨x, hxs, hwx⟩ := mem_iUnion₂.1 (hs_cover hwΩ)
  have hyx : y ∈ Metric.ball x.1 (r x) := by
    rw [Metric.mem_ball] at hwx ⊢
    have hε_le : ε ≤ r x / 2 := Finset.inf'_le (f := fun z ↦ r z / 2) hxs
    have htri : dist y x.1 ≤ dist y w + dist w x.1 := dist_triangle y w x.1
    linarith
  have hη_le : η₀ ≤ η x := Finset.inf'_le (f := fun z ↦ η z) hxs
  have h1 := hineq x y hyx hgt (by linarith)
  set t : ℝ := f y - c_star
  have ht : t ∈ Ioo 0 η₀ := ⟨sub_pos.2 hgt, by linarith⟩
  have hderiv_eq : deriv φ₀ t = ∑ z ∈ s, deriv (φ z) t :=
    (HasDerivAt.fun_sum fun z hz ↦
      (((hdes z).mono hη₀_pos
        (Finset.inf'_le (f := fun u ↦ η u) hz)).differentiableAt ht).hasDerivAt).deriv
  have hderiv_le : deriv (φ x) t ≤ deriv φ₀ t := by
    rw [hderiv_eq]
    exact Finset.single_le_sum (fun z hz ↦
      (((hdes z).mono hη₀_pos (Finset.inf'_le (f := fun u ↦ η u) hz)).deriv_pos ht).le) hxs
  exact h1.trans (mul_le_mul_of_nonneg_right hderiv_le (norm_nonneg (gradient f y)))

/-- Bridge between the subdifferential KL property `VariationalAnalysis.IsSubdiffKLFun` for the
extended-real coercion of a `C¹` function `f : H → ℝ` and
`Papers.arxiv_2510_16864.IsKLPotential f`. -/
theorem isKLPotential_of_isSubdiffKLFun {f : H → ℝ} (hf : ContDiff ℝ 1 f)
    (hkl : VariationalAnalysis.IsSubdiffKLFun fun x ↦ (f x : EReal)) :
    IsKLPotential f := by
  intro xBar
  have hmem : (fderiv ℝ f xBar : H →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (fun x ↦ (f x : EReal)) xBar := by
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hf.contDiffAt,
      mem_singleton_iff]
  obtain ⟨_, _, U, hU, η, φ, hdes, hineq⟩ := hkl xBar ⟨_, hmem⟩
  refine ⟨η, hdes.eta_pos, U, hU, φ, hdes, fun x hx hgt hlt ↦ ?_⟩
  have hξ_mem : (fderiv ℝ f x : H →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal)) x := by
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hf.contDiffAt,
      mem_singleton_iff]
  have hsub := hineq x hx (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    ⟨by simpa using hgt, by simpa using hlt⟩ (fderiv ℝ f x) hξ_mem
  have hgrad_norm : ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by
    rw [gradient, (InnerProductSpace.toDual ℝ H).symm.norm_map]
  simpa [EReal.toReal_coe, hgrad_norm] using hsub

end KLLemmas

end KurdykaLojasiewicz

section Lojasiewicz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `Definition \ref{Lexpo}`: a function `f : H → ℝ` satisfies the Łojasiewicz property at
`xBar` with Łojasiewicz exponent `θ ∈ (0, 1)` if there exist `K > 0` and `ε > 0` such that
`|f x - f xBar| ^ θ ≤ K * ‖gradient f x‖` whenever `‖x - xBar‖ < ε`. -/
def HasLojasiewiczExponentAt (f : H → ℝ) (xBar : H) (θ : ℝ) : Prop :=
  θ ∈ Ioo (0 : ℝ) 1 ∧ ∃ K > (0 : ℝ), ∃ ε > (0 : ℝ),
    ∀ x : H, ‖x - xBar‖ < ε → |f x - f xBar| ^ θ ≤ K * ‖gradient f x‖

/-- Defining formula for `Papers.arxiv_2510_16864.HasLojasiewiczExponentAt`. -/
theorem hasLojasiewiczExponentAt_def (f : H → ℝ) (xBar : H) (θ : ℝ) :
    HasLojasiewiczExponentAt f xBar θ =
      (θ ∈ Ioo (0 : ℝ) 1 ∧ ∃ K > (0 : ℝ), ∃ ε > (0 : ℝ),
        ∀ x : H, ‖x - xBar‖ < ε → |f x - f xBar| ^ θ ≤ K * ‖gradient f x‖) := rfl

/-- Characterization of `Papers.arxiv_2510_16864.HasLojasiewiczExponentAt`. -/
@[simp, grind =]
theorem hasLojasiewiczExponentAt_iff {f : H → ℝ} {xBar : H} {θ : ℝ} :
    HasLojasiewiczExponentAt f xBar θ ↔
      θ ∈ Ioo (0 : ℝ) 1 ∧ ∃ K > (0 : ℝ), ∃ ε > (0 : ℝ),
        ∀ x : H, ‖x - xBar‖ < ε → |f x - f xBar| ^ θ ≤ K * ‖gradient f x‖ := Iff.rfl

/-- Having `HasLojasiewiczExponentAt f xBar θ` implies `HasKLPotentialAt f xBar` with power
desingularizing profile `TauCeti.lojasiewiczProfile K θ`. -/
theorem HasLojasiewiczExponentAt.hasKLPotentialAt {f : H → ℝ} {xBar : H} {θ : ℝ}
    (h : HasLojasiewiczExponentAt f xBar θ) : HasKLPotentialAt f xBar := by
  rcases h with ⟨hθ, K, hK, ε, hε, hineq⟩
  refine ⟨1, one_pos, Metric.ball xBar ε, Metric.ball_mem_nhds xBar hε,
    TauCeti.lojasiewiczProfile K θ,
    TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos hK ⟨hθ.1.le, hθ.2⟩,
    fun x hx hgt _ ↦ ?_⟩
  have hx_norm : ‖x - xBar‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hloj := hineq x hx_norm
  have hpos : 0 < f x - f xBar := sub_pos.2 hgt
  rw [abs_of_pos hpos] at hloj
  rw [TauCeti.deriv_lojasiewiczProfile hθ.2 hpos, Real.rpow_neg hpos.le]
  have hp_pos : 0 < (f x - f xBar) ^ θ := Real.rpow_pos_of_pos hpos θ
  have hmul := mul_le_mul_of_nonneg_left hloj (inv_pos.2 hp_pos).le
  have hcancel : ((f x - f xBar) ^ θ)⁻¹ * (K * ‖gradient f x‖) =
      K * ((f x - f xBar) ^ θ)⁻¹ * ‖gradient f x‖ := by ring
  simpa [hp_pos.ne', hcancel] using hmul

end Lojasiewicz

section SystemDefs

section SolDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `Definition \ref{str-sol}`: a curve `x : ℝ → H` is a **strong global solution** of the
unbounded-damping second-order dynamical system `(λ / t^2) x''(t) + (γ / t) x'(t) + ∇g(x(t)) = 0`
on `[t₀, ∞)` with initial conditions `x(t₀) = u₀`, `x'(t₀) = v₀`, provided:
1. `x`, `deriv x`, and `deriv (deriv x)` are locally absolutely continuous on `[t₀, ∞)`;
2. `(λ / t^2) • deriv (deriv x) t + (γ / t) • deriv x t + gradient g (x t) = 0` for almost every
   `t ∈ [t₀, ∞)`;
3. `x t₀ = u₀` and `deriv x t₀ = v₀`. -/
def IsStrongGlobalSolution (g : H → ℝ) (t₀ lam gamma : ℝ) (u₀ v₀ : H) (x : ℝ → H) : Prop :=
  IsLocallyAbsContOn t₀ x ∧
    IsLocallyAbsContOn t₀ (deriv x) ∧
    IsLocallyAbsContOn t₀ (deriv (deriv x)) ∧
    (∀ᵐ t ∂volume.restrict (Ici t₀),
      (lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t + gradient g (x t) = 0) ∧
    x t₀ = u₀ ∧
    deriv x t₀ = v₀

/-- Defining formula for `Papers.arxiv_2510_16864.IsStrongGlobalSolution`. -/
theorem isStrongGlobalSolution_def (g : H → ℝ) (t₀ lam gamma : ℝ) (u₀ v₀ : H) (x : ℝ → H) :
    IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x =
      (IsLocallyAbsContOn t₀ x ∧
        IsLocallyAbsContOn t₀ (deriv x) ∧
        IsLocallyAbsContOn t₀ (deriv (deriv x)) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀),
          (lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t + gradient g (x t) = 0) ∧
        x t₀ = u₀ ∧
        deriv x t₀ = v₀) := rfl

/-- Characterization of `Papers.arxiv_2510_16864.IsStrongGlobalSolution`. -/
@[simp, grind =]
theorem isStrongGlobalSolution_iff {g : H → ℝ} {t₀ lam gamma : ℝ} {u₀ v₀ : H} {x : ℝ → H} :
    IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x ↔
      IsLocallyAbsContOn t₀ x ∧
        IsLocallyAbsContOn t₀ (deriv x) ∧
        IsLocallyAbsContOn t₀ (deriv (deriv x)) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀),
          (lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t + gradient g (x t) = 0) ∧
        x t₀ = u₀ ∧
        deriv x t₀ = v₀ := Iff.rfl

/-- Local absolute continuity of `x` for a strong global solution. -/
theorem IsStrongGlobalSolution.absCont {g : H → ℝ} {t₀ lam gamma : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) : IsLocallyAbsContOn t₀ x := hx.1

/-- Local absolute continuity of `deriv x` for a strong global solution. -/
theorem IsStrongGlobalSolution.absCont_deriv {g : H → ℝ} {t₀ lam gamma : ℝ} {u₀ v₀ : H}
    {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) :
    IsLocallyAbsContOn t₀ (deriv x) := hx.2.1

/-- Local absolute continuity of `deriv (deriv x)` for a strong global solution. -/
theorem IsStrongGlobalSolution.absCont_secondDeriv {g : H → ℝ} {t₀ lam gamma : ℝ} {u₀ v₀ : H}
    {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) :
    IsLocallyAbsContOn t₀ (deriv (deriv x)) := hx.2.2.1

/-- Almost-everywhere ODE identity for a strong global solution. -/
theorem IsStrongGlobalSolution.ae_eq {g : H → ℝ} {t₀ lam gamma : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) :
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      (lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t + gradient g (x t) = 0 :=
  hx.2.2.2.1

/-- Initial position `x t₀ = u₀` of a strong global solution. -/
theorem IsStrongGlobalSolution.apply_t₀ {g : H → ℝ} {t₀ lam gamma : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) : x t₀ = u₀ := hx.2.2.2.2.1

/-- Initial velocity `deriv x t₀ = v₀` of a strong global solution. -/
theorem IsStrongGlobalSolution.deriv_t₀ {g : H → ℝ} {t₀ lam gamma : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) : deriv x t₀ = v₀ := hx.2.2.2.2.2

end SolDefs

section RegEnergyDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- The regularized potential `H(u, v) = g(u) + (1 / 2) * ‖u - v‖ ^ 2` on `WithLp 2 (H × H)`. -/
def regEnergy (g : H → ℝ) (z : WithLp 2 (H × H)) : ℝ :=
  g z.fst + (1 / 2 : ℝ) * ‖z.fst - z.snd‖ ^ 2

/-- Defining formula for `Papers.arxiv_2510_16864.regEnergy`. -/
theorem regEnergy_def (g : H → ℝ) :
    regEnergy g = fun z : WithLp 2 (H × H) ↦ g z.fst + (1 / 2 : ℝ) * ‖z.fst - z.snd‖ ^ 2 :=
  rfl

/-- Evaluation of `Papers.arxiv_2510_16864.regEnergy`. -/
@[simp, grind =]
theorem regEnergy_apply (g : H → ℝ) (z : WithLp 2 (H × H)) :
    regEnergy g z = g z.fst + (1 / 2 : ℝ) * ‖z.fst - z.snd‖ ^ 2 := rfl

/-- On diagonal pairs `(x, x)`, `regEnergy g` equals `g x`. -/
theorem regEnergy_diag (g : H → ℝ) (x : H) :
    regEnergy g (WithLp.toLp 2 (x, x)) = g x := by
  simp

end RegEnergyDefs

section RegEnergyCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma hasFDerivAt_half_norm_sq_diff (z : WithLp 2 (H × H)) :
    HasFDerivAt (fun w : WithLp 2 (H × H) ↦ (1 / 2 : ℝ) * ‖w.fst - w.snd‖ ^ 2)
      (innerSL ℝ (WithLp.toLp 2 (z.fst - z.snd, z.snd - z.fst))) z := by
  let diff : WithLp 2 (H × H) →L[ℝ] H := WithLp.fstL 2 ℝ H H - WithLp.sndL 2 ℝ H H
  have h1 : HasFDerivAt (fun u : H ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ (z.fst - z.snd))
      (z.fst - z.snd) := by
    have hnorm := ((hasStrictFDerivAt_norm_sq (z.fst - z.snd)).hasFDerivAt).const_mul (1 / 2 : ℝ)
    refine hnorm.congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply, nsmul_eq_mul]
  have hcomp := h1.comp z diff.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, diff, sub_apply,
    WithLp.fstL_apply, WithLp.sndL_apply]
  have hprod : ⟪(WithLp.toLp 2 (z.fst - z.snd, z.snd - z.fst) : WithLp 2 (H × H)), w⟫ =
      ⟪z.fst - z.snd, w.fst⟫ + ⟪z.snd - z.fst, w.snd⟫ := by
    rw [WithLp.prod_inner_apply]
    rfl
  rw [hprod, show z.snd - z.fst = -(z.fst - z.snd) by abel, inner_neg_left, inner_sub_right]
  ring

omit [CompleteSpace H] in
/-- Fréchet derivative of `regEnergy g` whenever `g` has Fréchet derivative `innerSL ℝ grad_x` at
`z.fst`. -/
theorem hasFDerivAt_regEnergy {g : H → ℝ} {grad_x : H} {z : WithLp 2 (H × H)}
    (hg : HasFDerivAt g (innerSL ℝ grad_x) z.fst) :
    HasFDerivAt (regEnergy g)
      (innerSL ℝ (WithLp.toLp 2 (grad_x + (z.fst - z.snd), z.snd - z.fst))) z := by
  have h1 : HasFDerivAt (fun w : WithLp 2 (H × H) ↦ g w.fst)
      (innerSL ℝ (WithLp.toLp 2 (grad_x, (0 : H)))) z := by
    have hc := hg.comp z (WithLp.fstL 2 ℝ H H).hasFDerivAt
    refine hc.congr_fderiv ?_
    ext w
    simp [WithLp.prod_inner_apply]
  have h2 := hasFDerivAt_half_norm_sq_diff z
  refine (h1.add h2).congr_fderiv ?_
  ext w
  simp only [add_apply, innerSL_apply_apply, WithLp.prod_inner_apply, inner_add_left,
    inner_zero_left, add_zero]
  ring

/-- Exact gradient formula for `regEnergy g`:
`∇(regEnergy g)(u, v) = (∇g(u) + (u - v), v - u)` whenever `g` is differentiable at `u`. -/
theorem gradient_regEnergy {g : H → ℝ} {z : WithLp 2 (H × H)} (hg : DifferentiableAt ℝ g z.fst) :
    gradient (regEnergy g) z =
      WithLp.toLp 2 (gradient g z.fst + (z.fst - z.snd), z.snd - z.fst) := by
  have hfd : HasFDerivAt g (innerSL ℝ (gradient g z.fst)) z.fst := by
    have hgrad := (hasFDerivAt_iff_hasGradientAt.2 hg.hasGradientAt)
    convert hgrad using 1
    ext w
    simp
  rw [gradient, (hasFDerivAt_regEnergy hfd).fderiv]
  exact (InnerProductSpace.toDual ℝ (WithLp 2 (H × H))).symm_apply_eq.2 (by ext w; simp)

/-- Critical points of `regEnergy g` are precisely diagonal points `(x, x)` with
`x ∈ criticalPoints g`, assuming `g` is differentiable everywhere. -/
theorem mem_criticalPoints_regEnergy_iff {g : H → ℝ} (hg : ∀ x : H, DifferentiableAt ℝ g x)
    {z : WithLp 2 (H × H)} :
    z ∈ criticalPoints (regEnergy g) ↔ z.fst = z.snd ∧ z.fst ∈ criticalPoints g := by
  rw [mem_criticalPoints_iff, gradient_regEnergy (hg z.fst)]
  constructor
  · intro h
    have h1 := congrArg WithLp.ofLp h
    have hfst : gradient g z.fst + (z.fst - z.snd) = 0 := by simpa using congrArg Prod.fst h1
    have hsnd : z.snd - z.fst = 0 := by simpa using congrArg Prod.snd h1
    have heq : z.fst = z.snd := (sub_eq_zero.1 hsnd).symm
    refine ⟨heq, ?_⟩
    rw [mem_criticalPoints_iff]
    rw [heq, sub_self, add_zero] at hfst
    simpa [heq] using hfst
  · rintro ⟨heq, hcrit⟩
    rw [mem_criticalPoints_iff] at hcrit
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change gradient g z.fst + (z.fst - z.snd) = (0 : H)
      rw [heq, sub_self, add_zero]
      simpa [heq] using hcrit
    · change z.snd - z.fst = (0 : H)
      rw [heq, sub_self]

end RegEnergyCalculus

end SystemDefs

end Papers.arxiv_2510_16864

end
