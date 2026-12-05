module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Olga Maleva, "Extreme non-differentiability of typical Lipschitz mappings",
arXiv:2504.04117, https://arxiv.org/abs/2504.04117 (published in Forum of Mathematics, Sigma 14
(2026) e93, DOI: 10.1017/fms.2026.10236). Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_2504_04117.Appendix
import Papers.arxiv_2504_04117.PrescribedDeriv

/-!
# Iterative Prescribed-Derivative Constructions and the Banach–Mazur Game Step

This file formalizes the uniform derivative-approximation lemma, the inductive sequence of
Lipschitz perturbations with prescribed approximate derivatives, and the single-round Banach–Mazur
game construction around compact purely `1`-unrectifiable sets from Section 4 of Michael Dymond
and Olga Maleva, *Extreme non-differentiability of typical Lipschitz mappings* (`arXiv:2504.04117`).

## Main declarations

- `exists_uniform_approx_fderiv_on_compact`: uniform difference-quotient approximation of `fderiv`
  on a compact subset `E` of an open set `U ⊆ Q` for maps uniformly close on `Q` to a `C¹` map `g`.
- `exists_prescribed_deriv_sequence`: inductive construction of nested open neighborhoods `H j` of
  a compact purely `1`-unrectifiable set `E`, Lipschitz maps `f j` on `Q` that are `C¹` on `H j`,
  and cutoff weights `ψ j : X → [0, 1]` controlling `fderiv ℝ (f (j + 1))` almost everywhere on
  `H₀`.
- `exists_bmgame_step`: single-step Banach–Mazur game perturbation producing a `1`-Lipschitz map
  `g` on a closed set `Q` that is `C¹` on an open neighborhood `U` of `E` inside `H`, stays within
  `θ` of `f` on `Q`, and forces all maps `h` within `θ * δ / 8` of `g` on `Q` to exhibit the target
  operator `T` at scale `δ` around every point of `E`.

## Source correspondence

- `td25.tex` (`arXiv:2504.04117v1`):
  - `\label{lemma:approximation}`: `exists_uniform_approx_fderiv_on_compact`.
  - `\label{lemma:sequence}`: `exists_prescribed_deriv_sequence` (generalized by dropping the
    unused hypotheses `H₀ ⊆ Q` and `η < 1`).
  - `\label{lemma:bmgame_step}`: `exists_bmgame_step` (generalized by dropping the unused
    boundedness hypothesis on `Q` and requiring `‖h z - g z‖ ≤ θ * δ / 8` only for `z ∈ Q` rather
    than all `z ∈ X`, matching its proof on `x + y ∈ U ⊆ H ⊆ Q` and its application to
    `h ∈ Lip₁(Q, Y)` in `\label{thm:typical_nondiff-dash}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_04117

section UniformApproxFDeriv

/-- Given a compact subset `E` of an open set `U ⊆ Q` in a real normed space `X`, a mapping
`g : X → Y` that is `C¹` on `U`, and `η > 0`, there exists `δ ∈ (0, η)` such that `x + y ∈ U` and
`‖h (x + y) - h x - fderiv ℝ g x y‖ ≤ η * δ` whenever `h : X → Y` satisfies
`‖h z - g z‖ ≤ η * δ / 4` on `Q`, `x ∈ E`, and `‖y‖ ≤ δ`. -/
theorem exists_uniform_approx_fderiv_on_compact {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E U Q : Set X} (hEU : E ⊆ U) (hUQ : U ⊆ Q) (hE_comp : IsCompact E) (hU_open : IsOpen U)
    {g : X → Y} (hg : ContDiffOn ℝ 1 g U) {η : ℝ} (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) η,
      (∀ x ∈ E, ∀ y : X, ‖y‖ ≤ δ → x + y ∈ U) ∧
      ∀ h : X → Y, (∀ z ∈ Q, ‖h z - g z‖ ≤ η * δ / 4) →
        ∀ x ∈ E, ∀ y : X, ‖y‖ ≤ δ →
          ‖h (x + y) - h x - fderiv ℝ g x y‖ ≤ η * δ := by
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_rem⟩ :=
    exists_uniform_fderiv_remainder_le_on_compact hEU hE_comp hU_open hg (half_pos hη)
  refine ⟨δ, ⟨hδ_pos, hδ_lt.trans (half_lt_self hη)⟩, fun x hx y hy ↦ (hδ_rem x hx y hy).1,
    fun h hh x hx y hy ↦ ?_⟩
  obtain ⟨hxyU, hrem⟩ := hδ_rem x hx y hy
  have h1 : ‖h (x + y) - g (x + y)‖ ≤ η * δ / 4 := hh (x + y) (hUQ hxyU)
  have h2 : ‖g x - h x‖ ≤ η * δ / 4 := by rw [norm_sub_rev]; exact hh x (hUQ (hEU hx))
  have h3 : ‖g (x + y) - g x - fderiv ℝ g x y‖ ≤ (η / 2) * δ :=
    hrem.trans (mul_le_mul_of_nonneg_left hy (half_pos hη).le)
  have hsplit : h (x + y) - h x - fderiv ℝ g x y =
      ((h (x + y) - g (x + y)) + (g x - h x)) + (g (x + y) - g x - fderiv ℝ g x y) := by abel
  calc
    ‖h (x + y) - h x - fderiv ℝ g x y‖
        ≤ ‖(h (x + y) - g (x + y)) + (g x - h x)‖ +
            ‖g (x + y) - g x - fderiv ℝ g x y‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖h (x + y) - g (x + y)‖ + ‖g x - h x‖ +
          ‖g (x + y) - g x - fderiv ℝ g x y‖ := by gcongr; exact norm_add_le _ _
    _ ≤ η * δ / 4 + η * δ / 4 + (η / 2) * δ := by linarith
    _ = η * δ := by ring

end UniformApproxFDeriv

section PrescribedDerivSequence

private lemma sum_div_two_pow_succ_eq (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / 2 ^ (k + 1) = 1 - 1 / 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_div_two_pow_succ_le {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    ∑ k ∈ Finset.range n, η / 2 ^ (k + 1) ≤ η := by
  have heq : ∑ k ∈ Finset.range n, η / 2 ^ (k + 1) =
      η * ∑ k ∈ Finset.range n, (1 : ℝ) / 2 ^ (k + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, sum_div_two_pow_succ_eq]
  have hpow : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
  nlinarith

private lemma exists_prescribed_deriv_step {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E S : Set X} (hE_comp : IsCompact E) (hE_pu : MeasureTheory.PurelyUnrectifiable 1 E)
    (hS_open : IsOpen S) (hES : E ⊆ S)
    (Tj : X →L[ℝ] Y) {φj : X → ℝ} (hφj_cont : Continuous φj)
    (hφj_ran : ∀ x, φj x ∈ Icc (0 : ℝ) 1)
    {η θj : ℝ} (hη : 0 < η) (hθj : 0 < θj) (j : ℕ) :
    ∃ (g : X → Y) (Kg : ℝ≥0) (ψ : X → ℝ) (S' : Set X),
      IsOpen S' ∧ E ⊆ S' ∧ S' ⊆ S ∧
      LipschitzWith Kg g ∧ ContDiffOn ℝ 1 g S' ∧
      (∀ x, ‖g x‖ ≤ θj) ∧ (∀ x, φj x = 0 → g x = 0) ∧
      (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, S'.indicator φj x ≤ ψ x ∧ ψ x ≤ S.indicator φj x) ∧
      (∀ᵐ x ∂μ, DifferentiableAt ℝ g x) ∧
      (∀ᵐ x ∂μ, ‖fderiv ℝ g x - ψ x • Tj‖ ≤ η / 2 ^ (j + 1)) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := hE_comp.exists_cthickening_subset_open hS_open hES
  let ηj : ℝ := min (min (η / 2 ^ (j + 1)) θj) r
  have hηj_pos : 0 < ηj := lt_min (lt_min (by positivity) hθj) hr_pos
  have hball_S : (⋃ x ∈ E, Metric.ball x ηj) ⊆ S := by
    intro y hy
    obtain ⟨x, hxE, hyx⟩ := mem_iUnion₂.mp hy
    exact hr_sub (Metric.cthickening_mono (min_le_right _ _) E
      (Metric.thickening_subset_cthickening ηj E
        (Metric.mem_thickening_iff.mpr ⟨x, hxE, hyx⟩)))
  obtain ⟨g, Kg, ψ, S', _, hg_lip, hg_C1, hg_bd, _, hg_fd, hS'_open, hES', hS'_ball,
    hψ_ran, hψ_ind, _, _, hg_zero⟩ :=
    exists_lipschitz_psi_c1_fderiv_sub_le (μ := μ) hE_comp hE_pu hφj_cont hφj_ran Tj hηj_pos
  have hηj_le_η : ηj ≤ η / 2 ^ (j + 1) := (min_le_left _ _).trans (min_le_left _ _)
  have hηj_le_θ : ηj ≤ θj := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨g, Kg, ψ, S', hS'_open, hES', hS'_ball.trans hball_S, hg_lip, hg_C1,
    fun x ↦ (hg_bd x).trans hηj_le_θ, hg_zero, hψ_ran, fun x ↦ ⟨(hψ_ind x).1,
      (hψ_ind x).2.trans (Set.indicator_le_indicator_of_subset hball_S
        (fun z ↦ (hφj_ran z).1) x)⟩,
    hg_fd.mono fun _ hx ↦ hx.1, ?_⟩
  filter_upwards [hg_fd] with x hx using hx.2.trans hηj_le_η

/-- Given a compact purely `1`-unrectifiable subset `E` of an open set `H₀` in a
finite-dimensional real normed Borel space `X` with additive Haar measure `μ`, a mapping
`f₀ : X → Y` that is Lipschitz on `Q` and `C¹` on `H₀`, `η > 0`, bounded linear operators
`T : ℕ → X →L[ℝ] Y`, continuous weights `φ : ℕ → X → [0, 1]`, and positive tolerances
`θ : ℕ → (0, ∞)`, there exist sequences `H : ℕ → Set X`, `f : ℕ → X → Y`, and `ψ : ℕ → X → ℝ`
with `H 0 = H₀` and `f 0 = f₀` satisfying, for every `j : ℕ`:
- `H (j + 1)` is open with `E ⊆ H (j + 1) ⊆ H j`, `f (j + 1)` is Lipschitz on `Q` and `C¹` on
  `H (j + 1)`;
- `‖f (j + 1) x - f j x‖ ≤ θ j` on `Q` and `f (j + 1) x = f j x` whenever `φ j x = 0`;
- `ψ j x ∈ [0, 1]` and `(H (j + 1)).indicator (φ j) x ≤ ψ j x ≤ (H j).indicator (φ j) x`;
- `f (j + 1)` is Fréchet differentiable `μ`-almost everywhere on `H₀`, with
  `‖fderiv ℝ (f (j + 1)) x - L‖ ≤ ‖fderiv ℝ f₀ x + ∑ k < j + 1, ψ k x • T k - L‖ + η` for all
  `L : X →L[ℝ] Y` and `μ`-almost every `x ∈ H₀`. -/
theorem exists_prescribed_deriv_sequence {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E H₀ Q : Set X} (hEH₀ : E ⊆ H₀)
    (hE_comp : IsCompact E) (hE_pu : MeasureTheory.PurelyUnrectifiable 1 E) (hH₀_open : IsOpen H₀)
    {f₀ : X → Y} {Kf₀ : ℝ≥0} (hf₀_lip : LipschitzOnWith Kf₀ f₀ Q) (hf₀_C1 : ContDiffOn ℝ 1 f₀ H₀)
    {η : ℝ} (hη : 0 < η)
    (T : ℕ → X →L[ℝ] Y) {φ : ℕ → X → ℝ} (hφ_cont : ∀ k, Continuous (φ k))
    (hφ_ran : ∀ k x, φ k x ∈ Icc (0 : ℝ) 1) {θ : ℕ → ℝ} (hθ : ∀ k, 0 < θ k) :
    ∃ (H : ℕ → Set X) (f : ℕ → X → Y) (ψ : ℕ → X → ℝ),
      H 0 = H₀ ∧ f 0 = f₀ ∧
      ∀ j : ℕ,
        (IsOpen (H (j + 1)) ∧ E ⊆ H (j + 1) ∧ H (j + 1) ⊆ H j ∧
          (∃ K : ℝ≥0, LipschitzOnWith K (f (j + 1)) Q) ∧ ContDiffOn ℝ 1 (f (j + 1)) (H (j + 1))) ∧
        ((∀ x ∈ Q, ‖f (j + 1) x - f j x‖ ≤ θ j) ∧ (∀ x, φ j x = 0 → f (j + 1) x = f j x)) ∧
        ((∀ x, ψ j x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x, (H (j + 1)).indicator (φ j) x ≤ ψ j x ∧ ψ j x ≤ (H j).indicator (φ j) x)) ∧
        (∀ᵐ x ∂(μ.restrict H₀), DifferentiableAt ℝ (f (j + 1)) x) ∧
        (∀ᵐ x ∂(μ.restrict H₀), ∀ L : X →L[ℝ] Y,
          ‖fderiv ℝ (f (j + 1)) x - L‖ ≤
            ‖fderiv ℝ f₀ x + (∑ k ∈ Finset.range (j + 1), ψ k x • T k) - L‖ + η) := by
  classical
  let OpenSup : Type _ := {S : Set X // IsOpen S ∧ E ⊆ S}
  have hstep_ex : ∀ (j : ℕ) (S : OpenSup),
      ∃ (g : X → Y) (Kg : ℝ≥0) (ψj : X → ℝ) (S' : OpenSup),
        S'.1 ⊆ S.1 ∧ LipschitzWith Kg g ∧ ContDiffOn ℝ 1 g S'.1 ∧
        (∀ x, ‖g x‖ ≤ θ j) ∧ (∀ x, φ j x = 0 → g x = 0) ∧
        (∀ x, ψj x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, S'.1.indicator (φ j) x ≤ ψj x ∧ ψj x ≤ S.1.indicator (φ j) x) ∧
        (∀ᵐ x ∂μ, DifferentiableAt ℝ g x) ∧
        (∀ᵐ x ∂μ, ‖fderiv ℝ g x - ψj x • T j‖ ≤ η / 2 ^ (j + 1)) := fun j S ↦ by
    obtain ⟨g, Kg, ψj, S', hS'_open, hES', hS'S, hlip, hC1, hbd, hzero, hran, hind, hdiff, hfd⟩ :=
      exists_prescribed_deriv_step (μ := μ) hE_comp hE_pu S.2.1 S.2.2 (T j) (hφ_cont j)
        (hφ_ran j) hη (hθ j) j
    exact ⟨g, Kg, ψj, ⟨S', hS'_open, hES'⟩, hS'S, hlip, hC1, hbd, hzero, hran, hind, hdiff, hfd⟩
  choose gStep KgStep ψStep nextSet hSub hLip hC1 hBd hZero hRan hInd hDiff hFd using hstep_ex
  let Sseq : ℕ → OpenSup := fun j ↦ Nat.rec ⟨H₀, hH₀_open, hEH₀⟩ (fun k Sk ↦ nextSet k Sk) j
  let H : ℕ → Set X := fun j ↦ (Sseq j).1
  let g : ℕ → X → Y := fun j ↦ gStep j (Sseq j)
  let Kg : ℕ → ℝ≥0 := fun j ↦ KgStep j (Sseq j)
  let ψ : ℕ → X → ℝ := fun j ↦ ψStep j (Sseq j)
  let f : ℕ → X → Y := fun j x ↦ f₀ x + ∑ k ∈ Finset.range j, g k x
  have hH_succ : ∀ j, H (j + 1) = (nextSet j (Sseq j)).1 := fun _ ↦ rfl
  have hH_anti : ∀ ⦃a b : ℕ⦄, a ≤ b → H b ⊆ H a := fun a b hab ↦ by
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih => exact (hSub m (Sseq m)).trans ih
  have hf_lip_all : ∀ m : ℕ,
      LipschitzOnWith (Kf₀ + ∑ k ∈ Finset.range m, Kg k) (f m) Q := fun m ↦ by
    induction m with
    | zero =>
      simpa [f] using hf₀_lip
    | succ m ih =>
      have heq : f (m + 1) = fun x ↦ f m x + g m x := by
        ext x; simp [f, Finset.sum_range_succ, add_assoc]
      rw [heq, Finset.sum_range_succ, ← add_assoc]
      exact ih.add (hLip m (Sseq m)).lipschitzOnWith
  refine ⟨H, f, ψ, rfl, funext fun x ↦ by simp [f], fun j ↦ ?_⟩
  have hf_succ : ∀ x, f (j + 1) x = f j x + g j x := fun x ↦ by
    simp [f, Finset.sum_range_succ, add_assoc]
  have hf_C1_j : ContDiffOn ℝ 1 (f (j + 1)) (H (j + 1)) := by
    have hf₀_sub : ContDiffOn ℝ 1 f₀ (H (j + 1)) := hf₀_C1.mono (hH_anti (Nat.zero_le (j + 1)))
    have hsum_C1 : ContDiffOn ℝ 1 (fun x ↦ ∑ k ∈ Finset.range (j + 1), g k x) (H (j + 1)) :=
      ContDiffOn.sum fun k hk ↦
        (hC1 k (Sseq k)).mono (hH_anti (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
    exact hf₀_sub.add hsum_C1
  have hae_all : ∀ᵐ x ∂(μ.restrict H₀),
      HasFDerivAt (f (j + 1))
        (fderiv ℝ f₀ x + ∑ k ∈ Finset.range (j + 1), fderiv ℝ (g k) x) x ∧
      ∀ k ∈ Finset.range (j + 1), ‖fderiv ℝ (g k) x - ψ k x • T k‖ ≤ η / 2 ^ (k + 1) := by
    have hae_g : ∀ m : ℕ, ∀ᵐ x ∂(μ.restrict H₀), ∀ k ∈ Finset.range m,
        DifferentiableAt ℝ (g k) x ∧ ‖fderiv ℝ (g k) x - ψ k x • T k‖ ≤ η / 2 ^ (k + 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        filter_upwards [ih, ae_restrict_of_ae ((hDiff m (Sseq m)).and (hFd m (Sseq m)))]
          with x hx hxm k hk
        rcases lt_or_eq_of_le (Finset.mem_range_succ_iff.mp hk) with hkm | rfl
        · exact hx k (Finset.mem_range.mpr hkm)
        · exact hxm
    filter_upwards [ae_restrict_mem hH₀_open.measurableSet, hae_g (j + 1)] with x hxH₀ hxg
    have hf₀_has : HasFDerivAt f₀ (fderiv ℝ f₀ x) x :=
      ((hf₀_C1.differentiableOn one_ne_zero x hxH₀).differentiableAt
        (hH₀_open.mem_nhds hxH₀)).hasFDerivAt
    have hsum_has : HasFDerivAt (fun z ↦ ∑ k ∈ Finset.range (j + 1), g k z)
        (∑ k ∈ Finset.range (j + 1), fderiv ℝ (g k) x) x :=
      (HasFDerivAt.sum fun k hk ↦ (hxg k hk).1.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ (Finset.sum_apply z (Finset.range (j + 1)) g).symm)
    exact ⟨hf₀_has.add hsum_has, fun k hk ↦ (hxg k hk).2⟩
  refine ⟨⟨(Sseq (j + 1)).2.1, (Sseq (j + 1)).2.2, hSub j (Sseq j),
      ⟨_, hf_lip_all (j + 1)⟩, hf_C1_j⟩,
    ⟨fun x _ ↦ by rw [hf_succ x, add_sub_cancel_left]; exact hBd j (Sseq j) x,
      fun x hx0 ↦ by rw [hf_succ x]; dsimp only [g]; rw [hZero j (Sseq j) x hx0, add_zero]⟩,
    ⟨hRan j (Sseq j), hInd j (Sseq j)⟩, ?_, ?_⟩
  · filter_upwards [hae_all] with x hx using hx.1.differentiableAt
  · filter_upwards [hae_all] with x ⟨hx_has, hx_bd⟩ L
    rw [hx_has.fderiv]
    have hsplit : fderiv ℝ f₀ x + (∑ k ∈ Finset.range (j + 1), fderiv ℝ (g k) x) - L =
        (fderiv ℝ f₀ x + (∑ k ∈ Finset.range (j + 1), ψ k x • T k) - L) +
          ∑ k ∈ Finset.range (j + 1), (fderiv ℝ (g k) x - ψ k x • T k) := by
      rw [Finset.sum_sub_distrib]; abel
    calc
      ‖fderiv ℝ f₀ x + (∑ k ∈ Finset.range (j + 1), fderiv ℝ (g k) x) - L‖
          ≤ ‖fderiv ℝ f₀ x + (∑ k ∈ Finset.range (j + 1), ψ k x • T k) - L‖ +
              ‖∑ k ∈ Finset.range (j + 1), (fderiv ℝ (g k) x - ψ k x • T k)‖ := by
            rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖fderiv ℝ f₀ x + (∑ k ∈ Finset.range (j + 1), ψ k x • T k) - L‖ +
            ∑ k ∈ Finset.range (j + 1), ‖fderiv ℝ (g k) x - ψ k x • T k‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ‖fderiv ℝ f₀ x + (∑ k ∈ Finset.range (j + 1), ψ k x • T k) - L‖ +
            ∑ k ∈ Finset.range (j + 1), η / 2 ^ (k + 1) := by
          gcongr with k hk; exact hx_bd k hk
      _ ≤ ‖fderiv ℝ f₀ x + (∑ k ∈ Finset.range (j + 1), ψ k x • T k) - L‖ + η := by
          gcongr; exact sum_div_two_pow_succ_le hη.le (j + 1)

end PrescribedDerivSequence

section BMGameStep

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (F : ℕ → M) (j : ℕ) :
    ∑ k ∈ Finset.range (2 * j), F k =
      ∑ m ∈ Finset.range j, (F (2 * m) + F (2 * m + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

private lemma norm_fderiv_le_of_lipschitzOn_open {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H Q : Set X} (hH_open : IsOpen H) (hHQ : H ⊆ Q)
    {f : X → Y} {Kf : ℝ≥0} (hf_lip : LipschitzOnWith Kf f Q)
    {x : X} (hxH : x ∈ H) (hf_diff : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ f x‖ ≤ (Kf : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound (fderiv ℝ f x) Kf.coe_nonneg fun v ↦
    (hf_diff.hasFDerivAt.hasLineDerivAt v).le_of_lipschitzOn (hH_open.mem_nhds hxH)
      (hf_lip.mono hHQ)

private lemma le_on_open_of_ae_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {Ω : Set X} (hΩ : IsOpen Ω) {u v : X → ℝ}
    (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    (hae : ∀ᵐ z ∂(μ.restrict Ω), u z ≤ v z) :
    ∀ z ∈ Ω, u z ≤ v z := by
  intro z hz
  by_contra hgt
  push Not at hgt
  let ε : ℝ := (u z - v z) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hΩ z hz
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp
    ((hu.sub hv).continuousAt (hΩ.mem_nhds hz)) ε hε_pos
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hball_pos : μ (Metric.ball z r) ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos (μ := μ) (Metric.ball z r) Metric.isOpen_ball
      (Metric.nonempty_ball.mpr hr_pos)
  have hball_null : μ (Metric.ball z r) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hae] with w hw hw_ball
    have hwΩ : w ∈ Ω := hr₁ (Metric.ball_subset_ball (min_le_left _ _) hw_ball)
    have hdist : dist ((u - v) w) ((u - v) z) < ε :=
      hr₂ ((Metric.mem_ball.mp hw_ball).trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hdist
    have huv := hw hwΩ
    have hlt := (abs_lt.mp hdist).1
    dsimp [ε] at hlt
    linarith
  exact hball_pos hball_null

private lemma exists_pu_partition_data {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Set X} (hE_ne : E.Nonempty) (τ : ℝ) :
    let W₀ : Set X := ⋃ x : E, Metric.ball x.1 τ
    ∃ (γ : ℕ → X → ℝ) (x_seq : ℕ → X),
      (∀ m, Continuous (γ m)) ∧
      (∀ m x, γ m x ∈ Icc (0 : ℝ) 1) ∧
      (∀ n x, ∑ m ∈ Finset.range n, γ m x ≤ 1) ∧
      (∀ m, tsupport (γ m) ⊆ W₀) ∧
      (∀ m, x_seq m ∈ E ∧ tsupport (γ m) ⊆ Metric.ball (x_seq m) τ) ∧
      (∀ x ∈ W₀, ∃ (N : Set X) (K : ℕ), 1 ≤ K ∧ IsOpen N ∧ x ∈ N ∧ N ⊆ W₀ ∧
        ∀ m ≥ K, ∀ y ∈ N, γ m y = 0) ∧
      (∀ x ∈ W₀, ∀ K, (∀ m ≥ K, γ m x = 0) → ∑ m ∈ Finset.range K, γ m x = 1) := by
  intro W₀
  have hW₀_open : IsOpen W₀ := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  obtain ⟨γ, Lγ, _, hγ_lip, hγ_nn, hγ_supp, hγ_lf, hγ_sum⟩ :=
    exists_countable_smooth_lipschitz_partitionOfUnity hW₀_open
      (fun _ : E ↦ Metric.isOpen_ball) Subset.rfl
  obtain ⟨x₀, hx₀E⟩ := hE_ne
  have hx_ex : ∀ m : ℕ, ∃ xm ∈ E, tsupport (γ m) ⊆ Metric.ball xm τ := fun m ↦ by
    rcases (hγ_supp m).2.2 with hemp | ⟨i, hi⟩
    · exact ⟨x₀, hx₀E, hemp.subset.trans (empty_subset _)⟩
    · exact ⟨i.1, i.2, hi⟩
  choose x_seq hx_mem hx_supp using hx_ex
  have hsumm_on : ∀ x ∈ W₀, Summable fun m ↦ γ m x := fun x hx ↦ by
    obtain ⟨N, hN, hN_fin⟩ := hγ_lf x hx
    have hfin : (Function.support fun m ↦ γ m x).Finite :=
      hN_fin.subset fun m hm ↦ ⟨x, subset_closure hm, mem_of_mem_nhds hN⟩
    exact summable_of_ne_finset_zero (s := hfin.toFinset) fun m hm ↦ by
      by_contra hne; exact hm (hfin.mem_toFinset.mpr hne)
  have hsum_le_one : ∀ n x, ∑ m ∈ Finset.range n, γ m x ≤ 1 := fun n x ↦ by
    by_cases hx : x ∈ W₀
    · exact ((hsumm_on x hx).sum_le_tsum (Finset.range n) fun m _ ↦ hγ_nn m x).trans_eq
        (hγ_sum x hx)
    · have h0 : ∀ m, γ m x = 0 := fun m ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((hγ_supp m).2.1 hm)
      simp [h0]
  refine ⟨γ, x_seq, fun m ↦ (hγ_lip m).continuous,
    fun m x ↦ ⟨hγ_nn m x, by
      have h1 := hsum_le_one (m + 1) x
      have h2 : γ m x ≤ ∑ k ∈ Finset.range (m + 1), γ k x :=
        Finset.single_le_sum (fun k _ ↦ hγ_nn k x) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      exact h2.trans h1⟩,
    hsum_le_one, fun m ↦ (hγ_supp m).2.1, fun m ↦ ⟨hx_mem m, hx_supp m⟩,
    fun x hx ↦ ?_, fun x hx K hzero ↦ ?_⟩
  · classical
    obtain ⟨N₀, hN₀, hN₀_fin⟩ := hγ_lf x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hW₀_open.mem_nhds hx) hN₀)
    let K : ℕ := hN₀_fin.toFinset.sup id + 1
    refine ⟨Metric.ball x r, K, Nat.succ_le_succ (Nat.zero_le _), Metric.isOpen_ball,
      Metric.mem_ball_self hr_pos, fun y hy ↦ (hr_sub hy).1, fun m hm y hy ↦ ?_⟩
    refine image_eq_zero_of_notMem_tsupport fun hy_supp ↦ ?_
    have hm_mem : m ∈ hN₀_fin.toFinset :=
      hN₀_fin.mem_toFinset.mpr ⟨y, hy_supp, (hr_sub hy).2⟩
    have hm_le : m ≤ hN₀_fin.toFinset.sup id := Finset.le_sup (f := id) hm_mem
    omega
  · rw [← hγ_sum x hx, tsum_eq_sum fun m hm ↦ hzero m (not_lt.mp (mt Finset.mem_range.mpr hm))]

private lemma bmgame_fderiv_sum_decomp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Dfz T : X →L[ℝ] Y) (Df_seq : ℕ → X →L[ℝ] Y) (w : ℕ → ℝ) (j : ℕ) :
    Dfz + (∑ k ∈ Finset.range (2 * j),
        w k • (if k % 2 = 0 then -Df_seq (k / 2) else T)) =
      (1 - ∑ m ∈ Finset.range j, w (2 * m)) • Dfz +
        (∑ m ∈ Finset.range j, w (2 * m + 1)) • T +
        ∑ m ∈ Finset.range j, w (2 * m) • (Dfz - Df_seq m) := by
  rw [sum_range_two_mul, sub_smul, one_smul, Finset.sum_smul, Finset.sum_smul]
  have hpair : ∑ m ∈ Finset.range j,
      (w (2 * m) • (if (2 * m) % 2 = 0 then -Df_seq ((2 * m) / 2) else T) +
        w (2 * m + 1) • (if (2 * m + 1) % 2 = 0 then -Df_seq ((2 * m + 1) / 2) else T)) =
      (∑ m ∈ Finset.range j, -(w (2 * m) • Df_seq m)) +
        ∑ m ∈ Finset.range j, w (2 * m + 1) • T := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h0 : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have hd : (2 * m) / 2 = m := Nat.mul_div_right m zero_lt_two
    simp [h0, h1, hd, smul_neg]
  have hrem : ∑ m ∈ Finset.range j, w (2 * m) • (Dfz - Df_seq m) =
      (∑ m ∈ Finset.range j, w (2 * m) • Dfz) +
        ∑ m ∈ Finset.range j, -(w (2 * m) • Df_seq m) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_sub, sub_eq_add_neg]
  rw [hpair, hrem]
  abel

private lemma norm_bmgame_error_sum_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Dfz : X →L[ℝ] Y} {Df_seq : ℕ → X →L[ℝ] Y} {w γz : ℕ → ℝ} {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hw_nn : ∀ m, 0 ≤ w (2 * m)) (hw_le : ∀ m, w (2 * m) ≤ γz m)
    {j : ℕ} (hγ_sum : ∑ m ∈ Finset.range j, γz m ≤ 1)
    (hosc : ∀ m, γz m ≠ 0 → ‖Dfz - Df_seq m‖ ≤ ζ) :
    ‖∑ m ∈ Finset.range j, w (2 * m) • (Dfz - Df_seq m)‖ ≤ ζ := by
  calc
    ‖∑ m ∈ Finset.range j, w (2 * m) • (Dfz - Df_seq m)‖
        ≤ ∑ m ∈ Finset.range j, ‖w (2 * m) • (Dfz - Df_seq m)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range j, γz m * ζ := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        by_cases h0 : γz m = 0
        · have hw0 : w (2 * m) = 0 := le_antisymm ((hw_le m).trans_eq h0) (hw_nn m)
          simp [hw0, h0]
        · rw [norm_smul, Real.norm_of_nonneg (hw_nn m)]
          exact mul_le_mul (hw_le m) (hosc m h0) (norm_nonneg _) ((hw_nn m).trans (hw_le m))
    _ = (∑ m ∈ Finset.range j, γz m) * ζ := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ζ := mul_le_mul_of_nonneg_right hγ_sum hζ
    _ = ζ := one_mul ζ

/-- Single-step Banach–Mazur game construction on a closed set `Q` around a compact purely
`1`-unrectifiable subset `E` of an open set `H ⊆ Q` in a finite-dimensional real normed Borel
space `X`: given `f : X → Y` that is `Kf`-Lipschitz on `Q` with `Kf < 1` and `C¹` on `H`, a
bounded linear operator `T : X →L[ℝ] Y` with `‖T‖ < 1`, and `θ > 0`, there exist an open set `U`
with `E ⊆ U ⊆ H`, a `1`-Lipschitz mapping `g : X → Y` on `Q` that is `C¹` on `U`, and
`δ ∈ (0, θ)` such that `‖g x - f x‖ ≤ θ` on `Q`, `x + y ∈ U` whenever `x ∈ E` and `‖y‖ ≤ δ`, and
`‖h (x + y) - h x - T y‖ ≤ θ * δ` for every `h : X → Y` with `‖h z - g z‖ ≤ θ * δ / 8` on `Q`,
every `x ∈ E`, and every `‖y‖ ≤ δ`. -/
theorem exists_bmgame_step {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E H Q : Set X} (hEH : E ⊆ H) (hHQ : H ⊆ Q)
    (hE_comp : IsCompact E) (hE_pu : MeasureTheory.PurelyUnrectifiable 1 E)
    (hH_open : IsOpen H) (hQ_closed : IsClosed Q)
    {f : X → Y} {Kf : ℝ≥0} (hf_lip : LipschitzOnWith Kf f Q) (hKf : (Kf : ℝ) < 1)
    (hf_C1 : ContDiffOn ℝ 1 f H)
    {T : X →L[ℝ] Y} (hT : ‖T‖ < 1) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (U : Set X) (g : X → Y) (δ : ℝ),
      IsOpen U ∧ E ⊆ U ∧ U ⊆ H ∧
      LipschitzOnWith 1 g Q ∧ ContDiffOn ℝ 1 g U ∧
      δ ∈ Ioo (0 : ℝ) θ ∧
      (∀ x ∈ Q, ‖g x - f x‖ ≤ θ) ∧
      (∀ x ∈ E, ∀ y : X, ‖y‖ ≤ δ → x + y ∈ U) ∧
      ∀ h : X → Y, (∀ z ∈ Q, ‖h z - g z‖ ≤ θ * δ / 8) →
        ∀ x ∈ E, ∀ y : X, ‖y‖ ≤ δ →
          ‖h (x + y) - h x - T y‖ ≤ θ * δ := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · exact ⟨∅, f, θ / 2, isOpen_empty, Subset.rfl, empty_subset H,
      hf_lip.weaken (by exact_mod_cast hKf.le), contDiffOn_empty,
      ⟨half_pos hθ, half_lt_self hθ⟩, fun _ _ ↦ by simp [hθ.le],
      fun _ hx ↦ hx.elim, fun _ _ _ hx ↦ hx.elim⟩
  let μ : Measure X := Measure.addHaar
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hE_comp.exists_cthickening_subset_open hH_open hEH
  let Kρ : Set X := Metric.cthickening ρ E
  have hKρ_comp : IsCompact Kρ := hE_comp.cthickening
  let M : ℝ := max (Kf : ℝ) ‖T‖
  have hM_lt : M < 1 := max_lt hKf hT
  have hM_nn : 0 ≤ M := le_trans Kf.coe_nonneg (le_max_left _ _)
  let ζ : ℝ := min ((1 - M) / 3) (θ / 4)
  have hζ_pos : 0 < ζ := lt_min (by linarith) (by positivity)
  have hM_2ζ : M + 2 * ζ ≤ 1 := by linarith [min_le_left ((1 - M) / 3) (θ / 4)]
  have h2ζ_θ : 2 * ζ ≤ θ / 2 := by linarith [min_le_right ((1 - M) / 3) (θ / 4)]
  have hf_diff : ∀ z ∈ H, DifferentiableAt ℝ f z := fun z hz ↦
    (hf_C1.differentiableOn one_ne_zero z hz).differentiableAt (hH_open.mem_nhds hz)
  have hfderiv_cont : ContinuousOn (fderiv ℝ f) H :=
    (hf_C1.continuousOn_fderivWithin hH_open.uniqueDiffOn le_rfl).congr fun z hz ↦
      ((hf_diff z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (hH_open.uniqueDiffOn z hz)).symm
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hKρ_comp.uniformContinuousOn_of_continuous (hfderiv_cont.mono hρ_sub)) ζ hζ_pos
  let τ : ℝ := min (ρ / 2) (δ_uc / 2)
  have hτ_pos : 0 < τ := lt_min (half_pos hρ_pos) (half_pos hδ_uc_pos)
  have hτ_lt_ρ : τ < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ_pos)
  have hτ_lt_uc : τ < δ_uc := (min_le_right _ _).trans_lt (half_lt_self hδ_uc_pos)
  let W₀ : Set X := ⋃ x : E, Metric.ball x.1 τ
  have hEW₀ : E ⊆ W₀ := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hτ_pos⟩
  have hW₀_Kρ : W₀ ⊆ Kρ := fun z hz ↦ by
    obtain ⟨x, hzx⟩ := mem_iUnion.mp hz
    exact Metric.thickening_subset_cthickening ρ E
      (Metric.mem_thickening_iff.mpr ⟨x.1, x.2, (Metric.mem_ball.mp hzx).trans hτ_lt_ρ⟩)
  have hW₀_H : W₀ ⊆ H := hW₀_Kρ.trans hρ_sub
  obtain ⟨γ, x_seq, hγ_cont, hγ_ran, hγ_sum_le, hγ_supp_W₀, hx_seq, hγ_loc_zero, hγ_fin_sum⟩ :=
    exists_pu_partition_data hE_ne τ
  have hosc_γ : ∀ z m, γ m z ≠ 0 → ‖fderiv ℝ f z - fderiv ℝ f (x_seq m)‖ ≤ ζ := fun z m hnz ↦ by
    have hz_ball : z ∈ Metric.ball (x_seq m) τ := (hx_seq m).2 (subset_closure hnz)
    have hz_Kρ : z ∈ Kρ := Metric.thickening_subset_cthickening ρ E
      (Metric.mem_thickening_iff.mpr ⟨x_seq m, (hx_seq m).1,
        (Metric.mem_ball.mp hz_ball).trans hτ_lt_ρ⟩)
    have hxm_Kρ : x_seq m ∈ Kρ :=
      Metric.thickening_subset_cthickening ρ E
        (Metric.mem_thickening_iff.mpr ⟨x_seq m, (hx_seq m).1, by simpa using hρ_pos⟩)
    have hd := hδ_uc z hz_Kρ (x_seq m) hxm_Kρ ((Metric.mem_ball.mp hz_ball).trans hτ_lt_uc)
    rw [dist_eq_norm] at hd; exact hd.le
  let T_seq : ℕ → X →L[ℝ] Y := fun k ↦ if k % 2 = 0 then -fderiv ℝ f (x_seq (k / 2)) else T
  let φ_seq : ℕ → X → ℝ := fun k ↦ γ (k / 2)
  let θ_seq : ℕ → ℝ := fun k ↦ θ / 2 ^ (k + 1)
  obtain ⟨H_seq, f_seq, ψ_seq, hH0, hf0, hseq⟩ :=
    exists_prescribed_deriv_sequence (μ := μ) (θ := θ_seq) hEH hE_comp hE_pu hH_open hf_lip
      hf_C1 hζ_pos T_seq (fun k ↦ hγ_cont (k / 2)) (fun k x ↦ hγ_ran (k / 2) x)
      (fun k ↦ by positivity)
  have hH_open_pos : ∀ {n : ℕ}, 0 < n → IsOpen (H_seq n) := fun {n} hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact (hseq m).1.1
  have hE_H_pos : ∀ {n : ℕ}, 0 < n → E ⊆ H_seq n := fun {n} hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact (hseq m).1.2.1
  have hf_lip_pos : ∀ {n : ℕ}, 0 < n → ∃ K : ℝ≥0, LipschitzOnWith K (f_seq n) Q := fun {n} hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact (hseq m).1.2.2.2.1
  have hf_C1_pos : ∀ {n : ℕ}, 0 < n → ContDiffOn ℝ 1 (f_seq n) (H_seq n) := fun {n} hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact (hseq m).1.2.2.2.2
  have hf_diff_ae_pos :
      ∀ {n : ℕ}, 0 < n → ∀ᵐ x ∂(μ.restrict H), DifferentiableAt ℝ (f_seq n) x := fun {n} hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact (hseq m).2.2.2.1
  have hf_der_ae_pos : ∀ {n : ℕ}, 0 < n → ∀ᵐ x ∂(μ.restrict H), ∀ L : X →L[ℝ] Y,
      ‖fderiv ℝ (f_seq n) x - L‖ ≤
        ‖fderiv ℝ f x + (∑ k ∈ Finset.range n, ψ_seq k x • T_seq k) - L‖ + ζ := fun {n} hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact (hseq m).2.2.2.2
  have hH_anti : ∀ ⦃a b : ℕ⦄, a ≤ b → H_seq b ⊆ H_seq a := fun a b hab ↦ by
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih => exact (hseq m).1.2.2.1.trans ih
  have hf_const_from : ∀ {z : X} {M : ℕ}, (∀ k ≥ M, φ_seq k z = 0) →
      ∀ n ≥ M, f_seq n z = f_seq M z := fun {z M} hzero n hn ↦ by
    induction hn with
    | refl => rfl
    | @step m hm ih => rw [(hseq m).2.1.2 z (hzero m hm), ih]
  have hf_off_W₀ : ∀ z ∉ W₀, ∀ n, f_seq n z = f z := fun z hz n ↦ by
    rw [← hf0]
    exact hf_const_from (fun k _ ↦ image_eq_zero_of_notMem_tsupport
      fun hm ↦ hz (hγ_supp_W₀ (k / 2) hm)) n (Nat.zero_le n)
  have hf_even_lip : ∀ j : ℕ, LipschitzOnWith 1 (f_seq (2 * j)) Q := fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa [hf0] using hf_lip.weaken (by exact_mod_cast hKf.le)
    · have h2j_pos : 0 < 2 * j := Nat.mul_pos zero_lt_two (Nat.pos_of_ne_zero hj0)
      obtain ⟨Kj, hKj_lip⟩ := hf_lip_pos h2j_pos
      have hae_H : ∀ᵐ z ∂(μ.restrict H),
          DifferentiableAt ℝ (f_seq (2 * j)) z ∧ ‖fderiv ℝ (f_seq (2 * j)) z‖ ≤ (1 : ℝ≥0) := by
        filter_upwards [ae_restrict_mem hH_open.measurableSet, hf_diff_ae_pos h2j_pos,
          hf_der_ae_pos h2j_pos] with z hzH hz_diff hz_der
        refine ⟨hz_diff, ?_⟩
        have h0 := hz_der 0
        simp only [sub_zero] at h0
        rw [bmgame_fderiv_sum_decomp (fderiv ℝ f z) T (fun m ↦ fderiv ℝ f (x_seq m))
          (fun k ↦ ψ_seq k z) j] at h0
        have hψ_le_γ : ∀ m, ψ_seq (2 * m) z ≤ γ m z := fun m ↦ by
          have h1 := ((hseq (2 * m)).2.2.1.2 z).2
          rw [Nat.mul_div_right _ zero_lt_two] at h1
          by_cases hzm : z ∈ H_seq (2 * m)
          · rwa [Set.indicator_of_mem hzm] at h1
          · rw [Set.indicator_of_notMem hzm] at h1; exact h1.trans (hγ_ran m z).1
        have ha_nn : 0 ≤ 1 - ∑ m ∈ Finset.range j, ψ_seq (2 * m) z :=
          sub_nonneg.mpr ((Finset.sum_le_sum fun m _ ↦ hψ_le_γ m).trans (hγ_sum_le j z))
        have hb_nn : 0 ≤ ∑ m ∈ Finset.range j, ψ_seq (2 * m + 1) z :=
          Finset.sum_nonneg fun m _ ↦ ((hseq (2 * m + 1)).2.2.1.1 z).1
        have hab_le : (1 - ∑ m ∈ Finset.range j, ψ_seq (2 * m) z) +
            (∑ m ∈ Finset.range j, ψ_seq (2 * m + 1) z) ≤ 1 := by
          have hpair_le : ∀ m, ψ_seq (2 * m + 1) z ≤ ψ_seq (2 * m) z := fun m ↦ by
            have h1 := ((hseq (2 * m + 1)).2.2.1.2 z).2
            have h2 := ((hseq (2 * m)).2.2.1.2 z).1
            rw [show (2 * m + 1) / 2 = m by omega] at h1
            rw [Nat.mul_div_right _ zero_lt_two] at h2
            exact h1.trans h2
          linarith [Finset.sum_le_sum fun m (_ : m ∈ Finset.range j) ↦ hpair_le m]
        have hP_le : ‖∑ m ∈ Finset.range j,
            ψ_seq (2 * m) z • (fderiv ℝ f z - fderiv ℝ f (x_seq m))‖ ≤ ζ :=
          norm_bmgame_error_sum_le (w := fun k ↦ ψ_seq k z) (γz := fun m ↦ γ m z) hζ_pos.le
            (fun m ↦ ((hseq (2 * m)).2.2.1.1 z).1) hψ_le_γ (hγ_sum_le j z) (hosc_γ z)
        have hDf_M : ‖fderiv ℝ f z‖ ≤ M :=
          (norm_fderiv_le_of_lipschitzOn_open hH_open hHQ hf_lip hzH (hf_diff z hzH)).trans
            (le_max_left _ _)
        have hT_M : ‖T‖ ≤ M := le_max_right _ _
        let a := 1 - ∑ m ∈ Finset.range j, ψ_seq (2 * m) z
        let b := ∑ m ∈ Finset.range j, ψ_seq (2 * m + 1) z
        let P := ∑ m ∈ Finset.range j, ψ_seq (2 * m) z • (fderiv ℝ f z - fderiv ℝ f (x_seq m))
        have htri : ‖a • fderiv ℝ f z + b • T + P‖ ≤ a * M + b * M + ζ := by
          calc
            ‖a • fderiv ℝ f z + b • T + P‖
                ≤ ‖a • fderiv ℝ f z + b • T‖ + ‖P‖ := norm_add_le _ _
            _ ≤ ‖a • fderiv ℝ f z‖ + ‖b • T‖ + ‖P‖ := by gcongr; exact norm_add_le _ _
            _ = a * ‖fderiv ℝ f z‖ + b * ‖T‖ + ‖P‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ha_nn, Real.norm_of_nonneg hb_nn]
            _ ≤ a * M + b * M + ζ := by gcongr
        have habM : a * M + b * M ≤ M := by
          rw [← add_mul]; exact (mul_le_mul_of_nonneg_right hab_le hM_nn).trans_eq (one_mul M)
        change ‖fderiv ℝ (f_seq (2 * j)) z‖ ≤ 1
        linarith
      have hloc_H : ∀ x ∈ H, ∃ s ∈ 𝓝 x, LipschitzOnWith 1 (f_seq (2 * j)) s := fun x hxH ↦ by
        obtain ⟨r, hr_pos, hr_H⟩ := Metric.isOpen_iff.mp hH_open x hxH
        let B := Metric.ball x r
        have hB_lip : LipschitzOnWith 1 (f_seq (2 * j)) B :=
          lipschitzOnWith_of_locallyLipschitzOn_of_ae_norm_fderiv_le (μ := μ) Metric.isOpen_ball
            (convex_ball x r)
            (fun _ _ ↦ ⟨Kj, B, self_mem_nhdsWithin, hKj_lip.mono (hr_H.trans hHQ)⟩)
            (ae_restrict_of_ae_restrict_of_subset hr_H hae_H)
        exact ⟨B, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos), hB_lip⟩
      have hdiff_lip : LipschitzOnWith 1 (f_seq (2 * j)) (Q \ H) := fun y hy z hz ↦ by
        rw [hf_off_W₀ y (fun hyW ↦ hy.2 (hW₀_H hyW)) (2 * j),
          hf_off_W₀ z (fun hzW ↦ hz.2 (hW₀_H hzW)) (2 * j)]
        exact (hf_lip.weaken (by exact_mod_cast hKf.le)) hy.1 hz.1
      simpa using lipschitzOnWith_of_continuousOn_of_locallyLipschitzOn_open hHQ hH_open
        hQ_closed hKj_lip.continuousOn hloc_H hdiff_lip
  classical
  have hev_const : ∀ z : X, ∃ M : ℕ, ∀ n ≥ M, f_seq n z = f_seq M z := fun z ↦ by
    by_cases hz : z ∈ W₀
    · obtain ⟨N, K, _, _, hzN, _, hγ0⟩ := hγ_loc_zero z hz
      exact ⟨2 * K, hf_const_from fun k hk ↦
        hγ0 (k / 2) ((Nat.le_div_iff_mul_le zero_lt_two).mpr (by linarith)) z hzN⟩
    · exact ⟨0, fun n _ ↦ by rw [hf_off_W₀ z hz n, hf_off_W₀ z hz 0]⟩
  let g : X → Y := fun z ↦ f_seq (hev_const z).choose z
  have hg_eq : ∀ {z : X} {M : ℕ}, (∀ n ≥ M, f_seq n z = f_seq M z) → g z = f_seq M z :=
    fun {z M} hM ↦ by
      let M₀ := (hev_const z).choose
      calc
        g z = f_seq M₀ z := rfl
        _ = f_seq (max M₀ M) z := ((hev_const z).choose_spec (max M₀ M) (le_max_left _ _)).symm
        _ = f_seq M z := hM (max M₀ M) (le_max_right _ _)
  have hg_lip : LipschitzOnWith 1 g Q := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    let J : ℕ := max (hev_const x).choose (hev_const y).choose + 1
    have hgx : g x = f_seq (2 * J) x := ((hev_const x).choose_spec (2 * J)
      (by dsimp [J]; linarith [le_max_left (hev_const x).choose (hev_const y).choose])).symm
    have hgy : g y = f_seq (2 * J) y := ((hev_const y).choose_spec (2 * J)
      (by dsimp [J]; linarith [le_max_right (hev_const x).choose (hev_const y).choose])).symm
    rw [hgx, hgy]
    exact (hf_even_lip J).dist_le_mul x hx y hy
  have hg_dist_f : ∀ x ∈ Q, ‖g x - f x‖ ≤ θ := fun x hxQ ↦ by
    have htel : ∀ n : ℕ, ‖f_seq n x - f x‖ ≤ ∑ k ∈ Finset.range n, θ / 2 ^ (k + 1) := fun n ↦ by
      induction n with
      | zero => simp [hf0]
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hsp : f_seq (m + 1) x - f x = (f_seq m x - f x) + (f_seq (m + 1) x - f_seq m x) := by
          abel
        have htri : ‖f_seq (m + 1) x - f x‖ ≤
            ‖f_seq m x - f x‖ + ‖f_seq (m + 1) x - f_seq m x‖ := by
          rw [hsp]; exact norm_add_le _ _
        exact htri.trans (add_le_add ih ((hseq m).2.1.1 x hxQ))
    exact (htel (hev_const x).choose).trans (sum_div_two_pow_succ_le hθ.le _)
  choose Nx Kx hKx_ge1 hNx_open hx_Nx hNx_W₀ hγ_zero_Nx using fun x : E ↦
    hγ_loc_zero x.1 (hEW₀ x.2)
  have h2Kx_pos : ∀ x : E, 0 < 2 * Kx x := fun x ↦ by have := hKx_ge1 x; omega
  let Vx : E → Set X := fun x ↦ Nx x ∩ H_seq (2 * Kx x)
  have hVx_open : ∀ x : E, IsOpen (Vx x) := fun x ↦
    (hNx_open x).inter (hH_open_pos (h2Kx_pos x))
  have hx_Vx : ∀ x : E, x.1 ∈ Vx x := fun x ↦ ⟨hx_Nx x, hE_H_pos (h2Kx_pos x) x.2⟩
  have hg_Vx : ∀ (x : E) {y : X}, y ∈ Nx x → g y = f_seq (2 * Kx x) y := fun x {y} hy ↦
    hg_eq (hf_const_from fun k hk ↦
      hγ_zero_Nx x (k / 2) ((Nat.le_div_iff_mul_le zero_lt_two).mpr (by linarith)) y hy)
  let U : Set X := ⋃ x : E, Vx x
  have hU_open : IsOpen U := isOpen_iUnion hVx_open
  have hEU : E ⊆ U := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hx_Vx ⟨x, hx⟩⟩
  have hUH : U ⊆ H := iUnion_subset fun x ↦ inter_subset_left.trans ((hNx_W₀ x).trans hW₀_H)
  have hg_C1_U : ContDiffOn ℝ 1 g U := by
    intro z hzU
    obtain ⟨x, hzx⟩ := mem_iUnion.mp hzU
    have hfK_at : ContDiffAt ℝ 1 (f_seq (2 * Kx x)) z :=
      (hf_C1_pos (h2Kx_pos x)).contDiffAt ((hH_open_pos (h2Kx_pos x)).mem_nhds hzx.2)
    have heq_nhds : g =ᶠ[𝓝 z] f_seq (2 * Kx x) :=
      Filter.eventually_of_mem ((hVx_open x).mem_nhds hzx) fun y hy ↦ hg_Vx x hy.1
    exact (hfK_at.congr_of_eventuallyEq heq_nhds).contDiffWithinAt
  have hg_fderiv_T : ∀ x ∈ E, ‖fderiv ℝ g x - T‖ ≤ θ / 2 := fun x hxE ↦ by
    let xe : E := ⟨x, hxE⟩
    let K : ℕ := Kx xe
    have h2K_pos : 0 < 2 * K := h2Kx_pos xe
    let Ω : Set X := H_seq (2 * K)
    have hΩ_open : IsOpen Ω := hH_open_pos h2K_pos
    have hxΩ : x ∈ Ω := (hx_Vx xe).2
    have hΩ_H : Ω ⊆ H := hH0 ▸ hH_anti (Nat.zero_le (2 * K))
    have hfK_C1 : ContDiffOn ℝ 1 (f_seq (2 * K)) Ω := hf_C1_pos h2K_pos
    have hfK_fd_cont : ContinuousOn (fderiv ℝ (f_seq (2 * K))) Ω :=
      (hfK_C1.continuousOn_fderivWithin hΩ_open.uniqueDiffOn le_rfl).congr fun z hz ↦
        (((hfK_C1.differentiableOn one_ne_zero z hz).differentiableAt
          (hΩ_open.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (hΩ_open.uniqueDiffOn z hz)).symm
    let u : X → ℝ := fun z ↦ ‖fderiv ℝ (f_seq (2 * K)) z - T‖
    let v : X → ℝ := fun z ↦
      ‖fderiv ℝ f z + (∑ k ∈ Finset.range (2 * K), φ_seq k z • T_seq k) - T‖ + ζ
    have hu_cont : ContinuousOn u Ω := (hfK_fd_cont.sub continuousOn_const).norm
    have hv_cont : ContinuousOn v Ω := by
      have hsum_cont : ∀ n : ℕ, Continuous fun z ↦ ∑ k ∈ Finset.range n, φ_seq k z • T_seq k := by
        intro n; induction n with
        | zero => simpa using continuous_const
        | succ n ih =>
          have hadd : Continuous fun z ↦
              (∑ k ∈ Finset.range n, φ_seq k z • T_seq k) + φ_seq n z • T_seq n :=
            ih.add ((hγ_cont (n / 2)).smul continuous_const)
          exact hadd.congr fun z ↦ (Finset.sum_range_succ _ n).symm
      exact (((hfderiv_cont.mono hΩ_H).add (hsum_cont (2 * K)).continuousOn).sub
        continuousOn_const).norm.add continuousOn_const
    have hψ_eq_φ : ∀ z ∈ Ω, ∀ k < 2 * K, ψ_seq k z = φ_seq k z := fun z hz k hk ↦ by
      have hz1 : z ∈ H_seq (k + 1) := hH_anti (Nat.succ_le_of_lt hk) hz
      have hz0 : z ∈ H_seq k := hH_anti hk.le hz
      have hbd := (hseq k).2.2.1.2 z
      rw [Set.indicator_of_mem hz1, Set.indicator_of_mem hz0] at hbd
      exact le_antisymm hbd.2 hbd.1
    have hae_uv : ∀ᵐ z ∂(μ.restrict Ω), u z ≤ v z := by
      filter_upwards [ae_restrict_mem hΩ_open.measurableSet,
        ae_restrict_of_ae_restrict_of_subset hΩ_H (hf_der_ae_pos h2K_pos)] with z hzΩ hz_der
      have hsum_eq : (∑ k ∈ Finset.range (2 * K), ψ_seq k z • T_seq k) =
          ∑ k ∈ Finset.range (2 * K), φ_seq k z • T_seq k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hψ_eq_φ z hzΩ k (Finset.mem_range.mp hk)]
      simpa [u, v, hsum_eq] using hz_der T
    have huv_x : u x ≤ v x := le_on_open_of_ae_le hΩ_open hu_cont hv_cont hae_uv x hxΩ
    have heq_x : g =ᶠ[𝓝 x] f_seq (2 * K) :=
      Filter.eventually_of_mem ((hVx_open xe).mem_nhds (hx_Vx xe)) fun y hy ↦ hg_Vx xe hy.1
    have hg_fd_x : fderiv ℝ g x = fderiv ℝ (f_seq (2 * K)) x := heq_x.fderiv_eq
    have hsum_γ_x : ∑ m ∈ Finset.range K, γ m x = 1 :=
      hγ_fin_sum x (hEW₀ hxE) K fun m hm ↦ hγ_zero_Nx xe m hm x (hx_Nx xe)
    have hv_x_le : v x ≤ 2 * ζ := by
      dsimp only [v]
      have hdecomp := bmgame_fderiv_sum_decomp (fderiv ℝ f x) T
        (fun m ↦ fderiv ℝ f (x_seq m)) (fun k ↦ φ_seq k x) K
      have hφ_even : (∑ m ∈ Finset.range K, φ_seq (2 * m) x) = 1 := by
        simpa [φ_seq, Nat.mul_div_right _ zero_lt_two] using hsum_γ_x
      have hφ_odd : (∑ m ∈ Finset.range K, φ_seq (2 * m + 1) x) = 1 := by
        have heq : ∀ m, φ_seq (2 * m + 1) x = γ m x := fun m ↦ by
          dsimp [φ_seq]; rw [show (2 * m + 1) / 2 = m by omega]
        simpa [heq] using hsum_γ_x
      rw [show (∑ k ∈ Finset.range (2 * K), φ_seq k x • T_seq k) =
          ∑ k ∈ Finset.range (2 * K),
            φ_seq k x • (if k % 2 = 0 then -fderiv ℝ f (x_seq (k / 2)) else T) from rfl,
        hdecomp, hφ_even, hφ_odd, sub_self, zero_smul, one_smul, zero_add, add_sub_cancel_left]
      have hP_x : ‖∑ m ∈ Finset.range K,
          φ_seq (2 * m) x • (fderiv ℝ f x - fderiv ℝ f (x_seq m))‖ ≤ ζ :=
        norm_bmgame_error_sum_le (w := fun k ↦ φ_seq k x) (γz := fun m ↦ γ m x) hζ_pos.le
          (fun m ↦ by dsimp only [φ_seq]; exact (hγ_ran _ x).1)
          (fun m ↦ by dsimp only [φ_seq]; rw [Nat.mul_div_right _ zero_lt_two])
          hsum_γ_x.le (hosc_γ x)
      linarith
    rw [hg_fd_x]
    exact huv_x.trans (hv_x_le.trans h2ζ_θ)
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_memU, hδ_approx⟩ :=
    exists_uniform_approx_fderiv_on_compact hEU (hUH.trans hHQ) hE_comp hU_open hg_C1_U
      (half_pos hθ)
  refine ⟨U, g, δ, hU_open, hEU, hUH, hg_lip, hg_C1_U,
    ⟨hδ_pos, hδ_lt.trans (half_lt_self hθ)⟩, hg_dist_f, hδ_memU, fun h hh x hxE y hy ↦ ?_⟩
  have hh' : ∀ z ∈ Q, ‖h z - g z‖ ≤ (θ / 2) * δ / 4 := fun z hz ↦
    (hh z hz).trans_eq (by ring)
  have h1 := hδ_approx h hh' x hxE y hy
  have h2 : ‖(fderiv ℝ g x - T) y‖ ≤ (θ / 2) * δ :=
    ((fderiv ℝ g x - T).le_opNorm y).trans
      (mul_le_mul (hg_fderiv_T x hxE) hy (norm_nonneg y) (half_pos hθ).le)
  have hsplit : h (x + y) - h x - T y =
      (h (x + y) - h x - fderiv ℝ g x y) + (fderiv ℝ g x - T) y := by
    simp only [sub_apply]; abel
  calc
    ‖h (x + y) - h x - T y‖
        ≤ ‖h (x + y) - h x - fderiv ℝ g x y‖ + ‖(fderiv ℝ g x - T) y‖ := by
          rw [hsplit]; exact norm_add_le _ _
    _ ≤ (θ / 2) * δ + (θ / 2) * δ := add_le_add h1 h2
    _ = θ * δ := by ring

end BMGameStep

end Papers.arxiv_2504_04117
