module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Rinne, Yury Nikulin, Marko Mäkelä,
   "On invex functions with same {\eta} in single and multivalued nonsmooth optimization with
   Clarke's subdifferential", arXiv:2502.06479, https://arxiv.org/abs/2502.06479. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Papers.arxiv_2502_06479.Preliminaries
public import Papers.arxiv_2502_06479.Alternatives

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Nonsmooth Invexity, V-Invexity, and Multiobjective Optimality Conditions

Formalization of Section 3 of Rinne, Nikulin, and Mäkelä (`arXiv:2502.06479`):
Clarke invexity of single-valued locally Lipschitz functions, the epigraphical tangent cone
`K_x(u)`, the nonsmooth lemma of alternative, Reiland's characterization of
invexity via stationarity, Pareto and weak Pareto optimality bridges,
V-invexity, and optimality criteria for V-invex vector optimization problems.

## Main declarations

- `Papers.arxiv_2502_06479.IsClarkeInvexWith`,
  `Papers.arxiv_2502_06479.IsClarkeInvex`,
  `Papers.arxiv_2502_06479.isClarkeInvexWith_iff_toReal_clarkeDirDeriv`,
  `Papers.arxiv_2502_06479.ConvexOn.isClarkeInvex`.
- `Papers.arxiv_2502_06479.epigraphicalTangentCone`,
  `Papers.arxiv_2502_06479.clarke_invex_alternative`,
  `Papers.arxiv_2502_06479.isClarkeInvex_iff_stationary_isMinOn`,
  `Papers.arxiv_2502_06479.isClosed_epigraphicalTangentCone_of_contDiffAt`.
- `Papers.arxiv_2502_06479.isParetoOptimal_iff_isEfficient`,
  `Papers.arxiv_2502_06479.isWeaklyParetoOptimal_iff_isWeaklyEfficient`.
- `Papers.arxiv_2502_06479.IsVInvexWith`,
  `Papers.arxiv_2502_06479.IsVInvex`,
  `Papers.arxiv_2502_06479.isVInvexWith_ones_of_common_invex`,
  `Papers.arxiv_2502_06479.isWeaklyEfficient_of_forall_clarkeGradSubdiff_multiplier`,
  `Papers.arxiv_2502_06479.exists_clarkeGradSubdiff_multiplier_of_isWeaklyEfficient`,
  `Papers.arxiv_2502_06479.isEfficient_of_forall_clarkeGradSubdiff_pos_multiplier`.

## Source correspondence

- `main.tex` (`\label{invdef}`, lines 129–136):
  `IsClarkeInvexWith`, `IsClarkeInvex`, `isClarkeInvexWith_iff_toReal_clarkeDirDeriv`,
  `ConvexOn.isClarkeInvex`.
- `main.tex` (`\label{3.1.2}`, lines 195–227): `epigraphicalTangentCone`,
  `clarke_invex_alternative`,
  `isClarkeInvex_iff_stationary_isMinOn`, `isClosed_epigraphicalTangentCone_of_contDiffAt`.
- `main.tex` (`\label{Par}`,
  lines 241–264): `isParetoOptimal_iff_isEfficient`, `isWeaklyParetoOptimal_iff_isWeaklyEfficient`,
  `IsVInvexWith`, `IsVInvex`, `isVInvexWith_ones_of_common_invex`.
- `main.tex` (`\label{thmVinv}`,
  lines 286–328): `isWeaklyEfficient_of_forall_clarkeGradSubdiff_multiplier`,
  `exists_clarkeGradSubdiff_multiplier_of_isWeaklyEfficient`,
  `isEfficient_of_forall_clarkeGradSubdiff_pos_multiplier`.

## Formalization Notes

- In Theorem `\ref{thmVinv}` (lines 287–291) and Theorem `\ref{thmVinvpar}` (lines 324–328),
  the necessity direction (`⇒`) is stated with universal quantification over all subgradient
  selections `ξ^i ∈ ∂ f_i(u)` (and strictly positive multipliers `λ > 0` for Pareto optimality).
  For nonsmooth V-invex functions (e.g. `f_1(x) = x`, `f_2(x) = |x|` at `u = 0`), weak Pareto
  optimality yields existence of a subgradient selection `ξ` and nonzero `λ ≥ 0` with
  `∑ λ_i ξ^i = 0` (`exists_clarkeGradSubdiff_multiplier_of_isWeaklyEfficient`), while the
  sufficiency direction (`⇐`) holds for universal `ξ`
  (`isWeaklyEfficient_of_forall_clarkeGradSubdiff_multiplier`,
  `isEfficient_of_forall_clarkeGradSubdiff_pos_multiplier`).
-/

public section

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2502_06479

/-! ### Single-Valued Clarke Invexity and Reiland's Characterization -/

section SingleValuedInvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Clarke invexity of `f : H → ℝ` with respect to a kernel `η : H → H → H`: for all `x, u : H`
and all `ξ ∈ clarkeGradSubdiff f u`, `⟪ξ, η x u⟫_ℝ ≤ f x - f u`. -/
@[expose] def IsClarkeInvexWith (f : H → ℝ) (η : H → H → H) : Prop :=
  ∀ x u : H, ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, η x u⟫_ℝ ≤ f x - f u

/-- Definitional unfolding of `IsClarkeInvexWith`. -/
theorem isClarkeInvexWith_def (f : H → ℝ) (η : H → H → H) :
    IsClarkeInvexWith f η ↔
      ∀ x u : H, ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, η x u⟫_ℝ ≤ f x - f u := Iff.rfl

/-- Logical characterization of `IsClarkeInvexWith`. -/
@[simp, grind =] theorem isClarkeInvexWith_iff {f : H → ℝ} {η : H → H → H} :
    IsClarkeInvexWith f η ↔
      ∀ x u : H, ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, η x u⟫_ℝ ≤ f x - f u := Iff.rfl

/-- Existence of an invexity kernel `η : H → H → H` for `f : H → ℝ`. -/
@[expose] def IsClarkeInvex (f : H → ℝ) : Prop :=
  ∃ η : H → H → H, IsClarkeInvexWith f η

/-- Definitional unfolding of `IsClarkeInvex`. -/
theorem isClarkeInvex_def (f : H → ℝ) :
    IsClarkeInvex f ↔ ∃ η : H → H → H, IsClarkeInvexWith f η := Iff.rfl

/-- Equivalence between subgradient and generalized directional derivative formulations of
Clarke invexity for locally Lipschitz functions. -/
theorem isClarkeInvexWith_iff_toReal_clarkeDirDeriv [CompleteSpace H] {f : H → ℝ}
    {η : H → H → H} (hf : LocallyLipschitz f) :
    IsClarkeInvexWith f η ↔ ∀ x u : H, (clarkeDirDeriv f u (η x u)).toReal ≤ f x - f u := by
  refine ⟨fun h x u ↦ ?_, fun h x u ξ hξ ↦ ?_⟩
  · obtain ⟨K, hK⟩ := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf u
    rw [hK.clarkeDirDeriv_eq_sSup_inner (η x u)]
    refine csSup_le ?_ ?_
    · obtain ⟨ξ₀, hξ₀⟩ := hK.nonempty_clarkeGradSubdiff
      exact ⟨⟪ξ₀, η x u⟫_ℝ, ξ₀, hξ₀, rfl⟩
    · rintro _ ⟨ξ, hξ, rfl⟩
      exact h x u ξ hξ
  · obtain ⟨K, hK⟩ := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf u
    have hle : (⟪ξ, η x u⟫_ℝ : EReal) ≤ clarkeDirDeriv f u (η x u) :=
      (mem_clarkeGradSubdiff_iff_forall_inner_le.1 hξ) (η x u)
    rw [← hK.coe_toReal_clarkeDirDeriv (η x u)] at hle
    exact (EReal.coe_le_coe_iff.1 hle).trans (h x u)

/-- Every continuous convex function on `H` is Clarke invex with kernel `η x u = x - u`. -/
theorem ConvexOn.isClarkeInvexWith_sub {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) : IsClarkeInvexWith f (fun x u ↦ x - u) := by
  intro x u ξ hξ
  rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf hcont.continuousAt] at hξ
  linarith [hξ x]

/-- Every continuous convex function on `H` is Clarke invex. -/
theorem ConvexOn.isClarkeInvex {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) : IsClarkeInvex f :=
  ⟨fun x u ↦ x - u, ConvexOn.isClarkeInvexWith_sub hf hcont⟩

/-- The epigraphical tangent cone `K_x(u) = ⋃_{λ ≥ 0} (λ ∂ f(u) × {λ (f(x) - f(u))})` in `H × ℝ`
from Eq. `\ref{Contingent coneclosed}`. -/
@[expose] def epigraphicalTangentCone (f : H → ℝ) (x u : H) : Set (H × ℝ) :=
  {p : H × ℝ | ∃ lam ≥ (0 : ℝ), ∃ ξ ∈ clarkeGradSubdiff f u,
    p = (lam • ξ, lam * (f x - f u))}

/-- Definitional unfolding of `epigraphicalTangentCone`. -/
theorem epigraphicalTangentCone_def (f : H → ℝ) (x u : H) :
    epigraphicalTangentCone f x u =
      {p : H × ℝ | ∃ lam ≥ (0 : ℝ), ∃ ξ ∈ clarkeGradSubdiff f u,
        p = (lam • ξ, lam * (f x - f u))} := by
  ext p; rfl

/-- Membership characterization for `epigraphicalTangentCone`. -/
@[simp, grind =] theorem mem_epigraphicalTangentCone_iff {f : H → ℝ} {x u : H} {p : H × ℝ} :
    p ∈ epigraphicalTangentCone f x u ↔
      ∃ lam ≥ (0 : ℝ), ∃ ξ ∈ clarkeGradSubdiff f u, p = (lam • ξ, lam * (f x - f u)) := Iff.rfl

private lemma toReal_clarkeDirDeriv_isConeSublinear {f : H → ℝ} {u : H}
    (hf : IsLocallyLipschitzAt f u) :
    IsConeSublinear (Set.Ici 0) (fun d : H ↦ (clarkeDirDeriv f u d).toReal) := by
  obtain ⟨K, hK⟩ := hf
  have hhom : ∀ a ≥ (0 : ℝ), ∀ d : H,
      (clarkeDirDeriv f u (a • d)).toReal = a * (clarkeDirDeriv f u d).toReal := by
    intro a ha d
    rcases eq_or_lt_of_le ha with rfl | hapos
    · simp [clarkeDirDeriv_zero_right]
    · rw [clarkeDirDeriv_smul_right_of_pos f u d hapos, EReal.toReal_mul, EReal.toReal_coe]
  refine ⟨fun a b ha hb hab d₁ d₂ ↦ ?_, hhom⟩
  simp only [Set.mem_Ici, sub_nonneg]
  calc (clarkeDirDeriv f u (a • d₁ + b • d₂)).toReal
      ≤ (clarkeDirDeriv f u (a • d₁)).toReal + (clarkeDirDeriv f u (b • d₂)).toReal :=
        hK.toReal_clarkeDirDeriv_add_le (a • d₁) (b • d₂)
    _ = a * (clarkeDirDeriv f u d₁).toReal + b * (clarkeDirDeriv f u d₂).toReal := by
        rw [hhom a ha.le d₁, hhom b hb.le d₂]

private lemma toReal_clarkeDirDeriv_continuous {f : H → ℝ} {u : H}
    (hf : IsLocallyLipschitzAt f u) :
    Continuous (fun d : H ↦ (clarkeDirDeriv f u d).toReal) := by
  obtain ⟨K, hK⟩ := hf
  refine Metric.continuous_iff.2 fun d₀ ε hε ↦ ?_
  refine ⟨ε / (K + 1), div_pos hε (by linarith [hK.nonneg]), fun d hd ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hd
  calc |(clarkeDirDeriv f u d).toReal - (clarkeDirDeriv f u d₀).toReal|
      ≤ K * ‖d - d₀‖ := hK.abs_toReal_clarkeDirDeriv_sub_le d d₀
    _ < (K + 1) * (ε / (K + 1)) := by
        have h1 : K * ‖d - d₀‖ ≤ (K + 1) * ‖d - d₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        have h2 : (K + 1) * ‖d - d₀‖ < (K + 1) * (ε / (K + 1)) :=
          mul_lt_mul_of_pos_left hd (by linarith [hK.nonneg])
        linarith
    _ = ε := by field_simp [show K + 1 ≠ 0 by linarith [hK.nonneg]]

private lemma clarkeGradSubdiff_toReal_clarkeDirDeriv_zero {f : H → ℝ} {u : H}
    (hf : IsLocallyLipschitzAt f u) :
    clarkeGradSubdiff (fun d : H ↦ (clarkeDirDeriv f u d).toReal) 0 = clarkeGradSubdiff f u := by
  have hsub := toReal_clarkeDirDeriv_isConeSublinear hf
  have hcont := toReal_clarkeDirDeriv_continuous hf
  have hconv : ConvexOn ℝ Set.univ (fun d : H ↦ (clarkeDirDeriv f u d).toReal) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; simp [hab]
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · simp at hab; simp [hab]
      · have hc := hsub.1 a b ha' hb' hab x y
        simp only [Set.mem_Ici, sub_nonneg] at hc
        exact hc
  rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv hcont.continuousAt]
  ext ξ
  simp only [Set.mem_ofPred_eq, clarkeDirDeriv_zero_right, EReal.toReal_zero, zero_add, sub_zero]
  rw [mem_clarkeGradSubdiff_iff_forall_inner_le]
  obtain ⟨K, hK⟩ := hf
  refine ⟨fun h d ↦ ?_, fun h d ↦ ?_⟩
  · rw [← hK.coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff]
    exact h d
  · have hd := h d
    rw [← hK.coe_toReal_clarkeDirDeriv d] at hd
    exact EReal.coe_le_coe_iff.1 hd

/-- Nonsmooth lemma of alternative: for a locally Lipschitz function
`f : H → ℝ` on a finite-dimensional real Hilbert space and `x, u : H` such that
`epigraphicalTangentCone f x u` is closed, either there exists `d : H` satisfying
`∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, d⟫_ℝ ≤ f x - f u` (equivalently
`(clarkeDirDeriv f u d).toReal ≤ f x - f u`), or `(0, -1) ∈ epigraphicalTangentCone f x u`,
and never both. -/
theorem clarke_invex_alternative [FiniteDimensional ℝ H] {f : H → ℝ}
    (hf : LocallyLipschitz f) (x u : H)
    (hclosed : IsClosed (epigraphicalTangentCone f x u)) :
    Xor (∃ d : H, ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, d⟫_ℝ ≤ f x - f u)
      ((0, -1) ∈ epigraphicalTangentCone f x u) := by
  have hfu : IsLocallyLipschitzAt f u :=
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf u
  have hS : IsClosedConvexCone (Set.Ici (0 : ℝ)) :=
    ⟨le_rfl, convex_Ici 0, isClosed_Ici, fun c hc y hy ↦ mul_nonneg hc hy⟩
  have hcg := craven_glover_alternative hS (toReal_clarkeDirDeriv_isConeSublinear hfu)
    (toReal_clarkeDirDeriv_continuous hfu) (f x - f u)
  rw [dualRay_Ici, clarkeGradSubdiff_toReal_clarkeDirDeriv_zero hfu] at hcg
  have hunion : (⋃ lam ∈ Set.Ici (0 : ℝ), (lam • clarkeGradSubdiff f u) ×ˢ {lam * (f x - f u)}) =
      epigraphicalTangentCone f x u := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_prod, Set.mem_smul_set,
      Set.mem_singleton_iff, mem_epigraphicalTangentCone_iff]
    refine ⟨fun ⟨lam, hlam, ⟨ξ, hξ, hweq⟩, hreq⟩ ↦
      ⟨lam, hlam, ξ, hξ, Prod.ext hweq.symm hreq⟩,
      fun ⟨lam, hlam, ξ, hξ, hp⟩ ↦
      ⟨lam, hlam, ⟨ξ, hξ, (congr_arg Prod.fst hp).symm⟩, congr_arg Prod.snd hp⟩⟩
  rw [hunion, hclosed.closure_eq] at hcg
  have hex : (∃ d : H, -(clarkeDirDeriv f u d).toReal + (f x - f u) ∈ Set.Ici (0 : ℝ)) ↔
      (∃ d : H, ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, d⟫_ℝ ≤ f x - f u) := by
    refine exists_congr fun d ↦ ?_
    simp only [Set.mem_Ici, sub_nonneg, neg_add_eq_sub]
    obtain ⟨K, hK⟩ := hfu
    refine ⟨fun h ξ hξ ↦ ?_, fun h ↦ ?_⟩
    · have hle : (⟪ξ, d⟫_ℝ : EReal) ≤ clarkeDirDeriv f u d :=
        (mem_clarkeGradSubdiff_iff_forall_inner_le.1 hξ) d
      rw [← hK.coe_toReal_clarkeDirDeriv d] at hle
      exact (EReal.coe_le_coe_iff.1 hle).trans h
    · rw [hK.clarkeDirDeriv_eq_sSup_inner d]
      refine csSup_le ?_ ?_
      · obtain ⟨ξ₀, hξ₀⟩ := hK.nonempty_clarkeGradSubdiff
        exact ⟨⟪ξ₀, d⟫_ℝ, ξ₀, hξ₀, rfl⟩
      · rintro _ ⟨ξ, hξ, rfl⟩
        exact h ξ hξ
  rwa [hex] at hcg

/-- Reiland's characterization of nonsmooth invexity: assuming
`epigraphicalTangentCone f x u` is closed for all `x, u : H`, a locally Lipschitz function
`f : H → ℝ` on a finite-dimensional real Hilbert space is Clarke invex if and only if every
stationary point (`(0 : H) ∈ clarkeGradSubdiff f u`) is a global minimum of `f`. -/
theorem isClarkeInvex_iff_stationary_isMinOn [FiniteDimensional ℝ H] {f : H → ℝ}
    (hf : LocallyLipschitz f) (hclosed : ∀ x u : H, IsClosed (epigraphicalTangentCone f x u)) :
    IsClarkeInvex f ↔ ∀ u : H, (0 : H) ∈ clarkeGradSubdiff f u → IsMinOn f Set.univ u := by
  refine ⟨fun ⟨η, hη⟩ u hu x _ ↦ ?_, fun hstat ↦ ?_⟩
  · have h := hη x u 0 hu
    rw [inner_zero_left] at h
    exact sub_nonneg.1 h
  · have hex : ∀ p : H × H, ∃ d : H, ∀ ξ ∈ clarkeGradSubdiff f p.2, ⟪ξ, d⟫_ℝ ≤ f p.1 - f p.2 := by
      rintro ⟨x, u⟩
      have halt := clarke_invex_alternative hf x u (hclosed x u)
      rw [xor_iff_iff_not] at halt
      by_cases hex1 : ∃ d : H, ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, d⟫_ℝ ≤ f x - f u
      · exact hex1
      · exfalso
        have hcone := halt.not_left.1 hex1
        rw [mem_epigraphicalTangentCone_iff] at hcone
        rcases hcone with ⟨lam, hlam, ξ, hξ, hpair⟩
        simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨hlamξ, hlamf⟩
        have hlam_ne : lam ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hlamf
          linarith
        have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam_ne)
        have hξ0 : ξ = 0 := (smul_eq_zero.1 hlamξ.symm).resolve_left hlam_ne
        have hmin : f u ≤ f x := hstat u (hξ0 ▸ hξ) (Set.mem_univ x)
        have hf_neg : f x - f u < 0 := by
          have : lam * (f x - f u) < 0 := by linarith
          exact (mul_neg_iff.1 this).resolve_right (fun h ↦ by linarith) |>.2
        linarith
    choose η hη using hex
    exact ⟨fun x u ↦ η (x, u), fun x u ξ hξ ↦ hη (x, u) ξ hξ⟩

/-- Remark at lines 205–207: if `f : H → ℝ` is continuously differentiable (`C^1`) at `u`, then
`epigraphicalTangentCone f x u` is a closed half-line in `H × ℝ` for every `x : H`. -/
theorem isClosed_epigraphicalTangentCone_of_contDiffAt [CompleteSpace H] {f : H → ℝ} {u : H}
    (hf : ContDiffAt ℝ 1 f u) (x : H) :
    IsClosed (epigraphicalTangentCone f x u) := by
  have hsub : clarkeGradSubdiff f u = {gradient f u} :=
    contDiffAt_clarkeGradSubdiff_eq_singleton hf
  let v : H × ℝ := (gradient f u, f x - f u)
  have heq : epigraphicalTangentCone f x u = (fun lam : ℝ ↦ lam • v) '' Set.Ici (0 : ℝ) := by
    ext q
    simp only [mem_epigraphicalTangentCone_iff, hsub, Set.mem_singleton_iff, Set.mem_image,
      Set.mem_Ici, v, Prod.smul_mk, smul_eq_mul]
    refine ⟨fun ⟨lam, hlam, ξ, hξ, hq⟩ ↦ ⟨lam, hlam, hξ ▸ hq.symm⟩,
      fun ⟨lam, hlam, hq⟩ ↦ ⟨lam, hlam, gradient f u, rfl, hq.symm⟩⟩
  rw [heq]
  by_cases hv : v = 0
  · have himg : (fun lam : ℝ ↦ lam • v) '' Set.Ici (0 : ℝ) = {0} := by
      ext q
      simp [hv]
    rw [himg]
    exact isClosed_singleton
  · rw [← isSeqClosed_iff_isClosed]
    rintro uSeq q huSeq hlim
    choose lam hlam hlam_eq using huSeq
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hlim' : Tendsto (fun k ↦ lam k • v) atTop (𝓝 q) :=
      hlim.congr fun k ↦ (hlam_eq k).symm
    have hnorm_lim : Tendsto (fun k ↦ ‖lam k • v‖) atTop (𝓝 ‖q‖) :=
      (continuous_norm.tendsto q).comp hlim'
    have hlam_lim : Tendsto lam atTop (𝓝 (‖q‖ / ‖v‖)) := by
      have h1 : Tendsto (fun k ↦ (lam k * ‖v‖) / ‖v‖) atTop (𝓝 (‖q‖ / ‖v‖)) :=
        (hnorm_lim.congr fun k ↦ by rw [norm_smul, Real.norm_of_nonneg (hlam k)]).div_const ‖v‖
      exact h1.congr fun k ↦ mul_div_cancel_right₀ (lam k) hv_norm.ne'
    have hq_eq : (‖q‖ / ‖v‖) • v = q :=
      tendsto_nhds_unique (hlam_lim.smul_const v) hlim'
    exact ⟨‖q‖ / ‖v‖, div_nonneg (norm_nonneg q) hv_norm.le, hq_eq⟩

end SingleValuedInvexity

/-! ### Pareto Optimality and V-Invexity -/

section VectorInvexity

/-- Equivalence between the paper's Pareto optimality condition and
`Multiobjective.IsEfficient Set.univ`. -/
theorem isParetoOptimal_iff_isEfficient {H ι : Type*} (F : H → ι → ℝ) (xStar : H) :
    (¬ ∃ x : H, (∀ i : ι, F x i ≤ F xStar i) ∧ ∃ i : ι, F x i < F xStar i) ↔
      IsEfficient Set.univ F xStar := by
  rw [isEfficient_iff_forall_lt]
  simp only [Set.mem_univ, true_and, forall_true_left, not_exists, not_and]

/-- Equivalence between the paper's weak Pareto optimality condition and
`Multiobjective.IsWeaklyEfficient Set.univ`. -/
theorem isWeaklyParetoOptimal_iff_isWeaklyEfficient {H ι : Type*} (F : H → ι → ℝ) (xStar : H) :
    (¬ ∃ x : H, ∀ i : ι, F x i < F xStar i) ↔
      IsWeaklyEfficient Set.univ F xStar := by
  rw [isWeaklyEfficient_univ_iff]
  simp only [stronglyDominates_iff, not_exists]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- V-invexity of `F : H → ι → ℝ` with respect to positive weight functions
`β : ι → H → H → ℝ` and kernel `η : H → H → H`. -/
@[expose] def IsVInvexWith {ι : Type*} (F : H → ι → ℝ) (β : ι → H → H → ℝ) (η : H → H → H) : Prop :=
  (∀ i x u, 0 < β i x u) ∧
    ∀ x u : H, ∀ i : ι, ∀ ξ ∈ clarkeGradSubdiff (fun z ↦ F z i) u,
      β i x u * ⟪ξ, η x u⟫_ℝ ≤ F x i - F u i

/-- Definitional unfolding of `IsVInvexWith`. -/
theorem isVInvexWith_def {ι : Type*} (F : H → ι → ℝ) (β : ι → H → H → ℝ) (η : H → H → H) :
    IsVInvexWith F β η ↔
      (∀ i x u, 0 < β i x u) ∧
        ∀ x u : H, ∀ i : ι, ∀ ξ ∈ clarkeGradSubdiff (fun z ↦ F z i) u,
          β i x u * ⟪ξ, η x u⟫_ℝ ≤ F x i - F u i := Iff.rfl

/-- Existence of positive weight functions `β` and kernel `η` making `F` V-invex. -/
@[expose] def IsVInvex {ι : Type*} (F : H → ι → ℝ) : Prop :=
  ∃ (β : ι → H → H → ℝ) (η : H → H → H), IsVInvexWith F β η

/-- A family of functions `F : H → ι → ℝ` whose components are all Clarke invex with respect to
the same kernel `η` is V-invex with unit weights `β i x u = 1`. -/
theorem isVInvexWith_ones_of_common_invex {ι : Type*} {F : H → ι → ℝ} {η : H → H → H}
    (h : ∀ i : ι, IsClarkeInvexWith (fun z ↦ F z i) η) :
    IsVInvexWith F (fun _ _ _ ↦ 1) η :=
  ⟨fun _ _ _ ↦ zero_lt_one, fun x u i ξ hξ ↦ by simpa using h i x u ξ hξ⟩

/-- Sufficiency of the multiplier condition for weak Pareto optimality (`\label{thmVinv}`, `⇐`):
if `F : H → Fin p → ℝ` is V-invex with locally Lipschitz components and for every choice of
subgradients `ξ i ∈ clarkeGradSubdiff (fun z ↦ F z i) u` there exists `lam : Fin p → ℝ` with
`0 ≤ lam`, `lam ≠ 0`, and `∑ i, lam i • ξ i = 0`, then `u` is weakly Pareto optimal. -/
theorem isWeaklyEfficient_of_forall_clarkeGradSubdiff_multiplier [CompleteSpace H] {p : ℕ}
    {F : H → Fin p → ℝ} {β : Fin p → H → H → ℝ} {η : H → H → H}
    (hvinv : IsVInvexWith F β η) (hllc : ∀ i : Fin p, LocallyLipschitz (fun z ↦ F z i))
    (u : H)
    (hmult : ∀ ξ : Fin p → H, (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (fun z ↦ F z i) u) →
      ∃ lam : Fin p → ℝ, 0 ≤ lam ∧ lam ≠ 0 ∧ ∑ i : Fin p, lam i • ξ i = 0) :
    IsWeaklyEfficient Set.univ F u := by
  rw [← isWeaklyParetoOptimal_iff_isWeaklyEfficient]
  rintro ⟨xStar, hxStar⟩
  have hex_sub : ∀ i : Fin p, ∃ g : H, g ∈ clarkeGradSubdiff (fun z ↦ F z i) u := by
    intro i
    exact (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hllc i) u).nonempty_clarkeGradSubdiff
  choose ξ hξ using hex_sub
  obtain ⟨lam, hlam0, hlam_ne, hsum⟩ := hmult ξ hξ
  have hex_pos : ∃ i₀ : Fin p, 0 < lam i₀ := by
    by_contra hall
    push Not at hall
    exact hlam_ne (funext fun i ↦ le_antisymm (hall i) (hlam0 i))
  obtain ⟨i₀, hi₀⟩ := hex_pos
  have hinner_neg : ∀ i : Fin p, ⟪ξ i, η xStar u⟫_ℝ < 0 := by
    intro i
    have h1 := hvinv.2 xStar u i (ξ i) (hξ i)
    have hβ : 0 < β i xStar u := hvinv.1 i xStar u
    have hdiff : F xStar i - F u i < 0 := sub_neg.2 (hxStar i)
    have hmul_neg : β i xStar u * ⟪ξ i, η xStar u⟫_ℝ < 0 := lt_of_le_of_lt h1 hdiff
    exact (mul_neg_iff.1 hmul_neg).resolve_right (fun h ↦ by linarith) |>.2
  have hsum_le : ∑ i : Fin p, lam i * ⟪ξ i, η xStar u⟫_ℝ ≤ lam i₀ * ⟪ξ i₀, η xStar u⟫_ℝ := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ ({i₀} : Finset (Fin p)))
      (fun i _ _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam0 i) (hinner_neg i).le)
    simpa using h1
  have hterm_neg : lam i₀ * ⟪ξ i₀, η xStar u⟫_ℝ < 0 := mul_neg_of_pos_of_neg hi₀ (hinner_neg i₀)
  have hsum_zero : ∑ i : Fin p, lam i * ⟪ξ i, η xStar u⟫_ℝ = 0 := by
    have h0 : ⟪∑ i : Fin p, lam i • ξ i, η xStar u⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
    simpa [sum_inner, real_inner_smul_left] using h0
  linarith

private lemma isCompact_convexHull_of_finiteDimensional [FiniteDimensional ℝ H]
    {S : Set H} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let d : ℕ := Module.finrank ℝ H
  let Δ : Set (Fin (d + 1) → ℝ) :=
    {w | (∀ j : Fin (d + 1), 0 ≤ w j) ∧ ∑ j : Fin (d + 1), w j = 1}
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed (⋂ j : Fin (d + 1), {w : Fin (d + 1) → ℝ | 0 ≤ w j}) :=
      isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {w : Fin (d + 1) → ℝ | ∑ j : Fin (d + 1), w j = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have heqΔ : Δ = (⋂ j : Fin (d + 1), {w : Fin (d + 1) → ℝ | 0 ≤ w j}) ∩
        {w : Fin (d + 1) → ℝ | ∑ j : Fin (d + 1), w j = 1} := by
      ext w; simp [Δ]
    exact heqΔ ▸ h1.inter h2
  have hΔ_bdd : Bornology.IsBounded Δ := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (d + 1) → ℝ)]
    refine ⟨1, fun w hw ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [Real.norm_of_nonneg (hw.1 j)]
    calc w j ≤ ∑ k : Fin (d + 1), w k := Finset.single_le_sum (fun k _ ↦ hw.1 k) (Finset.mem_univ j)
      _ = 1 := hw.2
  have hΔ_comp : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
  let K : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → H)) := Δ ×ˢ Set.pi Set.univ (fun _ ↦ S)
  have hK_comp : IsCompact K := hΔ_comp.prod (isCompact_univ_pi fun _ ↦ hS)
  let Φ : (Fin (d + 1) → ℝ) × (Fin (d + 1) → H) → H := fun p ↦ ∑ j : Fin (d + 1), p.1 j • p.2 j
  have hΦ_cont : Continuous Φ := by fun_prop
  have heq : convexHull ℝ S = Φ '' K := by
    ext x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨ι, hfin, z, w, hzS, hind, hwpos, hwsum, hcomb⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hne_ι : Nonempty ι := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        simp [Finset.univ_eq_empty] at hwsum
      obtain ⟨i₀⟩ := hne_ι
      have : Nonempty ι := ⟨i₀⟩
      have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ z i₀).1 hind
      have hcard_sub : Fintype.card {i : ι // ¬ i = i₀} ≤ d := hlin.fintype_card_le_finrank
      have hcard_le : Fintype.card ι ≤ d + 1 := by
        have h1 : Fintype.card {i : ι // ¬ i = i₀} =
            Fintype.card ι - Fintype.card {i : ι // i = i₀} :=
          Fintype.card_subtype_compl (fun i : ι ↦ i = i₀)
        have h2 : Fintype.card {i : ι // i = i₀} = 1 := Fintype.card_unique
        have h3 : 1 ≤ Fintype.card ι := Fintype.card_pos
        omega
      let e : ι ↪ Fin (d + 1) :=
        (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard_le)
      let w' : Fin (d + 1) → ℝ := fun j ↦
        if hj : ∃ i : ι, e i = j then w (Classical.choose hj) else 0
      let z' : Fin (d + 1) → H := fun j ↦
        if hj : ∃ i : ι, e i = j then z (Classical.choose hj) else x₀
      have hw'_apply : ∀ i : ι, w' (e i) = w i := by
        intro i
        have hj : ∃ i' : ι, e i' = e i := ⟨i, rfl⟩
        simp only [w', hj, ↓reduceDIte]
        congr 1
        exact e.injective (Classical.choose_spec hj)
      have hz'_apply : ∀ i : ι, z' (e i) = z i := by
        intro i
        have hj : ∃ i' : ι, e i' = e i := ⟨i, rfl⟩
        simp only [z', hj, ↓reduceDIte]
        congr 1
        exact e.injective (Classical.choose_spec hj)
      refine ⟨(w', z'), ⟨⟨fun j ↦ ?_, ?_⟩, fun j _ ↦ ?_⟩, ?_⟩
      · dsimp only [w']
        split_ifs with hj
        · exact (hwpos _).le
        · exact le_rfl
      · calc ∑ j : Fin (d + 1), w' j
            = ∑ j ∈ (Finset.univ : Finset ι).map e, w' j := by
                refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_).symm
                simp only [Finset.mem_map, Finset.mem_univ, true_and] at hjnot
                simp [w', hjnot]
          _ = ∑ i : ι, w' (e i) := Finset.sum_map Finset.univ e w'
          _ = ∑ i : ι, w i := Finset.sum_congr rfl fun i _ ↦ hw'_apply i
          _ = 1 := hwsum
      · dsimp only [z']
        split_ifs with hj
        · exact hzS ⟨Classical.choose hj, rfl⟩
        · exact hx₀
      · dsimp only [Φ]
        calc ∑ j : Fin (d + 1), w' j • z' j
            = ∑ j ∈ (Finset.univ : Finset ι).map e, w' j • z' j := by
                refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_).symm
                simp only [Finset.mem_map, Finset.mem_univ, true_and] at hjnot
                simp [w', hjnot]
          _ = ∑ i : ι, w' (e i) • z' (e i) := Finset.sum_map Finset.univ e (fun j ↦ w' j • z' j)
          _ = ∑ i : ι, w i • z i := Finset.sum_congr rfl fun i _ ↦ by
                rw [hw'_apply i, hz'_apply i]
          _ = x := hcomb
    · rintro ⟨⟨w', z'⟩, ⟨⟨hw'0, hw'sum⟩, hz'S⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun j _ ↦ hw'0 j) hw'sum
        (fun j _ ↦ subset_convexHull ℝ S (hz'S j (Set.mem_univ j)))
  rw [heq]
  exact hK_comp.image hΦ_cont

/-- Necessity of the multiplier condition for weak Pareto optimality (`\label{thmVinv}`, `⇒`):
if `u` is weakly Pareto optimal for a componentwise locally Lipschitz map
`F : H → Fin p → ℝ` (`[NeZero p]`) on a finite-dimensional real Hilbert space, then there exist
subgradients `ξ i ∈ clarkeGradSubdiff (fun z ↦ F z i) u` and multipliers `lam : Fin p → ℝ` with
`0 ≤ lam`, `lam ≠ 0`, and `∑ i, lam i • ξ i = 0`. -/
theorem exists_clarkeGradSubdiff_multiplier_of_isWeaklyEfficient [FiniteDimensional ℝ H]
    {p : ℕ} [NeZero p] {F : H → Fin p → ℝ}
    (hllc : ∀ i : Fin p, LocallyLipschitz (fun z ↦ F z i))
    {u : H} (hwpar : IsWeaklyEfficient Set.univ F u) :
    ∃ (ξ : Fin p → H) (lam : Fin p → ℝ),
      (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (fun z ↦ F z i) u) ∧
        0 ≤ lam ∧ lam ≠ 0 ∧ ∑ i : Fin p, lam i • ξ i = 0 := by
  classical
  let S : Set H := ⋃ i : Fin p, clarkeGradSubdiff (fun z ↦ F z i) u
  let C : Set H := convexHull ℝ S
  have hS_comp : IsCompact S := by
    refine isCompact_iUnion fun i ↦ ?_
    obtain ⟨K, hK⟩ := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hllc i) u
    exact hK.isCompact_clarkeGradSubdiff
  have hC_comp : IsCompact C := isCompact_convexHull_of_finiteDimensional hS_comp
  by_cases h0C : (0 : H) ∈ C
  · dsimp only [C] at h0C
    rw [convexHull_eq] at h0C
    rcases h0C with ⟨ι, t, w, z, hw0, hwsum, hzS, hcomb⟩
    have hex_i : ∀ k ∈ t, ∃ i : Fin p, z k ∈ clarkeGradSubdiff (fun x ↦ F x i) u := by
      intro k hk
      simpa [S, Set.mem_iUnion] using hzS k hk
    choose idx hidx using hex_i
    let P : Fin p → ι → Prop := fun i k ↦ if hk : k ∈ t then idx k hk = i else False
    have hpart_real : ∑ i : Fin p, ∑ k ∈ t.filter (P i), w k = ∑ k ∈ t, w k := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [P, hk]
    have hpart_vec : ∑ i : Fin p, ∑ k ∈ t.filter (P i), w k • z k = ∑ k ∈ t, w k • z k := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [P, hk]
    let lam : Fin p → ℝ := fun i ↦ ∑ k ∈ t.filter (P i), w k
    have hlam0 : 0 ≤ lam := fun i ↦
      Finset.sum_nonneg fun k _ ↦ hw0 k (Finset.mem_of_mem_filter k ‹_›)
    have hlam_sum : ∑ i : Fin p, lam i = 1 := by
      calc ∑ i : Fin p, lam i
          = ∑ i : Fin p, ∑ k ∈ t.filter (P i), w k := rfl
        _ = ∑ k ∈ t, w k := hpart_real
        _ = 1 := hwsum
    have hlam_ne : lam ≠ 0 := by
      intro h0
      have h0_at : lam (0 : Fin p) = 0 := congr_fun h0 (0 : Fin p)
      have hsum0 : ∑ i : Fin p, lam i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [h0]; rfl
      linarith [h0_at]
    have hex_sub : ∀ i : Fin p, ∃ g : H, g ∈ clarkeGradSubdiff (fun z ↦ F z i) u := fun i ↦
      (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hllc i) u).nonempty_clarkeGradSubdiff
    choose ξ₀ hξ₀ using hex_sub
    let ξ : Fin p → H := fun i ↦
      if hli : lam i = 0 then ξ₀ i
      else (lam i)⁻¹ • ∑ k ∈ t.filter (P i), w k • z k
    have hξ_mem : ∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (fun z ↦ F z i) u := by
      intro i
      dsimp only [ξ]
      split_ifs with hli
      · exact hξ₀ i
      · have hcvx := convex_clarkeGradSubdiff (fun z ↦ F z i) u
        have hli_pos : 0 < lam i := lt_of_le_of_ne (hlam0 i) (Ne.symm hli)
        have hmem := hcvx.sum_mem (t := t.filter (P i))
          (w := fun k ↦ w k / lam i) (z := z)
          (fun k hk ↦ div_nonneg (hw0 k (Finset.mem_of_mem_filter k hk)) hli_pos.le)
          (by
            rw [← Finset.sum_div]
            exact div_self hli)
          (fun k hk ↦ by
            have hkt : k ∈ t := Finset.mem_of_mem_filter k hk
            have hif := (Finset.mem_filter.1 hk).2
            simp only [P, hkt, ↓reduceDIte] at hif
            exact hif ▸ hidx k hkt)
        convert hmem using 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [div_eq_inv_mul, mul_smul]
    refine ⟨ξ, lam, hξ_mem, hlam0, hlam_ne, ?_⟩
    have hsum_eq : ∑ i : Fin p, lam i • ξ i = t.centerMass w z := by
      rw [Finset.centerMass_eq_of_sum_1 t z hwsum]
      calc ∑ i : Fin p, lam i • ξ i
          = ∑ i : Fin p, ∑ k ∈ t.filter (P i), w k • z k := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [ξ]
              split_ifs with hli
              · rw [hli, zero_smul]
                symm
                refine Finset.sum_eq_zero fun k hk ↦ ?_
                have hwk0 : w k = 0 := by
                  have hle : w k ≤ lam i := Finset.single_le_sum
                    (fun j hj ↦ hw0 j (Finset.mem_of_mem_filter j hj)) hk
                  linarith [hw0 k (Finset.mem_of_mem_filter k hk)]
                simp [hwk0]
              · rw [smul_smul, mul_inv_cancel₀ hli, one_smul]
        _ = ∑ k ∈ t, w k • z k := hpart_vec
    rw [hsum_eq, hcomb]
  · exfalso
    obtain ⟨L, α, hL0, hLC⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ S) hC_comp.isClosed h0C
    let d : H := -(InnerProductSpace.toDual ℝ H).symm L
    have hd_spec : ∀ g : H, L g = -⟪g, d⟫_ℝ := fun g ↦ by
      dsimp only [d]
      rw [inner_neg_right, real_inner_comm, InnerProductSpace.toDual_symm_apply, neg_neg]
    rw [hd_spec, inner_zero_left, neg_zero] at hL0
    have hdir_lt : ∀ i : Fin p, (clarkeDirDeriv (fun z ↦ F z i) u d).toReal < 0 := by
      intro i
      obtain ⟨K, hK⟩ := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hllc i) u
      rw [hK.clarkeDirDeriv_eq_sSup_inner d]
      have hne : ((fun g ↦ ⟪g, d⟫_ℝ) '' clarkeGradSubdiff (fun z ↦ F z i) u).Nonempty := by
        obtain ⟨g, hg⟩ := hK.nonempty_clarkeGradSubdiff
        exact ⟨⟪g, d⟫_ℝ, g, hg, rfl⟩
      have hsup_le : sSup ((fun g ↦ ⟪g, d⟫_ℝ) '' clarkeGradSubdiff (fun z ↦ F z i) u) ≤ -α := by
        refine csSup_le hne ?_
        rintro _ ⟨g, hg, rfl⟩
        have hgC : g ∈ C := subset_convexHull ℝ S (Set.mem_iUnion.2 ⟨i, hg⟩)
        have h1 := hLC g hgC
        rw [hd_spec] at h1
        linarith
      linarith
    have hev : ∀ i : Fin p, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), F (u + t • d) i < F u i := by
      intro i
      obtain ⟨K, hK⟩ := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hllc i) u
      have hlt_ereal : clarkeDirDeriv (fun z ↦ F z i) u d < 0 := by
        rw [← hK.coe_toReal_clarkeDirDeriv d]
        exact EReal.coe_neg'.2 (hdir_lt i)
      rw [clarkeDirDeriv_def, Filter.limsup_eq] at hlt_ereal
      have hnot : ¬ ∀ a : EReal, (∀ᶠ q : H × ℝ in 𝓝 u ×ˢ 𝓝[>] (0 : ℝ),
          (((F (q.1 + q.2 • d) i - F q.1 i) / q.2 : ℝ) : EReal) ≤ a) → 0 ≤ a := by
        intro hall
        exact not_lt_of_ge (le_sInf hall) hlt_ereal
      push Not at hnot
      obtain ⟨a, ha_ev, ha_neg⟩ := hnot
      obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 ha_ev
      have huU : u ∈ U := mem_of_mem_nhds hU
      refine Filter.eventually_of_mem (Filter.inter_mem hV self_mem_nhdsWithin) ?_
      rintro t ⟨htV, (htpos : 0 < t)⟩
      have hmem := hUV (Set.mk_mem_prod huU htV)
      change (((F (u + t • d) i - F u i) / t : ℝ) : EReal) ≤ a at hmem
      have hlt_coe : (((F (u + t • d) i - F u i) / t : ℝ) : EReal) < 0 := lt_of_le_of_lt hmem ha_neg
      have hdiv_neg : (F (u + t • d) i - F u i) / t < 0 := EReal.coe_neg'.1 hlt_coe
      have hsub_neg : F (u + t • d) i - F u i < 0 := (div_neg_iff.1 hdiv_neg).resolve_left
        (fun h ↦ by linarith [h.2]) |>.1
      linarith
    have hall_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i : Fin p, F (u + t • d) i < F u i :=
      Filter.eventually_all.2 hev
    obtain ⟨t, ht⟩ := hall_ev.exists
    rw [← isWeaklyParetoOptimal_iff_isWeaklyEfficient] at hwpar
    exact hwpar ⟨u + t • d, ht⟩

/-- Sufficiency of the strictly positive multiplier condition for Pareto optimality
(`\label{thmVinvpar}`, `⇐`): if `F : H → Fin p → ℝ` is V-invex with locally Lipschitz components
and for every choice of subgradients `ξ i ∈ clarkeGradSubdiff (fun z ↦ F z i) u` there exists
`lam : Fin p → ℝ` with `∀ i, 0 < lam i` and `∑ i, lam i • ξ i = 0`, then `u` is Pareto optimal. -/
theorem isEfficient_of_forall_clarkeGradSubdiff_pos_multiplier [CompleteSpace H] {p : ℕ}
    {F : H → Fin p → ℝ} {β : Fin p → H → H → ℝ} {η : H → H → H}
    (hvinv : IsVInvexWith F β η) (hllc : ∀ i : Fin p, LocallyLipschitz (fun z ↦ F z i))
    (u : H)
    (hmult : ∀ ξ : Fin p → H, (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (fun z ↦ F z i) u) →
      ∃ lam : Fin p → ℝ, (∀ i : Fin p, 0 < lam i) ∧ ∑ i : Fin p, lam i • ξ i = 0) :
    IsEfficient Set.univ F u := by
  rw [← isParetoOptimal_iff_isEfficient]
  rintro ⟨xStar, hx_le, i₀, hx_lt⟩
  have hex_sub : ∀ i : Fin p, ∃ g : H, g ∈ clarkeGradSubdiff (fun z ↦ F z i) u := fun i ↦
    (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hllc i) u).nonempty_clarkeGradSubdiff
  choose ξ hξ using hex_sub
  obtain ⟨lam, hlam_pos, hsum⟩ := hmult ξ hξ
  have hinner_le : ∀ i : Fin p, ⟪ξ i, η xStar u⟫_ℝ ≤ 0 := by
    intro i
    have h1 := hvinv.2 xStar u i (ξ i) (hξ i)
    have hβ : 0 < β i xStar u := hvinv.1 i xStar u
    have hdiff : F xStar i - F u i ≤ 0 := sub_nonpos.2 (hx_le i)
    have hmul_le : β i xStar u * ⟪ξ i, η xStar u⟫_ℝ ≤ 0 := h1.trans hdiff
    exact nonpos_of_mul_nonpos_right hmul_le hβ
  have hinner_i₀ : ⟪ξ i₀, η xStar u⟫_ℝ < 0 := by
    have h1 := hvinv.2 xStar u i₀ (ξ i₀) (hξ i₀)
    have hβ : 0 < β i₀ xStar u := hvinv.1 i₀ xStar u
    have hdiff : F xStar i₀ - F u i₀ < 0 := sub_neg.2 hx_lt
    have hmul_neg : β i₀ xStar u * ⟪ξ i₀, η xStar u⟫_ℝ < 0 := lt_of_le_of_lt h1 hdiff
    exact (mul_neg_iff.1 hmul_neg).resolve_right (fun h ↦ by linarith) |>.2
  have hsum_le : ∑ i : Fin p, lam i * ⟪ξ i, η xStar u⟫_ℝ ≤ lam i₀ * ⟪ξ i₀, η xStar u⟫_ℝ := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ ({i₀} : Finset (Fin p)))
      (fun i _ _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_pos i).le (hinner_le i))
    simpa using h1
  have hterm_neg : lam i₀ * ⟪ξ i₀, η xStar u⟫_ℝ < 0 := mul_neg_of_pos_of_neg (hlam_pos i₀) hinner_i₀
  have hsum_zero : ∑ i : Fin p, lam i * ⟪ξ i, η xStar u⟫_ℝ = 0 := by
    have h0 : ⟪∑ i : Fin p, lam i • ξ i, η xStar u⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
    simpa [sum_inner, real_inner_smul_left] using h0
  linarith

end VectorInvexity

end Papers.arxiv_2502_06479
