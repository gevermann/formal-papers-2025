module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Antoine Girard, Thiago
   Alves Lima, "Exploiting Over-Approximation Errors as Preview Information for Nonlinear
   Control", arXiv:2511.03577, https://arxiv.org/abs/2511.03577. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03577.Defs
public import Mathlib.Analysis.Convex.Basic
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Optimization.IntegerProgramming.Basic

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Existence, Tractable Concretization, and Closed-Loop Safety of Informed Policies

Over-approximation soundness, topological existence via Brouwer's fixed-point theorem (in input
space, dual error space, and homeomorphic images of convex sets), closed-form concretization for
systems with shared input dependency, convex and linear program characterizations for input-affine
systems with error-affine policies, and closed-loop trajectory over-approximation and safety
transfer.

## Main declarations

* `Papers.«arxiv-2511.03577».thm_overapproximation`: Concretized informed policies satisfy
  $f(x, u) \in \{ F(x, \pi(x, \bar{e}), \bar{e}) \mid \bar{e} \in \mathcal{E} \}$.
* `Papers.«arxiv-2511.03577».brouwer_fixedPoint`,
  `Papers.«arxiv-2511.03577».brouwer_fixedPoint_of_homeomorph`: Brouwer fixed-point theorem on
  nonempty compact convex subsets of $\mathbb{R}^n$ and on sets homeomorphic to them.
* `Papers.«arxiv-2511.03577».thm_existence`,
  `Papers.«arxiv-2511.03577».thm_existence_homeomorph`: Existence of concretization solutions
  when $\mathcal{U}$ is compact convex or homeomorphic to a nonempty compact convex set.
* `Papers.«arxiv-2511.03577».thm_existence_dual_error_set`,
  `Papers.«arxiv-2511.03577».thm_existence_dual_homeomorph`: Dual Brouwer existence when
  $\mathcal{E}$ is compact convex or homeomorphic to a nonempty compact convex set.
* `Papers.«arxiv-2511.03577».thm_constant`, `Papers.«arxiv-2511.03577».thm_constant_eq`,
  `Papers.«arxiv-2511.03577».thm_constant_explicit`: Closed-form existence and uniqueness
  $u = \pi(x, f_{\mathrm{x}}(x) - \hat{f}_{\mathrm{x}}(x))$ under shared input dependency.
* `Papers.«arxiv-2511.03577».affine_concretization_iff`,
  `Papers.«arxiv-2511.03577».affineConcretizationEq_iff_linearEq`: Equivalence of Problem 1 with
  the linear equality system `(11)` for input-affine dynamics and error-affine policies.
* `Papers.«arxiv-2511.03577».convex_affineConcretizationSet`,
  `Papers.«arxiv-2511.03577».isCompact_affineConcretizationSet`,
  `Papers.«arxiv-2511.03577».thm_affine_concretization`,
  `Papers.«arxiv-2511.03577».thm_affine_concretization_polyhedron`,
  `Papers.«arxiv-2511.03577».thm_affine_concretization_polytope`: Convex program, halfspace
  polyhedron LP feasibility, and compact polytope LP feasibility characterizations for `(11)`.
* `Papers.«arxiv-2511.03577».concretized_trajectory_in_overApprox`,
  `Papers.«arxiv-2511.03577».concretized_trajectory_spec`: Closed-loop trajectory embedding into
  the over-approximated system and transfer of finite-horizon safety and reachability specs.

## Source correspondence

* Theorem 1 (`\label{thm:overapproximation}`), Steps 1–4 (`main.tex:160-172`), Lemma 1
  (`\label{thm:brouwer}`), Theorem 2 (`\label{thm:existence}`), Remark 1
  (`\label{rem:existence}`), Theorem 3 (`\label{thm:constant}`), and Theorem 4
  (`\label{eq:concretization:affine}`), Section III (`main.tex:144-259`).
* Closed-loop specification verification (`\label{eq:reachability}`), Section VI
  (`main.tex:426-439`).
-/

public section

namespace Papers.arxiv_2511_03577

open Function Matrix Set

section OverApproximationSoundness

variable {nx nu : ℕ}

/-- **Theorem 1** (`\label{thm:overapproximation}`): if $\mathcal{E}$ satisfies the error
over-approximation inclusion on $\mathcal{X} \times \mathcal{U}$ and $u \in \mathcal{U}$ solves
Problem 1 at $x \in \mathcal{X}$, then
$f(x, u) \in \{ F(x, \pi(x, \bar{e}), \bar{e}) \mid \bar{e} \in \mathcal{E} \}$. -/
theorem thm_overapproximation {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) {x : Fin nx → ℝ} (hx : x ∈ X)
    {u : Fin nu → ℝ} (hu : IsConcretizationSolution f fhat π U x u) :
    f x u ∈ { y | ∃ ebar ∈ E, overApproxDynamics fhat x (π x ebar) ebar = y } := by
  rcases isConcretizationSolution_iff.mp hu with ⟨huU, hu_eq⟩
  refine ⟨errorFn f fhat x u, isOverApproxErrorSet_iff.mp hE x hx u huU, ?_⟩
  rw [overApproxDynamics_apply, errorFn_apply, ← hu_eq]
  exact add_sub_cancel _ _

end OverApproximationSoundness

section BrouwerExistence

/-- **Lemma 1** (`\label{thm:brouwer}`, Brouwer fixed-point theorem): every continuous self-map
$g : X \to X$ on a nonempty, compact, convex subset $X \subseteq \mathbb{R}^n$ admits a fixed
point $x \in X$. -/
theorem brouwer_fixedPoint {n : ℕ} {X : Set (Fin n → ℝ)}
    (hcomp : IsCompact X) (hconv : Convex ℝ X) (hne : X.Nonempty)
    {g : (Fin n → ℝ) → (Fin n → ℝ)} (hmap : MapsTo g X X) (hcont : ContinuousOn g X) :
    ∃ x ∈ X, IsFixedPt g x := by
  let gSub : C(X, X) := ⟨hmap.restrict g X X, hcont.mapsToRestrict hmap⟩
  obtain ⟨⟨x, hx⟩, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex hcomp hconv hne gSub
  refine ⟨x, hx, ?_⟩
  exact congrArg Subtype.val hfix

/-- **Remark 1** (`\label{rem:existence}`, second paragraph, `main.tex:204`): Brouwer's fixed-point
property is invariant under homeomorphisms, so every continuous self-map $g : X \to X$ on a subset
$X \subseteq \mathbb{R}^n$ homeomorphic to a nonempty compact convex subset
$K \subseteq \mathbb{R}^m$ admits a fixed point $x \in X$. -/
theorem brouwer_fixedPoint_of_homeomorph {n m : ℕ}
    {X : Set (Fin n → ℝ)} {K : Set (Fin m → ℝ)} (e : X ≃ₜ K)
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {g : (Fin n → ℝ) → (Fin n → ℝ)} (hmap : MapsTo g X X) (hcont : ContinuousOn g X) :
    ∃ x ∈ X, IsFixedPt g x := by
  let gX : C(X, X) := ⟨hmap.restrict g X X, hcont.mapsToRestrict hmap⟩
  let gK : C(K, K) :=
    ⟨fun y ↦ e (gX (e.symm y)), e.continuous.comp (gX.continuous.comp e.symm.continuous)⟩
  obtain ⟨y, hfixK⟩ := TauCeti.brouwerFixedPoint_compactConvex hcomp hconv hne gK
  have hfixX : gX (e.symm y) = e.symm y := by
    simpa [gK] using congrArg e.symm hfixK
  refine ⟨(e.symm y).1, (e.symm y).2, ?_⟩
  exact congrArg Subtype.val hfixX

variable {nx nu : ℕ}

/-- **Theorem 2** (`\label{thm:existence}`): if $f(x, \cdot)$, $\hat{f}(x, \cdot)$, and
$\pi(x, \cdot)$ are continuous on $\mathcal{U}$ and $\mathcal{E}$, $\mathcal{E}$ satisfies the
error over-approximation inclusion, $\pi$ maps $\mathcal{X} \times \mathcal{E}$ into $\mathcal{U}$,
and $\mathcal{U}$ is nonempty, compact, and convex, then Problem 1 has a solution for every
$x \in \mathcal{X}$. -/
theorem thm_existence {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    (hf_cont : ∀ x ∈ X, ContinuousOn (f x) U)
    (hfhat_cont : ∀ x ∈ X, ContinuousOn (fhat x) U)
    (hπ_cont : ∀ x ∈ X, ContinuousOn (π x) E)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) (hU_ne : U.Nonempty)
    {x : Fin nx → ℝ} (hx : x ∈ X) :
    ∃ u, IsConcretizationSolution f fhat π U x u := by
  have herr_cont : ContinuousOn (fun u ↦ f x u - fhat x u) U :=
    (hf_cont x hx).sub (hfhat_cont x hx)
  have hF_cont : ContinuousOn (concretizationMap f fhat π x) U := by
    rw [concretizationMap_def]
    exact (hπ_cont x hx).comp herr_cont (fun u hu ↦ isOverApproxErrorSet_iff.mp hE x hx u hu)
  obtain ⟨u, huU, hfix⟩ :=
    brouwer_fixedPoint hU_comp hU_conv hU_ne (mapsTo_concretizationMap hE hπ hx) hF_cont
  exact ⟨u, isConcretizationSolution_iff_isFixedPt.mpr ⟨huU, hfix⟩⟩

/-- **Remark 1** (`\label{rem:existence}`, second paragraph, `main.tex:204`): Theorem 2 remains
valid when $\mathcal{U}$ is homeomorphic to a nonempty compact convex subset $K \subseteq
\mathbb{R}^m$ rather than convex itself. -/
theorem thm_existence_homeomorph {m : ℕ}
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    {K : Set (Fin m → ℝ)} (e : U ≃ₜ K)
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    (hf_cont : ∀ x ∈ X, ContinuousOn (f x) U)
    (hfhat_cont : ∀ x ∈ X, ContinuousOn (fhat x) U)
    (hπ_cont : ∀ x ∈ X, ContinuousOn (π x) E)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    {x : Fin nx → ℝ} (hx : x ∈ X) :
    ∃ u, IsConcretizationSolution f fhat π U x u := by
  have herr_cont : ContinuousOn (fun u ↦ f x u - fhat x u) U :=
    (hf_cont x hx).sub (hfhat_cont x hx)
  have hF_cont : ContinuousOn (concretizationMap f fhat π x) U := by
    rw [concretizationMap_def]
    exact (hπ_cont x hx).comp herr_cont (fun u hu ↦ isOverApproxErrorSet_iff.mp hE x hx u hu)
  obtain ⟨u, huU, hfix⟩ :=
    brouwer_fixedPoint_of_homeomorph e hK_comp hK_conv hK_ne
      (mapsTo_concretizationMap hE hπ hx) hF_cont
  exact ⟨u, isConcretizationSolution_iff_isFixedPt.mpr ⟨huU, hfix⟩⟩

/-- **Remark 1** (`\label{rem:existence}`): when $\mathcal{E}$ (rather than $\mathcal{U}$) is
nonempty, compact, and convex, applying Brouwer's fixed-point theorem to the dual error-space
operator $\mathcal{G}_x : \mathcal{E} \to \mathcal{E}$ still guarantees a concretization
solution $u = \pi(x, \bar{e}) \in \mathcal{U}$ for every $x \in \mathcal{X}$. -/
theorem thm_existence_dual_error_set {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    (hf_cont : ∀ x ∈ X, ContinuousOn (f x) U)
    (hfhat_cont : ∀ x ∈ X, ContinuousOn (fhat x) U)
    (hπ_cont : ∀ x ∈ X, ContinuousOn (π x) E)
    (hE_comp : IsCompact E) (hE_conv : Convex ℝ E) (hE_ne : E.Nonempty)
    {x : Fin nx → ℝ} (hx : x ∈ X) :
    ∃ u, IsConcretizationSolution f fhat π U x u := by
  have hG_cont : ContinuousOn (errorFixedPointMap f fhat π x) E := by
    rw [errorFixedPointMap_def]
    have h1 : ContinuousOn (fun ebar ↦ f x (π x ebar)) E :=
      (hf_cont x hx).comp (hπ_cont x hx)
        (fun ebar he ↦ isInformedPolicy_iff.mp hπ x hx ebar he)
    have h2 : ContinuousOn (fun ebar ↦ fhat x (π x ebar)) E :=
      (hfhat_cont x hx).comp (hπ_cont x hx)
        (fun ebar he ↦ isInformedPolicy_iff.mp hπ x hx ebar he)
    exact h1.sub h2
  obtain ⟨ebar, heE, hfix⟩ :=
    brouwer_fixedPoint hE_comp hE_conv hE_ne
      (mapsTo_errorFixedPointMap hE hπ hx) hG_cont
  exact ⟨π x ebar,
    isConcretizationSolution_of_errorFixedPt hπ hx heE hfix⟩

/-- **Remark 1** (`\label{rem:existence}`, dual homeomorphic case, `main.tex:204`): applying
Brouwer's fixed-point theorem on $\mathcal{E}$ guarantees a concretization solution whenever
$\mathcal{E}$ is homeomorphic to a nonempty compact convex subset $K \subseteq \mathbb{R}^m$. -/
theorem thm_existence_dual_homeomorph {m : ℕ}
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    {K : Set (Fin m → ℝ)} (e : E ≃ₜ K)
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    (hf_cont : ∀ x ∈ X, ContinuousOn (f x) U)
    (hfhat_cont : ∀ x ∈ X, ContinuousOn (fhat x) U)
    (hπ_cont : ∀ x ∈ X, ContinuousOn (π x) E)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    {x : Fin nx → ℝ} (hx : x ∈ X) :
    ∃ u, IsConcretizationSolution f fhat π U x u := by
  have hG_cont : ContinuousOn (errorFixedPointMap f fhat π x) E := by
    rw [errorFixedPointMap_def]
    have h1 : ContinuousOn (fun ebar ↦ f x (π x ebar)) E :=
      (hf_cont x hx).comp (hπ_cont x hx)
        (fun ebar he ↦ isInformedPolicy_iff.mp hπ x hx ebar he)
    have h2 : ContinuousOn (fun ebar ↦ fhat x (π x ebar)) E :=
      (hfhat_cont x hx).comp (hπ_cont x hx)
        (fun ebar he ↦ isInformedPolicy_iff.mp hπ x hx ebar he)
    exact h1.sub h2
  obtain ⟨ebar, heE, hfix⟩ :=
    brouwer_fixedPoint_of_homeomorph e hK_comp hK_conv hK_ne
      (mapsTo_errorFixedPointMap hE hπ hx) hG_cont
  exact ⟨π x ebar,
    isConcretizationSolution_of_errorFixedPt hπ hx heE hfix⟩

end BrouwerExistence

section SharedInputDependency

variable {nx nu : ℕ}

/-- **Theorem 3** (`\label{thm:constant}`): when $f$ and $\hat{f}$ share the same input
dependency $f(x, u) = f_{\mathrm{x}}(x) + f_{\mathrm{xu}}(x, u)$ and
$\hat{f}(x, u) = \hat{f}_{\mathrm{x}}(x) + f_{\mathrm{xu}}(x, u)$ on
$\mathcal{X} \times \mathcal{U}$ (with $\mathcal{U}$ nonempty), Problem 1 has a unique solution
for every $x \in \mathcal{X}$. -/
theorem thm_constant {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ)}
    {fxu : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    (hshared : HasSharedInputDependency f fhat fx fhax fxu X U)
    (hU_ne : U.Nonempty) {x : Fin nx → ℝ} (hx : x ∈ X) :
    ∃! u, IsConcretizationSolution f fhat π U x u := by
  obtain ⟨u₀, hu₀⟩ := hU_ne
  have herr_const : ∀ u ∈ U, f x u - fhat x u = fx x - fhax x := by
    intro u hu
    rcases hasSharedInputDependency_iff.mp hshared x hx u hu with ⟨hf_eq, hfhat_eq⟩
    rw [hf_eq, hfhat_eq, add_sub_add_right_eq_sub]
  have herr_mem : fx x - fhax x ∈ E := by
    rw [← herr_const u₀ hu₀]
    exact isOverApproxErrorSet_iff.mp hE x hx u₀ hu₀
  let uStar := π x (fx x - fhax x)
  have huStarU : uStar ∈ U := isInformedPolicy_iff.mp hπ x hx _ herr_mem
  refine ⟨uStar, ?_, ?_⟩
  · refine isConcretizationSolution_iff.mpr ⟨huStarU, ?_⟩
    rw [herr_const uStar huStarU]
  · intro u hu
    rcases isConcretizationSolution_iff.mp hu with ⟨huU, hu_eq⟩
    rw [hu_eq, herr_const u huU]

/-- Explicit closed-form formula `(8)` (`\label{eq:concretization:constantB}`) for the unique
concretization solution under shared input dependency. -/
theorem thm_constant_eq {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ)}
    {fxu : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)}
    (hshared : HasSharedInputDependency f fhat fx fhax fxu X U)
    {x : Fin nx → ℝ} (hx : x ∈ X) {u : Fin nu → ℝ}
    (hu : IsConcretizationSolution f fhat π U x u) :
    u = π x (fx x - fhax x) := by
  rcases isConcretizationSolution_iff.mp hu with ⟨huU, hu_eq⟩
  rcases hasSharedInputDependency_iff.mp hshared x hx u huU with ⟨hf_eq, hfhat_eq⟩
  rw [hu_eq, hf_eq, hfhat_eq, add_sub_add_right_eq_sub]

/-- **Theorem 3** (combined explicit characterization, `main.tex:230-232`): under shared input
dependency, $u^* = \pi(x, f_{\mathrm{x}}(x) - \hat{f}_{\mathrm{x}}(x))$ is a concretization
solution and every concretization solution equals $u^*$. -/
theorem thm_constant_explicit {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ)}
    {fxu : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    (hshared : HasSharedInputDependency f fhat fx fhax fxu X U)
    (hU_ne : U.Nonempty) {x : Fin nx → ℝ} (hx : x ∈ X) :
    IsConcretizationSolution f fhat π U x (π x (fx x - fhax x)) ∧
      ∀ u, IsConcretizationSolution f fhat π U x u → u = π x (fx x - fhax x) := by
  obtain ⟨uStar, huStar, huniq⟩ := thm_constant hE hπ hshared hU_ne hx
  have hEq := thm_constant_eq hshared hx huStar
  rw [hEq] at huStar huniq
  exact ⟨huStar, huniq⟩

end SharedInputDependency

section InputAffine

variable {nx nu : ℕ}

/-- Equivalence between Problem 1 and the affine equation `(11)`
(`\label{eq:concretization:affine}`) for input-affine dynamics and error-affine policies. -/
theorem affine_concretization_iff {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ)}
    {fu fhau : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nu) ℝ}
    {πx : (Fin nx → ℝ) → (Fin nu → ℝ)}
    {πe : (Fin nx → ℝ) → Matrix (Fin nu) (Fin nx) ℝ}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E)
    (hf : IsInputAffineDynamics f fx fu X U)
    (hfhat : IsInputAffineDynamics fhat fhax fhau X U)
    (hπ_aff : IsErrorAffinePolicy π πx πe X E)
    {x : Fin nx → ℝ} (hx : x ∈ X) {u : Fin nu → ℝ} :
    IsConcretizationSolution f fhat π U x u ↔
      affineConcretizationEq fx fhax fu fhau πx πe U x u := by
  rw [isConcretizationSolution_iff, affineConcretizationEq_iff]
  refine and_congr_right fun huU ↦ ?_
  have herr_mem : f x u - fhat x u ∈ E := isOverApproxErrorSet_iff.mp hE x hx u huU
  have herr_eq : f x u - fhat x u = fx x - fhax x + (fu x - fhau x) *ᵥ u := by
    rw [isInputAffineDynamics_iff.mp hf x hx u huU,
      isInputAffineDynamics_iff.mp hfhat x hx u huU, sub_mulVec]
    abel
  rw [isErrorAffinePolicy_iff.mp hπ_aff x hx _ herr_mem, herr_eq]

/-- Standard linear equality form `(I - \pi_{\mathrm{e}}(x)(f_{\mathrm{u}}(x) -
\hat{f}_{\mathrm{u}}(x))) u = \pi_{\mathrm{x}}(x) + \pi_{\mathrm{e}}(x)(f_{\mathrm{x}}(x) -
\hat{f}_{\mathrm{x}}(x))` of the affine concretization constraint `(11)`. -/
theorem affineConcretizationEq_iff_linearEq
    {fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ)}
    {fu fhau : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nu) ℝ}
    {πx : (Fin nx → ℝ) → (Fin nu → ℝ)}
    {πe : (Fin nx → ℝ) → Matrix (Fin nu) (Fin nx) ℝ}
    {U : Set (Fin nu → ℝ)} {x : Fin nx → ℝ} {u : Fin nu → ℝ} :
    affineConcretizationEq fx fhax fu fhau πx πe U x u ↔
      u ∈ U ∧
        (1 - πe x * (fu x - fhau x)) *ᵥ u =
          πx x + πe x *ᵥ (fx x - fhax x) := by
  rw [affineConcretizationEq_iff]
  refine and_congr_right fun _ ↦ ?_
  have hlin :
      (1 - πe x * (fu x - fhau x)) *ᵥ u =
        u - πe x *ᵥ ((fu x - fhau x) *ᵥ u) := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec]
  rw [mulVec_add, hlin, ← add_assoc, sub_eq_iff_eq_add, add_comm]

/-- **Theorem 4** (convexity of the feasible set, `main.tex:252-259`): when $\mathcal{U}$ is
convex, the feasible set $\{ u \in \mathcal{U} \mid \text{`(11)` holds} \}$ is convex, so `(11)`
is a convex feasibility program. -/
theorem convex_affineConcretizationSet
    {fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ)}
    {fu fhau : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nu) ℝ}
    {πx : (Fin nx → ℝ) → (Fin nu → ℝ)}
    {πe : (Fin nx → ℝ) → Matrix (Fin nu) (Fin nx) ℝ}
    {U : Set (Fin nu → ℝ)} (hU : Convex ℝ U) (x : Fin nx → ℝ) :
    Convex ℝ { u | affineConcretizationEq fx fhax fu fhau πx πe U x u } := by
  let Aeq : Matrix (Fin nu) (Fin nu) ℝ := 1 - πe x * (fu x - fhau x)
  let beq : Fin nu → ℝ := πx x + πe x *ᵥ (fx x - fhax x)
  have hset :
      { u | affineConcretizationEq fx fhax fu fhau πx πe U x u } =
        U ∩ { u | Aeq *ᵥ u = beq } := by
    ext u
    exact affineConcretizationEq_iff_linearEq
  rw [hset]
  refine hU.inter fun u₁ hu₁ u₂ hu₂ a b _ _ hab ↦ ?_
  calc
    Aeq *ᵥ (a • u₁ + b • u₂)
      = a • (Aeq *ᵥ u₁) + b • (Aeq *ᵥ u₂) := by
          rw [mulVec_add, mulVec_smul, mulVec_smul]
    _ = a • beq + b • beq := by rw [hu₁, hu₂]
    _ = (a + b) • beq := (add_smul a b beq).symm
    _ = beq := by rw [hab, one_smul]

/-- Compactness of the affine concretization feasible set when $\mathcal{U}$ is compact. -/
theorem isCompact_affineConcretizationSet
    {fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ)}
    {fu fhau : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nu) ℝ}
    {πx : (Fin nx → ℝ) → (Fin nu → ℝ)}
    {πe : (Fin nx → ℝ) → Matrix (Fin nu) (Fin nx) ℝ}
    {U : Set (Fin nu → ℝ)} (hU : IsCompact U) (x : Fin nx → ℝ) :
    IsCompact { u | affineConcretizationEq fx fhax fu fhau πx πe U x u } := by
  let Aeq : Matrix (Fin nu) (Fin nu) ℝ := 1 - πe x * (fu x - fhau x)
  let beq : Fin nu → ℝ := πx x + πe x *ᵥ (fx x - fhax x)
  have hset :
      { u | affineConcretizationEq fx fhax fu fhau πx πe U x u } =
        U ∩ (Matrix.mulVecLin Aeq) ⁻¹' {beq} := by
    ext u
    exact affineConcretizationEq_iff_linearEq
  rw [hset]
  exact hU.inter_right
    (isClosed_singleton.preimage (Matrix.mulVecLin Aeq).continuous_of_finiteDimensional)

/-- **Theorem 4** (convex feasibility part, `main.tex:254-259`): for input-affine dynamics and
error-affine policies on a nonempty compact convex set $\mathcal{U}$, Problem 1 admits a solution
satisfying the affine constraint `(11)` for every $x \in \mathcal{X}$. -/
theorem thm_affine_concretization {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ)}
    {fu fhau : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nu) ℝ}
    {πx : (Fin nx → ℝ) → (Fin nu → ℝ)}
    {πe : (Fin nx → ℝ) → Matrix (Fin nu) (Fin nx) ℝ}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    (hf : IsInputAffineDynamics f fx fu X U)
    (hfhat : IsInputAffineDynamics fhat fhax fhau X U)
    (hπ_aff : IsErrorAffinePolicy π πx πe X E)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) (hU_ne : U.Nonempty)
    {x : Fin nx → ℝ} (hx : x ∈ X) :
    ∃ u, affineConcretizationEq fx fhax fu fhau πx πe U x u := by
  have hf_cont : ∀ y ∈ X, ContinuousOn (f y) U := by
    intro y hy
    refine ContinuousOn.congr ?_ (fun u hu ↦ isInputAffineDynamics_iff.mp hf y hy u hu)
    exact continuousOn_const.add
      (Matrix.mulVecLin (fu y)).continuous_of_finiteDimensional.continuousOn
  have hfhat_cont : ∀ y ∈ X, ContinuousOn (fhat y) U := by
    intro y hy
    refine ContinuousOn.congr ?_ (fun u hu ↦ isInputAffineDynamics_iff.mp hfhat y hy u hu)
    exact continuousOn_const.add
      (Matrix.mulVecLin (fhau y)).continuous_of_finiteDimensional.continuousOn
  have hπ_cont : ∀ y ∈ X, ContinuousOn (π y) E := by
    intro y hy
    refine ContinuousOn.congr ?_ (fun e he ↦ isErrorAffinePolicy_iff.mp hπ_aff y hy e he)
    exact continuousOn_const.add
      (Matrix.mulVecLin (πe y)).continuous_of_finiteDimensional.continuousOn
  obtain ⟨u, hu⟩ :=
    thm_existence hE hπ hf_cont hfhat_cont hπ_cont hU_comp hU_conv hU_ne hx
  exact ⟨u, (affine_concretization_iff hE hf hfhat hπ_aff hx).mp hu⟩

/-- **Theorem 4** (linear program feasibility form, `main.tex:255-256`): when $\mathcal{U}$ is a
halfspace polyhedron $\{ u \in \mathbb{R}^{n_u} \mid C u \le d \}$, the affine concretization
problem `(11)` is equivalent to the standard linear program feasibility system
$C u \le d$ and $(I - \pi_{\mathrm{e}}(x)(f_{\mathrm{u}}(x) - \hat{f}_{\mathrm{u}}(x))) u =
\pi_{\mathrm{x}}(x) + \pi_{\mathrm{e}}(x)(f_{\mathrm{x}}(x) - \hat{f}_{\mathrm{x}}(x))$. -/
theorem thm_affine_concretization_polyhedron {m : ℕ}
    {fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ)}
    {fu fhau : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nu) ℝ}
    {πx : (Fin nx → ℝ) → (Fin nu → ℝ)}
    {πe : (Fin nx → ℝ) → Matrix (Fin nu) (Fin nx) ℝ}
    {C : Matrix (Fin m) (Fin nu) ℝ} {d : Fin m → ℝ}
    {x : Fin nx → ℝ} {u : Fin nu → ℝ} :
    affineConcretizationEq fx fhax fu fhau πx πe (C.halfspacePolyhedron d) x u ↔
      C *ᵥ u ≤ d ∧
        (1 - πe x * (fu x - fhau x)) *ᵥ u =
          πx x + πe x *ᵥ (fx x - fhax x) := by
  rw [affineConcretizationEq_iff_linearEq, Matrix.halfspacePolyhedron_def]
  rfl

/-- **Theorem 4** (polytope linear program feasibility, `main.tex:255-256`): when $\mathcal{U}$ is
a nonempty polytope (`Convex.IsPolytope U`), `(11)` is a nonempty convex (hence linear)
feasibility problem for every $x \in \mathcal{X}$. -/
theorem thm_affine_concretization_polytope
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ)}
    {fu fhau : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nu) ℝ}
    {πx : (Fin nx → ℝ) → (Fin nu → ℝ)}
    {πe : (Fin nx → ℝ) → Matrix (Fin nu) (Fin nx) ℝ}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    (hf : IsInputAffineDynamics f fx fu X U)
    (hfhat : IsInputAffineDynamics fhat fhax fhau X U)
    (hπ_aff : IsErrorAffinePolicy π πx πe X E)
    (hU_poly : Convex.IsPolytope U) (hU_ne : U.Nonempty)
    {x : Fin nx → ℝ} (hx : x ∈ X) :
    (∃ u, affineConcretizationEq fx fhax fu fhau πx πe U x u) ∧
      Convex ℝ { u | affineConcretizationEq fx fhax fu fhau πx πe U x u } :=
  ⟨thm_affine_concretization hE hπ hf hfhat hπ_aff hU_poly.isCompact hU_poly.convex hU_ne hx,
    convex_affineConcretizationSet hU_poly.convex x⟩

end InputAffine

section ClosedLoopTrajectory

variable {nx nu : ℕ}

/-- **Section III Steps 1–4 (`main.tex:160-172`)**: every finite-horizon trajectory
$x_{0:T}$ and concretized input sequence $u_{0:T-1}$ of the true nonlinear system
$x_{t+1} = f(x_t, u_t)$ is realized by an admissible disturbance sequence
$\bar{e}_{0:T-1} \in \mathcal{E}^T$ under the closed-loop over-approximated dynamics
$x_{t+1} = F(x_t, \pi(x_t, \bar{e}_t), \bar{e}_t)$. -/
theorem concretized_trajectory_in_overApprox {T : ℕ}
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E)
    {x : Fin (T + 1) → Fin nx → ℝ} {u : Fin T → Fin nu → ℝ}
    (htraj : ∀ t : Fin T,
      x t.castSucc ∈ X ∧
        IsConcretizationSolution f fhat π U (x t.castSucc) (u t) ∧
        x t.succ = f (x t.castSucc) (u t)) :
    ∃ ebar : Fin T → Fin nx → ℝ,
      (∀ t : Fin T, ebar t ∈ E) ∧
      (∀ t : Fin T, u t = π (x t.castSucc) (ebar t)) ∧
      (∀ t : Fin T,
        x t.succ =
          overApproxDynamics fhat (x t.castSucc) (π (x t.castSucc) (ebar t)) (ebar t)) := by
  refine ⟨fun t ↦ errorFn f fhat (x t.castSucc) (u t), ?_, ?_, ?_⟩
  · intro t
    rcases htraj t with ⟨hx, hu, _⟩
    exact isOverApproxErrorSet_iff.mp hE (x t.castSucc) hx (u t)
      (isConcretizationSolution_iff.mp hu).1
  · intro t
    rcases htraj t with ⟨_, hu, _⟩
    exact (isConcretizationSolution_iff.mp hu).2
  · intro t
    rcases htraj t with ⟨_, hu, hstep⟩
    have hu_eq : u t = π (x t.castSucc) (errorFn f fhat (x t.castSucc) (u t)) :=
      (isConcretizationSolution_iff.mp hu).2
    dsimp only
    rw [hstep, overApproxDynamics_apply, ← hu_eq, errorFn_apply]
    exact (add_sub_cancel _ _).symm

/-- **Section III Step 3 & Section VI (`main.tex:166-170`, `main.tex:426-439`)**: any
finite-horizon state-input specification $P(x_{0:T}, u_{0:T-1})$ (such as safety
$(x_t, u_t) \in \mathcal{X} \times \mathcal{U}$ and terminal reachability $x_{1,T} \ge \alpha$)
that holds for every closed-loop trajectory of the over-approximated system driven by
$\bar{e}_{0:T-1} \in \mathcal{E}^T$ automatically holds for every concretized trajectory of the
true nonlinear system. -/
theorem concretized_trajectory_spec {T : ℕ}
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E)
    {x : Fin (T + 1) → Fin nx → ℝ} {u : Fin T → Fin nu → ℝ}
    (htraj : ∀ t : Fin T,
      x t.castSucc ∈ X ∧
        IsConcretizationSolution f fhat π U (x t.castSucc) (u t) ∧
        x t.succ = f (x t.castSucc) (u t))
    {P : (Fin (T + 1) → Fin nx → ℝ) → (Fin T → Fin nu → ℝ) → Prop}
    (hspec : ∀ (xhat : Fin (T + 1) → Fin nx → ℝ) (uhat : Fin T → Fin nu → ℝ)
      (ebar : Fin T → Fin nx → ℝ),
      xhat 0 = x 0 →
      (∀ t : Fin T, ebar t ∈ E) →
      (∀ t : Fin T, uhat t = π (xhat t.castSucc) (ebar t)) →
      (∀ t : Fin T,
        xhat t.succ =
          overApproxDynamics fhat (xhat t.castSucc) (uhat t) (ebar t)) →
      P xhat uhat) :
    P x u := by
  obtain ⟨ebar, heE, hu_eq, hx_eq⟩ := concretized_trajectory_in_overApprox hE htraj
  refine hspec x u ebar rfl heE hu_eq fun t ↦ ?_
  rw [hu_eq t]
  exact hx_eq t

end ClosedLoopTrajectory

end Papers.arxiv_2511_03577
