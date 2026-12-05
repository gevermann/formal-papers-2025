module

public import PaperLib.Analysis.BrouwerDegree.CriticalGroup
public import Papers.arxiv_2505_19704.DegreeResults
public import Papers.arxiv_2505_19704.Variational

import PaperLib.Analysis.BrouwerDegree.GradientIndex

/-!
# Critical Groups, Local-Minimum Degree Index, and Multiplicity for Generalized Tzitzéica Equations

This module completes the formalization of Kaizhe Chen and Heng Zhang, *"Existence results for
Tzitzéica equation via topological degree method on graphs"* (`arXiv:2505.19704v1`), Section 4,
proving multiplicity of solutions to the generalized Tzitzéica equation
$$-\Delta u + h_1(x) e^{Au(x)}(e^{Au(x)} - 1) + h_2(x) e^{-Bu(x)}(e^{-Bu(x)} - 1) = 0$$
on connected finite weighted graphs when either $A \max_V h_1 < B \min_V h_2$ or
$B \max_V h_2 < A \min_V h_1$.

Combining variational existence of a local-minimum critical point (`Variational.lean`), critical
group computations at an isolated local minimum (`CriticalGroup.lean`), the Riesz-gradient Brouwer
degree index equal to `1` (`GradientIndex.lean`), and global vanishing of the asymptotic Brouwer
degree (`DegreeResults.lean`), any uniqueness assumption yields $1 = 0$, establishing at least two
distinct solutions. Non-degenerate benchmarks on `⊤ : SimpleGraph (Fin 3)` with non-constant edge
weights and non-constant vertex measure instantiate every hypothesis regime and conclusion.

## Main declarations

- **Critical groups of the generalized Tzitzéica energy**:
  `Papers.arxiv_2505_19704.genTzitzeicaEnergyCriticalLocalGroupIso`,
  `Papers.arxiv_2505_19704.genTzitzeicaEnergyCriticalLocalGroupCongrIso`,
  `Papers.arxiv_2505_19704.genTzitzeicaEnergyCriticalGroupZeroLinearEquiv`,
  `Papers.arxiv_2505_19704.genTzitzeicaEnergyCriticalLocalGroupZeroLinearEquiv`,
  `Papers.arxiv_2505_19704.genTzitzeicaEnergy_isZero_criticalGroup_succ`,
  `Papers.arxiv_2505_19704.genTzitzeicaEnergy_isZero_criticalLocalGroup_succ`,
  `Papers.arxiv_2505_19704.finrank_criticalGroupZero_of_isLocalMin`,
  `Papers.arxiv_2505_19704.finrank_criticalGroupZero_of_unique_isLocalMin`.
- **Topological degree and multiplicity**:
  `Papers.arxiv_2505_19704.brouwerDegree_genTzitzeicaMap_ball_eq_one_of_unique_isLocalMin`,
  `Papers.arxiv_2505_19704.brouwerDegree_eq_finrank_criticalGroupZero_of_unique_isLocalMin`,
  `Papers.arxiv_2505_19704.genTzitzeicaDegree_eq_one_of_unique_isLocalMin`,
  `Papers.arxiv_2505_19704.exists_two_solutions_genTzitzeica`,
  `Papers.arxiv_2505_19704.two_le_encard_genTzitzeica_solutions`.
- **Non-degenerate triangle-graph benchmarks on `Fin 3`**:
  `Papers.arxiv_2505_19704.triangleEdgeWeight`,
  `Papers.arxiv_2505_19704.isPosEdgeWeight_triangleEdgeWeight`,
  `Papers.arxiv_2505_19704.tzitzeica_triangle_benchmark_fin_three`,
  `Papers.arxiv_2505_19704.genTzitzeica_triangle_regime_one_fin_three`,
  `Papers.arxiv_2505_19704.genTzitzeica_triangle_regime_two_fin_three`.

## Source correspondence

Anchored to `main.tex`:

- Section 1 `\label{multisolutions}` (lines 255–257) and Section 4 proof (lines 498–535):
  `Papers.arxiv_2505_19704.exists_two_solutions_genTzitzeica`,
  `Papers.arxiv_2505_19704.two_le_encard_genTzitzeica_solutions`.
- Section 4 critical groups `\eqref{group}` and `\eqref{cri}` (lines 503–525):
  `Papers.arxiv_2505_19704.genTzitzeicaEnergyCriticalLocalGroupIso`,
  `Papers.arxiv_2505_19704.genTzitzeicaEnergyCriticalLocalGroupCongrIso`,
  `Papers.arxiv_2505_19704.genTzitzeicaEnergyCriticalGroupZeroLinearEquiv`,
  `Papers.arxiv_2505_19704.genTzitzeicaEnergyCriticalLocalGroupZeroLinearEquiv`,
  `Papers.arxiv_2505_19704.genTzitzeicaEnergy_isZero_criticalGroup_succ`,
  `Papers.arxiv_2505_19704.genTzitzeicaEnergy_isZero_criticalLocalGroup_succ`.
- Section 4 degree-rank identity at a unique local-minimum solution (lines 530–532):
  `Papers.arxiv_2505_19704.finrank_criticalGroupZero_of_unique_isLocalMin`,
  `Papers.arxiv_2505_19704.brouwerDegree_genTzitzeicaMap_ball_eq_one_of_unique_isLocalMin`,
  `Papers.arxiv_2505_19704.brouwerDegree_eq_finrank_criticalGroupZero_of_unique_isLocalMin`,
  `Papers.arxiv_2505_19704.genTzitzeicaDegree_eq_one_of_unique_isLocalMin`.
-/

public section

open CategoryTheory Limits Filter Metric Set TauCeti Topology

universe w v u

namespace Papers.arxiv_2505_19704

open SimpleGraph

/-! ### Section 4: Critical Groups of the Generalized Tzitzéica Energy -/

section CriticalGroups

/-- Canonical excision isomorphism between the `q`-th local singular-homology critical group of
`genTzitzeicaEnergy` on a neighborhood `U ∈ 𝓝 u₀` and the global critical group
`TauCeti.criticalGroup`. -/
noncomputable def genTzitzeicaEnergyCriticalLocalGroupIso
    {V : Type w} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) {u₀ : V → ℝ} {U : Set (V → ℝ)}
    (hU : U ∈ 𝓝 u₀) {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
    (q : ℕ) :
    TauCeti.criticalLocalGroup (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀ U R q ≅
      TauCeti.criticalGroup (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀ R q :=
  TauCeti.criticalLocalGroupIso (genTzitzeicaEnergy G w μ A B h₁ h₂) hU R q

/-- Excision neighborhood-independence for `genTzitzeicaEnergy`: for any two
neighborhoods `U₁, U₂ ∈ 𝓝 u₀` and coefficient object `R`, the `q`-th local singular-homology
critical groups computed on `U₁` and `U₂` are canonically isomorphic. -/
noncomputable def genTzitzeicaEnergyCriticalLocalGroupCongrIso
    {V : Type w} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℝ) (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) {u₀ : V → ℝ} {U₁ U₂ : Set (V → ℝ)}
    (hU₁ : U₁ ∈ 𝓝 u₀) (hU₂ : U₂ ∈ 𝓝 u₀)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (q : ℕ) :
    TauCeti.criticalLocalGroup (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀ U₁ R q ≅
      TauCeti.criticalLocalGroup (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀ U₂ R q :=
  TauCeti.criticalLocalGroupCongrIso (genTzitzeicaEnergy G w μ A B h₁ h₂) hU₁ hU₂ R q

private lemma eventually_fderiv_genTzitzeicaEnergy_ne_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {h₁ h₂ u₀ : V → ℝ}
    (hiso : ∀ᶠ u in 𝓝[≠] u₀, genTzitzeicaMap G w μ A B h₁ h₂ u ≠ 0) :
    ∀ᶠ u in 𝓝[≠] u₀, fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) u ≠ 0 :=
  hiso.mono fun u hu h0 ↦
    hu ((fderiv_genTzitzeicaEnergy_eq_zero_iff hw hμ hA hB h₁ h₂ u).mp h0)

private lemma eventually_genTzitzeicaMap_ne_zero_of_unique
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ} {μ : V → ℝ} {A B : ℝ}
    {h₁ h₂ u₀ : V → ℝ} (huniq : ∀ u, genTzitzeicaMap G w μ A B h₁ h₂ u = 0 → u = u₀) :
    ∀ᶠ u in 𝓝[≠] u₀, genTzitzeicaMap G w μ A B h₁ h₂ u ≠ 0 :=
  eventually_nhdsWithin_of_forall fun u hne h0 ↦ hne (huniq u h0)

/-- At an isolated solution `u₀` of `genTzitzeicaMap G w μ A B h₁ h₂ u = 0` that is a local minimum
of `genTzitzeicaEnergy`, the zeroth critical group with coefficients in an abelian
group `M` is `ℤ`-linearly isomorphic to `M`. -/
noncomputable def genTzitzeicaEnergyCriticalGroupZeroLinearEquiv
    {V : Type w} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {h₁ h₂ u₀ : V → ℝ}
    (hmin : IsLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀)
    (hiso : ∀ᶠ u in 𝓝[≠] u₀, genTzitzeicaMap G w μ A B h₁ h₂ u ≠ 0) (M : Type w) [AddCommGroup M] :
    ↥(TauCeti.criticalGroup (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀
      (ModuleCat.of ℤ M) 0) ≃ₗ[ℤ] M :=
  TauCeti.criticalGroupZeroLinearEquivOfIsLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) hmin
    (eventually_fderiv_genTzitzeicaEnergy_ne_zero hw hμ hA hB hiso) M

/-- Local critical group version of `genTzitzeicaEnergyCriticalGroupZeroLinearEquiv`
on any neighborhood `U ∈ 𝓝 u₀` of an isolated local-minimum solution `u₀`. -/
noncomputable def genTzitzeicaEnergyCriticalLocalGroupZeroLinearEquiv
    {V : Type w} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {h₁ h₂ u₀ : V → ℝ} {U : Set (V → ℝ)}
    (hmin : IsLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀)
    (hiso : ∀ᶠ u in 𝓝[≠] u₀, genTzitzeicaMap G w μ A B h₁ h₂ u ≠ 0)
    (hU : U ∈ 𝓝 u₀) (M : Type w) [AddCommGroup M] :
    ↥(TauCeti.criticalLocalGroup (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀ U
      (ModuleCat.of ℤ M) 0) ≃ₗ[ℤ] M :=
  TauCeti.criticalLocalGroupZeroLinearEquivOfIsLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) hmin
    (eventually_fderiv_genTzitzeicaEnergy_ne_zero hw hμ hA hB hiso) hU M

/-- At an isolated solution `u₀` of `genTzitzeicaMap G w μ A B h₁ h₂ u = 0` that is a local minimum
of `genTzitzeicaEnergy`, every positive-degree critical group `C_{q+1}(J, u₀; R)` is a
zero object. -/
theorem genTzitzeicaEnergy_isZero_criticalGroup_succ
    {V : Type w} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {h₁ h₂ u₀ : V → ℝ}
    (hmin : IsLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀)
    (hiso : ∀ᶠ u in 𝓝[≠] u₀, genTzitzeicaMap G w μ A B h₁ h₂ u ≠ 0)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (q : ℕ) :
    Limits.IsZero (TauCeti.criticalGroup (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀ R (q + 1)) :=
  TauCeti.isZero_criticalGroup_succ_of_isLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) hmin
    (eventually_fderiv_genTzitzeicaEnergy_ne_zero hw hμ hA hB hiso) R q

/-- Local critical group version of `genTzitzeicaEnergy_isZero_criticalGroup_succ` on
any neighborhood `U ∈ 𝓝 u₀` of an isolated local-minimum solution `u₀`. -/
theorem genTzitzeicaEnergy_isZero_criticalLocalGroup_succ
    {V : Type w} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {h₁ h₂ u₀ : V → ℝ} {U : Set (V → ℝ)}
    (hmin : IsLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀)
    (hiso : ∀ᶠ u in 𝓝[≠] u₀, genTzitzeicaMap G w μ A B h₁ h₂ u ≠ 0) (hU : U ∈ 𝓝 u₀)
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (q : ℕ) :
    Limits.IsZero
      (TauCeti.criticalLocalGroup (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀ U R (q + 1)) :=
  TauCeti.isZero_criticalLocalGroup_succ_of_isLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) hmin
    (eventually_fderiv_genTzitzeicaEnergy_ne_zero hw hμ hA hB hiso) hU R q

/-- With integer coefficients `ModuleCat.of ℤ ℤ`, the zeroth critical group at an isolated
local-minimum solution `u₀` of `genTzitzeicaMap` has `ℤ`-rank `1`. -/
theorem finrank_criticalGroupZero_of_isLocalMin
    {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {h₁ h₂ u₀ : V → ℝ}
    (hmin : IsLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀)
    (hiso : ∀ᶠ u in 𝓝[≠] u₀, genTzitzeicaMap G w μ A B h₁ h₂ u ≠ 0) :
    Module.finrank ℤ
      ↥(TauCeti.criticalGroup (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀
        (ModuleCat.of ℤ ℤ) 0) = 1 := by
  rw [(genTzitzeicaEnergyCriticalGroupZeroLinearEquiv hw hμ hA hB hmin hiso ℤ).finrank_eq,
    Module.finrank_self]

/-- At a local-minimum solution `u₀` that is the unique global solution of
`genTzitzeicaMap G w μ A B h₁ h₂ u = 0`, the zeroth critical group with integer coefficients has
`ℤ`-rank `1`. -/
theorem finrank_criticalGroupZero_of_unique_isLocalMin
    {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {h₁ h₂ u₀ : V → ℝ}
    (hmin : IsLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀)
    (huniq : ∀ u, genTzitzeicaMap G w μ A B h₁ h₂ u = 0 → u = u₀) :
    Module.finrank ℤ
      ↥(TauCeti.criticalGroup (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀
        (ModuleCat.of ℤ ℤ) 0) = 1 :=
  finrank_criticalGroupZero_of_isLocalMin hw hμ hA hB hmin
    (eventually_genTzitzeicaMap_ne_zero_of_unique huniq)

end CriticalGroups

/-! ### Section 4: Topological Degree of a Unique Local-Minimum Solution -/

section UniqueLocalMinDegree

/-- If `u₀` is a local minimum of `genTzitzeicaEnergy` and the unique global solution of
`genTzitzeicaMap G w μ A B h₁ h₂ u = 0`, then for every radius `R > ‖u₀‖` the Brouwer degree
`deg(𝓖_{h₁, h₂}, B_R, 0)` equals `1`. -/
theorem brouwerDegree_genTzitzeicaMap_ball_eq_one_of_unique_isLocalMin
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {h₁ h₂ u₀ : V → ℝ}
    (hmin : IsLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀)
    (huniq : ∀ u, genTzitzeicaMap G w μ A B h₁ h₂ u = 0 → u = u₀) {R : ℝ} (hR : ‖u₀‖ < R) :
    TauCeti.brouwerDegree (genTzitzeicaMap G w μ A B h₁ h₂) (Metric.ball 0 R) 0 = 1 :=
  TauCeti.brouwerDegree_ball_eq_one_of_unique_zero_isLocalMin (muBilin_symm μ)
    (fun _ hu ↦ muBilin_self_pos hμ hu) (contDiff_two_genTzitzeicaEnergy hw hμ A B h₁ h₂)
    (fderiv_genTzitzeicaEnergy_apply hw hμ hA hB h₁ h₂) hmin huniq hR

/-- Degree-rank identity at a unique local-minimum solution `u₀` with `‖u₀‖ < R`: both the ball
Brouwer degree `deg(𝓖_{h₁, h₂}, B_R, 0)` and the `ℤ`-rank of the zeroth critical group
`C₀(J, u₀; ℤ)` equal `1`. -/
theorem brouwerDegree_eq_finrank_criticalGroupZero_of_unique_isLocalMin
    {V : Type} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {h₁ h₂ u₀ : V → ℝ}
    (hmin : IsLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀)
    (huniq : ∀ u, genTzitzeicaMap G w μ A B h₁ h₂ u = 0 → u = u₀) {R : ℝ} (hR : ‖u₀‖ < R) :
    TauCeti.brouwerDegree (genTzitzeicaMap G w μ A B h₁ h₂) (Metric.ball 0 R) 0 =
        (Module.finrank ℤ
          ↥(TauCeti.criticalGroup (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀
            (ModuleCat.of ℤ ℤ) 0) : ℤ) ∧
      Module.finrank ℤ
        ↥(TauCeti.criticalGroup (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀
          (ModuleCat.of ℤ ℤ) 0) = 1 := by
  have hdeg := brouwerDegree_genTzitzeicaMap_ball_eq_one_of_unique_isLocalMin
    hw hμ hA hB hmin huniq hR
  have hrk := finrank_criticalGroupZero_of_unique_isLocalMin hw hμ hA hB hmin huniq
  exact ⟨by rw [hdeg, hrk, Nat.cast_one], hrk⟩

/-- If `u₀` is a local minimum of `genTzitzeicaEnergy` and the unique global solution of
`genTzitzeicaMap G w μ A B h₁ h₂ u = 0`, then the asymptotic topological degree
`genTzitzeicaDegree` equals `1`. -/
theorem genTzitzeicaDegree_eq_one_of_unique_isLocalMin
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {h₁ h₂ u₀ : V → ℝ}
    (hmin : IsLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) u₀)
    (huniq : ∀ u, genTzitzeicaMap G w μ A B h₁ h₂ u = 0 → u = u₀) :
    genTzitzeicaDegree G w μ A B h₁ h₂ = 1 := by
  rw [genTzitzeicaDegree_def]
  exact TauCeti.limUnder_brouwerDegree_ball_eq_one_of_unique_zero_isLocalMin (muBilin_symm μ)
    (fun _ hu ↦ muBilin_self_pos hμ hu) (contDiff_two_genTzitzeicaEnergy hw hμ A B h₁ h₂)
    (fderiv_genTzitzeicaEnergy_apply hw hμ hA hB h₁ h₂) hmin huniq

end UniqueLocalMinDegree

/-! ### Section 4: Multiplicity of Solutions for the Generalized Tzitzéica Equation -/

section Multiplicity

/-- Multiplicity theorem for the generalized Tzitzéica equation on a connected finite weighted
graph: if `h₁ > 0`, `h₂ > 0`, `A > 0`, `B > 0`, and either `A * vertexSup h₁ < B * vertexInf h₂`
or `B * vertexSup h₂ < A * vertexInf h₁`, then `genTzitzeicaMap G w μ A B h₁ h₂ u = 0` admits at
least two distinct solutions `u₁ ≠ u₂`. -/
theorem exists_two_solutions_genTzitzeica
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hcond : have := hG.nonempty
      A * vertexSup h₁ < B * vertexInf h₂ ∨ B * vertexSup h₂ < A * vertexInf h₁) :
    ∃ u₁ u₂ : V → ℝ, u₁ ≠ u₂ ∧
      genTzitzeicaMap G w μ A B h₁ h₂ u₁ = 0 ∧
      genTzitzeicaMap G w μ A B h₁ h₂ u₂ = 0 := by
  obtain ⟨u₀, hmin, hu₀⟩ := exists_isLocalMin_genTzitzeicaEnergy hG hw hμ hh₁ hh₂ hA hB hcond
  by_contra hnot
  have huniq : ∀ u, genTzitzeicaMap G w μ A B h₁ h₂ u = 0 → u = u₀ := fun u hu ↦ by
    by_contra hne; exact hnot ⟨u, u₀, hne, hu, hu₀⟩
  have hdeg_one : genTzitzeicaDegree G w μ A B h₁ h₂ = 1 :=
    genTzitzeicaDegree_eq_one_of_unique_isLocalMin hw hμ hA hB hmin huniq
  have hdeg_zero : genTzitzeicaDegree G w μ A B h₁ h₂ = 0 :=
    genTzitzeicaDegree_eq_zero hG hw hμ hh₁ hh₂ hA hB
  exact one_ne_zero (hdeg_one.symm.trans hdeg_zero)

/-- Under the hypotheses of `exists_two_solutions_genTzitzeica`, the solution set of
`genTzitzeicaMap G w μ A B h₁ h₂ u = 0` has extended cardinality at least `2`. -/
theorem two_le_encard_genTzitzeica_solutions
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hcond : have := hG.nonempty
      A * vertexSup h₁ < B * vertexInf h₂ ∨ B * vertexSup h₂ < A * vertexInf h₁) :
    2 ≤ {u : V → ℝ | genTzitzeicaMap G w μ A B h₁ h₂ u = 0}.encard := by
  obtain ⟨u₁, u₂, hne, hu₁, hu₂⟩ :=
    exists_two_solutions_genTzitzeica hG hw hμ hh₁ hh₂ hA hB hcond
  rw [← Set.encard_pair hne]
  exact Set.encard_le_encard (Set.pair_subset_iff.mpr ⟨hu₁, hu₂⟩)

end Multiplicity

/-! ### Non-Degenerate Triangle-Graph Benchmarks (`Fin 3`) -/

section TriangleBenchmarks

/-- Non-constant symmetric positive edge weights on the `3`-vertex complete triangle graph
`⊤ : SimpleGraph (Fin 3)`, assigning `1` to `{0, 1}`, `2` to `{1, 2}`, `3` to `{0, 2}`, and `0` on
the diagonal. -/
@[expose]
def triangleEdgeWeight (x y : Fin 3) : ℝ :=
  if x = y then 0 else if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1
  else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then 2 else 3

lemma triangleEdgeWeight_def (x y : Fin 3) :
    triangleEdgeWeight x y =
      if x = y then 0 else if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) then 1
      else if (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then 2 else 3 := rfl

@[simp, grind =] lemma triangleEdgeWeight_self (x : Fin 3) : triangleEdgeWeight x x = 0 := by
  simp [triangleEdgeWeight_def]

@[simp, grind =] lemma triangleEdgeWeight_zero_one : triangleEdgeWeight 0 1 = 1 := by
  norm_num [triangleEdgeWeight_def]
@[simp, grind =] lemma triangleEdgeWeight_one_zero : triangleEdgeWeight 1 0 = 1 := by
  norm_num [triangleEdgeWeight_def]
@[simp, grind =] lemma triangleEdgeWeight_one_two : triangleEdgeWeight 1 2 = 2 := by
  norm_num [triangleEdgeWeight_def]
@[simp, grind =] lemma triangleEdgeWeight_two_one : triangleEdgeWeight 2 1 = 2 := by
  norm_num [triangleEdgeWeight_def]
@[simp, grind =] lemma triangleEdgeWeight_zero_two : triangleEdgeWeight 0 2 = 3 := by
  norm_num [triangleEdgeWeight_def]
@[simp, grind =] lemma triangleEdgeWeight_two_zero : triangleEdgeWeight 2 0 = 3 := by
  norm_num [triangleEdgeWeight_def]

/-- `triangleEdgeWeight` is a positive symmetric edge weight on the complete triangle
graph `⊤ : SimpleGraph (Fin 3)`. -/
theorem isPosEdgeWeight_triangleEdgeWeight :
    (⊤ : SimpleGraph (Fin 3)).IsPosEdgeWeight triangleEdgeWeight := by
  rw [isPosEdgeWeight_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;> simp_all [triangleEdgeWeight_def]
  · fin_cases x <;> fin_cases y <;> norm_num [triangleEdgeWeight_def]

private lemma pos_vec_one_two_three : ∀ x : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) x := fun x ↦ by
  fin_cases x <;> norm_num

/-- Non-degenerate joint benchmark on `⊤ : SimpleGraph (Fin 3)` with non-constant edge weights
`triangleEdgeWeight`, non-constant vertex measure `μ = ![1, 2, 3]`, distinct exponents
`A = 2`, `B = 3`, and non-constant `h₁ = ![1, 2, 3]`, instantiating both branches (`vertexSup < 0`
with `h₂ = ![-3, -2, -1]` and `0 < vertexInf` with `h₂ = ![1, 2, 3]`) of the Tzitzéica degree
dichotomy together with solution existence and nonexistence. -/
theorem tzitzeica_triangle_benchmark_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    G.Connected ∧ G.IsPosEdgeWeight triangleEdgeWeight ∧
      (∀ x : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) x) ∧
      vertexSup (![-3, -2, -1] : Fin 3 → ℝ) < 0 ∧
      tzitzeicaDegree G triangleEdgeWeight ![1, 2, 3] 2 3 ![1, 2, 3] ![-3, -2, -1] = 1 ∧
      (∃ u, tzitzeicaMap G triangleEdgeWeight ![1, 2, 3] 2 3 ![1, 2, 3] ![-3, -2, -1] u = 0) ∧
      0 < vertexInf (![1, 2, 3] : Fin 3 → ℝ) ∧
      tzitzeicaDegree G triangleEdgeWeight ![1, 2, 3] 2 3 ![1, 2, 3] ![1, 2, 3] = 0 ∧
      ¬ ∃ u, tzitzeicaMap G triangleEdgeWeight ![1, 2, 3] 2 3 ![1, 2, 3] ![1, 2, 3] u = 0 := by
  have hG : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  have hw := isPosEdgeWeight_triangleEdgeWeight; have hμ := pos_vec_one_two_three
  have ⟨hA, hB⟩ : (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 := by norm_num
  have hneg : vertexSup (![-3, -2, -1] : Fin 3 → ℝ) < 0 :=
    vertexSup_lt_iff.mpr fun x ↦ by fin_cases x <;> norm_num
  have hpos : 0 < vertexInf (![1, 2, 3] : Fin 3 → ℝ) := lt_vertexInf_iff.mpr hμ
  exact ⟨hG, hw, hμ, hneg,
    (tzitzeicaDegree_cases hG hw hμ hμ ![-3, -2, -1] hA hB).1 hneg,
    exists_tzitzeicaMap_eq_zero_of_vertexSup_neg hG hw hμ hμ hA hB hneg, hpos,
    (tzitzeicaDegree_cases hG hw hμ hμ ![1, 2, 3] hA hB).2 hpos,
    not_exists_tzitzeicaMap_eq_zero_of_vertexInf_pos hG hw hμ hμ 2 3 hpos⟩

/-- Non-degenerate joint benchmark on `⊤ : SimpleGraph (Fin 3)` with
`triangleEdgeWeight`, `μ = ![1, 2, 3]`, `A = 2`, `B = 3`, `h₁ = ![1, 2, 3]`, and
`h₂ = ![3, 4, 5]`, instantiating the first multiplicity regime `A * vertexSup h₁ < B * vertexInf h₂`
(`2 * 3 = 6 < 9 = 3 * 3`), vanishing generalized Tzitzéica degree, global Palais–Smale compactness,
and existence of at least two distinct solutions. -/
theorem genTzitzeica_triangle_regime_one_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    G.Connected ∧ G.IsPosEdgeWeight triangleEdgeWeight ∧
      (∀ x : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) x) ∧
      (∀ x : Fin 3, 0 < (![3, 4, 5] : Fin 3 → ℝ) x) ∧
      2 * vertexSup (![1, 2, 3] : Fin 3 → ℝ) < 3 * vertexInf (![3, 4, 5] : Fin 3 → ℝ) ∧
      genTzitzeicaDegree G triangleEdgeWeight ![1, 2, 3] 2 3 ![1, 2, 3] ![3, 4, 5] = 0 ∧
      TauCeti.IsPalaisSmale
        (genTzitzeicaEnergy G triangleEdgeWeight ![1, 2, 3] 2 3 ![1, 2, 3] ![3, 4, 5]) ∧
      ∃ u₁ u₂ : Fin 3 → ℝ, u₁ ≠ u₂ ∧
        genTzitzeicaMap G triangleEdgeWeight ![1, 2, 3] 2 3 ![1, 2, 3] ![3, 4, 5] u₁ = 0 ∧
        genTzitzeicaMap G triangleEdgeWeight ![1, 2, 3] 2 3 ![1, 2, 3] ![3, 4, 5] u₂ = 0 := by
  have hG : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  have hw := isPosEdgeWeight_triangleEdgeWeight; have hμ := pos_vec_one_two_three
  have hh₂ : ∀ x : Fin 3, 0 < (![3, 4, 5] : Fin 3 → ℝ) x := fun x ↦ by fin_cases x <;> norm_num
  have ⟨hA, hB⟩ : (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 := by norm_num
  have hsup : vertexSup (![1, 2, 3] : Fin 3 → ℝ) ≤ 3 :=
    vertexSup_le_iff.mpr fun x ↦ by fin_cases x <;> norm_num
  have hinf : 3 ≤ vertexInf (![3, 4, 5] : Fin 3 → ℝ) :=
    le_vertexInf_iff.mpr fun x ↦ by fin_cases x <;> norm_num
  have hlt : 2 * vertexSup (![1, 2, 3] : Fin 3 → ℝ) < 3 * vertexInf (![3, 4, 5] : Fin 3 → ℝ) := by
    linarith
  exact ⟨hG, hw, hμ, hh₂, hlt, genTzitzeicaDegree_eq_zero hG hw hμ hμ hh₂ hA hB,
    isPalaisSmale_genTzitzeicaEnergy hG hw hμ hμ hh₂ hA hB,
    exists_two_solutions_genTzitzeica hG hw hμ hμ hh₂ hA hB (Or.inl hlt)⟩

/-- Non-degenerate joint benchmark on `⊤ : SimpleGraph (Fin 3)` with
`triangleEdgeWeight`, `μ = ![1, 2, 3]`, `A = 2`, `B = 3`, `h₁ = ![5, 6, 7]`, and
`h₂ = ![1, 2, 3]`, instantiating the second multiplicity regime
`B * vertexSup h₂ < A * vertexInf h₁` (`3 * 3 = 9 < 10 = 2 * 5`), vanishing generalized Tzitzéica
degree, global Palais–Smale compactness, and existence of at least two distinct solutions. -/
theorem genTzitzeica_triangle_regime_two_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    G.Connected ∧ G.IsPosEdgeWeight triangleEdgeWeight ∧
      (∀ x : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) x) ∧
      (∀ x : Fin 3, 0 < (![5, 6, 7] : Fin 3 → ℝ) x) ∧
      3 * vertexSup (![1, 2, 3] : Fin 3 → ℝ) < 2 * vertexInf (![5, 6, 7] : Fin 3 → ℝ) ∧
      genTzitzeicaDegree G triangleEdgeWeight ![1, 2, 3] 2 3 ![5, 6, 7] ![1, 2, 3] = 0 ∧
      TauCeti.IsPalaisSmale
        (genTzitzeicaEnergy G triangleEdgeWeight ![1, 2, 3] 2 3 ![5, 6, 7] ![1, 2, 3]) ∧
      ∃ u₁ u₂ : Fin 3 → ℝ, u₁ ≠ u₂ ∧
        genTzitzeicaMap G triangleEdgeWeight ![1, 2, 3] 2 3 ![5, 6, 7] ![1, 2, 3] u₁ = 0 ∧
        genTzitzeicaMap G triangleEdgeWeight ![1, 2, 3] 2 3 ![5, 6, 7] ![1, 2, 3] u₂ = 0 := by
  have hG : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  have hw := isPosEdgeWeight_triangleEdgeWeight; have hμ := pos_vec_one_two_three
  have hh₁ : ∀ x : Fin 3, 0 < (![5, 6, 7] : Fin 3 → ℝ) x := fun x ↦ by fin_cases x <;> norm_num
  have ⟨hA, hB⟩ : (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 := by norm_num
  have hsup : vertexSup (![1, 2, 3] : Fin 3 → ℝ) ≤ 3 :=
    vertexSup_le_iff.mpr fun x ↦ by fin_cases x <;> norm_num
  have hinf : 5 ≤ vertexInf (![5, 6, 7] : Fin 3 → ℝ) :=
    le_vertexInf_iff.mpr fun x ↦ by fin_cases x <;> norm_num
  have hgt : 3 * vertexSup (![1, 2, 3] : Fin 3 → ℝ) < 2 * vertexInf (![5, 6, 7] : Fin 3 → ℝ) := by
    linarith
  exact ⟨hG, hw, hμ, hh₁, hgt, genTzitzeicaDegree_eq_zero hG hw hμ hh₁ hμ hA hB,
    isPalaisSmale_genTzitzeicaEnergy hG hw hμ hh₁ hμ hA hB,
    exists_two_solutions_genTzitzeica hG hw hμ hh₁ hμ hA hB (Or.inr hgt)⟩

end TriangleBenchmarks

end Papers.arxiv_2505_19704
