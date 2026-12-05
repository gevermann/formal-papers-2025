module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Keisuke Sugie, Tetsuya J
   Kobayashi, "Information geometry of perturbed gradient flow systems on hypergraphs: A
   perspective towards nonequilibrium physics", arXiv:2510.27268 (v2),
   https://arxiv.org/abs/2510.27268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2510_27268.DualFoliations

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Moduli Spaces of Perturbation Fields and Dissipation Rate Decompositions

This module formalizes the global and fiberwise moduli spaces of continuous external perturbation
fields (Definitions 3.1--3.2, Remark 3.1, and Theorem 3.1) and both the general
information-geometric and quadratic Onsager/Maes-Netočný housekeeping-excess dissipation rate
decompositions (Section 4.1) for `arXiv:2510.27268v2` under standard Lean axioms:

- **Moduli spaces of continuous perturbation fields (Section 3.3)**: `PerturbationEquiv`,
  `perturbationSetoid`, coarseness relative to conservative potential perturbations
  (`coarseModuliPerturbation`, `coarseModuliPerturbation_mem_range_and_not_conservative`),
  `IsModuliSpace`, `moduliSpaceEquiv` onto `CycleSection`, `isModuliSpace_cycleSection`, and
  `schnakenbergFiberEquiv`.
- **Dissipation rate decompositions (Section 4.1)**: nonnegativity and additivity of
  `igHousekeepingRate` and `igExcessRate` (`dissipationRate_eq_igHousekeeping_add_igExcess`),
  unperturbed and steady-state specializations, and the quadratic `Matrix.PosDef` Maes-Netočný
  decomposition (`quadraticDualPot`, `maes_netocny_decomposition`).

## Main declarations

- `Papers.«arxiv-2510.27268».PerturbationEquiv`, `Papers.«arxiv-2510.27268».IsModuliSpace`,
  `Papers.«arxiv-2510.27268».moduliSpaceEquiv`,
  `Papers.«arxiv-2510.27268».isModuliSpace_cycleSection`,
  `Papers.«arxiv-2510.27268».schnakenbergFiberEquiv`
- `Papers.«arxiv-2510.27268».igHousekeepingRate`, `Papers.«arxiv-2510.27268».igExcessRate`,
  `Papers.«arxiv-2510.27268».dissipationRate_eq_igHousekeeping_add_igExcess`,
  `Papers.«arxiv-2510.27268».quadraticDualPot`,
  `Papers.«arxiv-2510.27268».maes_netocny_decomposition`

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`):
  - Section 3.3 (Definitions 3.1--3.2, Remark 3.1, Theorem 3.1).
  - Section 4.1 (dissipation rate decompositions, Eqs. (4.2) and (4.5)).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

open Filter InnerProductSpace Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

/-! ### 3. Moduli Space of Continuous Perturbation Fields -/

section ModuliSpace

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Space of continuous external perturbation fields `f^{ext} : X → ℝ^E` on `S.stateSet`. -/
abbrev ContinuousPerturbation (S : HypergraphGradientFlowSystem V E) :=
  C(S.stateSet, EuclideanSpace ℝ E)

/-- Equivalence of continuous perturbation fields via equality of isoperturbation slices. -/
def PerturbationEquiv (S : HypergraphGradientFlowSystem V E)
    (f₁ f₂ : ContinuousPerturbation S) : Prop :=
  ∀ x : S.stateSet,
    S.hypergraph.isoPerturbationForce (f₁ x) = S.hypergraph.isoPerturbationForce (f₂ x)

theorem perturbationEquiv_def (S : HypergraphGradientFlowSystem V E)
    (f₁ f₂ : ContinuousPerturbation S) :
    PerturbationEquiv S f₁ f₂ = ∀ x : S.stateSet,
      S.hypergraph.isoPerturbationForce (f₁ x) = S.hypergraph.isoPerturbationForce (f₂ x) := by
  rw [PerturbationEquiv]

@[simp, grind =]
theorem perturbationEquiv_iff (S : HypergraphGradientFlowSystem V E)
    (f₁ f₂ : ContinuousPerturbation S) :
    PerturbationEquiv S f₁ f₂ ↔ ∀ x : S.stateSet,
      S.hypergraph.isoPerturbationForce (f₁ x) = S.hypergraph.isoPerturbationForce (f₂ x) := by
  rw [PerturbationEquiv]

/-- Characterization of `PerturbationEquiv` by membership of `f₁ x - f₂ x` in
`LinearMap.range S.hypergraph.gradH`. -/
theorem perturbationEquiv_iff_sub_mem_range_gradH (S : HypergraphGradientFlowSystem V E)
    (f₁ f₂ : ContinuousPerturbation S) :
    PerturbationEquiv S f₁ f₂ ↔
      ∀ x : S.stateSet, f₁ x - f₂ x ∈ LinearMap.range S.hypergraph.gradH :=
  (perturbationEquiv_iff S f₁ f₂).trans
    (forall_congr' fun x ↦ isoPerturbationForce_eq_iff S.hypergraph (f₁ x) (f₂ x))

/-- Setoid of continuous perturbation fields modulo discrete-gradient perturbations. -/
def perturbationSetoid (S : HypergraphGradientFlowSystem V E) :
    Setoid (ContinuousPerturbation S) where
  r := PerturbationEquiv S
  iseqv := ⟨fun _ _ ↦ rfl, fun h x ↦ (h x).symm, fun h₁ h₂ x ↦ (h₁ x).trans (h₂ x)⟩

/-- Every continuous potential perturbation `x ↦ grad_H[-∇Etilde(x)]` is equivalent to `0`. -/
theorem perturbationEquiv_zero_of_potential (S : HypergraphGradientFlowSystem V E)
    (Etilde : EuclideanSpace ℝ V → ℝ) (f : ContinuousPerturbation S)
    (hf : ∀ x : S.stateSet, f x = S.hypergraph.gradH (-gradient Etilde x.1)) :
    PerturbationEquiv S f 0 := by
  rw [perturbationEquiv_iff_sub_mem_range_gradH]; intro x
  rw [ContinuousMap.zero_apply, sub_zero, hf x]; exact ⟨-gradient Etilde x.1, rfl⟩

/-- Explicit 3-vertex, 2-edge directed graph (`0 → 1` and `0 → 2`) witnessing coarseness of
`PerturbationEquiv` relative to conservative potential equivalence. -/
def coarseModuliHypergraph : OrientedHypergraph (Fin 3) (Fin 2) where
  head e v := if (e = 0 ∧ v = 1) ∨ (e = 1 ∧ v = 2) then 1 else 0
  tail _ v := if v = 0 then 1 else 0

private def coarseModuliLift : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![0, x 2, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- Non-conservative linear `gradH`-valued perturbation `x ↦ gradH ![0, x₂, 0]` on `ℝ^3`. -/
def coarseModuliPerturbation (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  coarseModuliHypergraph.gradH (coarseModuliLift x)

/-- `coarseModuliPerturbation` is continuous and `gradH`-valued everywhere, yet admits no
differentiable scalar potential `Etilde : ℝ^3 → ℝ` with
`coarseModuliPerturbation x = gradH (-gradient Etilde x)`. -/
theorem coarseModuliPerturbation_mem_range_and_not_conservative :
    Continuous coarseModuliPerturbation ∧
      (∀ x, coarseModuliPerturbation x ∈ LinearMap.range coarseModuliHypergraph.gradH) ∧
      ¬ ∃ Etilde : EuclideanSpace ℝ (Fin 3) → ℝ, Differentiable ℝ Etilde ∧
        ∀ x, coarseModuliPerturbation x = coarseModuliHypergraph.gradH (-gradient Etilde x) := by
  refine ⟨(coarseModuliHypergraph.gradH.comp coarseModuliLift).continuous_of_finiteDimensional,
    fun x ↦ ⟨coarseModuliLift x, rfl⟩, ?_⟩
  rintro ⟨Etilde, hdiff, heq⟩
  set u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 1, 0]
  set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 1]
  have hgrad0 : ∀ w, coarseModuliHypergraph.gradH w 0 = ⟪w, u⟫_ℝ := fun w ↦ by
    simp [coarseModuliHypergraph, OrientedHypergraph.gradH_apply, Fin.sum_univ_three,
      PiLp.inner_apply, u]
  have hgrad1 : ∀ w, coarseModuliHypergraph.gradH w 1 = ⟪w, v⟫_ℝ := fun w ↦ by
    simp [coarseModuliHypergraph, OrientedHypergraph.gradH_apply, Fin.sum_univ_three,
      PiLp.inner_apply, v]
  set g : ℝ → ℝ → ℝ := fun s t ↦ Etilde (s • u + t • v)
  have hds : ∀ t : ℝ, g 1 t + t * 1 = g 0 t + t * 0 := fun t ↦ by
    have hconst : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ g r t + t * r) 0 s := fun s ↦ by
      have hγ : HasDerivAt (fun r : ℝ ↦ r • u + t • v) u s := by
        simpa using ((hasDerivAt_id s).smul_const u).add_const (t • v)
      have hdE : HasDerivAt (fun r : ℝ ↦ g r t) ⟪gradient Etilde (s • u + t • v), u⟫_ℝ s := by
        have h := (hdiff (s • u + t • v)).hasFDerivAt.comp_hasDerivAt s hγ
        rwa [← inner_gradient_left] at h
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (heq (s • u + t • v))
      rw [hgrad0, inner_neg_left] at h0
      have hc0 : coarseModuliPerturbation (s • u + t • v) 0 = t := by
        simp [coarseModuliPerturbation, coarseModuliLift, coarseModuliHypergraph,
          OrientedHypergraph.gradH_apply, Fin.sum_univ_three, u, v]
      have hval : ⟪gradient Etilde (s • u + t • v), u⟫_ℝ = -t := by linarith
      rw [hval] at hdE
      have hd_lin : HasDerivAt (fun r : ℝ ↦ t * r) t s := by
        simpa using (hasDerivAt_id s).const_mul t
      have hsum := HasDerivAt.add hdE hd_lin
      rw [neg_add_cancel] at hsum
      exact hsum
    exact is_const_of_deriv_eq_zero (fun s ↦ (hconst s).differentiableAt)
      (fun s ↦ (hconst s).deriv) 1 0
  have hdt : ∀ s : ℝ, g s 1 = g s 0 := fun s ↦ by
    have hconst : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ g s r) 0 t := fun t ↦ by
      have hγ : HasDerivAt (fun r : ℝ ↦ s • u + r • v) v t := by
        rw [show (fun r : ℝ ↦ s • u + r • v) = fun r ↦ r • v + s • u from
          funext fun r ↦ add_comm _ _]
        simpa using ((hasDerivAt_id t).smul_const v).add_const (s • u)
      have hdE : HasDerivAt (fun r : ℝ ↦ g s r) ⟪gradient Etilde (s • u + t • v), v⟫_ℝ t := by
        have h := (hdiff (s • u + t • v)).hasFDerivAt.comp_hasDerivAt t hγ
        rwa [← inner_gradient_left] at h
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (heq (s • u + t • v))
      rw [hgrad1, inner_neg_left] at h1
      have hc1 : coarseModuliPerturbation (s • u + t • v) 1 = 0 := by
        simp [coarseModuliPerturbation, coarseModuliLift, coarseModuliHypergraph,
          OrientedHypergraph.gradH_apply, Fin.sum_univ_three]
      have hval : ⟪gradient Etilde (s • u + t • v), v⟫_ℝ = 0 := by linarith
      rwa [hval] at hdE
    exact is_const_of_deriv_eq_zero (fun t ↦ (hconst t).differentiableAt)
      (fun t ↦ (hconst t).deriv) 1 0
  linarith [hds 0, hds 1, hdt 0, hdt 1]

/-- A type `M` is a moduli space for continuous perturbation fields of `S` if it is in bijection
with `Quotient (perturbationSetoid S)`. -/
def IsModuliSpace (S : HypergraphGradientFlowSystem V E) (M : Type*) : Prop :=
  Nonempty (Quotient (perturbationSetoid S) ≃ M)

theorem isModuliSpace_def (S : HypergraphGradientFlowSystem V E) (M : Type*) :
    IsModuliSpace S M = Nonempty (Quotient (perturbationSetoid S) ≃ M) := by rw [IsModuliSpace]

@[simp, grind =]
theorem isModuliSpace_iff (S : HypergraphGradientFlowSystem V E) (M : Type*) :
    IsModuliSpace S M ↔ Nonempty (Quotient (perturbationSetoid S) ≃ M) := by rw [IsModuliSpace]

/-- Space of continuous sections `s : X → ker div_H` of the cycle flux subbundle. -/
abbrev CycleSection (S : HypergraphGradientFlowSystem V E) :=
  C(S.stateSet, LinearMap.ker S.hypergraph.divH)

/-- Continuous cycle-section map `f ↦ (x ↦ fluxMap (S.dualPot x) (cycleForce ... (f x)))`. -/
def toCycleSection (S : HypergraphGradientFlowSystem V E) (f : ContinuousPerturbation S) :
    CycleSection S where
  toFun x := ⟨fluxMap (S.dualPot x.1) (cycleForce S.hypergraph (S.dualPot x.1) (f x)),
    fluxMap_cycleForce_mem_ker_divH S.hypergraph (S.isDissipation x.1 x.2) (f x)⟩
  continuous_toFun := by
    have hY : ∀ y : S.stateSet, IsDissipationPotential (S.dualPot y.1) :=
      fun y ↦ S.isDissipation y.1 y.2
    have hcf := (continuous_cycleForce_uncurry S.hypergraph hY S.continuous_dualPot
      S.continuous_fluxMap).comp (continuous_id.prodMk f.continuous)
    exact (S.continuous_fluxMap.comp (continuous_id.prodMk hcf)).subtype_mk _

/-- Continuous perturbation lift `s ↦ (x ↦ forceMap (S.dualPot x) (s x))`. -/
def ofCycleSection (S : HypergraphGradientFlowSystem V E) (s : CycleSection S) :
    ContinuousPerturbation S where
  toFun x := forceMap (S.dualPot x.1) (s x : EuclideanSpace ℝ E)
  continuous_toFun :=
    (IsDissipationPotential.continuous_forceMap_uncurry
      (Y := S.stateSet) (Ψstar := fun y : S.stateSet ↦ S.dualPot y.1)
      (fun y ↦ S.isDissipation y.1 y.2) S.continuous_dualPot S.continuous_fluxMap).comp
      (continuous_id.prodMk (continuous_subtype_val.comp s.continuous))

/-- **Canonical moduli-space equivalence** between equivalence classes of continuous perturbation
fields and continuous cycle sections `CycleSection S`. -/
def moduliSpaceEquiv (S : HypergraphGradientFlowSystem V E) :
    Quotient (perturbationSetoid S) ≃ CycleSection S where
  toFun := Quotient.lift (toCycleSection S) fun f₁ f₂ heq ↦ by
    change PerturbationEquiv S f₁ f₂ at heq
    ext x : 1; apply Subtype.ext; dsimp [toCycleSection]
    have hx : S.hypergraph.isoPerturbationForce (f₁ x) =
        S.hypergraph.isoPerturbationForce (f₂ x) := (perturbationEquiv_iff S f₁ f₂).mp heq x
    have hcf : cycleForce S.hypergraph (S.dualPot x.1) (f₁ x) =
        cycleForce S.hypergraph (S.dualPot x.1) (f₂ x) := by
      rw [cycleForce_eq_iff S.hypergraph (S.isDissipation x.1 x.2), hx]
      exact cycleForce_mem_spec S.hypergraph (S.isDissipation x.1 x.2) (f₂ x)
    rw [hcf]
  invFun s := Quotient.mk (perturbationSetoid S) (ofCycleSection S s)
  left_inv := Quotient.ind fun f ↦ Quotient.sound <| by
    change PerturbationEquiv S _ f
    rw [perturbationEquiv_iff]; intro x
    have hφ := S.isDissipation x.1 x.2
    dsimp only [Quotient.lift_mk]
    have hval : ofCycleSection S (toCycleSection S f) x =
        cycleForce S.hypergraph (S.dualPot x.1) (f x) := hφ.forceMap_fluxMap _
    rw [hval, isoPerturbationForce_eq_iff, ← neg_sub (f x)]
    exact Submodule.neg_mem _
      ((S.hypergraph.mem_isoPerturbationForce_iff (f x) _).mp
        (cycleForce_mem_spec S.hypergraph hφ (f x)).1)
  right_inv s := by
    ext x : 1; apply Subtype.ext
    have hφ := S.isDissipation x.1 x.2
    dsimp [toCycleSection, ofCycleSection]
    have hcf : cycleForce S.hypergraph (S.dualPot x.1)
        (forceMap (S.dualPot x.1) (s x : EuclideanSpace ℝ E)) =
        forceMap (S.dualPot x.1) (s x : EuclideanSpace ℝ E) := by
      rw [cycleForce_eq_iff S.hypergraph hφ]
      refine ⟨self_mem_isoPerturbationForce S.hypergraph _, ?_⟩
      rw [OrientedHypergraph.mem_isoVelocityForce_iff, hφ.fluxMap_zero, hφ.fluxMap_forceMap,
        zero_sub]
      exact Submodule.neg_mem _ (s x).2
    rw [hcf, hφ.fluxMap_forceMap]

/-- **Moduli space theorem**: `CycleSection S` is a moduli space for continuous perturbation
fields of `S`. -/
theorem isModuliSpace_cycleSection (S : HypergraphGradientFlowSystem V E) :
    IsModuliSpace S (CycleSection S) :=
  ⟨moduliSpaceEquiv S⟩

/-- **Classical Schnakenberg single-fiber specialization**: for a state-independent dissipation
potential `φ`, `(ℝ^E ⧸ img grad_H) ≃ ker div_H` via `f ↦ fluxMap φ (cycleForce H φ f)`. -/
def schnakenbergFiberEquiv (H : OrientedHypergraph V E) {φ : EuclideanSpace ℝ E → ℝ}
    (hφ : IsDissipationPotential φ) :
    (EuclideanSpace ℝ E ⧸ LinearMap.range H.gradH) ≃ LinearMap.ker H.divH where
  toFun q := Quotient.liftOn' q
    (fun f ↦ (⟨fluxMap φ (cycleForce H φ f), fluxMap_cycleForce_mem_ker_divH H hφ f⟩ :
      LinearMap.ker H.divH))
    fun f₁ f₂ hab ↦ by
      apply Subtype.ext; dsimp
      have hsub : f₁ - f₂ ∈ LinearMap.range H.gradH :=
        (Submodule.Quotient.eq (LinearMap.range H.gradH)).mp (Quotient.sound' hab)
      have heq := (isoPerturbationForce_eq_iff H f₁ f₂).mpr hsub
      have hcf : cycleForce H φ f₁ = cycleForce H φ f₂ := by
        rw [cycleForce_eq_iff H hφ, heq]; exact cycleForce_mem_spec H hφ f₂
      rw [hcf]
  invFun s := Submodule.Quotient.mk (forceMap φ (s : EuclideanSpace ℝ E))
  left_inv q := Submodule.Quotient.induction_on (LinearMap.range H.gradH) q fun f ↦ by
    refine (Submodule.Quotient.eq (LinearMap.range H.gradH)).mpr ?_
    change forceMap φ (fluxMap φ (cycleForce H φ f)) - f ∈ LinearMap.range H.gradH
    rw [hφ.forceMap_fluxMap, ← neg_sub f (cycleForce H φ f)]
    exact Submodule.neg_mem _
      ((H.mem_isoPerturbationForce_iff f _).mp (cycleForce_mem_spec H hφ f).1)
  right_inv s := by
    apply Subtype.ext
    change fluxMap φ (cycleForce H φ (forceMap φ (s : EuclideanSpace ℝ E))) = s.1
    have hcf : cycleForce H φ (forceMap φ (s : EuclideanSpace ℝ E)) =
        forceMap φ (s : EuclideanSpace ℝ E) := by
      rw [cycleForce_eq_iff H hφ]
      refine ⟨self_mem_isoPerturbationForce H _, ?_⟩
      rw [OrientedHypergraph.mem_isoVelocityForce_iff, hφ.fluxMap_zero, hφ.fluxMap_forceMap,
        zero_sub]
      exact Submodule.neg_mem _ s.2
    rw [hcf, hφ.fluxMap_forceMap]

end ModuliSpace

/-! ### 4. Information-Geometric and Quadratic Dissipation Rate Decompositions -/

section IGDecomposition

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Information-geometric housekeeping dissipation rate
`σ^{hk}_{IG}(x, j) = Ψ*(x, f^c) + D^J_x[j ‖ j^b]`. -/
def igHousekeepingRate (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) : ℝ :=
  P.dualPot x (cycleForce P.hypergraph (P.dualPot x) (P.totalForce x)) +
    fluxBregman (P.dualPot x) j (boundaryFlux P.hypergraph (P.dualPot x) j)

theorem igHousekeepingRate_def (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) :
    igHousekeepingRate P x j =
      P.dualPot x (cycleForce P.hypergraph (P.dualPot x) (P.totalForce x)) +
        fluxBregman (P.dualPot x) j (boundaryFlux P.hypergraph (P.dualPot x) j) := by
  rw [igHousekeepingRate]

/-- Information-geometric excess dissipation rate
`σ^{ex}_{IG}(x, j) = Ψ(x, j^b) + D^F_x[f_x ‖ f^c]`. -/
def igExcessRate (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) : ℝ :=
  P.primalPot x (boundaryFlux P.hypergraph (P.dualPot x) j) +
    forceBregman (P.dualPot x) (P.totalForce x)
      (cycleForce P.hypergraph (P.dualPot x) (P.totalForce x))

theorem igExcessRate_def (P : PerturbedHypergraphSystem V E) (x : EuclideanSpace ℝ V)
    (j : EuclideanSpace ℝ E) :
    igExcessRate P x j =
      P.primalPot x (boundaryFlux P.hypergraph (P.dualPot x) j) +
        forceBregman (P.dualPot x) (P.totalForce x)
          (cycleForce P.hypergraph (P.dualPot x) (P.totalForce x)) := by
  rw [igExcessRate]

/-- Nonnegativity `0 ≤ igHousekeepingRate P x j` for arbitrary flux `j`. -/
theorem igHousekeepingRate_nonneg (P : PerturbedHypergraphSystem V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet) (j : EuclideanSpace ℝ E) :
    0 ≤ igHousekeepingRate P x j := by
  have hφ := P.isDissipation x hx
  rw [igHousekeepingRate_def]
  exact add_nonneg (hφ.nonneg _) (IsDissipationPotential.fluxBregman_nonneg hφ j _)

/-- Nonnegativity `0 ≤ igExcessRate P x j` for arbitrary flux `j`. -/
theorem igExcessRate_nonneg (P : PerturbedHypergraphSystem V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet) (j : EuclideanSpace ℝ E) :
    0 ≤ igExcessRate P x j := by
  have hφ := P.isDissipation x hx
  rw [igExcessRate_def, HypergraphGradientFlowSystem.primalPot_apply]
  exact add_nonneg (hφ.legendreDual_nonneg _) (IsDissipationPotential.forceBregman_nonneg hφ _ _)

/-- **Information-geometric housekeeping-excess decomposition**: for every `x ∈ P.stateSet` and
arbitrary (possibly fluctuating) flux `j`,
`P.dissipationRate x j = igHousekeepingRate P x j + igExcessRate P x j`. -/
theorem dissipationRate_eq_igHousekeeping_add_igExcess (P : PerturbedHypergraphSystem V E)
    {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet) (j : EuclideanSpace ℝ E) :
    P.dissipationRate x j = igHousekeepingRate P x j + igExcessRate P x j := by
  have hφ := P.isDissipation x hx
  rw [PerturbedHypergraphSystem.dissipationRate_apply,
    HypergraphGradientFlowSystem.primalPot_apply, igHousekeepingRate_def, igExcessRate_def,
    HypergraphGradientFlowSystem.primalPot_apply,
    legendreDual_eq_fluxBregman_add_boundaryFlux P.hypergraph hφ j,
    dualPot_eq_forceBregman_add_cycleForce P.hypergraph hφ (P.totalForce x)]; ring

/-- **Unperturbed specialization**: when `P.extForce x = 0` and `j = P.constitutiveFlux x`,
`igHousekeepingRate P x j = 0` and `P.dissipationRate x j = igExcessRate P x j`. -/
theorem igHousekeepingRate_eq_zero_and_dissipationRate_eq_igExcess_of_unperturbed
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    (hext : P.extForce x = 0) {j : EuclideanSpace ℝ E} (hj : j = P.constitutiveFlux x) :
    igHousekeepingRate P x j = 0 ∧ P.dissipationRate x j = igExcessRate P x j := by
  have hφ := P.isDissipation x hx
  have htot_mem : P.totalForce x ∈ LinearMap.range P.hypergraph.gradH := by
    rw [PerturbedHypergraphSystem.totalForce_apply, hext, add_zero,
      HypergraphGradientFlowSystem.drivingForce_apply]
    exact ⟨-gradient P.energy x, rfl⟩
  have hcf0 : cycleForce P.hypergraph (P.dualPot x) (P.totalForce x) = 0 :=
    (cycleForce_eq_iff P.hypergraph hφ _ 0).mpr
      ⟨by simpa [OrientedHypergraph.mem_isoPerturbationForce_iff] using htot_mem,
        self_mem_isoVelocityForce P.hypergraph _ 0⟩
  have hjb : boundaryFlux P.hypergraph (P.dualPot x) j = j :=
    (boundaryFlux_eq_iff P.hypergraph hφ j j).mpr ⟨self_mem_isoVelocityFlux P.hypergraph j, by
      rw [OrientedHypergraph.mem_isoPerturbationFlux_iff, hφ.forceMap_zero, zero_sub, hj,
        PerturbedHypergraphSystem.constitutiveFlux_apply, hφ.forceMap_fluxMap]
      exact Submodule.neg_mem _ htot_mem⟩
  have hhk : igHousekeepingRate P x j = 0 := by
    rw [igHousekeepingRate_def, hcf0, hjb, hφ.map_zero, fluxBregman_self, add_zero]
  exact ⟨hhk, by rw [dissipationRate_eq_igHousekeeping_add_igExcess P hx j, hhk, zero_add]⟩

/-- **Steady-state specialization**: at a steady state `-div_H j = 0` with constitutive flux
`j = P.constitutiveFlux x`, `igExcessRate P x j = 0` and
`P.dissipationRate x j = igHousekeepingRate P x j`. -/
theorem igExcessRate_eq_zero_and_dissipationRate_eq_igHousekeeping_of_steadyState
    (P : PerturbedHypergraphSystem V E) {x : EuclideanSpace ℝ V} (hx : x ∈ P.stateSet)
    {j : EuclideanSpace ℝ E} (hss : -P.hypergraph.divH j = 0)
    (hj : j = P.constitutiveFlux x) :
    igExcessRate P x j = 0 ∧ P.dissipationRate x j = igHousekeepingRate P x j := by
  have hφ := P.isDissipation x hx
  have hj_ker : j ∈ LinearMap.ker P.hypergraph.divH := LinearMap.mem_ker.mpr (neg_eq_zero.mp hss)
  have hjb0 : boundaryFlux P.hypergraph (P.dualPot x) j = 0 :=
    (boundaryFlux_eq_iff P.hypergraph hφ j 0).mpr
      ⟨by simpa [OrientedHypergraph.mem_isoVelocityFlux_iff] using hj_ker,
        self_mem_isoPerturbationFlux P.hypergraph _ 0⟩
  have hcf_self : cycleForce P.hypergraph (P.dualPot x) (P.totalForce x) = P.totalForce x :=
    (cycleForce_eq_iff P.hypergraph hφ _ _).mpr ⟨self_mem_isoPerturbationForce P.hypergraph _, by
      rw [OrientedHypergraph.mem_isoVelocityForce_iff, hφ.fluxMap_zero, zero_sub,
        ← PerturbedHypergraphSystem.constitutiveFlux_apply, ← hj]
      exact Submodule.neg_mem _ hj_ker⟩
  have hex : igExcessRate P x j = 0 := by
    rw [igExcessRate_def, hjb0, hcf_self, HypergraphGradientFlowSystem.primalPot_apply,
      hφ.legendreDual_zero, forceBregman_self, add_zero]
  exact ⟨hex, by rw [dissipationRate_eq_igHousekeeping_add_igExcess P hx j, hex, add_zero]⟩

end IGDecomposition

section QuadraticMaesNetocny

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Quadratic Onsager dual dissipation potential `Ψ*_L(f) = (1 / 2) ‖f‖²_{L⁻¹}`. -/
def quadraticDualPot (L : Matrix E E ℝ) (f : EuclideanSpace ℝ E) : ℝ :=
  (1 / 2 : ℝ) * Matrix.weightedNorm L⁻¹ f ^ 2

theorem quadraticDualPot_def (L : Matrix E E ℝ) (f : EuclideanSpace ℝ E) :
    quadraticDualPot L f = (1 / 2 : ℝ) * Matrix.weightedNorm L⁻¹ f ^ 2 := by rw [quadraticDualPot]

@[simp, grind =]
theorem quadraticDualPot_apply (L : Matrix E E ℝ) (f : EuclideanSpace ℝ E) :
    quadraticDualPot L f = (1 / 2 : ℝ) * Matrix.weightedNorm L⁻¹ f ^ 2 := by rw [quadraticDualPot]

private lemma inner_toEuclideanLin_symm {M : Matrix E E ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ E) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]

private lemma inner_right_toEuclideanLin_comm {M : Matrix E E ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ E) :
    ⟪y, M.toEuclideanLin x⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_symm hM]

private lemma inv_toEuclideanLin_apply {A : Matrix E E ℝ} (hA : IsUnit A)
    (x : EuclideanSpace ℝ E) : A⁻¹.toEuclideanLin (A.toEuclideanLin x) = x := by
  rw [← Matrix.mul_toEuclideanLin_apply,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma self_toEuclideanLin_inv_apply {A : Matrix E E ℝ} (hA : IsUnit A)
    (x : EuclideanSpace ℝ E) : A.toEuclideanLin (A⁻¹.toEuclideanLin x) = x := by
  rw [← Matrix.mul_toEuclideanLin_apply,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma quadratic_taylor {M : Matrix E E ℝ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℝ E) :
    (1 / 2 : ℝ) * ⟪y, M.toEuclideanLin y⟫_ℝ - (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ -
      ⟪M.toEuclideanLin x, y - x⟫_ℝ =
      (1 / 2 : ℝ) * ⟪y - x, M.toEuclideanLin (y - x)⟫_ℝ := by
  simp only [map_sub, inner_sub_left, inner_sub_right]
  rw [inner_toEuclideanLin_symm hM x y, inner_toEuclideanLin_symm hM x x,
    inner_right_toEuclideanLin_comm hM x y]
  ring

/-- Exact gradient `HasGradientAt (quadraticDualPot L) (L⁻¹.toEuclideanLin f) f`. -/
theorem hasGradientAt_quadraticDualPot {L : Matrix E E ℝ} (hL : L.PosDef)
    (f : EuclideanSpace ℝ E) :
    HasGradientAt (quadraticDualPot L) (L⁻¹.toEuclideanLin f) f := by
  have hLinv : L⁻¹.PosDef := hL.inv
  rw [hasGradientAt_iff_isLittleO]
  set T : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E :=
    L⁻¹.toEuclideanLin.toContinuousLinearMap
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  set δ : ℝ := 2 * c / (‖T‖ + 1)
  filter_upwards [Metric.ball_mem_nhds f (div_pos (by positivity) (by positivity) : 0 < δ)]
    with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  simp only [quadraticDualPot_apply, Matrix.weightedNorm_sq_of_posSemidef hLinv.posSemidef,
    quadratic_taylor hLinv.isHermitian f y, Real.norm_eq_abs]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪y - f, L⁻¹.toEuclideanLin (y - f)⟫_ℝ := by
    rw [← Matrix.weightedNorm_sq_of_posSemidef hLinv.posSemidef]; positivity
  rw [abs_of_nonneg hnn]
  have hcs : ⟪y - f, L⁻¹.toEuclideanLin (y - f)⟫_ℝ ≤ (‖T‖ + 1) * ‖y - f‖ * ‖y - f‖ :=
    calc ⟪y - f, L⁻¹.toEuclideanLin (y - f)⟫_ℝ
        ≤ ‖y - f‖ * ‖T (y - f)‖ := real_inner_le_norm _ _
      _ ≤ ‖y - f‖ * (‖T‖ * ‖y - f‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm (y - f)) (norm_nonneg _)
      _ ≤ (‖T‖ + 1) * ‖y - f‖ * ‖y - f‖ := by nlinarith [norm_nonneg (y - f)]
  have hle_δ : (1 / 2 : ℝ) * ((‖T‖ + 1) * ‖y - f‖) ≤ c := by
    have hmul := mul_le_mul_of_nonneg_left hy.le (by positivity : (0 : ℝ) ≤ (1 / 2) * (‖T‖ + 1))
    have hne : (‖T‖ + 1 : ℝ) ≠ 0 := by positivity
    have hsimp : (1 / 2 : ℝ) * (‖T‖ + 1) * δ = c := by simp only [δ]; field_simp [hne]
    linarith
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_right hle_δ (norm_nonneg _))

/-- For positive definite `L`, `quadraticDualPot L` satisfies all dissipation-potential axioms. -/
theorem isDissipationPotential_quadraticDualPot {L : Matrix E E ℝ} (hL : L.PosDef) :
    IsDissipationPotential (quadraticDualPot L) := by
  have hLinv : L⁻¹.PosDef := hL.inv
  refine ⟨⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩, ?_,
    fun f ↦ by simp [quadraticDualPot_apply], by simp [quadraticDualPot_apply], ?_⟩
  · simp only [quadraticDualPot_apply, Matrix.weightedNorm_sq_of_posSemidef hLinv.posSemidef,
      smul_eq_mul]
    have hpos : 0 < ⟪x - y, L⁻¹.toEuclideanLin (x - y)⟫_ℝ := by
      rw [← Matrix.weightedNorm_sq_of_posSemidef hLinv.posSemidef]
      have hne : Matrix.weightedNorm L⁻¹ (x - y) ≠ 0 := fun h0 ↦
        hxy (sub_eq_zero.mp ((Matrix.weightedNorm_eq_zero_iff_of_posDef hLinv).mp h0))
      positivity
    have halg : a * ((1 / 2 : ℝ) * ⟪x, L⁻¹.toEuclideanLin x⟫_ℝ) +
        b * ((1 / 2 : ℝ) * ⟪y, L⁻¹.toEuclideanLin y⟫_ℝ) -
        (1 / 2 : ℝ) * ⟪a • x + b • y, L⁻¹.toEuclideanLin (a • x + b • y)⟫_ℝ =
        (1 / 2 : ℝ) * (a * b) * ⟪x - y, L⁻¹.toEuclideanLin (x - y)⟫_ℝ := by
      have hab_b : b = 1 - a := by linarith
      simp only [hab_b, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, map_sub, inner_sub_left, inner_sub_right]
      rw [inner_right_toEuclideanLin_comm hLinv.isHermitian x y]
      ring
    linarith [show 0 < (1 / 2 : ℝ) * (a * b) * ⟪x - y, L⁻¹.toEuclideanLin (x - y)⟫_ℝ by positivity]
  · rw [isOneCoercive_iff]; intro c
    obtain ⟨A, hA_conj⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hLinv.posSemidef
    have hA : Aᵀ * A = L⁻¹ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA_conj.symm
    have hA_unit : IsUnit A := (Matrix.isUnit_iff_posDef_of_transpose_mul_self hA).mpr hLinv
    set G : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E :=
      (A⁻¹ : Matrix E E ℝ).toEuclideanLin.toContinuousLinearMap
    set κ : ℝ := ‖G‖ + 1
    refine ⟨max (2 * κ ^ 2 * |c|) 0, fun y hy ↦ ?_⟩
    have hnorm_le : ‖y‖ ≤ κ * Matrix.weightedNorm L⁻¹ y := by
      rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hA]
      calc ‖y‖ = ‖G (A.toEuclideanLin y)‖ := by rw [show G (A.toEuclideanLin y) = y from
              inv_toEuclideanLin_apply hA_unit y]
        _ ≤ ‖G‖ * ‖A.toEuclideanLin y‖ := G.le_opNorm _
        _ ≤ κ * ‖A.toEuclideanLin y‖ := by
            simp only [κ]; nlinarith [norm_nonneg (A.toEuclideanLin y)]
    have hsq : ‖y‖ ^ 2 ≤ κ ^ 2 * Matrix.weightedNorm L⁻¹ y ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg y) hnorm_le 2]
    have hmul_y : 2 * κ ^ 2 * |c| * ‖y‖ ≤ ‖y‖ ^ 2 := by
      nlinarith [norm_nonneg y, le_trans (le_max_left (2 * κ ^ 2 * |c|) 0) hy]
    have hquad_ge : |c| * ‖y‖ ≤ quadraticDualPot L y := by
      rw [quadraticDualPot_apply]
      exact le_of_mul_le_mul_left (a := 2 * κ ^ 2) (by linarith) (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg y)) hquad_ge
  · have heq : quadraticDualPot L = fun f ↦
        (1 / 2 : ℝ) * ⟪f, L⁻¹.toEuclideanLin.toContinuousLinearMap f⟫_ℝ := by
      ext f; simp [quadraticDualPot_apply, Matrix.weightedNorm_sq_of_posSemidef hLinv.posSemidef]
    rw [heq]
    exact contDiff_const.mul (contDiff_id.inner ℝ L⁻¹.toEuclideanLin.toContinuousLinearMap.contDiff)

@[simp]
theorem fluxMap_quadraticDualPot {L : Matrix E E ℝ} (hL : L.PosDef) (f : EuclideanSpace ℝ E) :
    fluxMap (quadraticDualPot L) f = L⁻¹.toEuclideanLin f := by
  rw [fluxMap_apply]; exact (hasGradientAt_quadraticDualPot hL f).gradient

@[simp]
theorem legendreDual_quadraticDualPot {L : Matrix E E ℝ} (hL : L.PosDef)
    (j : EuclideanSpace ℝ E) :
    legendreDual (quadraticDualPot L) j = (1 / 2 : ℝ) * Matrix.weightedNorm L j ^ 2 := by
  have hφ := isDissipationPotential_quadraticDualPot hL
  have hflux : fluxMap (quadraticDualPot L) (L.toEuclideanLin j) = j := by
    rw [fluxMap_quadraticDualPot hL, inv_toEuclideanLin_apply hL.isUnit]
  have hval := hφ.legendreDual_fluxMap (L.toEuclideanLin j)
  rw [hflux, quadraticDualPot_apply, Matrix.weightedNorm_sq_of_posSemidef hL.inv.posSemidef,
    inv_toEuclideanLin_apply hL.isUnit, inner_toEuclideanLin_symm hL.isHermitian j j] at hval
  rw [Matrix.weightedNorm_sq_of_posSemidef hL.posSemidef]; linarith

@[simp]
theorem forceMap_quadraticDualPot {L : Matrix E E ℝ} (hL : L.PosDef) (j : EuclideanSpace ℝ E) :
    forceMap (quadraticDualPot L) j = L.toEuclideanLin j := by
  have hφ := isDissipationPotential_quadraticDualPot hL
  have hflux : fluxMap (quadraticDualPot L) (L.toEuclideanLin j) = j := by
    rw [fluxMap_quadraticDualPot hL, inv_toEuclideanLin_apply hL.isUnit]
  conv_lhs => rw [← hflux]
  exact hφ.forceMap_fluxMap _

/-- `L`-weighted orthogonal decomposition `j = j^c + j^b` into cycle and boundary fluxes. -/
theorem quadratic_flux_orthogonal_decomposition {V : Type*} [Fintype V]
    (H : OrientedHypergraph V E) {L : Matrix E E ℝ} (hL : L.PosDef) (j : EuclideanSpace ℝ E) :
    let jc := cycleFlux H (quadraticDualPot L) j
    let jb := boundaryFlux H (quadraticDualPot L) j
    j = jc + jb ∧ jc ∈ LinearMap.ker H.divH ∧
      forceMap (quadraticDualPot L) jb ∈ LinearMap.range H.gradH ∧
      (∀ u ∈ LinearMap.ker H.divH, ⟪u, L.toEuclideanLin jb⟫_ℝ = 0) := by
  have hφ := isDissipationPotential_quadraticDualPot hL
  set jc := cycleFlux H (quadraticDualPot L) j
  set jb := boundaryFlux H (quadraticDualPot L) j
  have hjc_ker := cycleFlux_mem_ker_divH H hφ j
  have hjb_eq : jb = j - jc := by
    rw [boundaryFlux_eq_iff H hφ]
    refine ⟨by rw [OrientedHypergraph.mem_isoVelocityFlux_iff, sub_sub_cancel]; exact hjc_ker, ?_⟩
    rw [OrientedHypergraph.mem_isoPerturbationFlux_iff, hφ.forceMap_zero, zero_sub,
      forceMap_quadraticDualPot hL, map_sub]
    refine Submodule.neg_mem _ ?_
    have hp := (H.mem_isoPerturbationFlux_iff (quadraticDualPot L) j jc).mp
      (cycleFlux_mem_spec H hφ j).1
    rwa [forceMap_quadraticDualPot hL, forceMap_quadraticDualPot hL] at hp
  have hjb_range := forceMap_boundaryFlux_mem_range_gradH H hφ j
  refine ⟨by rw [hjb_eq, add_sub_cancel], hjc_ker, hjb_range, fun u hu ↦ ?_⟩
  rw [← forceMap_quadraticDualPot hL]
  exact H.inner_eq_zero_of_mem_ker_divH_of_mem_range_gradH hu hjb_range

/-- `L⁻¹`-weighted orthogonal decomposition `f = f^b + f^c` into boundary and cycle forces. -/
theorem quadratic_force_orthogonal_decomposition {V : Type*} [Fintype V]
    (H : OrientedHypergraph V E) {L : Matrix E E ℝ} (hL : L.PosDef) (f : EuclideanSpace ℝ E) :
    let fb := boundaryForce H (quadraticDualPot L) f
    let fc := cycleForce H (quadraticDualPot L) f
    f = fb + fc ∧ fb ∈ LinearMap.range H.gradH ∧
      fluxMap (quadraticDualPot L) fc ∈ LinearMap.ker H.divH ∧
      (∀ w ∈ LinearMap.range H.gradH, ⟪L⁻¹.toEuclideanLin fc, w⟫_ℝ = 0) := by
  have hφ := isDissipationPotential_quadraticDualPot hL
  set fb := boundaryForce H (quadraticDualPot L) f
  set fc := cycleForce H (quadraticDualPot L) f
  have hfb_range := boundaryForce_mem_range_gradH H hφ f
  have hfc_ker := fluxMap_cycleForce_mem_ker_divH H hφ f
  have hfb_eq : fb = f - fc := by
    rw [boundaryForce_eq_iff H hφ]
    refine ⟨?_, ?_⟩
    · rw [OrientedHypergraph.mem_isoPerturbationForce_iff, zero_sub]
      exact Submodule.neg_mem _
        ((H.mem_isoPerturbationForce_iff f fc).mp (cycleForce_mem_spec H hφ f).1)
    · rw [OrientedHypergraph.mem_isoVelocityForce_iff, fluxMap_quadraticDualPot hL,
        fluxMap_quadraticDualPot hL, map_sub, sub_sub_cancel]
      rwa [fluxMap_quadraticDualPot hL] at hfc_ker
  refine ⟨by rw [hfb_eq, sub_add_cancel], hfb_range, hfc_ker, fun w hw ↦ ?_⟩
  rw [← fluxMap_quadraticDualPot hL]
  exact H.inner_eq_zero_of_mem_ker_divH_of_mem_range_gradH hfc_ker hw

/-- **Maes-Netočný quadratic dissipation decomposition**: for positive definite `L` and arbitrary
`(j, f)`, the quadratic dissipation rate splits into cycle and boundary weighted norms, and when
`f = L j` the cycle and boundary flux/force norms coincide pairwise. -/
theorem maes_netocny_decomposition {V : Type*} [Fintype V] (H : OrientedHypergraph V E)
    {L : Matrix E E ℝ} (hL : L.PosDef) (j f : EuclideanSpace ℝ E) :
    let jc := cycleFlux H (quadraticDualPot L) j
    let jb := boundaryFlux H (quadraticDualPot L) j
    let fb := boundaryForce H (quadraticDualPot L) f
    let fc := cycleForce H (quadraticDualPot L) f
    ((1 / 2 : ℝ) * Matrix.weightedNorm L j ^ 2 +
        (1 / 2 : ℝ) * Matrix.weightedNorm L⁻¹ f ^ 2 =
      (1 / 2 : ℝ) * (Matrix.weightedNorm L jc ^ 2 + Matrix.weightedNorm L⁻¹ fc ^ 2) +
        (1 / 2 : ℝ) * (Matrix.weightedNorm L jb ^ 2 + Matrix.weightedNorm L⁻¹ fb ^ 2)) ∧
    (f = L.toEuclideanLin j →
      Matrix.weightedNorm L jc ^ 2 = Matrix.weightedNorm L⁻¹ fc ^ 2 ∧
        Matrix.weightedNorm L jb ^ 2 = Matrix.weightedNorm L⁻¹ fb ^ 2) := by
  have hφ := isDissipationPotential_quadraticDualPot hL
  obtain ⟨hj_sum, hjc_ker, _, hj_orth⟩ := quadratic_flux_orthogonal_decomposition H hL j
  obtain ⟨hf_sum, hfb_range, _, hf_orth⟩ := quadratic_force_orthogonal_decomposition H hL f
  set jc := cycleFlux H (quadraticDualPot L) j
  set jb := boundaryFlux H (quadraticDualPot L) j
  set fb := boundaryForce H (quadraticDualPot L) f
  set fc := cycleForce H (quadraticDualPot L) f
  have hj_sq : Matrix.weightedNorm L j ^ 2 =
      Matrix.weightedNorm L jc ^ 2 + Matrix.weightedNorm L jb ^ 2 := by
    simp only [Matrix.weightedNorm_sq_of_posSemidef hL.posSemidef]
    rw [hj_sum, map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_right_toEuclideanLin_comm hL.isHermitian jc jb, hj_orth jc hjc_ker]; ring
  have hf_sq : Matrix.weightedNorm L⁻¹ f ^ 2 =
      Matrix.weightedNorm L⁻¹ fc ^ 2 + Matrix.weightedNorm L⁻¹ fb ^ 2 := by
    simp only [Matrix.weightedNorm_sq_of_posSemidef hL.inv.posSemidef]
    rw [hf_sum, map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_right_toEuclideanLin_comm hL.inv.isHermitian fb fc,
      real_inner_comm (L⁻¹.toEuclideanLin fc) fb, hf_orth fb hfb_range]; ring
  refine ⟨by rw [hj_sq, hf_sq]; ring, fun hfj ↦ ?_⟩
  have hjf : fluxMap (quadraticDualPot L) f = j := by
    rw [fluxMap_quadraticDualPot hL, hfj, inv_toEuclideanLin_apply hL.isUnit]
  have hfc_eq : fc = L.toEuclideanLin jc := by
    rw [← self_toEuclideanLin_inv_apply hL.isUnit fc, ← fluxMap_quadraticDualPot hL,
      fluxMap_cycleForce H hφ f, hjf]
  have hfb_eq : fb = L.toEuclideanLin jb := by
    rw [← self_toEuclideanLin_inv_apply hL.isUnit fb, ← fluxMap_quadraticDualPot hL,
      fluxMap_boundaryForce H hφ f, hjf]
  refine ⟨?_, ?_⟩
  · rw [Matrix.weightedNorm_sq_of_posSemidef hL.posSemidef,
      Matrix.weightedNorm_sq_of_posSemidef hL.inv.posSemidef, hfc_eq,
      inv_toEuclideanLin_apply hL.isUnit, inner_toEuclideanLin_symm hL.isHermitian]
  · rw [Matrix.weightedNorm_sq_of_posSemidef hL.posSemidef,
      Matrix.weightedNorm_sq_of_posSemidef hL.inv.posSemidef, hfb_eq,
      inv_toEuclideanLin_apply hL.isUnit, inner_toEuclideanLin_symm hL.isHermitian]

end QuadraticMaesNetocny

end Papers.arxiv_2510_27268
