module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua A. McGinnis, Xinbo Li, Toshiyuki
   Ogawa, Yoichiro Mori, "Isochronal Phase Reduction and Speed Correction of a Pulse in a
   Stochastic Kinematic Model", arXiv:2508.09455 (v1), https://arxiv.org/abs/2508.09455v1, DOI:
   https://doi.org/10.1137/25m1787720. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Abstract Isochronal Phase Reduction and Second-Variation Calculus

Banach-space formalization of the coupled `(u, y, z)` stochastic system from the Appendix and the
Section 3 algebraic Itô reduction on the fixed-point manifold `𝒮`, directional differentiation of
the isochronal map `π` under the improper integral sign, first- and second-variation differential
systems (including the second symmetric difference limit and repaired `ζ`-equation), and concrete
instantiations on `C(AddCircle L, ℝ)` establishing joint non-vacuity and the Appendix disproofs.

## Main declarations

* **Stationary manifold**: `stationaryManifold`, `coupledDrift`, `IsStationaryManifoldPoint`,
  `coupledDrift_eq_zero_of_mem_stationaryManifold`,
  `coupledDrift_eq_zero_on_stationaryManifold_iff`.
* **Isochronal map & Itô reduction**: `isochronalShift`, `isochronalMap`,
  `isochronalShift_stationary`, `isochronalMap_stationary`, `isochronalMap_add_phase`,
  `itoDriftOn`, `itoDiffusionCoeff`, `itoDriftOn_stationaryManifold`, `itoDiffusionCoeff_eq_mul`,
  `bilinear_sum_apply_sum`, `bilinear_diag_covariance_sum`, `integral_bilinear_noise_expansion`.
* **Integral differentiation**: `hasDerivAt_isochronalShift`,
  `hasDerivAt_firstDeriv_isochronalShift`.
* **Variational systems**: `hasDerivAt_comp_firstVariation`, `fderiv_prod_split`,
  `hasDerivAt_h_eval_firstVariation`, `IsFirstVariationSol`, `isFirstVariationSol_neg`,
  `tendsto_secondSymmDiff`, `tendsto_secondSymmDiff_eq_two_smul`, `tendsto_halfSecondSymmDiff`,
  `secondOrderAnsatz`, `hasDerivAt_secondOrderAnsatz`,
  `half_iteratedDeriv_two_comp_secondOrderAnsatz`,
  `half_iteratedDeriv_two_comp_secondOrderAnsatz_of_contDiffAt`,
  `half_secondFDeriv_prod_expansion`, `half_iteratedDeriv_two_h_eval_secondOrderAnsatz`,
  `half_iteratedDeriv_two_h_eval_secondOrderAnsatz_of_contDiffAt`, `IsSecondVariationSol`,
  `isSecondVariationSol_neg_iff`, `printedZetaSecondVarRhs`.
* **Torus instantiations & disproofs**: `torusDampedFlow_isStationaryManifoldPoint`,
  `torusDampedFlow_isochronalShift`, `torusDampedFlow_hasDerivAt_isochronalShift`,
  `line1455_printed_limit_atTop_false`, `line1475_printed_zeta_rhs_false`,
  `line1475_printed_zeta_rhs_breaks_sign_symmetry`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2508.09455v1`): Section 3 Itô
reduction `\label{E:pre_SDE}`–`\label{E:drift_expaned}` (lines 693–740), Section 3.1
`\label{half}` (line 832), and Appendix `\label{S:Toy_example}`–`\label{E:Drift_PDE}` (1357–1488).

## Formalization Notes
* On `main.tex` lines 1475 and 1484, the `O(ε₀²)` `ζ`-equation prints
  `h'(u_*(x₀)) ν(x₀) + h''(u_*(x₀)) v(x₀)` instead of
  `h'(u_*(x₀)) ν(x₀) + (1/2) h''(u_*(x₀)) (v(x₀))²`; the missing `1/2` and square also break the
  `±` sign symmetry claimed on line 1480. See `half_iteratedDeriv_two_h_eval_secondOrderAnsatz`,
  `line1475_printed_zeta_rhs_false`, and `line1475_printed_zeta_rhs_breaks_sign_symmetry`.
* On line 1455, the limit index prints `\epsilon_0 \to \infty`
  instead of `\epsilon_0 \to 0` (cf. `\label{half}` on line 832); see
  `line1455_printed_limit_atTop_false`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_09455

open MeasureTheory Filter Finset Set
open scoped Topology

/-! ### 1. Abstract coupled system and stationary manifold `𝒮` -/

section ManifoldSet
variable {E : Type*}

/-- Fixed-point manifold `𝒮 = {(u_*, y, z_*) | y ∈ ℝ}` in `E × ℝ × ℝ`. -/
def stationaryManifold (uStar : E) (zStar : ℝ) : Set (E × ℝ × ℝ) :=
  {p | p.1 = uStar ∧ p.2.2 = zStar}

theorem stationaryManifold_def (uStar : E) (zStar : ℝ) :
    stationaryManifold uStar zStar = {p | p.1 = uStar ∧ p.2.2 = zStar} := rfl

@[simp]
theorem mem_stationaryManifold_iff (uStar : E) (zStar : ℝ) (p : E × ℝ × ℝ) :
    p ∈ stationaryManifold uStar zStar ↔ p.1 = uStar ∧ p.2.2 = zStar := Iff.rfl

end ManifoldSet

section AbstractSystem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Deterministic drift `(f(u, z), g(ev u), h(ev u))` of the coupled `(u, y, z)` system. -/
def coupledDrift (f : E × ℝ → E) (g h : ℝ → ℝ) (ev : E →L[ℝ] ℝ) (p : E × ℝ × ℝ) : E × ℝ × ℝ :=
  (f (p.1, p.2.2), g (ev p.1), h (ev p.1))

theorem coupledDrift_def (f : E × ℝ → E) (g h : ℝ → ℝ) (ev : E →L[ℝ] ℝ) (p : E × ℝ × ℝ) :
    coupledDrift f g h ev p = (f (p.1, p.2.2), g (ev p.1), h (ev p.1)) := rfl

@[simp]
theorem coupledDrift_mk (f : E × ℝ → E) (g h : ℝ → ℝ) (ev : E →L[ℝ] ℝ) (u : E) (y z : ℝ) :
    coupledDrift f g h ev (u, y, z) = (f (u, z), g (ev u), h (ev u)) := rfl

/-- Condition that `(uStar, zStar)` generates a deterministic fixed-point line. -/
def IsStationaryManifoldPoint (f : E × ℝ → E) (g h : ℝ → ℝ) (ev : E →L[ℝ] ℝ)
    (uStar : E) (zStar : ℝ) : Prop :=
  f (uStar, zStar) = 0 ∧ g (ev uStar) = 0 ∧ h (ev uStar) = 0

@[simp]
theorem isStationaryManifoldPoint_iff (f : E × ℝ → E) (g h : ℝ → ℝ) (ev : E →L[ℝ] ℝ)
    (uStar : E) (zStar : ℝ) :
    IsStationaryManifoldPoint f g h ev uStar zStar ↔
      f (uStar, zStar) = 0 ∧ g (ev uStar) = 0 ∧ h (ev uStar) = 0 := Iff.rfl

/-- Every point on `stationaryManifold uStar zStar` has zero deterministic drift. -/
theorem coupledDrift_eq_zero_of_mem_stationaryManifold {f : E × ℝ → E} {g h : ℝ → ℝ}
    {ev : E →L[ℝ] ℝ} {uStar : E} {zStar : ℝ} {p : E × ℝ × ℝ}
    (hStat : IsStationaryManifoldPoint f g h ev uStar zStar)
    (hp : p ∈ stationaryManifold uStar zStar) : coupledDrift f g h ev p = 0 := by
  rcases hStat with ⟨hf, hg, hh⟩; rcases hp with ⟨h1, h2⟩
  simp only [coupledDrift_def, h1, h2, hf, hg, hh]; rfl

/-- Vanishing of `coupledDrift` along `y ↦ (uStar, y, zStar)` characterizes stationary points. -/
theorem coupledDrift_eq_zero_on_stationaryManifold_iff {f : E × ℝ → E} {g h : ℝ → ℝ}
    {ev : E →L[ℝ] ℝ} {uStar : E} {zStar : ℝ} :
    (∀ y : ℝ, coupledDrift f g h ev (uStar, y, zStar) = 0) ↔
      IsStationaryManifoldPoint f g h ev uStar zStar := by
  refine ⟨fun h0 ↦ ?_,
    fun hStat y ↦ coupledDrift_eq_zero_of_mem_stationaryManifold hStat ⟨rfl, rfl⟩⟩
  have h := h0 0; simp only [coupledDrift_mk, Prod.mk_eq_zero] at h; exact ⟨h.1, h.2.1, h.2.2⟩

/-! ### 2. Isochronal map `π` and Itô operator reduction on `𝒮` -/

/-- Asymptotic phase-shift functional `Θ(u₀, z₀) = ∫_{0}^{∞} g(ev(φ(s, u₀, z₀))) ds`. -/
def isochronalShift (g : ℝ → ℝ) (ev : E →L[ℝ] ℝ) (φ : ℝ → E × ℝ → E) (u₀ : E) (z₀ : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), g (ev (φ s (u₀, z₀)))

theorem isochronalShift_def (g : ℝ → ℝ) (ev : E →L[ℝ] ℝ) (φ : ℝ → E × ℝ → E) (u₀ : E) (z₀ : ℝ) :
    isochronalShift g ev φ u₀ z₀ = ∫ s in Ioi (0 : ℝ), g (ev (φ s (u₀, z₀))) := rfl

/-- Isochronal phase map `π(u₀, y₀, z₀) = y₀ + ∫_{0}^{∞} g(ev(φ(s, u₀, z₀))) ds`. -/
def isochronalMap (g : ℝ → ℝ) (ev : E →L[ℝ] ℝ) (φ : ℝ → E × ℝ → E) (u₀ : E) (y₀ z₀ : ℝ) : ℝ :=
  y₀ + isochronalShift g ev φ u₀ z₀

theorem isochronalMap_def (g : ℝ → ℝ) (ev : E →L[ℝ] ℝ) (φ : ℝ → E × ℝ → E) (u₀ : E) (y₀ z₀ : ℝ) :
    isochronalMap g ev φ u₀ y₀ z₀ = y₀ + isochronalShift g ev φ u₀ z₀ := rfl

/-- Along a stationary trajectory with `g(ev uStar) = 0`, `isochronalShift` vanishes. -/
theorem isochronalShift_stationary {g : ℝ → ℝ} {ev : E →L[ℝ] ℝ} {φ : ℝ → E × ℝ → E}
    {uStar : E} {zStar : ℝ} (hφ : ∀ s > 0, φ s (uStar, zStar) = uStar) (hg : g (ev uStar) = 0) :
    isochronalShift g ev φ uStar zStar = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by rw [hφ s hs, hg]

/-- Along a stationary trajectory with `g(ev uStar) = 0`, `isochronalMap` reduces to `y₀`. -/
theorem isochronalMap_stationary {g : ℝ → ℝ} {ev : E →L[ℝ] ℝ} {φ : ℝ → E × ℝ → E}
    {uStar : E} {zStar : ℝ} (y₀ : ℝ) (hφ : ∀ s > 0, φ s (uStar, zStar) = uStar)
    (hg : g (ev uStar) = 0) : isochronalMap g ev φ uStar y₀ zStar = y₀ := by
  rw [isochronalMap_def, isochronalShift_stationary hφ hg, add_zero]

/-- Equivariance of `isochronalMap` under additive shifts of the phase coordinate `y₀`. -/
theorem isochronalMap_add_phase (g : ℝ → ℝ) (ev : E →L[ℝ] ℝ) (φ : ℝ → E × ℝ → E)
    (u₀ : E) (y₀ c z₀ : ℝ) :
    isochronalMap g ev φ u₀ (y₀ + c) z₀ = isochronalMap g ev φ u₀ y₀ z₀ + c := by
  simp only [isochronalMap_def]; ring

/-- Full Itô drift `Dπ(drift) + (1/2) ∑_k D2π((σ v_k, 0, 0), (σ v_k, 0, 0))` for `u`-noise modes. -/
def itoDriftOn (Dπ : (E × ℝ × ℝ) →L[ℝ] ℝ) (D2π : (E × ℝ × ℝ) →L[ℝ] (E × ℝ × ℝ) →L[ℝ] ℝ)
    (drift : E × ℝ × ℝ) (σ : ℝ) {n : ℕ} (v : Fin n → E) : ℝ :=
  Dπ drift + (1 / 2) * ∑ k : Fin n, D2π (σ • v k, 0, 0) (σ • v k, 0, 0)

theorem itoDriftOn_def (Dπ : (E × ℝ × ℝ) →L[ℝ] ℝ) (D2π : (E × ℝ × ℝ) →L[ℝ] (E × ℝ × ℝ) →L[ℝ] ℝ)
    (drift : E × ℝ × ℝ) (σ : ℝ) {n : ℕ} (v : Fin n → E) :
    itoDriftOn Dπ D2π drift σ v =
      Dπ drift + (1 / 2) * ∑ k : Fin n, D2π (σ • v k, 0, 0) (σ • v k, 0, 0) := rfl

/-- Diffusion coefficient `Dπ(σ v, 0, 0)` for a noise mode `σ v` in the `u`-component. -/
def itoDiffusionCoeff (Dπ : (E × ℝ × ℝ) →L[ℝ] ℝ) (σ : ℝ) (v : E) : ℝ := Dπ (σ • v, 0, 0)

theorem itoDiffusionCoeff_def (Dπ : (E × ℝ × ℝ) →L[ℝ] ℝ) (σ : ℝ) (v : E) :
    itoDiffusionCoeff Dπ σ v = Dπ (σ • v, 0, 0) := rfl

/-- On `𝒮`, deterministic drift vanishes and `itoDriftOn` reduces to
`(σ² / 2) ∑_k D2π((v_k, 0, 0), (v_k, 0, 0))`. -/
theorem itoDriftOn_stationaryManifold {f : E × ℝ → E} {g h : ℝ → ℝ} {ev : E →L[ℝ] ℝ}
    {uStar : E} {zStar : ℝ} {p : E × ℝ × ℝ}
    (hStat : IsStationaryManifoldPoint f g h ev uStar zStar)
    (hp : p ∈ stationaryManifold uStar zStar)
    (Dπ : (E × ℝ × ℝ) →L[ℝ] ℝ) (D2π : (E × ℝ × ℝ) →L[ℝ] (E × ℝ × ℝ) →L[ℝ] ℝ)
    (σ : ℝ) {n : ℕ} (v : Fin n → E) :
    itoDriftOn Dπ D2π (coupledDrift f g h ev p) σ v =
      (σ ^ 2 / 2) * ∑ k : Fin n, D2π (v k, 0, 0) (v k, 0, 0) := by
  rw [itoDriftOn_def, coupledDrift_eq_zero_of_mem_stationaryManifold hStat hp, map_zero, zero_add]
  have hterm (k : Fin n) :
      D2π (σ • v k, 0, 0) (σ • v k, 0, 0) = σ ^ 2 * D2π (v k, 0, 0) (v k, 0, 0) := by
    have hs : (σ • v k, (0 : ℝ), (0 : ℝ)) = σ • (v k, (0 : ℝ), (0 : ℝ)) := by simp [Prod.smul_mk]
    rw [hs, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Linearity extraction `Dπ(σ v, 0, 0) = σ Dπ(v, 0, 0)` for each diffusion mode. -/
theorem itoDiffusionCoeff_eq_mul (Dπ : (E × ℝ × ℝ) →L[ℝ] ℝ) (σ : ℝ) (v : E) :
    itoDiffusionCoeff Dπ σ v = σ * Dπ (v, 0, 0) := by
  have hs : (σ • v, (0 : ℝ), (0 : ℝ)) = σ • (v, (0 : ℝ), (0 : ℝ)) := by simp [Prod.smul_mk]
  rw [itoDiffusionCoeff_def, hs, map_smul, smul_eq_mul]

/-- Bilinear expansion of `B (∑_i c_i v_i) (∑_j c_j v_j)` into a double sum over `Fin n × Fin n`. -/
theorem bilinear_sum_apply_sum (B : E →L[ℝ] E →L[ℝ] ℝ) {n : ℕ} (c : Fin n → ℝ) (v : Fin n → E) :
    B (∑ i : Fin n, c i • v i) (∑ j : Fin n, c j • v j) =
      ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * B (v i) (v j) := by
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Algebraic cross-term cancellation under diagonal covariance `Cov(i, j) = δ_{i,j} dt`. -/
theorem bilinear_diag_covariance_sum (B : E →L[ℝ] E →L[ℝ] ℝ) {n : ℕ} (v : Fin n → E) (dt : ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (if i = j then dt else 0) * B (v i) (v j) =
      dt * ∑ i : Fin n, B (v i) (v i) := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]

/-- Measure-theoretic cross-term cancellation under `𝔼[dW_i dW_j] = δ_{i,j} dt`. -/
theorem integral_bilinear_noise_expansion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (B : E →L[ℝ] E →L[ℝ] ℝ) {n : ℕ} (v : Fin n → E) (dW : Fin n → Ω → ℝ) (dt : ℝ)
    (hint : ∀ i j : Fin n, Integrable (fun x ↦ dW i x * dW j x) P)
    (hcov : ∀ i j : Fin n, ∫ x, dW i x * dW j x ∂P = if i = j then dt else 0) :
    ∫ x, B (∑ i : Fin n, dW i x • v i) (∑ j : Fin n, dW j x • v j) ∂P =
      dt * ∑ i : Fin n, B (v i) (v i) := by
  rw [show (fun x ↦ B (∑ i : Fin n, dW i x • v i) (∑ j : Fin n, dW j x • v j)) =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n, (dW i x * dW j x) * B (v i) (v j) from
        funext fun x ↦ bilinear_sum_apply_sum B (fun i ↦ dW i x) v,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).mul_const _]
  trans ∑ i : Fin n, ∑ j : Fin n, (if i = j then dt else 0) * B (v i) (v j)
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_finsetSum _ fun j _ ↦ (hint i j).mul_const _]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, hcov i j]
  · exact bilinear_diag_covariance_sum B v dt

/-! ### 3. First and second directional derivatives of `π` under the integral sign -/

/-- First directional derivative of `isochronalShift` at the stationary point `(uStar, zStar)` in
direction `v₀`, returning `∫_{0}^{∞} g'(ev uStar) ev(v(s)) ds`. -/
theorem hasDerivAt_isochronalShift {g : ℝ → ℝ} {ev : E →L[ℝ] ℝ} {φ : ℝ → E × ℝ → E}
    {φ' : ℝ → ℝ → E} {v : ℝ → E} {uStar v₀ : E} {zStar : ℝ} {U : Set ℝ} {bound : ℝ → ℝ}
    (hU : U ∈ 𝓝 (0 : ℝ)) (hφStat : ∀ s > 0, φ s (uStar, zStar) = uStar)
    (hgZero : g (ev uStar) = 0) (hv : ∀ s > 0, φ' 0 s = v s)
    (hMeas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun s ↦ g (ev (φ s (uStar + ε • v₀, zStar)))) (volume.restrict (Ioi 0)))
    (hMeas' : AEStronglyMeasurable (fun s ↦ deriv g (ev uStar) * ev (v s))
      (volume.restrict (Ioi (0 : ℝ))))
    (hBound : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ ε ∈ U,
      ‖deriv g (ev (φ s (uStar + ε • v₀, zStar))) * ev (φ' ε s)‖ ≤ bound s)
    (hBoundInt : Integrable bound (volume.restrict (Ioi (0 : ℝ))))
    (hφDiff : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ ε ∈ U,
      HasDerivAt (fun r : ℝ ↦ φ s (uStar + r • v₀, zStar)) (φ' ε s) ε)
    (hgDiff : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ ε ∈ U,
      DifferentiableAt ℝ g (ev (φ s (uStar + ε • v₀, zStar)))) :
    HasDerivAt (fun ε : ℝ ↦ isochronalShift g ev φ (uStar + ε • v₀) zStar)
      (∫ s in Ioi (0 : ℝ), deriv g (ev uStar) * ev (v s)) 0 := by
  have hInt₀ : Integrable (fun s ↦ g (ev (φ s (uStar + (0 : ℝ) • v₀, zStar))))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_zero ℝ ℝ _).congr <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      simp only [Pi.zero_apply, zero_smul, add_zero, hφStat s hs, hgZero]
  have heq : (fun s ↦ deriv g (ev uStar) * ev (v s)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s ↦ deriv g (ev (φ s (uStar + (0 : ℝ) • v₀, zStar))) * ev (φ' 0 s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [zero_smul, add_zero, hφStat s hs, hv s hs]
  have hDiff : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ ε ∈ U,
      HasDerivAt (fun r : ℝ ↦ g (ev (φ s (uStar + r • v₀, zStar))))
        (deriv g (ev (φ s (uStar + ε • v₀, zStar))) * ev (φ' ε s)) ε := by
    filter_upwards [hφDiff, hgDiff] with s hsφ hsg ε hε using
      (hsg ε hε).hasDerivAt.comp ε (ev.hasFDerivAt.comp_hasDerivAt ε (hsφ ε hε))
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hMeas hInt₀
    (hMeas'.congr heq) hBound hBoundInt hDiff).2
  rwa [integral_congr_ae heq.symm] at hres

/-- Derivative of the first-derivative integral at `ε = 0`, yielding the second-variation drift
integrand `∫_{0}^{∞} (g''(ev uStar) (ev (v s))² + g'(ev uStar) ev (d2φ s)) ds`. -/
theorem hasDerivAt_firstDeriv_isochronalShift {g : ℝ → ℝ} {ev : E →L[ℝ] ℝ} {φ : ℝ → E × ℝ → E}
    {φ' φ'' : ℝ → ℝ → E} {v d2φ : ℝ → E} {uStar v₀ : E} {zStar : ℝ} {U : Set ℝ} {bound : ℝ → ℝ}
    (hU : U ∈ 𝓝 (0 : ℝ)) (hφStat : ∀ s > 0, φ s (uStar, zStar) = uStar)
    (hv : ∀ s > 0, φ' 0 s = v s) (hd2φ : ∀ s > 0, φ'' 0 s = d2φ s)
    (hMeas₁ : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun s ↦ deriv g (ev (φ s (uStar + ε • v₀, zStar))) * ev (φ' ε s))
        (volume.restrict (Ioi (0 : ℝ))))
    (hInt₁ : Integrable (fun s ↦ deriv g (ev uStar) * ev (v s)) (volume.restrict (Ioi (0 : ℝ))))
    (hMeas₂ : AEStronglyMeasurable
      (fun s ↦ deriv (deriv g) (ev uStar) * (ev (v s)) ^ 2 + deriv g (ev uStar) * ev (d2φ s))
      (volume.restrict (Ioi (0 : ℝ))))
    (hBound : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ ε ∈ U,
      ‖deriv (deriv g) (ev (φ s (uStar + ε • v₀, zStar))) * (ev (φ' ε s)) ^ 2 +
        deriv g (ev (φ s (uStar + ε • v₀, zStar))) * ev (φ'' ε s)‖ ≤ bound s)
    (hBoundInt : Integrable bound (volume.restrict (Ioi (0 : ℝ))))
    (hφDiff : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ ε ∈ U,
      HasDerivAt (fun r : ℝ ↦ φ s (uStar + r • v₀, zStar)) (φ' ε s) ε)
    (hφ'Diff : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ ε ∈ U,
      HasDerivAt (fun r : ℝ ↦ φ' r s) (φ'' ε s) ε)
    (hg'Diff : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ ε ∈ U,
      DifferentiableAt ℝ (deriv g) (ev (φ s (uStar + ε • v₀, zStar)))) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ s in Ioi (0 : ℝ), deriv g (ev (φ s (uStar + ε • v₀, zStar))) * ev (φ' ε s))
      (∫ s in Ioi (0 : ℝ),
        (deriv (deriv g) (ev uStar) * (ev (v s)) ^ 2 + deriv g (ev uStar) * ev (d2φ s))) 0 := by
  have heq₁ : (fun s ↦ deriv g (ev uStar) * ev (v s)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s ↦ deriv g (ev (φ s (uStar + (0 : ℝ) • v₀, zStar))) * ev (φ' 0 s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [zero_smul, add_zero, hφStat s hs, hv s hs]
  have heq₂ :
      (fun s ↦ deriv (deriv g) (ev uStar) * (ev (v s)) ^ 2 + deriv g (ev uStar) * ev (d2φ s))
        =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s ↦ deriv (deriv g) (ev (φ s (uStar + (0 : ℝ) • v₀, zStar))) * (ev (φ' 0 s)) ^ 2 +
        deriv g (ev (φ s (uStar + (0 : ℝ) • v₀, zStar))) * ev (φ'' 0 s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simp only [zero_smul, add_zero, hφStat s hs, hv s hs, hd2φ s hs]
  have hDiff : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ ε ∈ U,
      HasDerivAt (fun r : ℝ ↦ deriv g (ev (φ s (uStar + r • v₀, zStar))) * ev (φ' r s))
        (deriv (deriv g) (ev (φ s (uStar + ε • v₀, zStar))) * (ev (φ' ε s)) ^ 2 +
          deriv g (ev (φ s (uStar + ε • v₀, zStar))) * ev (φ'' ε s)) ε := by
    filter_upwards [hφDiff, hφ'Diff, hg'Diff] with s hsφ hsφ' hsg' ε hε
    have h1 := (hsg' ε hε).hasDerivAt.comp ε (ev.hasFDerivAt.comp_hasDerivAt ε (hsφ ε hε))
    exact (h1.fun_mul (ev.hasFDerivAt.comp_hasDerivAt ε (hsφ' ε hε))).congr_deriv (by dsimp; ring)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hMeas₁ (hInt₁.congr heq₁)
    (hMeas₂.congr heq₂) hBound hBoundInt hDiff).2
  rwa [integral_congr_ae heq₂.symm] at hres

/-! ### 4. First- and second-variation differential systems -/

/-- First directional derivative of `ε ↦ f (uStar + ε • v, zStar + ε * z)` at `ε = 0`. -/
theorem hasDerivAt_comp_firstVariation {f : E × ℝ → E} {Df : (E × ℝ) →L[ℝ] E}
    {uStar v : E} {zStar z : ℝ} (hf : HasFDerivAt f Df (uStar, zStar)) :
    HasDerivAt (fun ε : ℝ ↦ f (uStar + ε • v, zStar + ε * z)) (Df (v, z)) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ uStar + ε • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add uStar
  have h2 : HasDerivAt (fun ε : ℝ ↦ zStar + ε * z) z 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const z).const_add zStar
  have h0 : (uStar + (0 : ℝ) • v, zStar + 0 * z) = (uStar, zStar) := by simp
  rw [← h0] at hf; exact hf.comp_hasDerivAt 0 (h1.prodMk h2)

/-- Splitting of the joint Fréchet derivative `Df (v, z) = Df (v, 0) + z • Df (0, 1)`. -/
theorem fderiv_prod_split (Df : (E × ℝ) →L[ℝ] E) (v : E) (z : ℝ) :
    Df (v, z) = Df (v, 0) + z • Df (0, 1) := by
  rw [show (v, z) = (v, (0 : ℝ)) + z • ((0 : E), (1 : ℝ)) by ext <;> simp, map_add, map_smul]

/-- First directional derivative of `ε ↦ h (ev (uStar + ε • v))` at `ε = 0`. -/
theorem hasDerivAt_h_eval_firstVariation {h : ℝ → ℝ} {ev : E →L[ℝ] ℝ} {uStar v : E}
    (hh : DifferentiableAt ℝ h (ev uStar)) :
    HasDerivAt (fun ε : ℝ ↦ h (ev (uStar + ε • v))) (deriv h (ev uStar) * ev v) 0 := by
  have hline : HasDerivAt (fun ε : ℝ ↦ uStar + ε • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add uStar
  have h0 : ev (uStar + (0 : ℝ) • v) = ev uStar := by simp
  rw [← h0] at hh
  exact (hh.hasDerivAt.comp 0 (ev.hasFDerivAt.comp_hasDerivAt 0 hline)).congr_deriv (by rw [h0])

/-- First-variation linear differential system about `(uStar, zStar)` with IC `(v₀, 0)`. -/
def IsFirstVariationSol (Df : (E × ℝ) →L[ℝ] E) (h : ℝ → ℝ) (ev : E →L[ℝ] ℝ)
    (uStar v₀ : E) (v : ℝ → E) (z : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt v (Df (v t, z t)) t) ∧
    (∀ t : ℝ, HasDerivAt z (deriv h (ev uStar) * ev (v t)) t) ∧ v 0 = v₀ ∧ z 0 = 0

@[simp]
theorem isFirstVariationSol_iff (Df : (E × ℝ) →L[ℝ] E) (h : ℝ → ℝ) (ev : E →L[ℝ] ℝ)
    (uStar v₀ : E) (v : ℝ → E) (z : ℝ → ℝ) :
    IsFirstVariationSol Df h ev uStar v₀ v z ↔
      (∀ t : ℝ, HasDerivAt v (Df (v t, z t)) t) ∧
        (∀ t : ℝ, HasDerivAt z (deriv h (ev uStar) * ev (v t)) t) ∧ v 0 = v₀ ∧ z 0 = 0 := Iff.rfl

/-- Negation symmetry of the linearized first-variation system: `(-v, -z)` solves the same linear
system with initial condition `(-v₀, 0)`. -/
theorem isFirstVariationSol_neg {Df : (E × ℝ) →L[ℝ] E} {h : ℝ → ℝ} {ev : E →L[ℝ] ℝ}
    {uStar v₀ : E} {v : ℝ → E} {z : ℝ → ℝ} (hsol : IsFirstVariationSol Df h ev uStar v₀ v z) :
    IsFirstVariationSol Df h ev uStar (-v₀) (-v) (-z) := by
  rcases hsol with ⟨hv, hz, hv0, hz0⟩
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, by simp [hv0], by simp [hz0]⟩
  · rw [show ((-v) t, (-z) t) = -(v t, z t) from rfl, map_neg]; exact (hv t).neg
  · simpa only [Pi.neg_apply, map_neg, mul_neg] using (hz t).neg

/-- Second symmetric difference limit `(ε²)⁻¹ • (γ ε - 2 • γ 0 + γ (-ε)) → w` as `ε → 0` (`ε ≠ 0`)
when `γ` is differentiable near `0` and `γ'` has derivative `w` at `0`. -/
theorem tendsto_secondSymmDiff {γ γ' : ℝ → E} {w : E}
    (hγ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (γ' t) t) (hγ' : HasDerivAt γ' w 0) :
    Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹ • (γ ε - (2 : ℝ) • γ 0 + γ (-ε))) (𝓝[≠] 0) (𝓝 w) := by
  let ψ : ℝ → E := fun t ↦ γ t - γ 0 - t • γ' 0 - ((1 / 2 : ℝ) * t ^ 2) • w
  have hnorm_uIcc {t s : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) t) : ‖s‖ ≤ ‖t‖ := by
    rcases Set.mem_uIcc.1 hs with ⟨hs0, hst⟩ | ⟨hst, hs0⟩
    · rw [Real.norm_of_nonneg hs0, Real.norm_of_nonneg (hs0.trans hst)]; exact hst
    · rw [Real.norm_of_nonpos hs0, Real.norm_of_nonpos (hst.trans hs0)]; linarith
  have hψ_tendsto : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ • ψ t) (𝓝[≠] 0) (𝓝 0) := by
    rcases Metric.mem_nhds_iff.1 hγ with ⟨r₀, hr₀, hball⟩
    rw [Metric.tendsto_nhds]; intro c hc
    rcases Metric.mem_nhds_iff.1 (hγ'.isLittleO.bound (half_pos hc)) with ⟨r₁, hr₁, hr₁b⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hr₀ hr₁)),
      self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
    have ht_lt : ‖t‖ < min r₀ r₁ := by simpa [Real.dist_eq] using ht
    have hψ' : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivWithinAt ψ (γ' s - γ' 0 - s • w) (Set.uIcc 0 t) s := fun s hs ↦ by
      have hsball : s ∈ Metric.ball (0 : ℝ) r₀ := by
        simpa [Metric.mem_ball, Real.dist_eq] using
          (hnorm_uIcc hs).trans_lt (ht_lt.trans_le (min_le_left _ _))
      have h2 : HasDerivAt (fun r : ℝ ↦ r • γ' 0) (γ' 0) s := by
        simpa only [one_smul] using (hasDerivAt_id' s).smul_const (γ' 0)
      have h3 : HasDerivAt (fun r : ℝ ↦ ((1 / 2 : ℝ) * r ^ 2) • w) (s • w) s :=
        ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ) |>.congr_deriv (by ring)).smul_const w
      exact ((((hball hsball).sub_const (γ 0)).fun_sub h2).fun_sub h3).hasDerivWithinAt
    have hψ'_bound : ∀ s ∈ Set.uIcc (0 : ℝ) t, ‖γ' s - γ' 0 - s • w‖ ≤ (c / 2) * ‖t‖ :=
      fun s hs ↦ by
        have hsb := hr₁b (by simpa [Metric.mem_ball, Real.dist_eq] using
          (hnorm_uIcc hs).trans_lt (ht_lt.trans_le (min_le_right _ _)))
        simp only [sub_zero] at hsb
        exact hsb.trans (mul_le_mul_of_nonneg_left (hnorm_uIcc hs) (half_pos hc).le)
    have hmvt := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hψ' hψ'_bound Set.left_mem_uIcc Set.right_mem_uIcc
    rw [show ψ 0 = 0 by simp [ψ], sub_zero, sub_zero] at hmvt
    have hinv : 0 ≤ (t ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg t)
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hinv]
    calc (t ^ 2)⁻¹ * ‖ψ t‖ ≤ (t ^ 2)⁻¹ * ((c / 2) * ‖t‖ * ‖t‖) :=
          mul_le_mul_of_nonneg_left hmvt hinv
      _ = c / 2 := by rw [Real.norm_eq_abs, mul_assoc, ← sq, sq_abs]; field_simp [ht0]
      _ < c := half_lt_self hc
  have hneg_map : Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [neg_zero] using
      (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t ht using neg_ne_zero.2 ht⟩
  have hsum : Tendsto (fun ε : ℝ ↦ w + ((ε ^ 2)⁻¹ • ψ ε + ((-ε) ^ 2)⁻¹ • ψ (-ε)))
      (𝓝[≠] 0) (𝓝 (w + (0 + 0))) :=
    tendsto_const_nhds.add (hψ_tendsto.add (hψ_tendsto.comp hneg_map))
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  have hψ_add : ψ ε + ψ (-ε) = γ ε - (2 : ℝ) • γ 0 + γ (-ε) - (ε ^ 2) • w := by
    simp only [ψ, neg_smul, neg_sq]; module
  rw [neg_sq, ← smul_add, hψ_add, smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hε),
    one_smul, add_sub_cancel]

/-- Second symmetric difference limit with target `2 • ν` (`D_u² φ = 2 ν`). -/
theorem tendsto_secondSymmDiff_eq_two_smul {γ γ' : ℝ → E} {ν : E}
    (hγ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (γ' t) t) (hγ' : HasDerivAt γ' ((2 : ℝ) • ν) 0) :
    Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹ • (γ ε - (2 : ℝ) • γ 0 + γ (-ε))) (𝓝[≠] 0) (𝓝 ((2 : ℝ) • ν)) :=
  tendsto_secondSymmDiff hγ hγ'

/-- Normalized second symmetric difference limit `(2 ε²)⁻¹ • (γ ε - 2 • γ 0 + γ (-ε)) → ν`. -/
theorem tendsto_halfSecondSymmDiff {γ γ' : ℝ → E} {ν : E}
    (hγ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (γ' t) t) (hγ' : HasDerivAt γ' ((2 : ℝ) • ν) 0) :
    Tendsto (fun ε : ℝ ↦ (2 * ε ^ 2)⁻¹ • (γ ε - (2 : ℝ) • γ 0 + γ (-ε))) (𝓝[≠] 0) (𝓝 ν) := by
  have h := (tendsto_secondSymmDiff_eq_two_smul hγ hγ').const_smul (2⁻¹ : ℝ)
  rw [show (2⁻¹ : ℝ) • (2 : ℝ) • ν = ν by rw [smul_smul]; norm_num] at h
  exact h.congr fun ε ↦ by rw [smul_smul, mul_inv]

/-- Signed quadratic perturbation curve
`ε ↦ (uStar + (s * ε) • v + ε² • ν, zStar + (s * ε) * z + ε² * ζ)` for `s = ±1`. -/
def secondOrderAnsatz (uStar v ν : E) (zStar z ζ s ε : ℝ) : E × ℝ :=
  (uStar + (s * ε) • v + ε ^ 2 • ν, zStar + (s * ε) * z + ε ^ 2 * ζ)

theorem secondOrderAnsatz_def (uStar v ν : E) (zStar z ζ s ε : ℝ) :
    secondOrderAnsatz uStar v ν zStar z ζ s ε =
      (uStar + (s * ε) • v + ε ^ 2 • ν, zStar + (s * ε) * z + ε ^ 2 * ζ) := rfl

@[simp]
theorem secondOrderAnsatz_zero (uStar v ν : E) (zStar z ζ s : ℝ) :
    secondOrderAnsatz uStar v ν zStar z ζ s 0 = (uStar, zStar) := by simp [secondOrderAnsatz_def]

/-- Exact derivative of `secondOrderAnsatz` at any `ε : ℝ`. -/
theorem hasDerivAt_secondOrderAnsatz (uStar v ν : E) (zStar z ζ s ε : ℝ) :
    HasDerivAt (secondOrderAnsatz uStar v ν zStar z ζ s)
      (s • v + (2 * ε) • ν, s * z + (2 * ε) * ζ) ε := by
  have h1 : HasDerivAt (fun r : ℝ ↦ uStar + (s * r) • v + r ^ 2 • ν) (s • v + (2 * ε) • ν) ε :=
    ((by simpa only [mul_one] using ((hasDerivAt_id' ε).const_mul s).smul_const v :
      HasDerivAt (fun r : ℝ ↦ (s * r) • v) (s • v) ε).const_add uStar).fun_add
      (by simpa using (hasDerivAt_pow 2 ε).smul_const ν)
  have h2 : HasDerivAt (fun r : ℝ ↦ zStar + (s * r) * z + r ^ 2 * ζ) (s * z + (2 * ε) * ζ) ε :=
    ((by simpa only [mul_one] using ((hasDerivAt_id' ε).const_mul s).mul_const z :
      HasDerivAt (fun r : ℝ ↦ (s * r) * z) (s * z) ε).const_add zStar).fun_add
      (by simpa using (hasDerivAt_pow 2 ε).mul_const ζ)
  exact h1.prodMk h2

/-- `O(ε²)` coefficient of `f (secondOrderAnsatz ... ε)` for both signs `s = ±1`, independent of
`s`: equals `f'(uStar, zStar)(ν, ζ) + (1/2) • D2f(v, z)(v, z)`. -/
theorem half_iteratedDeriv_two_comp_secondOrderAnsatz {f : E × ℝ → E}
    {f' : E × ℝ → (E × ℝ) →L[ℝ] E} {D2f : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] E}
    {uStar v ν : E} {zStar z ζ s : ℝ} (hs : s ^ 2 = 1)
    (hf : ∀ᶠ p in 𝓝 (uStar, zStar), HasFDerivAt f (f' p) p)
    (hf' : HasFDerivAt f' D2f (uStar, zStar)) :
    (1 / 2 : ℝ) • iteratedDeriv 2 (fun ε ↦ f (secondOrderAnsatz uStar v ν zStar z ζ s ε)) 0 =
      f' (uStar, zStar) (ν, ζ) + (1 / 2 : ℝ) • D2f (v, z) (v, z) := by
  let γ : ℝ → E × ℝ := secondOrderAnsatz uStar v ν zStar z ζ s
  let γ' : ℝ → E × ℝ := fun ε ↦ (s • v + (2 * ε) • ν, s * z + (2 * ε) * ζ)
  have hγ_deriv : ∀ ε : ℝ, HasDerivAt γ (γ' ε) ε :=
    hasDerivAt_secondOrderAnsatz uStar v ν zStar z ζ s
  have hγ0 : γ 0 = (uStar, zStar) := secondOrderAnsatz_zero uStar v ν zStar z ζ s
  have hderiv_ev : deriv (fun ε ↦ f (γ ε)) =ᶠ[𝓝 (0 : ℝ)] fun ε ↦ f' (γ ε) (γ' ε) := by
    rw [← hγ0] at hf
    filter_upwards [(hγ_deriv 0).continuousAt.eventually hf] with ε hε using
      (hε.comp_hasDerivAt ε (hγ_deriv ε)).deriv
  have hA : HasDerivAt (fun ε ↦ f' (γ ε)) (D2f (γ' 0)) 0 := by
    rw [← hγ0] at hf'; exact hf'.comp_hasDerivAt 0 (hγ_deriv 0)
  have hB : HasDerivAt γ' ((2 : ℝ) • (ν, ζ)) 0 :=
    HasDerivAt.prodMk
      (by simpa only [mul_one] using
        (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).smul_const ν).const_add (s • v))
      (by simpa only [mul_one, smul_eq_mul] using
        (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).mul_const ζ).const_add (s * z))
  have h2 : iteratedDeriv 2 (fun ε ↦ f (γ ε)) 0 =
      (2 : ℝ) • f' (uStar, zStar) (ν, ζ) + D2f (v, z) (v, z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      ((hA.clm_apply hB).congr_of_eventuallyEq hderiv_ev).deriv, hγ0,
      show γ' 0 = s • (v, z) by simp [γ', Prod.smul_mk], map_smul, map_smul, smul_apply, map_smul,
      smul_smul, ← sq, hs, one_smul, add_comm]
  rw [h2, smul_add, smul_smul]; norm_num

/-- `C²` specialization of `half_iteratedDeriv_two_comp_secondOrderAnsatz`. -/
theorem half_iteratedDeriv_two_comp_secondOrderAnsatz_of_contDiffAt {f : E × ℝ → E}
    {uStar v ν : E} {zStar z ζ s : ℝ} (hs : s ^ 2 = 1) (hf : ContDiffAt ℝ 2 f (uStar, zStar)) :
    (1 / 2 : ℝ) • iteratedDeriv 2 (fun ε ↦ f (secondOrderAnsatz uStar v ν zStar z ζ s ε)) 0 =
      fderiv ℝ f (uStar, zStar) (ν, ζ) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) (uStar, zStar) (v, z) (v, z) :=
  half_iteratedDeriv_two_comp_secondOrderAnsatz hs
    (by filter_upwards [hf.eventually (by simp)] with p hp using
      (hp.differentiableAt (by norm_num)).hasFDerivAt)
    ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      one_ne_zero).hasFDerivAt

/-- Explicit block expansion of `(1/2) • D2f(v, z)(v, z)` into
`(1/2) D_u² f{v, v} + z D_u D_z f{v} + (1/2) z² ∂_z² f` using Schwarz symmetry. -/
theorem half_secondFDeriv_prod_expansion {f : E × ℝ → E}
    {f' : E × ℝ → (E × ℝ) →L[ℝ] E} {D2f : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] E}
    {uStar v : E} {zStar z : ℝ}
    (hf : ∀ᶠ p in 𝓝 (uStar, zStar), HasFDerivAt f (f' p) p)
    (hf' : HasFDerivAt f' D2f (uStar, zStar)) :
    (1 / 2 : ℝ) • D2f (v, z) (v, z) =
      (1 / 2 : ℝ) • D2f (v, 0) (v, 0) + z • D2f (v, 0) (0, 1) +
        ((1 / 2 : ℝ) * z ^ 2) • D2f (0, 1) (0, 1) := by
  have hsymm := second_derivative_symmetric_of_eventually_of_real hf hf' (0, 1) (v, 0)
  rw [show (v, z) = (v, (0 : ℝ)) + z • ((0 : E), (1 : ℝ)) by ext <;> simp]
  simp only [map_add, add_apply, map_smul, smul_apply, hsymm]; module

/-- Repaired `O(ε²)` coefficient of `h (ev (uStar + (s * ε) • v + ε² • ν))` for both signs
`s = ±1`: equals `h'(ev uStar) ev ν + (1/2) h''(ev uStar) (ev v)²`. -/
theorem half_iteratedDeriv_two_h_eval_secondOrderAnsatz {h : ℝ → ℝ} {ev : E →L[ℝ] ℝ}
    {uStar v ν : E} {zStar z ζ s : ℝ} (hs : s ^ 2 = 1)
    (hh : ∀ᶠ r in 𝓝 (ev uStar), DifferentiableAt ℝ h r)
    (hh' : DifferentiableAt ℝ (deriv h) (ev uStar)) :
    iteratedDeriv 2 (fun ε ↦ h (ev (secondOrderAnsatz uStar v ν zStar z ζ s ε).1)) 0 / 2 =
      deriv h (ev uStar) * ev ν + (1 / 2) * deriv (deriv h) (ev uStar) * (ev v) ^ 2 := by
  let q : ℝ → ℝ := fun ε ↦ ev (secondOrderAnsatz uStar v ν zStar z ζ s ε).1
  let q' : ℝ → ℝ := fun ε ↦ s * ev v + 2 * ε * ev ν
  have hq_eq : q = fun ε : ℝ ↦ ev uStar + (s * ε) * ev v + ε ^ 2 * ev ν := funext fun ε ↦ by
    simp only [q, secondOrderAnsatz_def, map_add, map_smul, smul_eq_mul]
  have hq_deriv : ∀ ε : ℝ, HasDerivAt q (q' ε) ε := fun ε ↦ by
    rw [hq_eq]
    exact ((by simpa only [mul_one] using ((hasDerivAt_id' ε).const_mul s).mul_const (ev v) :
      HasDerivAt (fun r : ℝ ↦ (s * r) * ev v) (s * ev v) ε).const_add (ev uStar)).fun_add
      (by simpa using (hasDerivAt_pow 2 ε).mul_const (ev ν))
  have hq0 : q 0 = ev uStar := by simp [hq_eq]
  have hderiv_ev : deriv (fun ε ↦ h (q ε)) =ᶠ[𝓝 (0 : ℝ)] fun ε ↦ deriv h (q ε) * q' ε := by
    rw [← hq0] at hh
    filter_upwards [(hq_deriv 0).continuousAt.eventually hh] with ε hε using
      (hε.hasDerivAt.comp ε (hq_deriv ε)).deriv
  have h1 : HasDerivAt (fun ε ↦ deriv h (q ε)) (deriv (deriv h) (ev uStar) * (s * ev v)) 0 := by
    rw [← hq0] at hh'
    have hc := hh'.hasDerivAt.comp 0 (hq_deriv 0)
    rwa [hq0, show q' 0 = s * ev v by simp [q']] at hc
  have h2 : HasDerivAt q' (2 * ev ν) 0 := by
    simpa only [mul_one] using
      (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).mul_const (ev ν)).const_add (s * ev v)
  have h2d : iteratedDeriv 2 (fun ε ↦ h (q ε)) 0 =
      2 * deriv h (ev uStar) * ev ν + deriv (deriv h) (ev uStar) * (ev v) ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      ((h1.fun_mul h2).congr_of_eventuallyEq hderiv_ev).deriv, hq0]
    simp only [q', mul_zero, zero_mul, add_zero]
    linear_combination deriv (deriv h) (ev uStar) * (ev v) ^ 2 * hs
  change iteratedDeriv 2 (fun ε ↦ h (q ε)) 0 / 2 = _; rw [h2d]; ring

/-- `C²` specialization of `half_iteratedDeriv_two_h_eval_secondOrderAnsatz`. -/
theorem half_iteratedDeriv_two_h_eval_secondOrderAnsatz_of_contDiffAt {h : ℝ → ℝ} {ev : E →L[ℝ] ℝ}
    {uStar v ν : E} {zStar z ζ s : ℝ} (hs : s ^ 2 = 1) (hh : ContDiffAt ℝ 2 h (ev uStar)) :
    iteratedDeriv 2 (fun ε ↦ h (ev (secondOrderAnsatz uStar v ν zStar z ζ s ε).1)) 0 / 2 =
      deriv h (ev uStar) * ev ν + (1 / 2) * deriv (deriv h) (ev uStar) * (ev v) ^ 2 :=
  half_iteratedDeriv_two_h_eval_secondOrderAnsatz hs
    (by filter_upwards [hh.eventually (by simp)] with r hr using hr.differentiableAt (by norm_num))
    (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (ev uStar)
      (hh.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).differentiableAt one_ne_zero)

/-- Repaired second-variation differential system forced by `(v, z)` with IC `(0, 0)`. -/
def IsSecondVariationSol (Df : (E × ℝ) →L[ℝ] E) (D2f : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] E)
    (h : ℝ → ℝ) (ev : E →L[ℝ] ℝ) (uStar : E) (v : ℝ → E) (z : ℝ → ℝ)
    (ν : ℝ → E) (ζ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt ν (Df (ν t, ζ t) + (1 / 2 : ℝ) • D2f (v t, z t) (v t, z t)) t) ∧
    (∀ t : ℝ, HasDerivAt ζ
      (deriv h (ev uStar) * ev (ν t) + (1 / 2) * deriv (deriv h) (ev uStar) * (ev (v t)) ^ 2) t) ∧
    ν 0 = 0 ∧ ζ 0 = 0

@[simp]
theorem isSecondVariationSol_iff (Df : (E × ℝ) →L[ℝ] E) (D2f : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] E)
    (h : ℝ → ℝ) (ev : E →L[ℝ] ℝ) (uStar : E) (v : ℝ → E) (z : ℝ → ℝ)
    (ν : ℝ → E) (ζ : ℝ → ℝ) :
    IsSecondVariationSol Df D2f h ev uStar v z ν ζ ↔
      (∀ t : ℝ, HasDerivAt ν (Df (ν t, ζ t) + (1 / 2 : ℝ) • D2f (v t, z t) (v t, z t)) t) ∧
        (∀ t : ℝ, HasDerivAt ζ (deriv h (ev uStar) * ev (ν t) +
          (1 / 2) * deriv (deriv h) (ev uStar) * (ev (v t)) ^ 2) t) ∧ ν 0 = 0 ∧ ζ 0 = 0 := Iff.rfl

/-- Sign invariance of the repaired second-variation system under `(v, z) ↦ (-v, -z)`. -/
theorem isSecondVariationSol_neg_iff (Df : (E × ℝ) →L[ℝ] E) (D2f : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] E)
    (h : ℝ → ℝ) (ev : E →L[ℝ] ℝ) (uStar : E) (v : ℝ → E) (z : ℝ → ℝ)
    (ν : ℝ → E) (ζ : ℝ → ℝ) :
    IsSecondVariationSol Df D2f h ev uStar (-v) (-z) ν ζ ↔
      IsSecondVariationSol Df D2f h ev uStar v z ν ζ := by
  have hD2 (t : ℝ) : D2f (-v t, -z t) (-v t, -z t) = D2f (v t, z t) (v t, z t) := by
    rw [show (-v t, -z t) = -(v t, z t) from rfl, map_neg, map_neg, neg_apply, neg_neg]
  have hev (t : ℝ) : (ev (-v t)) ^ 2 = (ev (v t)) ^ 2 := by rw [map_neg, neg_sq]
  simp only [isSecondVariationSol_iff, Pi.neg_apply, hD2, hev]

end AbstractSystem

/-- Printed second-variation right-hand side `h'(ev uStar) ev ν + h''(ev uStar) ev v` missing the
factor `1/2` and quadratic exponent on `ev v`. -/
def printedZetaSecondVarRhs {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (h : ℝ → ℝ) (ev : E →L[ℝ] ℝ) (uStar v ν : E) : ℝ :=
  deriv h (ev uStar) * ev ν + deriv (deriv h) (ev uStar) * ev v

theorem printedZetaSecondVarRhs_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (h : ℝ → ℝ) (ev : E →L[ℝ] ℝ) (uStar v ν : E) :
    printedZetaSecondVarRhs h ev uStar v ν =
      deriv h (ev uStar) * ev ν + deriv (deriv h) (ev uStar) * ev v := rfl

/-! ### 5. Concrete `C(AddCircle L, ℝ)` instantiation and second-variation disproof -/

/-- On `C(AddCircle L, ℝ)` with evaluation `ContinuousMap.evalCLM ℝ x₀`, the damped system
`f(u, z) = -u`, `g(r) = r`, `h(r) = r²` has `(0, 0)` as a stationary manifold point. -/
theorem torusDampedFlow_isStationaryManifoldPoint {L : ℝ} [Fact (0 < L)] (x₀ : AddCircle L) :
    IsStationaryManifoldPoint (E := C(AddCircle L, ℝ))
      (fun p ↦ -p.1) id (fun r ↦ r ^ 2) (ContinuousMap.evalCLM ℝ x₀) 0 0 := by
  simp [isStationaryManifoldPoint_iff]

/-- For the exponentially attracting flow `φ(s, u₀, z₀) = exp(-s) • u₀` on `C(AddCircle L, ℝ)`,
the isochronal shift evaluates explicitly to `u₀ x₀`. -/
theorem torusDampedFlow_isochronalShift {L : ℝ} [Fact (0 < L)] (x₀ : AddCircle L)
    (u₀ : C(AddCircle L, ℝ)) (z₀ : ℝ) :
    isochronalShift (E := C(AddCircle L, ℝ)) id (ContinuousMap.evalCLM ℝ x₀)
      (fun s p ↦ Real.exp (-s) • p.1) u₀ z₀ = u₀ x₀ := by
  rw [isochronalShift_def]
  simp only [id_eq, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
    integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

/-- Joint intended-domain instantiation of `hasDerivAt_isochronalShift` on `C(AddCircle L, ℝ)`. -/
theorem torusDampedFlow_hasDerivAt_isochronalShift {L : ℝ} [Fact (0 < L)] (x₀ : AddCircle L)
    (v₀ : C(AddCircle L, ℝ)) :
    HasDerivAt
      (fun ε : ℝ ↦ isochronalShift (E := C(AddCircle L, ℝ)) id (ContinuousMap.evalCLM ℝ x₀)
        (fun s p ↦ Real.exp (-s) • p.1) (0 + ε • v₀) 0)
      (v₀ x₀) 0 := by
  have hmain := hasDerivAt_isochronalShift (E := C(AddCircle L, ℝ)) (g := id)
    (ev := ContinuousMap.evalCLM ℝ x₀) (φ := fun s p ↦ Real.exp (-s) • p.1)
    (φ' := fun _ s ↦ Real.exp (-s) • v₀) (v := fun s ↦ Real.exp (-s) • v₀)
    (uStar := 0) (v₀ := v₀) (zStar := 0) (U := Set.univ) (bound := fun s ↦ Real.exp (-s) * ‖v₀ x₀‖)
    Filter.univ_mem (fun s _ ↦ by simp) (by simp) (fun _ _ ↦ rfl)
    (Filter.Eventually.of_forall fun ε ↦ by
      simp only [id_eq, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, zero_add,
        smul_eq_mul]
      exact Continuous.aestronglyMeasurable (by fun_prop))
    (by simp only [deriv_id, one_mul, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
        smul_eq_mul]; exact Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun s _ _ ↦ by
      simp only [deriv_id, one_mul, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
        smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; exact le_rfl)
    (by simpa only [neg_one_mul] using
      (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)).mul_const ‖v₀ x₀‖)
    (Filter.Eventually.of_forall fun s ε _ ↦
      (by simpa only [one_smul] using ((hasDerivAt_id' ε).smul_const v₀).const_add 0 :
        HasDerivAt (fun r : ℝ ↦ (0 : C(AddCircle L, ℝ)) + r • v₀) v₀ ε).const_smul
        (Real.exp (-s)))
    (Filter.Eventually.of_forall fun _ _ _ ↦ differentiableAt_id)
  have hval : (∫ s in Ioi (0 : ℝ), deriv id ((ContinuousMap.evalCLM ℝ x₀) (0 : C(AddCircle L, ℝ)))
      * (ContinuousMap.evalCLM ℝ x₀) (Real.exp (-s) • v₀)) = v₀ x₀ := by
    simp only [deriv_id, one_mul, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
      smul_eq_mul, integral_mul_const, integral_exp_neg_Ioi_zero]
  rwa [hval] at hmain

private lemma deriv_sq_eq : deriv (fun r : ℝ ↦ r ^ 2) = fun r : ℝ ↦ 2 * r :=
  funext fun r ↦ by simp

private lemma deriv_deriv_sq_eq : deriv (deriv (fun r : ℝ ↦ r ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
  rw [deriv_sq_eq]; exact funext fun r ↦ by simp

private lemma torus_sq_secondVar_eq_nine {s : ℝ} (hs : s ^ 2 = 1) :
    iteratedDeriv 2 (fun ε : ℝ ↦ ((ContinuousMap.evalCLM ℝ (0 : AddCircle (10 : ℝ)))
      ((0 : C(AddCircle (10 : ℝ), ℝ)) + (s * ε) • ContinuousMap.const (AddCircle (10 : ℝ)) (3 : ℝ)
        + ε ^ 2 • (0 : C(AddCircle (10 : ℝ), ℝ)))) ^ 2) 0 / 2 = 9 := by
  have : Fact (0 < (10 : ℝ)) := ⟨by norm_num⟩
  have hcoeff := half_iteratedDeriv_two_h_eval_secondOrderAnsatz (E := C(AddCircle (10 : ℝ), ℝ))
    (h := fun r : ℝ ↦ r ^ 2) (ev := ContinuousMap.evalCLM ℝ (0 : AddCircle (10 : ℝ)))
    (uStar := 0) (v := ContinuousMap.const (AddCircle (10 : ℝ)) (3 : ℝ)) (ν := 0)
    (zStar := 0) (z := 0) (ζ := 0) (s := s) hs
    (Filter.Eventually.of_forall fun r ↦ (hasDerivAt_pow 2 r).differentiableAt)
    (by rw [deriv_sq_eq]; exact ((hasDerivAt_id' _).const_mul (2 : ℝ)).differentiableAt)
  rw [deriv_deriv_sq_eq, deriv_sq_eq] at hcoeff
  simp only [secondOrderAnsatz_def, ContinuousMap.evalCLM_apply, ContinuousMap.zero_apply,
    ContinuousMap.const_apply] at hcoeff ⊢
  linarith

/-- Counterexample to line 1455 (`\label{E:Second_derivative}`, `arXiv:2508.09455v1`), where the
limit is printed as `ε₀ → ∞` instead of `ε₀ → 0`: for the smooth curve
`γ(ε) = ContinuousMap.const (AddCircle 10) (1 / (1 + ε²))` in `C(AddCircle 10, ℝ)`, the second
symmetric difference quotient converges to `ContinuousMap.const _ (-2)` as `ε → 0` (`ε ≠ 0`) but
to `0 ≠ ContinuousMap.const _ (-2)` as `ε → ∞`. -/
theorem line1455_printed_limit_atTop_false :
    let γ : ℝ → C(AddCircle (10 : ℝ), ℝ) :=
      fun ε ↦ ContinuousMap.const (AddCircle (10 : ℝ)) (1 / (1 + ε ^ 2))
    let q : ℝ → C(AddCircle (10 : ℝ), ℝ) :=
      fun ε ↦ (ε ^ 2)⁻¹ • (γ ε - (2 : ℝ) • γ 0 + γ (-ε))
    let target : C(AddCircle (10 : ℝ), ℝ) := ContinuousMap.const (AddCircle (10 : ℝ)) (-2)
    Tendsto q (𝓝[≠] 0) (𝓝 target) ∧ Tendsto q atTop (𝓝 0) ∧ target ≠ 0 := by
  intro γ q target
  have : Fact (0 < (10 : ℝ)) := ⟨by norm_num⟩
  have hconst_cont : Continuous (fun r : ℝ ↦ ContinuousMap.const (AddCircle (10 : ℝ)) r) :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
  have hq_eq : ∀ {ε : ℝ}, ε ≠ 0 →
      q ε = ContinuousMap.const (AddCircle (10 : ℝ)) (-2 / (1 + ε ^ 2)) := fun {ε} hε ↦ by
    ext x
    simp only [q, γ, ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.const_apply, smul_eq_mul]
    have h1 : 1 + ε ^ 2 ≠ 0 := by positivity
    have h2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
    field_simp; ring
  have h0 : Tendsto (fun ε : ℝ ↦ -2 / (1 + ε ^ 2)) (𝓝[≠] 0) (𝓝 (-2)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ -2 / (1 + ε ^ 2)) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2)) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (fun ε : ℝ ↦ -2 / (1 + ε ^ 2)) atTop (𝓝 0) := by
    have hden : Tendsto (fun ε : ℝ ↦ 1 + ε ^ 2) atTop atTop :=
      Filter.tendsto_atTop_add_const_left _ 1
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using tendsto_const_nhds.div_atTop hden
  refine ⟨(hconst_cont.continuousAt.tendsto.comp h0).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (hq_eq hε).symm),
    (by simpa [Function.comp_def] using (hconst_cont.continuousAt.tendsto.comp hinf) :
      Tendsto (fun ε : ℝ ↦ ContinuousMap.const (AddCircle (10 : ℝ)) (-2 / (1 + ε ^ 2)))
        atTop (𝓝 0)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ε hε ↦ (hq_eq hε.ne').symm),
    fun h ↦ by
      have hv := DFunLike.congr_fun h (0 : AddCircle (10 : ℝ))
      simp [target] at hv⟩

/-- Concrete counterexample on `C(AddCircle 10, ℝ)` with `h(r) = r²`, `uStar = 0`, `v ≡ 3`, and
`ν = 0`: the exact `O(ε²)` coefficient equals `9` whereas `printedZetaSecondVarRhs` is `6 ≠ 9`. -/
theorem line1475_printed_zeta_rhs_false :
    let h : ℝ → ℝ := fun r ↦ r ^ 2
    let ev : C(AddCircle (10 : ℝ), ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (0 : AddCircle (10 : ℝ))
    let uStar : C(AddCircle (10 : ℝ), ℝ) := 0
    let v : C(AddCircle (10 : ℝ), ℝ) := ContinuousMap.const (AddCircle (10 : ℝ)) (3 : ℝ)
    let ν : C(AddCircle (10 : ℝ), ℝ) := 0
    iteratedDeriv 2 (fun ε : ℝ ↦ h (ev (uStar + ε • v + ε ^ 2 • ν))) 0 / 2 = 9 ∧
      printedZetaSecondVarRhs h ev uStar v ν = 6 ∧
      printedZetaSecondVarRhs h ev uStar v ν ≠
        iteratedDeriv 2 (fun ε : ℝ ↦ h (ev (uStar + ε • v + ε ^ 2 • ν))) 0 / 2 := by
  intro h ev uStar v ν
  have htrue : iteratedDeriv 2 (fun ε : ℝ ↦ h (ev (uStar + ε • v + ε ^ 2 • ν))) 0 / 2 = 9 := by
    simpa only [one_mul] using torus_sq_secondVar_eq_nine (s := 1) (by norm_num)
  have hprint : printedZetaSecondVarRhs h ev uStar v ν = 6 := by
    rw [printedZetaSecondVarRhs_def, deriv_deriv_sq_eq, deriv_sq_eq]
    simp only [ev, uStar, v, ν, ContinuousMap.evalCLM_apply, ContinuousMap.zero_apply,
      ContinuousMap.const_apply]; norm_num
  exact ⟨htrue, hprint, by rw [htrue, hprint]; norm_num⟩

/-- On the same `C(AddCircle 10, ℝ)` witness, the exact `O(ε²)` coefficient equals `9` for
`s = -1` as well, whereas `printedZetaSecondVarRhs` evaluates to `-6 ≠ 6` for `-v`, violating
sign symmetry under `v ↦ -v`. -/
theorem line1475_printed_zeta_rhs_breaks_sign_symmetry :
    let h : ℝ → ℝ := fun r ↦ r ^ 2
    let ev : C(AddCircle (10 : ℝ), ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (0 : AddCircle (10 : ℝ))
    let uStar : C(AddCircle (10 : ℝ), ℝ) := 0
    let v : C(AddCircle (10 : ℝ), ℝ) := ContinuousMap.const (AddCircle (10 : ℝ)) (3 : ℝ)
    let ν : C(AddCircle (10 : ℝ), ℝ) := 0
    iteratedDeriv 2 (fun ε : ℝ ↦ h (ev (uStar + (-ε) • v + ε ^ 2 • ν))) 0 / 2 = 9 ∧
      printedZetaSecondVarRhs h ev uStar (-v) ν = -6 ∧
      printedZetaSecondVarRhs h ev uStar (-v) ν ≠ printedZetaSecondVarRhs h ev uStar v ν := by
  intro h ev uStar v ν
  have htrue : iteratedDeriv 2 (fun ε : ℝ ↦ h (ev (uStar + (-ε) • v + ε ^ 2 • ν))) 0 / 2 = 9 := by
    simpa only [neg_one_mul] using torus_sq_secondVar_eq_nine (s := -1) (by norm_num)
  have hneg : printedZetaSecondVarRhs h ev uStar (-v) ν = -6 := by
    rw [printedZetaSecondVarRhs_def, deriv_deriv_sq_eq, deriv_sq_eq]
    simp only [ev, uStar, v, ν, ContinuousMap.evalCLM_apply, ContinuousMap.zero_apply,
      ContinuousMap.neg_apply, ContinuousMap.const_apply]; norm_num
  have hpos : printedZetaSecondVarRhs h ev uStar v ν = 6 := by
    rw [printedZetaSecondVarRhs_def, deriv_deriv_sq_eq, deriv_sq_eq]
    simp only [ev, uStar, v, ν, ContinuousMap.evalCLM_apply, ContinuousMap.zero_apply,
      ContinuousMap.const_apply]; norm_num
  exact ⟨htrue, hneg, by rw [hneg, hpos]; norm_num⟩

end Papers.arxiv_2508_09455
