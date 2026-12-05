module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Pietrzycki, "Cowen-Douglas operators
   and analytic continuation", arXiv:2505.05649, https://arxiv.org/abs/2505.05649. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Discrete

/-!
# Cowen--Douglas Operators, Analytic Function Spaces, and Left-Inverse Resolvents

Core definitions and Section 2–3 structural equivalences for Banach spaces of vector-valued
analytic functions equipped with a left-invertible multiplication operator `Mz` and left inverse
`L`, formalized under standard Lean axioms.

## Main declarations

* `IsCowenDouglas`: Banach-space Cowen--Douglas class `B_n(Ω)` for an open connected set
  `Ω ⊆ ℂ` and `0 < n`, together with `_def`, `_iff`, and structural accessors.
* `IsBanachAnalyticSpace`, `IsMultiplicationOp`, `IsKerAnalyticNearClosure`, `HasBezoutProperty`,
  and `IsSection2Space`: Section 2 analytic function space axioms, continuous point-evaluation maps
  (`IsBanachAnalyticSpace.evalCLM`), and kernel vanishing for `Mz - λ • 1`.
* `restrictInvariant`, `leftInvResolvent`, `cCoeff`: invariant-subspace restriction of `L`,
  resolvent operator `(1 - λ • T)⁻¹ʳ`, and defect coefficient `c_λ(f) ∈ ker L`.
* `sub_smul_leftInvResolvent_eq`, `eq_leftInvResolvent_comp_of_eq_add`,
  `inv_mem_spectrum_of_isLeftInverse_of_not_isUnit`,
  `bezout_and_ker_eq_bot_iff_isUnit_one_sub_smul`, and
  `hasBezoutProperty_iff_forall_isUnit_one_sub_smul`: Section 3 resolvent identities, spectral
  inversion for non-invertible left-invertible operators, sharp general Bezout equivalence, and
  full Section 2 Bezout equivalence via Fredholm index constancy.

## Source correspondence

Formalizes Section 1 (Cowen--Douglas class), Section 2 (analytic function space setup), and
Section 3 (Section 3 Lemma, Section 3 Theorem, and the left-inverse spectrum lemma) of
Paweł Pietrzycki, "Cowen-Douglas operators and analytic continuation", `arXiv:2505.05649`.

## Formalization Notes

See `README.md#formalization-notes` regarding the missing injectivity / Section 2 hypothesis
in the standalone Bezout-to-invertibility equivalence.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2505_05649

/-! ### Cowen--Douglas class -/

section CowenDouglas

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- A bounded linear operator `T` on a complex normed space `B` belongs to the Cowen--Douglas
class `B_n(Ω)` if `Ω ⊆ ℂ` is open and connected, `0 < n`, `Ω ⊆ spectrum ℂ T`, `T - ω • 1` is
surjective for all `ω ∈ Ω`, `⨆ ω ∈ Ω, ker (T - ω • 1)` is dense in `B`, and
`Module.rank ℂ (ker (T - ω • 1)) = n` for all `ω ∈ Ω`. -/
def IsCowenDouglas (n : ℕ) (Ω : Set ℂ) (T : B →L[ℂ] B) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ 0 < n ∧ Ω ⊆ spectrum ℂ T ∧
    (∀ ω ∈ Ω, LinearMap.range ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B) = ⊤) ∧
    (⨆ ω ∈ Ω,
      LinearMap.ker ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B)).topologicalClosure = ⊤ ∧
    (∀ ω ∈ Ω,
      Module.rank ℂ (LinearMap.ker ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B)) =
        (n : Cardinal))

/-- Definitional unfolding of `IsCowenDouglas`. -/
theorem isCowenDouglas_def (n : ℕ) (Ω : Set ℂ) (T : B →L[ℂ] B) :
    IsCowenDouglas n Ω T =
      (IsOpen Ω ∧ IsConnected Ω ∧ 0 < n ∧ Ω ⊆ spectrum ℂ T ∧
        (∀ ω ∈ Ω, LinearMap.range ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B) = ⊤) ∧
        (⨆ ω ∈ Ω,
          LinearMap.ker ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B)).topologicalClosure = ⊤ ∧
        (∀ ω ∈ Ω,
          Module.rank ℂ (LinearMap.ker ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B)) =
            (n : Cardinal))) :=
  rfl

/-- Characterization of `IsCowenDouglas` by its seven defining properties. -/
@[simp, grind =]
theorem isCowenDouglas_iff {n : ℕ} {Ω : Set ℂ} {T : B →L[ℂ] B} :
    IsCowenDouglas n Ω T ↔
      IsOpen Ω ∧ IsConnected Ω ∧ 0 < n ∧ Ω ⊆ spectrum ℂ T ∧
        (∀ ω ∈ Ω, LinearMap.range ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B) = ⊤) ∧
        (⨆ ω ∈ Ω,
          LinearMap.ker ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B)).topologicalClosure = ⊤ ∧
        (∀ ω ∈ Ω,
          Module.rank ℂ (LinearMap.ker ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B)) =
            (n : Cardinal)) :=
  Iff.rfl

/-- The base domain `Ω` of a Cowen--Douglas operator is open. -/
theorem IsCowenDouglas.isOpen {n : ℕ} {Ω : Set ℂ} {T : B →L[ℂ] B}
    (hT : IsCowenDouglas n Ω T) : IsOpen Ω :=
  hT.1

/-- The base domain `Ω` of a Cowen--Douglas operator is connected. -/
theorem IsCowenDouglas.isConnected {n : ℕ} {Ω : Set ℂ} {T : B →L[ℂ] B}
    (hT : IsCowenDouglas n Ω T) : IsConnected Ω :=
  hT.2.1

/-- The Cowen--Douglas index `n` is positive. -/
theorem IsCowenDouglas.pos {n : ℕ} {Ω : Set ℂ} {T : B →L[ℂ] B}
    (hT : IsCowenDouglas n Ω T) : 0 < n :=
  hT.2.2.1

/-- The domain `Ω` is contained in the spectrum of `T`. -/
theorem IsCowenDouglas.subset_spectrum {n : ℕ} {Ω : Set ℂ} {T : B →L[ℂ] B}
    (hT : IsCowenDouglas n Ω T) : Ω ⊆ spectrum ℂ T :=
  hT.2.2.2.1

/-- For `ω ∈ Ω`, `T - ω • 1` has full range `⊤`. -/
theorem IsCowenDouglas.range_sub_smul_eq_top {n : ℕ} {Ω : Set ℂ} {T : B →L[ℂ] B}
    (hT : IsCowenDouglas n Ω T) {ω : ℂ} (hω : ω ∈ Ω) :
    LinearMap.range ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B) = ⊤ :=
  hT.2.2.2.2.1 ω hω

/-- For `ω ∈ Ω`, `T - ω • 1` is surjective. -/
theorem IsCowenDouglas.surjective_sub_smul {n : ℕ} {Ω : Set ℂ} {T : B →L[ℂ] B}
    (hT : IsCowenDouglas n Ω T) {ω : ℂ} (hω : ω ∈ Ω) :
    Function.Surjective (T - ω • (1 : B →L[ℂ] B)) :=
  LinearMap.range_eq_top.mp (hT.range_sub_smul_eq_top hω)

/-- The eigenspaces `ker (T - ω • 1)` for `ω ∈ Ω` span a dense subspace of `B`. -/
theorem IsCowenDouglas.topologicalClosure_iSup_ker_eq_top {n : ℕ} {Ω : Set ℂ} {T : B →L[ℂ] B}
    (hT : IsCowenDouglas n Ω T) :
    (⨆ ω ∈ Ω,
      LinearMap.ker ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B)).topologicalClosure = ⊤ :=
  hT.2.2.2.2.2.1

/-- For `ω ∈ Ω`, `ker (T - ω • 1)` has `ℂ`-rank `n`. -/
theorem IsCowenDouglas.rank_ker_eq {n : ℕ} {Ω : Set ℂ} {T : B →L[ℂ] B}
    (hT : IsCowenDouglas n Ω T) {ω : ℂ} (hω : ω ∈ Ω) :
    Module.rank ℂ (LinearMap.ker ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B)) = (n : Cardinal) :=
  hT.2.2.2.2.2.2 ω hω

/-- For `ω ∈ Ω`, `ker (T - ω • 1)` is finite-dimensional over `ℂ`. -/
theorem IsCowenDouglas.finiteDimensional_ker {n : ℕ} {Ω : Set ℂ} {T : B →L[ℂ] B}
    (hT : IsCowenDouglas n Ω T) {ω : ℂ} (hω : ω ∈ Ω) :
    FiniteDimensional ℂ (LinearMap.ker ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B)) :=
  Module.rank_lt_aleph0_iff.mp ((hT.rank_ker_eq hω).trans_lt Cardinal.natCast_lt_aleph0)

/-- For `ω ∈ Ω`, `Module.finrank ℂ (ker (T - ω • 1)) = n`. -/
theorem IsCowenDouglas.finrank_ker_eq {n : ℕ} {Ω : Set ℂ} {T : B →L[ℂ] B}
    (hT : IsCowenDouglas n Ω T) {ω : ℂ} (hω : ω ∈ Ω) :
    Module.finrank ℂ (LinearMap.ker ((T - ω • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B)) = n := by
  rw [Module.finrank, hT.rank_ker_eq hω, Cardinal.toNat_natCast]

end CowenDouglas

/-! ### Analytic function space and Section 2 setup -/

section AnalyticSpace

variable {Ω : Set ℂ} {E B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- A normed space `B` realizes a Banach space of `E`-valued analytic functions on `Ω` via
`toFun : B →ₗ[ℂ] (↥Ω → E)` if `toFun` is injective, every `f : B` is complex differentiable on
`Ω` (extended by `0` outside `Ω`), and `toFun` is bounded uniformly on compact subsets of `Ω`. -/
def IsBanachAnalyticSpace (Ω : Set ℂ)
    (toFun : B →ₗ[ℂ] (↥Ω → E)) : Prop :=
  Function.Injective toFun ∧
    (∀ f : B, DifferentiableOn ℂ (Function.extend Subtype.val (toFun f) (fun _ ↦ 0)) Ω) ∧
    (∀ K ⊆ Ω, IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : B, ∀ z : ↥Ω, z.1 ∈ K → ‖toFun f z‖ ≤ C * ‖f‖)

/-- Definitional unfolding of `IsBanachAnalyticSpace`. -/
theorem isBanachAnalyticSpace_def (Ω : Set ℂ) (toFun : B →ₗ[ℂ] (↥Ω → E)) :
    IsBanachAnalyticSpace Ω toFun =
      (Function.Injective toFun ∧
        (∀ f : B, DifferentiableOn ℂ (Function.extend Subtype.val (toFun f) (fun _ ↦ 0)) Ω) ∧
        (∀ K ⊆ Ω, IsCompact K →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ f : B, ∀ z : ↥Ω, z.1 ∈ K → ‖toFun f z‖ ≤ C * ‖f‖)) :=
  rfl

/-- Characterization of `IsBanachAnalyticSpace` by its three defining properties. -/
@[simp, grind =]
theorem isBanachAnalyticSpace_iff {toFun : B →ₗ[ℂ] (↥Ω → E)} :
    IsBanachAnalyticSpace Ω toFun ↔
      Function.Injective toFun ∧
        (∀ f : B, DifferentiableOn ℂ (Function.extend Subtype.val (toFun f) (fun _ ↦ 0)) Ω) ∧
        (∀ K ⊆ Ω, IsCompact K →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ f : B, ∀ z : ↥Ω, z.1 ∈ K → ‖toFun f z‖ ≤ C * ‖f‖) :=
  Iff.rfl

/-- The evaluation map `f ↦ toFun f z` as a continuous linear map `B →L[ℂ] E` for `z : ↥Ω`. -/
def IsBanachAnalyticSpace.evalCLM {toFun : B →ₗ[ℂ] (↥Ω → E)}
    (hB : IsBanachAnalyticSpace Ω toFun) (z : ↥Ω) : B →L[ℂ] E :=
  let hK := hB.2.2 {z.1} (Set.singleton_subset_iff.mpr z.2) isCompact_singleton
  LinearMap.mkContinuous
    { toFun := fun f ↦ toFun f z
      map_add' := fun f g ↦ by simp
      map_smul' := fun c f ↦ by simp }
    (Classical.choose hK)
    (fun f ↦ (Classical.choose_spec hK).2 f z (Set.mem_singleton z.1))

/-- Evaluating `IsBanachAnalyticSpace.evalCLM z` at `f` yields `toFun f z`. -/
@[simp]
theorem IsBanachAnalyticSpace.evalCLM_apply {toFun : B →ₗ[ℂ] (↥Ω → E)}
    (hB : IsBanachAnalyticSpace Ω toFun) (z : ↥Ω) (f : B) :
    hB.evalCLM z f = toFun f z :=
  rfl

/-- Every function in a `IsBanachAnalyticSpace` is continuous on `Ω`. -/
theorem IsBanachAnalyticSpace.continuousOn_toFun {toFun : B →ₗ[ℂ] (↥Ω → E)}
    (hB : IsBanachAnalyticSpace Ω toFun) (f : B) :
    ContinuousOn (Function.extend Subtype.val (toFun f) (fun _ ↦ 0)) Ω :=
  (hB.2.1 f).continuousOn

/-- Elements of `B` whose evaluations agree everywhere on `Ω` are equal. -/
theorem IsBanachAnalyticSpace.eq_of_eqOn_domain {toFun : B →ₗ[ℂ] (↥Ω → E)}
    (hB : IsBanachAnalyticSpace Ω toFun) {f g : B}
    (hfg : ∀ z : ↥Ω, toFun f z = toFun g z) : f = g :=
  hB.1 (funext hfg)

/-- Elements of `B` whose extended functions agree on `Ω` are equal. -/
theorem IsBanachAnalyticSpace.eq_of_setEqOn {toFun : B →ₗ[ℂ] (↥Ω → E)}
    (hB : IsBanachAnalyticSpace Ω toFun) {f g : B}
    (hfg : Set.EqOn (Function.extend Subtype.val (toFun f) (fun _ ↦ 0))
      (Function.extend Subtype.val (toFun g) (fun _ ↦ 0)) Ω) : f = g :=
  hB.eq_of_eqOn_domain fun z ↦ by
    simpa only [Subtype.coe_injective.extend_apply] using hfg z.2

/-- A bounded operator `Mz` is the multiplication operator by the coordinate `z` on `Ω`
with respect to `toFun` if `toFun (Mz f) z = z.1 • toFun f z` for all `f : B` and `z : ↥Ω`. -/
def IsMultiplicationOp (Ω : Set ℂ)
    (toFun : B →ₗ[ℂ] (↥Ω → E)) (Mz : B →L[ℂ] B) : Prop :=
  ∀ (f : B) (z : ↥Ω), toFun (Mz f) z = z.1 • toFun f z

/-- Definitional unfolding of `IsMultiplicationOp`. -/
theorem isMultiplicationOp_def (Ω : Set ℂ) (toFun : B →ₗ[ℂ] (↥Ω → E)) (Mz : B →L[ℂ] B) :
    IsMultiplicationOp Ω toFun Mz =
      (∀ (f : B) (z : ↥Ω), toFun (Mz f) z = z.1 • toFun f z) :=
  rfl

/-- Characterization of `IsMultiplicationOp`. -/
@[simp, grind =]
theorem isMultiplicationOp_iff {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz : B →L[ℂ] B} :
    IsMultiplicationOp Ω toFun Mz ↔
      ∀ (f : B) (z : ↥Ω), toFun (Mz f) z = z.1 • toFun f z :=
  Iff.rfl

/-- For `lam ∈ Ω` in an open domain, `Mz - lam • 1` has trivial kernel. -/
theorem IsMultiplicationOp.ker_sub_smul_eq_bot_of_mem {toFun : B →ₗ[ℂ] (↥Ω → E)}
    {Mz : B →L[ℂ] B} (hMz : IsMultiplicationOp Ω toFun Mz)
    (hΩo : IsOpen Ω) (hB : IsBanachAnalyticSpace Ω toFun)
    {lam : ℂ} (hlam : lam ∈ Ω) :
    LinearMap.ker ((Mz - lam • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker] at hf
  change (Mz - lam • (1 : B →L[ℂ] B)) f = 0 at hf
  have hMzf : Mz f = lam • f := sub_eq_zero.mp hf
  let F : ℂ → E := Function.extend Subtype.val (toFun f) (fun _ ↦ 0)
  have hF_zero : ∀ z : ↥Ω, z.1 ≠ lam → toFun f z = 0 := by
    intro z hz
    have h1 : toFun (Mz f) z = toFun (lam • f) z := congrFun (congrArg toFun hMzf) z
    rw [hMz f z, map_smul] at h1
    change z.1 • toFun f z = lam • toFun f z at h1
    have h2 : (z.1 - lam) • toFun f z = 0 := by
      rw [sub_smul, h1, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hz)
  have hF_ev : ∀ᶠ z in 𝓝[≠] lam, F z = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hΩo.mem_nhds hlam), self_mem_nhdsWithin] with z hzΩ hzneq
    change z ∈ Ω at hzΩ
    change z ≠ lam at hzneq
    have hz_ext : F z = toFun f ⟨z, hzΩ⟩ :=
      Subtype.coe_injective.extend_apply (toFun f) (fun _ ↦ 0) ⟨z, hzΩ⟩
    rw [hz_ext]
    exact hF_zero ⟨z, hzΩ⟩ hzneq
  have hF_cont : ContinuousAt F lam :=
    (hB.continuousOn_toFun f).continuousAt (hΩo.mem_nhds hlam)
  have hF_lam : F lam = 0 :=
    tendsto_nhds_unique (hF_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hF_ev.mono fun _ h ↦ h.symm))
  refine hB.eq_of_eqOn_domain fun z ↦ ?_
  by_cases hz : z.1 = lam
  · have hz' : (⟨lam, hlam⟩ : ↥Ω) = z := Subtype.ext hz.symm
    rw [← hz']
    have hlam_ext : F lam = toFun f ⟨lam, hlam⟩ :=
      Subtype.coe_injective.extend_apply (toFun f) (fun _ ↦ 0) ⟨lam, hlam⟩
    simpa [hlam_ext] using hF_lam
  · simpa using hF_zero z hz

/-- Every vector in `ker L` extends to a function analytic on an open neighborhood of
`closure Ω`. -/
def IsKerAnalyticNearClosure (Ω : Set ℂ)
    (toFun : B →ₗ[ℂ] (↥Ω → E)) (L : B →L[ℂ] B) : Prop :=
  ∀ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B),
    ∃ U : Set ℂ, IsOpen U ∧ closure Ω ⊆ U ∧
      ∃ F : ℂ → E, AnalyticOnNhd ℂ F U ∧ ∀ z : ↥Ω, F z.1 = toFun h z

/-- Definitional unfolding of `IsKerAnalyticNearClosure`. -/
theorem isKerAnalyticNearClosure_def (Ω : Set ℂ) (toFun : B →ₗ[ℂ] (↥Ω → E)) (L : B →L[ℂ] B) :
    IsKerAnalyticNearClosure Ω toFun L =
      (∀ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B),
        ∃ U : Set ℂ, IsOpen U ∧ closure Ω ⊆ U ∧
          ∃ F : ℂ → E, AnalyticOnNhd ℂ F U ∧ ∀ z : ↥Ω, F z.1 = toFun h z) :=
  rfl

/-- Characterization of `IsKerAnalyticNearClosure`. -/
@[simp, grind =]
theorem isKerAnalyticNearClosure_iff {toFun : B →ₗ[ℂ] (↥Ω → E)} {L : B →L[ℂ] B} :
    IsKerAnalyticNearClosure Ω toFun L ↔
      ∀ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B),
        ∃ U : Set ℂ, IsOpen U ∧ closure Ω ⊆ U ∧
          ∃ F : ℂ → E, AnalyticOnNhd ℂ F U ∧ ∀ z : ↥Ω, F z.1 = toFun h z :=
  Iff.rfl

/-- The Bezout decomposition property on `Ω` for `(Mz, L)`: for every `f : B` and `lam ∈ Ω`,
there exist `g : B` and `h ∈ ker L` with `f = (Mz - lam • 1) g + h`. -/
def HasBezoutProperty (Ω : Set ℂ) (Mz L : B →L[ℂ] B) : Prop :=
  ∀ f : B, ∀ lam ∈ Ω, ∃ g : B, ∃ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B),
    f = (Mz - lam • (1 : B →L[ℂ] B)) g + h

/-- Definitional unfolding of `HasBezoutProperty`. -/
theorem hasBezoutProperty_def (Ω : Set ℂ) (Mz L : B →L[ℂ] B) :
    HasBezoutProperty Ω Mz L =
      (∀ f : B, ∀ lam ∈ Ω, ∃ g : B, ∃ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B),
        f = (Mz - lam • (1 : B →L[ℂ] B)) g + h) :=
  rfl

/-- Characterization of `HasBezoutProperty`. -/
@[simp, grind =]
theorem hasBezoutProperty_iff {Mz L : B →L[ℂ] B} :
    HasBezoutProperty Ω Mz L ↔
      ∀ f : B, ∀ lam ∈ Ω, ∃ g : B, ∃ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B),
        f = (Mz - lam • (1 : B →L[ℂ] B)) g + h :=
  Iff.rfl

/-- Bundled Section 2 assumptions on a complex normed space `B` of `E`-valued analytic functions on
an open connected domain `Ω ⊆ ℂ`, a multiplication operator `Mz`, and its left inverse `L` with
`rank (ker L) = n`. -/
structure IsSection2Space (n : ℕ) (Ω : Set ℂ)
    (toFun : B →ₗ[ℂ] (↥Ω → E)) (Mz L : B →L[ℂ] B) : Prop where
  /-- The underlying domain `Ω` is open. -/
  isOpen : IsOpen Ω
  /-- The underlying domain `Ω` is connected. -/
  isConnected : IsConnected Ω
  /-- `B` embeds continuously into holomorphic `E`-valued functions on `Ω`. -/
  isBanachAnalyticSpace : IsBanachAnalyticSpace Ω toFun
  /-- `Mz` acts as pointwise multiplication by the complex coordinate `z`. -/
  isMultiplicationOp : IsMultiplicationOp Ω toFun Mz
  /-- `L` is a bounded left inverse of `Mz`. -/
  left_inv : L ∘L Mz = 1
  /-- The kernel of `L` has `ℂ`-rank `n`. -/
  rank_ker_eq : Module.rank ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)) = (n : Cardinal)
  /-- Every vector in `ker L` extends analytically to an open neighborhood of `closure Ω`. -/
  isKerAnalyticNearClosure : IsKerAnalyticNearClosure Ω toFun L
  /-- `(Mz, L)` satisfies the Bezout property on `Ω`. -/
  hasBezoutProperty : HasBezoutProperty Ω Mz L
  /-- The spectrum of `Mz` equals `closure Ω`. -/
  spectrum_eq : spectrum ℂ Mz = closure Ω

/-- Characterization of `IsSection2Space` by its nine defining properties. -/
@[simp, grind =]
theorem isSection2Space_iff {n : ℕ} {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B} :
    IsSection2Space n Ω toFun Mz L ↔
      IsOpen Ω ∧ IsConnected Ω ∧ IsBanachAnalyticSpace Ω toFun ∧
        IsMultiplicationOp Ω toFun Mz ∧ L ∘L Mz = 1 ∧
        Module.rank ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)) = (n : Cardinal) ∧
        IsKerAnalyticNearClosure Ω toFun L ∧ HasBezoutProperty Ω Mz L ∧
        spectrum ℂ Mz = closure Ω :=
  ⟨fun h ↦ ⟨h.isOpen, h.isConnected, h.isBanachAnalyticSpace, h.isMultiplicationOp, h.left_inv,
      h.rank_ker_eq, h.isKerAnalyticNearClosure, h.hasBezoutProperty, h.spectrum_eq⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- Definitional unfolding of `IsSection2Space`. -/
theorem isSection2Space_def (n : ℕ) (Ω : Set ℂ) (toFun : B →ₗ[ℂ] (↥Ω → E)) (Mz L : B →L[ℂ] B) :
    IsSection2Space n Ω toFun Mz L =
      (IsOpen Ω ∧ IsConnected Ω ∧ IsBanachAnalyticSpace Ω toFun ∧
        IsMultiplicationOp Ω toFun Mz ∧ L ∘L Mz = 1 ∧
        Module.rank ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)) = (n : Cardinal) ∧
        IsKerAnalyticNearClosure Ω toFun L ∧ HasBezoutProperty Ω Mz L ∧
        spectrum ℂ Mz = closure Ω) :=
  propext isSection2Space_iff

/-- In a Section 2 space, `ker L` is finite-dimensional over `ℂ`. -/
theorem IsSection2Space.finiteDimensional_ker {n : ℕ} {toFun : B →ₗ[ℂ] (↥Ω → E)}
    {Mz L : B →L[ℂ] B} (h : IsSection2Space n Ω toFun Mz L) :
    FiniteDimensional ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)) :=
  Module.rank_lt_aleph0_iff.mp (h.rank_ker_eq.trans_lt Cardinal.natCast_lt_aleph0)

/-- In a Section 2 space, `Module.finrank ℂ (ker L) = n`. -/
theorem IsSection2Space.finrank_ker_eq {n : ℕ} {toFun : B →ₗ[ℂ] (↥Ω → E)}
    {Mz L : B →L[ℂ] B} (h : IsSection2Space n Ω toFun Mz L) :
    Module.finrank ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)) = n := by
  rw [Module.finrank, h.rank_ker_eq, Cardinal.toNat_natCast]

/-- When `0 < n`, `Mz` cannot be invertible because `ker L` is nontrivial. -/
theorem IsSection2Space.not_isUnit_Mz {n : ℕ} {toFun : B →ₗ[ℂ] (↥Ω → E)}
    {Mz L : B →L[ℂ] B} (h : IsSection2Space n Ω toFun Mz L) (hn : 0 < n) : ¬ IsUnit Mz := by
  have hfin := h.finiteDimensional_ker
  intro ⟨u, hu⟩
  have hL_eq : L = (u⁻¹ : (B →L[ℂ] B)ˣ) := by
    calc L = L * (Mz * (u⁻¹ : (B →L[ℂ] B)ˣ)) := by rw [← hu, Units.mul_inv, mul_one]
      _ = (L * Mz) * (u⁻¹ : (B →L[ℂ] B)ˣ) := by rw [mul_assoc]
      _ = (u⁻¹ : (B →L[ℂ] B)ˣ) := by rw [show L * Mz = 1 from h.left_inv, one_mul]
  have hML : Mz * L = 1 := by
    rw [hL_eq, ← hu, Units.mul_inv]
  have hbot : LinearMap.ker (L : B →ₗ[ℂ] B) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    calc x = (Mz * L) x := by rw [hML]; rfl
      _ = Mz (L x) := rfl
      _ = 0 := by change Mz ((L : B →ₗ[ℂ] B) x) = 0; rw [hx, map_zero]
  have hrank := h.rank_ker_eq
  rw [hbot, rank_bot] at hrank
  exact hn.ne' (Nat.cast_injective hrank.symm)

/-- When `0 < n`, `0` lies in the spectrum of `Mz`. -/
theorem IsSection2Space.zero_mem_spectrum {n : ℕ} {toFun : B →ₗ[ℂ] (↥Ω → E)}
    {Mz L : B →L[ℂ] B} (h : IsSection2Space n Ω toFun Mz L) (hn : 0 < n) :
    (0 : ℂ) ∈ spectrum ℂ Mz :=
  spectrum.zero_mem ℂ (h.not_isUnit_Mz hn)

/-- In a Section 2 space, `Mz - lam • 1` has trivial kernel for every `lam ∈ Ω`. -/
theorem IsSection2Space.ker_sub_smul_eq_bot_of_mem {n : ℕ} {toFun : B →ₗ[ℂ] (↥Ω → E)}
    {Mz L : B →L[ℂ] B} (h : IsSection2Space n Ω toFun Mz L) {lam : ℂ} (hlam : lam ∈ Ω) :
    LinearMap.ker ((Mz - lam • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B) = ⊥ :=
  h.isMultiplicationOp.ker_sub_smul_eq_bot_of_mem h.isOpen h.isBanachAnalyticSpace hlam

/-- On a Banach space, every Section 2 space has `0 < n` because `Ω` is nonempty,
`Mz - lam • 1` is injective on `Ω`, and `Ω ⊆ closure Ω = spectrum ℂ Mz`. -/
theorem IsSection2Space.pos [CompleteSpace B] {n : ℕ} {toFun : B →ₗ[ℂ] (↥Ω → E)}
    {Mz L : B →L[ℂ] B} (h : IsSection2Space n Ω toFun Mz L) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  have hker : LinearMap.ker (L : B →ₗ[ℂ] B) = ⊥ := by
    have hrank := h.rank_ker_eq
    rw [hn0, Nat.cast_zero] at hrank
    exact Submodule.rank_eq_zero.mp hrank
  obtain ⟨lam, hlam⟩ := h.isConnected.nonempty
  have hinj : Function.Injective (Mz - lam • (1 : B →L[ℂ] B)) :=
    LinearMap.ker_eq_bot.mp (h.ker_sub_smul_eq_bot_of_mem hlam)
  have hsurj : Function.Surjective (Mz - lam • (1 : B →L[ℂ] B)) := fun f ↦ by
    obtain ⟨g, hvec, hh, hEq⟩ := h.hasBezoutProperty f lam hlam
    rw [hker, Submodule.mem_bot] at hh
    exact ⟨g, by rw [hEq, hh, add_zero]⟩
  have hunit : IsUnit (algebraMap ℂ (B →L[ℂ] B) lam - Mz) := by
    have hunit' : IsUnit (Mz - lam • (1 : B →L[ℂ] B)) :=
      (ContinuousLinearMap.isUnit_iff_bijective).mpr ⟨hinj, hsurj⟩
    simpa [Algebra.algebraMap_eq_smul_one, neg_sub] using hunit'.neg
  have hspec : lam ∈ spectrum ℂ Mz := by
    rw [h.spectrum_eq]
    exact subset_closure hlam
  exact (spectrum.mem_iff.mp hspec) hunit

end AnalyticSpace

/-! ### Invariant subspace restrictions, resolvents, and `c_λ(f)` -/

section InvariantAndResolvent

/-- Restriction of a bounded operator `L : B →L[ℂ] B` to an invariant submodule `M`. -/
def restrictInvariant {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (L : B →L[ℂ] B) (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M) : M →L[ℂ] M :=
  L.restrict hM

/-- Definitional unfolding of `restrictInvariant`. -/
theorem restrictInvariant_def {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (L : B →L[ℂ] B) (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M) :
    restrictInvariant L M hM = L.restrict hM :=
  rfl

/-- Applying `restrictInvariant L M hM` agrees with `L` after coercion to `B`. -/
@[simp]
theorem restrictInvariant_apply {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (L : B →L[ℂ] B) (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M) (f : M) :
    (restrictInvariant L M hM f : B) = L f :=
  rfl

/-- The left-inverse resolvent `(1 - lam • T)⁻¹ʳ` as a continuous linear endomorphism. -/
def leftInvResolvent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (lam : ℂ) : X →L[ℂ] X :=
  Ring.inverse (1 - lam • T)

/-- Definitional unfolding of `leftInvResolvent`. -/
theorem leftInvResolvent_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (lam : ℂ) :
    leftInvResolvent T lam = Ring.inverse (1 - lam • T) :=
  rfl

/-- For `lam ≠ 0`, `1 - lam • T` is a unit iff `lam⁻¹ ∉ spectrum ℂ T`. -/
theorem isUnit_one_sub_smul_iff_inv_notMem_spectrum {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (T : X →L[ℂ] X) {lam : ℂ} (hlam : lam ≠ 0) :
    IsUnit (1 - lam • T) ↔ lam⁻¹ ∉ spectrum ℂ T := by
  have hdecomp : 1 - lam • T = (Units.mk0 lam hlam) • (algebraMap ℂ (X →L[ℂ] X) lam⁻¹ - T) := by
    rw [Units.smul_def, Units.val_mk0, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
      mul_inv_cancel₀ hlam, one_smul]
  rw [hdecomp, isUnit_smul_iff, spectrum.notMem_iff]

/-- Right-cancellation identity `(1 - lam • T) ∘L leftInvResolvent T lam = 1` when
`1 - lam • T` is a unit. -/
theorem one_sub_smul_comp_leftInvResolvent {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {lam : ℂ} (h : IsUnit (1 - lam • T)) :
    (1 - lam • T) ∘L leftInvResolvent T lam = 1 :=
  Ring.mul_inverse_cancel _ h

/-- Left-cancellation identity `leftInvResolvent T lam ∘L (1 - lam • T) = 1` when
`1 - lam • T` is a unit. -/
theorem leftInvResolvent_comp_one_sub_smul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {lam : ℂ} (h : IsUnit (1 - lam • T)) :
    leftInvResolvent T lam ∘L (1 - lam • T) = 1 :=
  Ring.inverse_mul_cancel _ h

/-- Pointwise right-cancellation for `leftInvResolvent`. -/
theorem one_sub_smul_leftInvResolvent_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {lam : ℂ} (h : IsUnit (1 - lam • T)) (x : X) :
    (1 - lam • T) (leftInvResolvent T lam x) = x :=
  DFunLike.congr_fun (one_sub_smul_comp_leftInvResolvent h) x

/-- Pointwise left-cancellation for `leftInvResolvent`. -/
theorem leftInvResolvent_one_sub_smul_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {lam : ℂ} (h : IsUnit (1 - lam • T)) (x : X) :
    leftInvResolvent T lam ((1 - lam • T) x) = x :=
  DFunLike.congr_fun (leftInvResolvent_comp_one_sub_smul h) x

/-- The defect term `c_λ(f) := (1 - Mz ∘L L) (R_λ f)` for `f` in an `L`-invariant submodule `M`. -/
def cCoeff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Mz L : B →L[ℂ] B) (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M)
    (lam : ℂ) (f : M) : B :=
  (1 - Mz ∘L L) (leftInvResolvent (restrictInvariant L M hM) lam f : B)

/-- Definitional unfolding of `cCoeff`. -/
theorem cCoeff_def {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Mz L : B →L[ℂ] B) (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M)
    (lam : ℂ) (f : M) :
    cCoeff Mz L M hM lam f =
      (1 - Mz ∘L L) (leftInvResolvent (restrictInvariant L M hM) lam f : B) :=
  rfl

/-- Additivity of `cCoeff` in `f`. -/
@[simp]
theorem cCoeff_add {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Mz L : B →L[ℂ] B) (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M)
    (lam : ℂ) (f g : M) :
    cCoeff Mz L M hM lam (f + g) = cCoeff Mz L M hM lam f + cCoeff Mz L M hM lam g := by
  simp [cCoeff_def]
  abel

/-- Homogeneity of `cCoeff` in `f`. -/
@[simp]
theorem cCoeff_smul {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Mz L : B →L[ℂ] B) (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M)
    (lam c : ℂ) (f : M) :
    cCoeff Mz L M hM lam (c • f) = c • cCoeff Mz L M hM lam f := by
  simp [cCoeff_def, smul_sub]

/-- `cCoeff` maps `0` to `0`. -/
@[simp]
theorem cCoeff_zero {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Mz L : B →L[ℂ] B) (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M) (lam : ℂ) :
    cCoeff Mz L M hM lam 0 = 0 := by
  simp [cCoeff_def]

/-- Whenever `L ∘L Mz = 1`, `cCoeff Mz L M hM lam f` belongs to `ker L`. -/
theorem cCoeff_mem_ker {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1) (M : Submodule ℂ B) (hM : ∀ f ∈ M, L f ∈ M)
    (lam : ℂ) (f : M) :
    cCoeff Mz L M hM lam f ∈ LinearMap.ker (L : B →ₗ[ℂ] B) := by
  rw [LinearMap.mem_ker, cCoeff_def]
  change L ((1 - Mz ∘L L) (leftInvResolvent (restrictInvariant L M hM) lam f : B)) = 0
  set g : B := (leftInvResolvent (restrictInvariant L M hM) lam f : B)
  have h1 : L ((1 - Mz ∘L L) g) = L g - (L ∘L Mz) (L g) := by
    simp [ContinuousLinearMap.comp_apply]
  rw [h1, hL]
  simp

end InvariantAndResolvent

/-! ### Section 3 Lemma, left-inverse spectrum lemma, and Bezout equivalences -/

section Section3

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Section 3 Lemma, part (i): whenever `1 - lam • (L|_M)` is invertible,
`(Mz - lam • 1) (R_λ f) = Mz f - lam • c_λ(f)` for every `f : M`. -/
theorem sub_smul_leftInvResolvent_eq {Mz L : B →L[ℂ] B}
    {M : Submodule ℂ B} (hM : ∀ f ∈ M, L f ∈ M) {lam : ℂ}
    (hunit : IsUnit (1 - lam • restrictInvariant L M hM)) (f : M) :
    (Mz - lam • (1 : B →L[ℂ] B)) (leftInvResolvent (restrictInvariant L M hM) lam f : B) =
      Mz (f : B) - lam • cCoeff Mz L M hM lam f := by
  set g : M := leftInvResolvent (restrictInvariant L M hM) lam f
  have hgf : (1 - lam • restrictInvariant L M hM) g = f :=
    one_sub_smul_leftInvResolvent_apply hunit f
  have hgB : (g : B) - lam • L (g : B) = (f : B) := by
    have hcoe := congrArg Subtype.val hgf
    simpa [sub_apply, smul_apply, restrictInvariant_apply] using hcoe
  rw [cCoeff_def]
  change (Mz - lam • (1 : B →L[ℂ] B)) (g : B) = Mz (f : B) - lam • (1 - Mz ∘L L) (g : B)
  rw [← hgB, map_sub, map_smul]
  simp only [sub_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, smul_sub]
  abel

/-- Section 3 Lemma, part (i) in terms of the spectrum of `L|_M`. -/
theorem sub_smul_leftInvResolvent_eq_of_inv_notMem_spectrum {Mz L : B →L[ℂ] B}
    {M : Submodule ℂ B} (hM : ∀ f ∈ M, L f ∈ M) {lam : ℂ} (hlam : lam ≠ 0)
    (hspec : lam⁻¹ ∉ spectrum ℂ (restrictInvariant L M hM)) (f : M) :
    (Mz - lam • (1 : B →L[ℂ] B)) (leftInvResolvent (restrictInvariant L M hM) lam f : B) =
      Mz (f : B) - lam • cCoeff Mz L M hM lam f :=
  sub_smul_leftInvResolvent_eq hM
    ((isUnit_one_sub_smul_iff_inv_notMem_spectrum _ hlam).mpr hspec) f

/-- Section 3 Lemma, part (ii): whenever `L ∘L Mz = 1` and `1 - lam • L` is invertible,
a decomposition `f = (Mz - lam • 1) g + h` with `h ∈ ker L` forces
`g = (1 - lam • L)⁻¹ʳ (L f)`. -/
theorem eq_leftInvResolvent_comp_of_eq_add {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1)
    {lam : ℂ} (hunit : IsUnit (1 - lam • L)) {f g h : B}
    (hh : h ∈ LinearMap.ker (L : B →ₗ[ℂ] B))
    (hf : f = (Mz - lam • (1 : B →L[ℂ] B)) g + h) :
    g = leftInvResolvent L lam (L f) := by
  rw [LinearMap.mem_ker] at hh
  have hLf : L f = (1 - lam • L) g := by
    calc L f = L ((Mz - lam • (1 : B →L[ℂ] B)) g + h) := by rw [hf]
      _ = L (Mz g - lam • g) + L h := by
        rw [map_add, sub_apply, smul_apply, one_apply_eq_self]
      _ = (L ∘L Mz) g - lam • L g + 0 := by
        rw [map_sub, map_smul, ContinuousLinearMap.comp_apply]
        change L (Mz g) - lam • L g + (L : B →ₗ[ℂ] B) h = _
        rw [hh]
      _ = (1 - lam • L) g := by
        rw [hL, add_zero, sub_apply, smul_apply, one_apply_eq_self]
  rw [hLf, leftInvResolvent_one_sub_smul_apply hunit]

/-- Section 3 Lemma, part (ii) in terms of the spectrum of `L`. -/
theorem eq_leftInvResolvent_comp_of_inv_notMem_spectrum {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1)
    {lam : ℂ} (hlam : lam ≠ 0) (hspec : lam⁻¹ ∉ spectrum ℂ L) {f g h : B}
    (hh : h ∈ LinearMap.ker (L : B →ₗ[ℂ] B))
    (hf : f = (Mz - lam • (1 : B →L[ℂ] B)) g + h) :
    g = leftInvResolvent L lam (L f) :=
  eq_leftInvResolvent_comp_of_eq_add hL
    ((isUnit_one_sub_smul_iff_inv_notMem_spectrum L hlam).mpr hspec) hh hf

/-- Left-inverse spectrum lemma: if `T` is left-invertible with left inverse `L` (`L ∘L T = 1`)
and `T` is not invertible, then `lam ∉ spectrum ℂ T` implies `lam⁻¹ ∈ spectrum ℂ L`. -/
theorem inv_mem_spectrum_of_isLeftInverse_of_not_isUnit {T L : B →L[ℂ] B}
    (hLT : L ∘L T = 1) (hT : ¬ IsUnit T) {lam : ℂ} (hlam : lam ∉ spectrum ℂ T) :
    lam⁻¹ ∈ spectrum ℂ L := by
  have h0_mem : (0 : ℂ) ∈ spectrum ℂ T := spectrum.zero_mem ℂ hT
  have hlam0 : lam ≠ 0 := by
    intro rfl
    exact hlam h0_mem
  have hsub : IsUnit (T - lam • (1 : B →L[ℂ] B)) := by
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hlam
    simpa [neg_sub] using hlam.neg
  obtain ⟨u, hu⟩ := hsub
  set S : B →L[ℂ] B := (↑u⁻¹ : B →L[ℂ] B)
  have hTS : (T - lam • (1 : B →L[ℂ] B)) * S = 1 := by rw [← hu, Units.mul_inv]
  have hST : S * (T - lam • (1 : B →L[ℂ] B)) = 1 := by rw [← hu, Units.inv_mul]
  have h_right : (1 - lam • L) * (S * T) = 1 := by
    have h1 : (1 - lam • L) * S = L := by
      calc (1 - lam • L) * S = (L * (T - lam • (1 : B →L[ℂ] B))) * S := by
            rw [mul_sub, mul_smul_comm, mul_one]
            change _ = (L ∘L T - lam • L) * S
            rw [hLT]
        _ = L * ((T - lam • (1 : B →L[ℂ] B)) * S) := mul_assoc _ _ _
        _ = L := by rw [hTS, mul_one]
    calc (1 - lam • L) * (S * T) = ((1 - lam • L) * S) * T := (mul_assoc _ _ _).symm
      _ = L * T := by rw [h1]
      _ = 1 := hLT
  by_contra hnot
  have hunit : IsUnit (1 - lam • L) :=
    (isUnit_one_sub_smul_iff_inv_notMem_spectrum L hlam0).mpr hnot
  obtain ⟨v, hv⟩ := hunit
  have hv_inv : (↑v⁻¹ : B →L[ℂ] B) = S * T := by
    calc (↑v⁻¹ : B →L[ℂ] B) = (↑v⁻¹ : B →L[ℂ] B) * 1 := (mul_one _).symm
      _ = (↑v⁻¹ : B →L[ℂ] B) * ((1 - lam • L) * (S * T)) := by rw [h_right]
      _ = ((↑v⁻¹ : B →L[ℂ] B) * ↑v) * (S * T) := by rw [← hv, mul_assoc]
      _ = S * T := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have h_left : (S * T) * (1 - lam • L) = 1 := by
    rw [← hv_inv, ← hv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h_expand : (S * T) * (1 - lam • L) = 1 + lam • (S * (1 - T * L)) := by
    calc (S * T) * (1 - lam • L)
        = S * (T - lam • (T * L)) := by rw [mul_assoc, mul_sub, mul_one, mul_smul_comm]
      _ = S * ((T - lam • (1 : B →L[ℂ] B)) + lam • (1 - T * L)) := by
            congr 1; rw [smul_sub]; abel
      _ = S * (T - lam • (1 : B →L[ℂ] B)) + lam • (S * (1 - T * L)) := by
            rw [mul_add, mul_smul_comm]
      _ = 1 + lam • (S * (1 - T * L)) := by rw [hST]
  have h_zero : lam • (S * (1 - T * L)) = 0 := by
    have hsum : 1 + lam • (S * (1 - T * L)) = 1 := h_expand.symm.trans h_left
    simpa using hsum
  have hS_zero : S * (1 - T * L) = 0 := (smul_eq_zero.mp h_zero).resolve_left hlam0
  have hTL : T * L = 1 := by
    have hdiff : 1 - T * L = 0 := by
      calc 1 - T * L = ((T - lam • (1 : B →L[ℂ] B)) * S) * (1 - T * L) := by rw [hTS, one_mul]
        _ = (T - lam • (1 : B →L[ℂ] B)) * (S * (1 - T * L)) := mul_assoc _ _ _
        _ = 0 := by rw [hS_zero, mul_zero]
    exact (sub_eq_zero.mp hdiff).symm
  exact hT ⟨⟨T, L, hTL, hLT⟩, rfl⟩

/-- When `1 - lam • L` is invertible and `L ∘L Mz = 1`, the Bezout decomposition holds at
`lam`. -/
theorem bezout_at_of_isUnit_one_sub_smul {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1) {lam : ℂ}
    (hunit : IsUnit (1 - lam • L)) (f : B) :
    ∃ g : B, ∃ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B), f = (Mz - lam • (1 : B →L[ℂ] B)) g + h := by
  refine ⟨leftInvResolvent L lam (L f), f - (Mz - lam • (1 : B →L[ℂ] B))
    (leftInvResolvent L lam (L f)), ?_, by abel⟩
  rw [LinearMap.mem_ker]
  change L (f - (Mz - lam • (1 : B →L[ℂ] B)) (leftInvResolvent L lam (L f))) = 0
  have hLM : L ∘L (Mz - lam • (1 : B →L[ℂ] B)) = 1 - lam • L := by
    ext x
    simp [ContinuousLinearMap.comp_apply, DFunLike.congr_fun hL x]
  rw [map_sub, ← ContinuousLinearMap.comp_apply, hLM, one_sub_smul_leftInvResolvent_apply hunit,
    sub_self]

/-- Pointwise Bezout decomposition at `lam` is equivalent to surjectivity of `1 - lam • L`
whenever `L ∘L Mz = 1`. -/
private lemma bezout_at_iff_surjective {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1) (lam : ℂ) :
    (∀ f : B, ∃ g : B, ∃ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B),
      f = (Mz - lam • (1 : B →L[ℂ] B)) g + h) ↔
      Function.Surjective ((1 : B →L[ℂ] B) - lam • L) := by
  have hLM : L ∘L (Mz - lam • (1 : B →L[ℂ] B)) = (1 : B →L[ℂ] B) - lam • L := by
    ext x
    simp [ContinuousLinearMap.comp_apply, DFunLike.congr_fun hL x]
  constructor
  · intro hBez y
    obtain ⟨g, h, hh, hEq⟩ := hBez (Mz y)
    refine ⟨g, ?_⟩
    rw [LinearMap.mem_ker] at hh
    calc ((1 : B →L[ℂ] B) - lam • L) g = L ((Mz - lam • (1 : B →L[ℂ] B)) g) := by
          rw [← hLM, ContinuousLinearMap.comp_apply]
      _ = L ((Mz - lam • (1 : B →L[ℂ] B)) g + h) := by
          rw [map_add]; change _ = _ + (L : B →ₗ[ℂ] B) h; rw [hh, add_zero]
      _ = L (Mz y) := by rw [← hEq]
      _ = y := DFunLike.congr_fun hL y
  · intro hsurj f
    obtain ⟨g, hg⟩ := hsurj (L f)
    refine ⟨g, f - (Mz - lam • (1 : B →L[ℂ] B)) g, ?_, by abel⟩
    rw [LinearMap.mem_ker]
    change L (f - (Mz - lam • (1 : B →L[ℂ] B)) g) = 0
    rw [map_sub, ← ContinuousLinearMap.comp_apply, hLM, hg, sub_self]

/-- Sharp general equivalence for `L ∘L Mz = 1` on a complex Banach space: Bezout at `lam`
together with injectivity of `1 - lam • L` holds iff `1 - lam • L` is invertible. -/
theorem bezout_and_ker_eq_bot_iff_isUnit_one_sub_smul [CompleteSpace B]
    {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1) (lam : ℂ) :
    ((∀ f : B, ∃ g : B, ∃ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B),
        f = (Mz - lam • (1 : B →L[ℂ] B)) g + h) ∧
      LinearMap.ker ((1 - lam • L : B →L[ℂ] B) : B →ₗ[ℂ] B) = ⊥) ↔
      IsUnit (1 - lam • L) := by
  rw [bezout_at_iff_surjective hL lam, ContinuousLinearMap.isUnit_iff_bijective,
    Function.Bijective]
  have hker : LinearMap.ker ((1 - lam • L : B →L[ℂ] B) : B →ₗ[ℂ] B) = ⊥ ↔
      Function.Injective (1 - lam • L : B →L[ℂ] B) :=
    LinearMap.ker_eq_bot
  rw [hker]
  tauto

/-- Sharp general equivalence in terms of `lam⁻¹ ∉ spectrum ℂ L` for `lam ≠ 0`. -/
theorem bezout_and_ker_eq_bot_iff_inv_notMem_spectrum [CompleteSpace B]
    {Mz L : B →L[ℂ] B} (hL : L ∘L Mz = 1) {lam : ℂ} (hlam : lam ≠ 0) :
    ((∀ f : B, ∃ g : B, ∃ h ∈ LinearMap.ker (L : B →ₗ[ℂ] B),
        f = (Mz - lam • (1 : B →L[ℂ] B)) g + h) ∧
      LinearMap.ker ((1 - lam • L : B →L[ℂ] B) : B →ₗ[ℂ] B) = ⊥) ↔
      lam⁻¹ ∉ spectrum ℂ L :=
  (bezout_and_ker_eq_bot_iff_isUnit_one_sub_smul hL lam).trans
    (isUnit_one_sub_smul_iff_inv_notMem_spectrum L hlam)

/-- Full Section 2 Bezout equivalence assuming `(0 : ℂ) ∈ closure Ω` instead of
`spectrum ℂ Mz = closure Ω`, proved via Fredholm index constancy on the connected domain `Ω`. -/
theorem hasBezoutProperty_iff_forall_isUnit_one_sub_smul_of_zero_mem_closure [CompleteSpace B]
    {Ω : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hB : IsBanachAnalyticSpace Ω toFun) (hMz : IsMultiplicationOp Ω toFun Mz)
    (hL : L ∘L Mz = 1) (hfin : FiniteDimensional ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)))
    (h0 : (0 : ℂ) ∈ closure Ω) :
    HasBezoutProperty Ω Mz L ↔ ∀ lam ∈ Ω, IsUnit (1 - lam • L) := by
  constructor
  · intro hBez
    have hsurj : ∀ μ ∈ Ω, Function.Surjective ((1 : B →L[ℂ] B) - μ • L) :=
      fun μ hμ ↦ (bezout_at_iff_surjective hL μ).mp (fun f ↦ hBez f μ hμ)
    have hLM : ∀ μ : ℂ, L ∘L (Mz - μ • (1 : B →L[ℂ] B)) = (1 : B →L[ℂ] B) - μ • L := fun μ ↦ by
      ext x
      simp [ContinuousLinearMap.comp_apply, DFunLike.congr_fun hL x]
    have hfin_ker : ∀ μ ∈ Ω,
        FiniteDimensional ℂ (LinearMap.ker ((1 - μ • L : B →L[ℂ] B) : B →ₗ[ℂ] B)) := by
      intro μ hμ
      let φ : LinearMap.ker ((1 - μ • L : B →L[ℂ] B) : B →ₗ[ℂ] B) →ₗ[ℂ]
          LinearMap.ker (L : B →ₗ[ℂ] B) :=
        { toFun := fun g ↦ ⟨(Mz - μ • (1 : B →L[ℂ] B)) g.1, by
            rw [LinearMap.mem_ker]
            change L ((Mz - μ • (1 : B →L[ℂ] B)) g.1) = 0
            rw [← ContinuousLinearMap.comp_apply, hLM μ]
            exact g.2⟩
          map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
      have hφ_inj : Function.Injective φ := by
        intro x y hxy
        have h1 : (Mz - μ • (1 : B →L[ℂ] B)) (x.1 - y.1) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val hxy
        have hker : x.1 - y.1 ∈ LinearMap.ker ((Mz - μ • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B) := h1
        rw [hMz.ker_sub_smul_eq_bot_of_mem hΩo hB hμ, Submodule.mem_bot] at hker
        exact Subtype.ext (sub_eq_zero.mp hker)
      exact FiniteDimensional.of_injective φ hφ_inj
    have hfred : ∀ μ ∈ Ω, (1 - μ • L).IsFredholm := by
      intro μ hμ
      have hker_dim := hfin_ker μ hμ
      exact (Function.Surjective.isFredholm_iff _ (hsurj μ hμ)).mpr
        ⟨(1 - μ • L).isQuotientMap (hsurj μ hμ),
          Submodule.ClosedComplemented.of_finiteDimensional _, hker_dim⟩
    have hr_pos : (0 : ℝ) < (‖L‖ + 1)⁻¹ := by positivity
    obtain ⟨μ₀, hμ₀Ω, hμ₀ball⟩ := Metric.mem_closure_iff.mp h0 (‖L‖ + 1)⁻¹ hr_pos
    have hnorm_lt : ‖μ₀ • L‖ < 1 := by
      have hμ₀_norm : ‖μ₀‖ < (‖L‖ + 1)⁻¹ := by
        simpa [dist_zero_left] using hμ₀ball
      rw [norm_smul]
      calc ‖μ₀‖ * ‖L‖ ≤ ‖μ₀‖ * (‖L‖ + 1) := by gcongr; linarith
        _ < (‖L‖ + 1)⁻¹ * (‖L‖ + 1) := by gcongr
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hunit₀ : IsUnit (1 - μ₀ • L) := (Units.oneSub (μ₀ • L) hnorm_lt).isUnit
    have hcont_map : Continuous (fun μ : ℂ ↦ (1 - μ • L : B →L[ℂ] B)) := by fun_prop
    have hcont_idx : ContinuousOn (fun μ : ℂ ↦ ((1 - μ • L : B →L[ℂ] B) : B →ₗ[ℂ] B).index) Ω :=
      ContinuousLinearMap.index_continuousOn_isFredholm.comp hcont_map.continuousOn
        fun μ hμ ↦ hfred μ hμ
    intro lam hlam
    have hidx_eq : ((1 - lam • L : B →L[ℂ] B) : B →ₗ[ℂ] B).index =
        ((1 - μ₀ • L : B →L[ℂ] B) : B →ₗ[ℂ] B).index :=
      hΩc.isPreconnected.constant hcont_idx hlam hμ₀Ω
    have hidx₀ : ((1 - μ₀ • L : B →L[ℂ] B) : B →ₗ[ℂ] B).index = 0 :=
      LinearMap.index_of_bijective ((ContinuousLinearMap.isUnit_iff_bijective).mp hunit₀)
    have hidx_lam : ((1 - lam • L : B →L[ℂ] B) : B →ₗ[ℂ] B).index =
        (Module.finrank ℂ (LinearMap.ker ((1 - lam • L : B →L[ℂ] B) : B →ₗ[ℂ] B)) : ℤ) :=
      LinearMap.index_of_surjective (hsurj lam hlam)
    have hfin_lam := hfin_ker lam hlam
    have hfinrank0 : Module.finrank ℂ
        (LinearMap.ker ((1 - lam • L : B →L[ℂ] B) : B →ₗ[ℂ] B)) = 0 := by
      have : (Module.finrank ℂ
          (LinearMap.ker ((1 - lam • L : B →L[ℂ] B) : B →ₗ[ℂ] B)) : ℤ) = 0 := by
        rw [← hidx_lam, hidx_eq, hidx₀]
      exact Nat.cast_injective this
    have hker_bot : LinearMap.ker ((1 - lam • L : B →L[ℂ] B) : B →ₗ[ℂ] B) = ⊥ :=
      (Submodule.finrank_eq_zero).mp hfinrank0
    exact (ContinuousLinearMap.isUnit_iff_bijective).mpr
      ⟨LinearMap.ker_eq_bot.mp hker_bot, hsurj lam hlam⟩
  · intro hunit f lam hlam
    exact bezout_at_of_isUnit_one_sub_smul hL (hunit lam hlam) f

/-- Full Section 2 Bezout equivalence without an extra `ker (1 - lam • L) = ⊥` assumption:
under the Section 2 setup (`IsOpen Ω`, `IsConnected Ω`, `IsBanachAnalyticSpace`,
`IsMultiplicationOp`, `L ∘L Mz = 1`, `FiniteDimensional ℂ (ker L)`, `spectrum ℂ Mz = closure Ω`)
on a Banach space `B`, `HasBezoutProperty Ω Mz L` holds iff `1 - lam • L` is invertible for all
`lam ∈ Ω`. -/
theorem hasBezoutProperty_iff_forall_isUnit_one_sub_smul [CompleteSpace B]
    {Ω : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hB : IsBanachAnalyticSpace Ω toFun) (hMz : IsMultiplicationOp Ω toFun Mz)
    (hL : L ∘L Mz = 1) (hfin : FiniteDimensional ℂ (LinearMap.ker (L : B →ₗ[ℂ] B)))
    (hspec : spectrum ℂ Mz = closure Ω) :
    HasBezoutProperty Ω Mz L ↔ ∀ lam ∈ Ω, IsUnit (1 - lam • L) := by
  by_cases hbot : LinearMap.ker (L : B →ₗ[ℂ] B) = ⊥
  · constructor
    · intro hBez lam hlam
      refine (bezout_and_ker_eq_bot_iff_isUnit_one_sub_smul hL lam).mp ⟨fun f ↦ hBez f lam hlam, ?_⟩
      rw [Submodule.eq_bot_iff]
      intro g hg
      rw [LinearMap.mem_ker] at hg
      have hLMg : L ((Mz - lam • (1 : B →L[ℂ] B)) g) = 0 := by
        calc L ((Mz - lam • (1 : B →L[ℂ] B)) g)
            = L (Mz g) - lam • L g := by
                rw [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
          _ = (L ∘L Mz) g - lam • L g := rfl
          _ = (1 - lam • L) g := by
                rw [hL, sub_apply, smul_apply, one_apply_eq_self]
          _ = 0 := hg
      have hmem : (Mz - lam • (1 : B →L[ℂ] B)) g ∈ LinearMap.ker (L : B →ₗ[ℂ] B) := hLMg
      rw [hbot, Submodule.mem_bot] at hmem
      have hgker : g ∈ LinearMap.ker ((Mz - lam • (1 : B →L[ℂ] B)) : B →ₗ[ℂ] B) := hmem
      rw [hMz.ker_sub_smul_eq_bot_of_mem hΩo hB hlam, Submodule.mem_bot] at hgker
      exact hgker
    · intro hunit f lam hlam
      exact bezout_at_of_isUnit_one_sub_smul hL (hunit lam hlam) f
  · have hnot : ¬ IsUnit Mz := by
      intro ⟨u, hu⟩
      have hL_eq : L = (u⁻¹ : (B →L[ℂ] B)ˣ) := by
        calc L = L * (Mz * (u⁻¹ : (B →L[ℂ] B)ˣ)) := by rw [← hu, Units.mul_inv, mul_one]
          _ = (L * Mz) * (u⁻¹ : (B →L[ℂ] B)ˣ) := by rw [mul_assoc]
          _ = (u⁻¹ : (B →L[ℂ] B)ˣ) := by rw [show L * Mz = 1 from hL, one_mul]
      have hML : Mz * L = 1 := by rw [hL_eq, ← hu, Units.mul_inv]
      apply hbot
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      calc x = (Mz * L) x := by rw [hML]; rfl
        _ = Mz (L x) := rfl
        _ = 0 := by change Mz ((L : B →ₗ[ℂ] B) x) = 0; rw [hx, map_zero]
    have h0 : (0 : ℂ) ∈ closure Ω := by
      rw [← hspec]
      exact spectrum.zero_mem ℂ hnot
    exact hasBezoutProperty_iff_forall_isUnit_one_sub_smul_of_zero_mem_closure
      hΩo hΩc hB hMz hL hfin h0

/-- In a complete Section 2 space, `1 - lam • L` is invertible for every `lam ∈ Ω`. -/
theorem IsSection2Space.forall_isUnit_one_sub_smul [CompleteSpace B]
    {n : ℕ} {Ω : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L) :
    ∀ lam ∈ Ω, IsUnit (1 - lam • L) :=
  (hasBezoutProperty_iff_forall_isUnit_one_sub_smul h.isOpen h.isConnected
    h.isBanachAnalyticSpace h.isMultiplicationOp h.left_inv h.finiteDimensional_ker
    h.spectrum_eq).mp h.hasBezoutProperty

/-- In a complete Section 2 space, `lam⁻¹ ∉ spectrum ℂ L` for every nonzero `lam ∈ Ω`. -/
theorem IsSection2Space.inv_notMem_spectrum [CompleteSpace B]
    {n : ℕ} {Ω : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {toFun : B →ₗ[ℂ] (↥Ω → E)} {Mz L : B →L[ℂ] B}
    (h : IsSection2Space n Ω toFun Mz L) {lam : ℂ} (hlam : lam ∈ Ω) (hne : lam ≠ 0) :
    lam⁻¹ ∉ spectrum ℂ L :=
  (isUnit_one_sub_smul_iff_inv_notMem_spectrum L hne).mp (h.forall_isUnit_one_sub_smul lam hlam)

end Section3

end Papers.arxiv_2505_05649

end
