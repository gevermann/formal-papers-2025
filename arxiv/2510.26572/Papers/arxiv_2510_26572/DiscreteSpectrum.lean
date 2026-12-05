module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sejal Babel, Martha Łącka,
   Marcel Mroczek, "Generic Points in a Characteristic Class for Amenable Group Actions
   Are Closed in the Besicovitch Pseudometric", arXiv:2510.26572,
   https://arxiv.org/abs/2510.26572. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26572.CharacteristicClasses
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Discrete Spectrum and Rational Discrete Spectrum Characteristic Classes (Sections 2.5 & 5)

Formalization of the discrete-spectrum and rational-discrete-spectrum characteristic classes from
Section 2.5 of `arXiv:2510.26572v1` (Sejal Babel, Martha Łącka, and Marcel Mroczek, *Generic Points
in a Characteristic Class for Amenable Group Actions Are Closed in the Besicovitch Pseudometric*),
together with discrete spectrum for periodic (finite-orbit) invariant measures and the Section 5
Besicovitch-limit corollary:

1. **Koopman unitary representation on $L^2(\mu; \mathbb{C})$**: `koopmanOp`,
   `koopmanOp_one`, `koopmanOp_mul`, `koopmanOp_adjoint`.
2. **Kronecker & rational Kronecker subspaces**: `kroneckerSubspace`, `HasGroupDiscreteSpectrum`,
   `rationalKroneckerSubspace`, `HasGroupRationalDiscreteSpectrum`,
   `hasGroupDiscreteSpectrum_of_rational`.
3. **Characteristic-class closure**: `discreteSpectrumClass`, `rationalDiscreteSpectrumClass`,
   `isCharacteristicClass_discreteSpectrum`, `isCharacteristicClass_rationalDiscreteSpectrum`.
4. **Periodic measures & Besicovitch limits**:
   `hasGroupRationalDiscreteSpectrum_of_finiteIndex_stabilizer`,
   `hasGroupDiscreteSpectrum_of_finiteIndex_stabilizer`,
   `exists_generic_zeroEntropy_discreteSpectrum_of_tendsto_periodic`.

## Source correspondence

- `amenable.tex` (`arXiv:2510.26572v1`, Section 2.5 & Section 5):
  - Actions with discrete spectrum: `HasGroupDiscreteSpectrum`, `discreteSpectrumClass`,
    `isCharacteristicClass_discreteSpectrum`.
  - Actions with rational discrete spectrum: `HasGroupRationalDiscreteSpectrum`,
    `rationalDiscreteSpectrumClass`, `isCharacteristicClass_rationalDiscreteSpectrum`.
  - Periodic approximations in Besicovitch distance yielding zero entropy and discrete spectrum:
    `exists_generic_zeroEntropy_discreteSpectrum_of_tendsto_periodic`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2510_26572

universe u

/-! ### 1. Koopman Unitary Operators on $L^2(\mu; \mathbb{C})$ -/

section Koopman

variable (G : Type*) {X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]

/-- The **Koopman unitary operator** `(U_g f)(x) = f(g⁻¹ • x)` on `Lp ℂ 2 μ` associated with
`g : G` and a `G`-invariant measure `μ`. -/
noncomputable def koopmanOp (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : X ↦ g⁻¹ • x)
    (measurePreserving_smul g⁻¹ μ)).toContinuousLinearMap

theorem koopmanOp_norm (g : G) (f : Lp ℂ 2 μ) : ‖koopmanOp G μ g f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : X ↦ g⁻¹ • x)
    (measurePreserving_smul g⁻¹ μ)).norm_map f

theorem koopmanOp_inner (g : G) (f₁ f₂ : Lp ℂ 2 μ) :
    inner ℂ (koopmanOp G μ g f₁) (koopmanOp G μ g f₂) = inner ℂ f₁ f₂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : X ↦ g⁻¹ • x)
    (measurePreserving_smul g⁻¹ μ)).inner_map_map f₁ f₂

theorem koopmanOp_one (f : Lp ℂ 2 μ) : koopmanOp G μ (1 : G) f = f := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f
    (measurePreserving_smul (1 : G)⁻¹ μ)] with x hx
  change (Lp.compMeasurePreserving (fun y : X ↦ (1 : G)⁻¹ • y)
    (measurePreserving_smul (1 : G)⁻¹ μ) f) x = f x
  rw [hx]
  simp

theorem koopmanOp_mul (g h : G) (f : Lp ℂ 2 μ) :
    koopmanOp G μ (g * h) f = koopmanOp G μ g (koopmanOp G μ h f) := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_smul (g * h)⁻¹ μ),
    Lp.coeFn_compMeasurePreserving (koopmanOp G μ h f) (measurePreserving_smul g⁻¹ μ),
    (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving f (measurePreserving_smul h⁻¹ μ))] with x hx1 hx2 hx3
  change (Lp.compMeasurePreserving _ (measurePreserving_smul (g * h)⁻¹ μ) f) x =
    (Lp.compMeasurePreserving _ (measurePreserving_smul g⁻¹ μ) (koopmanOp G μ h f)) x
  rw [hx1, hx2, Function.comp_apply, Function.comp_apply]
  change f ((g * h)⁻¹ • x) = (Lp.compMeasurePreserving _ (measurePreserving_smul h⁻¹ μ) f) (g⁻¹ • x)
  rw [hx3, Function.comp_apply]
  simp [mul_inv_rev, mul_smul]

theorem koopmanOp_adjoint (g : G) :
    ContinuousLinearMap.adjoint (koopmanOp G μ g) = koopmanOp G μ g⁻¹ := by
  refine ContinuousLinearMap.ext fun f₁ ↦ ext_inner_right ℂ fun f₂ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  calc inner ℂ f₁ (koopmanOp G μ g f₂)
      = inner ℂ (koopmanOp G μ g⁻¹ f₁) (koopmanOp G μ g⁻¹ (koopmanOp G μ g f₂)) :=
        (koopmanOp_inner G μ g⁻¹ f₁ (koopmanOp G μ g f₂)).symm
    _ = inner ℂ (koopmanOp G μ g⁻¹ f₁) f₂ := by
        rw [← koopmanOp_mul, inv_mul_cancel, koopmanOp_one]

end Koopman

/-! ### 2. Kronecker and Rational Kronecker Subspaces -/

section DiscreteSpectrumDefs

variable (G : Type*) [Group G] {X : Type*} [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]

/-- The **Kronecker subspace** of `Lp ℂ 2 μ`: the closed `ℂ`-linear span of all finite-dimensional
`G`-invariant subspaces of `Lp ℂ 2 μ`. -/
noncomputable def kroneckerSubspace : Submodule ℂ (Lp ℂ 2 μ) :=
  Submodule.topologicalClosure
    (Submodule.span ℂ {f : Lp ℂ 2 μ |
      ∃ V : Submodule ℂ (Lp ℂ 2 μ), FiniteDimensional ℂ V ∧
        (∀ g : G, ∀ v ∈ V, koopmanOp G μ g v ∈ V) ∧ f ∈ V})

/-- A measure-preserving `G`-system `(X, G, μ)` has **discrete spectrum** if `Lp ℂ 2 μ` coincides
with its Kronecker subspace `kroneckerSubspace G μ`. -/
def HasGroupDiscreteSpectrum : Prop :=
  kroneckerSubspace G μ = ⊤

theorem hasGroupDiscreteSpectrum_def :
    HasGroupDiscreteSpectrum G μ ↔ kroneckerSubspace G μ = ⊤ := Iff.rfl

/-- The **rational Kronecker subspace** of `Lp ℂ 2 μ`: the closed `ℂ`-linear span of vectors in
`Lp ℂ 2 μ` whose `G`-orbit under `koopmanOp` is finite. -/
noncomputable def rationalKroneckerSubspace : Submodule ℂ (Lp ℂ 2 μ) :=
  Submodule.topologicalClosure
    (Submodule.span ℂ {f : Lp ℂ 2 μ | (Set.range fun g : G ↦ koopmanOp G μ g f).Finite})

/-- A measure-preserving `G`-system `(X, G, μ)` has **rational discrete spectrum** if `Lp ℂ 2 μ`
coincides with `rationalKroneckerSubspace G μ`. -/
def HasGroupRationalDiscreteSpectrum : Prop :=
  rationalKroneckerSubspace G μ = ⊤

theorem hasGroupRationalDiscreteSpectrum_def :
    HasGroupRationalDiscreteSpectrum G μ ↔ rationalKroneckerSubspace G μ = ⊤ := Iff.rfl

/-- Rational discrete spectrum implies discrete spectrum, since every finite-orbit vector spans a
finite-dimensional `G`-invariant subspace of `Lp ℂ 2 μ`. -/
theorem hasGroupDiscreteSpectrum_of_rational
    (hrat : HasGroupRationalDiscreteSpectrum G μ) :
    HasGroupDiscreteSpectrum G μ := by
  rw [hasGroupDiscreteSpectrum_def, eq_top_iff]
  rw [hasGroupRationalDiscreteSpectrum_def, eq_top_iff] at hrat
  intro f _
  refine Submodule.topologicalClosure_mono (Submodule.span_mono fun v hv ↦ ?_) (hrat trivial)
  let V : Submodule ℂ (Lp ℂ 2 μ) :=
    Submodule.span ℂ (Set.range fun g : G ↦ koopmanOp G μ g v)
  have _ : Finite (Set.range fun g : G ↦ koopmanOp G μ g v) := hv
  have hV_fin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hv
  refine ⟨V, hV_fin, fun g w hw ↦ ?_, Submodule.subset_span ⟨(1 : G), koopmanOp_one G μ v⟩⟩
  induction hw using Submodule.span_induction with
  | mem _ hmem =>
      obtain ⟨h, rfl⟩ := hmem
      exact Submodule.subset_span ⟨g * h, koopmanOp_mul G μ g h v⟩
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact V.add_mem ihx ihy
  | smul c x _ ihx => rw [map_smul]; exact V.smul_mem c ihx

end DiscreteSpectrumDefs

/-! ### 3. Pullbacks and Adjoints Along Mod-Zero Factor Maps -/

section FactorIntertwining

variable {G X Y : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]
  [MulAction G X] [MulAction G Y] [MeasurableConstSMul G X] [MeasurableConstSMul G Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G Y ν]

private noncomputable def factorPullbackOp {π : X → Y}
    (hmp : MulAction.IsModZeroFactorMap G μ ν π) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ π hmp.1).toContinuousLinearMap

omit [MeasurableConstSMul G X] [MeasurableConstSMul G Y] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G Y ν] in
private lemma factorPullbackOp_adjoint_comp_self {π : X → Y}
    (hmp : MulAction.IsModZeroFactorMap G μ ν π) (f : Lp ℂ 2 ν) :
    (factorPullbackOp hmp).adjoint (factorPullbackOp hmp f) = f := by
  refine ext_inner_right ℂ fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (Lp.compMeasurePreservingₗᵢ ℂ π hmp.1).inner_map_map f h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma factorPullbackOp_comm_koopman {π : X → Y}
    (hmp : MulAction.IsModZeroFactorMap G μ ν π) (g : G) (f : Lp ℂ 2 ν) :
    factorPullbackOp hmp (koopmanOp G ν g f) = koopmanOp G μ g (factorPullbackOp hmp f) := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (koopmanOp G ν g f) hmp.1,
    hmp.1.quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving f (measurePreserving_smul g⁻¹ ν)),
    Lp.coeFn_compMeasurePreserving (factorPullbackOp hmp f) (measurePreserving_smul g⁻¹ μ),
    (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving f hmp.1),
    hmp.2 g⁻¹] with x hx1 hx2 hx3 hx4 hxeq
  change (Lp.compMeasurePreserving π hmp.1 (koopmanOp G ν g f)) x =
    (Lp.compMeasurePreserving _ (measurePreserving_smul g⁻¹ μ) (factorPullbackOp hmp f)) x
  rw [hx1, Function.comp_apply]
  change (Lp.compMeasurePreserving _ (measurePreserving_smul g⁻¹ ν) f) (π x) = _
  rw [hx2, hx3, Function.comp_apply]
  change _ = (Lp.compMeasurePreserving π hmp.1 f) (g⁻¹ • x)
  rw [hx4, Function.comp_apply, hxeq]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma factorPullbackOp_adjoint_comm_koopman {π : X → Y}
    (hmp : MulAction.IsModZeroFactorMap G μ ν π) (g : G) (f : Lp ℂ 2 μ) :
    (factorPullbackOp hmp).adjoint (koopmanOp G μ g f) =
      koopmanOp G ν g ((factorPullbackOp hmp).adjoint f) := by
  refine ext_inner_right ℂ fun h ↦ ?_
  calc inner ℂ ((factorPullbackOp hmp).adjoint (koopmanOp G μ g f)) h
      = inner ℂ (koopmanOp G μ g f) (factorPullbackOp hmp h) :=
        ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℂ ((koopmanOp G μ g⁻¹).adjoint f) (factorPullbackOp hmp h) := by
        rw [koopmanOp_adjoint, inv_inv]
    _ = inner ℂ f (koopmanOp G μ g⁻¹ (factorPullbackOp hmp h)) :=
        ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℂ f (factorPullbackOp hmp (koopmanOp G ν g⁻¹ h)) := by
        rw [factorPullbackOp_comm_koopman]
    _ = inner ℂ ((factorPullbackOp hmp).adjoint f) (koopmanOp G ν g⁻¹ h) :=
        (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = inner ℂ ((koopmanOp G ν g⁻¹).adjoint ((factorPullbackOp hmp).adjoint f)) h :=
        (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = inner ℂ (koopmanOp G ν g ((factorPullbackOp hmp).adjoint f)) h := by
        rw [koopmanOp_adjoint, inv_inv]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma hasGroupDiscreteSpectrum_of_isModZeroFactor
    (hfac : MulAction.IsModZeroFactor G ν μ)
    (hspec : HasGroupDiscreteSpectrum G μ) :
    HasGroupDiscreteSpectrum G ν := by
  obtain ⟨π, hmp⟩ := hfac
  let U := factorPullbackOp hmp
  rw [hasGroupDiscreteSpectrum_def, eq_top_iff] at hspec ⊢
  intro f _
  have hUf : U f ∈ kroneckerSubspace G μ := hspec trivial
  rw [← factorPullbackOp_adjoint_comp_self hmp f]
  have hmap_sub :
      (kroneckerSubspace G μ).map U.adjoint.toLinearMap ≤ kroneckerSubspace G ν := by
    refine Submodule.map_le_iff_le_comap.mpr ?_
    have hle : Submodule.span ℂ {v : Lp ℂ 2 μ |
        ∃ V : Submodule ℂ (Lp ℂ 2 μ), FiniteDimensional ℂ V ∧
          (∀ g : G, ∀ u ∈ V, koopmanOp G μ g u ∈ V) ∧ v ∈ V} ≤
        (kroneckerSubspace G ν).comap U.adjoint.toLinearMap := by
      refine Submodule.span_le.mpr fun v hv ↦ ?_
      obtain ⟨V, hV_fin, hV_inv, hvV⟩ := hv
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.le_topologicalClosure _ (Submodule.mem_span_of_mem
        ⟨V.map U.adjoint.toLinearMap, inferInstance, fun g w hw ↦ ?_,
          Submodule.mem_map_of_mem hvV⟩)
      obtain ⟨u, huV, rfl⟩ := hw
      change koopmanOp G ν g (U.adjoint u) ∈ V.map U.adjoint.toLinearMap
      rw [← factorPullbackOp_adjoint_comm_koopman hmp g u]
      exact Submodule.mem_map_of_mem (hV_inv g u huV)
    exact Submodule.topologicalClosure_minimal _ hle
      ((Submodule.isClosed_topologicalClosure _).preimage U.adjoint.continuous)
  exact hmap_sub (Submodule.mem_map_of_mem hUf)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma hasGroupRationalDiscreteSpectrum_of_isModZeroFactor
    (hfac : MulAction.IsModZeroFactor G ν μ)
    (hspec : HasGroupRationalDiscreteSpectrum G μ) :
    HasGroupRationalDiscreteSpectrum G ν := by
  obtain ⟨π, hmp⟩ := hfac
  let U := factorPullbackOp hmp
  rw [hasGroupRationalDiscreteSpectrum_def, eq_top_iff] at hspec ⊢
  intro f _
  have hUf : U f ∈ rationalKroneckerSubspace G μ := hspec trivial
  rw [← factorPullbackOp_adjoint_comp_self hmp f]
  have hmap_sub :
      (rationalKroneckerSubspace G μ).map U.adjoint.toLinearMap ≤
        rationalKroneckerSubspace G ν := by
    refine Submodule.map_le_iff_le_comap.mpr ?_
    have hle : Submodule.span ℂ
        {v : Lp ℂ 2 μ | (Set.range fun g : G ↦ koopmanOp G μ g v).Finite} ≤
        (rationalKroneckerSubspace G ν).comap U.adjoint.toLinearMap := by
      refine Submodule.span_le.mpr fun v hv ↦ ?_
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.le_topologicalClosure _ (Submodule.mem_span_of_mem ?_)
      have heq : (Set.range fun g : G ↦ koopmanOp G ν g (U.adjoint v)) =
          U.adjoint '' (Set.range fun g : G ↦ koopmanOp G μ g v) := by
        ext w
        simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
        exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg ▸ factorPullbackOp_adjoint_comm_koopman hmp g v⟩,
          fun ⟨g, hg⟩ ↦ ⟨g, hg ▸ (factorPullbackOp_adjoint_comm_koopman hmp g v).symm⟩⟩
      change (Set.range fun g : G ↦ koopmanOp G ν g (U.adjoint v)).Finite
      rw [heq]
      exact hv.image U.adjoint
    exact Submodule.topologicalClosure_minimal _ hle
      ((Submodule.isClosed_topologicalClosure _).preimage U.adjoint.continuous)
  exact hmap_sub (Submodule.mem_map_of_mem hUf)

end FactorIntertwining

/-! ### 4. Countable Joinings and Characteristic-Class Closure -/

section JoiningClosure

private lemma norm_indicatorConstLp_sdiff_le {Ω : Type*} [MeasurableSpace Ω]
    {lam : Measure Ω} [IsProbabilityMeasure lam]
    {s A : Set Ω} (hs : MeasurableSet s) (hA : MeasurableSet A) :
    ‖indicatorConstLp 2 hs (measure_ne_top lam s) (1 : ℂ) -
      indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ)‖ ≤
      Real.sqrt (lam.real (s ∆ A)) := by
  let fdiff := indicatorConstLp 2 hs (measure_ne_top lam s) (1 : ℂ) -
    indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ)
  have hae : (fun x ↦ ‖fdiff x‖ₑ ^ (2 : ℝ)) =ᵐ[lam]
      (s ∆ A).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top lam s)
        (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top lam A)
        (c := (1 : ℂ)),
      Lp.coeFn_sub (indicatorConstLp 2 hs (measure_ne_top lam s) (1 : ℂ))
        (indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ))] with x hxs hxA hsub
    change ‖(indicatorConstLp 2 hs (measure_ne_top lam s) (1 : ℂ) -
      indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ)) x‖ₑ ^ (2 : ℝ) = _
    rw [hsub, Pi.sub_apply, hxs, hxA]
    by_cases hxs' : x ∈ s <;> by_cases hxA' : x ∈ A <;> simp [Set.mem_symmDiff, hxs', hxA']
  have hnorm_eq : ‖fdiff‖ = (lam.real (s ∆ A)) ^ ((1 : ℝ) / 2) := by
    rw [Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable fdiff)]
    simp only [ENNReal.toReal_ofNat]
    rw [lintegral_congr_ae hae, lintegral_indicator_const (hs.symmDiff hA), one_mul,
      ← ENNReal.toReal_rpow, ← Measure.real_def]
  rw [hnorm_eq, ← Real.sqrt_eq_rpow]

private lemma mem_closedSubmodule_of_approx_ring {Ω : Type*} [MeasurableSpace Ω]
    {lam : Measure Ω} [IsProbabilityMeasure lam]
    {K : Submodule ℂ (Lp ℂ 2 lam)} (hK_closed : IsClosed (K : Set (Lp ℂ 2 lam)))
    {𝒜 : Set (Set Ω)} (h𝒜_ring : IsSetRing 𝒜)
    (h𝒜_cov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ 𝒜 ∧ lam (⋃₀ D)ᶜ = 0)
    (h𝒜_gen : (inferInstance : MeasurableSpace Ω) = MeasurableSpace.generateFrom 𝒜)
    (h𝒜_mem : ∀ A ∈ 𝒜, ∃ hA : MeasurableSet A,
      indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ) ∈ K)
    {s : Set Ω} (hs : MeasurableSet s) :
    indicatorConstLp 2 hs (measure_ne_top lam s) (1 : ℂ) ∈ K := by
  have hmem_cl :
      indicatorConstLp 2 hs (measure_ne_top lam s) (1 : ℂ) ∈ closure (K : Set (Lp ℂ 2 lam)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨A, hA_mem, hA_lt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      h𝒜_ring h𝒜_cov h𝒜_gen hs (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))
    obtain ⟨hA, hA_K⟩ := h𝒜_mem A hA_mem
    have hreal_lt : lam.real (s ∆ A) < ε ^ 2 :=
      ENNReal.toReal_lt_of_lt_ofReal (by rwa [symmDiff_comm])
    have hsqrt_lt : Real.sqrt (lam.real (s ∆ A)) < ε :=
      (Real.sqrt_lt_sqrt measureReal_nonneg hreal_lt).trans_eq (Real.sqrt_sq hε.le)
    have hnorm_lt : ‖indicatorConstLp 2 hs (measure_ne_top lam s) (1 : ℂ) -
        indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ)‖ < ε :=
      (norm_indicatorConstLp_sdiff_le hs hA).trans_lt hsqrt_lt
    refine ⟨indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ), hA_K, ?_⟩
    rw [dist_eq_norm]
    exact hnorm_lt
  rw [hK_closed.closure_eq] at hmem_cl
  exact hmem_cl

private lemma eq_top_of_closedSubmodule_inter_closed {G : Type*} [Group G]
    {S : ℕ → MeasurePreservingGSystem G}
    {lam : Measure (∀ i : ℕ, (S i).Carrier)} [IsProbabilityMeasure lam]
    {K : Submodule ℂ (Lp ℂ 2 lam)} (hK_closed : IsClosed (K : Set (Lp ℂ 2 lam)))
    (hcoord : ∀ (i : ℕ) {E : Set (S i).Carrier} (hE : MeasurableSet E),
      indicatorConstLp 2 (hE.preimage (measurable_pi_apply i))
        (measure_ne_top lam _) (1 : ℂ) ∈ K)
    (hinter : ∀ {A B : Set (∀ i : ℕ, (S i).Carrier)} (hA : MeasurableSet A) (hB : MeasurableSet B),
      indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ) ∈ K →
      indicatorConstLp 2 hB (measure_ne_top lam B) (1 : ℂ) ∈ K →
      indicatorConstLp 2 (hA.inter hB) (measure_ne_top lam (A ∩ B)) (1 : ℂ) ∈ K) :
    K = ⊤ := by
  let Ω := ∀ i : ℕ, (S i).Carrier
  let 𝒜 : Set (Set Ω) :=
    {A : Set Ω | ∃ hA : MeasurableSet A,
      indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ) ∈ K}
  have hdiff_mem : ∀ {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B),
      indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ) ∈ K →
      indicatorConstLp 2 hB (measure_ne_top lam B) (1 : ℂ) ∈ K →
      indicatorConstLp 2 (hA.diff hB) (measure_ne_top lam (A \ B)) (1 : ℂ) ∈ K := by
    intro A B hA hB hAK hBK
    have heq : indicatorConstLp 2 (hA.diff hB) (measure_ne_top lam (A \ B)) (1 : ℂ) =
        indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ) -
          indicatorConstLp 2 (hA.inter hB) (measure_ne_top lam (A ∩ B)) (1 : ℂ) := by
      refine Lp.ext_iff.mpr ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA.diff hB)
          (hμs := measure_ne_top lam (A \ B)) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top lam A) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (hs := hA.inter hB)
          (hμs := measure_ne_top lam (A ∩ B)) (c := (1 : ℂ)),
        Lp.coeFn_sub (indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ))
          (indicatorConstLp 2 (hA.inter hB) (measure_ne_top lam (A ∩ B)) (1 : ℂ))]
        with x h1 h2 h3 hsub
      rw [h1, hsub, Pi.sub_apply, h2, h3]
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    rw [heq]
    exact K.sub_mem hAK (hinter hA hB hAK hBK)
  have h𝒜_ring : IsSetRing 𝒜 :=
    { empty_mem := ⟨.empty, by simp⟩
      union_mem := fun {A B} ⟨hA, hAK⟩ ⟨hB, hBK⟩ ↦ by
        refine ⟨hA.union hB, ?_⟩
        have heq : indicatorConstLp 2 (hA.union hB) (measure_ne_top lam (A ∪ B)) (1 : ℂ) =
            indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ) +
              indicatorConstLp 2 hB (measure_ne_top lam B) (1 : ℂ) -
              indicatorConstLp 2 (hA.inter hB) (measure_ne_top lam (A ∩ B)) (1 : ℂ) := by
          refine Lp.ext_iff.mpr ?_
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA.union hB)
              (hμs := measure_ne_top lam (A ∪ B)) (c := (1 : ℂ)),
            indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top lam A) (c := (1 : ℂ)),
            indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := measure_ne_top lam B) (c := (1 : ℂ)),
            indicatorConstLp_coeFn (p := 2) (hs := hA.inter hB)
              (hμs := measure_ne_top lam (A ∩ B)) (c := (1 : ℂ)),
            Lp.coeFn_sub
              (indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ) +
                indicatorConstLp 2 hB (measure_ne_top lam B) (1 : ℂ))
              (indicatorConstLp 2 (hA.inter hB) (measure_ne_top lam (A ∩ B)) (1 : ℂ)),
            Lp.coeFn_add
              (indicatorConstLp 2 hA (measure_ne_top lam A) (1 : ℂ))
              (indicatorConstLp 2 hB (measure_ne_top lam B) (1 : ℂ))]
            with x h1 h2 h3 h4 hsub hadd
          rw [h1, hsub, Pi.sub_apply, hadd, Pi.add_apply, h2, h3, h4]
          by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
        rw [heq]
        exact K.sub_mem (K.add_mem hAK hBK) (hinter hA hB hAK hBK)
      sdiff_mem := fun {A B} ⟨hA, hAK⟩ ⟨hB, hBK⟩ ↦ ⟨hA.diff hB, hdiff_mem hA hB hAK hBK⟩ }
  have huniv_mem : Set.univ ∈ 𝒜 :=
    ⟨.univ, by simpa using hcoord 0 MeasurableSet.univ⟩
  have h𝒜_cov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ 𝒜 ∧ lam (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr huniv_mem, by simp⟩
  have hpi_𝒜 : (MeasurableSpace.pi : MeasurableSpace Ω) = MeasurableSpace.generateFrom 𝒜 := by
    refine le_antisymm
      (iSup_le fun i ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun E hE ↦
        MeasurableSpace.measurableSet_generateFrom
          ⟨hE.preimage (measurable_pi_apply i), hcoord i hE⟩)
      (MeasurableSpace.generateFrom_le fun _ ⟨hA, _⟩ ↦ hA)
  obtain ⟨𝒜', h𝒜'_eq⟩ : ∃ 𝒜', 𝒜' = 𝒜 := ⟨𝒜, rfl⟩
  rw [← h𝒜'_eq] at h𝒜_ring h𝒜_cov hpi_𝒜
  rw [eq_top_iff]
  intro f _
  refine Lp.induction (by norm_num) (fun g : Lp ℂ 2 lam ↦ g ∈ K)
    (fun c {s} hs hμs ↦ ?_)
    (fun {f₁ f₂} hf₁ hf₂ _ h1 h2 ↦ by
      have hsum : (hf₁.add hf₂).toLp (f₁ + f₂) = hf₁.toLp f₁ + hf₂.toLp f₂ := by
        refine Lp.ext_iff.mpr ?_
        filter_upwards [hf₁.coeFn_toLp, hf₂.coeFn_toLp, (hf₁.add hf₂).coeFn_toLp,
          Lp.coeFn_add (hf₁.toLp f₁) (hf₂.toLp f₂)] with x h1' h2' h12' hadd
        rw [h12', hadd, Pi.add_apply, Pi.add_apply, h1', h2']
      rw [← hsum]
      exact K.add_mem h1 h2)
    hK_closed f
  have hind : (Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp ℂ 2 lam) =
      c • indicatorConstLp 2 hs (measure_ne_top lam s) (1 : ℂ) := by
    rw [Lp.simpleFunc.coe_indicatorConst]
    refine Lp.ext_iff.mpr ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c),
      Lp.coeFn_smul c (indicatorConstLp 2 hs (measure_ne_top lam s) (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top lam s)
        (c := (1 : ℂ))] with x h1 h2 h3
    simp only [h1, h2, Pi.smul_apply, h3]
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hind]
  refine K.smul_mem c (mem_closedSubmodule_of_approx_ring hK_closed h𝒜_ring h𝒜_cov hpi_𝒜
    (fun A hA ↦ ?_) hs)
  have hA' : A ∈ 𝒜 := h𝒜'_eq ▸ hA
  exact hA'

private lemma mul_indicator_norm_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {A : Set Y} (hA : MeasurableSet A) (g : Lp ℂ 2 ν) :
    ∃ fg : Lp ℂ 2 ν,
      (∀ᵐ x ∂ν, fg x = A.indicator (fun _ ↦ (1 : ℂ)) x * g x) ∧ ‖fg‖ ≤ ‖g‖ := by
  have hmem : MemLp (fun x ↦ A.indicator (fun _ ↦ (1 : ℂ)) x * g x) 2 ν := by
    refine (Lp.memLp g).of_le_mul (c := 1)
      ((AEStronglyMeasurable.indicator aestronglyMeasurable_const hA).mul
        (Lp.aestronglyMeasurable g)) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, one_mul]
    by_cases hx : x ∈ A <;> simp [hx]
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  have hle : eLpNorm (fun x ↦ A.indicator (fun _ ↦ (1 : ℂ)) x * g x) 2 ν ≤ eLpNorm g 2 ν := by
    refine eLpNorm_mono_ae
      ((AEStronglyMeasurable.indicator aestronglyMeasurable_const hA).mul
        (Lp.aestronglyMeasurable g))
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    by_cases hx : x ∈ A <;> simp [hx]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) hle

private lemma mul_bdd_norm_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (f g : Lp ℂ 2 ν) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ᵐ x ∂ν, ‖g x‖ ≤ M) :
    ∃ fg : Lp ℂ 2 ν, (∀ᵐ x ∂ν, fg x = f x * g x) ∧ ‖fg‖ ≤ M * ‖f‖ := by
  have hmem : MemLp (fun x ↦ f x * g x) 2 ν := by
    refine (Lp.memLp f).of_le_mul (c := M)
      ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g)) ?_
    filter_upwards [hbdd] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  refine ⟨hmem.toLp _, hmem.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hM, ← ENNReal.toReal_mul]
  have hle : eLpNorm (fun x ↦ f x * g x) 2 ν ≤ eLpNorm (fun x ↦ M * ‖f x‖) 2 ν := by
    refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g)) ?_
    filter_upwards [hbdd] with x hx
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) ?_
  calc eLpNorm (fun x ↦ f x * g x) 2 ν
      ≤ eLpNorm (fun x ↦ M * ‖f x‖) 2 ν := hle
    _ = ENNReal.ofReal M * eLpNorm (fun x ↦ ‖f x‖) 2 ν := by
        change eLpNorm (M • fun x ↦ ‖f x‖) 2 ν = _
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hM]
    _ = ENNReal.ofReal M * eLpNorm f 2 ν := by
        congr 1
        exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable f).norm
          (Lp.aestronglyMeasurable f) (Eventually.of_forall fun _ ↦ norm_norm _)

private lemma tendsto_mul_indicator_levelSet {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] (u : Lp ℂ 2 ν) {Φ : Y → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_fin : ∀ᵐ x ∂ν, 0 ≤ Φ x) :
    Tendsto (fun R : ℕ ↦
      (mul_indicator_norm_le (hΦ_meas measurableSet_Iic :
        MeasurableSet {x : Y | Φ x ≤ (R : ℝ)}) u).choose) atTop (𝓝 u) := by
  let B : ℕ → Set Y := fun R ↦ {x : Y | Φ x ≤ (R : ℝ)}
  have hB_meas : ∀ R : ℕ, MeasurableSet (B R) := fun R ↦ hΦ_meas measurableSet_Iic
  let w : ℕ → Lp ℂ 2 ν := fun R ↦ (mul_indicator_norm_le (hB_meas R) u).choose
  have hw_ae : ∀ R : ℕ, ∀ᵐ x ∂ν, w R x = (B R).indicator (fun _ ↦ (1 : ℂ)) x * u x :=
    fun R ↦ (mul_indicator_norm_le (hB_meas R) u).choose_spec.1
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim_lint : Tendsto (fun R : ℕ ↦ ∫⁻ x, ‖u x - w R x‖ₑ ^ (2 : ℝ) ∂ν) atTop (𝓝 0) := by
    have hdom : ∀ R : ℕ, ∀ᵐ x ∂ν, ‖u x - w R x‖ₑ ^ (2 : ℝ) ≤ ‖u x‖ₑ ^ (2 : ℝ) := by
      intro R
      filter_upwards [hw_ae R] with x hx
      rw [hx]
      by_cases hxB : x ∈ B R
      · simp [hxB]
      · simp [hxB]
    have hpt : ∀ᵐ x ∂ν, Tendsto (fun R : ℕ ↦ ‖u x - w R x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
      have hae_all : ∀ᵐ x ∂ν, ∀ R : ℕ, w R x = (B R).indicator (fun _ ↦ (1 : ℂ)) x * u x :=
        ae_all_iff.mpr hw_ae
      filter_upwards [hae_all, hΦ_fin] with x hx _
      obtain ⟨R₀, hR₀⟩ := exists_nat_ge (Φ x)
      refine tendsto_atTop_of_eventually_const (i₀ := R₀) fun R hR ↦ ?_
      have hxB : x ∈ B R := hR₀.trans (Nat.cast_le.mpr hR)
      simp [hx R, hxB]
    have hint_u : Integrable (fun x ↦ ‖u x‖ ^ (2 : ℝ)) ν :=
      (Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)
    have hlint_ne_top : (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂ν) ≠ ⊤ := by
      have h1 : (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂ν) = ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ (2 : ℝ)) ∂ν := by
        refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_u
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_ne_top
    have hmeas_seq : ∀ R : ℕ, AEMeasurable (fun x ↦ ‖u x - w R x‖ₑ ^ (2 : ℝ)) ν := by
      intro R
      have h1 : (fun x ↦ ‖u x - w R x‖ₑ ^ (2 : ℝ)) =ᵐ[ν]
          fun x ↦ ‖(u - w R) x‖ₑ ^ (2 : ℝ) := by
        filter_upwards [Lp.coeFn_sub u (w R)] with x hx
        have h2 : (u - w R) x = u x - w R x := hx
        simp only [h2]
      exact (((Lp.aestronglyMeasurable (u - w R)).eNorm).pow_const 2).congr h1.symm
    simpa using tendsto_lintegral_of_dominated_convergence'
      (fun x ↦ ‖u x‖ₑ ^ (2 : ℝ)) hmeas_seq hdom hlint_ne_top hpt
  have hlim_real :
      Tendsto (fun R : ℕ ↦ (∫⁻ x, ‖u x - w R x‖ₑ ^ (2 : ℝ) ∂ν).toReal) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_lint
  have hN_ev := (tendsto_order.mp hlim_real).2 (ε ^ 2) (sq_pos_of_pos hε)
  rw [Filter.eventually_atTop] at hN_ev
  obtain ⟨N, hN⟩ := hN_ev
  refine ⟨N, fun R hR ↦ ?_⟩
  have hlint_eq : (∫⁻ x, ‖(u - w R) x‖ₑ ^ (2 : ℝ) ∂ν) =
      ∫⁻ x, ‖u x - w R x‖ₑ ^ (2 : ℝ) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u (w R)] with x hx
    have h2 : (u - w R) x = u x - w R x := hx
    simp only [h2]
  have hnorm_formula : ‖u - w R‖ =
      ((∫⁻ x, ‖u x - w R x‖ₑ ^ (2 : ℝ) ∂ν).toReal) ^ ((1 : ℝ) / 2) := by
    rw [Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable (u - w R))]
    simp only [ENNReal.toReal_ofNat]
    rw [hlint_eq, ENNReal.toReal_rpow]
  have hwR : (mul_indicator_norm_le (hΦ_meas measurableSet_Iic :
      MeasurableSet {x : Y | Φ x ≤ (R : ℝ)}) u).choose = w R := rfl
  rw [hwR, dist_eq_norm, norm_sub_rev, hnorm_formula, ← Real.sqrt_eq_rpow]
  exact (Real.sqrt_lt_sqrt ENNReal.toReal_nonneg (hN R hR)).trans_eq (Real.sqrt_sq hε.le)

private def IsKroneckerBounded (G : Type*) [Group G] {Y : Type*} [MeasurableSpace Y]
    [MulAction G Y] [MeasurableConstSMul G Y] (ν : Measure Y)
    [SMulInvariantMeasure G Y ν] (w : Lp ℂ 2 ν) : Prop :=
  ∃ (d : ℕ) (b : Fin d → Lp ℂ 2 ν) (M : ℝ),
    0 ≤ M ∧ (∀ i : Fin d, ∀ᵐ x ∂ν, ‖b i x‖ ≤ M) ∧
    (∀ (g : G) (i : Fin d), ∃ c : Fin d → ℂ, koopmanOp G ν g (b i) = ∑ j : Fin d, c j • b j) ∧
    ∃ a : Fin d → ℂ, w = ∑ j : Fin d, a j • b j

private lemma isKroneckerBounded_bound {G Y : Type*} [Group G] [MeasurableSpace Y]
    [MulAction G Y] [MeasurableConstSMul G Y] {ν : Measure Y}
    [SMulInvariantMeasure G Y ν] {w : Lp ℂ 2 ν} (hw : IsKroneckerBounded G ν w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂ν, ‖w x‖ ≤ M := by
  obtain ⟨d, b, M, hM, hbdd, _, a, rfl⟩ := hw
  refine ⟨(∑ j : Fin d, ‖a j‖) * M,
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hM, ?_⟩
  have hae_b : ∀ᵐ x ∂ν, ∀ j : Fin d, ‖b j x‖ ≤ M := ae_all_iff.mpr hbdd
  have hae_sum : (∑ j : Fin d, a j • b j) =ᵐ[ν] fun x ↦ ∑ j : Fin d, a j * b j x := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℂ 2 ν
    | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        filter_upwards [Lp.coeFn_add (a j • b j) (∑ k ∈ s, a k • b k),
          Lp.coeFn_smul (a j) (b j), ih] with x hadd hsmul hrest
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hrest]
  filter_upwards [hae_b, hae_sum] with x hbx hsum
  rw [hsum]
  calc ‖∑ j : Fin d, a j * b j x‖
      ≤ ∑ j : Fin d, ‖a j * b j x‖ := norm_sum_le _ _
    _ = ∑ j : Fin d, ‖a j‖ * ‖b j x‖ := Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
    _ ≤ ∑ j : Fin d, ‖a j‖ * M :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbx j) (norm_nonneg _)
    _ = (∑ j : Fin d, ‖a j‖) * M := (Finset.sum_mul _ _ _).symm

private lemma isKroneckerBounded_mem_kronecker {G Y : Type*} [Group G] [MeasurableSpace Y]
    [MulAction G Y] [MeasurableConstSMul G Y] {ν : Measure Y}
    [SMulInvariantMeasure G Y ν] {w : Lp ℂ 2 ν} (hw : IsKroneckerBounded G ν w) :
    w ∈ kroneckerSubspace G ν := by
  obtain ⟨d, b, _, _, _, hinv, a, rfl⟩ := hw
  let V : Submodule ℂ (Lp ℂ 2 ν) := Submodule.span ℂ (Set.range b)
  have hV_fin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  have hV_inv : ∀ g : G, ∀ v ∈ V, koopmanOp G ν g v ∈ V := by
    intro g v hv
    induction hv using Submodule.span_induction with
    | mem _ hmem =>
        obtain ⟨i, rfl⟩ := hmem
        obtain ⟨c, hc⟩ := hinv g i
        rw [hc]
        exact V.sum_mem fun j _ ↦ V.smul_mem (c j) (Submodule.subset_span ⟨j, rfl⟩)
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add]; exact V.add_mem ihx ihy
    | smul c x _ ihx => rw [map_smul]; exact V.smul_mem c ihx
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨V, hV_fin, hV_inv, ?_⟩)
  exact V.sum_mem fun j _ ↦ V.smul_mem (a j) (Submodule.subset_span ⟨j, rfl⟩)

private lemma exists_bdd_finDim_approx {G Y : Type*} [Group G] [MeasurableSpace Y]
    [MulAction G Y] [MeasurableConstSMul G Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G Y ν] {V : Submodule ℂ (Lp ℂ 2 ν)} (hV_fin : FiniteDimensional ℂ V)
    (hV_inv : ∀ g : G, ∀ v ∈ V, koopmanOp G ν g v ∈ V) {u : Lp ℂ 2 ν} (huV : u ∈ V)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : Lp ℂ 2 ν, IsKroneckerBounded G ν w ∧ ‖u - w‖ < δ := by
  classical
  let d := Module.finrank ℂ V
  let e : OrthonormalBasis (Fin d) ℂ V := stdOrthonormalBasis ℂ V
  let b : Fin d → Lp ℂ 2 ν := fun j ↦ (e j : Lp ℂ 2 ν)
  let Φ : Y → ℝ := fun x ↦ ∑ j : Fin d, ‖b j x‖ ^ 2
  have hΦ_meas : Measurable Φ :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((Lp.stronglyMeasurable (b j)).measurable.norm).pow_const 2
  have hΦ_inv : ∀ g : G, ∀ᵐ x ∂ν, Φ (g⁻¹ • x) = Φ x := by
    intro g
    let Ug : V →ₗᵢ[ℂ] V :=
      { toLinearMap :=
          { toFun := fun v ↦ ⟨koopmanOp G ν g v.1, hV_inv g v.1 v.2⟩
            map_add' := fun v₁ v₂ ↦ Subtype.ext (map_add _ _ _)
            map_smul' := fun c v ↦ Subtype.ext (map_smul _ _ _) }
        norm_map' := fun v ↦ koopmanOp_norm G ν g v.1 }
    let Uginv : V →ₗᵢ[ℂ] V :=
      { toLinearMap :=
          { toFun := fun v ↦ ⟨koopmanOp G ν g⁻¹ v.1, hV_inv g⁻¹ v.1 v.2⟩
            map_add' := fun v₁ v₂ ↦ Subtype.ext (map_add _ _ _)
            map_smul' := fun c v ↦ Subtype.ext (map_smul _ _ _) }
        norm_map' := fun v ↦ koopmanOp_norm G ν g⁻¹ v.1 }
    have hae_repr : ∀ᵐ x ∂ν, ∀ i : Fin d,
        (koopmanOp G ν g (b i)) x = ∑ j : Fin d, inner ℂ (e j) (Ug (e i)) * b j x := by
      rw [ae_all_iff]
      intro i
      have hrep : (Ug (e i) : Lp ℂ 2 ν) =
          ∑ j : Fin d, inner ℂ (e j) (Ug (e i)) • b j := by
        have h := congr_arg Subtype.val (e.sum_repr (Ug (e i)))
        simp only [OrthonormalBasis.repr_apply_apply] at h
        simpa [b] using h.symm
      have hsum_ae : (∑ j : Fin d, inner ℂ (e j) (Ug (e i)) • b j) =ᵐ[ν]
          fun x ↦ ∑ j : Fin d, inner ℂ (e j) (Ug (e i)) * b j x := by
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty]
            exact Lp.coeFn_zero ℂ 2 ν
        | insert j s hj ih =>
            simp only [Finset.sum_insert hj]
            filter_upwards [Lp.coeFn_add (inner ℂ (e j) (Ug (e i)) • b j)
                (∑ k ∈ s, inner ℂ (e k) (Ug (e i)) • b k),
              Lp.coeFn_smul (inner ℂ (e j) (Ug (e i))) (b j), ih] with x hadd hsmul hrest
            rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hrest]
      filter_upwards [hsum_ae] with x hx
      have hUg_eq : koopmanOp G ν g (b i) = (Ug (e i) : Lp ℂ 2 ν) := rfl
      rw [hUg_eq, hrep, hx]
    have hae_eval : ∀ᵐ x ∂ν, ∀ i : Fin d, (koopmanOp G ν g (b i)) x = b i (g⁻¹ • x) := by
      rw [ae_all_iff]
      intro i
      exact Lp.coeFn_compMeasurePreserving (α := Y) (b i) (measurePreserving_smul g⁻¹ ν)
    filter_upwards [hae_repr, hae_eval] with x hrepr heval
    let vz : V := ∑ j : Fin d, star (b j x) • e j
    have hvz_norm : ‖vz‖ ^ 2 = ∑ j : Fin d, ‖b j x‖ ^ 2 := by
      have hre : ‖vz‖ ^ 2 = RCLike.re (inner ℂ vz vz) := @norm_sq_eq_re_inner ℂ _ _ _ _ vz
      rw [hre]
      dsimp only [vz]
      rw [sum_inner, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
        simp [RCLike.mul_conj]
        norm_cast
      · intro k _ hkj
        rw [inner_smul_left, inner_smul_right, e.orthonormal.2 hkj.symm, mul_zero, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hinner_eq : ∀ i : Fin d,
        inner ℂ (e i) (Uginv vz) = star ((koopmanOp G ν g (b i)) x) := by
      intro i
      have hadj : inner ℂ (e i) (Uginv vz) = inner ℂ (Ug (e i)) vz := by
        have h1 : inner ℂ (Ug (e i)) vz = inner ℂ (Uginv (Ug (e i))) (Uginv vz) :=
          (Uginv.inner_map_map _ _).symm
        have h2 : Uginv (Ug (e i)) = e i := Subtype.ext (by
          change koopmanOp G ν g⁻¹ (koopmanOp G ν g (b i)) = b i
          rw [← koopmanOp_mul, inv_mul_cancel, koopmanOp_one])
        rw [h1, h2]
      rw [hadj]
      dsimp only [vz]
      rw [inner_sum, hrepr i, star_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, star_mul, ← inner_conj_symm]
      rfl
    have hparseval : ∑ i : Fin d, ‖inner ℂ (e i) (Uginv vz)‖ ^ 2 = ‖Uginv vz‖ ^ 2 :=
      e.sum_sq_norm_inner_right (Uginv vz)
    calc Φ (g⁻¹ • x)
        = ∑ i : Fin d, ‖b i (g⁻¹ • x)‖ ^ 2 := rfl
      _ = ∑ i : Fin d, ‖(koopmanOp G ν g (b i)) x‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [heval i]
      _ = ∑ i : Fin d, ‖inner ℂ (e i) (Uginv vz)‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hinner_eq i, norm_star]
      _ = ‖Uginv vz‖ ^ 2 := hparseval
      _ = ‖vz‖ ^ 2 := by rw [Uginv.norm_map]
      _ = Φ x := hvz_norm
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp (tendsto_mul_indicator_levelSet u hΦ_meas
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) δ hδ
  let B : Set Y := {x : Y | Φ x ≤ (R : ℝ)}
  have hB_meas : MeasurableSet B := hΦ_meas measurableSet_Iic
  let cut : Lp ℂ 2 ν → Lp ℂ 2 ν := fun v ↦ (mul_indicator_norm_le hB_meas v).choose
  let b' : Fin d → Lp ℂ 2 ν := fun j ↦ cut (b j)
  have hcut_add : ∀ v₁ v₂ : Lp ℂ 2 ν, cut (v₁ + v₂) = cut v₁ + cut v₂ := by
    intro v₁ v₂
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(mul_indicator_norm_le hB_meas (v₁ + v₂)).choose_spec.1,
      (mul_indicator_norm_le hB_meas v₁).choose_spec.1,
      (mul_indicator_norm_le hB_meas v₂).choose_spec.1,
      Lp.coeFn_add v₁ v₂, Lp.coeFn_add (cut v₁) (cut v₂)] with x h1 h2 h3 h4 h5
    change cut (v₁ + v₂) x = _ at h1
    change cut v₁ x = _ at h2
    change cut v₂ x = _ at h3
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
  have hcut_smul : ∀ (c : ℂ) (v : Lp ℂ 2 ν), cut (c • v) = c • cut v := by
    intro c v
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(mul_indicator_norm_le hB_meas (c • v)).choose_spec.1,
      (mul_indicator_norm_le hB_meas v).choose_spec.1,
      Lp.coeFn_smul c v, Lp.coeFn_smul c (cut v)] with x h1 h2 h3 h4
    change cut (c • v) x = _ at h1
    change cut v x = _ at h2
    rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hcut_sum : ∀ (s : Finset (Fin d)) (f : Fin d → Lp ℂ 2 ν),
      cut (∑ j ∈ s, f j) = ∑ j ∈ s, cut (f j) := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(mul_indicator_norm_le hB_meas (0 : Lp ℂ 2 ν)).choose_spec.1,
          Lp.coeFn_zero ℂ 2 ν] with x h1 h2
        change cut 0 x = _ at h1
        rw [h1, h2, Pi.zero_apply, mul_zero]
    | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        rw [hcut_add, ih]
  refine ⟨cut u, ⟨d, b', (R : ℝ) + 1, by positivity, fun j ↦ ?_, fun g i ↦ ?_,
    fun j ↦ e.repr ⟨u, huV⟩ j, ?_⟩, ?_⟩
  · filter_upwards [(mul_indicator_norm_le hB_meas (b j)).choose_spec.1] with x hx
    change cut (b j) x = _ at hx
    rw [hx]
    by_cases hxB : x ∈ B
    · simp only [hxB, Set.indicator_of_mem, one_mul]
      have hsq : ‖b j x‖ ^ 2 ≤ ((R : ℝ) + 1) ^ 2 := by
        have h1 : ‖b j x‖ ^ 2 ≤ (R : ℝ) :=
          (Finset.single_le_sum (f := fun k : Fin d ↦ ‖b k x‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hxB
        nlinarith [Nat.cast_nonneg (α := ℝ) R]
      nlinarith [norm_nonneg (b j x), Nat.cast_nonneg (α := ℝ) R]
    · simp only [hxB, Set.indicator_of_notMem, not_false_eq_true, zero_mul, norm_zero]
      positivity
  · refine ⟨fun j ↦ inner ℂ (e j) ⟨koopmanOp G ν g (b i), hV_inv g (b i) (e i).2⟩, ?_⟩
    have hrep : koopmanOp G ν g (b i) =
        ∑ j : Fin d, inner ℂ (e j) ⟨koopmanOp G ν g (b i), hV_inv g (b i) (e i).2⟩ • b j := by
      have h := congr_arg Subtype.val
        (e.sum_repr ⟨koopmanOp G ν g (b i), hV_inv g (b i) (e i).2⟩)
      simp only [OrthonormalBasis.repr_apply_apply] at h
      simpa [b] using h.symm
    have hcomm : koopmanOp G ν g (cut (b i)) = cut (koopmanOp G ν g (b i)) := by
      refine Lp.ext_iff.mpr ?_
      filter_upwards [(mul_indicator_norm_le hB_meas (koopmanOp G ν g (b i))).choose_spec.1,
        Lp.coeFn_compMeasurePreserving (α := Y) (cut (b i)) (measurePreserving_smul g⁻¹ ν),
        (measurePreserving_smul g⁻¹ ν).quasiMeasurePreserving.ae
          (mul_indicator_norm_le hB_meas (b i)).choose_spec.1,
        Lp.coeFn_compMeasurePreserving (α := Y) (b i) (measurePreserving_smul g⁻¹ ν),
        hΦ_inv g] with x h1 h2 h3 h4 h5
      have h2' : (koopmanOp G ν g (cut (b i))) x = (cut (b i)) (g⁻¹ • x) := h2
      have h4' : (koopmanOp G ν g (b i)) x = (b i) (g⁻¹ • x) := h4
      rw [h1, h2', h3, ← h4']
      have hmem_iff : g⁻¹ • x ∈ B ↔ x ∈ B := by simp only [B, Set.mem_ofPred_eq, h5]
      by_cases hxB : x ∈ B
      · have hgx : g⁻¹ • x ∈ B := hmem_iff.mpr hxB
        simp [hxB, hgx]
      · have hgx : g⁻¹ • x ∉ B := fun h ↦ hxB (hmem_iff.mp h)
        simp [hxB, hgx]
    rw [hcomm]
    conv_lhs => rw [hrep, hcut_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcut_smul]
  · have hu_rep : u = ∑ j : Fin d, e.repr ⟨u, huV⟩ j • b j := by
      have h := congr_arg Subtype.val (e.sum_repr ⟨u, huV⟩)
      simpa [b] using h.symm
    conv_lhs => rw [hu_rep, hcut_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcut_smul]
  · have hd := hR R le_rfl
    have hcut_u : (mul_indicator_norm_le (hΦ_meas measurableSet_Iic :
        MeasurableSet {x : Y | Φ x ≤ (R : ℝ)}) u).choose = cut u := rfl
    rw [hcut_u, dist_eq_norm, norm_sub_rev] at hd
    exact hd

private lemma isKroneckerBounded_mul {G Y : Type*} [Group G] [MeasurableSpace Y]
    [MulAction G Y] [MeasurableConstSMul G Y] {ν : Measure Y}
    [SMulInvariantMeasure G Y ν] {w₁ w₂ : Lp ℂ 2 ν}
    (hw₁ : IsKroneckerBounded G ν w₁) (hw₂ : IsKroneckerBounded G ν w₂) :
    ∃ w₁₂ : Lp ℂ 2 ν, (∀ᵐ x ∂ν, w₁₂ x = w₁ x * w₂ x) ∧ IsKroneckerBounded G ν w₁₂ := by
  classical
  obtain ⟨d₁, b₁, M₁, hM₁, hbdd₁, hinv₁, a₁, rfl⟩ := hw₁
  obtain ⟨d₂, b₂, M₂, hM₂, hbdd₂, hinv₂, a₂, rfl⟩ := hw₂
  let eFin := Fintype.equivFin (Fin d₁ × Fin d₂)
  let N := Fintype.card (Fin d₁ × Fin d₂)
  let prodOp : Fin d₁ → Fin d₂ → Lp ℂ 2 ν := fun i j ↦
    (mul_bdd_norm_le (b₁ i) (b₂ j) hM₂ (hbdd₂ j)).choose
  have hprod_ae : ∀ i j, ∀ᵐ x ∂ν, prodOp i j x = b₁ i x * b₂ j x :=
    fun i j ↦ (mul_bdd_norm_le (b₁ i) (b₂ j) hM₂ (hbdd₂ j)).choose_spec.1
  let b₁₂ : Fin N → Lp ℂ 2 ν := fun k ↦ prodOp (eFin.symm k).1 (eFin.symm k).2
  let a₁₂ : Fin N → ℂ := fun k ↦ a₁ (eFin.symm k).1 * a₂ (eFin.symm k).2
  let w₁₂ : Lp ℂ 2 ν := ∑ k : Fin N, a₁₂ k • b₁₂ k
  refine ⟨w₁₂, ?_, ⟨N, b₁₂, M₁ * M₂, mul_nonneg hM₁ hM₂, fun k ↦ ?_, fun g k ↦ ?_, a₁₂, rfl⟩⟩
  · have hae_p : ∀ᵐ x ∂ν, ∀ i j, prodOp i j x = b₁ i x * b₂ j x :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hprod_ae i j
    have hae_s1 : (∑ i : Fin d₁, a₁ i • b₁ i) =ᵐ[ν] fun x ↦ ∑ i : Fin d₁, a₁ i * b₁ i x := by
      induction (Finset.univ : Finset (Fin d₁)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 ν
      | insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          filter_upwards [Lp.coeFn_add (a₁ i • b₁ i) (∑ r ∈ s, a₁ r • b₁ r),
            Lp.coeFn_smul (a₁ i) (b₁ i), ih] with x hadd hsmul hrest
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hrest]
    have hae_s2 : (∑ j : Fin d₂, a₂ j • b₂ j) =ᵐ[ν] fun x ↦ ∑ j : Fin d₂, a₂ j * b₂ j x := by
      induction (Finset.univ : Finset (Fin d₂)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 ν
      | insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          filter_upwards [Lp.coeFn_add (a₂ j • b₂ j) (∑ r ∈ s, a₂ r • b₂ r),
            Lp.coeFn_smul (a₂ j) (b₂ j), ih] with x hadd hsmul hrest
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hrest]
    have hae_sw : w₁₂ =ᵐ[ν] fun x ↦ ∑ k : Fin N, a₁₂ k * b₁₂ k x := by
      dsimp only [w₁₂]
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 ν
      | insert k s hk ih =>
          simp only [Finset.sum_insert hk]
          filter_upwards [Lp.coeFn_add (a₁₂ k • b₁₂ k) (∑ r ∈ s, a₁₂ r • b₁₂ r),
            Lp.coeFn_smul (a₁₂ k) (b₁₂ k), ih] with x hadd hsmul hrest
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hrest]
    filter_upwards [hae_p, hae_s1, hae_s2, hae_sw] with x hp hs1 hs2 hsw
    rw [hsw, hs1, hs2]
    calc ∑ k : Fin N, a₁₂ k * b₁₂ k x
        = ∑ p : Fin d₁ × Fin d₂, (a₁ p.1 * a₂ p.2) * prodOp p.1 p.2 x :=
          Equiv.sum_comp eFin.symm fun p ↦ (a₁ p.1 * a₂ p.2) * prodOp p.1 p.2 x
      _ = ∑ p : Fin d₁ × Fin d₂, (a₁ p.1 * a₂ p.2) * (b₁ p.1 x * b₂ p.2 x) :=
          Finset.sum_congr rfl fun p _ ↦ by rw [hp p.1 p.2]
      _ = (∑ i : Fin d₁, a₁ i * b₁ i x) * (∑ j : Fin d₂, a₂ j * b₂ j x) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  · filter_upwards [hprod_ae (eFin.symm k).1 (eFin.symm k).2,
      hbdd₁ (eFin.symm k).1, hbdd₂ (eFin.symm k).2] with x hp h1 h2
    dsimp only [b₁₂]
    rw [hp, norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) hM₁
  · obtain ⟨c₁, hc₁⟩ := hinv₁ g (eFin.symm k).1
    obtain ⟨c₂, hc₂⟩ := hinv₂ g (eFin.symm k).2
    refine ⟨fun l ↦ c₁ (eFin.symm l).1 * c₂ (eFin.symm l).2, ?_⟩
    refine Lp.ext_iff.mpr ?_
    have hae_all_p : ∀ᵐ x ∂ν, ∀ i j, prodOp i j x = b₁ i x * b₂ j x :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hprod_ae i j
    have hae_c1 : (∑ i : Fin d₁, c₁ i • b₁ i) =ᵐ[ν] fun x ↦ ∑ i : Fin d₁, c₁ i * b₁ i x := by
      induction (Finset.univ : Finset (Fin d₁)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 ν
      | insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          filter_upwards [Lp.coeFn_add (c₁ i • b₁ i) (∑ r ∈ s, c₁ r • b₁ r),
            Lp.coeFn_smul (c₁ i) (b₁ i), ih] with x hadd hsmul hrest
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hrest]
    have hae_c2 : (∑ j : Fin d₂, c₂ j • b₂ j) =ᵐ[ν] fun x ↦ ∑ j : Fin d₂, c₂ j * b₂ j x := by
      induction (Finset.univ : Finset (Fin d₂)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 ν
      | insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          filter_upwards [Lp.coeFn_add (c₂ j • b₂ j) (∑ r ∈ s, c₂ r • b₂ r),
            Lp.coeFn_smul (c₂ j) (b₂ j), ih] with x hadd hsmul hrest
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hrest]
    have hae_rhs :
        (∑ l : Fin N, (c₁ (eFin.symm l).1 * c₂ (eFin.symm l).2) • b₁₂ l) =ᵐ[ν]
          fun x ↦ ∑ l : Fin N, (c₁ (eFin.symm l).1 * c₂ (eFin.symm l).2) * b₁₂ l x := by
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 ν
      | insert l s hl ih =>
          simp only [Finset.sum_insert hl]
          filter_upwards [Lp.coeFn_add
              ((c₁ (eFin.symm l).1 * c₂ (eFin.symm l).2) • b₁₂ l)
              (∑ r ∈ s, (c₁ (eFin.symm r).1 * c₂ (eFin.symm r).2) • b₁₂ r),
            Lp.coeFn_smul (c₁ (eFin.symm l).1 * c₂ (eFin.symm l).2) (b₁₂ l), ih]
            with x hadd hsmul hrest
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hrest]
    filter_upwards [Lp.coeFn_compMeasurePreserving (α := Y) (b₁₂ k) (measurePreserving_smul g⁻¹ ν),
      (measurePreserving_smul g⁻¹ ν).quasiMeasurePreserving.ae
        (hprod_ae (eFin.symm k).1 (eFin.symm k).2),
      Lp.coeFn_compMeasurePreserving (α := Y) (b₁ (eFin.symm k).1) (measurePreserving_smul g⁻¹ ν),
      Lp.coeFn_compMeasurePreserving (α := Y) (b₂ (eFin.symm k).2) (measurePreserving_smul g⁻¹ ν),
      hae_all_p, hae_c1, hae_c2, hae_rhs] with x hk1 hk2 hb1g hb2g hp hc1x hc2x hrhs
    have h1x : (koopmanOp G ν g (b₁ (eFin.symm k).1)) x = ∑ i : Fin d₁, c₁ i * b₁ i x := by
      rw [hc₁, hc1x]
    have h2x : (koopmanOp G ν g (b₂ (eFin.symm k).2)) x = ∑ j : Fin d₂, c₂ j * b₂ j x := by
      rw [hc₂, hc2x]
    have hk1' : (koopmanOp G ν g (b₁₂ k)) x = b₁₂ k (g⁻¹ • x) := hk1
    have hb1' : (koopmanOp G ν g (b₁ (eFin.symm k).1)) x = (b₁ (eFin.symm k).1) (g⁻¹ • x) := hb1g
    have hb2' : (koopmanOp G ν g (b₂ (eFin.symm k).2)) x = (b₂ (eFin.symm k).2) (g⁻¹ • x) := hb2g
    rw [hk1', hk2, ← hb1', ← hb2', h1x, h2x, hrhs]
    calc (∑ i : Fin d₁, c₁ i * b₁ i x) * (∑ j : Fin d₂, c₂ j * b₂ j x)
        = ∑ p : Fin d₁ × Fin d₂, (c₁ p.1 * c₂ p.2) * (b₁ p.1 x * b₂ p.2 x) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ p : Fin d₁ × Fin d₂, (c₁ p.1 * c₂ p.2) * prodOp p.1 p.2 x :=
          Finset.sum_congr rfl fun p _ ↦ by rw [hp p.1 p.2]
      _ = ∑ l : Fin N, (c₁ (eFin.symm l).1 * c₂ (eFin.symm l).2) * b₁₂ l x :=
          (Equiv.sum_comp eFin.symm fun p ↦ (c₁ p.1 * c₂ p.2) * prodOp p.1 p.2 x).symm

private lemma mem_topologicalClosure_iff_metric {M : Type*} [NormedAddCommGroup M]
    [NormedSpace ℂ M] {K : Submodule ℂ M} {x : M} :
    x ∈ K.topologicalClosure ↔ ∀ ε > 0, ∃ y ∈ K, ‖x - y‖ < ε := by
  rw [← SetLike.mem_coe]
  exact Metric.mem_closure_iff.trans (by simp [dist_eq_norm])

private lemma isKroneckerBounded_dense {G Y : Type*} [Group G] [MeasurableSpace Y]
    [MulAction G Y] [MeasurableConstSMul G Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G Y ν] {f : Lp ℂ 2 ν} (hf : f ∈ kroneckerSubspace G ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Lp ℂ 2 ν, IsKroneckerBounded G ν w ∧ ‖f - w‖ < ε := by
  let D : Submodule ℂ (Lp ℂ 2 ν) :=
    { carrier := {w : Lp ℂ 2 ν | IsKroneckerBounded G ν w}
      zero_mem' := ⟨0, Fin.elim0, 0, le_rfl, fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i,
        Fin.elim0, by simp⟩
      add_mem' := by
        rintro w₁ w₂ ⟨d₁, b₁, M₁, hM₁, hbdd₁, hinv₁, a₁, rfl⟩
          ⟨d₂, b₂, M₂, hM₂, hbdd₂, hinv₂, a₂, rfl⟩
        refine ⟨d₁ + d₂, Fin.append b₁ b₂, max M₁ M₂, le_max_of_le_left hM₁, fun k ↦ ?_,
          fun g k ↦ ?_, Fin.append a₁ a₂, ?_⟩
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
          · filter_upwards [hbdd₁ i] with x hx; simpa using hx.trans (le_max_left M₁ M₂)
          · filter_upwards [hbdd₂ j] with x hx; simpa using hx.trans (le_max_right M₁ M₂)
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
          · obtain ⟨c, hc⟩ := hinv₁ g i
            refine ⟨Fin.append c 0, ?_⟩
            simp [Fin.sum_univ_add, hc]
          · obtain ⟨c, hc⟩ := hinv₂ g j
            refine ⟨Fin.append 0 c, ?_⟩
            simp [Fin.sum_univ_add, hc]
        · simp [Fin.sum_univ_add]
      smul_mem' := by
        rintro c w ⟨d, b, M, hM, hbdd, hinv, a, rfl⟩
        exact ⟨d, b, M, hM, hbdd, hinv, fun j ↦ c * a j, by
          simp [Finset.smul_sum, mul_smul]⟩ }
  have hspan_sub :
      Submodule.span ℂ {v : Lp ℂ 2 ν |
        ∃ V : Submodule ℂ (Lp ℂ 2 ν), FiniteDimensional ℂ V ∧
          (∀ g : G, ∀ u ∈ V, koopmanOp G ν g u ∈ V) ∧ v ∈ V} ≤ D.topologicalClosure := by
    refine Submodule.span_le.mpr fun v hv ↦ ?_
    obtain ⟨V, hV_fin, hV_inv, hvV⟩ := hv
    rw [SetLike.mem_coe, mem_topologicalClosure_iff_metric]
    intro δ hδ
    obtain ⟨w, hwD, hdist⟩ := exists_bdd_finDim_approx hV_fin hV_inv hvV hδ
    exact ⟨w, hwD, hdist⟩
  have hf_cl : f ∈ D.topologicalClosure :=
    Submodule.topologicalClosure_minimal _ hspan_sub D.isClosed_topologicalClosure hf
  rw [mem_topologicalClosure_iff_metric] at hf_cl
  exact hf_cl ε hε

private lemma indicator_inter_mem_kronecker {G Y : Type*} [Group G] [MeasurableSpace Y]
    [MulAction G Y] [MeasurableConstSMul G Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G Y ν] {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAK : indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℂ) ∈ kroneckerSubspace G ν)
    (hBK : indicatorConstLp 2 hB (measure_ne_top ν B) (1 : ℂ) ∈ kroneckerSubspace G ν) :
    indicatorConstLp 2 (hA.inter hB) (measure_ne_top ν (A ∩ B)) (1 : ℂ) ∈
      kroneckerSubspace G ν := by
  let fA := indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℂ)
  let fB := indicatorConstLp 2 hB (measure_ne_top ν B) (1 : ℂ)
  let fAB := indicatorConstLp 2 (hA.inter hB) (measure_ne_top ν (A ∩ B)) (1 : ℂ)
  have hcl : closure (kroneckerSubspace G ν : Set (Lp ℂ 2 ν)) = kroneckerSubspace G ν :=
    (Submodule.isClosed_topologicalClosure _).closure_eq
  rw [← SetLike.mem_coe, ← hcl, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v, hv_bdd, hv_lt⟩ := isKroneckerBounded_dense hBK (half_pos hε)
  obtain ⟨M, hM, hv_le⟩ := isKroneckerBounded_bound hv_bdd
  have hM1 : 0 < M + 1 := by linarith
  obtain ⟨u, hu_bdd, hu_lt⟩ :=
    isKroneckerBounded_dense hAK (div_pos (half_pos hε) (mul_pos two_pos hM1))
  obtain ⟨uv, huv_ae, huv_bdd⟩ := isKroneckerBounded_mul hu_bdd hv_bdd
  refine ⟨uv, isKroneckerBounded_mem_kronecker huv_bdd, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  obtain ⟨t1, ht1_ae, ht1_norm⟩ := mul_indicator_norm_le hA (fB - v)
  obtain ⟨t2, ht2_ae, ht2_norm⟩ := mul_bdd_norm_le (fA - u) v hM hv_le
  have hdecomp : fAB - uv = t1 + t2 := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top ν A)
        (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := measure_ne_top ν B) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (hs := hA.inter hB) (hμs := measure_ne_top ν (A ∩ B))
        (c := (1 : ℂ)),
      Lp.coeFn_sub fAB uv, Lp.coeFn_add t1 t2, Lp.coeFn_sub fB v, Lp.coeFn_sub fA u,
      ht1_ae, ht2_ae, huv_ae] with x h1A h1B h1AB hsub hadd hsubB hsubA ht1 ht2 huv
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, ht1, ht2, hsubB, Pi.sub_apply,
      hsubA, Pi.sub_apply, huv, h1AB, h1A, h1B]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB] <;> ring
  rw [norm_sub_rev]
  change ‖fAB - uv‖ < ε
  rw [hdecomp]
  have h2_lt : M * ‖fA - u‖ < ε / 2 := by
    calc M * ‖fA - u‖
        ≤ (M + 1) * ‖fA - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (M + 1) * ((ε / 2) / (2 * (M + 1))) := mul_lt_mul_of_pos_left hu_lt hM1
      _ = ε / 4 := by field_simp [hM1.ne']; norm_num
      _ < ε / 2 := by linarith
  calc ‖t1 + t2‖
      ≤ ‖t1‖ + ‖t2‖ := norm_add_le _ _
    _ ≤ ‖fB - v‖ + M * ‖fA - u‖ := add_le_add ht1_norm ht2_norm
    _ < ε / 2 + ε / 2 := add_lt_add hv_lt h2_lt
    _ = ε := add_halves ε

private lemma exists_bdd_finOrbit_approx {G Y : Type*} [Group G] [MeasurableSpace Y]
    [MulAction G Y] [MeasurableConstSMul G Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G Y ν] {v : Lp ℂ 2 ν}
    (hv : (Set.range fun g : G ↦ koopmanOp G ν g v).Finite)
    {η : ℝ} (hη : 0 < η) :
    ∃ (w : Lp ℂ 2 ν) (M : ℝ), 0 ≤ M ∧ (∀ᵐ x ∂ν, ‖w x‖ ≤ M) ∧
      (Set.range fun g : G ↦ koopmanOp G ν g w).Finite ∧ ‖v - w‖ < η := by
  classical
  let S : Finset (Lp ℂ 2 ν) := hv.toFinset
  let Φ : Y → ℝ := fun x ↦ ∑ u ∈ S, ‖u x‖ ^ 2
  have hΦ_meas : Measurable Φ :=
    Finset.measurable_sum S fun u _ ↦ ((Lp.stronglyMeasurable u).measurable.norm).pow_const 2
  have hinj_g : ∀ g : G, Function.Injective (koopmanOp G ν g) := by
    intro g u₁ u₂ heq
    have h1 : koopmanOp G ν g⁻¹ (koopmanOp G ν g u₁) = koopmanOp G ν g⁻¹ (koopmanOp G ν g u₂) :=
      congr_arg _ heq
    rwa [← koopmanOp_mul, ← koopmanOp_mul, inv_mul_cancel,
      koopmanOp_one, koopmanOp_one] at h1
  have hΦ_inv : ∀ g : G, ∀ᵐ x ∂ν, Φ (g⁻¹ • x) = Φ x := by
    intro g
    have hperm : S.image (koopmanOp G ν g) = S := by
      refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
      · obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨h, rfl⟩ := hv.mem_toFinset.mp huS
        exact hv.mem_toFinset.mpr ⟨g * h, koopmanOp_mul G ν g h v⟩
      · rw [Finset.card_image_of_injective _ (hinj_g g)]
    have hae_eval : ∀ᵐ x ∂ν, ∀ u : S, (koopmanOp G ν g u.1) x = u.1 (g⁻¹ • x) := by
      rw [ae_all_iff]
      intro u
      exact Lp.coeFn_compMeasurePreserving (α := Y) u.1 (measurePreserving_smul g⁻¹ ν)
    filter_upwards [hae_eval] with x heval
    have hsum_img :
        ∑ w ∈ S.image (koopmanOp G ν g), ‖w x‖ ^ 2 =
          ∑ u ∈ S, ‖(koopmanOp G ν g u) x‖ ^ 2 :=
      Finset.sum_image fun u₁ _ u₂ _ heq ↦ hinj_g g heq
    calc Φ (g⁻¹ • x)
        = ∑ u ∈ S, ‖u (g⁻¹ • x)‖ ^ 2 := rfl
      _ = ∑ u ∈ S, ‖(koopmanOp G ν g u) x‖ ^ 2 :=
          Finset.sum_congr rfl fun u hu ↦ by rw [heval ⟨u, hu⟩]
      _ = ∑ w ∈ S.image (koopmanOp G ν g), ‖w x‖ ^ 2 := hsum_img.symm
      _ = Φ x := by rw [hperm]
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp (tendsto_mul_indicator_levelSet v hΦ_meas
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) η hη
  let B : Set Y := {x : Y | Φ x ≤ (R : ℝ)}
  have hB_meas : MeasurableSet B := hΦ_meas measurableSet_Iic
  let cut : Lp ℂ 2 ν → Lp ℂ 2 ν := fun u ↦ (mul_indicator_norm_le hB_meas u).choose
  refine ⟨cut v, (R : ℝ) + 1, by positivity, ?_, ?_, ?_⟩
  · have hv_mem : v ∈ S := hv.mem_toFinset.mpr ⟨1, koopmanOp_one G ν v⟩
    filter_upwards [(mul_indicator_norm_le hB_meas v).choose_spec.1] with x hx
    change cut v x = _ at hx
    rw [hx]
    by_cases hxB : x ∈ B
    · simp only [hxB, Set.indicator_of_mem, one_mul]
      have hsq : ‖v x‖ ^ 2 ≤ ((R : ℝ) + 1) ^ 2 := by
        have h1 : ‖v x‖ ^ 2 ≤ (R : ℝ) :=
          (Finset.single_le_sum (f := fun u : Lp ℂ 2 ν ↦ ‖u x‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) hv_mem).trans hxB
        nlinarith [Nat.cast_nonneg (α := ℝ) R]
      nlinarith [norm_nonneg (v x), Nat.cast_nonneg (α := ℝ) R]
    · simp only [hxB, Set.indicator_of_notMem, not_false_eq_true, zero_mul, norm_zero]
      positivity
  · refine (S.finite_toSet.image cut).subset ?_
    rintro _ ⟨g, rfl⟩
    have hcomm : koopmanOp G ν g (cut v) = cut (koopmanOp G ν g v) := by
      refine Lp.ext_iff.mpr ?_
      filter_upwards [(mul_indicator_norm_le hB_meas (koopmanOp G ν g v)).choose_spec.1,
        Lp.coeFn_compMeasurePreserving (α := Y) (cut v) (measurePreserving_smul g⁻¹ ν),
        (measurePreserving_smul g⁻¹ ν).quasiMeasurePreserving.ae
          (mul_indicator_norm_le hB_meas v).choose_spec.1,
        Lp.coeFn_compMeasurePreserving (α := Y) v (measurePreserving_smul g⁻¹ ν),
        hΦ_inv g] with x h1 h2 h3 h4 h5
      have h2' : (koopmanOp G ν g (cut v)) x = (cut v) (g⁻¹ • x) := h2
      have h4' : (koopmanOp G ν g v) x = v (g⁻¹ • x) := h4
      rw [h1, h2', h3, ← h4']
      have hmem_iff : g⁻¹ • x ∈ B ↔ x ∈ B := by simp only [B, Set.mem_ofPred_eq, h5]
      by_cases hxB : x ∈ B
      · have hgx : g⁻¹ • x ∈ B := hmem_iff.mpr hxB
        simp [hxB, hgx]
      · have hgx : g⁻¹ • x ∉ B := fun h ↦ hxB (hmem_iff.mp h)
        simp [hxB, hgx]
    dsimp only
    rw [hcomm]
    exact ⟨koopmanOp G ν g v, hv.mem_toFinset.mpr ⟨g, rfl⟩, rfl⟩
  · have hd := hR R le_rfl
    have hcut_v : (mul_indicator_norm_le (hΦ_meas measurableSet_Iic :
        MeasurableSet {x : Y | Φ x ≤ (R : ℝ)}) v).choose = cut v := rfl
    rw [hcut_v, dist_eq_norm, norm_sub_rev] at hd
    exact hd

private lemma indicator_inter_mem_rationalKronecker {G Y : Type*} [Group G] [MeasurableSpace Y]
    [MulAction G Y] [MeasurableConstSMul G Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G Y ν] {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAK : indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℂ) ∈ rationalKroneckerSubspace G ν)
    (hBK : indicatorConstLp 2 hB (measure_ne_top ν B) (1 : ℂ) ∈ rationalKroneckerSubspace G ν) :
    indicatorConstLp 2 (hA.inter hB) (measure_ne_top ν (A ∩ B)) (1 : ℂ) ∈
      rationalKroneckerSubspace G ν := by
  classical
  let fA := indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℂ)
  let fB := indicatorConstLp 2 hB (measure_ne_top ν B) (1 : ℂ)
  let fAB := indicatorConstLp 2 (hA.inter hB) (measure_ne_top ν (A ∩ B)) (1 : ℂ)
  have hdense : ∀ {f : Lp ℂ 2 ν}, f ∈ rationalKroneckerSubspace G ν →
      ∀ {δ : ℝ}, 0 < δ → ∃ (w : Lp ℂ 2 ν) (M : ℝ), 0 ≤ M ∧ (∀ᵐ x ∂ν, ‖w x‖ ≤ M) ∧
        (Set.range fun g : G ↦ koopmanOp G ν g w).Finite ∧ ‖f - w‖ < δ := by
    intro f hf δ hδ
    let D : Submodule ℂ (Lp ℂ 2 ν) :=
      { carrier := {w : Lp ℂ 2 ν | ∃ M : ℝ, 0 ≤ M ∧ (∀ᵐ x ∂ν, ‖w x‖ ≤ M) ∧
          (Set.range fun g : G ↦ koopmanOp G ν g w).Finite}
        zero_mem' := ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp,
          (Set.finite_singleton 0).subset (by rintro _ ⟨_, rfl⟩; simp)⟩
        add_mem' := by
          rintro w₁ w₂ ⟨M₁, hM₁, hb₁, ho₁⟩ ⟨M₂, hM₂, hb₂, ho₂⟩
          refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, ?_, ?_⟩
          · filter_upwards [Lp.coeFn_add w₁ w₂, hb₁, hb₂] with x hadd h1 h2
            rw [hadd, Pi.add_apply]
            exact (norm_add_le _ _).trans (add_le_add h1 h2)
          · refine ((ho₁.prod ho₂).image fun p : Lp ℂ 2 ν × Lp ℂ 2 ν ↦ p.1 + p.2).subset ?_
            rintro _ ⟨g, rfl⟩
            exact ⟨(koopmanOp G ν g w₁, koopmanOp G ν g w₂), ⟨⟨g, rfl⟩, ⟨g, rfl⟩⟩,
              (map_add _ _ _).symm⟩
        smul_mem' := by
          rintro c w ⟨M, hM, hb, ho⟩
          refine ⟨‖c‖ * M, mul_nonneg (norm_nonneg c) hM, ?_, ?_⟩
          · filter_upwards [Lp.coeFn_smul c w, hb] with x hsmul h1
            rw [hsmul, Pi.smul_apply, norm_smul]
            exact mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
          · refine (ho.image fun v : Lp ℂ 2 ν ↦ c • v).subset ?_
            rintro _ ⟨g, rfl⟩
            exact ⟨koopmanOp G ν g w, ⟨g, rfl⟩, (map_smul _ _ _).symm⟩ }
    have hspan_sub :
        Submodule.span ℂ {v : Lp ℂ 2 ν | (Set.range fun g : G ↦ koopmanOp G ν g v).Finite} ≤
          D.topologicalClosure := by
      refine Submodule.span_le.mpr fun v hv ↦ ?_
      rw [SetLike.mem_coe, mem_topologicalClosure_iff_metric]
      intro η hη
      obtain ⟨w, M, hM, hb, ho, hdist⟩ := exists_bdd_finOrbit_approx hv hη
      exact ⟨w, ⟨M, hM, hb, ho⟩, hdist⟩
    have hf_cl : f ∈ D.topologicalClosure :=
      Submodule.topologicalClosure_minimal _ hspan_sub D.isClosed_topologicalClosure hf
    rw [mem_topologicalClosure_iff_metric] at hf_cl
    obtain ⟨w, ⟨M, hM, hb, ho⟩, hdist⟩ := hf_cl δ hδ
    exact ⟨w, M, hM, hb, ho, hdist⟩
  have hcl : closure (rationalKroneckerSubspace G ν : Set (Lp ℂ 2 ν)) =
      rationalKroneckerSubspace G ν :=
    (Submodule.isClosed_topologicalClosure _).closure_eq
  rw [← SetLike.mem_coe, ← hcl, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v, M, hM, hv_le, hv_orb, hv_lt⟩ := hdense hBK (half_pos hε)
  have hM1 : 0 < M + 1 := by linarith
  obtain ⟨u, _, _, _, hu_orb, hu_lt⟩ :=
    hdense hAK (div_pos (half_pos hε) (mul_pos two_pos hM1))
  obtain ⟨uv, huv_ae, _⟩ := mul_bdd_norm_le u v hM hv_le
  let Sv : Finset (Lp ℂ 2 ν) := hv_orb.toFinset
  have hSv_bdd : ∀ q : Sv, ∀ᵐ x ∂ν, ‖q.1 x‖ ≤ M := by
    rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := hv_orb.mem_toFinset.mp hq
    filter_upwards [Lp.coeFn_compMeasurePreserving (α := Y) v (measurePreserving_smul g⁻¹ ν),
      (measurePreserving_smul g⁻¹ ν).quasiMeasurePreserving.ae hv_le] with x h1 h2
    have h1' : (koopmanOp G ν g v) x = v (g⁻¹ • x) := h1
    rwa [h1']
  have huv_orb : (Set.range fun g : G ↦ koopmanOp G ν g uv).Finite := by
    refine ((hu_orb.prod Sv.finite_toSet).image fun p : Lp ℂ 2 ν × Lp ℂ 2 ν ↦
      if hp : p.2 ∈ Sv then
        (mul_bdd_norm_le p.1 p.2 hM (hSv_bdd ⟨p.2, hp⟩)).choose
      else 0).subset ?_
    rintro _ ⟨g, rfl⟩
    have hgv_Sv : koopmanOp G ν g v ∈ Sv := hv_orb.mem_toFinset.mpr ⟨g, rfl⟩
    refine ⟨(koopmanOp G ν g u, koopmanOp G ν g v), ⟨⟨g, rfl⟩, hgv_Sv⟩, ?_⟩
    simp only [hgv_Sv, ↓reduceDIte]
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(mul_bdd_norm_le (koopmanOp G ν g u) (koopmanOp G ν g v) hM
        (hSv_bdd ⟨koopmanOp G ν g v, hgv_Sv⟩)).choose_spec.1,
      Lp.coeFn_compMeasurePreserving (α := Y) uv (measurePreserving_smul g⁻¹ ν),
      (measurePreserving_smul g⁻¹ ν).quasiMeasurePreserving.ae huv_ae,
      Lp.coeFn_compMeasurePreserving (α := Y) u (measurePreserving_smul g⁻¹ ν),
      Lp.coeFn_compMeasurePreserving (α := Y) v (measurePreserving_smul g⁻¹ ν)]
      with x h1 h2 h3 h4 h5
    have h2' : (koopmanOp G ν g uv) x = uv (g⁻¹ • x) := h2
    have h4' : (koopmanOp G ν g u) x = u (g⁻¹ • x) := h4
    have h5' : (koopmanOp G ν g v) x = v (g⁻¹ • x) := h5
    rw [h1, h2', h3, ← h4', ← h5']
  refine ⟨uv, Submodule.le_topologicalClosure _ (Submodule.mem_span_of_mem huv_orb), ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  obtain ⟨t1, ht1_ae, ht1_norm⟩ := mul_indicator_norm_le hA (fB - v)
  obtain ⟨t2, ht2_ae, ht2_norm⟩ := mul_bdd_norm_le (fA - u) v hM hv_le
  have hdecomp : fAB - uv = t1 + t2 := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top ν A)
        (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := measure_ne_top ν B) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (hs := hA.inter hB) (hμs := measure_ne_top ν (A ∩ B))
        (c := (1 : ℂ)),
      Lp.coeFn_sub fAB uv, Lp.coeFn_add t1 t2, Lp.coeFn_sub fB v, Lp.coeFn_sub fA u,
      ht1_ae, ht2_ae, huv_ae] with x h1A h1B h1AB hsub hadd hsubB hsubA ht1 ht2 huv
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, ht1, ht2, hsubB, Pi.sub_apply,
      hsubA, Pi.sub_apply, huv, h1AB, h1A, h1B]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB] <;> ring
  rw [norm_sub_rev]
  change ‖fAB - uv‖ < ε
  rw [hdecomp]
  have h2_lt : M * ‖fA - u‖ < ε / 2 := by
    calc M * ‖fA - u‖
        ≤ (M + 1) * ‖fA - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (M + 1) * ((ε / 2) / (2 * (M + 1))) := mul_lt_mul_of_pos_left hu_lt hM1
      _ = ε / 4 := by field_simp [hM1.ne']; norm_num
      _ < ε / 2 := by linarith
  calc ‖t1 + t2‖
      ≤ ‖t1‖ + ‖t2‖ := norm_add_le _ _
    _ ≤ ‖fB - v‖ + M * ‖fA - u‖ := add_le_add ht1_norm ht2_norm
    _ < ε / 2 + ε / 2 := add_lt_add hv_lt h2_lt
    _ = ε := add_halves ε

private lemma indicator_preimage_eq_factorPullback {G Y Z : Type*} [Group G]
    [MeasurableSpace Y] [MeasurableSpace Z] [MulAction G Y] [MulAction G Z]
    {μ : Measure Y} {ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Y → Z} (hmp : MulAction.IsModZeroFactorMap G μ ν π)
    {E : Set Z} (hE : MeasurableSet E) :
    indicatorConstLp 2 (hE.preimage hmp.1.measurable) (measure_ne_top μ (π ⁻¹' E)) (1 : ℂ) =
      factorPullbackOp hmp (indicatorConstLp 2 hE (measure_ne_top ν E) (1 : ℂ)) := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE.preimage hmp.1.measurable)
      (hμs := measure_ne_top μ (π ⁻¹' E)) (c := (1 : ℂ)),
    Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hE (measure_ne_top ν E) (1 : ℂ)) hmp.1,
    hmp.1.quasiMeasurePreserving.ae
      (indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := measure_ne_top ν E) (c := (1 : ℂ)))]
    with x h1 h2 h3
  change _ = (Lp.compMeasurePreserving π hmp.1
    (indicatorConstLp 2 hE (measure_ne_top ν E) (1 : ℂ))) x
  rw [h1, h2, Function.comp_apply, h3]
  by_cases hx : π x ∈ E <;> simp [hx]

end JoiningClosure
/-! ### 5. Characteristic Classes, Periodic Systems, and Section 5 Besicovitch Limits -/
section CharacteristicClassAndPeriodic
/-- The class `discreteSpectrumClass G` of measure-preserving `G`-systems on standard Borel
probability spaces with discrete spectrum. -/
def discreteSpectrumClass (G : Type u) [Group G] : Set (MeasurePreservingGSystem G) :=
  {S : MeasurePreservingGSystem G | HasGroupDiscreteSpectrum G S.measure}
theorem discreteSpectrumClass_def (G : Type u) [Group G] :
    discreteSpectrumClass G =
      {S : MeasurePreservingGSystem G | HasGroupDiscreteSpectrum G S.measure} := rfl
@[simp, grind =]
theorem mem_discreteSpectrumClass_iff {G : Type u} [Group G]
    {S : MeasurePreservingGSystem G} :
    S ∈ discreteSpectrumClass G ↔ HasGroupDiscreteSpectrum G S.measure := Iff.rfl
/-- The class `rationalDiscreteSpectrumClass G` of measure-preserving `G`-systems on standard
Borel probability spaces with rational discrete spectrum. -/
def rationalDiscreteSpectrumClass (G : Type u) [Group G] : Set (MeasurePreservingGSystem G) :=
  {S : MeasurePreservingGSystem G | HasGroupRationalDiscreteSpectrum G S.measure}
theorem rationalDiscreteSpectrumClass_def (G : Type u) [Group G] :
    rationalDiscreteSpectrumClass G =
      {S : MeasurePreservingGSystem G | HasGroupRationalDiscreteSpectrum G S.measure} := rfl
@[simp, grind =]
theorem mem_rationalDiscreteSpectrumClass_iff {G : Type u} [Group G]
    {S : MeasurePreservingGSystem G} :
    S ∈ rationalDiscreteSpectrumClass G ↔ HasGroupRationalDiscreteSpectrum G S.measure := Iff.rfl
/-- For any group `G`, `discreteSpectrumClass G` is a characteristic class. -/
theorem isCharacteristicClass_discreteSpectrum (G : Type u) [Group G] :
    IsCharacteristicClass G (discreteSpectrumClass G) := by
  refine ⟨fun S T hS hfac ↦ hasGroupDiscreteSpectrum_of_isModZeroFactor hfac hS,
    fun S lam hS hprob hinv hmarg ↦ ?_⟩
  let Ω := ∀ i : ℕ, (S i).Carrier
  have _ : MeasurableConstSMul G Ω :=
    ⟨fun g ↦ measurable_pi_iff.mpr fun i ↦
      (S i).measurableConstSMul.measurable_const_smul g |>.comp (measurable_pi_apply i)⟩
  refine eq_top_of_closedSubmodule_inter_closed
    (Submodule.isClosed_topologicalClosure _)
    (fun i {E} hE ↦ ?_)
    (fun hA hB hAK hBK ↦ indicator_inter_mem_kronecker hA hB hAK hBK)
  have _ : MeasurableConstSMul G (S i).Carrier := (S i).measurableConstSMul
  have hmp : MulAction.IsModZeroFactorMap G lam (S i).measure (Function.eval i) :=
    ⟨⟨measurable_pi_apply i, hmarg i⟩, fun _ ↦ Eventually.of_forall fun _ ↦ rfl⟩
  rw [indicator_preimage_eq_factorPullback hmp hE]
  have hmem_Si : indicatorConstLp 2 hE (measure_ne_top (S i).measure E) (1 : ℂ) ∈
      kroneckerSubspace G (S i).measure := by
    rw [hS i]; trivial
  have hmap_sub :
      (kroneckerSubspace G (S i).measure).map (factorPullbackOp hmp).toLinearMap ≤
        kroneckerSubspace G lam := by
    refine Submodule.map_le_iff_le_comap.mpr ?_
    have hle : Submodule.span ℂ {v : Lp ℂ 2 (S i).measure |
        ∃ V : Submodule ℂ (Lp ℂ 2 (S i).measure), FiniteDimensional ℂ V ∧
          (∀ g : G, ∀ u ∈ V, koopmanOp G (S i).measure g u ∈ V) ∧ v ∈ V} ≤
        (kroneckerSubspace G lam).comap (factorPullbackOp hmp).toLinearMap := by
      refine Submodule.span_le.mpr fun v hv ↦ ?_
      obtain ⟨V, hV_fin, hV_inv, hvV⟩ := hv
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.le_topologicalClosure _ (Submodule.mem_span_of_mem
        ⟨V.map (factorPullbackOp hmp).toLinearMap, inferInstance,
          fun g w hw ↦ ?_, Submodule.mem_map_of_mem hvV⟩)
      obtain ⟨u, huV, rfl⟩ := hw
      change koopmanOp G lam g (factorPullbackOp hmp u) ∈
        V.map (factorPullbackOp hmp).toLinearMap
      rw [← factorPullbackOp_comm_koopman hmp g u]
      exact Submodule.mem_map_of_mem (hV_inv g u huV)
    exact Submodule.topologicalClosure_minimal _ hle
      ((Submodule.isClosed_topologicalClosure _).preimage (factorPullbackOp hmp).continuous)
  exact hmap_sub (Submodule.mem_map_of_mem hmem_Si)
/-- For any group `G`, `rationalDiscreteSpectrumClass G` is a characteristic class. -/
theorem isCharacteristicClass_rationalDiscreteSpectrum (G : Type u) [Group G] :
    IsCharacteristicClass G (rationalDiscreteSpectrumClass G) := by
  refine ⟨fun S T hS hfac ↦ hasGroupRationalDiscreteSpectrum_of_isModZeroFactor hfac hS,
    fun S lam hS hprob hinv hmarg ↦ ?_⟩
  let Ω := ∀ i : ℕ, (S i).Carrier
  have _ : MeasurableConstSMul G Ω :=
    ⟨fun g ↦ measurable_pi_iff.mpr fun i ↦
      (S i).measurableConstSMul.measurable_const_smul g |>.comp (measurable_pi_apply i)⟩
  refine eq_top_of_closedSubmodule_inter_closed
    (Submodule.isClosed_topologicalClosure _)
    (fun i {E} hE ↦ ?_)
    (fun hA hB hAK hBK ↦ indicator_inter_mem_rationalKronecker hA hB hAK hBK)
  have _ : MeasurableConstSMul G (S i).Carrier := (S i).measurableConstSMul
  have hmp : MulAction.IsModZeroFactorMap G lam (S i).measure (Function.eval i) :=
    ⟨⟨measurable_pi_apply i, hmarg i⟩, fun _ ↦ Eventually.of_forall fun _ ↦ rfl⟩
  rw [indicator_preimage_eq_factorPullback hmp hE]
  have hmem_Si : indicatorConstLp 2 hE (measure_ne_top (S i).measure E) (1 : ℂ) ∈
      rationalKroneckerSubspace G (S i).measure := by
    rw [hS i]; trivial
  have hmap_sub :
      (rationalKroneckerSubspace G (S i).measure).map (factorPullbackOp hmp).toLinearMap ≤
        rationalKroneckerSubspace G lam := by
    refine Submodule.map_le_iff_le_comap.mpr ?_
    have hle : Submodule.span ℂ
        {v : Lp ℂ 2 (S i).measure | (Set.range fun g : G ↦ koopmanOp G (S i).measure g v).Finite} ≤
        (rationalKroneckerSubspace G lam).comap (factorPullbackOp hmp).toLinearMap := by
      refine Submodule.span_le.mpr fun v hv ↦ ?_
      rw [SetLike.mem_coe, Submodule.mem_comap]
      refine Submodule.le_topologicalClosure _ (Submodule.mem_span_of_mem ?_)
      have heq : (Set.range fun g : G ↦ koopmanOp G lam g (factorPullbackOp hmp v)) =
          factorPullbackOp hmp '' (Set.range fun g : G ↦ koopmanOp G (S i).measure g v) := by
        ext w
        simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
        exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg ▸ factorPullbackOp_comm_koopman hmp g v⟩,
          fun ⟨g, hg⟩ ↦ ⟨g, hg ▸ (factorPullbackOp_comm_koopman hmp g v).symm⟩⟩
      change (Set.range fun g : G ↦ koopmanOp G lam g (factorPullbackOp hmp v)).Finite
      rw [heq]
      exact hv.image (factorPullbackOp hmp)
    exact Submodule.topologicalClosure_minimal _ hle
      ((Submodule.isClosed_topologicalClosure _).preimage (factorPullbackOp hmp).continuous)
  exact hmap_sub (Submodule.mem_map_of_mem hmem_Si)
/-- Any `G`-invariant probability measure admitting a finite-index almost-everywhere stabilizer
has rational discrete spectrum. -/
theorem hasGroupRationalDiscreteSpectrum_of_finiteIndex_stabilizer
    {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] {μ : Measure X}
    [SMulInvariantMeasure G X μ] (hstab : ExistsFiniteIndexStabilizerAE G μ) :
    HasGroupRationalDiscreteSpectrum G μ := by
  obtain ⟨H, _, hH_fin, hH⟩ := hstab
  have _ : H.FiniteIndex := hH_fin
  have _ : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  rw [hasGroupRationalDiscreteSpectrum_def, eq_top_iff]
  intro f _
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  have hrange_sub : (Set.range fun g : G ↦ koopmanOp G μ g f) ⊆
      Set.range fun q : G ⧸ H ↦ koopmanOp G μ q.out f := by
    rintro _ ⟨g, rfl⟩
    let q : G ⧸ H := QuotientGroup.mk g
    refine ⟨q, ?_⟩
    have hcoset : q.out⁻¹ * g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq q)
    have hmul : g = q.out * (q.out⁻¹ * g) := (mul_inv_cancel_left q.out g).symm
    have hstab_q : koopmanOp G μ (q.out⁻¹ * g) f = f := by
      refine Lp.ext_iff.mpr ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving f
          (measurePreserving_smul (q.out⁻¹ * g)⁻¹ μ),
        hH (q.out⁻¹ * g)⁻¹ (H.inv_mem hcoset)] with x h1 h2
      have h1' : (koopmanOp G μ (q.out⁻¹ * g) f) x = f ((q.out⁻¹ * g)⁻¹ • x) := h1
      rw [h1', h2]
    change koopmanOp G μ q.out f = koopmanOp G μ g f
    rw [hmul, koopmanOp_mul, hstab_q]
  exact (Set.finite_range _).subset hrange_sub
/-- Any `G`-invariant probability measure admitting a finite-index almost-everywhere stabilizer
has discrete spectrum. -/
theorem hasGroupDiscreteSpectrum_of_finiteIndex_stabilizer
    {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] {μ : Measure X}
    [SMulInvariantMeasure G X μ] (hstab : ExistsFiniteIndexStabilizerAE G μ) :
    HasGroupDiscreteSpectrum G μ :=
  hasGroupDiscreteSpectrum_of_rational G _
    (hasGroupRationalDiscreteSpectrum_of_finiteIndex_stabilizer hstab)
/-- **Section 5 Besicovitch-limit principle**: For an infinite countable discrete amenable group
`G` with left Følner sequence `F`, if `(xSeq m)` are generic along `F` for periodic
(`ExistsFiniteIndexStabilizerAE`) `G`-invariant probability measures `μSeq m` and
`besicovitchDist F (xSeq m) x → 0`, then `x` is generic along `F` for some `G`-invariant
probability measure `μ` having zero amenable Kolmogorov–Sinai entropy and discrete spectrum (in
fact, rational discrete spectrum). -/
theorem exists_generic_zeroEntropy_discreteSpectrum_of_tendsto_periodic
    {G : Type*} [Group G] [Infinite G] [DecidableEq G]
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {xSeq : ℕ → X} {μSeq : ℕ → ProbabilityMeasure X} {x : X}
    (hinv : ∀ m : ℕ, SMulInvariantMeasure G X (μSeq m : Measure X))
    (hper : ∀ m : ℕ, ExistsFiniteIndexStabilizerAE G (μSeq m : Measure X))
    (hgen : ∀ m : ℕ, xSeq m ∈ Gen G X F (μSeq m))
    (hdist : Tendsto (fun m ↦ besicovitchDist F (xSeq m) x) atTop (𝓝 0)) :
    ∃ (μ : ProbabilityMeasure X) (_hμ_inv : SMulInvariantMeasure G X (μ : Measure X)),
      x ∈ Gen G X F μ ∧
      amenableKSEntropy G (μ := (μ : Measure X)) = 0 ∧
      HasGroupDiscreteSpectrum G (μ : Measure X) ∧
      HasGroupRationalDiscreteSpectrum G (μ : Measure X) := by
  let C : Set (MeasurePreservingGSystem G) :=
    zeroAmenableKSEntropyClass G ∩ rationalDiscreteSpectrumClass G
  have hC : IsCharacteristicClass G C :=
    (isCharacteristicClass_zeroAmenableKSEntropy G ⟨F, hF⟩).inter G
      (isCharacteristicClass_rationalDiscreteSpectrum G)
  have hxSeq : ∀ m : ℕ, xSeq m ∈ GenClass G X F C := by
    intro m
    have _ : SMulInvariantMeasure G X (μSeq m : Measure X) := hinv m
    refine mem_genClass_iff.mpr ⟨μSeq m, ⟨hinv m, ?_⟩, hgen m⟩
    exact ⟨amenableKSEntropy_eq_zero_of_finiteIndex_stabilizer (hper m),
      hasGroupRationalDiscreteSpectrum_of_finiteIndex_stabilizer (hper m)⟩
  obtain ⟨μ, ⟨hμ_inv, hμ_zero, hμ_rat⟩, hx_gen⟩ :=
    mem_genClass_iff.mp (mem_genClass_of_tendsto_besicovitchDist hF hC hxSeq hdist)
  exact ⟨μ, hμ_inv, hx_gen, hμ_zero,
    hasGroupDiscreteSpectrum_of_rational G _ hμ_rat, hμ_rat⟩
end CharacteristicClassAndPeriodic
end Papers.arxiv_2510_26572
