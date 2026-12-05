module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Continuous Donoho-Elad
   Spark Uncertainty Principle", arXiv:2509.00001, https://arxiv.org/abs/2509.00001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Continuous Spark, Continuous Uncertainty Principle, and Continuous `ℓ⁰`-Recovery

Formalization of Section 2 (`Continuous Spark`) of K. Mahesh Krishna,
*Continuous Donoho-Elad Spark Uncertainty Principle* (`arXiv:2509.00001`, `CONTINUOUS_SPARK.tex`):

* `Papers.arxiv_2509_00001.measurableFunctions`: the `𝕜`-submodule
  $\mathcal{M}(\Omega, \mu) = \{f : \Omega \to \mathbb{K} \text{ is measurable}\}$ over any
  `RCLike 𝕜` scalar field (`ℝ` or `ℂ`).
* `Papers.arxiv_2509_00001.continuousSpark`: the extended-nonnegative-real continuous spark
  $\mathrm{Spark}(A) = \inf\{\mu(\mathrm{supp}(f)) : f \in \ker(A),\ f \neq 0\}$ of a `𝕜`-linear
  map $A : \mathcal{W} \to \mathcal{V}$ from a subspace $\mathcal{W} \le \mathcal{M}(\Omega, \mu)$.
* `Papers.arxiv_2509_00001.continuousSpark_le_measure_support_add`: Continuous Donoho--Elad
  Spark Uncertainty Principle (Theorem 2.1).
* `Papers.arxiv_2509_00001.IsUniqueMeasureL0Solution`: unique solution predicate for the
  continuous `ℓ⁰`-minimization problem (Problem 2.2).
* `Papers.arxiv_2509_00001.eq_of_apply_eq_of_measure_support_le`,
  `Papers.arxiv_2509_00001.exists_atmost_one_measure_support_le_nnreal`,
  `Papers.arxiv_2509_00001.isUniqueMeasureL0Solution_of_measure_support_lt_half`:
  Continuous Donoho--Elad Spark Sparsity Theorem (Theorem 2.3, parts (i) and (ii)).

## Main declarations

* `Papers.arxiv_2509_00001.measurableFunctions`,
  `Papers.arxiv_2509_00001.measurableFunctions_def`,
  `Papers.arxiv_2509_00001.mem_measurableFunctions_iff`,
  `Papers.arxiv_2509_00001.mem_measurableFunctions_iff_measurable`,
  `Papers.arxiv_2509_00001.measurableSet_support_of_mem`
* `Papers.arxiv_2509_00001.continuousSpark`,
  `Papers.arxiv_2509_00001.continuousSpark_def`,
  `Papers.arxiv_2509_00001.le_continuousSpark_iff`,
  `Papers.arxiv_2509_00001.continuousSpark_le_of_apply_eq_zero`,
  `Papers.arxiv_2509_00001.continuousSpark_eq_top_of_injective`,
  `Papers.arxiv_2509_00001.continuousSpark_eq_top_iff`,
  `Papers.arxiv_2509_00001.continuousSpark_le_measure_support_add`
* `Papers.arxiv_2509_00001.IsUniqueMeasureL0Solution`,
  `Papers.arxiv_2509_00001.isUniqueMeasureL0Solution_def`,
  `Papers.arxiv_2509_00001.isUniqueMeasureL0Solution_iff`,
  `Papers.arxiv_2509_00001.IsUniqueMeasureL0Solution.apply_eq`,
  `Papers.arxiv_2509_00001.IsUniqueMeasureL0Solution.lt_of_ne`,
  `Papers.arxiv_2509_00001.isUniqueMeasureL0Solution_zero`,
  `Papers.arxiv_2509_00001.IsUniqueMeasureL0Solution.smul`
* `Papers.arxiv_2509_00001.eq_of_apply_eq_of_measure_support_le`,
  `Papers.arxiv_2509_00001.exists_atmost_one_measure_support_le_nnreal`,
  `Papers.arxiv_2509_00001.exists_atmost_one_measure_support_le`,
  `Papers.arxiv_2509_00001.isUniqueMeasureL0Solution_of_measure_support_lt_half`

## Source correspondence

Corresponds to `CONTINUOUS_SPARK.tex` (Section 2, lines 182–259):
* Eq. at lines 184–186: `measurableFunctions`.
* Eq. at lines 188–190: `continuousSpark`.
* Theorem 2.1 (lines 192–204, Continuous Donoho--Elad Spark Uncertainty Principle):
  `continuousSpark_le_measure_support_add`.
* Problem 2.2 (lines 206–211): `IsUniqueMeasureL0Solution`.
* Theorem 2.3 (lines 213–259, Continuous Donoho--Elad Spark Sparsity Theorem):
  part (i) via `exists_atmost_one_measure_support_le_nnreal`
  (`eq_of_apply_eq_of_measure_support_le`, `exists_atmost_one_measure_support_le`) and part (ii)
  via `isUniqueMeasureL0Solution_of_measure_support_lt_half`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_00001

/-! ### Measurable Function Space `M(Ω, μ)` -/

section MeasurableFunctions

private lemma rclike_secondCountable (𝕜 : Type*) [RCLike 𝕜] : SecondCountableTopology 𝕜 := by
  let f : 𝕜 → ℝ × ℝ := fun x ↦ (RCLike.re x, RCLike.im x)
  let g : ℝ × ℝ → 𝕜 := fun p ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I
  have hf : Continuous f := RCLike.continuous_re.prodMk RCLike.continuous_im
  have hg : Continuous g := by fun_prop
  have hcomp : Topology.IsInducing (g ∘ f) := by
    have heq : g ∘ f = id := funext fun x ↦ RCLike.re_add_im x
    rw [heq]
    exact Topology.IsInducing.id
  exact (hcomp.of_comp hf hg).secondCountableTopology

variable (Ω 𝕜 : Type*) [MeasurableSpace Ω] [RCLike 𝕜]

/-- The `𝕜`-submodule `M(Ω, μ)` of Borel-measurable functions `Ω → 𝕜`. Using `borel 𝕜` avoids
requiring extra `[MeasurableSpace 𝕜] [BorelSpace 𝕜]` typeclasses on polymorphic `RCLike 𝕜`
statements while coinciding with any standard `[BorelSpace 𝕜]` instance via
`mem_measurableFunctions_iff_measurable`. -/
@[expose]
def measurableFunctions : Submodule 𝕜 (Ω → 𝕜) where
  carrier := {f : Ω → 𝕜 | @Measurable Ω 𝕜 _ (borel 𝕜) f}
  add_mem' {f g} hf hg := by
    let _ : MeasurableSpace 𝕜 := borel 𝕜
    have _ : BorelSpace 𝕜 := ⟨rfl⟩
    have _ : SecondCountableTopology 𝕜 := rclike_secondCountable 𝕜
    exact hf.add hg
  zero_mem' := by
    let _ : MeasurableSpace 𝕜 := borel 𝕜
    exact measurable_const
  smul_mem' c {f} hf := by
    let _ : MeasurableSpace 𝕜 := borel 𝕜
    have _ : BorelSpace 𝕜 := ⟨rfl⟩
    have _ : SecondCountableTopology 𝕜 := rclike_secondCountable 𝕜
    exact hf.const_smul c

variable {Ω 𝕜}

/-- Definitional equation for `measurableFunctions`. -/
theorem measurableFunctions_def :
    (measurableFunctions Ω 𝕜 : Set (Ω → 𝕜)) = {f : Ω → 𝕜 | @Measurable Ω 𝕜 _ (borel 𝕜) f} := rfl

/-- Membership characterization of `measurableFunctions`. -/
@[simp, grind =]
theorem mem_measurableFunctions_iff {f : Ω → 𝕜} :
    f ∈ measurableFunctions Ω 𝕜 ↔ @Measurable Ω 𝕜 _ (borel 𝕜) f := Iff.rfl

/-- Compatibility of `measurableFunctions` membership with any Borel measurable structure on `𝕜`.
-/
theorem mem_measurableFunctions_iff_measurable [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {f : Ω → 𝕜} :
    f ∈ measurableFunctions Ω 𝕜 ↔ Measurable f := by
  rw [mem_measurableFunctions_iff, BorelSpace.measurable_eq (α := 𝕜)]

/-- Every function in `measurableFunctions Ω 𝕜` has measurable support. -/
theorem measurableSet_support_of_mem {f : Ω → 𝕜} (hf : f ∈ measurableFunctions Ω 𝕜) :
    MeasurableSet (Function.support f) := by
  let _ : MeasurableSpace 𝕜 := borel 𝕜
  have _ : BorelSpace 𝕜 := ⟨rfl⟩
  exact hf (isOpen_ne (x := (0 : 𝕜))).measurableSet

end MeasurableFunctions

/-! ### Continuous Spark, Uncertainty Principle, and Continuous `ℓ⁰`-Sparsity Theorem -/

section ContinuousSpark

variable {Ω 𝕜 V : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
  {W : Submodule 𝕜 ↥(measurableFunctions Ω 𝕜)}

/-- Every element `f` of a subspace `W ≤ measurableFunctions Ω 𝕜` has measurable support. -/
theorem measurableSet_support_of_mem_subspace (f : W) :
    MeasurableSet (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) :=
  measurableSet_support_of_mem (f : ↥(measurableFunctions Ω 𝕜)).2

/-- The continuous spark `Spark(A)` of a `𝕜`-linear map `A : W →ₗ[𝕜] V` from a subspace
`W ≤ measurableFunctions Ω 𝕜` with respect to a measure `μ : Measure Ω`: the infimum in `ℝ≥0∞` of
`μ (Function.support f)` over nonzero `f ∈ ker A` (`⊤` when `A` is injective). -/
@[expose]
def continuousSpark (μ : Measure Ω) (A : W →ₗ[𝕜] V) : ℝ≥0∞ :=
  ⨅ (f : W) (_ : f ≠ 0) (_ : A f = 0),
    μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜))

/-- Definitional equation for `continuousSpark`. -/
theorem continuousSpark_def (μ : Measure Ω) (A : W →ₗ[𝕜] V) :
    continuousSpark μ A =
      ⨅ (f : W) (_ : f ≠ 0) (_ : A f = 0),
        μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) := rfl

/-- Lower bound characterization of `continuousSpark μ A`. -/
theorem le_continuousSpark_iff {μ : Measure Ω} {A : W →ₗ[𝕜] V} {r : ℝ≥0∞} :
    r ≤ continuousSpark μ A ↔
      ∀ f : W, f ≠ 0 → A f = 0 →
        r ≤ μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) := by
  simp [continuousSpark_def]

/-- Every nonzero kernel vector yields an upper bound on `continuousSpark μ A`. -/
theorem continuousSpark_le_of_apply_eq_zero {μ : Measure Ω} {A : W →ₗ[𝕜] V} {f : W}
    (hf : f ≠ 0) (hAf : A f = 0) :
    continuousSpark μ A ≤ μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) :=
  le_continuousSpark_iff.mp le_rfl f hf hAf

/-- `continuousSpark μ A = ⊤` whenever `A` is injective (`ker A = ⊥`). -/
theorem continuousSpark_eq_top_of_injective {μ : Measure Ω} {A : W →ₗ[𝕜] V}
    (hA : Function.Injective A) : continuousSpark μ A = ⊤ := by
  rw [← top_le_iff, le_continuousSpark_iff]
  intro f hf hAf
  exact absurd (hA (hAf.trans (map_zero A).symm)) hf

/-- When every nonzero `f ∈ W` has finite support measure, `continuousSpark μ A = ⊤` if and only
if `A` is injective. -/
theorem continuousSpark_eq_top_iff {μ : Measure Ω} {A : W →ₗ[𝕜] V}
    (hfin : ∀ f : W, f ≠ 0 →
      μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) ≠ ⊤) :
    continuousSpark μ A = ⊤ ↔ Function.Injective A := by
  refine ⟨fun htop ↦ ?_, continuousSpark_eq_top_of_injective⟩
  rw [injective_iff_map_eq_zero]
  intro f hAf
  by_contra hf
  have hle := continuousSpark_le_of_apply_eq_zero (μ := μ) hf hAf
  rw [htop, top_le_iff] at hle
  exact hfin f hf hle

/-- **Continuous Donoho--Elad Spark Uncertainty Principle**: for any linear map `A : W →ₗ[𝕜] V`
and distinct `f, g ∈ W` with `A f = A g`,
`continuousSpark μ A ≤ μ (Function.support f) + μ (Function.support g)`. -/
theorem continuousSpark_le_measure_support_add (μ : Measure Ω) (A : W →ₗ[𝕜] V) {f g : W}
    (hne : f ≠ g) (hfg : A f = A g) :
    continuousSpark μ A ≤
      μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) +
        μ (Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) := by
  have hdiff_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_ker : A (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  have hsupp_sub :
      Function.support (((f - g : W) : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜) ⊆
        Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜) ∪
          Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜) :=
    Function.support_sub ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)
      ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)
  calc continuousSpark μ A
      ≤ μ (Function.support (((f - g : W) : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) :=
        continuousSpark_le_of_apply_eq_zero hdiff_ne hdiff_ker
    _ ≤ μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜) ∪
          Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) :=
        measure_mono hsupp_sub
    _ ≤ μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) +
          μ (Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) :=
        measure_union_le _ _

/-- Continuous `ℓ⁰`-minimization uniqueness predicate: `f ∈ W` is the unique solution to the
continuous `ℓ⁰`-minimization problem for `A g = v` if `A f = v` and every distinct `g ∈ W` with
`A g = v` satisfies `μ (Function.support f) < μ (Function.support g)` in `ℝ≥0∞`. -/
@[expose]
def IsUniqueMeasureL0Solution (μ : Measure Ω) (A : W →ₗ[𝕜] V) (v : V) (f : W) : Prop :=
  A f = v ∧ ∀ g : W, A g = v → g ≠ f →
    μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) <
      μ (Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜))

/-- Definitional equation for `IsUniqueMeasureL0Solution`. -/
theorem isUniqueMeasureL0Solution_def (μ : Measure Ω) (A : W →ₗ[𝕜] V) (v : V) (f : W) :
    IsUniqueMeasureL0Solution μ A v f =
      (A f = v ∧ ∀ g : W, A g = v → g ≠ f →
        μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) <
          μ (Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜))) := rfl

/-- Characterization of `IsUniqueMeasureL0Solution`. -/
@[simp, grind =]
theorem isUniqueMeasureL0Solution_iff {μ : Measure Ω} {A : W →ₗ[𝕜] V} {v : V} {f : W} :
    IsUniqueMeasureL0Solution μ A v f ↔
      A f = v ∧ ∀ g : W, A g = v → g ≠ f →
        μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) <
          μ (Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) := Iff.rfl

/-- A unique continuous `ℓ⁰`-solution satisfies `A f = v`. -/
theorem IsUniqueMeasureL0Solution.apply_eq {μ : Measure Ω} {A : W →ₗ[𝕜] V} {v : V} {f : W}
    (h : IsUniqueMeasureL0Solution μ A v f) : A f = v := h.1

/-- Any distinct feasible `g` has strictly larger support measure than a unique continuous
`ℓ⁰`-solution `f`. -/
theorem IsUniqueMeasureL0Solution.lt_of_ne {μ : Measure Ω} {A : W →ₗ[𝕜] V} {v : V} {f g : W}
    (h : IsUniqueMeasureL0Solution μ A v f) (hg : A g = v) (hne : g ≠ f) :
    μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) <
      μ (Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) :=
  h.2 g hg hne

/-- `0` is the unique continuous `ℓ⁰`-solution to `A g = 0` whenever every nonzero function
in `ker A` has strictly positive support measure. -/
theorem isUniqueMeasureL0Solution_zero (μ : Measure Ω) (A : W →ₗ[𝕜] V)
    (hpos : ∀ g : W, A g = 0 → g ≠ 0 →
      0 < μ (Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜))) :
    IsUniqueMeasureL0Solution μ A 0 (0 : W) := by
  refine ⟨map_zero A, fun g hg hne ↦ ?_⟩
  simpa using hpos g hg hne

/-- Nonzero scalar multiplication preserves unique continuous `ℓ⁰`-solutions. -/
theorem IsUniqueMeasureL0Solution.smul {μ : Measure Ω} {A : W →ₗ[𝕜] V} {v : V} {f : W}
    (h : IsUniqueMeasureL0Solution μ A v f) {c : 𝕜} (hc : c ≠ 0) :
    IsUniqueMeasureL0Solution μ A (c • v) (c • f) := by
  refine ⟨by rw [map_smul, h.1], fun g hg hne ↦ ?_⟩
  have hinv : A (c⁻¹ • g) = v := by rw [map_smul, hg, inv_smul_smul₀ hc]
  have hne' : c⁻¹ • g ≠ f := fun heq ↦ hne (by rw [← heq, smul_inv_smul₀ hc])
  have hlt := h.lt_of_ne hinv hne'
  have hsupp (k : 𝕜) (hk : k ≠ 0) (u : W) :
      Function.support (((k • u : W) : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜) =
        Function.support ((u : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜) := by
    ext x
    simp [Function.mem_support, hk]
  rw [hsupp c hc f]
  rwa [hsupp c⁻¹ (inv_ne_zero hc) g] at hlt

/-- **Continuous Donoho--Elad Spark Sparsity Theorem (uniqueness bound, `ℝ≥0∞` form)**: if
`r ∈ ℝ≥0∞` satisfies `2 * r < continuousSpark μ A` and `g, h ∈ W` satisfy `A g = A h` with
`μ (supp g) ≤ r` and `μ (supp h) ≤ r`, then `g = h`. -/
theorem eq_of_apply_eq_of_measure_support_le {μ : Measure Ω} (A : W →ₗ[𝕜] V) {r : ℝ≥0∞}
    (hspark : 2 * r < continuousSpark μ A) {g h : W} (hgh : A g = A h)
    (hg : μ (Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) ≤ r)
    (hh : μ (Function.support ((h : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) ≤ r) : g = h := by
  by_contra hne
  have h1 := continuousSpark_le_measure_support_add μ A hne hgh
  have h2 :
      μ (Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) +
        μ (Function.support ((h : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) ≤ 2 * r := by
    rw [two_mul]
    exact add_le_add hg hh
  exact not_lt_of_ge (h1.trans h2) hspark

/-- **Continuous Donoho--Elad Spark Sparsity Theorem (part i, `r ∈ [0, ∞)` form)**: for any
`r : ℝ≥0` satisfying `2 * r < continuousSpark μ A` and any `v : V`, there is at most one `f ∈ W`
satisfying `A f = v` and `μ (Function.support f) ≤ r`. -/
theorem exists_atmost_one_measure_support_le_nnreal {μ : Measure Ω} (A : W →ₗ[𝕜] V) {r : ℝ≥0}
    (hspark : 2 * (r : ℝ≥0∞) < continuousSpark μ A) (v : V) :
    ∀ g h : W,
      A g = v → μ (Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) ≤ r →
      A h = v → μ (Function.support ((h : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) ≤ r → g = h :=
  fun _ _ hgv hg hhv hh ↦
    eq_of_apply_eq_of_measure_support_le A hspark (hgv.trans hhv.symm) hg hh

/-- Real-radius `r : ℝ` formulation of `exists_atmost_one_measure_support_le_nnreal`: whenever
`2 * ENNReal.ofReal r < continuousSpark μ A`, for every `v : V` there is at most one `f ∈ W`
satisfying `A f = v` and `μ (Function.support f) ≤ ENNReal.ofReal r`. -/
theorem exists_atmost_one_measure_support_le {μ : Measure Ω} (A : W →ₗ[𝕜] V) {r : ℝ}
    (hspark : 2 * ENNReal.ofReal r < continuousSpark μ A) (v : V) :
    ∀ g h : W,
      A g = v →
        μ (Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) ≤ ENNReal.ofReal r →
      A h = v →
        μ (Function.support ((h : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) ≤ ENNReal.ofReal r →
      g = h :=
  fun _ _ hgv hg hhv hh ↦
    eq_of_apply_eq_of_measure_support_le A hspark (hgv.trans hhv.symm) hg hh

/-- **Continuous Donoho--Elad Spark Sparsity Theorem (part ii)**: if `A f = v` with
`μ (Function.support f) < continuousSpark μ A / 2`, then `f` is the unique continuous
`ℓ⁰`-solution to `A g = v`. Holds unconditionally in `ℝ≥0∞`, including when
`continuousSpark μ A = ⊤`. -/
theorem isUniqueMeasureL0Solution_of_measure_support_lt_half {μ : Measure Ω} (A : W →ₗ[𝕜] V)
    {v : V} {f : W} (hf_eq : A f = v)
    (hf_lt : μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) <
      continuousSpark μ A / 2) :
    IsUniqueMeasureL0Solution μ A v f := by
  refine ⟨hf_eq, fun g hg hne ↦ ?_⟩
  have hS : continuousSpark μ A ≤
      μ (Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) +
        μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) :=
    continuousSpark_le_measure_support_add μ A hne (hg.trans hf_eq.symm)
  have hf_ne : μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) ≠ ⊤ :=
    hf_lt.ne_top
  have h2f :
      2 * μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) <
        continuousSpark μ A := by
    calc (2 : ℝ≥0∞) * μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜))
        < 2 * (continuousSpark μ A / 2) :=
          ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hf_lt
      _ = continuousSpark μ A := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hlt :
      μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) +
        μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) <
      μ (Function.support ((g : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) +
        μ (Function.support ((f : ↥(measurableFunctions Ω 𝕜)) : Ω → 𝕜)) := by
    rw [← two_mul]
    exact h2f.trans_le hS
  exact (ENNReal.add_lt_add_iff_right hf_ne).mp hlt

end ContinuousSpark

end Papers.arxiv_2509_00001
