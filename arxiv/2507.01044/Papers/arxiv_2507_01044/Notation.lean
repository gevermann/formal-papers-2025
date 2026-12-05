module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.ParametricStability.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Notation, Parameter Configurations, and Global Minimizers

This module formalizes the core notation, parameterized network families, symmetric parameter
configurations, component input-output relation, and global minimizer sets from Section II of
Vivek S. Borkar and Parthe Pandit, *"Asymptotic convexity of wide and shallow neural networks"*
(`arXiv:2507.01044v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_01044.HasUniformParameterModulus`: uniform equicontinuity of the parameter
  maps `β ↦ f β x` on a parameter domain `D ⊆ ℝ^p` uniformly across inputs `x ∈ ℝ^d`.
* `Papers.arxiv_2507_01044.symmIcc`: the symmetric integer window `{-N, …, N}` of cardinality
  `2N + 1`, together with `IsFiniteParamConfigOn` and `IsParamConfigOn`.
* `Papers.arxiv_2507_01044.ioMap`: the component input-output relation `Y = f_β(X) + ξ`.
* `Papers.arxiv_2507_01044.argminOn`: abbreviation for `Optimization.argminOn`, the set
  `Argmin(F)` of global minimizers on `D`.

## Source correspondence

* Section II, Item 1 (line 91): `HasUniformParameterModulus`.
* Section II, Item 2 (lines 93–96): `symmIcc`, `IsFiniteParamConfigOn`, `IsParamConfigOn`.
* Section II, Item 3, equation `(2.1)` `\label{IOmap}` (lines 100–104): `ioMap`.
* Section II, Item 8 (line 130): `argminOn`.
-/

public section

namespace Papers.arxiv_2507_01044

open PaperLib Filter Topology Set Finset
open scoped NNReal Uniformity

variable {p d s : ℕ}

/-! ### Parameterized Network Families with Uniform Modulus of Continuity -/

/-- A parameterized family of network maps
`f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)` on a parameter
domain `D` has a modulus of continuity in the parameter `β ∈ D` uniformly bounded in the input `x`
when the family `x ↦ (β ↦ f β x)` is uniformly equicontinuous on `D`. -/
def HasUniformParameterModulus (D : Set (EuclideanSpace ℝ (Fin p)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)) : Prop :=
  UniformEquicontinuousOn (fun x β ↦ f β x) D

theorem hasUniformParameterModulus_def (D : Set (EuclideanSpace ℝ (Fin p)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)) :
    HasUniformParameterModulus D f = UniformEquicontinuousOn (fun x β ↦ f β x) D := by rfl

/-- Metric `ε`-`δ` characterization of `HasUniformParameterModulus`: for every `ε > 0` there exists
`δ > 0` independent of `x` such that `dist (f β₁ x) (f β₂ x) < ε` whenever `β₁, β₂ ∈ D` satisfy
`dist β₁ β₂ < δ`. -/
theorem hasUniformParameterModulus_iff {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)} :
    HasUniformParameterModulus D f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin d),
        ∀ β₁ ∈ D, ∀ β₂ ∈ D, dist β₁ β₂ < δ → dist (f β₁ x) (f β₂ x) < ε := by
  rw [HasUniformParameterModulus,
    (Metric.uniformity_basis_dist.inf_principal (D ×ˢ D)).uniformEquicontinuousOn_iff
      Metric.uniformity_basis_dist]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨δ, hδ, H⟩
    exact ⟨δ, hδ, fun x β₁ hβ₁ β₂ hβ₂ hdist ↦ H β₁ β₂ ⟨hdist, hβ₁, hβ₂⟩ x⟩
  · intro h ε hε
    rcases h ε hε with ⟨δ, hδ, H⟩
    exact ⟨δ, hδ, fun β₁ β₂ ⟨hdist, hβ₁, hβ₂⟩ x ↦ H x β₁ hβ₁ β₂ hβ₂ hdist⟩

/-- `HasUniformParameterModulus` implies equicontinuity of `x ↦ (β ↦ f β x)` on `D`. -/
theorem HasUniformParameterModulus.equicontinuousOn {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)}
    (hf : HasUniformParameterModulus D f) :
    EquicontinuousOn (fun x β ↦ f β x) D :=
  UniformEquicontinuousOn.equicontinuousOn hf

/-- Under `HasUniformParameterModulus`, each parameter map `β ↦ f β x` is uniformly continuous
on `D`. -/
theorem HasUniformParameterModulus.uniformContinuousOn {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)}
    (hf : HasUniformParameterModulus D f) (x : EuclideanSpace ℝ (Fin d)) :
    UniformContinuousOn (fun β ↦ f β x) D :=
  UniformEquicontinuousOn.uniformContinuousOn hf x

/-- Under `HasUniformParameterModulus`, each parameter map `β ↦ f β x` is continuous on `D`. -/
theorem HasUniformParameterModulus.continuousOn {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)}
    (hf : HasUniformParameterModulus D f) (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun β ↦ f β x) D :=
  (hf.equicontinuousOn).continuousOn x

/-- If `D` is compact and `f` satisfies `HasUniformParameterModulus D f`, then for each input `x`
the image `(fun β ↦ f β x) '' D` is compact. -/
theorem HasUniformParameterModulus.isCompact_image {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)}
    (hD : IsCompact D) (hf : HasUniformParameterModulus D f) (x : EuclideanSpace ℝ (Fin d)) :
    IsCompact ((fun β ↦ f β x) '' D) :=
  hD.image_of_continuousOn (hf.continuousOn x)

/-- If `D` is compact and `f` satisfies `HasUniformParameterModulus D f`, then for each input `x`
the parameter map `β ↦ f β x` is bounded in norm on `D`. -/
theorem HasUniformParameterModulus.exists_norm_le {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)}
    (hD : IsCompact D) (hf : HasUniformParameterModulus D f) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ M ≥ 0, ∀ β ∈ D, ‖f β x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hf.isCompact_image hD x).isBounded.exists_norm_le
  refine ⟨max M 0, le_max_right M 0, fun β hβ ↦ ?_⟩
  exact (hM (f β x) (mem_image_of_mem _ hβ)).trans (le_max_left M 0)

/-- If all parameter maps `β ↦ f β x` share a common modulus function `ω : ℝ → ℝ` on `D` with
`ω(t) → 0` as `t → 0`, then `f` satisfies `HasUniformParameterModulus D f`. -/
theorem HasUniformParameterModulus.of_modulus {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)}
    (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (hmod : ∀ x : EuclideanSpace ℝ (Fin d),
      ∀ β₁ ∈ D, ∀ β₂ ∈ D, dist (f β₁ x) (f β₂ x) ≤ ω (dist β₁ β₂)) :
    HasUniformParameterModulus D f := by
  rw [hasUniformParameterModulus_iff]
  intro ε hε
  rcases Metric.tendsto_nhds_nhds.mp hω ε hε with ⟨δ, hδ, Hδ⟩
  refine ⟨δ, hδ, fun x β₁ hβ₁ β₂ hβ₂ hdist ↦ ?_⟩
  have hlt : dist (ω (dist β₁ β₂)) 0 < ε := by
    apply Hδ
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hdist
  calc
    dist (f β₁ x) (f β₂ x) ≤ ω (dist β₁ β₂) := hmod x β₁ hβ₁ β₂ hβ₂
    _ ≤ |ω (dist β₁ β₂)| := le_abs_self _
    _ = dist (ω (dist β₁ β₂)) 0 := by simp
    _ < ε := hlt

/-- If all parameter maps `β ↦ f β x` are `K`-Lipschitz on `D` with a common constant `K`
independent of `x`, then `f` satisfies `HasUniformParameterModulus D f`. -/
theorem HasUniformParameterModulus.of_lipschitzOnWith {D : Set (EuclideanSpace ℝ (Fin p))}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s)}
    (K : ℝ≥0) (hLip : ∀ x, LipschitzOnWith K (fun β ↦ f β x) D) :
    HasUniformParameterModulus D f := by
  refine HasUniformParameterModulus.of_modulus (fun t ↦ (K : ℝ) * t) ?_ ?_
  · have hcont : Continuous (fun t : ℝ ↦ (K : ℝ) * t) := continuous_const.mul continuous_id
    simpa using hcont.tendsto 0
  · intro x β₁ hβ₁ β₂ hβ₂
    exact (hLip x).dist_le_mul β₁ hβ₁ β₂ hβ₂

/-! ### Symmetric Finite Windows and Parameter Configurations -/

/-- The symmetric integer index window `{-N, -N + 1, …, N - 1, N}` of width `2N + 1`. -/
def symmIcc (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem symmIcc_def (N : ℕ) : symmIcc N = Finset.Icc (-(N : ℤ)) (N : ℤ) := by rfl

@[simp, grind =]
theorem mem_symmIcc_iff {N : ℕ} {i : ℤ} :
    i ∈ symmIcc N ↔ -(N : ℤ) ≤ i ∧ i ≤ (N : ℤ) :=
  Finset.mem_Icc

theorem mem_symmIcc_iff_abs_le {N : ℕ} {i : ℤ} :
    i ∈ symmIcc N ↔ |i| ≤ (N : ℤ) := by
  rw [mem_symmIcc_iff, abs_le]

theorem mem_symmIcc_iff_natAbs_le {N : ℕ} {i : ℤ} :
    i ∈ symmIcc N ↔ i.natAbs ≤ N := by
  rw [mem_symmIcc_iff]
  omega

@[simp]
theorem card_symmIcc (N : ℕ) : (symmIcc N).card = 2 * N + 1 := by
  rw [symmIcc, Int.card_Icc]
  omega

theorem zero_mem_symmIcc (N : ℕ) : (0 : ℤ) ∈ symmIcc N := by
  rw [mem_symmIcc_iff]
  omega

theorem symmIcc_nonempty (N : ℕ) : (symmIcc N).Nonempty :=
  ⟨0, zero_mem_symmIcc N⟩

@[simp]
theorem symmIcc_zero : symmIcc 0 = {0} := by
  rw [symmIcc, Nat.cast_zero, neg_zero, Finset.Icc_self]

theorem neg_mem_symmIcc_iff {N : ℕ} {i : ℤ} :
    -i ∈ symmIcc N ↔ i ∈ symmIcc N := by
  simp only [mem_symmIcc_iff]
  omega

theorem symmIcc_mono {M N : ℕ} (h : M ≤ N) : symmIcc M ⊆ symmIcc N := by
  intro i hi
  rw [mem_symmIcc_iff] at hi ⊢
  omega

theorem symmIcc_succ (N : ℕ) :
    symmIcc (N + 1) = insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (symmIcc N)) := by
  ext i
  simp only [Finset.mem_insert, mem_symmIcc_iff, Nat.cast_add, Nat.cast_one]
  omega

/-- A two-sided infinite parameter configuration `B_∞ = (β_i)_{i ∈ ℤ}` taking values in `D`. -/
def IsParamConfigOn (D : Set (EuclideanSpace ℝ (Fin p)))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ i : ℤ, B i ∈ D

theorem isParamConfigOn_def (D : Set (EuclideanSpace ℝ (Fin p)))
    (B : ℤ → EuclideanSpace ℝ (Fin p)) :
    IsParamConfigOn D B = ∀ i : ℤ, B i ∈ D := by rfl

@[simp, grind =]
theorem isParamConfigOn_iff {D : Set (EuclideanSpace ℝ (Fin p))}
    {B : ℤ → EuclideanSpace ℝ (Fin p)} :
    IsParamConfigOn D B ↔ ∀ i : ℤ, B i ∈ D := by rfl

/-- A finite parameter configuration `B_N = (β_i)_{-N ≤ i ≤ N}` taking values in `D` on the
window `symmIcc N`. -/
def IsFiniteParamConfigOn (D : Set (EuclideanSpace ℝ (Fin p))) (N : ℕ)
    (B : ℤ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ i ∈ symmIcc N, B i ∈ D

theorem isFiniteParamConfigOn_def (D : Set (EuclideanSpace ℝ (Fin p))) (N : ℕ)
    (B : ℤ → EuclideanSpace ℝ (Fin p)) :
    IsFiniteParamConfigOn D N B = ∀ i ∈ symmIcc N, B i ∈ D := by rfl

@[simp, grind =]
theorem isFiniteParamConfigOn_iff {D : Set (EuclideanSpace ℝ (Fin p))} {N : ℕ}
    {B : ℤ → EuclideanSpace ℝ (Fin p)} :
    IsFiniteParamConfigOn D N B ↔ ∀ i ∈ symmIcc N, B i ∈ D := by rfl

theorem IsParamConfigOn.isFiniteParamConfigOn {D : Set (EuclideanSpace ℝ (Fin p))}
    {B : ℤ → EuclideanSpace ℝ (Fin p)} (hB : IsParamConfigOn D B) (N : ℕ) :
    IsFiniteParamConfigOn D N B :=
  fun i _ ↦ hB i

theorem IsFiniteParamConfigOn.mono {D : Set (EuclideanSpace ℝ (Fin p))} {M N : ℕ}
    {B : ℤ → EuclideanSpace ℝ (Fin p)} (hB : IsFiniteParamConfigOn D N B) (hMN : M ≤ N) :
    IsFiniteParamConfigOn D M B :=
  fun i hi ↦ hB i (symmIcc_mono hMN hi)

/-! ### Component Input-Output Map -/

/-- The input-output map `Y_n^i = f_{β_i}(X) + ξ_n^i` of the `i`-th component neural network with
parameter `β`, common input `x`, and additive noise `ξ`. -/
def ioMap (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (β : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ (Fin s) :=
  f β x + ξ

theorem ioMap_def
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (β : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin s)) :
    ioMap f β x ξ = f β x + ξ := by rfl

@[simp, grind =]
theorem ioMap_apply
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (β : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin s)) (j : Fin s) :
    ioMap f β x ξ j = f β x j + ξ j := by rfl

@[simp]
theorem ioMap_zero_noise
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (β : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    ioMap f β x 0 = f β x :=
  add_zero _

@[simp]
theorem ioMap_sub_f
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin s))
    (β : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin s)) :
    ioMap f β x ξ - f β x = ξ :=
  add_sub_cancel_left _ _

/-! ### Global Minimizer Set `Argmin` -/

/-- The set `Argmin(F)` of global minimizers of a real-valued function `F` on a domain `D`,
identified with the canonical `Optimization.argminOn D F`. -/
abbrev argminOn {α : Type*} (D : Set α) (F : α → ℝ) : Set α :=
  Optimization.argminOn D F

theorem argminOn_def {α : Type*} (D : Set α) (F : α → ℝ) :
    argminOn D F = {x ∈ D | ∀ y ∈ D, F x ≤ F y} := by
  ext x
  exact Optimization.mem_argminOn_iff

theorem mem_argminOn_iff {α : Type*} {D : Set α} {F : α → ℝ} {x : α} :
    x ∈ argminOn D F ↔ x ∈ D ∧ ∀ y ∈ D, F x ≤ F y :=
  Optimization.mem_argminOn_iff

theorem mem_argminOn_iff_isMinOn {α : Type*} {D : Set α} {F : α → ℝ} {x : α} :
    x ∈ argminOn D F ↔ x ∈ D ∧ IsMinOn F D x := by
  dsimp only [argminOn]
  rw [Optimization.argminOn_def]
  rfl

theorem argminOn_subset {α : Type*} (D : Set α) (F : α → ℝ) :
    argminOn D F ⊆ D :=
  Optimization.argminOn_subset D F

theorem argminOn_eq_of_mem {α : Type*} {D : Set α} {F : α → ℝ} {x y : α}
    (hx : x ∈ argminOn D F) (hy : y ∈ argminOn D F) :
    F x = F y :=
  le_antisymm ((mem_argminOn_iff.mp hx).2 y (mem_argminOn_iff.mp hy).1)
    ((mem_argminOn_iff.mp hy).2 x (mem_argminOn_iff.mp hx).1)

/-- Weierstrass extreme value theorem for `argminOn`: a continuous real-valued function on a
nonempty compact set `D` has a nonempty set of global minimizers. -/
theorem nonempty_argminOn_of_isCompact {α : Type*} [TopologicalSpace α] {D : Set α}
    (hD : IsCompact D) (hne : D.Nonempty) {F : α → ℝ} (hF : ContinuousOn F D) :
    (argminOn D F).Nonempty := by
  let ⟨x, hxD, hx⟩ := hD.exists_isMinOn hne hF
  exact ⟨x, mem_argminOn_iff_isMinOn.mpr ⟨hxD, hx⟩⟩

/-- If `D` is closed and `F` is continuous on `D`, then `argminOn D F` is closed. -/
theorem isClosed_argminOn {α : Type*} [TopologicalSpace α] {D : Set α}
    (hD : IsClosed D) {F : α → ℝ} (hF : ContinuousOn F D) :
    IsClosed (argminOn D F) := by
  have hEq : argminOn D F = D ∩ ⋂ y ∈ D, {x ∈ D | F x ≤ F y} := by
    ext x
    simp only [mem_argminOn_iff, mem_ofPred, mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨hx, H⟩ ↦ ⟨hx, fun y hy ↦ ⟨hx, H y hy⟩⟩,
      fun ⟨hx, H⟩ ↦ ⟨hx, fun y hy ↦ (H y hy).2⟩⟩
  rw [hEq]
  refine hD.inter (isClosed_biInter fun y _ ↦ ?_)
  exact hF.preimage_isClosed_of_isClosed hD isClosed_Iic

/-- If `D` is compact and `F` is continuous on `D`, then `argminOn D F` is compact. -/
theorem isCompact_argminOn {α : Type*} [TopologicalSpace α] {D : Set α}
    (hD : IsCompact D) {F : α → ℝ} (hF : ContinuousOn F D) :
    IsCompact (argminOn D F) := by
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · rw [Set.eq_empty_of_subset_empty (argminOn_subset _ _)]
    exact isCompact_empty
  · obtain ⟨x₀, hx₀D, hmin⟩ := hD.exists_isMinOn hD_ne hF
    have : CompactSpace D := isCompact_iff_compactSpace.mp hD
    have heq : argminOn D F = Subtype.val '' {u : D | F u.1 ≤ F x₀} := by
      ext x
      simp only [mem_argminOn_iff, mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_left,
        exists_prop, exists_eq_right_right]
      exact ⟨fun ⟨hx, hall⟩ ↦ ⟨hall x₀ hx₀D, hx⟩,
        fun ⟨hle, hx⟩ ↦ ⟨hx, fun y hy ↦ hle.trans (hmin hy)⟩⟩
    rw [heq]
    exact (isClosed_le (continuousOn_iff_continuous_domRestrict.mp hF)
      continuous_const).isCompact.image continuous_subtype_val

/-- The set `argminOn D f` of global minimizers of a convex function `f` on `D` is convex. -/
theorem convex_argminOn_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {f : E → ℝ} (hf : ConvexOn ℝ D f) :
    Convex ℝ (argminOn D f) := by
  intro x₁ hx₁' x₂ hx₂' a b ha hb hab
  rcases mem_argminOn_iff.mp hx₁' with ⟨hx₁D, hx₁⟩
  rcases mem_argminOn_iff.mp hx₂' with ⟨hx₂D, hx₂⟩
  refine mem_argminOn_iff.mpr ⟨hf.1 hx₁D hx₂D ha hb hab, fun y hyD ↦ ?_⟩
  calc
    f (a • x₁ + b • x₂) ≤ a * f x₁ + b * f x₂ := hf.2 hx₁D hx₂D ha hb hab
    _ ≤ a * f y + b * f y :=
      add_le_add (mul_le_mul_of_nonneg_left (hx₁ y hyD) ha)
        (mul_le_mul_of_nonneg_left (hx₂ y hyD) hb)
    _ = (a + b) * f y := by ring
    _ = f y := by rw [hab, one_mul]

end Papers.arxiv_2507_01044
