module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. Kozyreva, V. V. Ryzhikov, "Generic
   extensions are recurrent for aperiodic probability automorphisms", arXiv:2510.16006,
   https://arxiv.org/abs/2510.16006. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.HalmosMetric
public import PaperLib.Dynamics.Ergodic.SkewExtension.Disintegration
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Topology.Baire.Lemmas

/-!
# Core Definitions for Generic Recurrence of Skew-Product Extensions

This module defines the fundamental notions from Section 1 and Section 2 of Kozyreva and Ryzhikov
(`arXiv:2510.16006`, `kr.tex`):
1. **Baire genericity** (`IsGeneric`): containing a dense `Gδ` subset of a topological space,
   closed under countable intersections in Baire spaces.
2. **Vertical cohomology** (`IsCohomologous`, `trivialCohomologyClass`): conjugacy of skew-product
   extensions in `MeasureTheory.MeasureAlgebraAut.skewExtensions S` by elements of
   `MeasureTheory.MeasureAlgebraAut.verticalAutomorphisms μ`.
3. **Extension cocycles and recurrence classes** (`fiberAut`, `extensionCocycle`,
   `recurrenceFiberSet`, `recurrenceMeasure`, `recurrenceLevelSet`, `recurrentExtensionsOn`,
   `recurrentExtensions`): the cocycle `C(x, n, R) = T_{s^{n-1} x} * ... * T_x`, the sublevel sets
   `D(m, n, R, A) = {x ∈ A | halmosDist a (C(x, n, R)) 1 < 1 / m}` (`m ≥ 1`), and the recurrence
   classes `Rec(S, A)` and `Rec(S)`, together with canonical independence of the chosen Halmos
   dense sequence, base point realization, and Rokhlin disintegration.

## Main declarations

- `Papers.«arxiv-2510.16006».IsGeneric`: Baire genericity (`∃ G, IsGδ G ∧ Dense G ∧ G ⊆ E`).
- `Papers.«arxiv-2510.16006».IsCohomologous`,
  `Papers.«arxiv-2510.16006».trivialCohomologyClass`: vertical cohomology relation and cohomology
  class of `prodHom S 1` (`S × Id`).
- `Papers.«arxiv-2510.16006».fiberAut`,
  `Papers.«arxiv-2510.16006».extensionCocycle`: Rokhlin fiber cocycle of `R ∈ skewExtensions S`.
- `Papers.«arxiv-2510.16006».recurrenceFiberSet`,
  `Papers.«arxiv-2510.16006».recurrenceMeasure`,
  `Papers.«arxiv-2510.16006».recurrenceLevelSet`,
  `Papers.«arxiv-2510.16006».recurrentExtensionsOn`,
  `Papers.«arxiv-2510.16006».recurrentExtensions`: recurrence fiber sets `D(m, n, R, A)`, measure
  functional, open sublevel sets `U_{m,n}(A)`, and recurrent extension classes `Rec(S, A)` and
  `Rec(S)`.

## Source correspondence

`kr.tex` (`arXiv:2510.16006`):
- Section 1 (`kr.tex:88`): `IsGeneric`.
- Section 1 (`kr.tex:89-93`): `fiberAut`, `extensionCocycle`, `recurrenceFiberSet`,
  `recurrentExtensions`.
- Section 2 (`kr.tex:107-111`): `IsCohomologous`, `trivialCohomologyClass`.
- Section 3 (`kr.tex:155-156`, `kr.tex:182-187`): `recurrenceMeasure`, `recurrenceLevelSet`,
  `recurrentExtensionsOn`.

## Formalization notes

None in this module. (The continuity remark for `recurrenceMeasure` in the proof of Lemma 2 at
`kr.tex:157` is addressed in `Papers.«arxiv-2510.16006».RecurrenceGDelta`.)
-/

public section

namespace Papers.arxiv_2510_16006

open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal symmDiff Topology

/-! ### 1. Baire Genericity -/

section Genericity

variable {X : Type*} [TopologicalSpace X]

/-- A subset `E` of a topological space `X` is *generic* if it contains a dense `Gδ` subset of
`X`. -/
def IsGeneric (E : Set X) : Prop :=
  ∃ G : Set X, IsGδ G ∧ Dense G ∧ G ⊆ E

/-- Definitional unfolding of `IsGeneric`. -/
theorem isGeneric_def (E : Set X) :
    IsGeneric E = ∃ G : Set X, IsGδ G ∧ Dense G ∧ G ⊆ E := by rfl

@[simp, grind =]
theorem isGeneric_iff {E : Set X} :
    IsGeneric E ↔ ∃ G : Set X, IsGδ G ∧ Dense G ∧ G ⊆ E := by rfl

/-- Every dense `Gδ` set is generic. -/
theorem isGeneric_of_isGδ_of_dense {G : Set X} (hG : IsGδ G) (hd : Dense G) : IsGeneric G :=
  ⟨G, hG, hd, Subset.rfl⟩

/-- Genericity is upward-closed under set inclusion. -/
theorem IsGeneric.mono {E₁ E₂ : Set X} (h₁ : IsGeneric E₁) (hsub : E₁ ⊆ E₂) : IsGeneric E₂ := by
  rcases h₁ with ⟨G, hG, hd, hGE⟩
  exact ⟨G, hG, hd, hGE.trans hsub⟩

/-- Any generic subset of a topological space is dense. -/
theorem IsGeneric.dense {E : Set X} (hE : IsGeneric E) : Dense E := by
  rcases hE with ⟨G, _, hd, hGE⟩
  exact hd.mono hGE

/-- In a nonempty Baire space, every generic subset is nonempty. -/
theorem IsGeneric.nonempty [BaireSpace X] [Nonempty X] {E : Set X} (hE : IsGeneric E) :
    E.Nonempty := by
  rcases hE with ⟨G, hG, hd, hGE⟩
  have hBaire : BaireSpace G := hG.baireSpace_of_dense hd
  obtain ⟨x, hx⟩ := hd.nonempty
  exact ⟨x, hGE hx⟩

/-- In a Baire space, a countable intersection of generic subsets is generic. -/
theorem isGeneric_iInter_nat [BaireSpace X] {E : ℕ → Set X} (hE : ∀ n : ℕ, IsGeneric (E n)) :
    IsGeneric (⋂ n : ℕ, E n) := by
  choose G hG_gd hG_dense hG_sub using hE
  have hU : ∀ n : ℕ, ∃ U : ℕ → Set X, (∀ k : ℕ, IsOpen (U k)) ∧ G n = ⋂ k : ℕ, U k :=
    fun n ↦ isGδ_iff_eq_iInter_nat.mp (hG_gd n)
  choose U hU_open hU_eq using hU
  let e : ℕ ≃ ℕ × ℕ := (Denumerable.eqv (ℕ × ℕ)).symm
  let V : ℕ → Set X := fun m ↦ U (e m).1 (e m).2
  have hV_open : ∀ m : ℕ, IsOpen (V m) := fun m ↦ hU_open (e m).1 (e m).2
  have hV_dense : ∀ m : ℕ, Dense (V m) := fun m ↦
    (hG_dense (e m).1).mono (hU_eq (e m).1 ▸ iInter_subset _ _)
  have hinter_eq : (⋂ m : ℕ, V m) = ⋂ n : ℕ, G n := by
    ext x
    simp only [V, mem_iInter]
    refine ⟨fun h n ↦ ?_, fun h m ↦ ?_⟩
    · rw [hU_eq n]
      refine mem_iInter.mpr fun k ↦ ?_
      simpa using h (e.symm (n, k))
    · have hx := h (e m).1
      rw [hU_eq (e m).1] at hx
      exact mem_iInter.mp hx (e m).2
  refine ⟨⋂ m : ℕ, V m, isGδ_iff_eq_iInter_nat.mpr ⟨V, hV_open, rfl⟩,
    dense_iInter_of_isOpen_nat hV_open hV_dense, ?_⟩
  rw [hinter_eq]
  exact iInter_mono hG_sub

end Genericity

/-! ### 2. Vertical Cohomology of Skew-Product Extensions -/

section Cohomology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two automorphisms `R₁, R₂ : MeasureAlgebraAut (μ.prod μ)` are *cohomologous* over the base if
there exists a vertical automorphism `J ∈ MeasureAlgebraAut.verticalAutomorphisms μ` such that
`R₁ = J * R₂ * J⁻¹`. -/
def IsCohomologous {μ : Measure Ω} [IsFiniteMeasure μ]
    (R₁ R₂ : MeasureAlgebraAut (μ.prod μ)) : Prop :=
  ∃ J ∈ MeasureAlgebraAut.verticalAutomorphisms μ, R₁ = J * R₂ * J⁻¹

/-- Definitional unfolding of `IsCohomologous`. -/
theorem isCohomologous_def {μ : Measure Ω} [IsFiniteMeasure μ]
    (R₁ R₂ : MeasureAlgebraAut (μ.prod μ)) :
    IsCohomologous R₁ R₂ =
      ∃ J ∈ MeasureAlgebraAut.verticalAutomorphisms μ, R₁ = J * R₂ * J⁻¹ := by rfl

@[simp, grind =]
theorem isCohomologous_iff {μ : Measure Ω} [IsFiniteMeasure μ]
    {R₁ R₂ : MeasureAlgebraAut (μ.prod μ)} :
    IsCohomologous R₁ R₂ ↔
      ∃ J ∈ MeasureAlgebraAut.verticalAutomorphisms μ, R₁ = J * R₂ * J⁻¹ := Iff.rfl

/-- Equivalent formulation of cohomology via left conjugation by `J⁻¹`. -/
theorem isCohomologous_iff_inv_conj {μ : Measure Ω} [IsFiniteMeasure μ]
    {R₁ R₂ : MeasureAlgebraAut (μ.prod μ)} :
    IsCohomologous R₁ R₂ ↔
      ∃ J ∈ MeasureAlgebraAut.verticalAutomorphisms μ, R₁ = J⁻¹ * R₂ * J := by
  refine ⟨fun ⟨J, hJ, hEq⟩ ↦ ⟨J⁻¹, (MeasureAlgebraAut.verticalAutomorphisms μ).inv_mem hJ, ?_⟩,
    fun ⟨J, hJ, hEq⟩ ↦ ⟨J⁻¹, (MeasureAlgebraAut.verticalAutomorphisms μ).inv_mem hJ, ?_⟩⟩
  · simpa only [inv_inv] using hEq
  · simpa only [inv_inv] using hEq

/-- `IsCohomologous` is reflexive. -/
theorem isCohomologous_refl {μ : Measure Ω} [IsFiniteMeasure μ]
    (R : MeasureAlgebraAut (μ.prod μ)) : IsCohomologous R R :=
  ⟨1, (MeasureAlgebraAut.verticalAutomorphisms μ).one_mem, by simp⟩

/-- `IsCohomologous` is symmetric. -/
theorem isCohomologous_symm {μ : Measure Ω} [IsFiniteMeasure μ]
    {R₁ R₂ : MeasureAlgebraAut (μ.prod μ)} (h : IsCohomologous R₁ R₂) :
    IsCohomologous R₂ R₁ := by
  rcases h with ⟨J, hJ, rfl⟩
  refine ⟨J⁻¹, (MeasureAlgebraAut.verticalAutomorphisms μ).inv_mem hJ, ?_⟩
  group

/-- `IsCohomologous` is transitive. -/
theorem isCohomologous_trans {μ : Measure Ω} [IsFiniteMeasure μ]
    {R₁ R₂ R₃ : MeasureAlgebraAut (μ.prod μ)}
    (h₁₂ : IsCohomologous R₁ R₂) (h₂₃ : IsCohomologous R₂ R₃) :
    IsCohomologous R₁ R₃ := by
  rcases h₁₂ with ⟨J₁, hJ₁, rfl⟩
  rcases h₂₃ with ⟨J₂, hJ₂, rfl⟩
  refine ⟨J₁ * J₂, (MeasureAlgebraAut.verticalAutomorphisms μ).mul_mem hJ₁ hJ₂, ?_⟩
  group

/-- Any automorphism cohomologous to an element of `skewExtensions S` belongs to
`skewExtensions S`. -/
theorem IsCohomologous.mem_skewExtensions {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : MeasureAlgebraAut μ} {R₁ R₂ : MeasureAlgebraAut (μ.prod μ)}
    (hR₂ : R₂ ∈ MeasureAlgebraAut.skewExtensions S) (hcoh : IsCohomologous R₁ R₂) :
    R₁ ∈ MeasureAlgebraAut.skewExtensions S := by
  rcases hcoh with ⟨J, hJ, rfl⟩
  exact MeasureAlgebraAut.conj_mem_skewExtensions' hR₂ hJ

/-- The cohomology class of the trivial skew-product extension `prodHom S 1` (`S × Id`) inside
`↥(MeasureAlgebraAut.skewExtensions S)`. -/
def trivialCohomologyClass [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : MeasureAlgebraAut μ) : Set ↥(MeasureAlgebraAut.skewExtensions S) :=
  {R | IsCohomologous (R : MeasureAlgebraAut (μ.prod μ)) (MeasureAlgebraAut.prodHom S 1)}

/-- Definitional unfolding of `trivialCohomologyClass`. -/
theorem trivialCohomologyClass_def [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : MeasureAlgebraAut μ) :
    trivialCohomologyClass S =
      {R : ↥(MeasureAlgebraAut.skewExtensions S) |
        IsCohomologous (R : MeasureAlgebraAut (μ.prod μ)) (MeasureAlgebraAut.prodHom S 1)} := by
  rfl

@[simp, grind =]
theorem mem_trivialCohomologyClass_iff [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : MeasureAlgebraAut μ}
    {R : ↥(MeasureAlgebraAut.skewExtensions S)} :
    R ∈ trivialCohomologyClass S ↔
      IsCohomologous (R : MeasureAlgebraAut (μ.prod μ)) (MeasureAlgebraAut.prodHom S 1) :=
  Iff.rfl

/-- The trivial extension `prodHom S 1` lies in its own cohomology class. -/
theorem prodHom_one_mem_trivialCohomologyClass [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : MeasureAlgebraAut μ) :
    (⟨MeasureAlgebraAut.prodHom S 1, MeasureAlgebraAut.prodHom_mem_skewExtensions S 1⟩ :
        ↥(MeasureAlgebraAut.skewExtensions S)) ∈
      trivialCohomologyClass S :=
  isCohomologous_refl _

end Cohomology

/-! ### 3. Fiber Disintegration, Extension Cocycles, and Recurrence Classes -/

section RecurrenceDefinitions

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Canonical Borel measurable fiber cocycle `τ : Ω → MeasureAlgebraAut μ` realizing a
skew-product extension `R ∈ skewExtensions S` via Rokhlin disintegration. -/
noncomputable def fiberAut {S : MeasureAlgebraAut μ}
    (R : ↥(MeasureAlgebraAut.skewExtensions S)) : Ω → MeasureAlgebraAut μ :=
  (MeasureAlgebraAut.exists_fiberAut_of_mem_skewExtensions R.2).choose

/-- Measurability of the canonical fiber cocycle `fiberAut R`. -/
theorem measurable_fiberAut {S : MeasureAlgebraAut μ}
    (R : ↥(MeasureAlgebraAut.skewExtensions S)) : Measurable (fiberAut R) :=
  (MeasureAlgebraAut.exists_fiberAut_of_mem_skewExtensions R.2).choose_spec.choose

/-- Reconstruction identity: `skewProdAut S (fiberAut R) (measurable_fiberAut R) = R`. -/
theorem skewProdAut_fiberAut {S : MeasureAlgebraAut μ}
    (R : ↥(MeasureAlgebraAut.skewExtensions S)) :
    MeasureAlgebraAut.skewProdAut S (fiberAut R) (measurable_fiberAut R) = R :=
  (MeasureAlgebraAut.exists_fiberAut_of_mem_skewExtensions R.2).choose_spec.choose_spec.symm

/-- Almost-everywhere agreement of `fiberAut` with any Borel measurable fiber map realizing `R`. -/
theorem fiberAut_skewProdAut_ae {S : MeasureAlgebraAut μ}
    (τ : Ω → MeasureAlgebraAut μ) (hτ : Measurable τ) :
    fiberAut (⟨MeasureAlgebraAut.skewProdAut S τ hτ,
        MeasureAlgebraAut.skewProdAut_mem_skewExtensions S τ hτ⟩ :
        ↥(MeasureAlgebraAut.skewExtensions S)) =ᵐ[μ]
      τ := by
  refine MeasureAlgebraAut.ae_eq_of_skewProdAut_eq (S := S) (measurable_fiberAut _) hτ ?_
  exact skewProdAut_fiberAut _

/-- Dynamical cocycle `C(x, n, R) = T_{s^{n-1} x} * ... * T_{s x} * T_x` associated with a
skew-product extension `R ∈ skewExtensions S` and a base transformation `s : Ω → Ω`. -/
noncomputable def extensionCocycle (s : Ω → Ω) {S : MeasureAlgebraAut μ}
    (R : ↥(MeasureAlgebraAut.skewExtensions S)) (x : Ω) (n : ℕ) : MeasureAlgebraAut μ :=
  MeasureAlgebraAut.skewCocycle s (fiberAut R) x n

/-- Definitional unfolding of `extensionCocycle`. -/
theorem extensionCocycle_def (s : Ω → Ω) {S : MeasureAlgebraAut μ}
    (R : ↥(MeasureAlgebraAut.skewExtensions S)) (x : Ω) (n : ℕ) :
    extensionCocycle s R x n = MeasureAlgebraAut.skewCocycle s (fiberAut R) x n := by rfl

@[simp, grind =]
theorem extensionCocycle_zero (s : Ω → Ω) {S : MeasureAlgebraAut μ}
    (R : ↥(MeasureAlgebraAut.skewExtensions S)) (x : Ω) :
    extensionCocycle s R x 0 = 1 := by rfl

@[simp, grind =]
theorem extensionCocycle_succ (s : Ω → Ω) {S : MeasureAlgebraAut μ}
    (R : ↥(MeasureAlgebraAut.skewExtensions S)) (x : Ω) (n : ℕ) :
    extensionCocycle s R x (n + 1) = fiberAut R (s^[n] x) * extensionCocycle s R x n := by rfl

/-- Measurability of `x ↦ extensionCocycle s R x n` for measurable `s`. -/
theorem measurable_extensionCocycle {s : Ω → Ω} (hs : Measurable s) {S : MeasureAlgebraAut μ}
    (R : ↥(MeasureAlgebraAut.skewExtensions S)) (n : ℕ) :
    Measurable (fun x ↦ extensionCocycle s R x n) :=
  MeasureAlgebraAut.measurable_skewCocycle hs (measurable_fiberAut R) n

/-- Almost-everywhere agreement of `extensionCocycle s R` with `skewCocycle s τ` whenever `R` is
realized by `τ`. -/
theorem extensionCocycle_skewProdAut_ae {s : Ω → Ω} (hs : MeasurePreserving s μ μ)
    {S : MeasureAlgebraAut μ} (τ : Ω → MeasureAlgebraAut μ) (hτ : Measurable τ) (n : ℕ) :
    (fun x ↦ extensionCocycle s ⟨MeasureAlgebraAut.skewProdAut S τ hτ,
        MeasureAlgebraAut.skewProdAut_mem_skewExtensions S τ hτ⟩ x n) =ᵐ[μ]
      (fun x ↦ MeasureAlgebraAut.skewCocycle s τ x n) :=
  MeasureAlgebraAut.skewCocycle_congr_ae hs (fiberAut_skewProdAut_ae τ hτ) n

omit [StandardBorelSpace Ω] [IsProbabilityMeasure μ] in
private lemma iterate_ae_eq_of_ae_eq {s₁ s₂ : Ω → Ω}
    (hs₁ : MeasurePreserving s₁ μ μ) (hs₁₂ : s₁ =ᵐ[μ] s₂) (n : ℕ) :
    s₁^[n] =ᵐ[μ] s₂^[n] := by
  induction n with
  | zero => simp only [Function.iterate_zero]; exact EventuallyEq.rfl
  | succ n ih =>
    have h1 : (fun x ↦ s₁ (s₁^[n] x)) =ᵐ[μ] fun x ↦ s₂ (s₁^[n] x) :=
      (hs₁.iterate n).quasiMeasurePreserving.ae_eq_comp hs₁₂
    have h2 : (fun x ↦ s₂ (s₁^[n] x)) =ᵐ[μ] fun x ↦ s₂ (s₂^[n] x) :=
      ih.mono fun x hx ↦ congrArg s₂ hx
    filter_upwards [h1, h2] with x hx1 hx2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx1, hx2]

/-- Independence of `extensionCocycle s R` (up to `μ`-almost-everywhere equality) from the choice of
measure-preserving point realization `s` of `S`. -/
theorem extensionCocycle_congr_realization_ae {S : MeasureAlgebraAut μ} {s₁ s₂ : Ω → Ω}
    (hs₁ : MeasurePreserving s₁ μ μ) (hs₂ : MeasurePreserving s₂ μ μ)
    (h₁ : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (s₁ ⁻¹' A) (hs₁.measurable hA) = S (MeasureAlgebra.mk μ A hA))
    (h₂ : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (s₂ ⁻¹' A) (hs₂.measurable hA) = S (MeasureAlgebra.mk μ A hA))
    (R : ↥(MeasureAlgebraAut.skewExtensions S)) (n : ℕ) :
    (fun x ↦ extensionCocycle s₁ R x n) =ᵐ[μ] (fun x ↦ extensionCocycle s₂ R x n) := by
  have hs₁₂ : s₁ =ᵐ[μ] s₂ := by
    refine ae_eq_of_forall_preimage_ae_eq fun A hA ↦ ?_
    rw [← measure_symmDiff_eq_zero_iff,
      ← MeasureAlgebra.mk_eq_mk_iff (hA := hs₁.measurable hA) (hB := hs₂.measurable hA),
      h₁ A hA, h₂ A hA]
  induction n with
  | zero => simp only [extensionCocycle_zero]; exact EventuallyEq.rfl
  | succ n ih =>
    have hiter : s₁^[n] =ᵐ[μ] s₂^[n] := iterate_ae_eq_of_ae_eq hs₁ hs₁₂ n
    filter_upwards [hiter, ih] with x hx_iter hx_ih
    rw [extensionCocycle_succ, extensionCocycle_succ, hx_iter, hx_ih]

/-- Canonical chosen point realization `s : Ω → Ω` of `S : MeasureAlgebraAut μ`. -/
noncomputable def baseRealization (S : MeasureAlgebraAut μ) : Ω → Ω :=
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  S.exists_measurePreserving_realization.choose

/-- Canonical chosen `μ`-almost-everywhere inverse realization `s⁻¹ : Ω → Ω` of `S`. -/
noncomputable def baseRealizationInv (S : MeasureAlgebraAut μ) : Ω → Ω :=
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  S.exists_measurePreserving_realization.choose_spec.choose

/-- `baseRealization S` is measure-preserving. -/
theorem measurePreserving_baseRealization (S : MeasureAlgebraAut μ) :
    MeasurePreserving (baseRealization S) μ μ := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  exact S.exists_measurePreserving_realization.choose_spec.choose_spec.1

/-- `baseRealizationInv S` is measure-preserving. -/
theorem measurePreserving_baseRealizationInv (S : MeasureAlgebraAut μ) :
    MeasurePreserving (baseRealizationInv S) μ μ := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  exact S.exists_measurePreserving_realization.choose_spec.choose_spec.2.1

/-- `baseRealizationInv S ∘ baseRealization S =ᵐ[μ] id`. -/
theorem baseRealizationInv_comp_ae (S : MeasureAlgebraAut μ) :
    baseRealizationInv S ∘ baseRealization S =ᵐ[μ] id := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  exact S.exists_measurePreserving_realization.choose_spec.choose_spec.2.2.1

/-- `baseRealization S ∘ baseRealizationInv S =ᵐ[μ] id`. -/
theorem baseRealization_comp_inv_ae (S : MeasureAlgebraAut μ) :
    baseRealization S ∘ baseRealizationInv S =ᵐ[μ] id := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  exact S.exists_measurePreserving_realization.choose_spec.choose_spec.2.2.2.1

/-- Algebraic action of `baseRealization S` on `MeasureAlgebra.mk`. -/
theorem baseRealization_alg (S : MeasureAlgebraAut μ) (A : Set Ω) (hA : MeasurableSet A) :
    MeasureAlgebra.mk μ (baseRealization S ⁻¹' A)
        ((measurePreserving_baseRealization S).measurable hA) =
      S (MeasureAlgebra.mk μ A hA) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  exact S.exists_measurePreserving_realization.choose_spec.choose_spec.2.2.2.2 A hA

/-- Fiber recurrence sublevel set
`D(m, n, R, A) = {x ∈ A | halmosDist a (extensionCocycle s R x n) 1 < 1 / m}`. -/
def recurrenceFiberSet (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω) (m n : ℕ)
    {S : MeasureAlgebraAut μ} (R : ↥(MeasureAlgebraAut.skewExtensions S)) (A : Set Ω) :
    Set Ω :=
  {x ∈ A | MeasureAlgebraAut.halmosDist a (extensionCocycle s R x n) 1 < (1 : ℝ) / m}

/-- Definitional unfolding of `recurrenceFiberSet`. -/
theorem recurrenceFiberSet_def (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω) (m n : ℕ)
    {S : MeasureAlgebraAut μ} (R : ↥(MeasureAlgebraAut.skewExtensions S)) (A : Set Ω) :
    recurrenceFiberSet a s m n R A =
      {x ∈ A | MeasureAlgebraAut.halmosDist a (extensionCocycle s R x n) 1 < (1 : ℝ) / m} := by
  rfl

@[simp, grind =]
theorem mem_recurrenceFiberSet_iff {a : ℕ → MeasureAlgebra μ} {s : Ω → Ω} {m n : ℕ}
    {S : MeasureAlgebraAut μ} {R : ↥(MeasureAlgebraAut.skewExtensions S)} {A : Set Ω} {x : Ω} :
    x ∈ recurrenceFiberSet a s m n R A ↔
      x ∈ A ∧ MeasureAlgebraAut.halmosDist a (extensionCocycle s R x n) 1 < (1 : ℝ) / m :=
  Iff.rfl

/-- `recurrenceFiberSet a s m n R A` is a subset of `A`. -/
theorem recurrenceFiberSet_subset (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω) (m n : ℕ)
    {S : MeasureAlgebraAut μ} (R : ↥(MeasureAlgebraAut.skewExtensions S)) (A : Set Ω) :
    recurrenceFiberSet a s m n R A ⊆ A :=
  sep_subset _ _

omit [StandardBorelSpace Ω] in
/-- Continuity of `Φ ↦ halmosDist a Φ 1` on `MeasureAlgebraAut μ`. -/
theorem continuous_halmosDist_one (a : ℕ → MeasureAlgebra μ) :
    Continuous (fun Φ : MeasureAlgebraAut μ ↦ MeasureAlgebraAut.halmosDist a Φ 1) := by
  refine continuous_tsum (fun i ↦ ?_)
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_right
      (2 * (μ univ).toReal))
    (fun i Φ ↦ ?_)
  · exact continuous_const.mul
      (((MeasureAlgebraAut.continuous_eval (a i)).dist continuous_const).add
        (((MeasureAlgebraAut.continuous_eval (a i)).comp continuous_inv).dist continuous_const))
  · have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ i *
        (dist (Φ (a i)) ((1 : MeasureAlgebraAut μ) (a i)) +
          dist (Φ⁻¹ (a i)) ((1 : MeasureAlgebraAut μ)⁻¹ (a i))) :=
      mul_nonneg (by positivity) (add_nonneg dist_nonneg dist_nonneg)
    rw [Real.norm_of_nonneg hnonneg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle : ∀ u v : MeasureAlgebra μ, dist u v ≤ (μ univ).toReal := fun u v ↦ by
      rw [MeasureAlgebra.dist_eq]
      refine ENNReal.toReal_mono (measure_ne_top μ univ) ?_
      calc (u ∆ v).measure ≤ (⊤ : MeasureAlgebra μ).measure := MeasureAlgebra.measure_mono le_top
        _ = μ univ := MeasureAlgebra.measure_top
    linarith [hle (Φ (a i)) ((1 : MeasureAlgebraAut μ) (a i)),
      hle (Φ⁻¹ (a i)) ((1 : MeasureAlgebraAut μ)⁻¹ (a i))]

/-- Measurability of `recurrenceFiberSet a s m n R A` when `s` and `A` are measurable. -/
theorem measurableSet_recurrenceFiberSet (a : ℕ → MeasureAlgebra μ) {s : Ω → Ω}
    (hs : Measurable s) (m n : ℕ) {S : MeasureAlgebraAut μ}
    (R : ↥(MeasureAlgebraAut.skewExtensions S)) {A : Set Ω} (hA : MeasurableSet A) :
    MeasurableSet (recurrenceFiberSet a s m n R A) := by
  have hmeas : Measurable (fun x : Ω ↦
      MeasureAlgebraAut.halmosDist a (extensionCocycle s R x n) 1) :=
    (continuous_halmosDist_one a).measurable.comp (measurable_extensionCocycle hs R n)
  exact hA.inter (hmeas measurableSet_Iio)

/-- Independence of `μ (recurrenceFiberSet a s m n R A)` from the choice of point realization `s`
of `S`. -/
theorem measure_recurrenceFiberSet_congr_realization (a : ℕ → MeasureAlgebra μ)
    {S : MeasureAlgebraAut μ} {s₁ s₂ : Ω → Ω}
    (hs₁ : MeasurePreserving s₁ μ μ) (hs₂ : MeasurePreserving s₂ μ μ)
    (h₁ : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s₁ ⁻¹' B) (hs₁.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    (h₂ : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s₂ ⁻¹' B) (hs₂.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    (m n : ℕ) (R : ↥(MeasureAlgebraAut.skewExtensions S)) (A : Set Ω) :
    μ (recurrenceFiberSet a s₁ m n R A) = μ (recurrenceFiberSet a s₂ m n R A) := by
  refine measure_congr ?_
  filter_upwards [extensionCocycle_congr_realization_ae hs₁ hs₂ h₁ h₂ R n] with x hx
  simp only [recurrenceFiberSet, mem_sep_iff, hx]

/-- Real-valued recurrence measure functional `φ(R) = (μ (D(m, n, R, A))).toReal`. -/
noncomputable def recurrenceMeasure (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω) (m n : ℕ)
    (A : Set Ω) {S : MeasureAlgebraAut μ} (R : ↥(MeasureAlgebraAut.skewExtensions S)) : ℝ :=
  (μ (recurrenceFiberSet a s m n R A)).toReal

/-- Definitional unfolding of `recurrenceMeasure`. -/
theorem recurrenceMeasure_def (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω) (m n : ℕ)
    (A : Set Ω) {S : MeasureAlgebraAut μ} (R : ↥(MeasureAlgebraAut.skewExtensions S)) :
    recurrenceMeasure a s m n A R = (μ (recurrenceFiberSet a s m n R A)).toReal := by rfl

/-- `recurrenceMeasure` is nonnegative. -/
theorem recurrenceMeasure_nonneg (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω) (m n : ℕ)
    (A : Set Ω) {S : MeasureAlgebraAut μ} (R : ↥(MeasureAlgebraAut.skewExtensions S)) :
    0 ≤ recurrenceMeasure a s m n A R :=
  ENNReal.toReal_nonneg

/-- `recurrenceMeasure` is bounded above by `1`. -/
theorem recurrenceMeasure_le_one (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω) (m n : ℕ)
    (A : Set Ω) {S : MeasureAlgebraAut μ} (R : ↥(MeasureAlgebraAut.skewExtensions S)) :
    recurrenceMeasure a s m n A R ≤ 1 := by
  rw [recurrenceMeasure_def, ← ENNReal.toReal_one, ← measure_univ (μ := μ)]
  exact ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))

/-- Positivity equivalence `0 < recurrenceMeasure a s m n A R ↔ 0 < μ (recurrenceFiberSet ...)`. -/
theorem recurrenceMeasure_pos_iff (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω) (m n : ℕ)
    (A : Set Ω) {S : MeasureAlgebraAut μ} (R : ↥(MeasureAlgebraAut.skewExtensions S)) :
    0 < recurrenceMeasure a s m n A R ↔ 0 < μ (recurrenceFiberSet a s m n R A) :=
  ENNReal.toReal_pos_iff.trans (and_iff_left (measure_lt_top μ _))

/-- Open sublevel set `U_{m, n}(A) = {R ∈ skewExtensions S | 0 < μ (D(m, n, R, A))}`. -/
def recurrenceLevelSet (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω) (m n : ℕ) (A : Set Ω)
    (S : MeasureAlgebraAut μ) : Set ↥(MeasureAlgebraAut.skewExtensions S) :=
  {R | 0 < recurrenceMeasure a s m n A R}

/-- Definitional unfolding of `recurrenceLevelSet`. -/
theorem recurrenceLevelSet_def (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω) (m n : ℕ) (A : Set Ω)
    (S : MeasureAlgebraAut μ) :
    recurrenceLevelSet a s m n A S = {R | 0 < recurrenceMeasure a s m n A R} := by rfl

@[simp, grind =]
theorem mem_recurrenceLevelSet_iff {a : ℕ → MeasureAlgebra μ} {s : Ω → Ω} {m n : ℕ}
    {A : Set Ω} {S : MeasureAlgebraAut μ} {R : ↥(MeasureAlgebraAut.skewExtensions S)} :
    R ∈ recurrenceLevelSet a s m n A S ↔ 0 < μ (recurrenceFiberSet a s m n R A) :=
  recurrenceMeasure_pos_iff a s m n A R

/-- Class `Rec(S, A)` of skew-product extensions of `S` that are recurrent on `A`: for every
`m ≥ 1` and every `N : ℕ`, there exists `n > N` such that `0 < μ (D(m, n, R, A))`. -/
def recurrentExtensionsOn (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω)
    (S : MeasureAlgebraAut μ) (A : Set Ω) : Set ↥(MeasureAlgebraAut.skewExtensions S) :=
  {R | ∀ m : ℕ, 0 < m → ∀ N : ℕ, ∃ n > N, 0 < μ (recurrenceFiberSet a s m n R A)}

/-- Class `Rec(S)` of recurrent skew-product extensions of `S` (`Rec(S, Set.univ)`). -/
def recurrentExtensions (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω)
    (S : MeasureAlgebraAut μ) : Set ↥(MeasureAlgebraAut.skewExtensions S) :=
  recurrentExtensionsOn a s S Set.univ

/-- Definitional unfolding of `recurrentExtensionsOn`. -/
theorem recurrentExtensionsOn_def (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω)
    (S : MeasureAlgebraAut μ) (A : Set Ω) :
    recurrentExtensionsOn a s S A =
      {R | ∀ m : ℕ, 0 < m → ∀ N : ℕ, ∃ n > N, 0 < μ (recurrenceFiberSet a s m n R A)} := by
  rfl

/-- Definitional unfolding of `recurrentExtensions`. -/
theorem recurrentExtensions_def (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω)
    (S : MeasureAlgebraAut μ) :
    recurrentExtensions a s S =
      {R | ∀ m : ℕ, 0 < m → ∀ N : ℕ, ∃ n > N, 0 < μ (recurrenceFiberSet a s m n R Set.univ)} := by
  rfl

@[simp, grind =]
theorem mem_recurrentExtensionsOn_iff {a : ℕ → MeasureAlgebra μ} {s : Ω → Ω}
    {S : MeasureAlgebraAut μ} {A : Set Ω} {R : ↥(MeasureAlgebraAut.skewExtensions S)} :
    R ∈ recurrentExtensionsOn a s S A ↔
      ∀ m : ℕ, 0 < m → ∀ N : ℕ, ∃ n > N, 0 < μ (recurrenceFiberSet a s m n R A) :=
  Iff.rfl

@[simp, grind =]
theorem mem_recurrentExtensions_iff {a : ℕ → MeasureAlgebra μ} {s : Ω → Ω}
    {S : MeasureAlgebraAut μ} {R : ↥(MeasureAlgebraAut.skewExtensions S)} :
    R ∈ recurrentExtensions a s S ↔
      ∀ m : ℕ, 0 < m → ∀ N : ℕ, ∃ n > N, 0 < μ (recurrenceFiberSet a s m n R Set.univ) :=
  Iff.rfl

/-- `recurrentExtensions` equals `recurrentExtensionsOn` on `Set.univ`. -/
theorem recurrentExtensions_eq_recurrentExtensionsOn_univ (a : ℕ → MeasureAlgebra μ)
    (s : Ω → Ω) (S : MeasureAlgebraAut μ) :
    recurrentExtensions a s S = recurrentExtensionsOn a s S Set.univ := by rfl

/-- Intersection-union representation of `Rec(S, A)`:
`Rec(S, A) = ⋂ m ≥ 1, ⋂ N, ⋃ n > N, U_{m, n}(A)`. -/
theorem recurrentExtensionsOn_eq_iInter (a : ℕ → MeasureAlgebra μ) (s : Ω → Ω)
    (S : MeasureAlgebraAut μ) (A : Set Ω) :
    recurrentExtensionsOn a s S A =
      ⋂ m : ℕ, ⋂ (_ : 0 < m), ⋂ N : ℕ, ⋃ n > N, recurrenceLevelSet a s m n A S := by
  ext R
  simp

/-- Continuous `ε > 0` characterization of `recurrentExtensionsOn`. -/
theorem mem_recurrentExtensionsOn_iff_forall_pos {a : ℕ → MeasureAlgebra μ}
    {s : Ω → Ω} {S : MeasureAlgebraAut μ} {A : Set Ω}
    {R : ↥(MeasureAlgebraAut.skewExtensions S)} :
    R ∈ recurrentExtensionsOn a s S A ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n > N,
        0 < μ {x ∈ A | MeasureAlgebraAut.halmosDist a (extensionCocycle s R x n) 1 < ε} := by
  refine ⟨fun hR ε hε N ↦ ?_, fun hR m hm N ↦ hR ((1 : ℝ) / m) (by positivity) N⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hnN, hpos⟩ := hR (m + 1) (Nat.succ_pos m) N
  refine ⟨n, hnN, lt_of_lt_of_le hpos (measure_mono fun x hx ↦ ?_)⟩
  simp only [mem_recurrenceFiberSet_iff, mem_sep_iff] at hx ⊢
  exact ⟨hx.1, hx.2.trans (by exact_mod_cast hm)⟩

/-- **Canonical independence**: `recurrentExtensionsOn a s S A` is independent of the chosen dense
sequence `a : ℕ → MeasureAlgebra μ` and the chosen point realization `s` of `S`. -/
theorem recurrentExtensionsOn_independent {S : MeasureAlgebraAut μ}
    {a₁ a₂ : ℕ → MeasureAlgebra μ} (ha₁ : DenseRange a₁) (ha₂ : DenseRange a₂)
    {s₁ s₂ : Ω → Ω} (hs₁ : MeasurePreserving s₁ μ μ) (hs₂ : MeasurePreserving s₂ μ μ)
    (h₁ : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s₁ ⁻¹' B) (hs₁.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    (h₂ : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s₂ ⁻¹' B) (hs₂.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    (A : Set Ω) :
    recurrentExtensionsOn a₁ s₁ S A = recurrentExtensionsOn a₂ s₂ S A := by
  have hone : ∀ (b₁ b₂ : ℕ → MeasureAlgebra μ), DenseRange b₁ → DenseRange b₂ →
      ∀ s : Ω → Ω, recurrentExtensionsOn b₁ s S A ⊆ recurrentExtensionsOn b₂ s S A := by
    intro b₁ b₂ hb₁ hb₂ s R hR m hm N
    have hnhds : {Φ : MeasureAlgebraAut μ | MeasureAlgebraAut.halmosDist b₂ Φ 1 < (1 : ℝ) / m} ∈
        𝓝 (1 : MeasureAlgebraAut μ) :=
      (MeasureAlgebraAut.mem_nhds_iff_halmosDist hb₂).mpr
        ⟨(1 : ℝ) / m, by positivity, Subset.rfl⟩
    obtain ⟨ε, hε, hsub⟩ := (MeasureAlgebraAut.mem_nhds_iff_halmosDist hb₁).mp hnhds
    obtain ⟨n, hnN, hpos⟩ := (mem_recurrentExtensionsOn_iff_forall_pos).mp hR ε hε N
    refine ⟨n, hnN, lt_of_lt_of_le hpos (measure_mono fun x hx ↦ ?_)⟩
    simp only [mem_sep_iff, mem_recurrenceFiberSet_iff] at hx ⊢
    exact ⟨hx.1, hsub hx.2⟩
  have ha_eq : recurrentExtensionsOn a₁ s₁ S A = recurrentExtensionsOn a₂ s₁ S A :=
    Subset.antisymm (hone a₁ a₂ ha₁ ha₂ s₁) (hone a₂ a₁ ha₂ ha₁ s₁)
  rw [ha_eq]
  ext R
  simp only [mem_recurrentExtensionsOn_iff]
  simp_rw [measure_recurrenceFiberSet_congr_realization a₂ hs₁ hs₂ h₁ h₂]

end RecurrenceDefinitions

end Papers.arxiv_2510_16006

end
