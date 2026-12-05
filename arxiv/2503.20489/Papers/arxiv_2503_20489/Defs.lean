module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, "On some properties of
   probability kernels", arXiv:2503.20489, https://arxiv.org/abs/2503.20489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.MeasurableSpace.Blackwell
public import PaperLib.Probability.Kernel.SigmaAlgebra
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Proper

import Mathlib.Probability.Kernel.CompProdEqIff
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Definitions and Properties of Probability Kernels and Conditional Distributions

This module formalizes the standing kernel properties and regular conditional distribution (r.c.d.)
notions from Section 1 of Hristo Sariev, *On some properties of probability kernels*
(`arXiv:2503.20489`, 2025-03-26), stated on Mathlib's canonical `ProbabilityTheory.Kernel`,
`ProbabilityTheory.Kernel.Invariant`, `ProbabilityTheory.Kernel.IsReversible`,
`ProbabilityTheory.Kernel.IsProper`, `ProbabilityTheory.condExpKernel`, and `PaperLib`'s
`ProbabilityTheory.Kernel.sigmaAlgebra` and `MeasurableSpace.IsCountablyGeneratedUnder`.

## Main declarations

- `Papers.arxiv_2503_20489.trimSelfKernel`: reindexing a kernel `R : Kernel X X` whose generated
  $\sigma$-algebra satisfies `R.sigmaAlgebra ≤ m` as a kernel `(X, m) → (X, m)` for evaluating
  stationarity `(S)` and reversibility `(R)` w.r.t. the restricted measure `ν.trim hm`.
- `Papers.arxiv_2503_20489.IsSelfCompatible`: condition `(SC)`, $(R \circ_{\mathrm{k}} R)_x = R_x$
  for $\nu$-a.e. $x$.
- `Papers.arxiv_2503_20489.IsSelfReversible`: condition `(SR)`, $R_x$ is `R`-reversible for
  $\nu$-a.e. $x$, together with equivalence to composition-product symmetry.
- `Papers.arxiv_2503_20489.IsAEProper`: condition `(P)`, existence of $F \in \mathcal{G}$ with
  $\nu(F) = 1$ such that $R_x(A) = \delta_x(A)$ for all $x \in F$ and $A \in \mathcal{G}$.
- `Papers.arxiv_2503_20489.IsAETotalOnAtoms`: condition `(T)`, existence of $G \in \mathcal{G}$
  with $\nu(G) = 1$ such that $[x]_{\mathcal{G}} \in \mathcal{G}$ and
  $R_x([x]_{\mathcal{G}}) = 1$ for all $x \in G$.
- `Papers.arxiv_2503_20489.IsAETrivialOnAtoms`: a.e. triviality on atoms,
  $R_x([x]_{\mathcal{G}}) \in \{0, 1\}$ for $\nu$-a.e. $x$.
- `Papers.arxiv_2503_20489.IsRegCondDistrib`: predicate $R(\cdot) = \nu(\cdot \mid \mathcal{G})$
  characterizing regular versions of conditional distributions given a sub-$\sigma$-algebra
  $\mathcal{G} \le \mathcal{X}$.
- `Papers.arxiv_2503_20489.canonicalRCD`,
  `Papers.arxiv_2503_20489.canonicalRCD_isRegCondDistrib`,
  `Papers.arxiv_2503_20489.IsRegCondDistrib.ae_eq`: existence and $\nu$-a.e. uniqueness of
  r.c.d.s on standard Borel / countably generated spaces, together with verification of `(S)`,
  `(SC)`, `(R)`, `(SR)`, and pointwise a.e. properness for r.c.d.s.

## Source correspondence

- `proper_rcd.tex`, Section `\ref{section:introduction}`
  (conditions `(S)`, `(SC)`, `(R)`, `(SR)`, `(P)`, `(T)`, r.c.d. properties, `(P) ↔ (T)`, and
  `eq:introduction:rcd_reverse1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_20489

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

section TrimSelfKernel

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X]

/-- Reindex a transition kernel `R : Kernel X X` as a self-kernel on `(X, m)` when `hm : m ≤ mX`
and `hR : R.sigmaAlgebra ≤ m`, sending each `x` to the trimmed measure `(R x).trim hm`. -/
noncomputable def trimSelfKernel (R : Kernel X X)
    (hm : m ≤ mX) (hR : R.sigmaAlgebra ≤ m) : @Kernel X X m m :=
  @Kernel.mk X X m m (fun x ↦ (R x).trim hm)
    (@Measure.measurable_of_measurable_coe X X m m (fun x ↦ (R x).trim hm) fun s hs ↦ by
      have h_eq : (fun x ↦ (R x).trim hm s) = fun x ↦ R x s := by
        ext x
        exact trim_measurableSet_eq hm hs
      rw [h_eq]
      exact (R.measurable_apply_sigmaAlgebra (hm s hs)).mono hR le_rfl)

/-- Definitional unfolding of `trimSelfKernel`. -/
theorem trimSelfKernel_def (R : Kernel X X)
    (hm : m ≤ mX) (hR : R.sigmaAlgebra ≤ m) :
    trimSelfKernel R hm hR =
      @Kernel.mk X X m m (fun x ↦ (R x).trim hm)
        (@Measure.measurable_of_measurable_coe X X m m (fun x ↦ (R x).trim hm) fun s hs ↦ by
          have h_eq : (fun x ↦ (R x).trim hm s) = fun x ↦ R x s := by
            ext x
            exact trim_measurableSet_eq hm hs
          rw [h_eq]
          exact (R.measurable_apply_sigmaAlgebra (hm s hs)).mono hR le_rfl) := by
  rfl

/-- Pointwise evaluation of `trimSelfKernel` as a measure on `(X, m)`. -/
@[simp]
theorem trimSelfKernel_apply (R : Kernel X X)
    (hm : m ≤ mX) (hR : R.sigmaAlgebra ≤ m) (x : X) :
    trimSelfKernel R hm hR x = (R x).trim hm := by
  rfl

/-- Set evaluation of `trimSelfKernel` on an `m`-measurable set agrees with `R`. -/
theorem trimSelfKernel_apply_apply (R : Kernel X X)
    (hm : m ≤ mX) (hR : R.sigmaAlgebra ≤ m) (x : X) {s : Set X} (hs : MeasurableSet[m] s) :
    trimSelfKernel R hm hR x s = R x s :=
  trim_measurableSet_eq hm hs

/-- Trimming preserves the Markov kernel property. -/
instance instIsMarkovKernelTrimSelfKernel (R : Kernel X X) [IsMarkovKernel R]
    (hm : m ≤ mX) (hR : R.sigmaAlgebra ≤ m) :
    IsMarkovKernel (trimSelfKernel R hm hR) :=
  ⟨fun x ↦ ⟨by rw [trimSelfKernel_apply, trim_measurableSet_eq hm (@MeasurableSet.univ X m),
    measure_univ]⟩⟩

/-- Stationarity `(S)` of `trimSelfKernel R hm hR` w.r.t. `ν.trim hm` expressed directly in terms
of `m`-measurable sets and `ν`. -/
theorem invariant_trimSelfKernel_iff (R : Kernel X X)
    (hm : m ≤ mX) (hR : R.sigmaAlgebra ≤ m) (ν : Measure X) :
    (trimSelfKernel R hm hR).Invariant (ν.trim hm) ↔
      ∀ A : Set X, MeasurableSet[m] A → ∫⁻ x, R x A ∂ν = ν A := by
  constructor
  · intro h A hA
    have h_eq := congrArg (fun μ : @Measure X m ↦ μ A) h.def
    rw [@Measure.bind_apply X X m m (ν.trim hm) (trimSelfKernel R hm hR) A hA
        (Kernel.aemeasurable _),
      trim_measurableSet_eq hm hA] at h_eq
    have h_meas : Measurable[m] (fun x ↦ R x A) :=
      (R.measurable_apply_sigmaAlgebra (hm A hA)).mono hR le_rfl
    have h_simp : (fun x ↦ trimSelfKernel R hm hR x A) = fun x ↦ R x A := by
      ext x
      exact trim_measurableSet_eq hm hA
    rw [h_simp, lintegral_trim hm h_meas] at h_eq
    exact h_eq
  · intro h
    rw [Kernel.Invariant]
    refine @Measure.ext X m _ _ fun A hA ↦ ?_
    rw [@Measure.bind_apply X X m m (ν.trim hm) (trimSelfKernel R hm hR) A hA
        (Kernel.aemeasurable _),
      trim_measurableSet_eq hm hA]
    have h_meas : Measurable[m] (fun x ↦ R x A) :=
      (R.measurable_apply_sigmaAlgebra (hm A hA)).mono hR le_rfl
    have h_simp : (fun x ↦ trimSelfKernel R hm hR x A) = fun x ↦ R x A := by
      ext x
      exact trim_measurableSet_eq hm hA
    rw [h_simp, lintegral_trim hm h_meas]
    exact h A hA

private lemma setLIntegral_trimSelfKernel_eq (R : Kernel X X)
    (hm : m ≤ mX) (hR : R.sigmaAlgebra ≤ m) (ν : Measure X)
    {A B : Set X} (hA : MeasurableSet[m] A) (hB : MeasurableSet[m] B) :
    @lintegral X m (Measure.restrict (ν.trim hm) A)
        (fun x ↦ trimSelfKernel R hm hR x B) =
      ∫⁻ x in A, R x B ∂ν := by
  have h_meas : Measurable[m] (A.indicator fun x ↦ R x B) :=
    ((R.measurable_apply_sigmaAlgebra (hm B hB)).mono hR le_rfl).indicator hA
  rw [← @lintegral_indicator X m (ν.trim hm) A hA, ← lintegral_indicator (hm A hA)]
  have h_ind : (fun x ↦ A.indicator (fun y ↦ trimSelfKernel R hm hR y B) x) =
      A.indicator (fun x ↦ R x B) := by
    ext x
    by_cases hx : x ∈ A
    · simp [hx, trim_measurableSet_eq hm hB]
    · simp [hx]
  rw [h_ind, lintegral_trim hm h_meas]

/-- Reversibility `(R)` of `trimSelfKernel R hm hR` w.r.t. `ν.trim hm` expressed directly in terms
of `m`-measurable sets and `ν`. -/
theorem isReversible_trimSelfKernel_iff (R : Kernel X X)
    (hm : m ≤ mX) (hR : R.sigmaAlgebra ≤ m) (ν : Measure X) :
    (trimSelfKernel R hm hR).IsReversible (ν.trim hm) ↔
      ∀ A B : Set X, MeasurableSet[m] A → MeasurableSet[m] B →
        ∫⁻ x in A, R x B ∂ν = ∫⁻ x in B, R x A ∂ν := by
  constructor
  · intro h A B hA hB
    have h_eq := h hA hB
    rwa [setLIntegral_trimSelfKernel_eq R hm hR ν hA hB,
      setLIntegral_trimSelfKernel_eq R hm hR ν hB hA] at h_eq
  · intro h A B hA hB
    rw [setLIntegral_trimSelfKernel_eq R hm hR ν hA hB,
      setLIntegral_trimSelfKernel_eq R hm hR ν hB hA]
    exact h A B hA hB

/-- Stationarity `(S)` w.r.t. `ν` implies stationarity `(S)` w.r.t. `ν.trim hm` whenever
`R.sigmaAlgebra ≤ m`. -/
theorem invariant_trimSelfKernel_of_invariant {R : Kernel X X}
    (hm : m ≤ mX) (hR : R.sigmaAlgebra ≤ m) {ν : Measure X} (hS : R.Invariant ν) :
    (trimSelfKernel R hm hR).Invariant (ν.trim hm) := by
  rw [invariant_trimSelfKernel_iff]
  intro A hA
  have h_eq := congrArg (fun μ : Measure X ↦ μ A) hS.def
  rwa [Measure.bind_apply (hm A hA) (Kernel.aemeasurable _)] at h_eq

end TrimSelfKernel

section KernelProperties

variable {X : Type*} [mX : MeasurableSpace X]

/-- Reversibility `(R)` w.r.t. `ν` expressed as equality of the swapped composition-product measure
`(ν ⊗ₘ R).map Prod.swap = ν ⊗ₘ R`. -/
theorem isReversible_iff_map_swap_compProd {R : Kernel X X} [IsFiniteKernel R]
    {ν : Measure X} [IsFiniteMeasure ν] :
    R.IsReversible ν ↔ (ν ⊗ₘ R).map Prod.swap = ν ⊗ₘ R := by
  constructor
  · intro h
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
      Measure.compProd_apply_prod hB hA, Measure.compProd_apply_prod hA hB]
    exact h hB hA
  · intro h A B hA hB
    have h_eq := congrArg (fun μ : Measure (X × X) ↦ μ (A ×ˢ B)) h
    rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
      Measure.compProd_apply_prod hB hA, Measure.compProd_apply_prod hA hB] at h_eq
    exact h_eq.symm

/-- Condition `(SC)`: a kernel `R : Kernel X X` is *self-compatible* w.r.t. `ν` if
`(R ∘ₖ R) x = R x` for `ν`-a.e. `x`. -/
def IsSelfCompatible (R : Kernel X X) (ν : Measure X) : Prop :=
  ∀ᵐ x ∂ν, (R ∘ₖ R) x = R x

/-- Definitional unfolding of `IsSelfCompatible`. -/
theorem isSelfCompatible_def (R : Kernel X X) (ν : Measure X) :
    IsSelfCompatible R ν ↔ ∀ᵐ x ∂ν, (R ∘ₖ R) x = R x :=
  Iff.rfl

/-- Setwise characterization of `IsSelfCompatible`. -/
theorem isSelfCompatible_iff_ae_comp (R : Kernel X X) (ν : Measure X) :
    IsSelfCompatible R ν ↔ R ∘ₖ R =ᵐ[ν] R :=
  Iff.rfl

/-- Condition `(SR)`: a kernel `R : Kernel X X` is *self-reversible* w.r.t. `ν` if for `ν`-a.e.
`x`, `R` is reversible w.r.t. `R x`. -/
def IsSelfReversible (R : Kernel X X) (ν : Measure X) : Prop :=
  ∀ᵐ x ∂ν, R.IsReversible (R x)

/-- Definitional unfolding of `IsSelfReversible`. -/
theorem isSelfReversible_def (R : Kernel X X) (ν : Measure X) :
    IsSelfReversible R ν ↔ ∀ᵐ x ∂ν, R.IsReversible (R x) :=
  Iff.rfl

/-- Measure-equality characterization of `(SR)` via swapped composition-products on `X × X`. -/
theorem isSelfReversible_iff_ae_map_swap_compProd {R : Kernel X X} [IsFiniteKernel R]
    (ν : Measure X) :
    IsSelfReversible R ν ↔ ∀ᵐ x ∂ν, (R x ⊗ₘ R).map Prod.swap = R x ⊗ₘ R :=
  ⟨fun h ↦ h.mono fun _ hx ↦ isReversible_iff_map_swap_compProd.mp hx,
    fun h ↦ h.mono fun _ hx ↦ isReversible_iff_map_swap_compProd.mpr hx⟩

/-- Every self-reversible Markov kernel is self-compatible: `(SR) ⇒ (SC)`. -/
theorem IsSelfReversible.isSelfCompatible {R : Kernel X X} [IsMarkovKernel R]
    {ν : Measure X} (hSR : IsSelfReversible R ν) : IsSelfCompatible R ν := by
  filter_upwards [hSR] with x hx
  exact hx.invariant.def

/-- Condition `(P)`: `R` is *a.e. proper* w.r.t. `G` (and `ν`) if there exists `F` measurable
in `G` with `ν F = 1` such that `R x A = A.indicator 1 x` for all `x ∈ F` and `G`-measurable
`A`. -/
def IsAEProper (R : Kernel X X) (ν : Measure X) (G : MeasurableSpace X) : Prop :=
  ∃ F : Set X, MeasurableSet[G] F ∧ ν F = 1 ∧
    ∀ x ∈ F, ∀ A : Set X, MeasurableSet[G] A → R x A = A.indicator (1 : X → ℝ≥0∞) x

/-- Definitional unfolding of `IsAEProper`. -/
theorem isAEProper_def (R : Kernel X X) (ν : Measure X) (G : MeasurableSpace X) :
    IsAEProper (mX := mX) R ν G ↔
      ∃ F : Set X, MeasurableSet[G] F ∧ ν F = 1 ∧
        ∀ x ∈ F, ∀ A : Set X, MeasurableSet[G] A → R x A = A.indicator (1 : X → ℝ≥0∞) x :=
  Iff.rfl

/-- Condition `(T)`: `R` is *a.e. total on the atoms of `G`* if there exists `G₀` measurable in `G`
with `ν G₀ = 1` such that for all `x ∈ G₀`, `@measurableAtom X G x` is `G`-measurable and
`R x (@measurableAtom X G x) = 1`. -/
def IsAETotalOnAtoms (R : Kernel X X) (ν : Measure X) (G : MeasurableSpace X) : Prop :=
  ∃ G₀ : Set X, MeasurableSet[G] G₀ ∧ ν G₀ = 1 ∧
    ∀ x ∈ G₀, MeasurableSet[G] (@measurableAtom X G x) ∧ R x (@measurableAtom X G x) = 1

/-- Definitional unfolding of `IsAETotalOnAtoms`. -/
theorem isAETotalOnAtoms_def (R : Kernel X X) (ν : Measure X) (G : MeasurableSpace X) :
    IsAETotalOnAtoms (mX := mX) R ν G ↔
      ∃ G₀ : Set X, MeasurableSet[G] G₀ ∧ ν G₀ = 1 ∧
        ∀ x ∈ G₀, MeasurableSet[G] (@measurableAtom X G x) ∧ R x (@measurableAtom X G x) = 1 :=
  Iff.rfl

/-- A.e. triviality of a kernel `R` on the atoms of `G` under `ν`:
`R x (@measurableAtom X G x) ∈ {0, 1}` for `ν`-a.e. `x`. -/
def IsAETrivialOnAtoms (R : Kernel X X) (ν : Measure X) (G : MeasurableSpace X) : Prop :=
  ∀ᵐ x ∂ν, R x (@measurableAtom X G x) = 0 ∨ R x (@measurableAtom X G x) = 1

/-- Definitional unfolding of `IsAETrivialOnAtoms`. -/
theorem isAETrivialOnAtoms_def (R : Kernel X X) (ν : Measure X) (G : MeasurableSpace X) :
    IsAETrivialOnAtoms (mX := mX) R ν G ↔
      ∀ᵐ x ∂ν, R x (@measurableAtom X G x) = 0 ∨ R x (@measurableAtom X G x) = 1 :=
  Iff.rfl

/-- Predicate expressing that `G₀` is a `G`-atom: `G₀` is `G`-measurable, nonempty, and every
`G`-measurable set meeting `G₀` contains `G₀`. -/
def IsMeasurableAtom (G : MeasurableSpace X) (G₀ : Set X) : Prop :=
  MeasurableSet[G] G₀ ∧ G₀.Nonempty ∧ ∀ A : Set X, MeasurableSet[G] A → (A ∩ G₀).Nonempty →
    G₀ ⊆ A

omit mX in
/-- Definitional unfolding of `IsMeasurableAtom`. -/
theorem isMeasurableAtom_def (G : MeasurableSpace X) (G₀ : Set X) :
    IsMeasurableAtom G G₀ ↔
      MeasurableSet[G] G₀ ∧ G₀.Nonempty ∧
        ∀ A : Set X, MeasurableSet[G] A → (A ∩ G₀).Nonempty → G₀ ⊆ A :=
  Iff.rfl

/-- Predicate expressing that `R : Kernel X X` is a regular version of the conditional
distribution (r.c.d.) for `ν` given a sub-$\sigma$-algebra `G ≤ mX`:
1. `G ≤ mX`;
2. `x ↦ R x B` is `G`-measurable for every `mX`-measurable set `B` (`R.sigmaAlgebra ≤ G`);
3. `∫⁻ x in A, R x B ∂ν = ν (A ∩ B)` for all `A ∈ G` and `B ∈ mX`. -/
def IsRegCondDistrib (R : Kernel X X) (ν : Measure X) (G : MeasurableSpace X) : Prop :=
  G ≤ mX ∧ @Kernel.sigmaAlgebra X X mX mX R ≤ G ∧
    ∀ A B : Set X, MeasurableSet[G] A → MeasurableSet[mX] B →
      ∫⁻ x in A, R x B ∂ν = ν (A ∩ B)

/-- Definitional unfolding of `IsRegCondDistrib`. -/
theorem isRegCondDistrib_def (R : Kernel X X) (ν : Measure X) (G : MeasurableSpace X) :
    IsRegCondDistrib (mX := mX) R ν G ↔
      G ≤ mX ∧ @Kernel.sigmaAlgebra X X mX mX R ≤ G ∧
        ∀ A B : Set X, MeasurableSet[G] A → MeasurableSet[mX] B →
          ∫⁻ x in A, R x B ∂ν = ν (A ∩ B) :=
  Iff.rfl

end KernelProperties

section AtomAndProperLemmas

variable {X : Type*} {G : MeasurableSpace X} [mX : MeasurableSpace X]

/-- Equivalent formulation of `IsAEProper` using `Measure.dirac x A` when `G ≤ mX`. -/
theorem isAEProper_iff_dirac {R : Kernel X X} {ν : Measure X} (hm : G ≤ mX) :
    IsAEProper R ν G ↔
      ∃ F : Set X, MeasurableSet[G] F ∧ ν F = 1 ∧
        ∀ x ∈ F, ∀ A : Set X, MeasurableSet[G] A → R x A = Measure.dirac x A := by
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun x _ ↦ forall₂_congr fun A hA ↦ ?_
  rw [Measure.dirac_apply' x (hm A hA)]

/-- Everywhere properness in Mathlib's sense (`Kernel.IsProper`) for a Markov kernel implies
a.e. properness `(P)`. -/
theorem isAEProper_of_isProper {R : Kernel X X} [IsMarkovKernel R] {ν : Measure X}
    [IsProbabilityMeasure ν] (hm : G ≤ mX) (hR : R.sigmaAlgebra ≤ G)
    (h_prop : @Kernel.IsProper X G mX
      (@Kernel.mk X X G mX R
        (@Measure.measurable_of_measurable_coe X X mX G R fun _ hB ↦
          (R.measurable_apply_sigmaAlgebra hB).mono hR le_rfl))) :
    IsAEProper R ν G := by
  refine ⟨Set.univ, @MeasurableSet.univ X G, measure_univ, fun x _ A hA ↦ ?_⟩
  have h_eq := h_prop.inter_eq_indicator_mul hm (@MeasurableSet.univ X mX) hA x
  simpa only [Set.univ_inter, Kernel.coe_mk, measure_univ, mul_one] using h_eq

/-- Every kernel satisfying `(T)` w.r.t. `G` is a.e. trivial on `G`-atoms when `G ≤ mX`. -/
theorem IsAETotalOnAtoms.isAETrivialOnAtoms {R : Kernel X X} {ν : Measure X}
    [IsProbabilityMeasure ν] (hm : G ≤ mX) (hT : IsAETotalOnAtoms R ν G) :
    IsAETrivialOnAtoms R ν G := by
  obtain ⟨G₀, hG₀m, hG₀_one, h_atom⟩ := hT
  have h_ae : ∀ᵐ x ∂ν, x ∈ G₀ := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (hm G₀ hG₀m)).mpr hG₀_one
  filter_upwards [h_ae] with x hx
  exact Or.inr (h_atom x hx).2

omit mX in
/-- Characterization of `IsMeasurableAtom G G₀` as being a `G`-measurable `measurableAtom`. -/
theorem isMeasurableAtom_iff_eq_measurableAtom {G₀ : Set X} :
    IsMeasurableAtom G G₀ ↔ MeasurableSet[G] G₀ ∧ ∃ x ∈ G₀, G₀ = @measurableAtom X G x := by
  constructor
  · rintro ⟨hG₀, ⟨x, hx⟩, h_min⟩
    refine ⟨hG₀, x, hx, Subset.antisymm ?_ (@measurableAtom_subset X G G₀ x hG₀ hx)⟩
    intro y hy
    simp only [measurableAtom, mem_iInter]
    intro A hxA hA
    exact h_min A hA ⟨x, hxA, hx⟩ hy
  · rintro ⟨hG₀, x, _, rfl⟩
    refine ⟨hG₀, ⟨x, @mem_measurableAtom_self X G x⟩, fun A hA ⟨y, hyA, hy_atom⟩ ↦ ?_⟩
    have h_eq : @measurableAtom X G y = @measurableAtom X G x :=
      @measurableAtom_eq_of_mem X G y x hy_atom
    rw [← h_eq]
    exact @measurableAtom_subset X G A y hA hyA

/-- Condition `(T)` implies condition `(P)` for any Markov kernel whenever `G ≤ mX`. -/
theorem IsAETotalOnAtoms.isAEProper {R : Kernel X X} [IsMarkovKernel R]
    {ν : Measure X} (hm : G ≤ mX) (hT : IsAETotalOnAtoms R ν G) :
    IsAEProper R ν G := by
  obtain ⟨G₀, hG₀m, hG₀_one, h_atom⟩ := hT
  refine ⟨G₀, hG₀m, hG₀_one, fun x hx A hA ↦ ?_⟩
  by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA, Pi.one_apply]
    exact le_antisymm prob_le_one ((h_atom x hx).2 ▸
      measure_mono (@measurableAtom_subset X G A x hA hxA))
  · rw [indicator_of_notMem hxA]
    have h_sub : @measurableAtom X G x ⊆ Aᶜ :=
      @measurableAtom_subset X G Aᶜ x hA.compl hxA
    have h_compl_one : R x Aᶜ = 1 :=
      le_antisymm prob_le_one ((h_atom x hx).2 ▸ measure_mono h_sub)
    have h_cc : R x Aᶜᶜ = 0 := (prob_compl_eq_zero_iff (hm A hA).compl).mpr h_compl_one
    rwa [compl_compl] at h_cc

/-- Condition `(P)` implies condition `(T)` when `G ≤ mX` contains all its atoms on a
`G`-measurable full-measure witness `C`. -/
theorem IsAEProper.isAETotalOnAtoms_of_exists_measurableSet_atom {R : Kernel X X}
    {ν : Measure X} [IsProbabilityMeasure ν] (hm : G ≤ mX) (hP : IsAEProper R ν G)
    (h_atoms : ∃ C : Set X, MeasurableSet[G] C ∧ ν C = 1 ∧
      ∀ x ∈ C, MeasurableSet[G] (@measurableAtom X G x)) :
    IsAETotalOnAtoms R ν G := by
  obtain ⟨F, hFm, hF_one, hF_prop⟩ := hP
  obtain ⟨C, hCm, hC_one, hC_atoms⟩ := h_atoms
  have hFC_one : ν (F ∩ C) = 1 := by
    rw [← prob_compl_eq_zero_iff (hm _ (@MeasurableSet.inter X G _ _ hFm hCm)), compl_inter]
    exact measure_union_null ((prob_compl_eq_zero_iff (hm F hFm)).mpr hF_one)
      ((prob_compl_eq_zero_iff (hm C hCm)).mpr hC_one)
  refine ⟨F ∩ C, @MeasurableSet.inter X G _ _ hFm hCm, hFC_one, fun x hx ↦ ?_⟩
  have h_atom_meas : MeasurableSet[G] (@measurableAtom X G x) := hC_atoms x hx.2
  refine ⟨h_atom_meas, ?_⟩
  simpa [@mem_measurableAtom_self X G x] using hF_prop x hx.1 (@measurableAtom X G x) h_atom_meas

end AtomAndProperLemmas

section RegularConditionalDistributions

variable {X : Type*} {G : MeasurableSpace X} [mX : MeasurableSpace X]

/-- Characterization of `IsRegCondDistrib` matching conditions `(iii)`–`(iv)` of the paper. -/
theorem isRegCondDistrib_iff (R : Kernel X X) (ν : Measure X) :
    IsRegCondDistrib R ν G ↔
      G ≤ mX ∧
        (∀ B : Set X, MeasurableSet B → Measurable[G] fun x ↦ R x B) ∧
        ∀ A B : Set X, MeasurableSet[G] A → MeasurableSet B →
          ∫⁻ x in A, R x B ∂ν = ν (A ∩ B) := by
  rw [isRegCondDistrib_def, Kernel.sigmaAlgebra_le_iff]

/-- Conditioning sub-$\sigma$-algebra bound `G ≤ mX` for an r.c.d. -/
theorem IsRegCondDistrib.le {R : Kernel X X} {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) : G ≤ mX :=
  hR.1

/-- Kernel-generated sub-$\sigma$-algebra bound `R.sigmaAlgebra ≤ G` for an r.c.d. -/
theorem IsRegCondDistrib.sigmaAlgebra_le {R : Kernel X X} {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) : R.sigmaAlgebra ≤ G :=
  hR.2.1

/-- `G`-measurability of `x ↦ R x B` for an r.c.d. and `B ∈ mX`. -/
theorem IsRegCondDistrib.measurable {R : Kernel X X} {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) {B : Set X} (hB : MeasurableSet B) :
    Measurable[G] (fun x ↦ R x B) :=
  (R.measurable_apply_sigmaAlgebra hB).mono hR.sigmaAlgebra_le le_rfl

/-- Disintegration identity `∫⁻ x in A, R x B ∂ν = ν (A ∩ B)` for an r.c.d. -/
theorem IsRegCondDistrib.setLIntegral_eq {R : Kernel X X} {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) {A B : Set X} (hA : MeasurableSet[G] A)
    (hB : MeasurableSet B) :
    ∫⁻ x in A, R x B ∂ν = ν (A ∩ B) :=
  hR.2.2 A B hA hB

/-- Reindexing an r.c.d. given `G` along `R.sigmaAlgebra` preserves the r.c.d. property:
`R(·) = ν(· | σ(R))`. -/
theorem IsRegCondDistrib.toSigmaAlgebra {R : Kernel X X} {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) : IsRegCondDistrib R ν R.sigmaAlgebra :=
  ⟨R.sigmaAlgebra_le, le_rfl, fun _ _ hA hB ↦ hR.setLIntegral_eq (hR.sigmaAlgebra_le _ hA) hB⟩

/-- Tower property for `G`-measurable extended-nonnegative functions against an r.c.d. `R`:
`∫⁻ x, g x * R x B ∂ν = ∫⁻ x in B, g x ∂ν`. -/
theorem IsRegCondDistrib.lintegral_mul_eq_setLIntegral {R : Kernel X X} {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) {g : X → ℝ≥0∞}
    (hg : Measurable[G] g) {B : Set X} (hB : MeasurableSet B) :
    ∫⁻ x, g x * R x B ∂ν = ∫⁻ x in B, g x ∂ν := by
  refine @Measurable.ennreal_induction X G
      (fun f ↦ ∫⁻ x, f x * R x B ∂ν = ∫⁻ x in B, f x ∂ν) ?_ ?_ ?_ g hg
  · intro c s hs
    have hs_mX : MeasurableSet s := hR.le s hs
    have h_lhs : ∫⁻ x, s.indicator (fun _ ↦ c) x * R x B ∂ν = c * ∫⁻ x in s, R x B ∂ν := by
      have h_eq : (fun x ↦ s.indicator (fun _ ↦ c) x * R x B) =
          s.indicator (fun x ↦ c * R x B) := by
        ext x
        by_cases hx : x ∈ s <;> simp [hx]
      rw [h_eq, lintegral_indicator hs_mX, lintegral_const_mul _ (R.measurable_coe hB)]
    have h_rhs : ∫⁻ x in B, s.indicator (fun _ ↦ c) x ∂ν = c * ν (s ∩ B) := by
      rw [setLIntegral_indicator hs_mX, setLIntegral_const, inter_comm]
    rw [h_lhs, h_rhs, hR.setLIntegral_eq hs hB]
  · intro f₁ f₂ _ hf₁_m _ hf₁ hf₂
    have hf₁R : Measurable (fun x ↦ f₁ x * R x B) :=
      (hf₁_m.mono hR.le le_rfl).mul (R.measurable_coe hB)
    simp_rw [Pi.add_apply, add_mul]
    rw [lintegral_add_left hf₁R, lintegral_add_left (hf₁_m.mono hR.le le_rfl), hf₁, hf₂]
  · intro f hf_m hf_mono hf_ih
    have h_sup : (fun x ↦ ⨆ n, f n x * R x B) = fun x ↦ (⨆ n, f n x) * R x B := by
      ext x
      rw [ENNReal.iSup_mul]
    have h_mono : Monotone fun n x ↦ f n x * R x B := fun m n hmn x ↦
      mul_le_mul_left (hf_mono hmn x) (R x B)
    rw [← h_sup,
      lintegral_iSup (f := fun n x ↦ f n x * R x B)
        (fun n ↦ ((hf_m n).mono hR.le le_rfl).mul (R.measurable_coe hB)) h_mono,
      lintegral_iSup (f := f) (fun n ↦ (hf_m n).mono hR.le le_rfl) hf_mono]
    exact iSup_congr hf_ih

/-- Set-integral disintegration identity for any `mX`-measurable `h : X → ℝ≥0∞` against an r.c.d.
`R` over a `G`-measurable set `C`: `∫⁻ x in C, (∫⁻ y, h y ∂(R x)) ∂ν = ∫⁻ x in C, h x ∂ν`. -/
theorem IsRegCondDistrib.setLIntegral_lintegral_eq {R : Kernel X X} {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) {C : Set X} (hC : MeasurableSet[G] C)
    {h : X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x in C, (∫⁻ y, h y ∂(R x)) ∂ν = ∫⁻ x in C, h x ∂ν := by
  refine hh.ennreal_induction
      (motive := fun f ↦ ∫⁻ x in C, (∫⁻ y, f y ∂(R x)) ∂ν = ∫⁻ x in C, f x ∂ν) ?_ ?_ ?_
  · intro c B hB
    have h_in : (fun x ↦ ∫⁻ y, B.indicator (fun _ ↦ c) y ∂(R x)) = fun x ↦ c * R x B := by
      ext x
      rw [lintegral_indicator hB, lintegral_const]
      simp
    rw [h_in, lintegral_const_mul _ (R.measurable_coe hB), hR.setLIntegral_eq hC hB,
      setLIntegral_indicator hB, setLIntegral_const, inter_comm]
  · intro f₁ f₂ _ hf₁_m _ hf₁ hf₂
    have hf₁_int : Measurable fun x ↦ ∫⁻ y, f₁ y ∂(R x) :=
      (Measure.measurable_lintegral hf₁_m).comp R.measurable
    simp_rw [Pi.add_apply]
    have h_add : (fun x ↦ ∫⁻ y, f₁ y + f₂ y ∂(R x)) =
        fun x ↦ (∫⁻ y, f₁ y ∂(R x)) + ∫⁻ y, f₂ y ∂(R x) := by
      ext x
      exact lintegral_add_left hf₁_m _
    rw [h_add, lintegral_add_left hf₁_int, lintegral_add_left hf₁_m, hf₁, hf₂]
  · intro f hf_m hf_mono hf_ih
    have h_sup : (fun x ↦ ∫⁻ y, ⨆ n, f n y ∂(R x)) = fun x ↦ ⨆ n, ∫⁻ y, f n y ∂(R x) := by
      ext x
      exact lintegral_iSup hf_m hf_mono
    have h_mono : Monotone fun n x ↦ ∫⁻ y, f n y ∂(R x) := fun m n hmn x ↦
      lintegral_mono fun y ↦ hf_mono hmn y
    dsimp only
    rw [h_sup,
      lintegral_iSup (f := fun n x ↦ ∫⁻ y, f n y ∂(R x))
        (fun n ↦ (Measure.measurable_lintegral (hf_m n)).comp R.measurable) h_mono,
      lintegral_iSup (f := f) hf_m hf_mono]
    exact iSup_congr hf_ih

/-- Every r.c.d. `R` for `ν` given `G` satisfies `(R)` (reversibility w.r.t. `ν`). -/
theorem IsRegCondDistrib.isReversible {R : Kernel X X} {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) : R.IsReversible ν := by
  intro A B hA hB
  calc ∫⁻ x in A, R x B ∂ν
      = ∫⁻ x, R x B * R x A ∂ν := (hR.lintegral_mul_eq_setLIntegral (hR.measurable hB) hA).symm
    _ = ∫⁻ x, R x A * R x B ∂ν := by simp_rw [mul_comm]
    _ = ∫⁻ x in B, R x A ∂ν := hR.lintegral_mul_eq_setLIntegral (hR.measurable hA) hB

/-- Every r.c.d. Markov kernel `R` for `ν` given `G` satisfies `(S)` (stationarity w.r.t. `ν`). -/
theorem IsRegCondDistrib.invariant {R : Kernel X X} [IsMarkovKernel R] {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) : R.Invariant ν :=
  hR.isReversible.invariant

/-- For any r.c.d. `R` for `ν` given `G` and any fixed `A ∈ G`, `R x A = δ_x A` holds for
`ν`-a.e. `x` (where the null set may depend on `A`). -/
theorem IsRegCondDistrib.ae_apply_eq_indicator {R : Kernel X X}
    {ν : Measure X} [IsFiniteMeasure ν] (hR : IsRegCondDistrib R ν G)
    {A : Set X} (hA : MeasurableSet[G] A) :
    ∀ᵐ x ∂ν, R x A = A.indicator (1 : X → ℝ≥0∞) x := by
  have hA_mX : MeasurableSet A := hR.le A hA
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (R.measurable_coe hA_mX)
    (measurable_const.indicator hA_mX) fun C hC _ ↦ ?_
  calc ∫⁻ x in C, R x A ∂ν
      = ∫⁻ x in A, R x C ∂ν := hR.isReversible hC hA_mX
    _ = ν (A ∩ C) := hR.setLIntegral_eq hA hC
    _ = ∫⁻ x in C, A.indicator (1 : X → ℝ≥0∞) x ∂ν := by
        rw [setLIntegral_indicator hA_mX]
        simp

/-- Every r.c.d. Markov kernel on a countably generated space satisfies `(SR)`
(self-reversibility w.r.t. `ν`). -/
theorem IsRegCondDistrib.isSelfReversible {R : Kernel X X} [IsMarkovKernel R]
    [CountablyGenerated X] {ν : Measure X} [IsFiniteMeasure ν]
    (hR : IsRegCondDistrib R ν G) : IsSelfReversible R ν := by
  obtain ⟨𝒞, h𝒞_count, h𝒞_pi, h𝒞_univ, h𝒞_gen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := X)
  have h_pair : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞,
      ∀ᵐ x ∂ν, ∫⁻ y in A, R y B ∂(R x) = R x A * R x B := by
    intro A hA B hB
    have hA_m : MeasurableSet A := h𝒞_gen ▸ measurableSet_generateFrom hA
    have hB_m : MeasurableSet B := h𝒞_gen ▸ measurableSet_generateFrom hB
    have h_lhs_m : Measurable[G] (fun x ↦ ∫⁻ y in A, R y B ∂(R x)) := by
      have h_eq : (fun x ↦ ∫⁻ y in A, R y B ∂(R x)) =
          fun x ↦ ∫⁻ y, A.indicator (fun z ↦ R z B) y ∂(R x) := by
        ext x
        exact (lintegral_indicator hA_m _).symm
      rw [h_eq]
      exact (R.measurable_lintegral_sigmaAlgebra ((R.measurable_coe hB_m).indicator hA_m)).mono
        hR.sigmaAlgebra_le le_rfl
    have h_rhs_m : Measurable[G] (fun x ↦ R x A * R x B) :=
      (hR.measurable hA_m).mul (hR.measurable hB_m)
    have h_trim_eq : (fun x ↦ ∫⁻ y in A, R y B ∂(R x)) =ᵐ[ν.trim hR.le]
        fun x ↦ R x A * R x B := by
      refine @ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite X G (ν.trim hR.le) _ _ _
        h_lhs_m h_rhs_m fun C hC _ ↦ ?_
      rw [setLIntegral_trim hR.le h_lhs_m hC, setLIntegral_trim hR.le h_rhs_m hC]
      have h_lhs_rew : ∫⁻ x in C, (∫⁻ y in A, R y B ∂(R x)) ∂ν =
          ∫⁻ x in C, (∫⁻ y, A.indicator (fun z ↦ R z B) y ∂(R x)) ∂ν := by
        refine setLIntegral_congr_fun (hR.le C hC) fun x _ ↦ ?_
        exact (lintegral_indicator hA_m _).symm
      rw [h_lhs_rew, hR.setLIntegral_lintegral_eq hC ((R.measurable_coe hB_m).indicator hA_m)]
      calc ∫⁻ x in C, A.indicator (fun z ↦ R z B) x ∂ν
          = ∫⁻ x in A, C.indicator (fun z ↦ R z B) x ∂ν := by
              rw [setLIntegral_indicator hA_m, setLIntegral_indicator (hR.le C hC),
                inter_comm A C]
        _ = ∫⁻ x, C.indicator (fun z ↦ R z B) x * R x A ∂ν :=
              (hR.lintegral_mul_eq_setLIntegral ((hR.measurable hB_m).indicator hC) hA_m).symm
        _ = ∫⁻ x in C, R x B * R x A ∂ν := by
              rw [← lintegral_indicator (hR.le C hC)]
              refine lintegral_congr fun x ↦ ?_
              by_cases hx : x ∈ C <;> simp [hx]
        _ = ∫⁻ x in C, R x A * R x B ∂ν := by simp_rw [mul_comm]
    exact ae_of_ae_trim hR.le h_trim_eq
  have h_all : ∀ᵐ x ∂ν, ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, ∫⁻ y in A, R y B ∂(R x) = R x A * R x B := by
    rw [ae_ball_iff h𝒞_count]
    intro A hA
    rw [ae_ball_iff h𝒞_count]
    exact fun B hB ↦ h_pair A hA B hB
  filter_upwards [h_all] with x hx
  rw [isReversible_iff_map_swap_compProd]
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) 𝒞 𝒞) (fun _ ↦ Set.univ) ?_ ?_
      (iUnion_const _) (fun _ ↦ ⟨Set.univ, h𝒞_univ, Set.univ, h𝒞_univ, Set.univ_prod_univ⟩)
      (fun _ ↦ measure_ne_top _ _) ?_
  · exact (generateFrom_eq_prod h𝒞_gen.symm h𝒞_gen.symm
      ⟨fun _ ↦ Set.univ, fun _ ↦ h𝒞_univ, iUnion_const _⟩
      ⟨fun _ ↦ Set.univ, fun _ ↦ h𝒞_univ, iUnion_const _⟩).symm
  · exact h𝒞_pi.prod h𝒞_pi
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    have hA_m : MeasurableSet A := h𝒞_gen ▸ measurableSet_generateFrom hA
    have hB_m : MeasurableSet B := h𝒞_gen ▸ measurableSet_generateFrom hB
    rw [Measure.map_apply measurable_swap (hA_m.prod hB_m), Set.preimage_swap_prod,
      Measure.compProd_apply_prod hB_m hA_m, Measure.compProd_apply_prod hA_m hB_m,
      hx B hB A hA, hx A hA B hB, mul_comm]

/-- Every r.c.d. Markov kernel on a countably generated space satisfies `(SC)`. -/
theorem IsRegCondDistrib.isSelfCompatible {R : Kernel X X} [IsMarkovKernel R]
    [CountablyGenerated X] {ν : Measure X} [IsFiniteMeasure ν]
    (hR : IsRegCondDistrib R ν G) : IsSelfCompatible R ν :=
  hR.isSelfReversible.isSelfCompatible

/-- Canonical r.c.d. for a finite measure `ν` on a standard Borel space `X` given a
sub-$\sigma$-algebra `G ≤ mX`, constructed via Mathlib's `ProbabilityTheory.condExpKernel`. -/
noncomputable def canonicalRCD [StandardBorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (G : MeasurableSpace X) (hm : G ≤ mX) : @Kernel X X mX mX :=
  (@condExpKernel X mX _ ν _ G).comap id (measurable_id'' hm)

/-- Definitional unfolding of `canonicalRCD`. -/
theorem canonicalRCD_def [StandardBorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (hm : G ≤ mX) :
    canonicalRCD ν G hm = (@condExpKernel X mX _ ν _ G).comap id (measurable_id'' hm) := by
  rfl

/-- Pointwise evaluation of `canonicalRCD`. -/
@[simp]
theorem canonicalRCD_apply [StandardBorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (hm : G ≤ mX) (x : X) :
    canonicalRCD ν G hm x = @condExpKernel X mX _ ν _ G x := by
  rw [canonicalRCD_def, Kernel.comap_apply, id_eq]

/-- `canonicalRCD` is a Markov kernel. -/
instance instIsMarkovKernelCanonicalRCD [StandardBorelSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] (hm : G ≤ mX) :
    IsMarkovKernel (canonicalRCD ν G hm) := by
  rw [canonicalRCD_def]
  infer_instance

/-- On a standard Borel space, `canonicalRCD ν G hm` is an r.c.d. for `ν` given `G`. -/
theorem canonicalRCD_isRegCondDistrib [StandardBorelSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (hm : G ≤ mX) :
    IsRegCondDistrib (canonicalRCD ν G hm) ν G := by
  rw [isRegCondDistrib_iff]
  refine ⟨hm, fun B hB ↦ ?_, fun A B hA hB ↦ ?_⟩
  · simpa only [canonicalRCD_apply] using
      @measurable_condExpKernel X G mX _ ν _ B hB
  · have h_meas_G : Measurable[G] (fun x ↦ @condExpKernel X mX _ ν _ G x B) :=
      @measurable_condExpKernel X G mX _ ν _ B hB
    have h_eq : (fun x ↦ canonicalRCD ν G hm x B) =
        fun x ↦ @condExpKernel X mX _ ν _ G x B := by
      ext x
      simp
    rw [h_eq, ← @setLIntegral_trim X G mX ν hm _ h_meas_G A hA,
      ← Measure.compProd_apply_prod (mα := G) (mβ := mX) hA hB,
      @compProd_trim_condExpKernel X G mX _ ν _ hm]
    rw [Measure.map_apply (mα := mX) (mβ := G.prod mX) (f := Function.diag)
      ((measurable_id'' hm).prodMk measurable_id) (@MeasurableSet.prod X X G mX A B hA hB)]
    simp

/-- Every r.c.d. for a finite measure `ν` given `G` is `ν`-a.e. unique on any countably generated
space `X`. -/
theorem IsRegCondDistrib.ae_eq {R₁ R₂ : Kernel X X} [IsFiniteKernel R₁] [IsFiniteKernel R₂]
    [CountablyGenerated X] {ν : Measure X} [IsFiniteMeasure ν]
    (hR₁ : IsRegCondDistrib R₁ ν G) (hR₂ : IsRegCondDistrib R₂ ν G) :
    R₁ =ᵐ[ν] R₂ := by
  let K₁ : @Kernel X X G mX :=
    @Kernel.mk X X G mX R₁
      (@Measure.measurable_of_measurable_coe X X mX G R₁ fun _ hB ↦ hR₁.measurable hB)
  let K₂ : @Kernel X X G mX :=
    @Kernel.mk X X G mX R₂
      (@Measure.measurable_of_measurable_coe X X mX G R₂ fun _ hB ↦ hR₂.measurable hB)
  have hK₁_fin : @IsFiniteKernel X X G mX K₁ :=
    ⟨⟨R₁.bound, R₁.bound_lt_top, fun x ↦ R₁.measure_le_bound x Set.univ⟩⟩
  have hK₂_fin : @IsFiniteKernel X X G mX K₂ :=
    ⟨⟨R₂.bound, R₂.bound_lt_top, fun x ↦ R₂.measure_le_bound x Set.univ⟩⟩
  have h_fin_compProd :
      @IsFiniteMeasure (X × X) (G.prod mX) (@Measure.compProd X X G mX (ν.trim hR₁.le) K₁) := by
    refine ⟨?_⟩
    rw [← Set.univ_prod_univ,
      Measure.compProd_apply_prod (mα := G) (mβ := mX)
        (@MeasurableSet.univ X G) (@MeasurableSet.univ X mX)]
    have h_le : (∫⁻ x in Set.univ, K₁ x Set.univ ∂(ν.trim hR₁.le)) ≤
        ∫⁻ _ in Set.univ, R₁.bound ∂(ν.trim hR₁.le) :=
      setLIntegral_mono' (@MeasurableSet.univ X G) fun x _ ↦ R₁.measure_le_bound x Set.univ
    refine h_le.trans_lt ?_
    rw [setLIntegral_const, trim_measurableSet_eq hR₁.le (@MeasurableSet.univ X G)]
    exact ENNReal.mul_lt_top R₁.bound_lt_top (measure_lt_top ν Set.univ)
  have h_compProd :
      @Measure.compProd X X G mX (ν.trim hR₁.le) K₁ =
        @Measure.compProd X X G mX (ν.trim hR₁.le) K₂ := by
    refine @Measure.ext_prod X X G mX _ _ h_fin_compProd fun {A B} hA hB ↦ ?_
    have hK₁_ap : ∀ x, K₁ x B = R₁ x B := fun _ ↦ rfl
    have hK₂_ap : ∀ x, K₂ x B = R₂ x B := fun _ ↦ rfl
    rw [Measure.compProd_apply_prod (mα := G) (mβ := mX) hA hB,
      Measure.compProd_apply_prod (mα := G) (mβ := mX) hA hB]
    simp_rw [hK₁_ap, hK₂_ap]
    rw [@setLIntegral_trim X G mX ν hR₁.le _ (hR₁.measurable hB) A hA,
      @setLIntegral_trim X G mX ν hR₁.le _ (hR₂.measurable hB) A hA,
      hR₁.setLIntegral_eq hA hB, hR₂.setLIntegral_eq hA hB]
  exact ae_of_ae_trim hR₁.le (@Kernel.ae_eq_of_compProd_eq X X G mX (ν.trim hR₁.le) K₁ K₂ _
    _ hK₁_fin hK₂_fin h_compProd)

/-- Every r.c.d. for `ν` given `G` agrees `ν`-a.e. with `canonicalRCD ν G hm`. -/
theorem IsRegCondDistrib.ae_eq_canonicalRCD [StandardBorelSpace X] {R : Kernel X X}
    [IsFiniteKernel R] {ν : Measure X} [IsFiniteMeasure ν]
    (hR : IsRegCondDistrib R ν G) :
    R =ᵐ[ν] canonicalRCD ν G hR.le :=
  hR.ae_eq (canonicalRCD_isRegCondDistrib ν hR.le)

end RegularConditionalDistributions

end Papers.arxiv_2503_20489
