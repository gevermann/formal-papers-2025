module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter W. Glynn and Zeyu Zheng, "A Regeneration-based a Posteriori Error Bound for a Markov Chain
Stationary Distribution Truncation Algorithm", arXiv:2505.03157v1,
https://arxiv.org/abs/2505.03157v1. Original paper copyright (c) 2025 Peter W. Glynn and Zeyu Zheng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for Regenerative Truncation Error Bounds

Formalizes the canonical kernel-to-matrix bridge, taboo series, finite truncation operators,
stationary distribution truncation approximation, Lyapunov admissibility conditions, and
regenerative upper and lower bounds from Sections 1–2 of
`main.tex` (`arXiv:2505.03157`).

## Main declarations

* `Papers.«arxiv-2505.03157».transProb`: one-step transition probability `(κ x {y}).toReal`.
* `Papers.«arxiv-2505.03157».ComplSingleton`, `Papers.«arxiv-2505.03157».TruncInterior`:
  complement `S \ {z}` and finite truncated interior `A \ {z}`.
* `Papers.«arxiv-2505.03157».tabooMatrixPowENNReal`, `Papers.«arxiv-2505.03157».tabooVisitENNReal`,
  `Papers.«arxiv-2505.03157».tabooCycleSumENNReal`: taboo-matrix Neumann series on `S \ {z}`.
* `Papers.«arxiv-2505.03157».truncNu`, `Papers.«arxiv-2505.03157».truncRet`,
  `Papers.«arxiv-2505.03157».truncMatrix`, `Papers.«arxiv-2505.03157».truncInv`,
  `Papers.«arxiv-2505.03157».truncProb`, `Papers.«arxiv-2505.03157».truncMeasure`: finite
  truncation matrix, resolvent `(I - \tilde B)^{-1}`, and fixed-state truncation measure `\tilde π`.
* `Papers.«arxiv-2505.03157».truncBeta`, `Papers.«arxiv-2505.03157».truncDelta`,
  `Papers.«arxiv-2505.03157».kPrimeNorm`, `Papers.«arxiv-2505.03157».kappaLower`,
  `Papers.«arxiv-2505.03157».kappaUpper`, `Papers.«arxiv-2505.03157».kappaDelta₁`,
  `Papers.«arxiv-2505.03157».kappaDelta₂`: regenerative upper and lower bounds and error terms.
* `Papers.«arxiv-2505.03157».IsLyapunovAdmissible`: Lyapunov drift and exterior boundary
  conditions (`Assumption 1`).

## Source correspondence

* Sections 1–2 (`lines 224–503`), equations `(3)`–`(6)`, `(13)`–`(14)`, `(20)`, `(22)`,
  Assumption 1 (`\label{A1}`), and bound parameters for `(9)`–`(12)` and Theorems 1–2 of
  `main.tex` (`arXiv:2505.03157`).

## Formalization notes

* In `lines 442–461` and `496–500` (`\label{thm1}`, `\eqref{eq220}`, `\label{thm2}`), the
  direct exterior-exit contribution from `z` into `Aᶜ` (`h₁(z)` and `h₂(z)`) is omitted when
  `P(z, Aᶜ) > 0`; `kappaDelta₁`, `kappaDelta₂`, `kappaUpper`, and `kappaUpperTime` include
  `h₁(z)` and `h₂(z)` so the bounds hold universally and specialize to the paper's exact
  expression whenever `h₁(z) = h₂(z) = 0`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2505_03157

/-! ### 1. Subspaces, restrictions, and core norms -/

section PureSet

variable {S : Type*}

/-- Complement subspace `S' = S \ {z}` excluding the regeneration state `z`. -/
abbrev ComplSingleton (z : S) : Type _ := {x : S // x ≠ z}

/-- Truncated interior `A' = A \ {z}` excluding the regeneration state `z`. -/
abbrev TruncInterior (z : S) (A : Set S) : Type _ := {x : S // x ∈ A \ {z}}

/-- Restriction of a function `f : S → ℝ` to the truncated interior `A \ {z}`. -/
def truncRestrict (z : S) (A : Set S) (f : S → ℝ) : TruncInterior z A → ℝ :=
  fun x ↦ f x.1

/-- Definitional expansion of `truncRestrict`. -/
@[simp, grind =]
theorem truncRestrict_apply (z : S) (A : Set S) (f : S → ℝ) (x : TruncInterior z A) :
    truncRestrict z A f x = f x.1 := rfl

/-- Core `K'`-supremum norm `‖v‖_{K'} = max_{x ∈ A ∩ K \ {z}} |v x|` (equal to `0` when
`A ∩ K \ {z}` is empty). -/
noncomputable def kPrimeNorm (z : S) (A K : Set S) (v : TruncInterior z A → ℝ) : ℝ := by
  classical
  exact if {x : TruncInterior z A | x.1 ∈ K}.Nonempty then
    sSup ((fun x : TruncInterior z A ↦ |v x|) '' {x : TruncInterior z A | x.1 ∈ K})
  else 0

/-- When `K ⊆ A` and `K \ {z}` is nonempty, `kPrimeNorm` equals the supremum over `K \ {z}`. -/
theorem kPrimeNorm_eq_sSup (z : S) {A K : Set S} (hKA : K ⊆ A)
    (hne : (K \ {z}).Nonempty) (v : TruncInterior z A → ℝ) :
    kPrimeNorm z A K v =
      sSup ((fun x : TruncInterior z A ↦ |v x|) '' {x : TruncInterior z A | x.1 ∈ K}) := by
  classical
  obtain ⟨k, hkK, hkz⟩ := hne
  have hne' : {x : TruncInterior z A | x.1 ∈ K}.Nonempty :=
    ⟨⟨k, hKA hkK, hkz⟩, hkK⟩
  unfold kPrimeNorm
  exact ite_eq_left hne'

/-- When `A ∩ K \ {z}` is empty (for instance when `K = {z}`), `kPrimeNorm` equals `0`. -/
theorem kPrimeNorm_eq_zero_of_empty (z : S) {A K : Set S}
    (hempty : ¬ {x : TruncInterior z A | x.1 ∈ K}.Nonempty)
    (v : TruncInterior z A → ℝ) :
    kPrimeNorm z A K v = 0 := by
  classical
  unfold kPrimeNorm
  exact ite_eq_right hempty

/-- When `K ⊆ {z}`, `kPrimeNorm` equals `0`. -/
theorem kPrimeNorm_eq_zero_of_subset_singleton (z : S) {A K : Set S}
    (hKz : K ⊆ {z}) (v : TruncInterior z A → ℝ) :
    kPrimeNorm z A K v = 0 := by
  refine kPrimeNorm_eq_zero_of_empty z (fun ⟨x, hx⟩ ↦ x.2.2 (hKz hx)) v

/-- Every entry `|v x|` at `x ∈ K \ {z}` is bounded by `kPrimeNorm`. -/
theorem abs_le_kPrimeNorm (z : S) {A K : Set S} (hA : A.Finite)
    (v : TruncInterior z A → ℝ) {x : TruncInterior z A} (hx : x.1 ∈ K) :
    |v x| ≤ kPrimeNorm z A K v := by
  classical
  have hne : {x : TruncInterior z A | x.1 ∈ K}.Nonempty := ⟨x, hx⟩
  unfold kPrimeNorm
  rw [ite_eq_left hne]
  have _ : Finite (TruncInterior z A) := (hA.subset Set.sdiff_subset).to_subtype
  have hbdd : BddAbove ((fun y : TruncInterior z A ↦ |v y|) ''
      {y : TruncInterior z A | y.1 ∈ K}) :=
    (Set.Finite.image _ (Set.toFinite _)).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Nonnegativity of `kPrimeNorm`. -/
theorem kPrimeNorm_nonneg (z : S) (A K : Set S) (v : TruncInterior z A → ℝ) :
    0 ≤ kPrimeNorm z A K v := by
  classical
  unfold kPrimeNorm
  split_ifs with hne
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨y, _, rfl⟩
    exact abs_nonneg (v y)
  · exact le_rfl

/-- Monotonicity of `kPrimeNorm` for pointwise ordered nonnegative vectors `0 ≤ u ≤ v`. -/
theorem kPrimeNorm_mono (z : S) {A K : Set S} (hA : A.Finite)
    {u v : TruncInterior z A → ℝ} (hu : ∀ x, 0 ≤ u x) (huv : ∀ x, u x ≤ v x) :
    kPrimeNorm z A K u ≤ kPrimeNorm z A K v := by
  classical
  unfold kPrimeNorm
  split_ifs with hne
  · obtain ⟨x₀, hx₀⟩ := hne
    have _ : Finite (TruncInterior z A) := (hA.subset Set.sdiff_subset).to_subtype
    have hbdd : BddAbove ((fun y : TruncInterior z A ↦ |v y|) ''
        {y : TruncInterior z A | y.1 ∈ K}) :=
      (Set.Finite.image _ (Set.toFinite _)).bddAbove
    refine csSup_le ⟨|u x₀|, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hvx : 0 ≤ v x := (hu x).trans (huv x)
    calc |u x| = u x := abs_of_nonneg (hu x)
      _ ≤ v x := huv x
      _ = |v x| := (abs_of_nonneg hvx).symm
      _ ≤ sSup ((fun y : TruncInterior z A ↦ |v y|) ''
            {y : TruncInterior z A | y.1 ∈ K}) :=
          le_csSup hbdd ⟨x, hx, rfl⟩
  · exact le_rfl

end PureSet

/-! ### 2. Transition probability entries and taboo Neumann series on `S \ {z}` -/

section TransitionProb

variable {S : Type*} [MeasurableSpace S]

/-- One-step real transition entry `P(x, y) = (κ x {y}).toReal` extracted from a kernel
`κ : Kernel S S`. -/
noncomputable def transProb (κ : Kernel S S) (x y : S) : ℝ :=
  (κ x {y}).toReal

/-- Definitional expansion of `transProb`. -/
theorem transProb_def (κ : Kernel S S) (x y : S) :
    transProb κ x y = (κ x {y}).toReal := rfl

/-- Every transition probability entry `transProb κ x y` is nonnegative. -/
theorem transProb_nonneg (κ : Kernel S S) (x y : S) : 0 ≤ transProb κ x y :=
  ENNReal.toReal_nonneg

/-- For a Markov kernel `κ`, every entry `transProb κ x y` is at most `1`. -/
theorem transProb_le_one (κ : Kernel S S) [IsMarkovKernel κ] (x y : S) :
    transProb κ x y ≤ 1 := by
  rw [transProb_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

/-- For a Markov kernel `κ`, coercing `transProb κ x y` back to `ℝ≥0∞` recovers `κ x {y}`. -/
@[simp, grind =]
theorem ofReal_transProb (κ : Kernel S S) [IsMarkovKernel κ] (x y : S) :
    ENNReal.ofReal (transProb κ x y) = κ x {y} :=
  ENNReal.ofReal_toReal (measure_ne_top (κ x) {y})

/-- For a Markov kernel `κ` on a countable `[MeasurableSingletonClass S]` space, every row of
`transProb κ` is summable. -/
theorem summable_transProb (κ : Kernel S S) [IsMarkovKernel κ]
    [Countable S] [MeasurableSingletonClass S] (x : S) :
    Summable (transProb κ x) := by
  have hsum : ∑' y : S, κ x {y} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton (κ x) Set.univ MeasurableSet.univ
  exact ENNReal.summable_toReal (hsum ▸ ENNReal.one_ne_top)

/-- For a Markov kernel `κ` on a countable `[MeasurableSingletonClass S]` space, the row sum of
`transProb κ x` equals `1`. -/
theorem tsum_transProb_eq_one (κ : Kernel S S) [IsMarkovKernel κ]
    [Countable S] [MeasurableSingletonClass S] (x : S) :
    ∑' y : S, transProb κ x y = 1 := by
  have hs := summable_transProb κ x
  refine (ENNReal.ofReal_eq_one).mp ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (transProb_nonneg κ x) hs]
  simp_rw [ofReal_transProb]
  simpa only [Set.indicator_univ, measure_univ] using
    Measure.tsum_indicator_apply_singleton (κ x) Set.univ MeasurableSet.univ

/-- On a countable `[MeasurableSingletonClass S]` space, `transProb` recovers the input entries of
`P` whenever `0 ≤ P x y`. -/
@[simp, grind =]
theorem transProb_transitionKernelOfMatrix [Countable S] [MeasurableSingletonClass S]
    {P : S → S → ℝ} (x y : S) (hP : 0 ≤ P x y) :
    transProb (Kernel.transitionKernelOfMatrix P) x y = P x y := by
  rw [transProb_def, Kernel.transitionKernelOfMatrix_apply_singleton,
    ENNReal.toReal_ofReal hP]

end TransitionProb

section TabooSeries

variable {S : Type*} [MeasurableSpace S]

/-- `n`-th power `B^n(x, y)` of the taboo sub-stochastic kernel `B` restricted to `S \ {z}`,
valued in `ℝ≥0∞`. -/
noncomputable def tabooMatrixPowENNReal (κ : Kernel S S) (z : S) :
    ℕ → ComplSingleton z → ComplSingleton z → ℝ≥0∞
  | 0, x, y => by classical exact if x = y then 1 else 0
  | n + 1, x, y =>
      ∑' w : ComplSingleton z, tabooMatrixPowENNReal κ z n x w * κ w.1 {y.1}

/-- Base-case expansion for `tabooMatrixPowENNReal` at `n = 0`. -/
@[simp, grind =]
theorem tabooMatrixPowENNReal_zero (κ : Kernel S S) (z : S) (x y : ComplSingleton z) :
    tabooMatrixPowENNReal κ z 0 x y = by classical exact if x = y then 1 else 0 := rfl

/-- Step-case expansion for `tabooMatrixPowENNReal` at `n + 1`. -/
theorem tabooMatrixPowENNReal_succ (κ : Kernel S S) (z : S) (n : ℕ)
    (x y : ComplSingleton z) :
    tabooMatrixPowENNReal κ z (n + 1) x y =
      ∑' w : ComplSingleton z, tabooMatrixPowENNReal κ z n x w * κ w.1 {y.1} := rfl

/-- Taboo excursion series `(\nu \sum_{j=0}^\infty B^j)(y)` at `y ∈ S \ {z}` in `ℝ≥0∞`. -/
noncomputable def tabooVisitENNReal (κ : Kernel S S) (z : S) (y : ComplSingleton z) : ℝ≥0∞ :=
  ∑' j : ℕ, ∑' x : ComplSingleton z, κ z {x.1} * tabooMatrixPowENNReal κ z j x y

/-- Definitional expansion of `tabooVisitENNReal`. -/
theorem tabooVisitENNReal_def (κ : Kernel S S) (z : S) (y : ComplSingleton z) :
    tabooVisitENNReal κ z y =
      ∑' j : ℕ, ∑' x : ComplSingleton z, κ z {x.1} * tabooMatrixPowENNReal κ z j x y := rfl

/-- Total expected cycle cost `r(z) + \nu \sum_{j=0}^\infty B^j r` for nonnegative
`r : S → ℝ≥0∞`, valued in `ℝ≥0∞`. -/
noncomputable def tabooCycleSumENNReal (κ : Kernel S S) (z : S) (r : S → ℝ≥0∞) : ℝ≥0∞ :=
  r z + ∑' y : ComplSingleton z, tabooVisitENNReal κ z y * r y.1

/-- Definitional expansion of `tabooCycleSumENNReal`. -/
theorem tabooCycleSumENNReal_def (κ : Kernel S S) (z : S) (r : S → ℝ≥0∞) :
    tabooCycleSumENNReal κ z r =
      r z + ∑' y : ComplSingleton z, tabooVisitENNReal κ z y * r y.1 := rfl

end TabooSeries

/-! ### 3. Finite truncation vectors, resolvent `(I - \tilde B)^{-1}`, and `\tilde π` -/

section TruncationDefs

variable {S : Type*} [MeasurableSpace S]

/-- Truncated initial off-diagonal distribution vector `\tilde ν(x) = P(z, x)` on `A \ {z}`. -/
noncomputable def truncNu (κ : Kernel S S) (z : S) (A : Set S) :
    TruncInterior z A → ℝ :=
  fun x ↦ transProb κ z x.1

/-- Definitional expansion of `truncNu`. -/
@[simp, grind =]
theorem truncNu_apply (κ : Kernel S S) (z : S) (A : Set S) (x : TruncInterior z A) :
    truncNu κ z A x = transProb κ z x.1 := rfl

/-- Truncated return probability column vector `\tilde p(x) = P(x, z)` on `A \ {z}`. -/
noncomputable def truncRet (κ : Kernel S S) (z : S) (A : Set S) :
    TruncInterior z A → ℝ :=
  fun x ↦ transProb κ x.1 z

/-- Definitional expansion of `truncRet`. -/
@[simp, grind =]
theorem truncRet_apply (κ : Kernel S S) (z : S) (A : Set S) (x : TruncInterior z A) :
    truncRet κ z A x = transProb κ x.1 z := rfl

/-- Truncated transition submatrix `\tilde B(x, y) = P(x, y)` on `A \ {z}`. -/
noncomputable def truncMatrix (κ : Kernel S S) (z : S) (A : Set S) :
    Matrix (TruncInterior z A) (TruncInterior z A) ℝ :=
  fun x y ↦ transProb κ x.1 y.1

/-- Definitional expansion of `truncMatrix`. -/
@[simp, grind =]
theorem truncMatrix_apply (κ : Kernel S S) (z : S) (A : Set S)
    (x y : TruncInterior z A) :
    truncMatrix κ z A x y = transProb κ x.1 y.1 := rfl

/-- Entrywise nonnegativity of `truncMatrix`. -/
theorem truncMatrix_nonneg (κ : Kernel S S) (z : S) (A : Set S)
    (x y : TruncInterior z A) : 0 ≤ truncMatrix κ z A x y :=
  transProb_nonneg κ x.1 y.1

/-- Resolvent matrix `(I - \tilde B)^{-1}` on the finite subspace `A \ {z}`. -/
noncomputable def truncInv (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite) :
    Matrix (TruncInterior z A) (TruncInterior z A) ℝ :=
  let _ : Fintype (TruncInterior z A) := (hA.subset Set.sdiff_subset).fintype
  let _ : DecidableEq (TruncInterior z A) := Classical.decEq _
  (1 - truncMatrix κ z A)⁻¹

/-- Definitional equivalence between `truncInv` and `(1 - \tilde B)⁻¹` for any
`Fintype` and `DecidableEq` instances on `A \ {z}`. -/
theorem truncInv_eq_inv (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    [Fintype (TruncInterior z A)] [DecidableEq (TruncInterior z A)] :
    truncInv κ z hA = (1 - truncMatrix κ z A)⁻¹ := by
  classical
  unfold truncInv
  congr!

/-- Right matrix-vector product `((I - \tilde B)^{-1} v)(x)` on `A \ {z}`. -/
noncomputable def truncInvMulVec (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (v : TruncInterior z A → ℝ) (x : TruncInterior z A) : ℝ :=
  ∑' y : TruncInterior z A, truncInv κ z hA x y * v y

/-- Definitional expansion of `truncInvMulVec`. -/
theorem truncInvMulVec_def (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (v : TruncInterior z A → ℝ) (x : TruncInterior z A) :
    truncInvMulVec κ z hA v x = ∑' y : TruncInterior z A, truncInv κ z hA x y * v y := rfl

/-- Finite-sum formula for `truncInvMulVec` given any `Fintype` instance on `A \ {z}`. -/
theorem truncInvMulVec_eq_sum (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    [Fintype (TruncInterior z A)] (v : TruncInterior z A → ℝ) (x : TruncInterior z A) :
    truncInvMulVec κ z hA v x = ∑ y : TruncInterior z A, truncInv κ z hA x y * v y := by
  rw [truncInvMulVec_def, tsum_fintype]

/-- Matrix `mulVec` representation of `truncInvMulVec`. -/
theorem truncInvMulVec_eq_mulVec (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    [Fintype (TruncInterior z A)] [DecidableEq (TruncInterior z A)]
    (v : TruncInterior z A → ℝ) :
    truncInvMulVec κ z hA v = (1 - truncMatrix κ z A)⁻¹ *ᵥ v := by
  ext x
  rw [truncInvMulVec_eq_sum, truncInv_eq_inv]
  rfl

/-- Left row-vector-matrix product `(u (I - \tilde B)^{-1})(y)` on `A \ {z}`. -/
noncomputable def truncMulInvVec (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (u : TruncInterior z A → ℝ) (y : TruncInterior z A) : ℝ :=
  ∑' x : TruncInterior z A, u x * truncInv κ z hA x y

/-- Definitional expansion of `truncMulInvVec`. -/
theorem truncMulInvVec_def (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (u : TruncInterior z A → ℝ) (y : TruncInterior z A) :
    truncMulInvVec κ z hA u y = ∑' x : TruncInterior z A, u x * truncInv κ z hA x y := rfl

/-- Finite-sum formula for `truncMulInvVec` given any `Fintype` instance on `A \ {z}`. -/
theorem truncMulInvVec_eq_sum (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    [Fintype (TruncInterior z A)] (u : TruncInterior z A → ℝ) (y : TruncInterior z A) :
    truncMulInvVec κ z hA u y = ∑ x : TruncInterior z A, u x * truncInv κ z hA x y := by
  rw [truncMulInvVec_def, tsum_fintype]

/-- Matrix `vecMul` representation of `truncMulInvVec`. -/
theorem truncMulInvVec_eq_vecMul (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    [Fintype (TruncInterior z A)] [DecidableEq (TruncInterior z A)]
    (u : TruncInterior z A → ℝ) :
    truncMulInvVec κ z hA u = u ᵥ* (1 - truncMatrix κ z A)⁻¹ := by
  ext y
  rw [truncMulInvVec_eq_sum, truncInv_eq_inv]
  rfl

/-- Scalar bilinear form `\tilde ν (I - \tilde B)^{-1} v`. -/
noncomputable def truncNuInvMul (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (v : TruncInterior z A → ℝ) : ℝ :=
  ∑' x : TruncInterior z A, truncNu κ z A x * truncInvMulVec κ z hA v x

/-- Definitional expansion of `truncNuInvMul`. -/
theorem truncNuInvMul_def (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (v : TruncInterior z A → ℝ) :
    truncNuInvMul κ z hA v =
      ∑' x : TruncInterior z A, truncNu κ z A x * truncInvMulVec κ z hA v x := rfl

/-- Finite-sum identity `∑ x, \tilde ν(x) ((I - \tilde B)^{-1} v)(x) =
∑ y, (\tilde ν (I - \tilde B)^{-1})(y) v(y)`. -/
theorem truncNuInvMul_eq_sum_mulInvVec (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    [Fintype (TruncInterior z A)] (v : TruncInterior z A → ℝ) :
    truncNuInvMul κ z hA v =
      ∑ y : TruncInterior z A, truncMulInvVec κ z hA (truncNu κ z A) y * v y := by
  rw [truncNuInvMul_def, tsum_fintype]
  simp_rw [truncInvMulVec_eq_sum, truncMulInvVec_eq_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Additivity of `truncInvMulVec`. -/
theorem truncInvMulVec_add (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (u v : TruncInterior z A → ℝ) (x : TruncInterior z A) :
    truncInvMulVec κ z hA (fun y ↦ u y + v y) x =
      truncInvMulVec κ z hA u x + truncInvMulVec κ z hA v x := by
  let _ : Fintype (TruncInterior z A) := (hA.subset Set.sdiff_subset).fintype
  simp only [truncInvMulVec_eq_sum, mul_add, Finset.sum_add_distrib]

/-- Nonnegativity of `truncInvMulVec` when `truncInv` and `v` are entrywise nonnegative. -/
theorem truncInvMulVec_nonneg (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (hinv : ∀ x y, 0 ≤ truncInv κ z hA x y) {v : TruncInterior z A → ℝ} (hv : ∀ y, 0 ≤ v y)
    (x : TruncInterior z A) :
    0 ≤ truncInvMulVec κ z hA v x := by
  let _ : Fintype (TruncInterior z A) := (hA.subset Set.sdiff_subset).fintype
  rw [truncInvMulVec_eq_sum]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hinv x y) (hv y)

/-- Monotonicity of `truncInvMulVec` when `truncInv` is entrywise nonnegative. -/
theorem truncInvMulVec_mono (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (hinv : ∀ x y, 0 ≤ truncInv κ z hA x y) {u v : TruncInterior z A → ℝ}
    (huv : ∀ y, u y ≤ v y) (x : TruncInterior z A) :
    truncInvMulVec κ z hA u x ≤ truncInvMulVec κ z hA v x := by
  let _ : Fintype (TruncInterior z A) := (hA.subset Set.sdiff_subset).fintype
  simp only [truncInvMulVec_eq_sum]
  exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (huv y) (hinv x y)

/-- Nonnegativity of `truncNuInvMul` when `truncInv` and `v` are entrywise nonnegative. -/
theorem truncNuInvMul_nonneg (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (hinv : ∀ x y, 0 ≤ truncInv κ z hA x y) {v : TruncInterior z A → ℝ} (hv : ∀ y, 0 ≤ v y) :
    0 ≤ truncNuInvMul κ z hA v := by
  let _ : Fintype (TruncInterior z A) := (hA.subset Set.sdiff_subset).fintype
  rw [truncNuInvMul_def, tsum_fintype]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (transProb_nonneg κ z x.1) (truncInvMulVec_nonneg κ z hA hinv hv x)

/-- Monotonicity of `truncNuInvMul` when `truncInv` is entrywise nonnegative. -/
theorem truncNuInvMul_mono (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (hinv : ∀ x y, 0 ≤ truncInv κ z hA x y) {u v : TruncInterior z A → ℝ}
    (huv : ∀ y, u y ≤ v y) :
    truncNuInvMul κ z hA u ≤ truncNuInvMul κ z hA v := by
  let _ : Fintype (TruncInterior z A) := (hA.subset Set.sdiff_subset).fintype
  simp only [truncNuInvMul_def, tsum_fintype]
  exact Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (truncInvMulVec_mono κ z hA hinv huv x)
      (transProb_nonneg κ z x.1)

/-- Additivity of `truncNuInvMul`. -/
theorem truncNuInvMul_add (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (u v : TruncInterior z A → ℝ) :
    truncNuInvMul κ z hA (fun y ↦ u y + v y) =
      truncNuInvMul κ z hA u + truncNuInvMul κ z hA v := by
  let _ : Fintype (TruncInterior z A) := (hA.subset Set.sdiff_subset).fintype
  simp only [truncNuInvMul_def, tsum_fintype, truncInvMulVec_add, mul_add, Finset.sum_add_distrib]

/-- Normalization denominator `\utilde κ(e) = 1 + \tilde ν (I - \tilde B)^{-1} \tilde e`. -/
noncomputable def truncDenom (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite) : ℝ :=
  1 + truncNuInvMul κ z hA (fun _ ↦ 1)

/-- Definitional expansion of `truncDenom`. -/
theorem truncDenom_def (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite) :
    truncDenom κ z hA = 1 + truncNuInvMul κ z hA (fun _ ↦ 1) := rfl

/-- Truncated stationary probability `\tilde π(y)` supported on `A ∪ {z}`. -/
noncomputable def truncProb (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (y : S) : ℝ := by
  classical
  exact if hyz : y = z then (truncDenom κ z hA)⁻¹
    else if hyA : y ∈ A then
      truncMulInvVec κ z hA (truncNu κ z A) ⟨y, hyA, hyz⟩ / truncDenom κ z hA
    else 0

/-- Evaluation of `truncProb` at the regeneration state `z`. -/
@[simp, grind =]
theorem truncProb_self (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite) :
    truncProb κ z hA z = (truncDenom κ z hA)⁻¹ := by
  classical
  unfold truncProb
  exact dite_eq_left rfl

/-- Evaluation of `truncProb` at an interior state `y ∈ A \ {z}`. -/
theorem truncProb_of_mem_diff (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    {y : S} (hy : y ∈ A \ {z}) :
    truncProb κ z hA y =
      truncMulInvVec κ z hA (truncNu κ z A) ⟨y, hy⟩ / truncDenom κ z hA := by
  classical
  unfold truncProb
  have hyz : y ≠ z := hy.2
  rw [dite_eq_right hyz, dite_eq_left hy.1]

/-- Evaluation of `truncProb` outside `A` and away from `z`. -/
@[simp, grind =]
theorem truncProb_of_notMem (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    {y : S} (hyA : y ∉ A) (hyz : y ≠ z) :
    truncProb κ z hA y = 0 := by
  classical
  unfold truncProb
  rw [dite_eq_right hyz, dite_eq_right hyA]

/-- Evaluation of `truncProb` outside `A` when `z ∈ A`. -/
theorem truncProb_of_notMem_of_mem (κ : Kernel S S) {z : S} {A : Set S} (hA : A.Finite)
    (hzA : z ∈ A) {y : S} (hyA : y ∉ A) :
    truncProb κ z hA y = 0 :=
  truncProb_of_notMem κ z hA hyA fun heq ↦ hyA (heq ▸ hzA)

/-- Discrete measure `\tilde π` on `S` associated with `truncProb`. -/
noncomputable def truncMeasure (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite) :
    Measure S :=
  Measure.sum fun y : S ↦ ENNReal.ofReal (truncProb κ z hA y) • Measure.dirac y

/-- Definitional expansion of `truncMeasure`. -/
theorem truncMeasure_def (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite) :
    truncMeasure κ z hA =
      Measure.sum fun y : S ↦ ENNReal.ofReal (truncProb κ z hA y) • Measure.dirac y := rfl

/-- Singleton mass of `truncMeasure` on a `[MeasurableSingletonClass S]` space. -/
@[simp, grind =]
theorem truncMeasure_apply_singleton (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    [MeasurableSingletonClass S] (y : S) :
    truncMeasure κ z hA {y} = ENNReal.ofReal (truncProb κ z hA y) := by
  classical
  rw [truncMeasure, Measure.sum_apply _ (measurableSet_singleton y)]
  calc ∑' w : S, (ENNReal.ofReal (truncProb κ z hA w) • Measure.dirac w) {y}
      = ∑' w : S, if w = y then ENNReal.ofReal (truncProb κ z hA y) else 0 := by
        refine tsum_congr fun w ↦ ?_
        by_cases hw : w = y
        · subst hw; simp
        · simp [Measure.dirac_apply' _ (measurableSet_singleton y), hw]
    _ = ENNReal.ofReal (truncProb κ z hA y) := tsum_ite_eq y _

/-- On a `[MeasurableSingletonClass S]` space, `(truncMeasure κ z hA).real {y}` equals
`truncProb κ z hA y` whenever `0 ≤ truncProb κ z hA y`. -/
theorem truncMeasure_real_apply_singleton (κ : Kernel S S) (z : S) {A : Set S}
    (hA : A.Finite) [MeasurableSingletonClass S] {y : S} (hy : 0 ≤ truncProb κ z hA y) :
    (truncMeasure κ z hA).real {y} = truncProb κ z hA y := by
  rw [Measure.real, truncMeasure_apply_singleton, ENNReal.toReal_ofReal hy]

end TruncationDefs

/-! ### 4. Regenerative bounds, Assumption 1, and weighted total variation -/

section BoundsAndAssumption

variable {S : Type*} [MeasurableSpace S]

/-- Return-before-exit probability `\beta = P(z, z) + \tilde ν (I - \tilde B)^{-1} \tilde p`. -/
noncomputable def truncBeta (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite) : ℝ :=
  transProb κ z z + truncNuInvMul κ z hA (truncRet κ z A)

/-- Definitional expansion of `truncBeta`. -/
theorem truncBeta_def (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite) :
    truncBeta κ z hA = transProb κ z z + truncNuInvMul κ z hA (truncRet κ z A) := rfl

/-- Excursion return minimum `\delta = min_{x ∈ K'} ((I - \tilde B)^{-1} \tilde p)(x)`
over `A ∩ K \ {z}` (defined as `1` when `A ∩ K \ {z}` is empty). -/
noncomputable def truncDelta (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (K : Set S) : ℝ := by
  classical
  exact if {x : TruncInterior z A | x.1 ∈ K}.Nonempty then
    sInf ((fun x : TruncInterior z A ↦ truncInvMulVec κ z hA (truncRet κ z A) x) ''
      {x : TruncInterior z A | x.1 ∈ K})
  else 1

/-- When `K ⊆ A` and `K \ {z}` is nonempty, `truncDelta` equals `sInf` over `K'`. -/
theorem truncDelta_eq_sInf (κ : Kernel S S) (z : S) {A K : Set S} (hA : A.Finite)
    (hKA : K ⊆ A) (hne : (K \ {z}).Nonempty) :
    truncDelta κ z hA K =
      sInf ((fun x : TruncInterior z A ↦ truncInvMulVec κ z hA (truncRet κ z A) x) ''
        {x : TruncInterior z A | x.1 ∈ K}) := by
  classical
  obtain ⟨k, hkK, hkz⟩ := hne
  unfold truncDelta
  exact ite_eq_left ⟨⟨k, hKA hkK, hkz⟩, hkK⟩

/-- When `A ∩ K \ {z}` is empty (for instance when `K = {z}`), `truncDelta` equals `1`. -/
theorem truncDelta_eq_one_of_empty (κ : Kernel S S) (z : S) {A K : Set S} (hA : A.Finite)
    (hempty : ¬ {x : TruncInterior z A | x.1 ∈ K}.Nonempty) :
    truncDelta κ z hA K = 1 := by
  classical
  unfold truncDelta
  exact ite_eq_right hempty

/-- When `K ⊆ {z}`, `truncDelta` equals `1`. -/
theorem truncDelta_eq_one_of_subset_singleton (κ : Kernel S S) (z : S) {A K : Set S}
    (hA : A.Finite) (hKz : K ⊆ {z}) :
    truncDelta κ z hA K = 1 :=
  truncDelta_eq_one_of_empty κ z hA fun ⟨x, hx⟩ ↦ x.2.2 (hKz hx)

/-- Every state `x ∈ K'` satisfies `truncDelta ≤ ((I - \tilde B)^{-1} \tilde p)(x)`. -/
theorem truncDelta_le (κ : Kernel S S) (z : S) {A K : Set S} (hA : A.Finite)
    {x : TruncInterior z A} (hx : x.1 ∈ K) :
    truncDelta κ z hA K ≤ truncInvMulVec κ z hA (truncRet κ z A) x := by
  classical
  unfold truncDelta
  rw [ite_eq_left ⟨x, hx⟩]
  have _ : Finite (TruncInterior z A) := (hA.subset Set.sdiff_subset).to_subtype
  have hbdd : BddBelow ((fun y : TruncInterior z A ↦
      truncInvMulVec κ z hA (truncRet κ z A) y) '' {y : TruncInterior z A | y.1 ∈ K}) :=
    (Set.Finite.image _ (Set.toFinite _)).bddBelow
  exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- Lower bound `\utilde κ(r) = r(z) + \tilde ν (I - \tilde B)^{-1} \tilde r`. -/
noncomputable def kappaLower (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (r : S → ℝ) : ℝ :=
  r z + truncNuInvMul κ z hA (truncRestrict z A r)

/-- Definitional expansion of `kappaLower`. -/
theorem kappaLower_def (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite) (r : S → ℝ) :
    kappaLower κ z hA r = r z + truncNuInvMul κ z hA (truncRestrict z A r) := rfl

/-- Lower bound `\utilde κ(e) = 1 + \tilde ν (I - \tilde B)^{-1} \tilde e` (`= truncDenom`). -/
noncomputable def kappaLowerTime (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite) : ℝ :=
  kappaLower κ z hA (fun _ ↦ 1)

/-- `kappaLowerTime` equals `truncDenom`. -/
@[simp, grind =]
theorem kappaLowerTime_eq_truncDenom (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite) :
    kappaLowerTime κ z hA = truncDenom κ z hA := rfl

/-- Error increment `\Delta_1` for the cost `r`, including the direct exterior exit `h₁(z)`. -/
noncomputable def kappaDelta₁ (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (K : Set S) (r h₁ : S → ℝ) : ℝ :=
  h₁ z + truncNuInvMul κ z hA (truncRestrict z A h₁) +
    ((1 - truncBeta κ z hA) / truncDelta κ z hA K) *
      kPrimeNorm z A K (truncInvMulVec κ z hA fun x ↦ r x.1 + h₁ x.1)

/-- Definitional expansion of `kappaDelta₁`. -/
theorem kappaDelta₁_def (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (K : Set S) (r h₁ : S → ℝ) :
    kappaDelta₁ κ z hA K r h₁ =
      h₁ z + truncNuInvMul κ z hA (truncRestrict z A h₁) +
        ((1 - truncBeta κ z hA) / truncDelta κ z hA K) *
          kPrimeNorm z A K (truncInvMulVec κ z hA fun x ↦ r x.1 + h₁ x.1) := rfl

/-- Error increment `\Delta_2` for the return time `e`, including the direct exterior exit
`h₂(z)`. -/
noncomputable def kappaDelta₂ (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (K : Set S) (h₂ : S → ℝ) : ℝ :=
  kappaDelta₁ κ z hA K (fun _ ↦ 1) h₂

/-- Definitional expansion of `kappaDelta₂`. -/
theorem kappaDelta₂_def (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (K : Set S) (h₂ : S → ℝ) :
    kappaDelta₂ κ z hA K h₂ =
      h₂ z + truncNuInvMul κ z hA (truncRestrict z A h₂) +
        ((1 - truncBeta κ z hA) / truncDelta κ z hA K) *
          kPrimeNorm z A K (truncInvMulVec κ z hA fun x ↦ 1 + h₂ x.1) := rfl

/-- Upper bound `\tilde κ(r) = \utilde κ(r) + \Delta_1`. -/
noncomputable def kappaUpper (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (K : Set S) (r h₁ : S → ℝ) : ℝ :=
  kappaLower κ z hA r + kappaDelta₁ κ z hA K r h₁

/-- Definitional expansion of `kappaUpper`. -/
theorem kappaUpper_def (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (K : Set S) (r h₁ : S → ℝ) :
    kappaUpper κ z hA K r h₁ = kappaLower κ z hA r + kappaDelta₁ κ z hA K r h₁ := rfl

/-- Upper bound `\tilde κ(e) = \utilde κ(e) + \Delta_2`. -/
noncomputable def kappaUpperTime (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (K : Set S) (h₂ : S → ℝ) : ℝ :=
  kappaLowerTime κ z hA + kappaDelta₂ κ z hA K h₂

/-- Definitional expansion of `kappaUpperTime`. -/
theorem kappaUpperTime_def (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (K : Set S) (h₂ : S → ℝ) :
    kappaUpperTime κ z hA K h₂ = kappaLowerTime κ z hA + kappaDelta₂ κ z hA K h₂ := rfl

/-- Combined rational error bound
`(\utilde κ(r) \Delta_2 + \utilde κ(e) \Delta_1 + \Delta_1 \Delta_2) /
(\utilde κ(e) \tilde κ(e))`. -/
noncomputable def errorRatioBound (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (K : Set S) (r h₁ h₂ : S → ℝ) : ℝ :=
  (kappaLower κ z hA r * kappaDelta₂ κ z hA K h₂ +
      kappaLowerTime κ z hA * kappaDelta₁ κ z hA K r h₁ +
      kappaDelta₁ κ z hA K r h₁ * kappaDelta₂ κ z hA K h₂) /
    (kappaLowerTime κ z hA * kappaUpperTime κ z hA K h₂)

/-- Definitional expansion of `errorRatioBound`. -/
theorem errorRatioBound_def (κ : Kernel S S) (z : S) {A : Set S} (hA : A.Finite)
    (K : Set S) (r h₁ h₂ : S → ℝ) :
    errorRatioBound κ z hA K r h₁ h₂ =
      (kappaLower κ z hA r * kappaDelta₂ κ z hA K h₂ +
          kappaLowerTime κ z hA * kappaDelta₁ κ z hA K r h₁ +
          kappaDelta₁ κ z hA K r h₁ * kappaDelta₂ κ z hA K h₂) /
        (kappaLowerTime κ z hA * kappaUpperTime κ z hA K h₂) := rfl

/-- Lyapunov admissibility condition: finite core `K ⊆ A` containing `z` together with
nonnegative `r, g₁, g₂, h₁, h₂` satisfying summable Foster–Lyapunov drift bounds outside `K` for
costs `r` and `1` and summable exterior exit bounds `h₁, h₂` on `A`. -/
structure IsLyapunovAdmissible (κ : Kernel S S) (z : S) (A K : Set S)
    (r g₁ g₂ h₁ h₂ : S → ℝ) : Prop where
  /-- The truncation set `A` is finite. -/
  finite_trunc : A.Finite
  /-- The Lyapunov core set `K` is finite. -/
  finite_core : K.Finite
  /-- The regeneration state `z` lies in `K`. -/
  mem_core : z ∈ K
  /-- The core set `K` is contained in the truncation set `A`. -/
  core_subset : K ⊆ A
  /-- The cost function `r` is nonnegative everywhere. -/
  nonneg_cost : ∀ x, 0 ≤ r x
  /-- The first Lyapunov function `g₁` is nonnegative everywhere. -/
  nonneg_lyap₁ : ∀ x, 0 ≤ g₁ x
  /-- The second Lyapunov function `g₂` is nonnegative everywhere. -/
  nonneg_lyap₂ : ∀ x, 0 ≤ g₂ x
  /-- The exterior bound `h₁` is nonnegative everywhere. -/
  nonneg_ext₁ : ∀ x, 0 ≤ h₁ x
  /-- The exterior bound `h₂` is nonnegative everywhere. -/
  nonneg_ext₂ : ∀ x, 0 ≤ h₂ x
  /-- Summability of `∑_{y ∈ Kᶜ} P(x, y) g₁(y)` for `x ∉ K`. -/
  summable_drift₁ : ∀ x ∉ K, Summable (Kᶜ.indicator fun y ↦ transProb κ x y * g₁ y)
  /-- Cost-`r` drift inequality: `∑_{y ∈ Kᶜ} P(x, y) g₁(y) ≤ g₁(x) - r(x)` for `x ∉ K`. -/
  drift₁ : ∀ x ∉ K, ∑' y, Kᶜ.indicator (fun y ↦ transProb κ x y * g₁ y) y ≤ g₁ x - r x
  /-- Summability of `∑_{y ∈ Kᶜ} P(x, y) g₂(y)` for `x ∉ K`. -/
  summable_drift₂ : ∀ x ∉ K, Summable (Kᶜ.indicator fun y ↦ transProb κ x y * g₂ y)
  /-- Unit-step drift inequality: `∑_{y ∈ Kᶜ} P(x, y) g₂(y) ≤ g₂(x) - 1` for `x ∉ K`. -/
  drift₂ : ∀ x ∉ K, ∑' y, Kᶜ.indicator (fun y ↦ transProb κ x y * g₂ y) y ≤ g₂ x - 1
  /-- Summability of `∑_{y ∈ Aᶜ} P(x, y) g₁(y)` for `x ∈ A`. -/
  summable_ext₁ : ∀ x ∈ A, Summable (Aᶜ.indicator fun y ↦ transProb κ x y * g₁ y)
  /-- Exterior bound for `g₁` on `A`: `∑_{y ∈ Aᶜ} P(x, y) g₁(y) ≤ h₁(x)` for `x ∈ A`. -/
  ext₁ : ∀ x ∈ A, ∑' y, Aᶜ.indicator (fun y ↦ transProb κ x y * g₁ y) y ≤ h₁ x
  /-- Summability of `∑_{y ∈ Aᶜ} P(x, y) g₂(y)` for `x ∈ A`. -/
  summable_ext₂ : ∀ x ∈ A, Summable (Aᶜ.indicator fun y ↦ transProb κ x y * g₂ y)
  /-- Exterior bound for `g₂` on `A`: `∑_{y ∈ Aᶜ} P(x, y) g₂(y) ≤ h₂(x)` for `x ∈ A`. -/
  ext₂ : ∀ x ∈ A, ∑' y, Aᶜ.indicator (fun y ↦ transProb κ x y * g₂ y) y ≤ h₂ x

/-- Membership of `z` in `A` follows from `IsLyapunovAdmissible`. -/
theorem IsLyapunovAdmissible.mem_trunc {κ : Kernel S S} {z : S} {A K : Set S}
    {r g₁ g₂ h₁ h₂ : S → ℝ} (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂) :
    z ∈ A :=
  hadm.core_subset hadm.mem_core

/-- Monotonicity of Lyapunov admissibility with respect to smaller nonnegative costs
`0 ≤ w ≤ r`. -/
theorem IsLyapunovAdmissible.of_le_cost {κ : Kernel S S} {z : S} {A K : Set S}
    {r w g₁ g₂ h₁ h₂ : S → ℝ} (hadm : IsLyapunovAdmissible κ z A K r g₁ g₂ h₁ h₂)
    (hw0 : ∀ x, 0 ≤ w x) (hwr : ∀ x, w x ≤ r x) :
    IsLyapunovAdmissible κ z A K w g₁ g₂ h₁ h₂ :=
  { hadm with
    nonneg_cost := hw0
    drift₁ := fun x hx ↦ (hadm.drift₁ x hx).trans (sub_le_sub_left (hwr x) _) }

/-- For finite `K ⊆ A` with `z ∈ K`, nonnegative `r, g₁, h₁` satisfying `1 ≤ r x` outside `K`,
and summable drift and exterior bounds for `(g₁, h₁)`, `(g₁, h₁)` also serves as `(g₂, h₂)` in
`IsLyapunovAdmissible`. -/
theorem IsLyapunovAdmissible.same_lyapunov_of_one_le {κ : Kernel S S} {z : S} {A K : Set S}
    {r g₁ h₁ : S → ℝ} (hA : A.Finite) (hK : K.Finite) (hzK : z ∈ K) (hKA : K ⊆ A)
    (hr : ∀ x, 0 ≤ r x) (hr1 : ∀ x ∉ K, 1 ≤ r x)
    (hg₁ : ∀ x, 0 ≤ g₁ x) (hh₁ : ∀ x, 0 ≤ h₁ x)
    (hsd : ∀ x ∉ K, Summable (Kᶜ.indicator fun y ↦ transProb κ x y * g₁ y))
    (hd : ∀ x ∉ K, ∑' y, Kᶜ.indicator (fun y ↦ transProb κ x y * g₁ y) y ≤ g₁ x - r x)
    (hse : ∀ x ∈ A, Summable (Aᶜ.indicator fun y ↦ transProb κ x y * g₁ y))
    (he : ∀ x ∈ A, ∑' y, Aᶜ.indicator (fun y ↦ transProb κ x y * g₁ y) y ≤ h₁ x) :
    IsLyapunovAdmissible κ z A K r g₁ g₁ h₁ h₁ :=
  { finite_trunc := hA
    finite_core := hK
    mem_core := hzK
    core_subset := hKA
    nonneg_cost := hr
    nonneg_lyap₁ := hg₁
    nonneg_lyap₂ := hg₁
    nonneg_ext₁ := hh₁
    nonneg_ext₂ := hh₁
    summable_drift₁ := hsd
    drift₁ := hd
    summable_drift₂ := hsd
    drift₂ := fun x hx ↦ (hd x hx).trans (sub_le_sub_left (hr1 x hx) _)
    summable_ext₁ := hse
    ext₁ := he
    summable_ext₂ := hse
    ext₂ := he }

end BoundsAndAssumption

end Papers.arxiv_2505_03157
