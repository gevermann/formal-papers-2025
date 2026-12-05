module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ThermodynamicFormalism.ZdPressure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Core Definitions for Freezing Phase Transitions on `ℤ^d`-Subshifts

This module defines the paper-specific objects from Chazottes--Kucherenko--Quas (arXiv:2504.20881)
on top of the canonical `SymbolicDynamics.FullShift.Subshift` and `Dynamics` thermodynamic
formalism carriers:

## Main declarations

* `shiftDist`, `distToSubshift`, `shiftVar`, `potentialOfSeq`: the ultrametric
  $\mathrm{dist}(x, y) = 2^{-\min\{\|\mathbf{n}\|_\infty : x_{\mathbf{n}} \ne y_{\mathbf{n}}\}}$,
  distance to a subshift, $n$-th variation $\mathrm{var}_n(\phi)$, and distance-based potential
  $\phi(x) = -a_j$ for $\mathrm{dist}(x, X_0) = 2^{-j}$ (Section 3.1 and eq. (3.2)).
* `HasFreezingPhaseTransition`, `IsSmallestSubshiftContainingSupports`, `FreezesOn`,
  `HasFullSupport`, `IsAffineOn`: Definition 2.1 (`def:FPT`), Definition 2.4, full support on
  cylinders, and affinity on real intervals.
* `ZdInteraction`, `interactionSupNorm`, `IsInSpaceS`, `normS`, `IsInSpaceB`, `normB`,
  `potentialOfInteraction`, `spliceConfig`, `gibbsEnergy`, `gibbsPartitionFn`, `gibbsKernel`,
  `IsGibbsState`: shift-invariant finite-subset interactions, the Banach spaces $\mathcal{S}$ and
  $\mathcal{B}$ (eqs. `SmallBanachSpace` and `BigBanachSpace`), associated continuous potential,
  and DLR Gibbs states (Section 1.4 and Section 6.4).

## Source correspondence

* Section 1.4, Section 2.1 (`def:FPT`, Definition 2.4), Section 3.1, eq. (`eq:def_phi`),
  Remark (`SmallBanachSpace`, `BigBanachSpace`), and Section 6.4 (`DLR`) of `arXiv:2504.20881`.

## Formalization Notes

None in this definitions module.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal BigOperators

namespace Papers.arxiv_2504_20881

/-! ### 1. Shift Metric, Distance to Subshift, Variation, and Distance-Based Potentials -/

section MetricAndPotential

variable {A : Type*} {d : ℕ}

/-- First box radius `k : ℕ` where `x` and `y` disagree on `statBox d k = [-k, k]^d`. -/
def shiftDiffRadius (x y : (Fin d → ℤ) → A) : ℕ :=
  sInf {k : ℕ | ∃ v ∈ statBox d k, x v ≠ y v}

lemma shiftDiffRadius_def (x y : (Fin d → ℤ) → A) :
    shiftDiffRadius x y = sInf {k : ℕ | ∃ v ∈ statBox d k, x v ≠ y v} := by rfl

private lemma exists_statBox_ne {x y : (Fin d → ℤ) → A} (hne : x ≠ y) :
    ∃ k : ℕ, ∃ v ∈ statBox d k, x v ≠ y v := by
  have ⟨v, hv⟩ : ∃ v, x v ≠ y v := by
    by_contra h; push Not at h; exact hne (funext h)
  let k : ℕ := Finset.univ.sup fun i : Fin d ↦ (v i).natAbs
  refine ⟨k, v, mem_statBox_iff_abs_le.mpr fun i ↦ ?_, hv⟩
  have hle : (v i).natAbs ≤ k :=
    Finset.le_sup (f := fun i : Fin d ↦ (v i).natAbs) (Finset.mem_univ i)
  have habs : (|v i| : ℤ) = ((v i).natAbs : ℤ) := Int.abs_eq_natAbs (v i)
  rw [habs]
  exact_mod_cast hle

lemma shiftDiffRadius_mem {x y : (Fin d → ℤ) → A} (hne : x ≠ y) :
    ∃ v ∈ statBox d (shiftDiffRadius x y), x v ≠ y v :=
  Nat.sInf_mem (s := {k : ℕ | ∃ v ∈ statBox d k, x v ≠ y v}) (exists_statBox_ne hne)

lemma eq_on_statBox_of_lt_shiftDiffRadius {x y : (Fin d → ℤ) → A} {k : ℕ}
    (hk : k < shiftDiffRadius x y) :
    ∀ v ∈ statBox d k, x v = y v := by
  intro v hv
  by_contra hne
  exact not_le_of_gt hk (Nat.sInf_le ⟨v, hv, hne⟩)

lemma shiftDiffRadius_le_of_ne {x y : (Fin d → ℤ) → A} {k : ℕ} {v : Fin d → ℤ}
    (hv : v ∈ statBox d k) (hne : x v ≠ y v) :
    shiftDiffRadius x y ≤ k :=
  Nat.sInf_le ⟨v, hv, hne⟩

lemma shiftDiffRadius_symm (x y : (Fin d → ℤ) → A) :
    shiftDiffRadius x y = shiftDiffRadius y x := by
  simp only [shiftDiffRadius_def]
  congr 1; ext k
  exact exists_congr fun v ↦ and_congr_right fun _ ↦ ne_comm

/-- Standard ultrametric distance on `A^(ℤ^d)`: `shiftDist x y = 2 ^ (-n)` where
`n = min {‖v‖_∞ : x v ≠ y v}`, and `0` if `x = y`. -/
def shiftDist (x y : (Fin d → ℤ) → A) : ℝ :=
  by classical exact if x = y then 0 else (2 : ℝ) ^ (-(shiftDiffRadius x y : ℤ))

lemma shiftDist_def (x y : (Fin d → ℤ) → A) :
    shiftDist x y =
      (@ite _ (x = y) (Classical.propDecidable _) (0 : ℝ)
        ((2 : ℝ) ^ (-(shiftDiffRadius x y : ℤ)))) := by rfl

@[simp]
lemma shiftDist_self (x : (Fin d → ℤ) → A) : shiftDist x x = 0 := by
  simp [shiftDist_def]

lemma shiftDist_of_ne {x y : (Fin d → ℤ) → A} (hne : x ≠ y) :
    shiftDist x y = (2 : ℝ) ^ (-(shiftDiffRadius x y : ℤ)) := by
  simp [shiftDist_def, hne]

lemma shiftDist_nonneg (x y : (Fin d → ℤ) → A) : 0 ≤ shiftDist x y := by
  by_cases h : x = y
  · simp [h]
  · rw [shiftDist_of_ne h]; positivity

lemma shiftDist_pos_of_ne {x y : (Fin d → ℤ) → A} (hne : x ≠ y) : 0 < shiftDist x y := by
  rw [shiftDist_of_ne hne]; positivity

@[simp]
lemma shiftDist_eq_zero_iff {x y : (Fin d → ℤ) → A} : shiftDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    exact (shiftDist_pos_of_ne hne).ne' h
  · rintro rfl; exact shiftDist_self x

lemma shiftDist_symm (x y : (Fin d → ℤ) → A) : shiftDist x y = shiftDist y x := by
  by_cases h : x = y
  · simp [h]
  · rw [shiftDist_of_ne h, shiftDist_of_ne (Ne.symm h), shiftDiffRadius_symm]

lemma shiftDist_le_one (x y : (Fin d → ℤ) → A) : shiftDist x y ≤ 1 := by
  by_cases h : x = y
  · simp [h]
  · rw [shiftDist_of_ne h]
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

lemma shiftDist_le_of_eq_on_statBox {x y : (Fin d → ℤ) → A} {n : ℕ}
    (heq : ∀ v ∈ statBox d n, x v = y v) :
    shiftDist x y ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
  by_cases h : x = y
  · rw [h, shiftDist_self]; positivity
  · rw [shiftDist_of_ne h]
    have hlt : n < shiftDiffRadius x y := by
      by_contra hle
      push Not at hle
      obtain ⟨v, hv, hne⟩ := shiftDiffRadius_mem h
      exact hne (heq v (statBox_mono hle hv))
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)

lemma zpow_le_shiftDist_of_ne_on_statBox {x y : (Fin d → ℤ) → A} {k : ℕ}
    {v : Fin d → ℤ} (hv : v ∈ statBox d k) (hne : x v ≠ y v) :
    (2 : ℝ) ^ (-(k : ℤ)) ≤ shiftDist x y := by
  have hxy : x ≠ y := fun h ↦ hne (congrFun h v)
  rw [shiftDist_of_ne hxy]
  exact zpow_le_zpow_right₀ (by norm_num) (by have := shiftDiffRadius_le_of_ne hv hne; omega)

/-- Distance from `x` to a subshift `X₀`: `distToSubshift X₀ x = inf_{y ∈ X₀} shiftDist x y`. -/
def distToSubshift [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (x : (Fin d → ℤ) → A) : ℝ :=
  sInf (shiftDist x '' X₀.carrier)

lemma distToSubshift_def [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (x : (Fin d → ℤ) → A) :
    distToSubshift X₀ x = sInf (shiftDist x '' X₀.carrier) := by rfl

lemma distToSubshift_bddBelow [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (x : (Fin d → ℤ) → A) :
    BddBelow (shiftDist x '' X₀.carrier) :=
  ⟨0, by rintro _ ⟨y, _, rfl⟩; exact shiftDist_nonneg x y⟩

lemma distToSubshift_nonneg [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (x : (Fin d → ℤ) → A) :
    0 ≤ distToSubshift X₀ x :=
  Real.sInf_nonneg fun _ ⟨y, _, hy⟩ ↦ hy ▸ shiftDist_nonneg x y

lemma distToSubshift_le_shiftDist [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    {x y : (Fin d → ℤ) → A} (hy : y ∈ X₀.carrier) :
    distToSubshift X₀ x ≤ shiftDist x y :=
  csInf_le (distToSubshift_bddBelow X₀ x) ⟨y, hy, rfl⟩

lemma distToSubshift_le_one [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    (hX₀ : X₀.carrier.Nonempty) (x : (Fin d → ℤ) → A) :
    distToSubshift X₀ x ≤ 1 := by
  obtain ⟨y, hy⟩ := hX₀
  exact (distToSubshift_le_shiftDist hy).trans (shiftDist_le_one x y)

lemma distToSubshift_eq_zero_of_mem [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    {x : (Fin d → ℤ) → A} (hx : x ∈ X₀.carrier) :
    distToSubshift X₀ x = 0 :=
  le_antisymm ((distToSubshift_le_shiftDist hx).trans_eq (shiftDist_self x))
    (distToSubshift_nonneg X₀ x)

lemma exists_statBox_not_mem_zdBoxPatterns [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} {x : (Fin d → ℤ) → A} (hx : x ∉ X₀.carrier) :
    ∃ k : ℕ, (fun v : statBox d k ↦ x v.1) ∉ zdBoxPatterns X₀.carrier (statBox d k) := by
  have hopen : IsOpen X₀.carrierᶜ := X₀.isClosed.isOpen_compl
  rw [isOpen_pi_iff] at hopen
  obtain ⟨I, u, hu, hsub⟩ := hopen x hx
  let k : ℕ := I.sup fun v ↦ Finset.univ.sup fun i : Fin d ↦ (v i).natAbs
  refine ⟨k, fun hmem ↦ ?_⟩
  obtain ⟨y, hyX, hyx⟩ := mem_zdBoxPatterns.mp hmem
  have hyI : y ∈ Set.pi (I : Set (Fin d → ℤ)) u := by
    intro v hvI
    have hv_box : v ∈ statBox d k := mem_statBox_iff_abs_le.mpr fun i ↦ by
      have h1 : (v i).natAbs ≤ Finset.univ.sup fun j : Fin d ↦ (v j).natAbs :=
        Finset.le_sup (f := fun j : Fin d ↦ (v j).natAbs) (Finset.mem_univ i)
      have h2 : (Finset.univ.sup fun j : Fin d ↦ (v j).natAbs) ≤ k :=
        Finset.le_sup (f := fun w ↦ Finset.univ.sup fun j : Fin d ↦ (w j).natAbs) hvI
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans h2
    rw [hyx ⟨v, hv_box⟩]
    exact (hu v hvI).2
  exact hsub hyI hyX

/-- First radius `k : ℕ` where `x|_{statBox d k}` fails to lie in `zdBoxPatterns X₀.carrier`. -/
def subshiftBadRadius [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (x : (Fin d → ℤ) → A) : ℕ :=
  sInf {k : ℕ | (fun v : statBox d k ↦ x v.1) ∉ zdBoxPatterns X₀.carrier (statBox d k)}

lemma subshiftBadRadius_def [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (x : (Fin d → ℤ) → A) :
    subshiftBadRadius X₀ x =
      sInf {k : ℕ |
        (fun v : statBox d k ↦ x v.1) ∉ zdBoxPatterns X₀.carrier (statBox d k)} := by rfl

lemma subshiftBadRadius_not_mem [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} {x : (Fin d → ℤ) → A} (hx : x ∉ X₀.carrier) :
    (fun v : statBox d (subshiftBadRadius X₀ x) ↦ x v.1) ∉
      zdBoxPatterns X₀.carrier (statBox d (subshiftBadRadius X₀ x)) :=
  Nat.sInf_mem
    (s := {k : ℕ | (fun v : statBox d k ↦ x v.1) ∉ zdBoxPatterns X₀.carrier (statBox d k)})
    (exists_statBox_not_mem_zdBoxPatterns hx)

lemma mem_zdBoxPatterns_of_lt_subshiftBadRadius [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} {x : (Fin d → ℤ) → A} {k : ℕ}
    (hk : k < subshiftBadRadius X₀ x) :
    (fun v : statBox d k ↦ x v.1) ∈ zdBoxPatterns X₀.carrier (statBox d k) := by
  by_contra hnot
  exact not_le_of_gt hk (Nat.sInf_le hnot)

lemma subshiftBadRadius_le_of_not_mem [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} {x : (Fin d → ℤ) → A} {k : ℕ}
    (hnot : (fun v : statBox d k ↦ x v.1) ∉ zdBoxPatterns X₀.carrier (statBox d k)) :
    subshiftBadRadius X₀ x ≤ k :=
  Nat.sInf_le hnot

lemma distToSubshift_eq_zpow_subshiftBadRadius [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty)
    {x : (Fin d → ℤ) → A} (hx : x ∉ X₀.carrier) :
    distToSubshift X₀ x = (2 : ℝ) ^ (-(subshiftBadRadius X₀ x : ℤ)) := by
  set j := subshiftBadRadius X₀ x
  refine le_antisymm ?_ ?_
  · cases hj : j with
    | zero =>
      simpa using distToSubshift_le_one hX₀ x
    | succ m =>
      have hm_lt : m < subshiftBadRadius X₀ x := by omega
      obtain ⟨y, hyX, hyx⟩ := mem_zdBoxPatterns.mp (mem_zdBoxPatterns_of_lt_subshiftBadRadius hm_lt)
      exact (distToSubshift_le_shiftDist hyX).trans
        (shiftDist_le_of_eq_on_statBox fun v hv ↦ (hyx ⟨v, hv⟩).symm)
  · refine le_csInf (hX₀.image (shiftDist x)) ?_
    rintro _ ⟨y, hyX, rfl⟩
    have hnot : (fun v : statBox d j ↦ x v.1) ∉ zdBoxPatterns X₀.carrier (statBox d j) :=
      subshiftBadRadius_not_mem hx
    have hdiff : ∃ v ∈ statBox d j, x v ≠ y v := by
      by_contra hall
      push Not at hall
      exact hnot (mem_zdBoxPatterns.mpr ⟨y, hyX, fun v ↦ (hall v.1 v.2).symm⟩)
    obtain ⟨v, hv, hne⟩ := hdiff
    exact zpow_le_shiftDist_of_ne_on_statBox hv hne

lemma distToSubshift_eq_zero_iff [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty) {x : (Fin d → ℤ) → A} :
    distToSubshift X₀ x = 0 ↔ x ∈ X₀.carrier := by
  refine ⟨fun h ↦ ?_, distToSubshift_eq_zero_of_mem⟩
  by_contra hx
  rw [distToSubshift_eq_zpow_subshiftBadRadius hX₀ hx] at h
  exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne' h

lemma distToSubshift_eq_zpow_iff [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty)
    {x : (Fin d → ℤ) → A} (hx : x ∉ X₀.carrier) (j : ℕ) :
    distToSubshift X₀ x = (2 : ℝ) ^ (-(j : ℤ)) ↔ subshiftBadRadius X₀ x = j := by
  rw [distToSubshift_eq_zpow_subshiftBadRadius hX₀ hx]
  constructor
  · intro h
    have hinj := zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2) |>.injective h
    omega
  · rintro rfl; rfl

lemma zpow_le_distToSubshift_iff [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty)
    (x : (Fin d → ℤ) → A) (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℤ)) ≤ distToSubshift X₀ x ↔
      (fun v : statBox d k ↦ x v.1) ∉ zdBoxPatterns X₀.carrier (statBox d k) := by
  by_cases hx : x ∈ X₀.carrier
  · rw [distToSubshift_eq_zero_of_mem hx]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := zpow_pos (by norm_num) _
    exact ⟨fun h ↦ absurd h (not_le_of_gt hpos),
      fun h ↦ absurd (mem_zdBoxPatterns.mpr ⟨x, hx, fun _ ↦ rfl⟩) h⟩
  · rw [distToSubshift_eq_zpow_subshiftBadRadius hX₀ hx]
    constructor
    · intro hle hmem
      have hrad : subshiftBadRadius X₀ x ≤ k := by
        have h := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hle
        omega
      obtain ⟨y, hyX, hyx⟩ := mem_zdBoxPatterns.mp hmem
      exact subshiftBadRadius_not_mem hx
        (mem_zdBoxPatterns.mpr ⟨y, hyX, fun v ↦ hyx ⟨v.1, statBox_mono hrad v.2⟩⟩)
    · intro hnot
      have hrad : subshiftBadRadius X₀ x ≤ k := subshiftBadRadius_le_of_not_mem hnot
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The `n`-th variation `var_n(φ) = sup { |φ(x) - φ(y)| : x|_{statBox d n} = y|_{statBox d n} }`
of a potential `φ : A^(ℤ^d) → ℝ` (Section 3.1). -/
def shiftVar (φ : ((Fin d → ℤ) → A) → ℝ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x y : (Fin d → ℤ) → A, (∀ v ∈ statBox d n, x v = y v) ∧ r = |φ x - φ y|}

lemma shiftVar_def (φ : ((Fin d → ℤ) → A) → ℝ) (n : ℕ) :
    shiftVar φ n =
      sSup {r : ℝ | ∃ x y : (Fin d → ℤ) → A, (∀ v ∈ statBox d n, x v = y v) ∧ r = |φ x - φ y|} :=
  by rfl

lemma shiftVar_bddAbove_of_continuous [Finite A] [TopologicalSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) (n : ℕ) :
    BddAbove {r : ℝ | ∃ x y : (Fin d → ℤ) → A,
      (∀ v ∈ statBox d n, x v = y v) ∧ r = |φ x - φ y|} := by
  let f : BoundedContinuousFunction ((Fin d → ℤ) → A) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩
  refine ⟨2 * ‖f‖, ?_⟩
  rintro _ ⟨x, y, -, rfl⟩
  have hx : |φ x| ≤ ‖f‖ := by
    simpa [f, Real.norm_eq_abs] using f.norm_coe_le_norm x
  have hy : |φ y| ≤ ‖f‖ := by
    simpa [f, Real.norm_eq_abs] using f.norm_coe_le_norm y
  calc
    |φ x - φ y| ≤ |φ x| + |φ y| := abs_sub _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add hx hy
    _ = 2 * ‖f‖ := by ring

lemma shiftVar_nonneg [Nonempty A] (φ : ((Fin d → ℤ) → A) → ℝ) (n : ℕ) :
    0 ≤ shiftVar φ n := by
  by_cases hbdd : BddAbove {r : ℝ | ∃ x y : (Fin d → ℤ) → A,
      (∀ v ∈ statBox d n, x v = y v) ∧ r = |φ x - φ y|}
  · obtain ⟨a⟩ := ‹Nonempty A›
    exact le_csSup hbdd ⟨fun _ ↦ a, fun _ ↦ a, fun _ _ ↦ rfl, by simp⟩
  · rw [shiftVar_def, Real.sSup_of_not_bddAbove hbdd]

lemma abs_sub_le_shiftVar [Finite A] [TopologicalSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) {n : ℕ}
    {x y : (Fin d → ℤ) → A} (heq : ∀ v ∈ statBox d n, x v = y v) :
    |φ x - φ y| ≤ shiftVar φ n :=
  le_csSup (shiftVar_bddAbove_of_continuous hφ n) ⟨x, y, heq, rfl⟩

lemma shiftVar_le_of_forall [Nonempty A] {φ : ((Fin d → ℤ) → A) → ℝ} {n : ℕ} {C : ℝ}
    (hC : ∀ x y, (∀ v ∈ statBox d n, x v = y v) → |φ x - φ y| ≤ C) :
    shiftVar φ n ≤ C := by
  obtain ⟨a⟩ := ‹Nonempty A›
  refine csSup_le ⟨0, fun _ ↦ a, fun _ ↦ a, fun _ _ ↦ rfl, by simp⟩ ?_
  rintro _ ⟨x, y, heq, rfl⟩
  exact hC x y heq

lemma shiftVar_antitone [Finite A] [Nonempty A] [TopologicalSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) :
    Antitone (shiftVar φ) := by
  intro m n hmn
  exact shiftVar_le_of_forall fun x y heq ↦
    abs_sub_le_shiftVar hφ fun v hv ↦ heq v (statBox_mono hmn hv)

lemma shiftVar_smul [Finite A] [Nonempty A] [TopologicalSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} (hφ : Continuous φ) (β : ℝ) (n : ℕ) :
    shiftVar (fun x ↦ β * φ x) n = |β| * shiftVar φ n := by
  have hβφ : Continuous (fun x ↦ β * φ x) := continuous_const.mul hφ
  refine le_antisymm ?_ ?_
  · refine shiftVar_le_of_forall fun x y heq ↦ ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_shiftVar hφ heq) (abs_nonneg β)
  · by_cases hβ : β = 0
    · simp [hβ, shiftVar_nonneg]
    · have hβpos : 0 < |β| := abs_pos.mpr hβ
      rw [← le_div_iff₀' hβpos]
      refine shiftVar_le_of_forall fun x y heq ↦ ?_
      rw [le_div_iff₀' hβpos, ← abs_mul, mul_sub]
      exact abs_sub_le_shiftVar hβφ heq

/-- Distance-based potential associated with a proper subshift `X₀` and positive decreasing
sequence `a : ℕ → ℝ` (eq. `eq:def_phi`): `0` on `X₀` and `-a j` when
`distToSubshift X₀ x = 2 ^ (-j)`. -/
def potentialOfSeq [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (a : ℕ → ℝ) (x : (Fin d → ℤ) → A) : ℝ :=
  by classical exact if x ∈ X₀.carrier then 0 else -a (subshiftBadRadius X₀ x)

lemma potentialOfSeq_def [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (a : ℕ → ℝ) (x : (Fin d → ℤ) → A) :
    potentialOfSeq X₀ a x =
      @ite _ (x ∈ X₀.carrier) (Classical.propDecidable _) (0 : ℝ)
        (-a (subshiftBadRadius X₀ x)) := by rfl

lemma potentialOfSeq_eq_zero_of_mem [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    {a : ℕ → ℝ} {x : (Fin d → ℤ) → A} (hx : x ∈ X₀.carrier) :
    potentialOfSeq X₀ a x = 0 := by
  simp [potentialOfSeq_def, hx]

lemma potentialOfSeq_of_not_mem [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    {a : ℕ → ℝ} {x : (Fin d → ℤ) → A} (hx : x ∉ X₀.carrier) :
    potentialOfSeq X₀ a x = -a (subshiftBadRadius X₀ x) := by
  simp [potentialOfSeq_def, hx]

lemma potentialOfSeq_eq_neg_of_dist [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} (hX₀ : X₀.carrier.Nonempty)
    {a : ℕ → ℝ} {x : (Fin d → ℤ) → A} (hx : x ∉ X₀.carrier) {j : ℕ}
    (hdist : distToSubshift X₀ x = (2 : ℝ) ^ (-(j : ℤ))) :
    potentialOfSeq X₀ a x = -a j := by
  rw [potentialOfSeq_of_not_mem hx, (distToSubshift_eq_zpow_iff hX₀ hx j).mp hdist]

lemma potentialOfSeq_neg_of_not_mem [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    {a : ℕ → ℝ} (ha : ∀ j, 0 < a j) {x : (Fin d → ℤ) → A} (hx : x ∉ X₀.carrier) :
    potentialOfSeq X₀ a x < 0 := by
  rw [potentialOfSeq_of_not_mem hx]
  exact neg_lt_zero.mpr (ha _)

lemma potentialOfSeq_nonpos [TopologicalSpace A] {X₀ : Subshift A (Fin d → ℤ)}
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (x : (Fin d → ℤ) → A) :
    potentialOfSeq X₀ a x ≤ 0 := by
  by_cases hx : x ∈ X₀.carrier
  · simp [potentialOfSeq_eq_zero_of_mem hx]
  · rw [potentialOfSeq_of_not_mem hx]; exact neg_nonpos.mpr (ha _)

lemma potentialOfSeq_le_neg_of_not_mem_patterns [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} {a : ℕ → ℝ} (hanti : Antitone a)
    {x : (Fin d → ℤ) → A} {k : ℕ}
    (hnot : (fun v : statBox d k ↦ x v.1) ∉ zdBoxPatterns X₀.carrier (statBox d k)) :
    potentialOfSeq X₀ a x ≤ -a k := by
  have hx : x ∉ X₀.carrier := fun hmem ↦ hnot (mem_zdBoxPatterns.mpr ⟨x, hmem, fun _ ↦ rfl⟩)
  rw [potentialOfSeq_of_not_mem hx]
  exact neg_le_neg (hanti (subshiftBadRadius_le_of_not_mem hnot))

lemma potentialOfSeq_le_neg_of_not_mem_subset [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} {a : ℕ → ℝ} (hanti : Antitone a)
    {x : (Fin d → ℤ) → A} {Λ : Finset (Fin d → ℤ)} {k : ℕ}
    (hsub : Λ ⊆ statBox d k)
    (hnot : (fun v : Λ ↦ x v.1) ∉ zdBoxPatterns X₀.carrier Λ) :
    potentialOfSeq X₀ a x ≤ -a k := by
  refine potentialOfSeq_le_neg_of_not_mem_patterns hanti fun hmem ↦ ?_
  obtain ⟨y, hyX, hyx⟩ := mem_zdBoxPatterns.mp hmem
  exact hnot (mem_zdBoxPatterns.mpr ⟨y, hyX, fun v ↦ hyx ⟨v.1, hsub v.2⟩⟩)

lemma potentialOfSeq_smul [TopologicalSpace A] (X₀ : Subshift A (Fin d → ℤ))
    (a : ℕ → ℝ) (c : ℝ) (x : (Fin d → ℤ) → A) :
    c * potentialOfSeq X₀ a x = potentialOfSeq X₀ (fun j ↦ c * a j) x := by
  by_cases hx : x ∈ X₀.carrier
  · simp [potentialOfSeq_eq_zero_of_mem hx]
  · simp [potentialOfSeq_of_not_mem hx]

lemma abs_sub_potentialOfSeq_le [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} {a : ℕ → ℝ} (hanti : Antitone a) (hnonneg : ∀ j, 0 ≤ a j)
    {n : ℕ} {x y : (Fin d → ℤ) → A} (heq : ∀ v ∈ statBox d n, x v = y v) :
    |potentialOfSeq X₀ a x - potentialOfSeq X₀ a y| ≤ a (n + 1) := by
  by_cases hpat : (fun v : statBox d n ↦ x v.1) ∈ zdBoxPatterns X₀.carrier (statBox d n)
  · have hx_bound : -a (n + 1) ≤ potentialOfSeq X₀ a x ∧ potentialOfSeq X₀ a x ≤ 0 := by
      refine ⟨?_, potentialOfSeq_nonpos hnonneg x⟩
      by_cases hx : x ∈ X₀.carrier
      · rw [potentialOfSeq_eq_zero_of_mem hx]; exact neg_nonpos.mpr (hnonneg _)
      · rw [potentialOfSeq_of_not_mem hx]
        have hgt : n < subshiftBadRadius X₀ x := by
          by_contra hle; push Not at hle
          obtain ⟨z, hzX, hzx⟩ := mem_zdBoxPatterns.mp hpat
          exact subshiftBadRadius_not_mem hx
            (mem_zdBoxPatterns.mpr ⟨z, hzX, fun v ↦ hzx ⟨v.1, statBox_mono hle v.2⟩⟩)
        exact neg_le_neg (hanti (by omega))
    have hpaty : (fun v : statBox d n ↦ y v.1) ∈ zdBoxPatterns X₀.carrier (statBox d n) := by
      have : (fun v : statBox d n ↦ y v.1) = (fun v : statBox d n ↦ x v.1) :=
        funext fun v ↦ (heq v.1 v.2).symm
      rwa [this]
    have hy_bound : -a (n + 1) ≤ potentialOfSeq X₀ a y ∧ potentialOfSeq X₀ a y ≤ 0 := by
      refine ⟨?_, potentialOfSeq_nonpos hnonneg y⟩
      by_cases hy : y ∈ X₀.carrier
      · rw [potentialOfSeq_eq_zero_of_mem hy]; exact neg_nonpos.mpr (hnonneg _)
      · rw [potentialOfSeq_of_not_mem hy]
        have hgt : n < subshiftBadRadius X₀ y := by
          by_contra hle; push Not at hle
          obtain ⟨z, hzX, hzy⟩ := mem_zdBoxPatterns.mp hpaty
          exact subshiftBadRadius_not_mem hy
            (mem_zdBoxPatterns.mpr ⟨z, hzX, fun v ↦ hzy ⟨v.1, statBox_mono hle v.2⟩⟩)
        exact neg_le_neg (hanti (by omega))
    rw [abs_le]
    constructor <;> linarith
  · have hpaty : (fun v : statBox d n ↦ y v.1) ∉ zdBoxPatterns X₀.carrier (statBox d n) := by
      have : (fun v : statBox d n ↦ y v.1) = (fun v : statBox d n ↦ x v.1) :=
        funext fun v ↦ (heq v.1 v.2).symm
      rwa [this]
    have hx : x ∉ X₀.carrier := fun h ↦ hpat (mem_zdBoxPatterns.mpr ⟨x, h, fun _ ↦ rfl⟩)
    have hy : y ∉ X₀.carrier := fun h ↦ hpaty (mem_zdBoxPatterns.mpr ⟨y, h, fun _ ↦ rfl⟩)
    have hrad : subshiftBadRadius X₀ x = subshiftBadRadius X₀ y := by
      have hle_x : subshiftBadRadius X₀ x ≤ n := subshiftBadRadius_le_of_not_mem hpat
      have hle_y : subshiftBadRadius X₀ y ≤ n := subshiftBadRadius_le_of_not_mem hpaty
      refine le_antisymm ?_ ?_
      · refine subshiftBadRadius_le_of_not_mem fun hmem ↦ subshiftBadRadius_not_mem hy ?_
        have hfun : (fun v : statBox d (subshiftBadRadius X₀ y) ↦ y v.1) =
            (fun v : statBox d (subshiftBadRadius X₀ y) ↦ x v.1) :=
          funext fun v ↦ (heq v.1 (statBox_mono hle_y v.2)).symm
        rwa [hfun]
      · refine subshiftBadRadius_le_of_not_mem fun hmem ↦ subshiftBadRadius_not_mem hx ?_
        have hfun : (fun v : statBox d (subshiftBadRadius X₀ x) ↦ x v.1) =
            (fun v : statBox d (subshiftBadRadius X₀ x) ↦ y v.1) :=
          funext fun v ↦ heq v.1 (statBox_mono hle_x v.2)
        rwa [hfun]
    rw [potentialOfSeq_of_not_mem hx, potentialOfSeq_of_not_mem hy, hrad, sub_self, abs_zero]
    exact hnonneg _

lemma shiftVar_potentialOfSeq_le [Nonempty A] [TopologicalSpace A]
    {X₀ : Subshift A (Fin d → ℤ)} {a : ℕ → ℝ} (hanti : Antitone a) (hnonneg : ∀ j, 0 ≤ a j)
    (n : ℕ) :
    shiftVar (potentialOfSeq X₀ a) n ≤ a (n + 1) :=
  shiftVar_le_of_forall fun _ _ heq ↦ abs_sub_potentialOfSeq_le hanti hnonneg heq

lemma continuous_potentialOfSeq [TopologicalSpace A] [DiscreteTopology A]
    {X₀ : Subshift A (Fin d → ℤ)} {a : ℕ → ℝ} (hanti : Antitone a) (hnonneg : ∀ j, 0 ≤ a j)
    (htend : Tendsto a atTop (𝓝 0)) :
    Continuous (potentialOfSeq X₀ a) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  let U : Set ((Fin d → ℤ) → A) := boxCylinder (statBox d N) (fun v ↦ x v.1)
  have hU_open : IsOpen U :=
    (SymbolicDynamics.FullShift.isClopen_boxCylinder (statBox d N) (fun v ↦ x v.1)).isOpen
  have hxU : x ∈ U := mem_boxCylinder.mpr fun _ ↦ rfl
  refine Filter.mem_of_superset (hU_open.mem_nhds hxU) fun y hy ↦ ?_
  have heq : ∀ v ∈ statBox d N, y v = x v := fun v hv ↦ mem_boxCylinder.mp hy ⟨v, hv⟩
  change dist (potentialOfSeq X₀ a y) (potentialOfSeq X₀ a x) < ε
  rw [Real.dist_eq]
  calc
    |potentialOfSeq X₀ a y - potentialOfSeq X₀ a x| ≤ a (N + 1) :=
      abs_sub_potentialOfSeq_le hanti hnonneg heq
    _ ≤ a N := hanti (Nat.le_succ N)
    _ = |a N - 0| := by rw [sub_zero, abs_of_nonneg (hnonneg N)]
    _ < ε := by simpa [Real.dist_eq] using hN N le_rfl

end MetricAndPotential

/-! ### 2. Freezing Phase Transitions, Freezing on a Subshift, and Full Support -/

section FreezingDefs

variable {A : Type*} {d : ℕ}

/-- A function `f : ℝ → ℝ` is affine on `s` if `∃ a b, ∀ x ∈ s, f x = a * x + b`. -/
def IsAffineOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x ∈ s, f x = a * x + b

lemma isAffineOn_def (f : ℝ → ℝ) (s : Set ℝ) :
    IsAffineOn f s = (∃ a b : ℝ, ∀ x ∈ s, f x = a * x + b) := by rfl

lemma isAffineOn_iff {f : ℝ → ℝ} {s : Set ℝ} :
    IsAffineOn f s ↔ ∃ a b : ℝ, ∀ x ∈ s, f x = a * x + b := by exact Iff.rfl

/-- Definition 2.1 (`def:FPT`): a continuous potential `φ : A^(ℤ^d) → ℝ` has a **freezing phase
transition** at `βc` if `ES(β φ) = ES(β' φ)` for all `β, β' > βc`, while `ES(β φ) ≠ ES(β' φ)`
for all `β < βc < β'`. -/
def HasFreezingPhaseTransition [Fintype A] [MeasurableSpace A]
    (φ : ((Fin d → ℤ) → A) → ℝ) (βc : ℝ) : Prop :=
  (∀ β β' : ℝ, βc < β → βc < β' →
      zdEquilibriumStates (fun x ↦ β * φ x) = zdEquilibriumStates (fun x ↦ β' * φ x)) ∧
    (∀ β β' : ℝ, β < βc → βc < β' →
      zdEquilibriumStates (fun x ↦ β * φ x) ≠ zdEquilibriumStates (fun x ↦ β' * φ x))

lemma hasFreezingPhaseTransition_def [Fintype A] [MeasurableSpace A]
    (φ : ((Fin d → ℤ) → A) → ℝ) (βc : ℝ) :
    HasFreezingPhaseTransition φ βc =
      ((∀ β β' : ℝ, βc < β → βc < β' →
          zdEquilibriumStates (fun x ↦ β * φ x) = zdEquilibriumStates (fun x ↦ β' * φ x)) ∧
        (∀ β β' : ℝ, β < βc → βc < β' →
          zdEquilibriumStates (fun x ↦ β * φ x) ≠ zdEquilibriumStates (fun x ↦ β' * φ x))) := by rfl

lemma hasFreezingPhaseTransition_iff [Fintype A] [MeasurableSpace A]
    {φ : ((Fin d → ℤ) → A) → ℝ} {βc : ℝ} :
    HasFreezingPhaseTransition φ βc ↔
      (∀ β β' : ℝ, βc < β → βc < β' →
        zdEquilibriumStates (fun x ↦ β * φ x) = zdEquilibriumStates (fun x ↦ β' * φ x)) ∧
      (∀ β β' : ℝ, β < βc → βc < β' →
        zdEquilibriumStates (fun x ↦ β * φ x) ≠ zdEquilibriumStates (fun x ↦ β' * φ x)) :=
  by exact Iff.rfl

/-- `X₀` is the smallest subshift (with respect to inclusion) containing the supports of all
measures in `S`. Since every subshift carrier `Y.carrier` is closed, a Borel measure `μ` has
topological support contained in `Y.carrier` iff `μ Y.carrierᶜ = 0`. -/
def IsSmallestSubshiftContainingSupports [TopologicalSpace A] [MeasurableSpace A]
    (X₀ : Subshift A (Fin d → ℤ))
    (S : Set (ProbabilityMeasure ((Fin d → ℤ) → A))) : Prop :=
  (∀ μ ∈ S, (μ : Measure ((Fin d → ℤ) → A)) X₀.carrierᶜ = 0) ∧
    ∀ Y : Subshift A (Fin d → ℤ),
      (∀ μ ∈ S, (μ : Measure ((Fin d → ℤ) → A)) Y.carrierᶜ = 0) →
      X₀.carrier ⊆ Y.carrier

lemma isSmallestSubshiftContainingSupports_def [TopologicalSpace A] [MeasurableSpace A]
    (X₀ : Subshift A (Fin d → ℤ))
    (S : Set (ProbabilityMeasure ((Fin d → ℤ) → A))) :
    IsSmallestSubshiftContainingSupports X₀ S =
      ((∀ μ ∈ S, (μ : Measure ((Fin d → ℤ) → A)) X₀.carrierᶜ = 0) ∧
        ∀ Y : Subshift A (Fin d → ℤ),
          (∀ μ ∈ S, (μ : Measure ((Fin d → ℤ) → A)) Y.carrierᶜ = 0) →
          X₀.carrier ⊆ Y.carrier) := by rfl

lemma isSmallestSubshiftContainingSupports_iff [TopologicalSpace A] [MeasurableSpace A]
    {X₀ : Subshift A (Fin d → ℤ)}
    {S : Set (ProbabilityMeasure ((Fin d → ℤ) → A))} :
    IsSmallestSubshiftContainingSupports X₀ S ↔
      (∀ μ ∈ S, (μ : Measure ((Fin d → ℤ) → A)) X₀.carrierᶜ = 0) ∧
      ∀ Y : Subshift A (Fin d → ℤ),
        (∀ μ ∈ S, (μ : Measure ((Fin d → ℤ) → A)) Y.carrierᶜ = 0) →
        X₀.carrier ⊆ Y.carrier := by exact Iff.rfl

lemma isSmallestSubshiftContainingSupports_of_forall_cylinder_pos
    [TopologicalSpace A] [MeasurableSpace A]
    {X₀ : Subshift A (Fin d → ℤ)}
    {S : Set (ProbabilityMeasure ((Fin d → ℤ) → A))}
    (hsupp : ∀ μ ∈ S, (μ : Measure ((Fin d → ℤ) → A)) X₀.carrierᶜ = 0)
    (hpos : ∀ (Λ : Finset (Fin d → ℤ)) (w : Λ → A),
      (boxCylinder Λ w ∩ X₀.carrier).Nonempty →
      ∃ μ ∈ S, 0 < (μ : Measure ((Fin d → ℤ) → A)) (boxCylinder Λ w)) :
    IsSmallestSubshiftContainingSupports X₀ S := by
  refine ⟨hsupp, fun Y hY x hxX ↦ ?_⟩
  by_contra hxY
  obtain ⟨k, hnot⟩ := exists_statBox_not_mem_zdBoxPatterns hxY
  let w : statBox d k → A := fun v ↦ x v.1
  have hne : (boxCylinder (statBox d k) w ∩ X₀.carrier).Nonempty :=
    ⟨x, mem_boxCylinder.mpr fun _ ↦ rfl, hxX⟩
  obtain ⟨μ, hμS, hμpos⟩ := hpos (statBox d k) w hne
  have hsub : boxCylinder (statBox d k) w ⊆ Y.carrierᶜ := fun z hz hzy ↦
    hnot (mem_zdBoxPatterns.mpr ⟨z, hzy, fun v ↦ mem_boxCylinder.mp hz v⟩)
  exact hμpos.ne' (measure_mono_null hsub (hY μ hμS))

/-- Definition 2.4: a continuous potential `φ : A^(ℤ^d) → ℝ` **freezes on a subshift** `X₀` at
`βc` if `φ` has a freezing phase transition at `βc` and `X₀` is the smallest subshift containing
the supports of all measures in `ZTA(φ)`. -/
def FreezesOnAt [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    (X₀ : Subshift A (Fin d → ℤ)) (φ : ((Fin d → ℤ) → A) → ℝ) (βc : ℝ) : Prop :=
  HasFreezingPhaseTransition φ βc ∧
    IsSmallestSubshiftContainingSupports X₀ (zdZeroTempAccum φ)

lemma freezesOnAt_def [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    (X₀ : Subshift A (Fin d → ℤ)) (φ : ((Fin d → ℤ) → A) → ℝ) (βc : ℝ) :
    FreezesOnAt X₀ φ βc =
      (HasFreezingPhaseTransition φ βc ∧
        IsSmallestSubshiftContainingSupports X₀ (zdZeroTempAccum φ)) := by rfl

lemma freezesOnAt_iff [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    {X₀ : Subshift A (Fin d → ℤ)} {φ : ((Fin d → ℤ) → A) → ℝ} {βc : ℝ} :
    FreezesOnAt X₀ φ βc ↔
      HasFreezingPhaseTransition φ βc ∧
        IsSmallestSubshiftContainingSupports X₀ (zdZeroTempAccum φ) := by exact Iff.rfl

/-- Definition 2.4: a continuous potential `φ : A^(ℤ^d) → ℝ` **freezes on a subshift** `X₀` if
it freezes on `X₀` at some parameter `βc : ℝ`. -/
def FreezesOn [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    (X₀ : Subshift A (Fin d → ℤ)) (φ : ((Fin d → ℤ) → A) → ℝ) : Prop :=
  ∃ βc : ℝ, FreezesOnAt X₀ φ βc

lemma freezesOn_def [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    (X₀ : Subshift A (Fin d → ℤ)) (φ : ((Fin d → ℤ) → A) → ℝ) :
    FreezesOn X₀ φ = ∃ βc : ℝ, FreezesOnAt X₀ φ βc := by rfl

lemma freezesOn_iff [Fintype A] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace ((Fin d → ℤ) → A)]
    {X₀ : Subshift A (Fin d → ℤ)} {φ : ((Fin d → ℤ) → A) → ℝ} :
    FreezesOn X₀ φ ↔ ∃ βc : ℝ, FreezesOnAt X₀ φ βc := by exact Iff.rfl

/-- A measure `μ` on `A^(ℤ^d)` has **full support** if every finite box cylinder has strictly
positive measure (Theorem 4.1 / Section 4.1). -/
def HasFullSupport [MeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A)) : Prop :=
  ∀ (Λ : Finset (Fin d → ℤ)) (w : Λ → A), 0 < μ (boxCylinder Λ w)

lemma hasFullSupport_def [MeasurableSpace A] (μ : Measure ((Fin d → ℤ) → A)) :
    HasFullSupport μ = ∀ (Λ : Finset (Fin d → ℤ)) (w : Λ → A), 0 < μ (boxCylinder Λ w) := by rfl

lemma hasFullSupport_iff [MeasurableSpace A] {μ : Measure ((Fin d → ℤ) → A)} :
    HasFullSupport μ ↔ ∀ (Λ : Finset (Fin d → ℤ)) (w : Λ → A), 0 < μ (boxCylinder Λ w) :=
  by exact Iff.rfl

lemma hasFullSupport_of_forall_statBox_pos [Nonempty A] [MeasurableSpace A]
    {μ : Measure ((Fin d → ℤ) → A)}
    (h : ∀ (n : ℕ) (x : (Fin d → ℤ) → A),
      0 < μ (boxCylinder (statBox d n) (fun v ↦ x v.1))) :
    HasFullSupport μ := by
  classical
  intro Λ w
  let a₀ : A := Classical.arbitrary A
  let x : (Fin d → ℤ) → A := fun v ↦ if hv : v ∈ Λ then w ⟨v, hv⟩ else a₀
  let n : ℕ := Λ.sup fun v ↦ Finset.univ.sup fun i : Fin d ↦ (v i).natAbs
  have hsub : boxCylinder (statBox d n) (fun v ↦ x v.1) ⊆ boxCylinder Λ w := by
    intro y hy
    rw [mem_boxCylinder] at hy ⊢
    intro v
    have hv_box : v.1 ∈ statBox d n := mem_statBox_iff_abs_le.mpr fun i ↦ by
      have h1 : (v.1 i).natAbs ≤ Finset.univ.sup fun j : Fin d ↦ (v.1 j).natAbs :=
        Finset.le_sup (f := fun j : Fin d ↦ (v.1 j).natAbs) (Finset.mem_univ i)
      have h2 : (Finset.univ.sup fun j : Fin d ↦ (v.1 j).natAbs) ≤ n :=
        Finset.le_sup (f := fun u ↦ Finset.univ.sup fun j : Fin d ↦ (u j).natAbs) v.2
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans h2
    have := hy ⟨v.1, hv_box⟩
    simpa [x, v.2] using this
  exact (h n x).trans_le (measure_mono hsub)

end FreezingDefs

/-! ### 3. Lattice Interactions, Spaces `S` and `B`, and DLR Gibbs States -/

section Interactions

variable {A : Type*} {d : ℕ}

/-- A shift-invariant finite-subset interaction `Φ = (Φ_Λ)_{Λ Subset ℤ^d}` on `A^(ℤ^d)`
(Section 1.4 and Section 6.4). Each `Φ_Λ` depends only on coordinates in `Λ`, vanishes on `∅`,
and satisfies shift-invariance `Φ_Λ(σ^v x) = Φ_{Λ + v}(x)`. -/
@[ext]
structure ZdInteraction (A : Type*) (d : ℕ) where
  /-- Local interaction energy `Φ_Λ(x)` on a finite subset `Λ ⊆ ℤ^d`. -/
  eval : Finset (Fin d → ℤ) → ((Fin d → ℤ) → A) → ℝ
  /-- `Φ_Λ(x)` depends only on `x|_Λ`. -/
  depends_on : ∀ Λ x y, (∀ v ∈ Λ, x v = y v) → eval Λ x = eval Λ y
  /-- Shift invariance: `Φ_Λ(σ^v x) = Φ_{Λ + v}(x)`. -/
  shift_inv : ∀ v Λ x, eval Λ (shift v x) = eval (Λ.image (· + v)) x
  /-- Vanishing on the empty subset. -/
  eval_empty : ∀ x, eval ∅ x = 0

/-- Scalar multiplication `(β • Φ)_Λ(x) = β * Φ_Λ(x)` of an interaction by inverse
temperature `β : ℝ`. -/
def smulInteraction (β : ℝ) (Φ : ZdInteraction A d) : ZdInteraction A d where
  eval Λ x := β * Φ.eval Λ x
  depends_on Λ x y h := by rw [Φ.depends_on Λ x y h]
  shift_inv v Λ x := by rw [Φ.shift_inv v Λ x]
  eval_empty x := by rw [Φ.eval_empty x, mul_zero]

@[simp]
lemma smulInteraction_eval (β : ℝ) (Φ : ZdInteraction A d)
    (Λ : Finset (Fin d → ℤ)) (x : (Fin d → ℤ) → A) :
    (smulInteraction β Φ).eval Λ x = β * Φ.eval Λ x := by rfl

/-- Supremum norm `‖Φ_Λ‖_∞ = sup_{x ∈ X} |Φ_Λ(x)|`. -/
def interactionSupNorm (Φ : ZdInteraction A d) (Λ : Finset (Fin d → ℤ)) : ℝ :=
  sSup ((fun x ↦ |Φ.eval Λ x|) '' Set.univ)

lemma interactionSupNorm_def (Φ : ZdInteraction A d) (Λ : Finset (Fin d → ℤ)) :
    interactionSupNorm Φ Λ = sSup ((fun x ↦ |Φ.eval Λ x|) '' Set.univ) := by rfl

lemma interactionSupNorm_bddAbove [Finite A] (Φ : ZdInteraction A d) (Λ : Finset (Fin d → ℤ)) :
    BddAbove ((fun x ↦ |Φ.eval Λ x|) '' Set.univ) := by
  classical
  let f : (Λ → A) → ℝ := fun w ↦
    if h : ∃ x : (Fin d → ℤ) → A, ∀ v : Λ, x v.1 = w v then |Φ.eval Λ h.choose| else 0
  have hsub : ((fun x ↦ |Φ.eval Λ x|) '' Set.univ) ⊆ Set.range f := by
    rintro _ ⟨x, -, rfl⟩
    refine ⟨fun v ↦ x v.1, ?_⟩
    have hex : ∃ y : (Fin d → ℤ) → A, ∀ v : Λ, y v.1 = x v.1 := ⟨x, fun _ ↦ rfl⟩
    simp only [f, hex, ↓reduceDIte]
    exact congrArg abs (Φ.depends_on Λ hex.choose x fun v hv ↦ hex.choose_spec ⟨v, hv⟩)
  exact (Set.finite_range f).bddAbove.mono hsub

lemma interactionSupNorm_nonneg (Φ : ZdInteraction A d) (Λ : Finset (Fin d → ℤ)) :
    0 ≤ interactionSupNorm Φ Λ :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _

lemma abs_eval_le_interactionSupNorm [Finite A] (Φ : ZdInteraction A d)
    (Λ : Finset (Fin d → ℤ)) (x : (Fin d → ℤ) → A) :
    |Φ.eval Λ x| ≤ interactionSupNorm Φ Λ :=
  le_csSup (interactionSupNorm_bddAbove Φ Λ) ⟨x, Set.mem_univ _, rfl⟩

lemma interactionSupNorm_le_of_forall [Nonempty A] {Φ : ZdInteraction A d}
    {Λ : Finset (Fin d → ℤ)} {C : ℝ} (hC : ∀ x, |Φ.eval Λ x| ≤ C) :
    interactionSupNorm Φ Λ ≤ C := by
  obtain ⟨a⟩ := ‹Nonempty A›
  refine csSup_le ⟨|Φ.eval Λ (fun _ ↦ a)|, fun _ ↦ a, Set.mem_univ _, rfl⟩ ?_
  rintro _ ⟨x, -, rfl⟩
  exact hC x

lemma interactionSupNorm_image_add [Finite A] [Nonempty A] (Φ : ZdInteraction A d)
    (Λ : Finset (Fin d → ℤ)) (v : Fin d → ℤ) :
    interactionSupNorm Φ (Λ.image (· + v)) = interactionSupNorm Φ Λ := by
  refine le_antisymm ?_ ?_
  · refine interactionSupNorm_le_of_forall fun x ↦ ?_
    rw [← Φ.shift_inv v Λ x]
    exact abs_eval_le_interactionSupNorm Φ Λ (shift v x)
  · refine interactionSupNorm_le_of_forall fun x ↦ ?_
    have hx : x = shift v (shift (-v) x) := by ext k; simp [shift_apply]
    conv_lhs => rw [hx]
    rw [Φ.shift_inv v Λ (shift (-v) x)]
    exact abs_eval_le_interactionSupNorm Φ (Λ.image (· + v)) (shift (-v) x)

lemma interactionSupNorm_smul [Finite A] [Nonempty A] (β : ℝ) (Φ : ZdInteraction A d)
    (Λ : Finset (Fin d → ℤ)) :
    interactionSupNorm (smulInteraction β Φ) Λ = |β| * interactionSupNorm Φ Λ := by
  refine le_antisymm ?_ ?_
  · refine interactionSupNorm_le_of_forall fun x ↦ ?_
    rw [smulInteraction_eval, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_eval_le_interactionSupNorm Φ Λ x) (abs_nonneg β)
  · by_cases hβ : β = 0
    · simp [hβ, interactionSupNorm_nonneg]
    · have hβpos : 0 < |β| := abs_pos.mpr hβ
      rw [← le_div_iff₀' hβpos]
      refine interactionSupNorm_le_of_forall fun x ↦ ?_
      rw [le_div_iff₀' hβpos, ← abs_mul, ← smulInteraction_eval]
      exact abs_eval_le_interactionSupNorm (smulInteraction β Φ) Λ x

/-- Finite subsets of `ℤ^d` containing the origin `0`. -/
abbrev ZeroFinset (d : ℕ) := {Λ : Finset (Fin d → ℤ) // (0 : Fin d → ℤ) ∈ Λ}

/-- The Banach space `𝒮` of absolutely summable interactions (eq. `SmallBanachSpace`):
`∑_{Λ ∋ 0} ‖Φ_Λ‖_∞ < ∞`. -/
def IsInSpaceS (Φ : ZdInteraction A d) : Prop :=
  Summable fun Λ : ZeroFinset d ↦ interactionSupNorm Φ Λ.1

lemma isInSpaceS_def (Φ : ZdInteraction A d) :
    IsInSpaceS Φ = Summable fun Λ : ZeroFinset d ↦ interactionSupNorm Φ Λ.1 := by rfl

/-- Norm `‖Φ‖_𝒮 = ∑'_{Λ ∋ 0} ‖Φ_Λ‖_∞`. -/
def normS (Φ : ZdInteraction A d) : ℝ :=
  ∑' Λ : ZeroFinset d, interactionSupNorm Φ Λ.1

lemma normS_def (Φ : ZdInteraction A d) :
    normS Φ = ∑' Λ : ZeroFinset d, interactionSupNorm Φ Λ.1 := by rfl

lemma normS_nonneg (Φ : ZdInteraction A d) : 0 ≤ normS Φ :=
  tsum_nonneg fun Λ ↦ interactionSupNorm_nonneg Φ Λ.1

lemma isInSpaceS_smul [Finite A] [Nonempty A] (β : ℝ) {Φ : ZdInteraction A d}
    (hΦ : IsInSpaceS Φ) : IsInSpaceS (smulInteraction β Φ) := by
  refine (hΦ.mul_left |β|).congr fun Λ ↦ ?_
  exact (interactionSupNorm_smul β Φ Λ.1).symm

/-- The larger Banach space `ℬ` of interactions (eq. `BigBanachSpace`):
`∑_{Λ ∋ 0} |Λ|⁻¹ ‖Φ_Λ‖_∞ < ∞`. -/
def IsInSpaceB (Φ : ZdInteraction A d) : Prop :=
  Summable fun Λ : ZeroFinset d ↦ (Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1

lemma isInSpaceB_def (Φ : ZdInteraction A d) :
    IsInSpaceB Φ =
      Summable fun Λ : ZeroFinset d ↦ (Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1 := by rfl

/-- Norm `‖Φ‖_ℬ = ∑'_{Λ ∋ 0} |Λ|⁻¹ ‖Φ_Λ‖_∞`. -/
def normB (Φ : ZdInteraction A d) : ℝ :=
  ∑' Λ : ZeroFinset d, (Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1

lemma normB_def (Φ : ZdInteraction A d) :
    normB Φ = ∑' Λ : ZeroFinset d, (Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1 := by rfl

lemma isInSpaceB_of_isInSpaceS {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ) :
    IsInSpaceB Φ := by
  refine Summable.of_nonneg_of_le (fun Λ ↦ mul_nonneg (by positivity)
    (interactionSupNorm_nonneg Φ Λ.1)) (fun Λ ↦ ?_) hΦ
  have h1 : (1 : ℝ) ≤ Λ.1.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, Λ.2⟩
  calc
    (Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1
        ≤ 1 * interactionSupNorm Φ Λ.1 :=
      mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h1) (interactionSupNorm_nonneg Φ Λ.1)
    _ = interactionSupNorm Φ Λ.1 := one_mul _

/-- Continuous potential associated with a shift-invariant interaction `Φ` (Section 1.4):
`φ(x) = ∑'_{Λ ∋ 0} |Λ|⁻¹ Φ_Λ(x)`. -/
def potentialOfInteraction (Φ : ZdInteraction A d) (x : (Fin d → ℤ) → A) : ℝ :=
  ∑' Λ : ZeroFinset d, (Λ.1.card : ℝ)⁻¹ * Φ.eval Λ.1 x

lemma potentialOfInteraction_def (Φ : ZdInteraction A d) (x : (Fin d → ℤ) → A) :
    potentialOfInteraction Φ x =
      ∑' Λ : ZeroFinset d, (Λ.1.card : ℝ)⁻¹ * Φ.eval Λ.1 x := by rfl

lemma continuous_eval_interaction [TopologicalSpace A] [DiscreteTopology A]
    (Φ : ZdInteraction A d) (Λ : Finset (Fin d → ℤ)) :
    Continuous (Φ.eval Λ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hopen : IsOpen (boxCylinder Λ (fun v ↦ x v.1)) :=
    (SymbolicDynamics.FullShift.isClopen_boxCylinder Λ (fun v ↦ x v.1)).isOpen
  have hx : x ∈ boxCylinder Λ (fun v ↦ x v.1) := mem_boxCylinder.mpr fun _ ↦ rfl
  refine ContinuousAt.congr (f := fun _ ↦ Φ.eval Λ x) continuousAt_const ?_
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact Φ.depends_on Λ x y fun v hv ↦ (mem_boxCylinder.mp hy ⟨v, hv⟩).symm

lemma continuous_potentialOfInteraction [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {Φ : ZdInteraction A d} (hΦ : IsInSpaceB Φ) :
    Continuous (potentialOfInteraction Φ) := by
  refine continuous_tsum (f := fun (Λ : ZeroFinset d) x ↦ (Λ.1.card : ℝ)⁻¹ * Φ.eval Λ.1 x)
    (fun Λ ↦ continuous_const.mul (continuous_eval_interaction Φ Λ.1)) hΦ fun Λ x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_eval_le_interactionSupNorm Φ Λ.1 x)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma potentialOfInteraction_smul (β : ℝ) (Φ : ZdInteraction A d) (x : (Fin d → ℤ) → A) :
    potentialOfInteraction (smulInteraction β Φ) x = β * potentialOfInteraction Φ x := by
  simp only [potentialOfInteraction_def, smulInteraction_eval]
  rw [← tsum_mul_left]
  congr 1; ext Λ; ring

/-- Splice configuration `x|_Λ y|_{Λ^c}` agreeing with `x` on `Λ` and with `y` off `Λ`. -/
def spliceConfig (Λ : Finset (Fin d → ℤ)) (x : Λ → A) (y : (Fin d → ℤ) → A) :
    (Fin d → ℤ) → A :=
  fun v ↦ if hv : v ∈ Λ then x ⟨v, hv⟩ else y v

lemma spliceConfig_def (Λ : Finset (Fin d → ℤ)) (x : Λ → A) (y : (Fin d → ℤ) → A) :
    spliceConfig Λ x y = fun v ↦ if hv : v ∈ Λ then x ⟨v, hv⟩ else y v := by rfl

lemma spliceConfig_mem {Λ : Finset (Fin d → ℤ)} {x : Λ → A} {y : (Fin d → ℤ) → A}
    {v : Fin d → ℤ} (hv : v ∈ Λ) :
    spliceConfig Λ x y v = x ⟨v, hv⟩ := by
  simp [spliceConfig_def, hv]

lemma spliceConfig_not_mem {Λ : Finset (Fin d → ℤ)} {x : Λ → A} {y : (Fin d → ℤ) → A}
    {v : Fin d → ℤ} (hv : v ∉ Λ) :
    spliceConfig Λ x y v = y v := by
  simp [spliceConfig_def, hv]

/-- Finite subsets `Λ' ⊆ ℤ^d` intersecting a given finite volume `Λ`. -/
abbrev InterFinset (d : ℕ) (Λ : Finset (Fin d → ℤ)) :=
  {Λ' : Finset (Fin d → ℤ) // (Λ' ∩ Λ).Nonempty}

/-- Hamiltonian energy `U^Φ_Λ(x|y) = ∑'_{Λ' ∩ Λ ≠ ∅} Φ_{Λ'}(x|_Λ y|_{Λ^c})` (Section 6.4). -/
def gibbsEnergy (Φ : ZdInteraction A d) (Λ : Finset (Fin d → ℤ))
    (x : Λ → A) (y : (Fin d → ℤ) → A) : ℝ :=
  ∑' Λ' : InterFinset d Λ, Φ.eval Λ'.1 (spliceConfig Λ x y)

lemma gibbsEnergy_def (Φ : ZdInteraction A d) (Λ : Finset (Fin d → ℤ))
    (x : Λ → A) (y : (Fin d → ℤ) → A) :
    gibbsEnergy Φ Λ x y = ∑' Λ' : InterFinset d Λ, Φ.eval Λ'.1 (spliceConfig Λ x y) := by rfl

/-- Finite-volume partition function `Z^Φ_Λ(y) = ∑_{x ∈ A^Λ} exp(U^Φ_Λ(x|y))`. -/
def gibbsPartitionFn [Fintype A] (Φ : ZdInteraction A d) (Λ : Finset (Fin d → ℤ))
    (y : (Fin d → ℤ) → A) : ℝ :=
  ∑ x : Λ → A, Real.exp (gibbsEnergy Φ Λ x y)

lemma gibbsPartitionFn_def [Fintype A] (Φ : ZdInteraction A d) (Λ : Finset (Fin d → ℤ))
    (y : (Fin d → ℤ) → A) :
    gibbsPartitionFn Φ Λ y = ∑ x : Λ → A, Real.exp (gibbsEnergy Φ Λ x y) := by rfl

/-- Gibbsian specification kernel `γ^Φ_Λ(x|y) = exp(U^Φ_Λ(x|y)) / Z^Φ_Λ(y)` (Section 6.4). -/
def gibbsKernel [Fintype A] (Φ : ZdInteraction A d) (Λ : Finset (Fin d → ℤ))
    (x : Λ → A) (y : (Fin d → ℤ) → A) : ℝ :=
  Real.exp (gibbsEnergy Φ Λ x y) / gibbsPartitionFn Φ Λ y

lemma gibbsKernel_def [Fintype A] (Φ : ZdInteraction A d) (Λ : Finset (Fin d → ℤ))
    (x : Λ → A) (y : (Fin d → ℤ) → A) :
    gibbsKernel Φ Λ x y = Real.exp (gibbsEnergy Φ Λ x y) / gibbsPartitionFn Φ Λ y := by rfl

/-- Dobrushin--Lanford--Ruelle (DLR) Gibbs state for an interaction `Φ` (eq. `DLR`, Section 6.4):
a Borel probability measure `μ` satisfying
`μ(B) = ∫ ∑_{x ∈ A^Λ} γ^Φ_Λ(x|y) 1_B(x|_Λ y|_{Λ^c}) dμ(y)` for every measurable `B` and finite
`Λ ⊆ ℤ^d`. -/
def IsGibbsState [Fintype A] [MeasurableSpace A] (Φ : ZdInteraction A d)
    (μ : Measure ((Fin d → ℤ) → A)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (Λ : Finset (Fin d → ℤ)) (B : Set ((Fin d → ℤ) → A)), MeasurableSet B →
      μ.real B = ∫ y, (∑ x : Λ → A, gibbsKernel Φ Λ x y *
        B.indicator (fun _ ↦ (1 : ℝ)) (spliceConfig Λ x y)) ∂μ

lemma isGibbsState_def [Fintype A] [MeasurableSpace A] (Φ : ZdInteraction A d)
    (μ : Measure ((Fin d → ℤ) → A)) :
    IsGibbsState Φ μ = (IsProbabilityMeasure μ ∧
      ∀ (Λ : Finset (Fin d → ℤ)) (B : Set ((Fin d → ℤ) → A)), MeasurableSet B →
        μ.real B = ∫ y, (∑ x : Λ → A, gibbsKernel Φ Λ x y *
          B.indicator (fun _ ↦ (1 : ℝ)) (spliceConfig Λ x y)) ∂μ) := by rfl

lemma isGibbsState_iff [Fintype A] [MeasurableSpace A] {Φ : ZdInteraction A d}
    {μ : Measure ((Fin d → ℤ) → A)} :
    IsGibbsState Φ μ ↔ IsProbabilityMeasure μ ∧
      ∀ (Λ : Finset (Fin d → ℤ)) (B : Set ((Fin d → ℤ) → A)), MeasurableSet B →
        μ.real B = ∫ y, (∑ x : Λ → A, gibbsKernel Φ Λ x y *
          B.indicator (fun _ ↦ (1 : ℝ)) (spliceConfig Λ x y)) ∂μ := by exact Iff.rfl

end Interactions

end Papers.arxiv_2504_20881
