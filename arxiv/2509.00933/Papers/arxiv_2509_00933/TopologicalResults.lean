module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassima Ait Sadi, Rezki Chemlal,
   "Irrational eigenvalues of D-Dimensional Cellular automata", arXiv:2509.00933,
   https://arxiv.org/abs/2509.00933. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.ZMod
public import Papers.arxiv_2509_00933.TopologyDynamics
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Topological Periodic Factors and Absence of Topological Irrational Eigenvalues

This module formalizes Section 3.1 (lines 290--395) of `arXiv:2509.00933`: blocking iterate
patterns and minimal blocking periods (`blockingIteratePattern`, `HasBlockingPeriod`,
`HasMinimalBlockingPeriod`), the clopen forward-invariant blocking cycle `blockingCycle` and its
surjective semiconjugacy `blockingCycleMap` onto `(ZMod p, +1)` (using canonical
`Dynamics.IsTopologicalSemiconj` and `Dynamics.IsTopologicalFactor` from
`PaperLib.Topology.Homeomorph.Conjugacy`), the non-equicontinuous surjective bouncing-particle
counterexample `F_counter`, and the absence of topological irrational eigenvalues for cellular
automata over finite alphabets.

## Main declarations

* `Papers.arxiv_2509_00933.blockingIteratePattern`,
  `Papers.arxiv_2509_00933.HasBlockingPeriod`,
  `Papers.arxiv_2509_00933.HasMinimalBlockingPeriod`.
* `Papers.arxiv_2509_00933.blockingCycleStep`, `Papers.arxiv_2509_00933.blockingCycle`,
  `Papers.arxiv_2509_00933.blockingCycleMap`,
  `Papers.arxiv_2509_00933.exists_periodicFactor_of_fullyBlocking`.
* `Papers.arxiv_2509_00933.CounterAlpha`, `Papers.arxiv_2509_00933.F_counter`,
  `Papers.arxiv_2509_00933.counterPattern`,
  `Papers.arxiv_2509_00933.counterexample_global_periodicFactor`.
* `Papers.arxiv_2509_00933.not_isTopologicalEigenvalue_of_irrational`.

## Source correspondence

Corresponds to Section 3.1, Definition 10 (lines 295--300), Proposition 11 (lines 303--369), and
Proposition 12 (lines 371--395) of `Some_spectrale_properties_of_D_dimensional_CA.tex`
(`arXiv:2509.00933`).

## Formalization Notes

* Proposition 11 (lines 303--369) states that `F` admits a global nontrivial periodic factor,
  whereas its proof constructs a cyclic factor `(ZMod p, +1)` only on the clopen forward-invariant
  subsystem `W = ⋃_{k=m}^{m+p-1} W_k`. For every positive dimension `0 < d`, the global statement
  is refuted by the surjective non-equicontinuous automaton `F_counter d hd` (which has
  equicontinuity points and a period-2 fully blocking pattern whose iterates are all fully
  blocking), while the repaired subsystem statement is proved in
  `exists_periodicFactor_of_fullyBlocking`.
* In the proof of Proposition 11 (lines 348, 355), the boundary branch on `W_{m+p-1}` writes `1`
  instead of `0`; in `(ZMod p, +1)`, `((p - 1) + 1) = 0`.
-/

namespace Papers.arxiv_2509_00933

@[expose] public section

open Filter Function Set
open scoped Topology

section BlockingPeriodDefs

variable {d : ℕ} {A : Type*}

/-- Canonical `n`-th iterate pattern on `rectBox k` determined by `w : rectBox k → A`. When `w` is
fully blocking for `F`, this agrees with `(F^[n] x)|_{rectBox k}` for every `x ∈ [w]_0`. -/
noncomputable def blockingIteratePattern [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A)
    (n : ℕ) : rectBox k → A :=
  fun j ↦ F^[n] (Classical.choose (patternCylinder_nonempty w 0)) j.1

/-- Definitional unfolding of `blockingIteratePattern`. -/
theorem blockingIteratePattern_def [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A) (n : ℕ) :
    blockingIteratePattern F k w n =
      fun j ↦ F^[n] (Classical.choose (patternCylinder_nonempty w 0)) j.1 := rfl

/-- When `w` is fully blocking for `F`, every `x ∈ [w]_0` has `(F^[n] x)|_{rectBox k}` equal to
`blockingIteratePattern F k w n`. -/
theorem blockingIteratePattern_eq [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A}
    (hw : IsFullyBlockingPattern F k w) (n : ℕ) {x : (Fin d → ℤ) → A}
    (hx : x ∈ patternCylinder w 0) (j : rectBox k) :
    F^[n] x j.1 = blockingIteratePattern F k w n j := by
  have hy := Classical.choose_spec (patternCylinder_nonempty w 0)
  exact (isFullyBlockingPattern_iff.mp hw) x hx _ hy n j.1 j.2

/-- At time `0`, `blockingIteratePattern F k w 0` equals `w`. -/
@[simp]
theorem blockingIteratePattern_zero [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A) :
    blockingIteratePattern F k w 0 = w := by
  ext j
  have hy := Classical.choose_spec (patternCylinder_nonempty w 0)
  simpa only [blockingIteratePattern_def, iterate_zero, id_eq, mem_patternCylinder_iff,
    zero_add] using hy j

/-- A pattern `w` has **blocking period `(m, p)`** for `F` if `0 < p` and
`blockingIteratePattern F k w (m + n * p) = blockingIteratePattern F k w m` for all `n : ℕ`. -/
def HasBlockingPeriod [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A)
    (m p : ℕ) : Prop :=
  0 < p ∧ ∀ n : ℕ, blockingIteratePattern F k w (m + n * p) = blockingIteratePattern F k w m

/-- Definitional unfolding of `HasBlockingPeriod`. -/
theorem hasBlockingPeriod_def [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A) (m p : ℕ) :
    HasBlockingPeriod F k w m p =
      (0 < p ∧
        ∀ n : ℕ, blockingIteratePattern F k w (m + n * p) = blockingIteratePattern F k w m) :=
  rfl

/-- Characterization of `HasBlockingPeriod`. -/
@[simp, grind =]
theorem hasBlockingPeriod_iff [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A} {m p : ℕ} :
    HasBlockingPeriod F k w m p ↔
      0 < p ∧
        ∀ n : ℕ, blockingIteratePattern F k w (m + n * p) = blockingIteratePattern F k w m :=
  Iff.rfl

/-- A pattern `w` has **minimal blocking period `(m, p)`** for `F` if `0 < p`,
`HasBlockingPeriod F k w m p`, and the `p` patterns `blockingIteratePattern F k w (m + i)` for
`i : Fin p` are pairwise distinct. -/
def HasMinimalBlockingPeriod [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A)
    (m p : ℕ) : Prop :=
  0 < p ∧ HasBlockingPeriod F k w m p ∧
    Pairwise fun (i j : Fin p) ↦
      blockingIteratePattern F k w (m + i.1) ≠ blockingIteratePattern F k w (m + j.1)

/-- Definitional unfolding of `HasMinimalBlockingPeriod`. -/
theorem hasMinimalBlockingPeriod_def [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A) (m p : ℕ) :
    HasMinimalBlockingPeriod F k w m p =
      (0 < p ∧ HasBlockingPeriod F k w m p ∧
        Pairwise fun (i j : Fin p) ↦
          blockingIteratePattern F k w (m + i.1) ≠ blockingIteratePattern F k w (m + j.1)) :=
  rfl

/-- Characterization of `HasMinimalBlockingPeriod`. -/
@[simp, grind =]
theorem hasMinimalBlockingPeriod_iff [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A} {m p : ℕ} :
    HasMinimalBlockingPeriod F k w m p ↔
      0 < p ∧ HasBlockingPeriod F k w m p ∧
        Pairwise fun (i j : Fin p) ↦
          blockingIteratePattern F k w (m + i.1) ≠ blockingIteratePattern F k w (m + j.1) :=
  Iff.rfl

end BlockingPeriodDefs

section RepairedSubsystemFactor

variable {d : ℕ} {A : Type*}

/-- The `i`-th cylinder `W_{m+i} = [blockingIteratePattern F k w (m + i)]_0` in the blocking
cycle of length `p` starting at preperiod `m`. -/
noncomputable def blockingCycleStep [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A)
    (m p : ℕ) (i : Fin p) : Set ((Fin d → ℤ) → A) :=
  patternCylinder (blockingIteratePattern F k w (m + i.1)) 0

/-- Definitional unfolding of `blockingCycleStep`. -/
theorem blockingCycleStep_def [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A)
    (m p : ℕ) (i : Fin p) :
    blockingCycleStep F k w m p i =
      patternCylinder (blockingIteratePattern F k w (m + i.1)) 0 := rfl

/-- Membership characterization for `blockingCycleStep`. -/
@[simp, grind =]
theorem mem_blockingCycleStep_iff [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A}
    {m p : ℕ} {i : Fin p} {x : (Fin d → ℤ) → A} :
    x ∈ blockingCycleStep F k w m p i ↔
      ∀ j : rectBox k, x j.1 = blockingIteratePattern F k w (m + i.1) j := by
  simp only [blockingCycleStep_def, mem_patternCylinder_iff, zero_add]

/-- The union `W = ⋃ i : Fin p, W_{m+i}` forming the clopen forward-invariant blocking cycle. -/
noncomputable def blockingCycle [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A)
    (m p : ℕ) : Set ((Fin d → ℤ) → A) :=
  ⋃ i : Fin p, blockingCycleStep F k w m p i

/-- Definitional unfolding of `blockingCycle`. -/
theorem blockingCycle_def [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A) (m p : ℕ) :
    blockingCycle F k w m p = ⋃ i : Fin p, blockingCycleStep F k w m p i := rfl

/-- Membership characterization for `blockingCycle`. -/
@[simp, grind =]
theorem mem_blockingCycle_iff [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A}
    {m p : ℕ} {x : (Fin d → ℤ) → A} :
    x ∈ blockingCycle F k w m p ↔ ∃ i : Fin p, x ∈ blockingCycleStep F k w m p i :=
  mem_iUnion

/-- The blocking cycle `W` is nonempty whenever `0 < p` and `A` is nonempty. -/
theorem blockingCycle_nonempty [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A)
    (m : ℕ) {p : ℕ} (hp : 0 < p) :
    (blockingCycle F k w m p).Nonempty := by
  obtain ⟨x, hx⟩ := patternCylinder_nonempty (blockingIteratePattern F k w (m + 0)) (0 : Fin d → ℤ)
  refine ⟨x, mem_blockingCycle_iff.mpr ⟨⟨0, hp⟩, ?_⟩⟩
  simpa only [blockingCycleStep_def] using hx

/-- Each step `blockingCycleStep F k w m p i` is open when `A` has the discrete topology. -/
theorem isOpen_blockingCycleStep [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A)
    (m p : ℕ) (i : Fin p) : IsOpen (blockingCycleStep F k w m p i) :=
  isOpen_patternCylinder _ 0

/-- Each step `blockingCycleStep F k w m p i` is closed when `A` has the discrete topology. -/
theorem isClosed_blockingCycleStep [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A)
    (m p : ℕ) (i : Fin p) : IsClosed (blockingCycleStep F k w m p i) :=
  isClosed_patternCylinder _ 0

/-- The blocking cycle `W` is open when `A` has the discrete topology. -/
theorem isOpen_blockingCycle [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A) (m p : ℕ) :
    IsOpen (blockingCycle F k w m p) :=
  isOpen_iUnion fun i ↦ isOpen_blockingCycleStep F k w m p i

/-- The blocking cycle `W` is closed when `A` has the discrete topology. -/
theorem isClosed_blockingCycle [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A) (m p : ℕ) :
    IsClosed (blockingCycle F k w m p) :=
  isClosed_iUnion_of_finite fun i ↦ isClosed_blockingCycleStep F k w m p i

/-- The blocking cycle `W` is clopen when `A` has the discrete topology. -/
theorem isClopen_blockingCycle [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A) (m p : ℕ) :
    IsClopen (blockingCycle F k w m p) :=
  ⟨isClosed_blockingCycle F k w m p, isOpen_blockingCycle F k w m p⟩

/-- The blocking cycle `W` is compact when `A` is finite and discrete. -/
theorem isCompact_blockingCycle [Finite A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A) (m p : ℕ) :
    IsCompact (blockingCycle F k w m p) :=
  (isClosed_blockingCycle F k w m p).isCompact

/-- Under `HasMinimalBlockingPeriod`, the cycle cylinders `W_{m+i}` are pairwise disjoint. -/
theorem pairwise_disjoint_blockingCycleStep [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A}
    {m p : ℕ} (hmin : HasMinimalBlockingPeriod F k w m p) :
    Pairwise (Disjoint on blockingCycleStep F k w m p) := by
  intro i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxi hxj
  apply (hasMinimalBlockingPeriod_iff.mp hmin).2.2 hij
  ext u
  rw [← mem_blockingCycleStep_iff.mp hxi u, ← mem_blockingCycleStep_iff.mp hxj u]

/-- Under `F`, each step `W_{m+i}` maps into `W_{m + (i + 1) % p}` whenever all iterate patterns
are fully blocking and `(m, p)` is a blocking period. -/
theorem mapsTo_blockingCycleStep [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A}
    {m p : ℕ} (hw : IsFullyBlockingPattern F k w)
    (hall : ∀ n : ℕ, IsFullyBlockingPattern F k (blockingIteratePattern F k w (n + 1)))
    (hper : HasBlockingPeriod F k w m p) (i : Fin p) :
    MapsTo F (blockingCycleStep F k w m p i)
      (blockingCycleStep F k w m p
        ⟨(i.1 + 1) % p, Nat.mod_lt _ (hasBlockingPeriod_iff.mp hper).1⟩) := by
  intro x hx
  rw [mem_blockingCycleStep_iff]
  intro j
  let x₀ : (Fin d → ℤ) → A := Classical.choose (patternCylinder_nonempty w 0)
  have hy_step : F^[m + i.1] x₀ ∈ blockingCycleStep F k w m p i :=
    mem_blockingCycleStep_iff.mpr fun _ ↦ rfl
  have hblk : IsFullyBlockingPattern F k (blockingIteratePattern F k w (m + i.1)) := by
    cases hmi : m + i.1 with
    | zero => simpa only [blockingIteratePattern_zero] using hw
    | succ r => exact hall r
  have hx0 : x ∈ patternCylinder (blockingIteratePattern F k w (m + i.1)) 0 := by
    simpa only [blockingCycleStep_def] using hx
  have hy0 : F^[m + i.1] x₀ ∈ patternCylinder (blockingIteratePattern F k w (m + i.1)) 0 := by
    simpa only [blockingCycleStep_def] using hy_step
  have hstep := (isFullyBlockingPattern_iff.mp hblk) x hx0 (F^[m + i.1] x₀) hy0 1 j.1 j.2
  rw [iterate_one, ← iterate_succ_apply' F (m + i.1) x₀] at hstep
  change F x j.1 = blockingIteratePattern F k w (m + i.1 + 1) j at hstep
  rw [hstep]
  dsimp only
  have hp_pos : 0 < p := (hasBlockingPeriod_iff.mp hper).1
  by_cases hlt : i.1 + 1 < p
  · rw [Nat.mod_eq_of_lt hlt, add_assoc]
  · have heq : i.1 + 1 = p := by omega
    rw [add_assoc m i.1 1, heq, Nat.mod_self, add_zero, show m + p = m + 1 * p by omega,
      (hasBlockingPeriod_iff.mp hper).2 1]

/-- The blocking cycle `W` is forward-invariant under `F`. -/
theorem mapsTo_blockingCycle [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A}
    {m p : ℕ} (hw : IsFullyBlockingPattern F k w)
    (hall : ∀ n : ℕ, IsFullyBlockingPattern F k (blockingIteratePattern F k w (n + 1)))
    (hper : HasBlockingPeriod F k w m p) :
    MapsTo F (blockingCycle F k w m p) (blockingCycle F k w m p) := by
  intro x hx
  obtain ⟨i, hxi⟩ := mem_blockingCycle_iff.mp hx
  exact mem_blockingCycle_iff.mpr
    ⟨⟨(i.1 + 1) % p, Nat.mod_lt _ (hasBlockingPeriod_iff.mp hper).1⟩,
      mapsTo_blockingCycleStep hw hall hper i hxi⟩

/-- Factor map `π : W → ZMod p` sending `x ∈ W_{m+i}` to `(i : ZMod p)`. -/
noncomputable def blockingCycleMap [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A)
    (m p : ℕ) (x : blockingCycle F k w m p) : ZMod p :=
  ((Classical.choose (mem_blockingCycle_iff.mp x.2)).1 : ZMod p)

/-- Definitional unfolding of `blockingCycleMap`. -/
theorem blockingCycleMap_def [Nonempty A]
    (F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)) (k : Fin d → ℕ) (w : rectBox k → A)
    (m p : ℕ) (x : blockingCycle F k w m p) :
    blockingCycleMap F k w m p x =
      ((Classical.choose (mem_blockingCycle_iff.mp x.2)).1 : ZMod p) := rfl

/-- On each cycle cylinder `W_{m+i}`, `blockingCycleMap` evaluates to `(i : ZMod p)`. -/
theorem blockingCycleMap_eq_of_mem [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A}
    {m p : ℕ} (hmin : HasMinimalBlockingPeriod F k w m p)
    {x : blockingCycle F k w m p} {i : Fin p} (hx : x.1 ∈ blockingCycleStep F k w m p i) :
    blockingCycleMap F k w m p x = (i.1 : ZMod p) := by
  let j := Classical.choose (mem_blockingCycle_iff.mp x.2)
  have hj : x.1 ∈ blockingCycleStep F k w m p j :=
    Classical.choose_spec (mem_blockingCycle_iff.mp x.2)
  have hji : j = i := by
    by_contra hne
    exact (Set.disjoint_left.mp (pairwise_disjoint_blockingCycleStep hmin hne)) hj hx
  rw [blockingCycleMap_def]
  change (j.1 : ZMod p) = (i.1 : ZMod p)
  rw [hji]

/-- The factor map `blockingCycleMap` is continuous. -/
theorem continuous_blockingCycleMap [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A}
    {m p : ℕ} (hmin : HasMinimalBlockingPeriod F k w m p) :
    Continuous (blockingCycleMap F k w m p) := by
  rw [continuous_def]
  intro s _
  have hpre :
      blockingCycleMap F k w m p ⁻¹' s =
        ⋃ (i : Fin p) (_ : (i.1 : ZMod p) ∈ s),
          Subtype.val ⁻¹' blockingCycleStep F k w m p i := by
    ext x
    simp only [mem_preimage, mem_iUnion, exists_prop]
    constructor
    · intro hx
      let i := Classical.choose (mem_blockingCycle_iff.mp x.2)
      have hi : x.1 ∈ blockingCycleStep F k w m p i :=
        Classical.choose_spec (mem_blockingCycle_iff.mp x.2)
      exact ⟨i, by rwa [← blockingCycleMap_eq_of_mem hmin hi], hi⟩
    · rintro ⟨i, his, hxi⟩
      rwa [blockingCycleMap_eq_of_mem hmin hxi]
  rw [hpre]
  exact isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦
    (isOpen_blockingCycleStep F k w m p i).preimage continuous_subtype_val

/-- The factor map `blockingCycleMap` is surjective onto `ZMod p`. -/
theorem surjective_blockingCycleMap [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A}
    {m p : ℕ} (hmin : HasMinimalBlockingPeriod F k w m p) :
    Surjective (blockingCycleMap F k w m p) := by
  intro y
  have hp_pos : 0 < p := (hasMinimalBlockingPeriod_iff.mp hmin).1
  have : NeZero p := ⟨hp_pos.ne'⟩
  let i : Fin p := ⟨y.val, ZMod.val_lt y⟩
  obtain ⟨x₀, hx₀⟩ :=
    patternCylinder_nonempty (blockingIteratePattern F k w (m + i.1)) (0 : Fin d → ℤ)
  have hx₀_step : x₀ ∈ blockingCycleStep F k w m p i := by
    simpa only [blockingCycleStep_def] using hx₀
  refine ⟨⟨x₀, mem_blockingCycle_iff.mpr ⟨i, hx₀_step⟩⟩, ?_⟩
  rw [blockingCycleMap_eq_of_mem hmin hx₀_step]
  exact ZMod.natCast_zmod_val y

/-- Equivariance of `blockingCycleMap` intertwining `F|_W` and `zmodSucc p`. -/
theorem blockingCycleMap_comp_restrict [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A}
    {m p : ℕ} (hw : IsFullyBlockingPattern F k w)
    (hall : ∀ n : ℕ, IsFullyBlockingPattern F k (blockingIteratePattern F k w (n + 1)))
    (hmin : HasMinimalBlockingPeriod F k w m p)
    (hmaps : MapsTo F (blockingCycle F k w m p) (blockingCycle F k w m p)) :
    blockingCycleMap F k w m p ∘
        hmaps.restrict F (blockingCycle F k w m p) (blockingCycle F k w m p) =
      zmodSucc p ∘ blockingCycleMap F k w m p := by
  ext x
  let i := Classical.choose (mem_blockingCycle_iff.mp x.2)
  have hxi : x.1 ∈ blockingCycleStep F k w m p i :=
    Classical.choose_spec (mem_blockingCycle_iff.mp x.2)
  have hper : HasBlockingPeriod F k w m p := (hasMinimalBlockingPeriod_iff.mp hmin).2.1
  have hFx : (hmaps.restrict F _ _ x).1 ∈
      blockingCycleStep F k w m p
        ⟨(i.1 + 1) % p, Nat.mod_lt _ (hasBlockingPeriod_iff.mp hper).1⟩ :=
    mapsTo_blockingCycleStep hw hall hper i hxi
  simp only [comp_apply]
  rw [blockingCycleMap_eq_of_mem hmin hFx, blockingCycleMap_eq_of_mem hmin hxi, zmodSucc_apply,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

/-- On the last cycle step `i = p - 1`, `blockingCycleMap` maps `F x` to `0 : ZMod p`, matching
`zmodSucc p (p - 1 : ZMod p) = 0`. -/
theorem blockingCycleMap_last_step [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A}
    {m p : ℕ} (hw : IsFullyBlockingPattern F k w)
    (hall : ∀ n : ℕ, IsFullyBlockingPattern F k (blockingIteratePattern F k w (n + 1)))
    (hmin : HasMinimalBlockingPeriod F k w m p)
    (hmaps : MapsTo F (blockingCycle F k w m p) (blockingCycle F k w m p))
    {x : blockingCycle F k w m p}
    (hx : x.1 ∈ blockingCycleStep F k w m p
      ⟨p - 1, Nat.sub_lt (hasMinimalBlockingPeriod_iff.mp hmin).1 zero_lt_one⟩) :
    blockingCycleMap F k w m p (hmaps.restrict F _ _ x) = (0 : ZMod p) := by
  have hcomp := congrFun (blockingCycleMap_comp_restrict hw hall hmin hmaps) x
  simp only [comp_apply] at hcomp
  rw [hcomp, blockingCycleMap_eq_of_mem hmin hx, zmodSucc_apply]
  have hp_pos : 0 < p := (hasMinimalBlockingPeriod_iff.mp hmin).1
  have hsub : ((p - 1 : ℕ) : ZMod p) + (1 : ℕ) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hp_pos, ZMod.natCast_self]
  simpa only [Nat.cast_one] using hsub

/-- The explicit map `blockingCycleMap` is a topological semiconjugacy (factor map) from
`(W, F|_W)` onto `(ZMod p, zmodSucc p)`. -/
theorem isTopologicalSemiconj_blockingCycle [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A}
    {m p : ℕ} (hw : IsFullyBlockingPattern F k w)
    (hall : ∀ n : ℕ, IsFullyBlockingPattern F k (blockingIteratePattern F k w (n + 1)))
    (hmin : HasMinimalBlockingPeriod F k w m p)
    (hmaps : MapsTo F (blockingCycle F k w m p) (blockingCycle F k w m p)) :
    Dynamics.IsTopologicalSemiconj (blockingCycleMap F k w m p)
      (hmaps.restrict F (blockingCycle F k w m p) (blockingCycle F k w m p)) (zmodSucc p) :=
  ⟨continuous_blockingCycleMap hmin, surjective_blockingCycleMap hmin,
    fun x ↦ congrFun (blockingCycleMap_comp_restrict hw hall hmin hmaps) x⟩

/-- Subsystem periodic factor theorem: if `F` is a cellular automaton admitting a fully blocking
pattern `w` whose forward blocking iterate patterns are all fully blocking and have minimal
blocking period `(m, p)` with `2 ≤ p`, then the clopen forward-invariant blocking cycle
`W = ⋃ i : Fin p, W_{m+i}` restricts `F` to a continuous subsystem having the nontrivial cyclic
system `(ZMod p, +1)` as a topological factor. -/
theorem exists_periodicFactor_of_fullyBlocking
    [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} {k : Fin d → ℕ} {w : rectBox k → A}
    {m p : ℕ} (hF : IsCellularAutomaton F) (hw : IsFullyBlockingPattern F k w)
    (hall : ∀ n : ℕ, IsFullyBlockingPattern F k (blockingIteratePattern F k w (n + 1)))
    (hmin : HasMinimalBlockingPeriod F k w m p) (hp : 2 ≤ p) :
    ∃ (W : Set ((Fin d → ℤ) → A)) (hmaps : MapsTo F W W),
      W.Nonempty ∧ IsClopen W ∧ Continuous (hmaps.restrict F W W) ∧
        Nontrivial (ZMod p) ∧ Dynamics.IsTopologicalFactor (zmodSucc p) (hmaps.restrict F W W) := by
  have hper : HasBlockingPeriod F k w m p := (hasMinimalBlockingPeriod_iff.mp hmin).2.1
  have hmaps : MapsTo F (blockingCycle F k w m p) (blockingCycle F k w m p) :=
    mapsTo_blockingCycle hw hall hper
  have : Fact (1 < p) := ⟨by omega⟩
  refine ⟨blockingCycle F k w m p, hmaps,
    blockingCycle_nonempty F k w m (hasMinimalBlockingPeriod_iff.mp hmin).1,
    isClopen_blockingCycle F k w m p, hF.1.restrict hmaps, inferInstance,
    blockingCycleMap F k w m p, isTopologicalSemiconj_blockingCycle hw hall hmin hmaps⟩

end RepairedSubsystemFactor

section CounterexampleGlobalFactor

/-- Finite alphabet for the bouncing-particle counterexample `F_counter`: wall states `Sum.inl a`
(`a : ZMod 2`) toggle with period `2` independently of neighbors, while particle states
`Sum.inr (l, r)` carry a left-moving bit `l` and a right-moving bit `r` along axis `0`. -/
abbrev CounterAlpha : Type := ZMod 2 ⊕ (Bool × Bool)

/-- First standard lattice basis vector `e₀ = Pi.single 0 1 : Fin d → ℤ` for `0 < d`. -/
def counterAxis0 (d : ℕ) (hd : 0 < d) : Fin d → ℤ := Pi.single ⟨0, hd⟩ (1 : ℤ)

/-- `counterAxis0 d hd` belongs to the radius-1 box `symBox d 1`. -/
theorem counterAxis0_mem_symBox (d : ℕ) (hd : 0 < d) :
    counterAxis0 d hd ∈ symBox d 1 := by
  rw [mem_symBox_iff, latticeNorm_le_iff]
  intro s
  by_cases hs : s = ⟨0, hd⟩
  · subst hs; simp [counterAxis0]
  · simp [counterAxis0, Pi.single_eq_of_ne hs]

/-- `-counterAxis0 d hd` belongs to the radius-1 box `symBox d 1`. -/
theorem neg_counterAxis0_mem_symBox (d : ℕ) (hd : 0 < d) :
    -counterAxis0 d hd ∈ symBox d 1 := by
  rw [mem_symBox_iff, latticeNorm_neg]
  exact mem_symBox_iff.mp (counterAxis0_mem_symBox d hd)

/-- Radius-1 local rule for the bouncing-particle counterexample `F_counter d hd`. -/
def counterLocalRule (d : ℕ) (hd : 0 < d) (u : symBox d 1 → CounterAlpha) : CounterAlpha :=
  match u ⟨0, mem_symBox_iff.mpr (by simp)⟩ with
  | Sum.inl a => Sum.inl (a + 1)
  | Sum.inr (l, r) =>
    let l' := match u ⟨counterAxis0 d hd, counterAxis0_mem_symBox d hd⟩ with
      | Sum.inr (lR, _) => lR
      | Sum.inl _ => r
    let r' := match u ⟨-counterAxis0 d hd, neg_counterAxis0_mem_symBox d hd⟩ with
      | Sum.inr (_, rL) => rL
      | Sum.inl _ => l
    Sum.inr (l', r')

/-- Radius-1 bouncing-particle cellular automaton over `CounterAlpha = ZMod 2 ⊕ (Bool × Bool)` in
dimension `d > 0`: wall sites `Sum.inl a` flip `a ↦ a + 1` in `ZMod 2`, while particle sites
`Sum.inr (l, r)` transport `l` left and `r` right along axis `0` and reflect off walls. -/
def F_counter (d : ℕ) (hd : 0 < d) :
    ((Fin d → ℤ) → CounterAlpha) → ((Fin d → ℤ) → CounterAlpha) :=
  caOfLocalRule (d := d) 1 (counterLocalRule d hd)

/-- Definitional unfolding of `F_counter`. -/
theorem F_counter_def (d : ℕ) (hd : 0 < d) :
    F_counter d hd = caOfLocalRule (d := d) 1 (counterLocalRule d hd) := rfl

/-- Pointwise evaluation of `F_counter d hd` at a wall site `Sum.inl a`. -/
theorem F_counter_apply_inl {d : ℕ} (hd : 0 < d) {x : (Fin d → ℤ) → CounterAlpha}
    {m : Fin d → ℤ} {a : ZMod 2} (hx : x m = Sum.inl a) :
    F_counter d hd x m = Sum.inl (a + 1) := by
  simp only [F_counter_def, caOfLocalRule_apply, counterLocalRule, add_zero, hx]

/-- Pointwise evaluation of `F_counter d hd` at a particle site `Sum.inr (l, r)`. -/
theorem F_counter_apply_inr {d : ℕ} (hd : 0 < d) {x : (Fin d → ℤ) → CounterAlpha}
    {m : Fin d → ℤ} {l r : Bool} (hx : x m = Sum.inr (l, r)) :
    F_counter d hd x m =
      Sum.inr
        (match x (m + counterAxis0 d hd) with | Sum.inr (lR, _) => lR | Sum.inl _ => r,
         match x (m - counterAxis0 d hd) with | Sum.inr (_, rL) => rL | Sum.inl _ => l) := by
  simp only [F_counter_def, caOfLocalRule_apply, counterLocalRule, add_zero, hx, sub_eq_add_neg]

/-- `F_counter d hd` is a cellular automaton for every positive dimension `d`. -/
theorem isCellularAutomaton_F_counter (d : ℕ) (hd : 0 < d) :
    IsCellularAutomaton (F_counter d hd) :=
  isCellularAutomaton_caOfLocalRule 1 _

private def G_counter (d : ℕ) (hd : 0 < d) (y : (Fin d → ℤ) → CounterAlpha)
    (m : Fin d → ℤ) : CounterAlpha :=
  match y m with
  | Sum.inl a => Sum.inl (a + 1)
  | Sum.inr (l', r') =>
    let l := match y (m - counterAxis0 d hd) with
      | Sum.inr (lL', _) => lL'
      | Sum.inl _ => r'
    let r := match y (m + counterAxis0 d hd) with
      | Sum.inr (_, rR') => rR'
      | Sum.inl _ => l'
    Sum.inr (l, r)

/-- `F_counter d hd` is surjective (indeed invertible via `G_counter d hd`). -/
theorem surjective_F_counter (d : ℕ) (hd : 0 < d) : Surjective (F_counter d hd) := by
  intro y
  refine ⟨G_counter d hd y, funext fun m ↦ ?_⟩
  cases h : y m with
  | inl a =>
    have hGm : G_counter d hd y m = Sum.inl (a + 1) := by simp [G_counter, h]
    rw [F_counter_apply_inl hd hGm]
    congr 1; rw [add_assoc, show (1 + 1 : ZMod 2) = 0 from rfl, add_zero]
  | inr p =>
    rcases p with ⟨l', r'⟩
    have hGm : G_counter d hd y m =
        Sum.inr
          (match y (m - counterAxis0 d hd) with | Sum.inr (lL', _) => lL' | Sum.inl _ => r',
           match y (m + counterAxis0 d hd) with | Sum.inr (_, rR') => rR' | Sum.inl _ => l') := by
      simp [G_counter, h]
    rw [F_counter_apply_inr hd hGm]
    congr 1
    refine Prod.ext ?_ ?_
    · cases hR : y (m + counterAxis0 d hd) with
      | inl aR => simp [G_counter, hR]
      | inr pR =>
        rcases pR with ⟨lR', rR'⟩
        simp [G_counter, hR, add_sub_cancel_right, h]
    · cases hL : y (m - counterAxis0 d hd) with
      | inl aL => simp [G_counter, hL]
      | inr pL =>
        rcases pL with ⟨lL', rL'⟩
        simp [G_counter, hL, sub_add_cancel, h]

/-- At any wall site `x m = Sum.inl a`, forward iterates of `F_counter d hd` toggle independently
of all neighbors. -/
theorem F_counter_iterate_apply_inl {d : ℕ} (hd : 0 < d) (n : ℕ)
    {x : (Fin d → ℤ) → CounterAlpha} {m : Fin d → ℤ} {a : ZMod 2} (hx : x m = Sum.inl a) :
    (F_counter d hd)^[n] x m = Sum.inl (a + (n : ZMod 2)) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [iterate_succ_apply', F_counter_apply_inl hd ih]
    simp only [Nat.cast_add, Nat.cast_one, add_assoc]

/-- The constant wall pattern `Sum.inl 0` on the unit box `rectBox (fun _ : Fin d ↦ 1)`. -/
def counterPattern (d : ℕ) : rectBox (fun _ : Fin d ↦ 1) → CounterAlpha := fun _ ↦ Sum.inl 0

/-- Definitional unfolding of `counterPattern`. -/
theorem counterPattern_def (d : ℕ) :
    counterPattern d = (fun _ : rectBox (fun _ : Fin d ↦ 1) ↦ (Sum.inl 0 : CounterAlpha)) := rfl

/-- Pointwise evaluation of `counterPattern`. -/
@[simp]
theorem counterPattern_apply (d : ℕ) (j : rectBox (fun _ : Fin d ↦ 1)) :
    counterPattern d j = Sum.inl 0 := rfl

/-- Any constant wall pattern `fun _ ↦ Sum.inl a` on `rectBox k` is fully blocking for
`F_counter d hd`. -/
theorem isFullyBlockingPattern_const_inl_F_counter {d : ℕ} (hd : 0 < d) (k : Fin d → ℕ)
    (a : ZMod 2) :
    IsFullyBlockingPattern (F_counter d hd) k (fun _ : rectBox k ↦ (Sum.inl a : CounterAlpha)) := by
  rw [isFullyBlockingPattern_iff]
  intro x hx y hy n j hj
  have hxj := (mem_patternCylinder_iff.mp hx) ⟨j, hj⟩
  have hyj := (mem_patternCylinder_iff.mp hy) ⟨j, hj⟩
  rw [zero_add] at hxj hyj
  rw [F_counter_iterate_apply_inl hd n hxj, F_counter_iterate_apply_inl hd n hyj]

/-- Every forward blocking iterate pattern of `counterPattern d` under `F_counter d hd` is the
constant wall pattern `Sum.inl (n : ZMod 2)` and is therefore fully blocking. -/
theorem blockingIteratePattern_counterPattern (d : ℕ) (hd : 0 < d) (n : ℕ) :
    blockingIteratePattern (F_counter d hd) (fun _ ↦ 1) (counterPattern d) n =
      fun _ : rectBox (fun _ : Fin d ↦ 1) ↦ (Sum.inl (n : ZMod 2) : CounterAlpha) := by
  funext j
  rw [blockingIteratePattern_def]
  have hx₀ := (Classical.choose_spec (patternCylinder_nonempty (counterPattern d) 0)) j
  rw [zero_add, counterPattern_apply] at hx₀
  simpa only [zero_add] using F_counter_iterate_apply_inl hd n hx₀

/-- `counterPattern d` has minimal blocking period `(0, 2)` under `F_counter d hd`. -/
theorem hasMinimalBlockingPeriod_counterPattern (d : ℕ) (hd : 0 < d) :
    HasMinimalBlockingPeriod (F_counter d hd) (fun _ ↦ 1) (counterPattern d) 0 2 := by
  have h0_box : (0 : Fin d → ℤ) ∈ rectBox (fun _ : Fin d ↦ 1) :=
    mem_rectBox_iff.mpr fun _ ↦ ⟨le_rfl, by norm_num⟩
  have hne01 : blockingIteratePattern (F_counter d hd) (fun _ ↦ 1) (counterPattern d) 0 ≠
      blockingIteratePattern (F_counter d hd) (fun _ ↦ 1) (counterPattern d) 1 := by
    intro heq
    have hval := congrFun heq ⟨0, h0_box⟩
    rw [blockingIteratePattern_counterPattern, blockingIteratePattern_counterPattern] at hval
    dsimp only at hval
    exact absurd (Sum.inl.inj hval) (by decide)
  rw [hasMinimalBlockingPeriod_iff]
  refine ⟨by norm_num, hasBlockingPeriod_iff.mpr ⟨by norm_num, fun n ↦ ?_⟩, ?_⟩
  · rw [zero_add, blockingIteratePattern_counterPattern, blockingIteratePattern_counterPattern]
    funext _
    congr 1
    simp [Nat.cast_mul, show (2 : ZMod 2) = 0 from rfl]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa only [add_zero] using hne01
    · simpa only [add_zero] using hne01.symm
    · exact absurd rfl hij

/-- The all-wall configuration `fun _ ↦ Sum.inl 0` is an equicontinuity point of `F_counter d hd`,
so `equicontinuityPts (F_counter d hd)` is nonempty. -/
theorem equicontinuityPts_nonempty_F_counter (d : ℕ) (hd : 0 < d) :
    (equicontinuityPts (F_counter d hd)).Nonempty := by
  refine ⟨fun _ ↦ Sum.inl 0, mem_equicontinuityPts_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨(2 : ℝ)⁻¹ ^ N, pow_pos (by norm_num) N, fun y hy n ↦ lt_trans ?_ hN⟩
  rw [caDist_lt_inv_two_pow_iff] at hy ⊢
  intro i hi
  have hyi : y i = Sum.inl 0 := (hy i hi).symm
  rw [F_counter_iterate_apply_inl hd n rfl, F_counter_iterate_apply_inl hd n hyi]

/-- `F_counter d hd` is not equicontinuous: a single left-moving particle placed at `n • e₀` on
the empty background reaches the origin after `n` steps. -/
theorem not_isEquicontinuousCA_F_counter (d : ℕ) (hd : 0 < d) :
    ¬ IsEquicontinuousCA (F_counter d hd) := by
  let z₀ : (Fin d → ℤ) → CounterAlpha := fun _ ↦ Sum.inr (false, false)
  let pos : ℕ → Fin d → ℤ := fun k ↦ (k : ℤ) • counterAxis0 d hd
  let yAt : ℕ → (Fin d → ℤ) → CounterAlpha := fun k ↦
    Function.update z₀ (pos k) (Sum.inr (true, false))
  have hz₀ : F_counter d hd z₀ = z₀ := funext fun m ↦ by
    rw [F_counter_apply_inr hd rfl]
  have hz₀_iter : ∀ n : ℕ, (F_counter d hd)^[n] z₀ = z₀ := fun n ↦
    Function.IsFixedPt.iterate hz₀ n
  have hpos_succ : ∀ k : ℕ, pos (k + 1) = pos k + counterAxis0 d hd := fun k ↦ by
    simp only [pos, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  have hy_eq : ∀ {k : ℕ} {m : Fin d → ℤ}, m = pos k → yAt k m = Sum.inr (true, false) :=
    fun {k m} h ↦ by subst h; exact Function.update_self (pos k) _ z₀
  have hy_ne : ∀ {k : ℕ} {m : Fin d → ℤ}, m ≠ pos k → yAt k m = Sum.inr (false, false) :=
    fun {k m} h ↦ Function.update_of_ne h _ z₀
  have hstep : ∀ k : ℕ, F_counter d hd (yAt (k + 1)) = yAt k := fun k ↦ funext fun m ↦ by
    have hm_inr : ∃ l : Bool, yAt (k + 1) m = Sum.inr (l, false) := by
      by_cases h : m = pos (k + 1)
      · exact ⟨true, hy_eq h⟩
      · exact ⟨false, hy_ne h⟩
    rcases hm_inr with ⟨l, hl⟩
    rw [F_counter_apply_inr hd hl]
    have hL : (match yAt (k + 1) (m - counterAxis0 d hd) with
        | Sum.inr (_, rL) => rL | Sum.inl _ => l) = false := by
      by_cases h : m - counterAxis0 d hd = pos (k + 1)
      · rw [hy_eq h]
      · rw [hy_ne h]
    have hR_iff : m + counterAxis0 d hd = pos (k + 1) ↔ m = pos k := by
      rw [hpos_succ k, add_left_inj]
    rw [hL]
    by_cases h : m = pos k
    · rw [hy_eq (hR_iff.mpr h), hy_eq h]
    · rw [hy_ne (fun h' ↦ h (hR_iff.mp h')), hy_ne h]
  have hiter : ∀ n : ℕ, (F_counter d hd)^[n] (yAt n) = yAt 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply, hstep n, ih]
  intro heq
  obtain ⟨δ, hδ, hclose⟩ := (mem_equicontinuityPts_iff.mp (heq z₀)) 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hdist_lt : caDist z₀ (yAt n) < δ :=
    lt_of_le_of_lt (caDist_le_inv_two_pow_iff.mpr fun i hi ↦ by
      have hne : i ≠ pos n := by
        intro heqi
        have hcoord := congrFun heqi ⟨0, hd⟩
        simp only [pos, Pi.smul_apply, counterAxis0, Pi.single_eq_same, smul_eq_mul,
          mul_one] at hcoord
        have hnorm : (i ⟨0, hd⟩).natAbs ≤ latticeNorm i :=
          (latticeNorm_le_iff.mp le_rfl) ⟨0, hd⟩
        rw [hcoord, Int.natAbs_natCast] at hnorm
        omega
      exact (hy_ne hne).symm) hn
  have hlt1 := hclose (yAt n) hdist_lt n
  rw [hz₀_iter n, hiter n] at hlt1
  have h0eq : z₀ 0 = yAt 0 0 := (caDist_lt_inv_two_pow_iff (n := 0)).mp (by simpa using hlt1) 0
    (by simp)
  have hpos0 : (0 : Fin d → ℤ) = pos 0 := by simp [pos]
  rw [hy_eq hpos0] at h0eq
  exact absurd h0eq (by decide)

/-- `F_counter d hd` has no global topological factor `(ZMod p, zmodSucc p)` for any `p ≥ 2`,
because `fun _ ↦ Sum.inr (false, false)` is a fixed point of `F_counter d hd` whereas `zmodSucc p`
has no fixed points. -/
theorem not_isTopologicalFactor_F_counter (d : ℕ) (hd : 0 < d) {p : ℕ} (hp : 2 ≤ p) :
    ¬ Dynamics.IsTopologicalFactor (zmodSucc p) (F_counter d hd) := by
  rintro ⟨π, hπ⟩
  let z₀ : (Fin d → ℤ) → CounterAlpha := fun _ ↦ Sum.inr (false, false)
  have hz₀ : F_counter d hd z₀ = z₀ := funext fun m ↦ by
    rw [F_counter_apply_inr hd rfl]
  have hfix : zmodSucc p (π z₀) = π z₀ := by
    have h := hπ.eq z₀
    rw [hz₀] at h
    exact h.symm
  rw [zmodSucc_apply, add_eq_left] at hfix
  have : Fact (1 < p) := ⟨by omega⟩
  exact one_ne_zero hfix

/-- Counterexample showing that for every positive dimension `0 < d`, a surjective,
non-equicontinuous cellular automaton `F_counter d hd` with equicontinuity points can admit a
fully blocking pattern `w` whose forward blocking iterate patterns are all fully blocking and have
minimal blocking period `2 ≠ 1`, while having no global nontrivial cyclic topological factor
`(ZMod p, +1)` for any `p ≥ 2`. -/
theorem counterexample_global_periodicFactor (d : ℕ) (hd : 0 < d) :
    ∃ (k : Fin d → ℕ) (w : rectBox k → CounterAlpha),
      IsCellularAutomaton (F_counter d hd) ∧
        Surjective (F_counter d hd) ∧
        (equicontinuityPts (F_counter d hd)).Nonempty ∧
        ¬ IsEquicontinuousCA (F_counter d hd) ∧
        IsFullyBlockingPattern (F_counter d hd) k w ∧
        (∀ n : ℕ, IsFullyBlockingPattern (F_counter d hd) k
          (blockingIteratePattern (F_counter d hd) k w n)) ∧
        HasMinimalBlockingPeriod (F_counter d hd) k w 0 2 ∧
        ∀ p : ℕ, 2 ≤ p → ¬ Dynamics.IsTopologicalFactor (zmodSucc p) (F_counter d hd) :=
  ⟨fun _ ↦ 1, counterPattern d, isCellularAutomaton_F_counter d hd,
    surjective_F_counter d hd, equicontinuityPts_nonempty_F_counter d hd,
    not_isEquicontinuousCA_F_counter d hd,
    isFullyBlockingPattern_const_inl_F_counter hd _ 0,
    fun n ↦ by
      rw [blockingIteratePattern_counterPattern]
      exact isFullyBlockingPattern_const_inl_F_counter hd _ (n : ZMod 2),
    hasMinimalBlockingPeriod_counterPattern d hd,
    fun _ hp ↦ not_isTopologicalFactor_F_counter d hd hp⟩

end CounterexampleGlobalFactor

section TopologicalEigenvalues

variable {d : ℕ} {A : Type*}

/-- A $D$-dimensional cellular automaton over a finite alphabet cannot have a topological
irrational eigenvalue. -/
theorem not_isTopologicalEigenvalue_of_irrational [Finite A] [TopologicalSpace A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)}
    (hF : IsCellularAutomaton F) {α : ℝ} {g : ((Fin d → ℤ) → A) → ℂ}
    (heig : IsTopologicalEigenvalue F α g) : ¬ Irrational α := by
  intro hirr
  obtain ⟨hg_cont, ⟨x₀, hx₀⟩, hg_eq⟩ := isTopologicalEigenvalue_iff.mp heig
  let lam : ℂ := Complex.exp (2 * Real.pi * Complex.I * α)
  have hlam_eq : ∀ y : (Fin d → ℤ) → A, g (F y) = lam * g y := hg_eq
  obtain ⟨x, hx_ne, hx_sp⟩ := dense_isSpatiallyPeriodic.inter_open_nonempty
    {x : (Fin d → ℤ) → A | g x ≠ 0} (isOpen_ne_fun hg_cont continuous_const) ⟨x₀, hx₀⟩
  obtain ⟨m, p, hp_pos, hper⟩ :=
    isEventuallyPeriodic_iff.mp (isEventuallyPeriodic_of_isSpatiallyPeriodic hF.2 hx_sp)
  have hiter : ∀ n : ℕ, g (F^[n] x) = lam ^ n * g x := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', hlam_eq, ih, pow_succ', mul_assoc]
  have heq : lam ^ p * (lam ^ m * g x) = lam ^ m * g x := by
    calc lam ^ p * (lam ^ m * g x) = lam ^ (m + p) * g x := by
          rw [← mul_assoc, ← pow_add, add_comm p m]
      _ = g (F^[m + p] x) := (hiter (m + p)).symm
      _ = lam ^ m * g x := by rw [show F^[m + p] x = F^[m] x by simpa using hper 1, hiter m]
  have hlam_m_ne : lam ^ m * g x ≠ 0 :=
    mul_ne_zero (pow_ne_zero m (Complex.exp_ne_zero _)) hx_ne
  have hexp : Complex.exp ((p : ℂ) * (2 * Real.pi * Complex.I * α)) = 1 := by
    simpa only [lam, Complex.exp_nat_mul, one_mul] using
      mul_right_cancel₀ hlam_m_ne (heq.trans (one_mul _).symm)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hpa_real : (p : ℝ) * α = (k : ℝ) := by
    exact_mod_cast mul_right_cancel₀ h2piI_ne (by linear_combination hk :
      ((p : ℂ) * (α : ℂ)) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I))
  refine hirr ⟨(k : ℚ) / (p : ℚ), ?_⟩
  push_cast
  exact (div_eq_iff (Nat.cast_ne_zero.mpr hp_pos.ne')).mpr (by linarith [hpa_real])

end TopologicalEigenvalues

end

end Papers.arxiv_2509_00933
