module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2510_23255.Basic
import PaperLib.Dynamics.IntervalMap.AffineCantorSet

/-!
# Post-Critically Countable and Random Non-Autonomous Iterated Function Systems

Post-critically finite, post-critically countable, and postunbranched autonomous iterated function
systems, together with almost-sure total disconnectedness of randomly sub-sampled non-autonomous
limit sets under product and general i.i.d. probability laws, for `arXiv:2510.23255v2` (*On the
topology of the limit sets of non-autonomous iterated function systems* by Yuto Nakajima and
Takayuki Watanabe), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_23255.pairwiseCriticalOverlap`, `autonomousPostCriticalSet`,
  `IsPostCriticallyFinite`, `IsPostCriticallyCountable`, `IsPostunbranched`,
  `IsPostunbranched.isPostCriticallyCountable`: post-critically finite, post-critically countable,
  and postunbranched autonomous IFSs, bridge to `Dynamics.IsPcfIFS`, and proof that postunbranched
  implies post-critically countable.
- `Papers.arxiv_2510_23255.NonemptySubsets`, `NonautonomousIFS.subIFS`,
  `injective_codingMap_subIFS_of_disjoint`, `isTotallyDisconnected_limitSet_subIFS_of_disjoint`,
  `ae_disjoint_autonomousPostCriticalSet`, `ae_isTotallyDisconnected_limitSet_subIFS`,
  `ae_totallyDisconnectedSpace_limitSet_subIFS`, `ae_isTotallyDisconnected_limitSet_of_iIndepFun`:
  deterministic and almost-sure total disconnectedness of random subset non-autonomous IFSs.

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  - `\label{res:prelim}` (Main Result A): `ae_isTotallyDisconnected_limitSet_of_iIndepFun`,
    `ae_isTotallyDisconnected_limitSet_subIFS`.
  - `\label{def:pcf}` (Definition 2.1): `autonomousPostCriticalSet`, `IsPostCriticallyFinite`,
    `IsPostCriticallyCountable`, `isPcfIFS_iff_isPostCriticallyFinite`,
    `IsPostCriticallyFinite.isPostCriticallyCountable`.
  - `\label{def:pub}` (Definition 2.2): `pairwiseCriticalOverlap`, `IsPostunbranched`.
  - `\label{lem:pub}` (Lemma 2.3): `IsPostunbranched.isPostCriticallyCountable`.
  - `\label{th:A}` (Theorem 2.4): `injective_codingMap_subIFS_of_disjoint`,
    `isTotallyDisconnected_limitSet_subIFS_of_disjoint`,
    `ae_disjoint_autonomousPostCriticalSet`, `ae_isTotallyDisconnected_limitSet_subIFS`,
    `ae_totallyDisconnectedSpace_limitSet_subIFS`.
-/

public section

namespace Papers.arxiv_2510_23255

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

universe u v w

/-! ### 1. Post-critically countable and postunbranched autonomous IFSs -/

section PostCriticallyCountableDefs

variable {X : Type u} {I : Type v}

/-- Pairwise critical overlap $C_{i, i'} = F_i(J) \cap F_{i'}(J)$ of two branches on
$J \subseteq X$. -/
def pairwiseCriticalOverlap (F : I → X → X) (J : Set X) (i i' : I) : Set X :=
  F i '' J ∩ F i' '' J

/-- Unfolded formula for `pairwiseCriticalOverlap`. -/
theorem pairwiseCriticalOverlap_def (F : I → X → X) (J : Set X) (i i' : I) :
    pairwiseCriticalOverlap F J i i' = F i '' J ∩ F i' '' J := by rfl

/-- Membership characterization for `pairwiseCriticalOverlap`. -/
@[simp]
theorem mem_pairwiseCriticalOverlap_iff {F : I → X → X} {J : Set X} {i i' : I} {x : X} :
    x ∈ pairwiseCriticalOverlap F J i i' ↔ x ∈ F i '' J ∧ x ∈ F i' '' J := by rfl

/-- Symmetric decomposition $\mathcal{C}_0 = \bigcup_{i \ne i'} C_{i, i'}$ of `criticalOverlap`. -/
theorem criticalOverlap_eq_iUnion_pairwiseCriticalOverlap (F : I → X → X) (J : Set X) :
    Dynamics.criticalOverlap F J =
      ⋃ (i : I) (i' : I) (_ : i ≠ i'), pairwiseCriticalOverlap F J i i' := by rfl

variable [MetricSpace X] [CompactSpace X] [Nonempty X]

private lemma prefixWord_congr {J : ℕ → Type v} {ω₁ ω₂ : ∀ r : ℕ, J r} {n : ℕ}
    (h : ∀ k < n, ω₁ k = ω₂ k) :
    prefixWord ω₁ n = prefixWord ω₂ n := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [← stageWordSnoc_phiVertex_lastCoord (Nat.zero_le n) (prefixWord ω₁ (n + 1)),
      ← stageWordSnoc_phiVertex_lastCoord (Nat.zero_le n) (prefixWord ω₂ (n + 1)),
      phiVertex_prefixWord, phiVertex_prefixWord, lastCoord_prefixWord, lastCoord_prefixWord,
      ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)]

private lemma codingMap_ofAutonomous_seqPrepend {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (i : I) (ω : ℕ → I) :
    (NonautonomousIFS.ofAutonomous hr).codingMap (Dynamics.seqPrepend i ω) =
      F i ((NonautonomousIFS.ofAutonomous hr).codingMap ω) := by
  rw [(NonautonomousIFS.ofAutonomous hr).codingMap_eq_stageMap_shift (Dynamics.seqPrepend i ω) 1,
    NonautonomousIFS.shift_ofAutonomous]
  have htail : tailCode (Dynamics.seqPrepend i ω) 1 = ω := by
    funext m; simp [tailCode_apply, Nat.add_comm 1 m, Dynamics.seqPrepend_succ]
  rw [htail, (NonautonomousIFS.ofAutonomous hr).stageMap_succ_right (Nat.zero_le 0),
    phiVertex_prefixWord, lastCoord_prefixWord, (NonautonomousIFS.ofAutonomous hr).stageMap_zero,
    Function.id_comp, Dynamics.seqPrepend_zero, NonautonomousIFS.ofAutonomous_map]

/-- The post-critical set $\mathcal{P} = \bigcup_{n \ge 1} \sigma^n(\Pi^{-1}(C))$ of an autonomous
hyperbolic IFS `hr : Dynamics.IsHyperbolicIFSWith r F` on a compact nonempty metric space `X`. -/
noncomputable def autonomousPostCriticalSet {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) : Set (ℕ → I) :=
  Dynamics.postCriticalSet F
    (NonautonomousIFS.ofAutonomous hr).limitSet
    (NonautonomousIFS.ofAutonomous hr).codingMap

/-- Unfolded formula for `autonomousPostCriticalSet`. -/
theorem autonomousPostCriticalSet_def {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) :
    autonomousPostCriticalSet hr =
      Dynamics.postCriticalSet F
        (NonautonomousIFS.ofAutonomous hr).limitSet
        (NonautonomousIFS.ofAutonomous hr).codingMap := by rfl

/-- Membership characterization for `autonomousPostCriticalSet`. -/
@[simp]
theorem mem_autonomousPostCriticalSet_iff {r : ℝ≥0} {F : I → X → X}
    {hr : Dynamics.IsHyperbolicIFSWith r F} {ω : ℕ → I} :
    ω ∈ autonomousPostCriticalSet hr ↔
      ω ∈ Dynamics.postCriticalSet F
        (NonautonomousIFS.ofAutonomous hr).limitSet
        (NonautonomousIFS.ofAutonomous hr).codingMap := by rfl

/-- Agreement of `autonomousPostCriticalSet hr` with `Dynamics.postCriticalSet` on `hr.attractor`
when `I` is finite and nonempty. -/
theorem autonomousPostCriticalSet_eq_attractor [Finite I] [Nonempty I] {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) :
    autonomousPostCriticalSet hr =
      Dynamics.postCriticalSet F
        (hr.attractor : Set X) (NonautonomousIFS.ofAutonomous hr).codingMap := by
  rw [autonomousPostCriticalSet_def, NonautonomousIFS.limitSet_ofAutonomous hr]

/-- An autonomous hyperbolic IFS `hr` is post-critically finite if its post-critical set is
finite. -/
def IsPostCriticallyFinite {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) : Prop :=
  (autonomousPostCriticalSet hr).Finite

/-- Unfolded formula for `IsPostCriticallyFinite`. -/
theorem isPostCriticallyFinite_def {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) :
    IsPostCriticallyFinite hr = (autonomousPostCriticalSet hr).Finite := by rfl

/-- Equivalence characterization for `IsPostCriticallyFinite`. -/
@[simp]
theorem isPostCriticallyFinite_iff {r : ℝ≥0} {F : I → X → X}
    {hr : Dynamics.IsHyperbolicIFSWith r F} :
    IsPostCriticallyFinite hr ↔ (autonomousPostCriticalSet hr).Finite := by rfl

/-- Bridge between Kigami's `Dynamics.IsPcfIFS` on `hr.attractor` and
`Dynamics.IsInjectiveIFS F ∧ IsPostCriticallyFinite hr` on finite nonempty alphabets. -/
theorem isPcfIFS_iff_isPostCriticallyFinite [Finite I] [Nonempty I] {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) :
    Dynamics.IsPcfIFS r F (hr.attractor : Set X) (NonautonomousIFS.ofAutonomous hr).codingMap ↔
      Dynamics.IsInjectiveIFS F ∧ IsPostCriticallyFinite hr := by
  rw [Dynamics.isPcfIFS_iff, isPostCriticallyFinite_iff, autonomousPostCriticalSet_eq_attractor hr]
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2.2⟩,
    fun ⟨hinj, hfin⟩ ↦ ⟨hr, hinj, NonautonomousIFS.isCodingMap_codingMap_ofAutonomous hr, hfin⟩⟩

/-- An autonomous hyperbolic IFS `hr` is post-critically countable if its post-critical set is at
most countable. -/
def IsPostCriticallyCountable {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) : Prop :=
  (autonomousPostCriticalSet hr).Countable

/-- Unfolded formula for `IsPostCriticallyCountable`. -/
theorem isPostCriticallyCountable_def {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) :
    IsPostCriticallyCountable hr = (autonomousPostCriticalSet hr).Countable := by rfl

/-- Equivalence characterization for `IsPostCriticallyCountable`. -/
@[simp]
theorem isPostCriticallyCountable_iff {r : ℝ≥0} {F : I → X → X}
    {hr : Dynamics.IsHyperbolicIFSWith r F} :
    IsPostCriticallyCountable hr ↔ (autonomousPostCriticalSet hr).Countable := by rfl

/-- Every post-critically finite autonomous IFS is post-critically countable. -/
theorem IsPostCriticallyFinite.isPostCriticallyCountable {r : ℝ≥0} {F : I → X → X}
    {hr : Dynamics.IsHyperbolicIFSWith r F} (h : IsPostCriticallyFinite hr) :
    IsPostCriticallyCountable hr :=
  Set.Finite.countable h

/-- Any `Dynamics.IsPcfIFS` structure on `hr.attractor` induces `IsPostCriticallyCountable hr`. -/
theorem isPostCriticallyCountable_of_isPcfIFS [Finite I] [Nonempty I] {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F)
    (hpcf : Dynamics.IsPcfIFS r F (hr.attractor : Set X)
      (NonautonomousIFS.ofAutonomous hr).codingMap) :
    IsPostCriticallyCountable hr :=
  ((isPcfIFS_iff_isPostCriticallyFinite hr).mp hpcf).2.isPostCriticallyCountable

/-- Sumi's postunbranched condition on an autonomous IFS: for every pair $i \ne i'$ whose pairwise
critical overlap $C_{i, i'} = F_i(J) \cap F_{i'}(J)$ is nonempty, there exists a unique infinite
code $\omega : \mathbb{N} \to I$ such that $F_i^{-1}(C_{i, i'}) = \{\Pi(\omega)\}$. -/
def IsPostunbranched {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) : Prop :=
  ∀ i i' : I, i ≠ i' →
    (pairwiseCriticalOverlap F (NonautonomousIFS.ofAutonomous hr).limitSet i i').Nonempty →
      ∃! ω : ℕ → I,
        F i ⁻¹' pairwiseCriticalOverlap F (NonautonomousIFS.ofAutonomous hr).limitSet i i' =
          {(NonautonomousIFS.ofAutonomous hr).codingMap ω}

/-- Unfolded formula for `IsPostunbranched`. -/
theorem isPostunbranched_def {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) :
    IsPostunbranched hr =
      (∀ i i' : I, i ≠ i' →
        (pairwiseCriticalOverlap F (NonautonomousIFS.ofAutonomous hr).limitSet i i').Nonempty →
          ∃! ω : ℕ → I,
            F i ⁻¹' pairwiseCriticalOverlap F (NonautonomousIFS.ofAutonomous hr).limitSet i i' =
              {(NonautonomousIFS.ofAutonomous hr).codingMap ω}) := by rfl

/-- Equivalence characterization for `IsPostunbranched`. -/
@[simp]
theorem isPostunbranched_iff {r : ℝ≥0} {F : I → X → X}
    {hr : Dynamics.IsHyperbolicIFSWith r F} :
    IsPostunbranched hr ↔
      ∀ i i' : I, i ≠ i' →
        (pairwiseCriticalOverlap F (NonautonomousIFS.ofAutonomous hr).limitSet i i').Nonempty →
          ∃! ω : ℕ → I,
            F i ⁻¹' pairwiseCriticalOverlap F (NonautonomousIFS.ofAutonomous hr).limitSet i i' =
              {(NonautonomousIFS.ofAutonomous hr).codingMap ω} := by rfl

/-- Every postunbranched autonomous IFS over a countable (in particular, finite) index set is
post-critically countable. -/
theorem IsPostunbranched.isPostCriticallyCountable [Countable I] {r : ℝ≥0} {F : I → X → X}
    {hr : Dynamics.IsHyperbolicIFSWith r F} (hpub : IsPostunbranched hr) :
    IsPostCriticallyCountable hr := by
  classical
  set J := (NonautonomousIFS.ofAutonomous hr).limitSet
  set π := (NonautonomousIFS.ofAutonomous hr).codingMap
  let P := {p : I × I // p.1 ≠ p.2 ∧ (pairwiseCriticalOverlap F J p.1 p.2).Nonempty}
  let codeOf : P → (ℕ → I) := fun p ↦ (hpub p.1.1 p.1.2 p.2.1 p.2.2).choose
  have hcode_eq : ∀ p : P, F p.1.1 ⁻¹' pairwiseCriticalOverlap F J p.1.1 p.1.2 = {π (codeOf p)} :=
    fun p ↦ (hpub p.1.1 p.1.2 p.2.1 p.2.2).choose_spec.1
  have hcode_uniq : ∀ (p : P) (ω : ℕ → I),
      F p.1.1 ⁻¹' pairwiseCriticalOverlap F J p.1.1 p.1.2 = {π ω} → ω = codeOf p :=
    fun p ω hω ↦ (hpub p.1.1 p.1.2 p.2.1 p.2.2).choose_spec.2 ω hω
  let U₀ : Set (ℕ → I) := Set.range codeOf
  have hU₀_count : U₀.Countable := Set.countable_range codeOf
  have hshift_sub : Dynamics.seqShift '' Dynamics.criticalSet F J π ⊆ U₀ := by
    rintro ν ⟨τ, hτ, rfl⟩
    rw [Dynamics.mem_criticalSet_iff, Dynamics.mem_criticalOverlap_iff] at hτ
    rcases hτ with ⟨i, i', hii', hxi, hxi'⟩
    let v : I := τ 0
    have hτ_eq : π τ = F v (π (Dynamics.seqShift τ)) := by
      conv_lhs => rw [← Dynamics.seqPrepend_zero_seqShift τ]
      exact codingMap_ofAutonomous_seqPrepend hr v (Dynamics.seqShift τ)
    have hvJ : F v (π (Dynamics.seqShift τ)) ∈ F v '' J :=
      ⟨π (Dynamics.seqShift τ), (NonautonomousIFS.ofAutonomous hr).codingMap_mem_limitSet _, rfl⟩
    have hw_ex :
        ∃ w : I, v ≠ w ∧ F v (π (Dynamics.seqShift τ)) ∈ pairwiseCriticalOverlap F J v w := by
      by_cases hvi : v = i
      · refine ⟨i', hvi ▸ hii', hvJ, ?_⟩
        rwa [← hτ_eq]
      · refine ⟨i, hvi, hvJ, ?_⟩
        rwa [← hτ_eq]
    rcases hw_ex with ⟨w, hvw, hmem_vw⟩
    let p : P := ⟨(v, w), ⟨hvw, ⟨F v (π (Dynamics.seqShift τ)), hmem_vw⟩⟩⟩
    have hmem_pre : π (Dynamics.seqShift τ) ∈ F v ⁻¹' pairwiseCriticalOverlap F J v w := hmem_vw
    have hπ_eq : π (Dynamics.seqShift τ) = π (codeOf p) := by
      have hp_eq := hcode_eq p
      dsimp only [p] at hp_eq
      rw [hp_eq, Set.mem_singleton_iff] at hmem_pre
      exact hmem_pre
    have hν_eq : Dynamics.seqShift τ = codeOf p :=
      hcode_uniq p (Dynamics.seqShift τ) (by dsimp only [p]; rw [hπ_eq]; exact hcode_eq p)
    exact ⟨p, hν_eq.symm⟩
  have hpost_sub : autonomousPostCriticalSet hr ⊆ ⋃ m : ℕ, Dynamics.seqShift^[m] '' U₀ := by
    rintro ω hω
    rw [mem_autonomousPostCriticalSet_iff, Dynamics.mem_postCriticalSet_iff] at hω
    rcases hω with ⟨m, τ, hτ, rfl⟩
    refine Set.mem_iUnion.mpr ⟨m, Dynamics.seqShift τ, hshift_sub ⟨τ, hτ, rfl⟩, ?_⟩
    rw [← Function.iterate_succ_apply]
  exact (Set.countable_iUnion fun m ↦ hU₀_count.image (Dynamics.seqShift^[m])).mono hpost_sub

end PostCriticallyCountableDefs

/-! ### 2. Random subset IFSs and almost-sure total disconnectedness -/

/-- The type of nonempty subsets of an index type `I`. -/
abbrev NonemptySubsets (I : Type v) : Type v := {S : Set I // S.Nonempty}

/-- Canonical injection of stage-`k` words for a subset sequence `ω : ℕ → NonemptySubsets I` into
stage-`k` words over the ambient alphabet `I`. -/
def liftSubStageWord {I : Type v} {ω : ℕ → NonemptySubsets I} :
    ∀ k : ℕ, StageWord (fun j ↦ (ω j).1) 0 k → StageWord (fun _ ↦ I) 0 k
  | 0, _ => stageWordNil (fun _ ↦ I) 0
  | k + 1, u =>
      stageWordSnoc (Nat.zero_le k)
        (liftSubStageWord k (phiVertex (Nat.zero_le k) u))
        (lastCoord (Nat.zero_le k) u).1

/-- Injectivity of `liftSubStageWord k`. -/
theorem injective_liftSubStageWord {I : Type v} {ω : ℕ → NonemptySubsets I} (k : ℕ) :
    Function.Injective (liftSubStageWord (ω := ω) k) := by
  induction k with
  | zero => intro _ _ _; exact Subsingleton.elim _ _
  | succ k ih =>
    intro u₁ u₂ h
    dsimp only [liftSubStageWord] at h
    have hphi : phiVertex (Nat.zero_le k) u₁ = phiVertex (Nat.zero_le k) u₂ := by
      apply ih
      simpa using congrArg (phiVertex (Nat.zero_le k)) h
    have hlast : lastCoord (Nat.zero_le k) u₁ = lastCoord (Nat.zero_le k) u₂ := by
      apply Subtype.ext
      simpa using congrArg (lastCoord (Nat.zero_le k)) h
    rw [← stageWordSnoc_phiVertex_lastCoord (Nat.zero_le k) u₁,
      ← stageWordSnoc_phiVertex_lastCoord (Nat.zero_le k) u₂, hphi, hlast]

/-- Compatibility of `liftSubStageWord` with `prefixWord`. -/
@[simp]
theorem liftSubStageWord_prefixWord {I : Type v} {ω : ℕ → NonemptySubsets I}
    (α : ∀ j : ℕ, (ω j).1) (k : ℕ) :
    liftSubStageWord k (prefixWord α k) = prefixWord (fun j ↦ (α j).1) k := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    dsimp only [liftSubStageWord]
    rw [phiVertex_prefixWord, lastCoord_prefixWord, ih,
      ← lastCoord_prefixWord (fun j ↦ (α j).1) k,
      ← phiVertex_prefixWord (fun j ↦ (α j).1) k,
      stageWordSnoc_phiVertex_lastCoord]

namespace NonautonomousIFS

section SubIFS

variable {X : Type u} [MetricSpace X] {I : Type v}

/-- Non-autonomous IFS $(\{F_i\}_{i \in I^{(j+1)}})_{j=0}^\infty$ obtained from an autonomous
hyperbolic IFS `hr` by restricting at each stage `j` to `(ω j).1 ⊆ I`. -/
def subIFS {r : ℝ≥0} {F : I → X → X} (hr : Dynamics.IsHyperbolicIFSWith r F)
    (ω : ℕ → NonemptySubsets I) : NonautonomousIFS X (fun j ↦ (ω j).1) where
  contractionFactor := r
  contractionFactor_lt_one := hr.lt_one
  map _ i := F i.1
  lipschitz _ i := hr.lipschitzWith i.1

/-- Contraction factor of `subIFS hr ω`. -/
@[simp]
theorem subIFS_contractionFactor {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (ω : ℕ → NonemptySubsets I) :
    (subIFS hr ω).contractionFactor = r := by rfl

/-- Stage-`j` contraction map of `subIFS hr ω`. -/
@[simp]
theorem subIFS_map {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (ω : ℕ → NonemptySubsets I)
    (j : ℕ) (i : (ω j).1) :
    (subIFS hr ω).map j i = F i.1 := by rfl

/-- Stage map of `subIFS hr ω` on any stage-`k` word `u` agrees with `ofAutonomous hr` on
`liftSubStageWord k u`. -/
theorem stageMap_subIFS_eq_ofAutonomous {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) {ω : ℕ → NonemptySubsets I}
    (k : ℕ) (u : StageWord (fun j ↦ (ω j).1) 0 k) :
    (subIFS hr ω).stageMap u = (ofAutonomous hr).stageMap (liftSubStageWord k u) := by
  induction k with
  | zero =>
    rw [(subIFS hr ω).stageMap_zero, (ofAutonomous hr).stageMap_zero]
  | succ k ih =>
    dsimp only [liftSubStageWord]
    rw [(subIFS hr ω).stageMap_succ_right (Nat.zero_le k),
      (ofAutonomous hr).stageMap_succ_right (Nat.zero_le k),
      phiVertex_stageWordSnoc, lastCoord_stageWordSnoc, ih,
      subIFS_map, ofAutonomous_map]

/-- Stage map of `subIFS hr ω` on `prefixWord α k` agrees with `ofAutonomous hr` on the underlying
`I`-valued sequence. -/
theorem stageMap_subIFS_prefixWord {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (ω : ℕ → NonemptySubsets I)
    (α : ∀ j : ℕ, (ω j).1) (k : ℕ) :
    (subIFS hr ω).stageMap (prefixWord α k) =
      (ofAutonomous hr).stageMap (prefixWord (fun j ↦ (α j).1) k) := by
  rw [stageMap_subIFS_eq_ofAutonomous, liftSubStageWord_prefixWord]

/-- The coding map of `subIFS hr ω` is the restriction of the coding map of `ofAutonomous hr`. -/
@[simp]
theorem codingMap_subIFS [CompactSpace X] [Nonempty X] {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (ω : ℕ → NonemptySubsets I)
    (α : ∀ j : ℕ, (ω j).1) :
    (subIFS hr ω).codingMap α = (ofAutonomous hr).codingMap (fun j ↦ (α j).1) := by
  symm
  rw [(subIFS hr ω).eq_codingMap_iff]
  intro k
  rw [stageMap_subIFS_prefixWord hr ω α k]
  exact (ofAutonomous hr).codingMap_mem_stageMap_univ (fun j ↦ (α j).1) k

end SubIFS

end NonautonomousIFS

section RandomTotallyDisconnected

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] {I : Type v}

/-- Deterministic injectivity of `(subIFS hr ω).codingMap`: if every branch `F i` is injective and
`autonomousPostCriticalSet hr` is disjoint from $\bigcup_{m \ge 0} \prod_{j \ge 0} I^{(m+j+1)}$,
then `(NonautonomousIFS.subIFS hr ω).codingMap` is injective. -/
theorem injective_codingMap_subIFS_of_disjoint {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (hinj : ∀ i : I, Function.Injective (F i))
    {ω : ℕ → NonemptySubsets I}
    (hdisj : Disjoint (autonomousPostCriticalSet hr)
      (⋃ m : ℕ, {β : ℕ → I | ∀ j : ℕ, β j ∈ (ω (m + j)).1})) :
    Function.Injective (NonautonomousIFS.subIFS hr ω).codingMap := by
  intro α₁ α₂ h_eq
  by_contra hne
  have hne_coord : ∃ n₀ : ℕ, (α₁ n₀).1 ≠ (α₂ n₀).1 := by
    by_contra hall
    push Not at hall
    exact hne (funext fun j ↦ Subtype.ext (hall j))
  rcases hne_coord with ⟨n₀, hn₀⟩
  let β₁ : ℕ → I := fun j ↦ (α₁ j).1
  let β₂ : ℕ → I := fun j ↦ (α₂ j).1
  obtain ⟨n, _, hpre, hβn⟩ := Dynamics.exists_first_ne_of_ne (α := β₁) (β := β₂) hn₀
  rw [NonautonomousIFS.codingMap_subIFS, NonautonomousIFS.codingMap_subIFS] at h_eq
  have hpref : prefixWord β₁ n = prefixWord β₂ n := prefixWord_congr hpre
  have hshift₁ : tailCode β₁ n = Dynamics.seqShift^[n] β₁ := by
    funext m; simp [tailCode_apply, Nat.add_comm n m]
  have hshift₂ : tailCode β₂ n = Dynamics.seqShift^[n] β₂ := by
    funext m; simp [tailCode_apply, Nat.add_comm n m]
  rw [(NonautonomousIFS.ofAutonomous hr).codingMap_eq_stageMap_shift β₁ n,
    (NonautonomousIFS.ofAutonomous hr).codingMap_eq_stageMap_shift β₂ n,
    NonautonomousIFS.shift_ofAutonomous, ← hpref, hshift₁, hshift₂,
    NonautonomousIFS.stageMap_ofAutonomous_prefixWord] at h_eq
  have htail_eq :
      (NonautonomousIFS.ofAutonomous hr).codingMap (Dynamics.seqShift^[n] β₁) =
        (NonautonomousIFS.ofAutonomous hr).codingMap (Dynamics.seqShift^[n] β₂) :=
    Dynamics.injective_wordMap hinj _ h_eq
  let τ₁ := Dynamics.seqShift^[n] β₁
  let τ₂ := Dynamics.seqShift^[n] β₂
  have hτ0 : τ₁ 0 ≠ τ₂ 0 := by
    simpa [τ₁, τ₂] using hβn
  have hτ₁_img :
      (NonautonomousIFS.ofAutonomous hr).codingMap τ₁ ∈
        F (τ₁ 0) '' (NonautonomousIFS.ofAutonomous hr).limitSet := by
    refine ⟨(NonautonomousIFS.ofAutonomous hr).codingMap (Dynamics.seqShift τ₁),
      (NonautonomousIFS.ofAutonomous hr).codingMap_mem_limitSet _, ?_⟩
    rw [← codingMap_ofAutonomous_seqPrepend hr (τ₁ 0) (Dynamics.seqShift τ₁),
      Dynamics.seqPrepend_zero_seqShift]
  have hτ₂_img :
      (NonautonomousIFS.ofAutonomous hr).codingMap τ₁ ∈
        F (τ₂ 0) '' (NonautonomousIFS.ofAutonomous hr).limitSet := by
    rw [htail_eq]
    refine ⟨(NonautonomousIFS.ofAutonomous hr).codingMap (Dynamics.seqShift τ₂),
      (NonautonomousIFS.ofAutonomous hr).codingMap_mem_limitSet _, ?_⟩
    rw [← codingMap_ofAutonomous_seqPrepend hr (τ₂ 0) (Dynamics.seqShift τ₂),
      Dynamics.seqPrepend_zero_seqShift]
  have hcrit : τ₁ ∈ Dynamics.criticalSet F
      (NonautonomousIFS.ofAutonomous hr).limitSet
      (NonautonomousIFS.ofAutonomous hr).codingMap :=
    Dynamics.mem_criticalSet_iff.mpr
      (Dynamics.mem_criticalOverlap_iff.mpr ⟨τ₁ 0, τ₂ 0, hτ0, hτ₁_img, hτ₂_img⟩)
  have hpost : Dynamics.seqShift τ₁ ∈ autonomousPostCriticalSet hr :=
    Dynamics.mem_postCriticalSet_iff.mpr ⟨0, τ₁, hcrit, rfl⟩
  have hprod : Dynamics.seqShift τ₁ ∈ ⋃ m : ℕ, {β : ℕ → I | ∀ j : ℕ, β j ∈ (ω (m + j)).1} := by
    refine Set.mem_iUnion.mpr ⟨n + 1, fun j ↦ ?_⟩
    have hidx : Dynamics.seqShift τ₁ j = (α₁ ((n + 1) + j)).1 := by
      dsimp only [τ₁, β₁]
      rw [Dynamics.seqShift_apply, Dynamics.seqShift_iterate]
      exact congrArg (fun k ↦ (α₁ k).1) (by omega)
    rw [hidx]
    exact (α₁ ((n + 1) + j)).2
  exact Set.disjoint_left.mp hdisj hpost hprod

/-- Deterministic total disconnectedness of `(subIFS hr ω).limitSet` when `I` is finite, every
branch `F i` is injective, and `autonomousPostCriticalSet hr` avoids all shifted sequence spaces. -/
theorem isTotallyDisconnected_limitSet_subIFS_of_disjoint [Finite I] {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (hinj : ∀ i : I, Function.Injective (F i))
    {ω : ℕ → NonemptySubsets I}
    (hdisj : Disjoint (autonomousPostCriticalSet hr)
      (⋃ m : ℕ, {β : ℕ → I | ∀ j : ℕ, β j ∈ (ω (m + j)).1})) :
    IsTotallyDisconnected (NonautonomousIFS.subIFS hr ω).limitSet := by
  let _ : ∀ j, TopologicalSpace (ω j).1 := fun _ ↦ ⊥
  have _ : ∀ j, DiscreteTopology (ω j).1 := fun _ ↦ ⟨rfl⟩
  have _ : ∀ j, CompactSpace (ω j).1 := fun _ ↦ Finite.compactSpace
  have _ : ∀ j, TotallyDisconnectedSpace (ω j).1 := fun j ↦
    ⟨fun t _ ht x hx y hy ↦ by
      by_contra hxy
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp ht {x} ({x}ᶜ)
        (isClosed_discrete _) (isClosed_discrete _)
        (fun z _ ↦ em (z = x)) (by simp) with hx_sub | hxc_sub
      · exact hxy (Set.mem_singleton_iff.mp (hx_sub hy)).symm
      · exact hxc_sub hx rfl⟩
  have hcont : Continuous (NonautonomousIFS.subIFS hr ω).codingMap :=
    (NonautonomousIFS.subIFS hr ω).continuous_codingMap
  have hemb : Topology.IsEmbedding (NonautonomousIFS.subIFS hr ω).codingMap :=
    (hcont.isClosedEmbedding (injective_codingMap_subIFS_of_disjoint hr hinj hdisj)).isEmbedding
  rw [NonautonomousIFS.limitSet_def, hemb.isTotallyDisconnected_range]
  infer_instance

/-- Subtype `TotallyDisconnectedSpace` version of
`isTotallyDisconnected_limitSet_subIFS_of_disjoint`. -/
theorem totallyDisconnectedSpace_limitSet_subIFS_of_disjoint [Finite I] {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (hinj : ∀ i : I, Function.Injective (F i))
    {ω : ℕ → NonemptySubsets I}
    (hdisj : Disjoint (autonomousPostCriticalSet hr)
      (⋃ m : ℕ, {β : ℕ → I | ∀ j : ℕ, β j ∈ (ω (m + j)).1})) :
    TotallyDisconnectedSpace ↥(NonautonomousIFS.subIFS hr ω).limitSet :=
  totallyDisconnectedSpace_subtype_iff.mpr
    (isTotallyDisconnected_limitSet_subIFS_of_disjoint hr hinj hdisj)

/-- Under an infinite product probability measure `Measure.infinitePi (fun _ ↦ μ)`, any fixed
infinite sequence `β : ℕ → I` avoids eventual stagewise membership with probability `1` whenever
each letter has positive single-step deletion probability. -/
theorem measure_forall_mem_eq_zero_of_infinitePi [Finite I]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {toSub : α → NonemptySubsets I}
    (hmeas : ∀ i : I, MeasurableSet {a : α | i ∉ (toSub a).1})
    (hpos : ∀ i : I, 0 < μ {a : α | i ∉ (toSub a).1})
    (β : ℕ → I) (m : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) {ω | ∀ j : ℕ, β j ∈ (toSub (ω (m + j))).1} = 0 := by
  classical
  cases nonempty_fintype I
  have hmeas_in : ∀ i : I, MeasurableSet {a : α | i ∈ (toSub a).1} := fun i ↦ by
    simpa only [Set.compl_ofPred, Decidable.not_not] using (hmeas i).compl
  have hlt_one : ∀ i : I, μ {a : α | i ∈ (toSub a).1} < 1 := fun i ↦ by
    have hsum : μ {a : α | i ∈ (toSub a).1} + μ {a : α | i ∉ (toSub a).1} = 1 := by
      have heq : {a : α | i ∉ (toSub a).1} = {a : α | i ∈ (toSub a).1}ᶜ := rfl
      rw [heq, measure_compl (hmeas_in i) (measure_ne_top μ _), measure_univ,
        add_tsub_cancel_of_le (prob_le_one (μ := μ))]
    have hne : μ {a : α | i ∈ (toSub a).1} ≠ 1 := by
      intro h1
      rw [h1] at hsum
      have h0 : μ {a : α | i ∉ (toSub a).1} = 0 :=
        ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hsum)
      exact (hpos i).ne' h0
    exact lt_of_le_of_ne prob_le_one hne
  let q : ℝ≥0∞ := Finset.univ.sup' ⟨β 0, Finset.mem_univ _⟩ fun i ↦ μ {a : α | i ∈ (toSub a).1}
  have hq_lt : q < 1 := (Finset.sup'_lt_iff ⟨β 0, Finset.mem_univ _⟩).mpr fun i _ ↦ hlt_one i
  have hle_K : ∀ K : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ μ) {ω | ∀ j : ℕ, β j ∈ (toSub (ω (m + j))).1} ≤ q ^ K := by
    intro K
    let s : Finset ℕ := (Finset.range K).map ⟨fun j ↦ m + j, add_right_injective m⟩
    have hs_card : s.card = K := by simp [s]
    let C : Set (ℕ → α) := (s : Set ℕ).pi fun r ↦ {a : α | β (r - m) ∈ (toSub a).1}
    have hsub : {ω | ∀ j : ℕ, β j ∈ (toSub (ω (m + j))).1} ⊆ C := by
      intro ω hω r hr
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hr) with ⟨j, _, rfl⟩
      change β (m + j - m) ∈ (toSub (ω (m + j))).1
      rw [Nat.add_sub_cancel_left]
      exact hω j
    calc
      Measure.infinitePi (fun _ : ℕ ↦ μ) {ω | ∀ j : ℕ, β j ∈ (toSub (ω (m + j))).1}
          ≤ Measure.infinitePi (fun _ : ℕ ↦ μ) C := measure_mono hsub
      _ = ∏ r ∈ s, μ {a : α | β (r - m) ∈ (toSub a).1} :=
          Measure.infinitePi_pi (fun _ : ℕ ↦ μ) (fun r _ ↦ hmeas_in (β (r - m)))
      _ ≤ ∏ _r ∈ s, q := by
          gcongr with r _
          exact Finset.le_sup' (fun i ↦ μ {a : α | i ∈ (toSub a).1}) (Finset.mem_univ (β (r - m)))
      _ = q ^ K := by rw [Finset.prod_const, hs_card]
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt) (Filter.Eventually.of_forall hle_K))

private lemma measure_forall_mem_eq_zero_of_iIndepFun [Finite I]
    {Ω : Type w} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {α : Type*} [mα : MeasurableSpace α] {toSub : α → NonemptySubsets I}
    {ℐ : ℕ → Ω → α} (hindep : ProbabilityTheory.iIndepFun ℐ P)
    (hid : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (ℐ j) (ℐ 0) P P)
    (hmeas : ∀ i : I, MeasurableSet {a : α | i ∉ (toSub a).1})
    (hpos : ∀ i : I, 0 < P {ω | i ∉ (toSub (ℐ 0 ω)).1})
    (β : ℕ → I) (m : ℕ) :
    P {ω | ∀ j : ℕ, β j ∈ (toSub (ℐ (m + j) ω)).1} = 0 := by
  classical
  cases nonempty_fintype I
  have hmeas_in : ∀ i : I, MeasurableSet {a : α | i ∈ (toSub a).1} := fun i ↦ by
    simpa only [Set.compl_ofPred, Decidable.not_not] using (hmeas i).compl
  let μ₀ : Measure α := P.map (ℐ 0)
  have _ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hid 0).aemeasurable_snd MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hμ₀_in : ∀ i : I, μ₀ {a : α | i ∈ (toSub a).1} = P (ℐ 0 ⁻¹' {a : α | i ∈ (toSub a).1}) :=
    fun i ↦ Measure.map_apply_of_aemeasurable (hid 0).aemeasurable_snd (hmeas_in i)
  have hμ₀_out : ∀ i : I, μ₀ {a : α | i ∉ (toSub a).1} = P (ℐ 0 ⁻¹' {a : α | i ∉ (toSub a).1}) :=
    fun i ↦ Measure.map_apply_of_aemeasurable (hid 0).aemeasurable_snd (hmeas i)
  have hlt_one : ∀ i : I, P (ℐ 0 ⁻¹' {a : α | i ∈ (toSub a).1}) < 1 := fun i ↦ by
    rw [← hμ₀_in i]
    have hsum : μ₀ {a : α | i ∈ (toSub a).1} + μ₀ {a : α | i ∉ (toSub a).1} = 1 := by
      have heq : {a : α | i ∉ (toSub a).1} = {a : α | i ∈ (toSub a).1}ᶜ := rfl
      rw [heq, measure_compl (hmeas_in i) (measure_ne_top μ₀ _), measure_univ,
        add_tsub_cancel_of_le (prob_le_one (μ := μ₀))]
    have hne : μ₀ {a : α | i ∈ (toSub a).1} ≠ 1 := by
      intro h1
      rw [h1] at hsum
      have h0 : μ₀ {a : α | i ∉ (toSub a).1} = 0 :=
        ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using hsum)
      rw [hμ₀_out i] at h0
      exact (hpos i).ne' h0
    exact lt_of_le_of_ne prob_le_one hne
  let q : ℝ≥0∞ :=
    Finset.univ.sup' ⟨β 0, Finset.mem_univ _⟩ fun i ↦ P (ℐ 0 ⁻¹' {a : α | i ∈ (toSub a).1})
  have hq_lt : q < 1 := (Finset.sup'_lt_iff ⟨β 0, Finset.mem_univ _⟩).mpr fun i _ ↦ hlt_one i
  have hle_K : ∀ K : ℕ, P {ω | ∀ j : ℕ, β j ∈ (toSub (ℐ (m + j) ω)).1} ≤ q ^ K := by
    intro K
    let s : Finset ℕ := (Finset.range K).map ⟨fun j ↦ m + j, add_right_injective m⟩
    have hs_card : s.card = K := by simp [s]
    let f : ℕ → Set Ω := fun r ↦ ℐ r ⁻¹' {a : α | β (r - m) ∈ (toSub a).1}
    have hsub : {ω | ∀ j : ℕ, β j ∈ (toSub (ℐ (m + j) ω)).1} ⊆ ⋂ r ∈ s, f r := by
      intro ω hω
      refine Set.mem_iInter₂.mpr fun r hr ↦ ?_
      rcases Finset.mem_map.mp hr with ⟨j, _, rfl⟩
      change β (m + j - m) ∈ (toSub (ℐ (m + j) ω)).1
      rw [Nat.add_sub_cancel_left]
      exact hω j
    calc
      P {ω | ∀ j : ℕ, β j ∈ (toSub (ℐ (m + j) ω)).1}
          ≤ P (⋂ r ∈ s, f r) := measure_mono hsub
      _ = ∏ r ∈ s, P (f r) :=
          hindep.meas_biInter fun r _ ↦ ⟨{a : α | β (r - m) ∈ (toSub a).1},
            hmeas_in (β (r - m)), rfl⟩
      _ = ∏ r ∈ s, P (ℐ 0 ⁻¹' {a : α | β (r - m) ∈ (toSub a).1}) :=
          Finset.prod_congr rfl fun r _ ↦ (hid r).measure_mem_eq (hmeas_in (β (r - m)))
      _ ≤ ∏ _r ∈ s, q := by
          gcongr with r _
          exact Finset.le_sup' (fun i ↦ P (ℐ 0 ⁻¹' {a : α | i ∈ (toSub a).1}))
            (Finset.mem_univ (β (r - m)))
      _ = q ^ K := by rw [Finset.prod_const, hs_card]
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt) (Filter.Eventually.of_forall hle_K))

/-- Countable-union reduction: if every fixed sequence `β` and shift `m` has `P`-null survival
probability in `subAt`, then `autonomousPostCriticalSet hr` is `P`-almost surely disjoint from
all shifted sequence spaces whenever `hr` is post-critically countable. -/
theorem ae_disjoint_of_forall_eq_zero {Ω : Type w} [MeasurableSpace Ω] (P : Measure Ω)
    {r : ℝ≥0} {F : I → X → X} {hr : Dynamics.IsHyperbolicIFSWith r F}
    (hpcc : IsPostCriticallyCountable hr)
    (subAt : ℕ → Ω → NonemptySubsets I)
    (hzero : ∀ (β : ℕ → I) (m : ℕ), P {ω | ∀ j : ℕ, β j ∈ (subAt (m + j) ω).1} = 0) :
    ∀ᵐ ω ∂P, Disjoint (autonomousPostCriticalSet hr)
      (⋃ m : ℕ, {β : ℕ → I | ∀ j : ℕ, β j ∈ (subAt (m + j) ω).1}) := by
  rw [ae_iff]
  have _ : Countable ↥(autonomousPostCriticalSet hr) := hpcc.to_subtype
  have hsub :
      {ω : Ω | ¬ Disjoint (autonomousPostCriticalSet hr)
        (⋃ m : ℕ, {β : ℕ → I | ∀ j : ℕ, β j ∈ (subAt (m + j) ω).1})} ⊆
      ⋃ (p : ↥(autonomousPostCriticalSet hr)) (m : ℕ),
        {ω : Ω | ∀ j : ℕ, p.1 j ∈ (subAt (m + j) ω).1} := by
    intro ω hnot
    rw [Set.mem_ofPred_eq, Set.not_disjoint_iff] at hnot
    rcases hnot with ⟨β, hβP, hβU⟩
    rcases Set.mem_iUnion.mp hβU with ⟨m, hβm⟩
    exact Set.mem_iUnion.mpr ⟨⟨β, hβP⟩, Set.mem_iUnion.mpr ⟨m, hβm⟩⟩
  refine measure_mono_null hsub ?_
  rw [measure_iUnion_null_iff]
  intro p
  rw [measure_iUnion_null_iff]
  intro m
  exact hzero p.1 m

/-- Almost-sure disjointness of `autonomousPostCriticalSet hr` from all shifted infinite product
alphabets under `Measure.infinitePi (fun _ : ℕ ↦ μ)`. -/
theorem ae_disjoint_autonomousPostCriticalSet [Finite I]
    [MeasurableSpace (NonemptySubsets I)] [DiscreteMeasurableSpace (NonemptySubsets I)]
    {r : ℝ≥0} {F : I → X → X} {hr : Dynamics.IsHyperbolicIFSWith r F}
    (hpcc : IsPostCriticallyCountable hr)
    (μ : Measure (NonemptySubsets I)) [IsProbabilityMeasure μ]
    (hpos : ∀ i : I, 0 < μ {S : NonemptySubsets I | i ∉ S.1}) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ),
      Disjoint (autonomousPostCriticalSet hr)
        (⋃ m : ℕ, {β : ℕ → I | ∀ j : ℕ, β j ∈ (ω (m + j)).1}) :=
  ae_disjoint_of_forall_eq_zero (Measure.infinitePi fun _ : ℕ ↦ μ) hpcc (fun r ω ↦ ω r)
    fun β m ↦ measure_forall_mem_eq_zero_of_infinitePi μ (toSub := id)
      (fun _ ↦ DiscreteMeasurableSpace.forall_measurableSet _) hpos β m

/-- Almost-sure total disconnectedness of random subset non-autonomous limit sets on the infinite
product space `ℕ → NonemptySubsets I` under `Measure.infinitePi (fun _ : ℕ ↦ μ)`. -/
theorem ae_isTotallyDisconnected_limitSet_subIFS [Finite I]
    [MeasurableSpace (NonemptySubsets I)] [DiscreteMeasurableSpace (NonemptySubsets I)]
    {r : ℝ≥0} {F : I → X → X} (hr : Dynamics.IsHyperbolicIFSWith r F)
    (hpcc : IsPostCriticallyCountable hr) (hinj : ∀ i : I, Function.Injective (F i))
    (μ : Measure (NonemptySubsets I)) [IsProbabilityMeasure μ]
    (hpos : ∀ i : I, 0 < μ {S : NonemptySubsets I | i ∉ S.1}) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ),
      IsTotallyDisconnected (NonautonomousIFS.subIFS hr ω).limitSet :=
  (ae_disjoint_autonomousPostCriticalSet hpcc μ hpos).mono fun _ hdisj ↦
    isTotallyDisconnected_limitSet_subIFS_of_disjoint hr hinj hdisj

/-- Subtype `TotallyDisconnectedSpace` form of `ae_isTotallyDisconnected_limitSet_subIFS`. -/
theorem ae_totallyDisconnectedSpace_limitSet_subIFS [Finite I]
    [MeasurableSpace (NonemptySubsets I)] [DiscreteMeasurableSpace (NonemptySubsets I)]
    {r : ℝ≥0} {F : I → X → X} (hr : Dynamics.IsHyperbolicIFSWith r F)
    (hpcc : IsPostCriticallyCountable hr) (hinj : ∀ i : I, Function.Injective (F i))
    (μ : Measure (NonemptySubsets I)) [IsProbabilityMeasure μ]
    (hpos : ∀ i : I, 0 < μ {S : NonemptySubsets I | i ∉ S.1}) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ μ),
      TotallyDisconnectedSpace ↥(NonautonomousIFS.subIFS hr ω).limitSet :=
  (ae_isTotallyDisconnected_limitSet_subIFS hr hpcc hinj μ hpos).mono fun _ htd ↦
    totallyDisconnectedSpace_subtype_iff.mpr htd

/-- Almost-sure total disconnectedness of the random non-autonomous limit set generated by any
independent and identically distributed sequence `ℐ : ℕ → Ω → NonemptySubsets I` on an arbitrary
probability space `(Ω, P)` with positive single-index deletion probabilities. -/
theorem ae_isTotallyDisconnected_limitSet_of_iIndepFun [Finite I]
    [MeasurableSpace (NonemptySubsets I)] [DiscreteMeasurableSpace (NonemptySubsets I)]
    {Ω : Type w} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {r : ℝ≥0} {F : I → X → X} (hr : Dynamics.IsHyperbolicIFSWith r F)
    (hpcc : IsPostCriticallyCountable hr) (hinj : ∀ i : I, Function.Injective (F i))
    {ℐ : ℕ → Ω → NonemptySubsets I}
    (hindep : ProbabilityTheory.iIndepFun ℐ P)
    (hid : ∀ j : ℕ, ProbabilityTheory.IdentDistrib (ℐ j) (ℐ 0) P P)
    (hpos : ∀ i : I, 0 < P {ω : Ω | i ∉ (ℐ 0 ω).1}) :
    ∀ᵐ ω ∂P, IsTotallyDisconnected (NonautonomousIFS.subIFS hr (fun j ↦ ℐ j ω)).limitSet := by
  refine (ae_disjoint_of_forall_eq_zero P hpcc ℐ fun β m ↦
    measure_forall_mem_eq_zero_of_iIndepFun P (toSub := id) hindep hid
      (fun _ ↦ DiscreteMeasurableSpace.forall_measurableSet _) hpos β m).mono fun ω hdisj ↦ ?_
  exact isTotallyDisconnected_limitSet_subIFS_of_disjoint hr hinj hdisj

end RandomTotallyDisconnected

end Papers.arxiv_2510_23255
