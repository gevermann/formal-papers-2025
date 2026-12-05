module

/- Source paper attribution (adapted work):
   Adapted from: Jonathan Meddaugh and Elyssa Stephens,
   "Shadowing with small diameter sets of bounded cardinality",
   arXiv:2509.04312 (v1), https://arxiv.org/abs/2509.04312v1.
   Copyright (c) 2025 Jonathan Meddaugh and Elyssa Stephens. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.SymbolicDynamics.CantorMetric
public import PaperLib.Dynamics.SymbolicDynamics.Marker
public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import PaperLib.Dynamics.Topological.Expansivity

/-!
# Symbolic Dynamics Preliminaries, Cylinder Metrics, Languages, and SFT Overlap

Symbolic-dynamical foundations for Meddaugh and Stephens, *"Shadowing with small diameter sets of
bounded cardinality"* (`arXiv:2509.04312v1`, Section 2, lines 197–210, and Section 3, line 331),
for both two-sided (`ℤ`) and forward (`ℕ`) subshifts inside namespace
`Papers.arxiv_2509_04312.SymbolicDynamics.FullShift`:

1. **Symmetric two-sided shift cylinder metric and subshift homeomorphisms**:
   `symmetricShiftMetricSpace` (instantiating canonical
   `SymbolicDynamics.FullShift.Exhaustion.intStandard.cantorMetricSpace` from
   `PaperLib.Dynamics.SymbolicDynamics.CantorMetric`),
   `symmetricShiftDist_lt_two_inv_pow_iff`,
   `symmetricShiftDist_le_two_inv_pow_iff`, `symmetricShiftDist_eq_sSup`,
   `sInf_two_inv_pow_ne_eq_zero_bool`, `Subshift.shiftHomeomorph` (aliasing canonical
   `_root_.Dynamics.subshiftShiftHomeomorph` from
   `PaperLib.Dynamics.SymbolicDynamics.Marker`), `Subshift.symmetricMetricSpace`, and
   `Subshift.oneSidedMetricSpace`.
2. **Subwords, allowable words, languages, compactness gluing, and SFT overlap**: `intSubword`,
   `Subshift.wordsOfLengthZ`, `Subshift.languageZ`, `Subshift.wordsOfLengthNat`,
   `Subshift.languageNat`, `Subshift.mem_of_forall_exists_intSubword_mem`,
   `Subshift.isOfFiniteType_iff_exists_overlapZ`,
   and `Subshift.isOfFiniteType_iff_exists_overlapNat`.

## Main declarations

* `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.symmetricShiftMetricSpace` (instantiating
  canonical `SymbolicDynamics.FullShift.Exhaustion.intStandard.cantorMetricSpace`),
  `symmetricShiftDist_eq_sSup`, `sInf_two_inv_pow_ne_eq_zero_bool`, `Subshift.shiftHomeomorph`
  (alias of `_root_.Dynamics.subshiftShiftHomeomorph`), `Subshift.symmetricMetricSpace`,
  `Subshift.oneSidedMetricSpace`.
* `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.Subshift.wordsOfLengthZ`,
  `Subshift.languageZ`, `Subshift.wordsOfLengthNat`, `Subshift.languageNat`,
  `Subshift.isOfFiniteType_iff_exists_overlapZ`, `Subshift.isOfFiniteType_iff_exists_overlapNat`.

## Source correspondence

* `arXiv:2509.04312v1` (`ShadowingBySmallSetsOfBoundedCardinality.tex`) inside namespace
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift`:
  - Section 2 (lines 197–210): `intSubword`, `symmetricShiftMetricSpace`,
    `symmetricShiftDist_eq_sSup`, `Subshift.shiftHomeomorph`, `Subshift.symmetricMetricSpace`,
    `Subshift.oneSidedMetricSpace`, `Subshift.wordsOfLengthZ`, `Subshift.languageZ`,
    `Subshift.wordsOfLengthNat`, `Subshift.languageNat`.
  - Section 3 (line 331): `Subshift.isOfFiniteType_iff_exists_overlapZ`,
    `Subshift.isOfFiniteType_iff_exists_overlapNat`.

## Formalization notes

* Section 2 (line 200) prints $d(x, y) = \inf\{2^{-i} : x_{[-i,i]} \neq y_{[-i,i]}\}$ on
  $\mathcal{A}^{\mathbb{Z}}$; for $x \neq y$ the set of disagreeing radii is unbounded so its
  infimum is $0$ (`sInf_two_inv_pow_ne_eq_zero_bool`). Replacing $\inf$ by $\sup$ ($0$ if $x = y$)
  yields `symmetricShiftMetricSpace` and `symmetricShiftDist_eq_sSup`.
* Section 3 (line 331) transposes $v$ and $w$ in the SFT word-overlap characterization ($uv, vw \in
  \mathcal{B}(X)$ with $w \in \mathcal{B}_n(X)$, $n \ge M \implies uvw \in \mathcal{B}(X)$);
  `Subshift.isOfFiniteType_iff_exists_overlapZ` and `Subshift.isOfFiniteType_iff_exists_overlapNat`
  formalize $uw, wv \in \mathcal{B}(X) \implies uwv \in \mathcal{B}(X)$, while
  `not_exists_suffix_overlap_no101SubshiftZ` / `Nat` in `SubshiftShadowing.lean` refute the literal
  transposition on the $2$-step SFT forbidding `101`.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2509_04312.SymbolicDynamics.FullShift
open Function Set _root_.SymbolicDynamics.FullShift
/-! ### 1. Symmetric two-sided shift cylinder metric and subshift homeomorphism -/

section SymmetricShiftMetric
/-- Symmetric cylinder `MetricSpace` on `ℤ → A` over a discrete alphabet `A`, instantiating
canonical `SymbolicDynamics.FullShift.Exhaustion.intStandard.cantorMetricSpace A` from
`PaperLib.Dynamics.SymbolicDynamics.CantorMetric` so that its induced topology is definitionally
`Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def symmetricShiftMetricSpace (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] : MetricSpace (ℤ → A) :=
  (Exhaustion.intStandard.cantorMetricSpace A).replaceTopology
    (Exhaustion.intStandard.cantorMetricSpace_toTopologicalSpace A)
/-- The topology underlying `symmetricShiftMetricSpace A` is definitionally
`Pi.topologicalSpace`. -/
theorem symmetricShiftMetricSpace_toTopologicalSpace (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] :
    (symmetricShiftMetricSpace A).toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := rfl

section DistCharacterizations
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
attribute [local instance] symmetricShiftMetricSpace
/-- Under `symmetricShiftMetricSpace A`, `dist x y ≤ (1 / 2) ^ n` iff `x` and `y` agree on
`(-n, n)`. -/
theorem symmetricShiftDist_le_two_inv_pow_iff {x y : ℤ → A} {n : ℕ} :
    dist x y ≤ (1 / 2 : ℝ) ^ n ↔ ∀ k : ℤ, -(n : ℤ) < k → k < (n : ℤ) → x k = y k := by
  have hdist : dist x y = Exhaustion.intStandard.cantorDist x y :=
    Exhaustion.intStandard.cantorMetricSpace_dist_eq x y
  have hpow : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [hdist, hpow, Exhaustion.intStandard.cantorDist_le_pow_iff]
  cases n with
  | zero =>
    simp only [Exhaustion.intStandard_zero, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, Nat.cast_zero, neg_zero, true_iff]
    intro k hlo hhi
    omega
  | succ m =>
    refine ⟨fun h k hlo hhi ↦
      h k ((Exhaustion.mem_intStandard_succ_iff m k).mpr ⟨by omega, by omega⟩),
      fun h k hk ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := (Exhaustion.mem_intStandard_succ_iff m k).mp hk
    exact h k (by omega) (by omega)
/-- Under `symmetricShiftMetricSpace A`, `dist x y < (1 / 2) ^ n` iff `x` and `y` agree on
`[-n, n]`. -/
theorem symmetricShiftDist_lt_two_inv_pow_iff {x y : ℤ → A} {n : ℕ} :
    dist x y < (1 / 2 : ℝ) ^ n ↔ ∀ k : ℤ, -(n : ℤ) ≤ k → k ≤ (n : ℤ) → x k = y k := by
  have hdist : dist x y = Exhaustion.intStandard.cantorDist x y :=
    Exhaustion.intStandard.cantorMetricSpace_dist_eq x y
  have hpow : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [hdist, hpow, Exhaustion.intStandard.cantorDist_lt_pow_iff]
  simp only [Exhaustion.mem_intStandard_succ_iff, and_imp]
/-- Repaired supremum formula for the symmetric cylinder distance on `ℤ → A`:
`dist x y = sup ({0} ∪ {2^{-i} | ∃ k ∈ [-i, i], x k ≠ y k})`. -/
theorem symmetricShiftDist_eq_sSup (x y : ℤ → A) :
    dist x y =
      sSup (insert (0 : ℝ)
        {(2 : ℝ)⁻¹ ^ i | (i : ℕ) (_ : ∃ k : ℤ, -(i : ℤ) ≤ k ∧ k ≤ (i : ℤ) ∧ x k ≠ y k)}) := by
  let S : Set ℝ :=
    {(2 : ℝ)⁻¹ ^ i | (i : ℕ) (_ : ∃ k : ℤ, -(i : ℤ) ≤ k ∧ k ≤ (i : ℤ) ∧ x k ≠ y k)}
  have hdist : dist x y = Exhaustion.intStandard.cantorDist x y :=
    Exhaustion.intStandard.cantorMetricSpace_dist_eq x y
  rw [hdist]
  change _ = sSup (insert (0 : ℝ) S)
  rcases eq_or_ne x y with rfl | hne
  · have hS : S = ∅ := by ext; simp [S]
    rw [Exhaustion.intStandard.cantorDist_self, hS, insert_empty_eq, csSup_singleton]
  · let d : ℕ := Exhaustion.intStandard.agreeLevel x y
    rw [Exhaustion.intStandard.cantorDist_of_ne hne, zpow_neg, zpow_natCast, ← inv_pow]
    refine (IsGreatest.csSup_eq ⟨?_, ?_⟩).symm
    · obtain ⟨k, hk, hkne⟩ := Exhaustion.intStandard.exists_ne_succ_agreeLevel_of_ne hne
      obtain ⟨hlo, hhi⟩ := (Exhaustion.mem_intStandard_succ_iff d k).mp hk
      exact mem_insert_of_mem _ ⟨d, ⟨k, hlo, hhi, hkne⟩, rfl⟩
    · rintro r (rfl | ⟨i, ⟨k, hlo, hhi, hkne⟩, rfl⟩)
      · positivity
      · have hlt : d < i + 1 :=
          (Exhaustion.intStandard.agreeLevel_lt_iff_of_ne hne (i + 1)).mpr
            ⟨k, (Exhaustion.mem_intStandard_succ_iff i k).mpr ⟨hlo, hhi⟩, hkne⟩
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
end DistCharacterizations
/-- Counterexample to the literal infimum formula printed on line 200 of
`ShadowingBySmallSetsOfBoundedCardinality.tex`: for the distinct constant sequences
`x = fun _ ↦ false` and `y = fun _ ↦ true` in `ℤ → Bool`,
`S = {2^{-i} | ∃ k ∈ [-i, i], x k ≠ y k}` satisfies `x ≠ y`, `S.Nonempty`, `BddBelow S`, and
`sInf S = 0`. -/
theorem sInf_two_inv_pow_ne_eq_zero_bool :
    let x : ℤ → Bool := fun _ ↦ false
    let y : ℤ → Bool := fun _ ↦ true
    let S : Set ℝ :=
      {(2 : ℝ)⁻¹ ^ i | (i : ℕ) (_ : ∃ k : ℤ, -(i : ℤ) ≤ k ∧ k ≤ (i : ℤ) ∧ x k ≠ y k)}
    x ≠ y ∧ S.Nonempty ∧ BddBelow S ∧ sInf S = 0 := by
  intro x y S
  have hmem : ∀ i : ℕ, (2 : ℝ)⁻¹ ^ i ∈ S := fun i ↦
    ⟨i, ⟨0, by omega, by omega, Bool.false_ne_true⟩, rfl⟩
  have hne : S.Nonempty := ⟨(2 : ℝ)⁻¹ ^ 0, hmem 0⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨i, _, rfl⟩; positivity⟩
  refine ⟨fun h ↦ Bool.false_ne_true (congrFun h 0), hne, hbdd, le_antisymm ?_ ?_⟩
  · by_contra! hpos
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact not_lt_of_ge (csInf_le hbdd (hmem i)) hi
  · exact le_csInf hne (by rintro _ ⟨i, _, rfl⟩; positivity)
end SymmetricShiftMetric

namespace Subshift
section ShiftHomeomorph
variable {A : Type*} [TopologicalSpace A]
/-- Iterating `X.restrictShift 1` `n` times on `X : Subshift A ℕ` equals `X.restrictShift n`. -/
theorem restrictShift_one_iterate_nat (X : Subshift A ℕ) (n : ℕ) (x : X) :
    (X.restrictShift 1)^[n] x = X.restrictShift n x := by
  induction n with
  | zero => exact (X.restrictShift_zero x).symm
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← X.restrictShift_add]
/-- Coercion of `(X.restrictShift 1)^[n] x` equals `shift n x.1`. -/
theorem coe_restrictShift_one_iterate_nat (X : Subshift A ℕ) (n : ℕ) (x : X) :
    (((X.restrictShift 1)^[n] x : X) : ℕ → A) = shift n x.1 := by
  rw [(Subshift.restrictShift_one_iterate_nat X),
    _root_.SymbolicDynamics.FullShift.Subshift.coe_restrictShift]
/-- The two-sided shift self-homeomorphism `σ : X ≃ₜ X` on `X : Subshift A ℤ`, aliasing
canonical `_root_.Dynamics.subshiftShiftHomeomorph X`. -/
abbrev shiftHomeomorph (X : Subshift A ℤ) : X ≃ₜ X := _root_.Dynamics.subshiftShiftHomeomorph X
/-- `Subshift.shiftHomeomorph X` equals `_root_.Dynamics.subshiftShiftHomeomorph X`. -/
theorem shiftHomeomorph_eq_subshiftShiftHomeomorph (X : Subshift A ℤ) :
    Subshift.shiftHomeomorph X = _root_.Dynamics.subshiftShiftHomeomorph X := rfl
/-- The forward map of `X.shiftHomeomorph` is `X.restrictShift 1`. -/
theorem shiftHomeomorph_apply_eq_restrictShift_one (X : Subshift A ℤ) :
    ⇑(Subshift.shiftHomeomorph X) = X.restrictShift 1 :=
  _root_.Dynamics.subshiftShiftHomeomorph_def X
theorem coe_shiftHomeomorph (X : Subshift A ℤ) (x : X) :
    (((Subshift.shiftHomeomorph X) x : X) : ℤ → A) = shift 1 x.1 := rfl
theorem coe_shiftHomeomorph_symm (X : Subshift A ℤ) (x : X) :
    (((Subshift.shiftHomeomorph X).symm x : X) : ℤ → A) = shift (-1) x.1 := rfl
/-- Every integer power `X.shiftHomeomorph ^ n` acts on `X` as `X.restrictShift n`. -/
theorem shiftHomeomorph_zpow_apply (X : Subshift A ℤ) (n : ℤ) (x : X) :
    ((Subshift.shiftHomeomorph X) ^ n) x = X.restrictShift n x :=
  _root_.Dynamics.subshiftShiftHomeomorph_zpow_apply X n x
theorem coe_shiftHomeomorph_zpow (X : Subshift A ℤ) (n : ℤ) (x : X) :
    ((((Subshift.shiftHomeomorph X) ^ n) x : X) : ℤ → A) = shift n x.1 := by
  rw [shiftHomeomorph_zpow_apply, _root_.SymbolicDynamics.FullShift.Subshift.coe_restrictShift]
theorem coe_shiftHomeomorph_iterate (X : Subshift A ℤ) (n : ℕ) (x : X) :
    (((⇑(Subshift.shiftHomeomorph X))^[n] x : X) : ℤ → A) = shift (n : ℤ) x.1 := by
  rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate, coe_shiftHomeomorph_zpow]
end ShiftHomeomorph

section SubshiftMetrics
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
/-- Subspace `MetricSpace` on `X : Subshift A ℤ` induced by `symmetricShiftMetricSpace A`, with
underlying topology definitionally equal to `instTopologicalSpaceSubtype`. -/
@[instance_reducible]
noncomputable def symmetricMetricSpace (X : Subshift A ℤ) : MetricSpace X :=
  let _ : MetricSpace (ℤ → A) := symmetricShiftMetricSpace A
  Subtype.metricSpace
/-- The topology of `X.symmetricMetricSpace` is definitionally `instTopologicalSpaceSubtype`. -/
theorem symmetricMetricSpace_toTopologicalSpace (X : Subshift A ℤ) :
    (Subshift.symmetricMetricSpace X).toUniformSpace.toTopologicalSpace =
        instTopologicalSpaceSubtype := rfl
/-- Subspace `MetricSpace` on `X : Subshift A ℕ` induced by `Dynamics.oneSidedShiftMetricSpace A`,
with underlying topology definitionally equal to `instTopologicalSpaceSubtype`. -/
@[instance_reducible]
noncomputable def oneSidedMetricSpace (X : Subshift A ℕ) : MetricSpace X :=
  let _ : MetricSpace (ℕ → A) := Dynamics.oneSidedShiftMetricSpace A
  Subtype.metricSpace
/-- The topology of `X.oneSidedMetricSpace` is definitionally `instTopologicalSpaceSubtype`. -/
theorem oneSidedMetricSpace_toTopologicalSpace (X : Subshift A ℕ) :
    (Subshift.oneSidedMetricSpace X).toUniformSpace.toTopologicalSpace =
        instTopologicalSpaceSubtype := rfl

section TwoSidedSubshiftDist
variable {X : Subshift A ℤ}
attribute [local instance] symmetricMetricSpace symmetricShiftMetricSpace
/-- Under `X.symmetricMetricSpace`, `dist x y < (1 / 2) ^ n` iff `x` and `y` agree on `[-n, n]`. -/
theorem symmetricDist_lt_two_inv_pow_iff {x y : X} {n : ℕ} :
    dist x y < (1 / 2 : ℝ) ^ n ↔ ∀ k : ℤ, -(n : ℤ) ≤ k → k ≤ (n : ℤ) → x.1 k = y.1 k :=
  symmetricShiftDist_lt_two_inv_pow_iff
/-- Under `X.symmetricMetricSpace`, `dist x y ≤ (1 / 2) ^ n` iff `x` and `y` agree on `(-n, n)`. -/
theorem symmetricDist_le_two_inv_pow_iff {x y : X} {n : ℕ} :
    dist x y ≤ (1 / 2 : ℝ) ^ n ↔ ∀ k : ℤ, -(n : ℤ) < k → k < (n : ℤ) → x.1 k = y.1 k :=
  symmetricShiftDist_le_two_inv_pow_iff
/-- For every `ε > 0` and `M : ℕ`, there exists `N > M` such that agreement of `x, y : X` on
`(-N, N)` implies `dist x y < ε` in `X.symmetricMetricSpace`. -/
theorem exists_gt_symmetricDist_lt_of_agree (X : Subshift A ℤ) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ N > M, ∀ x y : X, (∀ k : ℤ, -(N : ℤ) < k → k < (N : ℤ) → x.1 k = y.1 k) → dist x y < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max (M + 1) n, by omega, fun x y hxy ↦ ?_⟩
  exact lt_of_le_of_lt ((symmetricDist_le_two_inv_pow_iff.mpr hxy).trans
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ _))) hn
/-- For every `K : ℕ`, there exists `δ > 0` such that `dist x y < δ` in `X.symmetricMetricSpace`
forces `x` and `y` to agree on `[-K, K]`. -/
theorem exists_delta_agree_of_symmetricDist_lt (X : Subshift A ℤ) (K : ℕ) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ k : ℤ, -(K : ℤ) ≤ k → k ≤ (K : ℤ) → x.1 k = y.1 k :=
  ⟨(1 / 2 : ℝ) ^ K, by positivity, fun _ _ h ↦ symmetricDist_lt_two_inv_pow_iff.mp h⟩
end TwoSidedSubshiftDist

section OneSidedSubshiftDist
variable {X : Subshift A ℕ}
attribute [local instance] oneSidedMetricSpace Dynamics.oneSidedShiftMetricSpace
/-- Under `X.oneSidedMetricSpace`, `dist x y ≤ (1 / 2) ^ n` iff `x` and `y` agree on `[0, n)`. -/
theorem oneSidedDist_le_two_inv_pow_iff {x y : X} {n : ℕ} :
    dist x y ≤ (1 / 2 : ℝ) ^ n ↔ ∀ k < n, x.1 k = y.1 k := by
  change dist x.1 y.1 ≤ (1 / 2 : ℝ) ^ n ↔ _
  rw [← PiNat.mem_cylinder_iff_dist_le, PiNat.mem_cylinder_iff]
/-- Under `X.oneSidedMetricSpace`, `dist x y < (1 / 2) ^ n` iff `x` and `y` agree on `[0, n]`. -/
theorem oneSidedDist_lt_two_inv_pow_iff {x y : X} {n : ℕ} :
    dist x y < (1 / 2 : ℝ) ^ n ↔ ∀ k ≤ n, x.1 k = y.1 k := by
  have hlt_iff_le : dist x y < (1 / 2 : ℝ) ^ n ↔ dist x y ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    change dist x.1 y.1 < (1 / 2 : ℝ) ^ n ↔ dist x.1 y.1 ≤ (1 / 2 : ℝ) ^ (n + 1)
    rcases eq_or_ne x.1 y.1 with heq | hne
    · simp [heq]
    · rw [PiNat.dist_eq_of_ne hne,
        pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num),
        pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)]
      omega
  rw [hlt_iff_le, oneSidedDist_le_two_inv_pow_iff]
  exact ⟨fun h k hk ↦ h k (Nat.lt_succ_of_le hk), fun h k hk ↦ h k (Nat.le_of_lt_succ hk)⟩
/-- For every `ε > 0` and `M : ℕ`, there exists `N > M` such that agreement of `x, y : X` on
`[0, N)` implies `dist x y < ε` in `X.oneSidedMetricSpace`. -/
theorem exists_gt_oneSidedDist_lt_of_agree (X : Subshift A ℕ) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ N > M, ∀ x y : X, (∀ k < N, x.1 k = y.1 k) → dist x y < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max (M + 1) n, by omega, fun x y hxy ↦ ?_⟩
  exact lt_of_le_of_lt ((oneSidedDist_le_two_inv_pow_iff.mpr hxy).trans
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ _))) hn
/-- For every `K : ℕ`, there exists `δ > 0` such that `dist x y < δ` in `X.oneSidedMetricSpace`
forces `x` and `y` to agree on `[0, K]`. -/
theorem exists_delta_agree_of_oneSidedDist_lt (X : Subshift A ℕ) (K : ℕ) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ k ≤ K, x.1 k = y.1 k :=
  ⟨(1 / 2 : ℝ) ^ K, by positivity, fun _ _ h ↦ oneSidedDist_lt_two_inv_pow_iff.mp h⟩
end OneSidedSubshiftDist
end SubshiftMetrics
end Subshift

/-! ### 2. Subwords, allowable words $\mathcal{B}_n(X)$, language $\mathcal{B}(X)$, and SFTs -/

section IntSubword
variable {A : Type*}
/-- Finite subword `x_{[a, a + n)} = [x a, x (a + 1), …, x (a + n - 1)]` of length `n` starting at
integer coordinate `a` in `x : ℤ → A`. -/
def intSubword (x : ℤ → A) (a : ℤ) (n : ℕ) : List A :=
  List.ofFn fun i : Fin n ↦ x (a + (i.1 : ℤ))
/-- Definitional expansion of `intSubword`. -/
theorem intSubword_def (x : ℤ → A) (a : ℤ) (n : ℕ) :
    intSubword x a n = List.ofFn fun i : Fin n ↦ x (a + (i.1 : ℤ)) := rfl
@[simp, grind =] theorem length_intSubword (x : ℤ → A) (a : ℤ) (n : ℕ) :
    (intSubword x a n).length = n := by simp [intSubword]
@[simp, grind =] theorem getElem_intSubword (x : ℤ → A) (a : ℤ) (n i : ℕ)
    (h : i < (intSubword x a n).length) : (intSubword x a n)[i] = x (a + (i : ℤ)) := by
  simp [intSubword]
@[simp, grind =] theorem intSubword_zero (x : ℤ → A) (a : ℤ) : intSubword x a 0 = [] := by
  simp [intSubword]
/-- A length-`1` subword at `a` is `[x a]`. -/
theorem intSubword_one (x : ℤ → A) (a : ℤ) : intSubword x a 1 = [x a] := by simp [intSubword]
/-- Extending `intSubword x a n` by one symbol appends `[x (a + n)]`. -/
theorem intSubword_succ (x : ℤ → A) (a : ℤ) (n : ℕ) :
    intSubword x a (n + 1) = intSubword x a n ++ [x (a + (n : ℤ))] := by
  rw [intSubword, List.ofFn_succ']; simp [intSubword]
@[simp, grind =] theorem intSubword_shift (k : ℤ) (x : ℤ → A) (a : ℤ) (n : ℕ) :
    intSubword (shift k x) a n = intSubword x (k + a) n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp [add_assoc]
/-- Splitting `intSubword x a (m + n)` into `intSubword x a m ++ intSubword x (a + m) n`. -/
theorem intSubword_add (x : ℤ → A) (a : ℤ) (m n : ℕ) :
    intSubword x a (m + n) = intSubword x a m ++ intSubword x (a + (m : ℤ)) n := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_intSubword]
  rcases lt_or_ge i m with him | him
  · rw [List.getElem_append_left (by simpa using him), getElem_intSubword]
  · rw [List.getElem_append_right (by simpa using him), getElem_intSubword]
    simp only [length_intSubword]; exact congrArg x (by omega)
/-- Characterization of `intSubword x a n = w` by length and coordinatewise agreement. -/
theorem intSubword_eq_iff {x : ℤ → A} {a : ℤ} {n : ℕ} {w : List A} :
    intSubword x a n = w ↔
      w.length = n ∧ ∀ (i : ℕ) (hi : i < w.length), x (a + (i : ℤ)) = w[i] := by
  refine ⟨?_, fun ⟨hlen, hget⟩ ↦ List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_⟩
  · rintro rfl; exact ⟨length_intSubword x a n, fun i hi ↦ (getElem_intSubword x a n i hi).symm⟩
  · rw [getElem_intSubword x a n i hi₁, hget i hi₂]
/-- Two sequences have the same subword `intSubword · a n` iff they agree on `[a, a + n)`. -/
theorem intSubword_eq_intSubword_iff {x y : ℤ → A} {a : ℤ} {n : ℕ} :
    intSubword x a n = intSubword y a n ↔ ∀ k : ℤ, a ≤ k → k < a + (n : ℤ) → x k = y k := by
  rw [intSubword_eq_iff]
  simp only [length_intSubword, getElem_intSubword, true_and]
  refine ⟨fun h k hlo hhi ↦ ?_, fun h i hi ↦ h (a + (i : ℤ)) (by omega) (by omega)⟩
  have hval := h (k - a).toNat (by omega)
  have heq : a + (((k - a).toNat : ℕ) : ℤ) = k := by omega
  rwa [heq] at hval
@[simp, grind =] theorem intSubword_oneBlockCode {Q : Type*} (lbl : Q → A) (ω : ℤ → Q) (a : ℤ)
    (n : ℕ) : intSubword (oneBlockCode lbl ω) a n = (intSubword ω a n).map lbl :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp
end IntSubword

namespace Subshift
section WordsAndLanguageZ
variable {A : Type*} [TopologicalSpace A]
/-- The set $\mathcal{B}_n(X)$ of allowable words of length `n` in `X : Subshift A ℤ`. -/
def wordsOfLengthZ (X : Subshift A ℤ) (n : ℕ) : Set (List A) :=
  {w : List A | ∃ x ∈ X, intSubword x 0 n = w}
/-- Definitional expansion of `Subshift.wordsOfLengthZ`. -/
theorem wordsOfLengthZ_def (X : Subshift A ℤ) (n : ℕ) :
    (Subshift.wordsOfLengthZ X) n = {w : List A | ∃ x ∈ X, intSubword x 0 n = w} := rfl
@[simp, grind =] theorem mem_wordsOfLengthZ_iff {X : Subshift A ℤ} {n : ℕ} {w : List A} :
    w ∈ (Subshift.wordsOfLengthZ X) n ↔ ∃ x ∈ X, intSubword x 0 n = w := Iff.rfl
/-- Shift-invariance equivalence for `X.wordsOfLengthZ n`. -/
theorem mem_wordsOfLengthZ_iff_exists_intSubword {X : Subshift A ℤ} {n : ℕ} {w : List A} :
    w ∈ (Subshift.wordsOfLengthZ X) n ↔ ∃ x ∈ X, ∃ i : ℤ, intSubword x i n = w :=
  ⟨fun ⟨x, hx, hw⟩ ↦ ⟨x, hx, 0, hw⟩,
    fun ⟨x, hx, i, hw⟩ ↦ ⟨shift i x, X.mapsTo i hx, by simpa using hw⟩⟩
/-- Every word in `X.wordsOfLengthZ n` has length `n`. -/
theorem length_of_mem_wordsOfLengthZ {X : Subshift A ℤ} {n : ℕ} {w : List A}
    (hw : w ∈ (Subshift.wordsOfLengthZ X) n) : w.length = n := by
  rcases hw with ⟨x, _, rfl⟩; exact length_intSubword x 0 n
/-- Every `intSubword x i n` of `x ∈ X` belongs to `X.wordsOfLengthZ n`. -/
theorem intSubword_mem_wordsOfLengthZ {X : Subshift A ℤ} {x : ℤ → A} (hx : x ∈ X) (i : ℤ)
    (n : ℕ) : intSubword x i n ∈ (Subshift.wordsOfLengthZ X) n :=
  mem_wordsOfLengthZ_iff_exists_intSubword.mpr ⟨x, hx, i, rfl⟩
/-- The language $\mathcal{B}(X) = \bigcup_{n > 0} \mathcal{B}_n(X)$ of nonempty allowable words
of `X : Subshift A ℤ`. -/
def languageZ (X : Subshift A ℤ) : Set (List A) := ⋃ (n : ℕ) (_ : 0 < n),
    (Subshift.wordsOfLengthZ X) n
/-- Definitional expansion of `Subshift.languageZ`. -/
theorem languageZ_def (X : Subshift A ℤ) :
    (Subshift.languageZ X) = ⋃ (n : ℕ) (_ : 0 < n), (Subshift.wordsOfLengthZ X) n := rfl
@[simp, grind =] theorem mem_languageZ_iff {X : Subshift A ℤ} {w : List A} :
    w ∈ (Subshift.languageZ X) ↔ ∃ n > 0, w ∈ (Subshift.wordsOfLengthZ X) n := by simp [languageZ]
/-- Membership in `X.languageZ` iff `0 < w.length` and `w ∈ X.wordsOfLengthZ w.length`. -/
theorem mem_languageZ_iff_length_pos_and_mem {X : Subshift A ℤ} {w : List A} :
    w ∈ (Subshift.languageZ X) ↔ 0 < w.length ∧ w ∈ (Subshift.wordsOfLengthZ X) w.length := by
  rw [mem_languageZ_iff]
  refine ⟨fun ⟨n, hn, hw⟩ ↦ ?_, fun ⟨hlen, hw⟩ ↦ ⟨w.length, hlen, hw⟩⟩
  have hlen := length_of_mem_wordsOfLengthZ hw; exact ⟨hlen ▸ hn, hlen ▸ hw⟩
/-- Every word in `X.languageZ` is nonempty. -/
theorem ne_nil_of_mem_languageZ {X : Subshift A ℤ} {w : List A} (hw : w ∈ (Subshift.languageZ X)) :
    w ≠ [] := List.length_pos_iff.mp (mem_languageZ_iff_length_pos_and_mem.mp hw).1
/-- For `0 < n`, `w ∈ X.wordsOfLengthZ n` iff `w.length = n` and `w ∈ X.languageZ`. -/
theorem mem_wordsOfLengthZ_iff_mem_languageZ {X : Subshift A ℤ} {n : ℕ} (hn : 0 < n)
    {w : List A} : w ∈ (Subshift.wordsOfLengthZ X) n ↔ w.length = n ∧ w ∈ (Subshift.languageZ X) :=
  ⟨fun hw ↦ ⟨length_of_mem_wordsOfLengthZ hw, mem_languageZ_iff.mpr ⟨n, hn, hw⟩⟩,
    fun ⟨hlen, hw⟩ ↦ hlen ▸ (mem_languageZ_iff_length_pos_and_mem.mp hw).2⟩
/-- Any positive-length subword `intSubword x i n` (`0 < n`) of `x ∈ X` lies in `X.languageZ`. -/
theorem intSubword_mem_languageZ {X : Subshift A ℤ} {x : ℤ → A} (hx : x ∈ X) (i : ℤ) {n : ℕ}
    (hn : 0 < n) : intSubword x i n ∈ (Subshift.languageZ X) :=
  mem_languageZ_iff.mpr ⟨n, hn, intSubword_mem_wordsOfLengthZ hx i n⟩
/-- Factor (infix) closure of `X.languageZ`. -/
theorem mem_languageZ_of_isInfix {X : Subshift A ℤ} {u v : List A} (huv : v <:+: u)
    (hu : u ∈ (Subshift.languageZ X)) (hv : 0 < v.length) : v ∈ (Subshift.languageZ X) := by
  rcases huv with ⟨s, t, rfl⟩
  obtain ⟨_, x, hx, hsub⟩ := mem_languageZ_iff_length_pos_and_mem.mp hu
  rw [List.length_append, List.length_append, intSubword_add, intSubword_add] at hsub
  have hsv := (List.append_inj hsub (by simp)).1
  have hv_eq : intSubword x (s.length : ℤ) v.length = v := by
    simpa using (List.append_inj hsv (by simp)).2
  exact hv_eq ▸ intSubword_mem_languageZ hx (s.length : ℤ) hv
/-- Left-prefix factor closure of `X.languageZ`. -/
theorem mem_languageZ_of_append_left {X : Subshift A ℤ} {u v : List A}
    (huv : u ++ v ∈ (Subshift.languageZ X)) (hu : 0 < u.length) : u ∈ (Subshift.languageZ X) :=
  mem_languageZ_of_isInfix ⟨[], v, by simp⟩ huv hu
/-- Right-suffix factor closure of `X.languageZ`. -/
theorem mem_languageZ_of_append_right {X : Subshift A ℤ} {u v : List A}
    (huv : u ++ v ∈ (Subshift.languageZ X)) (hv : 0 < v.length) : v ∈ (Subshift.languageZ X) :=
  mem_languageZ_of_isInfix ⟨u, [], by simp⟩ huv hv
/-- **Two-sided closedness/compactness gluing lemma**: if every symmetric window `[-K, K]` of
`c : ℤ → A` is covered by some `intSubword c a n ∈ X.wordsOfLengthZ n` with `a ≤ -K` and
`K < a + n`, then `c ∈ X`. -/
theorem mem_of_forall_exists_intSubword_mem (X : Subshift A ℤ) {c : ℤ → A}
    (hc : ∀ K : ℕ, ∃ a : ℤ, ∃ n : ℕ,
      a ≤ -(K : ℤ) ∧ (K : ℤ) < a + (n : ℤ) ∧ intSubword c a n ∈ (Subshift.wordsOfLengthZ X) n) :
    c ∈ X := by
  by_contra hcX
  obtain ⟨U, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem X.isClosed hcX
  let K : ℕ := U.sup Int.natAbs
  obtain ⟨a, n, ha, hK, x, hxX, hsub⟩ := hc K
  refine hdisj.le_bot ⟨fun i hi ↦ ?_, X.mapsTo (-a) hxX⟩
  have hi_abs : i.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) hi
  have hj_lt : (i - a).toNat < n := by omega
  have hget := congrArg (fun w : List A ↦ w[(i - a).toNat]?) hsub
  rw [List.getElem?_eq_getElem (by simpa using hj_lt),
    List.getElem?_eq_getElem (by simpa using hj_lt),
    getElem_intSubword, getElem_intSubword] at hget
  have hval := Option.some.inj hget
  have hia : -a + i = 0 + (((i - a).toNat : ℕ) : ℤ) := by omega
  have hai' : a + (((i - a).toNat : ℕ) : ℤ) = i := by omega
  change x (-a + i) = c i
  rw [hia]; convert hval using 2; omega
end WordsAndLanguageZ

section WordsAndLanguageNat
variable {A : Type*} [TopologicalSpace A]
/-- The set $\mathcal{B}_n(X)$ of allowable words of length `n` in `X : Subshift A ℕ`. -/
def wordsOfLengthNat (X : Subshift A ℕ) (n : ℕ) : Set (List A) :=
  {w : List A | ∃ x ∈ X, prefixWord x n = w}
/-- Definitional expansion of `Subshift.wordsOfLengthNat`. -/
theorem wordsOfLengthNat_def (X : Subshift A ℕ) (n : ℕ) :
    (Subshift.wordsOfLengthNat X) n = {w : List A | ∃ x ∈ X, prefixWord x n = w} := rfl
@[simp, grind =] theorem mem_wordsOfLengthNat_iff {X : Subshift A ℕ} {n : ℕ} {w : List A} :
    w ∈ (Subshift.wordsOfLengthNat X) n ↔ ∃ x ∈ X, prefixWord x n = w := Iff.rfl
/-- Shift-invariance equivalence for `X.wordsOfLengthNat n`. -/
theorem mem_wordsOfLengthNat_iff_exists_shift {X : Subshift A ℕ} {n : ℕ} {w : List A} :
    w ∈ (Subshift.wordsOfLengthNat X) n ↔ ∃ x ∈ X, ∃ i : ℕ, prefixWord (shift i x) n = w :=
  ⟨fun ⟨x, hx, hw⟩ ↦ ⟨x, hx, 0, by simpa using hw⟩,
    fun ⟨x, hx, i, hw⟩ ↦ ⟨shift i x, X.mapsTo i hx, hw⟩⟩
/-- Every word in `X.wordsOfLengthNat n` has length `n`. -/
theorem length_of_mem_wordsOfLengthNat {X : Subshift A ℕ} {n : ℕ} {w : List A}
    (hw : w ∈ (Subshift.wordsOfLengthNat X) n) : w.length = n := by
  rcases hw with ⟨x, _, rfl⟩; exact length_prefixWord x n
/-- Characterization of `X.wordsOfLengthNat n` via `prefixLanguage`. -/
theorem mem_wordsOfLengthNat_iff_mem_prefixLanguage {X : Subshift A ℕ} {n : ℕ} {w : List A} :
    w ∈ (Subshift.wordsOfLengthNat X) n ↔ w.length = n ∧ w ∈ prefixLanguage (X : Set (ℕ → A)) := by
  refine ⟨fun hw ↦ ?_, fun ⟨hlen, y, hy, hpre⟩ ↦ ⟨y, hy, hlen ▸ hpre⟩⟩
  have hlen := length_of_mem_wordsOfLengthNat hw
  rcases hw with ⟨y, hy, rfl⟩; exact ⟨hlen, y, hy, by simp⟩
/-- The language $\mathcal{B}(X) = \bigcup_{n > 0} \mathcal{B}_n(X)$ of nonempty allowable words
of `X : Subshift A ℕ`. -/
def languageNat (X : Subshift A ℕ) : Set (List A) := ⋃ (n : ℕ) (_ : 0 < n),
    (Subshift.wordsOfLengthNat X) n
/-- Definitional expansion of `Subshift.languageNat`. -/
theorem languageNat_def (X : Subshift A ℕ) :
    (Subshift.languageNat X) = ⋃ (n : ℕ) (_ : 0 < n), (Subshift.wordsOfLengthNat X) n := rfl
@[simp, grind =] theorem mem_languageNat_iff {X : Subshift A ℕ} {w : List A} :
    w ∈ (Subshift.languageNat X) ↔ ∃ n > 0, w ∈ (Subshift.wordsOfLengthNat X) n := by simp
        [languageNat]
/-- `X.languageNat` consists of the nonempty words in `prefixLanguage (X : Set (ℕ → A))`. -/
theorem mem_languageNat_iff_prefixLanguage {X : Subshift A ℕ} {w : List A} :
    w ∈ (Subshift.languageNat X) ↔ w ≠ [] ∧ w ∈ prefixLanguage (X : Set (ℕ → A)) := by
  rw [mem_languageNat_iff]
  refine ⟨fun ⟨n, hn, hw⟩ ↦ ?_, fun ⟨hw_ne, hw_pre⟩ ↦
    ⟨w.length, List.length_pos_iff.mpr hw_ne,
      mem_wordsOfLengthNat_iff_mem_prefixLanguage.mpr ⟨rfl, hw_pre⟩⟩⟩
  obtain ⟨hlen, hw_pre⟩ := mem_wordsOfLengthNat_iff_mem_prefixLanguage.mp hw
  exact ⟨List.length_pos_iff.mp (hlen ▸ hn), hw_pre⟩
/-- Membership in `X.languageNat` iff `0 < w.length` and `w ∈ X.wordsOfLengthNat w.length`. -/
theorem mem_languageNat_iff_length_pos_and_mem {X : Subshift A ℕ} {w : List A} :
    w ∈ (Subshift.languageNat X) ↔ 0 < w.length ∧ w ∈ (Subshift.wordsOfLengthNat X) w.length := by
  rw [mem_languageNat_iff_prefixLanguage, mem_wordsOfLengthNat_iff_mem_prefixLanguage,
    List.length_pos_iff]
  simp
/-- For `0 < n`, `w ∈ X.wordsOfLengthNat n` iff `w.length = n` and `w ∈ X.languageNat`. -/
theorem mem_wordsOfLengthNat_iff_mem_languageNat {X : Subshift A ℕ} {n : ℕ} (hn : 0 < n)
    {w : List A} : w ∈ (Subshift.wordsOfLengthNat X) n ↔ w.length = n ∧ w ∈
        (Subshift.languageNat X) := by
  rw [mem_wordsOfLengthNat_iff_mem_prefixLanguage, mem_languageNat_iff_prefixLanguage]
  exact ⟨fun ⟨hlen, hpre⟩ ↦ ⟨hlen, List.length_pos_iff.mp (hlen ▸ hn), hpre⟩,
    fun ⟨hlen, _, hpre⟩ ↦ ⟨hlen, hpre⟩⟩
/-- Every positive-length `prefixWord (shift i x) n` (`x ∈ X`) lies in `X.languageNat`. -/
theorem prefixWord_mem_languageNat {X : Subshift A ℕ} {x : ℕ → A} (hx : x ∈ X) (i : ℕ) {n : ℕ}
    (hn : 0 < n) : prefixWord (shift i x) n ∈ (Subshift.languageNat X) :=
  mem_languageNat_iff.mpr ⟨n, hn, mem_wordsOfLengthNat_iff_exists_shift.mpr ⟨x, hx, i, rfl⟩⟩
/-- Factor (infix) closure of `X.languageNat`. -/
theorem mem_languageNat_of_isInfix {X : Subshift A ℕ} {u v : List A} (huv : v <:+: u)
    (hu : u ∈ (Subshift.languageNat X)) (hv : 0 < v.length) : v ∈ (Subshift.languageNat X) := by
  rcases huv with ⟨s, t, rfl⟩
  obtain ⟨_, x, hx, hpre⟩ := mem_languageNat_iff_length_pos_and_mem.mp hu
  rw [List.length_append, List.length_append, prefixWord_add, prefixWord_add] at hpre
  have hsv := (List.append_inj hpre (by simp)).1
  have hv_eq : prefixWord (shift s.length x) v.length = v := (List.append_inj hsv (by simp)).2
  exact hv_eq ▸ prefixWord_mem_languageNat hx s.length hv
/-- Left-prefix factor closure of `X.languageNat`. -/
theorem mem_languageNat_of_append_left {X : Subshift A ℕ} {u v : List A}
    (huv : u ++ v ∈ (Subshift.languageNat X)) (hu : 0 < u.length) : u ∈ (Subshift.languageNat X) :=
  mem_languageNat_of_isInfix ⟨[], v, by simp⟩ huv hu
/-- Right-suffix factor closure of `X.languageNat`. -/
theorem mem_languageNat_of_append_right {X : Subshift A ℕ} {u v : List A}
    (huv : u ++ v ∈ (Subshift.languageNat X)) (hv : 0 < v.length) : v ∈ (Subshift.languageNat X) :=
  mem_languageNat_of_isInfix ⟨u, [], by simp⟩ huv hv
end WordsAndLanguageNat

section SFTOverlapCharacterization
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
/-- **Lind–Marcus word-overlap characterization of two-sided SFTs**: over a finite inhabited
discrete alphabet `A`, `X : Subshift A ℤ` is of finite type if and only if there exists `M > 0`
such that whenever `u, v ∈ X.languageZ`, `n ≥ M`, `w ∈ X.wordsOfLengthZ n`, and both `u ++ w` and
`w ++ v` belong to `X.languageZ`, the concatenation `u ++ w ++ v` belongs to `X.languageZ`. -/
theorem isOfFiniteType_iff_exists_overlapZ (X : Subshift A ℤ) :
    X.IsOfFiniteType ↔
      ∃ M > 0, ∀ u ∈ (Subshift.languageZ X), ∀ v ∈ (Subshift.languageZ X), ∀ n ≥ M, ∀ w ∈
          (Subshift.wordsOfLengthZ X) n,
        u ++ w ∈ (Subshift.languageZ X) → w ++ v ∈ (Subshift.languageZ X) → u ++ w ++ v ∈
            (Subshift.languageZ X) := by
  refine ⟨fun hX ↦ ?_, fun ⟨M, hM, hover⟩ ↦ ?_⟩
  · obtain ⟨W, F, hFW, rfl⟩ := hX.exists_hasWindow
    let R : ℕ := W.sup Int.natAbs
    refine ⟨2 * R + 1, by omega, fun u hu v hv n hn w hw huw hwv ↦ ?_⟩
    have hu_pos : 0 < u.length := (mem_languageZ_iff_length_pos_and_mem.mp hu).1
    have hw_len : w.length = n := length_of_mem_wordsOfLengthZ hw
    obtain ⟨_, x, hx, hx_uw⟩ := mem_languageZ_iff_length_pos_and_mem.mp huw
    obtain ⟨_, y, hy, hy_wv⟩ := mem_languageZ_iff_length_pos_and_mem.mp hwv
    rw [List.length_append, hw_len] at hx_uw hy_wv
    let y' : ℤ → A := shift (-(u.length : ℤ)) y
    have hy' : y' ∈ Subshift.ofForbidden F := (Subshift.ofForbidden F).mapsTo _ hy
    obtain ⟨hx_u, hx_w⟩ :=
      List.append_inj ((intSubword_add x 0 u.length n).symm.trans hx_uw) (by simp)
    obtain ⟨hy_w, hy_v⟩ :=
      List.append_inj ((intSubword_add y 0 n v.length).symm.trans hy_wv) (by simp [hw_len])
    have hagree : ∀ k : ℤ, (u.length : ℤ) ≤ k → k < (u.length + n : ℤ) → x k = y' k := by
      intro k hlo hhi
      have hlt_w : (k - (u.length : ℤ)).toNat < w.length := by omega
      have hkx := (intSubword_eq_iff.mp hx_w).2 (k - (u.length : ℤ)).toNat hlt_w
      have hky := (intSubword_eq_iff.mp hy_w).2 (k - (u.length : ℤ)).toNat hlt_w
      have hk1 : 0 + (u.length : ℤ) + (((k - (u.length : ℤ)).toNat : ℕ) : ℤ) = k := by omega
      have hk2 : -((u.length : ℤ)) + k = 0 + (((k - (u.length : ℤ)).toNat : ℕ) : ℤ) := by omega
      rw [hk1] at hkx; dsimp only [y', shift_apply]; rw [hk2, hky]; exact hkx
    let z : ℤ → A := fun k ↦ if k < (u.length + n : ℤ) then x k else y' k
    have hz_mem : z ∈ Subshift.ofForbidden F := by
      rw [_root_.SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff]; intro p hp g hoc
      have hsupp : ∀ h ∈ p.support, -(R : ℤ) ≤ h ∧ h ≤ (R : ℤ) := fun h hh ↦ by
        have habs : h.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) (hFW p hp hh); omega
      rcases lt_or_ge (g + (R : ℤ)) (u.length + n : ℤ) with hleft | hright
      · refine _root_.SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff.mp hx p hp g
          (Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
        have hlt : g + h < (u.length + n : ℤ) := by have := (hsupp h hh).2; omega
        simpa [z, hlt] using Pattern.occursInAt_iff.mp hoc h hh
      · refine _root_.SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff.mp hy' p hp g
          (Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
        have hge : (u.length : ℤ) ≤ g + h := by have := (hsupp h hh).1; omega
        have hval := Pattern.occursInAt_iff.mp hoc h hh; dsimp only [z] at hval
        by_cases hlt : g + h < (u.length + n : ℤ)
        · rwa [ite_eq_left hlt, hagree (g + h) hge hlt] at hval
        · rwa [ite_eq_right hlt] at hval
    have hz_sub : intSubword z 0 (u.length + n + v.length) = u ++ w ++ v := by
      rw [intSubword_add, intSubword_add]
      have hz_u : intSubword z 0 u.length = u :=
        (intSubword_eq_intSubword_iff.mpr fun _ _ hhi ↦ ite_eq_left (by omega)).trans hx_u
      have hz_w : intSubword z (0 + (u.length : ℤ)) n = w :=
        (intSubword_eq_intSubword_iff.mpr fun _ _ hhi ↦ ite_eq_left (by omega)).trans hx_w
      have hz_v : intSubword z (0 + ((u.length + n : ℕ) : ℤ)) v.length = v := by
        have h_z_y : intSubword z (0 + ((u.length + n : ℕ) : ℤ)) v.length =
            intSubword (shift (-(u.length : ℤ)) y) (0 + ((u.length + n : ℕ) : ℤ)) v.length :=
          intSubword_eq_intSubword_iff.mpr fun k hlo _ ↦ ite_eq_right (by omega)
        rw [h_z_y, intSubword_shift]; convert hy_v using 2; omega
      rw [hz_u, hz_w, hz_v]
    exact hz_sub ▸ intSubword_mem_languageZ hz_mem 0 (by omega)
  · let W : Finset ℤ := Finset.Icc 0 (M : ℤ)
    let F : Set (Pattern A ℤ) := {p ∈ forbiddenPatterns (X : Set (ℤ → A)) | p.support ⊆ W}
    refine _root_.SymbolicDynamics.FullShift.Subshift.HasWindow.isOfFiniteType
      ⟨F, fun _ hp ↦ hp.2, le_antisymm ?_ ?_⟩
    · rw [← X.ofForbidden_forbiddenPatterns]
      exact _root_.SymbolicDynamics.FullShift.Subshift.ofForbidden_anti fun _ hp ↦ hp.1
    · intro c hc
      have hbase : ∀ i : ℤ, intSubword c i (M + 1) ∈ (Subshift.wordsOfLengthZ X) (M + 1) := fun i
          ↦ by
        let p : Pattern A ℤ := Pattern.fromConfig (shift i c) W
        have hp_not_F : p ∉ F := fun hpF ↦
          _root_.SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff.mp hc p hpF i
            (Pattern.fromConfig_shift_eq_iff_occursInAt.mp rfl)
        have hp_lang : p ∈ LanguageOn (X : Set (ℤ → A)) W := by
          by_contra hnl; exact hp_not_F ⟨mem_forbiddenPatterns_iff.mpr
            (by simpa [p, Pattern.fromConfig_support] using hnl), by simp [p]⟩
        obtain ⟨x, hxX, hx_eq⟩ := mem_languageOn_iff.mp hp_lang
        refine mem_wordsOfLengthZ_iff.mpr ⟨x, hxX, ?_⟩
        rw [show intSubword c i (M + 1) = intSubword (shift i c) 0 (M + 1) by simp,
          intSubword_eq_intSubword_iff]
        intro k hlo hhi; have hkW : k ∈ W := Finset.mem_Icc.mpr ⟨hlo, by omega⟩
        have hcfg := congrArg (fun q : Pattern A ℤ ↦ q.config k) hx_eq
        rwa [Pattern.fromConfig_config_of_mem x W hkW,
          Pattern.fromConfig_config_of_mem (shift i c) W hkW] at hcfg
      have hind : ∀ (k : ℕ) (i : ℤ),
          intSubword c i (M + 1 + k) ∈ (Subshift.wordsOfLengthZ X) (M + 1 + k) := fun k ↦ by
        induction k with
        | zero => exact hbase
        | succ k ih =>
          intro i
          let u := intSubword c i 1; let w := intSubword c (i + 1) (M + k)
          let v := intSubword c (i + 1 + ((M + k : ℕ) : ℤ)) 1
          have huw : u ++ w ∈ (Subshift.languageZ X) :=
            (show intSubword c i (M + 1 + k) = u ++ w by
              simpa [u, w, show M + 1 + k = 1 + (M + k) by omega] using
                intSubword_add c i 1 (M + k)) ▸ mem_languageZ_iff.mpr ⟨M + 1 + k, by omega, ih i⟩
          have hwv : w ++ v ∈ (Subshift.languageZ X) :=
            (show intSubword c (i + 1) (M + 1 + k) = w ++ v by
              simpa [w, v, show M + 1 + k = (M + k) + 1 by omega] using
                intSubword_add c (i + 1) (M + k) 1) ▸
              mem_languageZ_iff.mpr ⟨M + 1 + k, by omega, ih (i + 1)⟩
          have huwv := hover u (mem_languageZ_of_append_left huw (by simp [u]))
            v (mem_languageZ_of_append_right hwv (by simp [v])) (M + k) (by omega) w
            ((mem_wordsOfLengthZ_iff_mem_languageZ (by omega)).mpr
              ⟨by simp [w], mem_languageZ_of_append_right huw (by simp [w]; omega)⟩) huw hwv
          have htot : intSubword c i (M + 1 + (k + 1)) = u ++ w ++ v := by
            have h1 := intSubword_add c i (1 + (M + k)) 1; rw [intSubword_add c i 1 (M + k)] at h1
            simpa [u, w, v, show M + 1 + (k + 1) = 1 + (M + k) + 1 by omega, add_assoc] using h1
          exact (mem_wordsOfLengthZ_iff_mem_languageZ (by omega)).mpr ⟨by simp, htot.symm ▸ huwv⟩
      exact (Subshift.mem_of_forall_exists_intSubword_mem X) fun K ↦
        ⟨-(K : ℤ), M + 1 + 2 * K, le_rfl, by omega, hind (2 * K) (-(K : ℤ))⟩
/-- **Lind–Marcus word-overlap characterization of one-sided SFTs**: over a finite inhabited
discrete alphabet `A`, `X : Subshift A ℕ` is of finite type if and only if there exists `M > 0`
such that whenever `u, v ∈ X.languageNat`, `n ≥ M`, `w ∈ X.wordsOfLengthNat n`, and both `u ++ w`
and `w ++ v` belong to `X.languageNat`, the concatenation `u ++ w ++ v` belongs to
`X.languageNat`. -/
theorem isOfFiniteType_iff_exists_overlapNat (X : Subshift A ℕ) :
    X.IsOfFiniteType ↔
      ∃ M > 0, ∀ u ∈ (Subshift.languageNat X), ∀ v ∈ (Subshift.languageNat X), ∀ n ≥ M, ∀ w ∈
          (Subshift.wordsOfLengthNat X) n,
        u ++ w ∈ (Subshift.languageNat X) → w ++ v ∈ (Subshift.languageNat X) → u ++ w ++ v ∈
            (Subshift.languageNat X) := by
  refine ⟨fun hX ↦ ?_, fun ⟨M, hM, hover⟩ ↦ ?_⟩
  · obtain ⟨W, F, hFW, rfl⟩ := hX.exists_hasWindow
    let M : ℕ := W.sup id + 1
    refine ⟨M, Nat.succ_pos _, fun u hu v hv n hn w hw huw hwv ↦ ?_⟩
    have hu_pos : 0 < u.length := (mem_languageNat_iff_length_pos_and_mem.mp hu).1
    have hw_len : w.length = n := length_of_mem_wordsOfLengthNat hw
    obtain ⟨_, x, hx, hx_uw⟩ := mem_languageNat_iff_length_pos_and_mem.mp huw
    obtain ⟨_, y, hy, hy_wv⟩ := mem_languageNat_iff_length_pos_and_mem.mp hwv
    rw [List.length_append, hw_len] at hx_uw hy_wv
    obtain ⟨hx_u, hx_w⟩ :=
      List.append_inj ((prefixWord_add x u.length n).symm.trans hx_uw) (by simp)
    obtain ⟨hy_w, hy_v⟩ :=
      List.append_inj ((prefixWord_add y n v.length).symm.trans hy_wv) (by simp [hw_len])
    let z : ℕ → A := fun k ↦ if k < u.length + n then x k else y (k - u.length)
    have hz_tail : ∀ k : ℕ, u.length ≤ k → z k = y (k - u.length) := fun k hk ↦ by
      dsimp only [z]
      by_cases hlt : k < u.length + n
      · rw [ite_eq_left hlt]
        have hj : k - u.length < w.length := by omega
        have hkx := (prefixWord_eq_iff.mp hx_w).2 (k - u.length) hj
        have hky := (prefixWord_eq_iff.mp hy_w).2 (k - u.length) hj
        dsimp only [shift_apply] at hkx; rw [Nat.add_sub_of_le hk] at hkx; exact hkx.trans hky.symm
      · exact ite_eq_right hlt
    have hz_mem : z ∈ Subshift.ofForbidden F := by
      rw [_root_.SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff]; intro p hp g hoc
      have hsupp : ∀ h ∈ p.support, h < M := fun h hh ↦
        Nat.lt_succ_of_le (Finset.le_sup (f := id) (hFW p hp hh))
      rcases lt_or_ge g u.length with hg | hg
      · refine _root_.SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff.mp hx p hp g
          (Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
        have hlt : g + h < u.length + n := by have := hsupp h hh; omega
        simpa [z, hlt] using Pattern.occursInAt_iff.mp hoc h hh
      · refine _root_.SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff.mp hy p hp
          (g - u.length) (Pattern.occursInAt_iff.mpr fun h hh ↦ ?_)
        have hval := Pattern.occursInAt_iff.mp hoc h hh
        rwa [hz_tail (g + h) (by omega), show g + h - u.length = g - u.length + h by omega] at hval
    have hz_pre : prefixWord z (u.length + n + v.length) = u ++ w ++ v := by
      rw [prefixWord_add, prefixWord_add]
      have hz_u : prefixWord z u.length = u := prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦
        (ite_eq_left (by omega)).trans ((prefixWord_eq_iff.mp hx_u).2 i hi)⟩
      have hz_w : prefixWord (shift u.length z) n = w :=
        prefixWord_eq_iff.mpr ⟨hw_len, fun i hi ↦ by
          dsimp only [shift_apply]
          rw [hz_tail (u.length + i) (by omega), Nat.add_sub_cancel_left]
          exact (prefixWord_eq_iff.mp hy_w).2 i hi⟩
      have hz_v : prefixWord (shift (u.length + n) z) v.length = v :=
        prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ by
          dsimp only [shift_apply]
          rw [hz_tail (u.length + n + i) (by omega),
            show u.length + n + i - u.length = n + i by omega]
          exact (prefixWord_eq_iff.mp hy_v).2 i hi⟩
      rw [hz_u, hz_w, hz_v]
    have hz_lang :
        prefixWord z (u.length + n + v.length) ∈ Subshift.languageNat (Subshift.ofForbidden F) := by
      simpa using prefixWord_mem_languageNat hz_mem 0 (by omega : 0 < u.length + n + v.length)
    exact hz_pre ▸ hz_lang
  · let W : Finset ℕ := Finset.range (M + 1)
    let F : Set (Pattern A ℕ) := {p ∈ forbiddenPatterns (X : Set (ℕ → A)) | p.support ⊆ W}
    refine _root_.SymbolicDynamics.FullShift.Subshift.HasWindow.isOfFiniteType
      ⟨F, fun _ hp ↦ hp.2, le_antisymm ?_ ?_⟩
    · rw [← X.ofForbidden_forbiddenPatterns]
      exact _root_.SymbolicDynamics.FullShift.Subshift.ofForbidden_anti fun _ hp ↦ hp.1
    · intro c hc
      have hbase : ∀ i : ℕ, prefixWord (shift i c) (M + 1) ∈ (Subshift.wordsOfLengthNat X)
          (M + 1) :=
        fun i ↦ by
          let p : Pattern A ℕ := Pattern.fromConfig (shift i c) W
          have hp_not_F : p ∉ F := fun hpF ↦
            _root_.SymbolicDynamics.FullShift.Subshift.mem_ofForbidden_iff.mp hc p hpF i
              (Pattern.fromConfig_shift_eq_iff_occursInAt.mp rfl)
          have hp_lang : p ∈ LanguageOn (X : Set (ℕ → A)) W := by
            by_contra hnl; exact hp_not_F ⟨mem_forbiddenPatterns_iff.mpr
              (by simpa [p, Pattern.fromConfig_support] using hnl), by simp [p]⟩
          obtain ⟨x, hxX, hx_eq⟩ := mem_languageOn_iff.mp hp_lang
          refine mem_wordsOfLengthNat_iff.mpr ⟨x, hxX, prefixWord_eq_iff.mpr ⟨by simp, ?_⟩⟩
          intro k hk; rw [length_prefixWord] at hk
          have hkW : k ∈ W := Finset.mem_range.mpr hk
          have hcfg := congrArg (fun q : Pattern A ℕ ↦ q.config k) hx_eq
          rw [Pattern.fromConfig_config_of_mem x W hkW,
            Pattern.fromConfig_config_of_mem (shift i c) W hkW] at hcfg
          simpa using hcfg
      have hind : ∀ (k i : ℕ),
          prefixWord (shift i c) (M + 1 + k) ∈ (Subshift.wordsOfLengthNat X) (M + 1 + k) := fun k
              ↦ by
        induction k with
        | zero => exact hbase
        | succ k ih =>
          intro i
          let u := prefixWord (shift i c) 1; let w := prefixWord (shift (i + 1) c) (M + k)
          let v := prefixWord (shift (i + 1 + (M + k)) c) 1
          have huw : u ++ w ∈ (Subshift.languageNat X) :=
            (show prefixWord (shift i c) (M + 1 + k) = u ++ w by
              have h1 := prefixWord_add (shift i c) 1 (M + k); rw [← shift_add i 1 c] at h1
              simpa [u, w, show M + 1 + k = 1 + (M + k) by omega] using h1) ▸
              mem_languageNat_iff.mpr ⟨M + 1 + k, by omega, ih i⟩
          have hwv : w ++ v ∈ (Subshift.languageNat X) :=
            (show prefixWord (shift (i + 1) c) (M + 1 + k) = w ++ v by
              have h1 := prefixWord_add (shift (i + 1) c) (M + k) 1
              rw [← shift_add (i + 1) (M + k) c] at h1
              simpa [w, v, show M + 1 + k = (M + k) + 1 by omega] using h1) ▸
              mem_languageNat_iff.mpr ⟨M + 1 + k, by omega, ih (i + 1)⟩
          have huwv := hover u (mem_languageNat_of_append_left huw (by simp [u]))
            v (mem_languageNat_of_append_right hwv (by simp [v])) (M + k) (by omega) w
            ((mem_wordsOfLengthNat_iff_mem_languageNat (by omega)).mpr
              ⟨by simp [w], mem_languageNat_of_append_right huw (by simp [w]; omega)⟩) huw hwv
          have htot : prefixWord (shift i c) (M + 1 + (k + 1)) = u ++ w ++ v := by
            have h1 := prefixWord_add (shift i c) (1 + (M + k)) 1
            rw [prefixWord_add (shift i c) 1 (M + k), ← shift_add i 1 c,
              ← shift_add i (1 + (M + k)) c] at h1
            simpa [u, w, v, show M + 1 + (k + 1) = 1 + (M + k) + 1 by omega, Nat.add_assoc]
              using h1
          exact (mem_wordsOfLengthNat_iff_mem_languageNat (by omega)).mpr
            ⟨by simp, htot.symm ▸ huwv⟩
      refine mem_of_isClosed_of_forall_prefixWord_mem X.isClosed fun K ↦ ?_
      have hlong : prefixWord c (M + 1 + K) ∈ prefixLanguage (X : Set (ℕ → A)) := by
        have h0 := hind K 0; rw [shift_zero] at h0
        exact (mem_wordsOfLengthNat_iff_mem_prefixLanguage.mp h0).2
      have hpref : prefixWord c K <+: prefixWord c (M + 1 + K) := by
        rw [show M + 1 + K = K + (M + 1) by omega, prefixWord_add]; exact List.prefix_append _ _
      exact mem_prefixLanguage_of_isPrefix hpref hlong
end SFTOverlapCharacterization
end Subshift
end Papers.arxiv_2509_04312.SymbolicDynamics.FullShift
