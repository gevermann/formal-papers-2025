module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yan, "Lattice paths enumerations
   weighted by ascent lengths", arXiv:2501.01152, https://arxiv.org/abs/2501.01152, DOI:
   https://doi.org/10.1016/j.disc.2025.114783. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LatticePath
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.Linarith

/-!
# Step Sets, Nonnegative Lattice Paths, and Ascent-Length Weights

This module formalizes the Section 1 setup of Jun Yan's *Lattice paths enumerations weighted by
ascent lengths* (`arXiv:2501.01152`):

- **Allowed step families and nonnegative paths**: given step index sets `I, J, K` with positive
  horizontal steps $r_i \in \mathbb{Z}_+$ and vertical steps $s_i \in \mathbb{Z}_{\ge 0}$ on
  $I \cup J$ and $-1$ on $K$, `stepSetU`, `stepSetV`, `stepSetW`, `allowedStepSet`, and
  `allowedPathFinset` formalize $\mathcal{U}, \mathcal{V}, \mathcal{W}$ and the finite set
  $\mathcal{P}_n$ of nonnegative-altitude paths from $(0, 0)$ to $(n, 0)$.
- **Ascent-length weights and weighted path sums**: `ascentLengths` records the vector
  $\mathbf{u}(P)$ of maximal contiguous $\mathcal{U}$-block lengths in $P$, and
  `weightedPathSum` forms
  $p_n = \sum_{P \in \mathcal{P}_n} \prod_{i=1}^{|\mathbf{u}(P)|} f(\mathbf{u}(P)_i)$.

## Main declarations

- `Papers.arxiv_2501_01152.stepSetU`, `Papers.arxiv_2501_01152.stepSetV`,
  `Papers.arxiv_2501_01152.stepSetW`, `Papers.arxiv_2501_01152.allowedStepSet`,
  `Papers.arxiv_2501_01152.allowedPathFinset`: allowed step sets and finite path collections
  $\mathcal{P}_n$.
- `Papers.arxiv_2501_01152.ascentLengths`, `Papers.arxiv_2501_01152.weightedPathSum`:
  maximal contiguous $\mathcal{U}$-block length vectors and weighted path sums $p_n$.

## Source correspondence

- `main.tex`, Section 1 (lines 60–65): `stepSetU`, `stepSetV`,
  `stepSetW`, `allowedStepSet`, `allowedPathFinset`, `ascentLengths`, `weightedPathSum`.

## Formalization Notes

- See `README.md#formalization-notes` and `Papers/arxiv_2501_01152/MasterCounterexamples.lean`
  for Erratum 1 regarding step-parametrization injectivity and
  $\mathcal{U} \cap \mathcal{V} = \emptyset$.
-/

public section

namespace Papers.arxiv_2501_01152

open Combinatorics Finset

section StepSetup

/-- Step set $\mathcal{U} = \{(r_i, s_i) \mid i \in I\} \subseteq \mathbb{Z}^2$. -/
def stepSetU {I : Type*} (rU : I → ℕ+) (sU : I → ℕ) : Set (ℤ × ℤ) :=
  Set.range fun i ↦ ((rU i : ℤ), (sU i : ℤ))

/-- Explicit unfolding of `stepSetU`. -/
theorem stepSetU_def {I : Type*} (rU : I → ℕ+) (sU : I → ℕ) :
    stepSetU rU sU = Set.range fun i ↦ ((rU i : ℤ), (sU i : ℤ)) := by
  rfl

@[simp, grind =]
theorem mem_stepSetU_iff {I : Type*} {rU : I → ℕ+} {sU : I → ℕ} {p : ℤ × ℤ} :
    p ∈ stepSetU rU sU ↔ ∃ i : I, ((rU i : ℤ), (sU i : ℤ)) = p := by
  rfl

/-- Every step in `stepSetU` satisfies `1 ≤ s.1` and `0 ≤ s.2`. -/
theorem stepSetU_bounds {I : Type*} {rU : I → ℕ+} {sU : I → ℕ} {s : ℤ × ℤ}
    (hs : s ∈ stepSetU rU sU) : 1 ≤ s.1 ∧ 0 ≤ s.2 := by
  obtain ⟨i, rfl⟩ := mem_stepSetU_iff.mp hs
  have h1 : (1 : ℤ) ≤ ((rU i : ℕ) : ℤ) := by exact_mod_cast (rU i).pos
  exact ⟨h1, Int.natCast_nonneg _⟩

/-- Step set $\mathcal{V} = \{(r_j, s_j) \mid j \in J\} \subseteq \mathbb{Z}^2$. -/
def stepSetV {J : Type*} (rV : J → ℕ+) (sV : J → ℕ) : Set (ℤ × ℤ) :=
  Set.range fun j ↦ ((rV j : ℤ), (sV j : ℤ))

/-- Explicit unfolding of `stepSetV`. -/
theorem stepSetV_def {J : Type*} (rV : J → ℕ+) (sV : J → ℕ) :
    stepSetV rV sV = Set.range fun j ↦ ((rV j : ℤ), (sV j : ℤ)) := by
  rfl

/-- Compatibility between `stepSetV` and `stepSetU`. -/
theorem stepSetV_eq_stepSetU {J : Type*} (rV : J → ℕ+) (sV : J → ℕ) :
    stepSetV rV sV = stepSetU rV sV := by
  rfl

@[simp, grind =]
theorem mem_stepSetV_iff {J : Type*} {rV : J → ℕ+} {sV : J → ℕ} {p : ℤ × ℤ} :
    p ∈ stepSetV rV sV ↔ ∃ j : J, ((rV j : ℤ), (sV j : ℤ)) = p := by
  rfl

/-- Step set $\mathcal{W} = \{(r_k, -1) \mid k \in K\} \subseteq \mathbb{Z}^2$. -/
def stepSetW {K : Type*} (rW : K → ℕ+) : Set (ℤ × ℤ) :=
  Set.range fun k ↦ ((rW k : ℤ), -1)

/-- Explicit unfolding of `stepSetW`. -/
theorem stepSetW_def {K : Type*} (rW : K → ℕ+) :
    stepSetW rW = Set.range fun k ↦ ((rW k : ℤ), -1) := by
  rfl

@[simp, grind =]
theorem mem_stepSetW_iff {K : Type*} {rW : K → ℕ+} {p : ℤ × ℤ} :
    p ∈ stepSetW rW ↔ ∃ k : K, ((rW k : ℤ), -1) = p := by
  rfl

/-- Combined allowed step set $\mathcal{U} \cup \mathcal{V} \cup \mathcal{W}$. -/
def allowedStepSet {I J K : Type*} (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) : Set (ℤ × ℤ) :=
  stepSetU rU sU ∪ stepSetV rV sV ∪ stepSetW rW

/-- Explicit unfolding of `allowedStepSet`. -/
theorem allowedStepSet_def {I J K : Type*} (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) :
    allowedStepSet rU sU rV sV rW = stepSetU rU sU ∪ stepSetV rV sV ∪ stepSetW rW := by
  rfl

@[simp, grind =]
theorem mem_allowedStepSet_iff {I J K : Type*} {rU : I → ℕ+} {sU : I → ℕ}
    {rV : J → ℕ+} {sV : J → ℕ} {rW : K → ℕ+} {p : ℤ × ℤ} :
    p ∈ allowedStepSet rU sU rV sV rW ↔
      p ∈ stepSetU rU sU ∨ p ∈ stepSetV rV sV ∨ p ∈ stepSetW rW := by
  simp only [allowedStepSet, Set.mem_union, or_assoc]

/-- Every step in `allowedStepSet` moves strictly right (`1 ≤ s.1`) and drops by at most `1`
vertically (`-(1 : ℤ) ≤ s.2`). -/
theorem allowedStepSet_bounds {I J K : Type*} (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) {s : ℤ × ℤ}
    (hs : s ∈ allowedStepSet rU sU rV sV rW) :
    1 ≤ s.1 ∧ -(1 : ℤ) ≤ s.2 := by
  rcases mem_allowedStepSet_iff.mp hs with hsU | hsV | hsW
  · obtain ⟨i, rfl⟩ := hsU
    have hr : (1 : ℤ) ≤ ((rU i : ℕ) : ℤ) := by exact_mod_cast (rU i).pos
    exact ⟨hr, by simp⟩
  · obtain ⟨j, rfl⟩ := hsV
    have hr : (1 : ℤ) ≤ ((rV j : ℕ) : ℤ) := by exact_mod_cast (rV j).pos
    exact ⟨hr, by simp⟩
  · obtain ⟨k, rfl⟩ := hsW
    have hr : (1 : ℤ) ≤ ((rW k : ℕ) : ℤ) := by exact_mod_cast (rW k).pos
    exact ⟨hr, le_rfl⟩

/-- `stepSetU` and `stepSetW` are disjoint because steps in `stepSetU` have nonnegative vertical
displacement whereas steps in `stepSetW` have vertical displacement `-1`. -/
theorem disjoint_stepSetU_stepSetW {I K : Type*} (rU : I → ℕ+) (sU : I → ℕ) (rW : K → ℕ+) :
    Disjoint (stepSetU rU sU) (stepSetW rW) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨k, hk⟩
  have h2 := congrArg Prod.snd hk
  dsimp only at h2
  omega

/-- `stepSetV` and `stepSetW` are disjoint because steps in `stepSetV` have nonnegative vertical
displacement whereas steps in `stepSetW` have vertical displacement `-1`. -/
theorem disjoint_stepSetV_stepSetW {J K : Type*} (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) :
    Disjoint (stepSetV rV sV) (stepSetW rW) := by
  rw [Set.disjoint_left]
  rintro _ ⟨j, rfl⟩ ⟨k, hk⟩
  have h2 := congrArg Prod.snd hk
  dsimp only at h2
  omega

/-- Finiteness of the set of nonnegative-altitude paths in `allowedStepSet` from `(0, m)` to
`(n, 0)`. -/
theorem finite_nonnegLatticePathSet_allowed_from {I J K : Type*} (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) (m n : ℕ) :
    (nonnegLatticePathSet (allowedStepSet rU sU rV sV rW) (0, m) (n, 0)).Finite :=
  finite_nonnegLatticePathSet_of_step_bounds 1
    (fun _ hs ↦ allowedStepSet_bounds rU sU rV sV rW hs) (0, m) (n, 0)

/-- The finite set $\mathcal{P}_n$ of nonnegative-altitude paths in `allowedStepSet` from
`(0, 0)` to `(n, 0)`. -/
noncomputable def allowedPathFinset {I J K : Type*} (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) (n : ℕ) : Finset (List (ℤ × ℤ)) :=
  nonnegLatticePathFinset (finite_nonnegLatticePathSet_allowed_from rU sU rV sV rW 0 n)

/-- Explicit unfolding of `allowedPathFinset`. -/
theorem allowedPathFinset_def {I J K : Type*} (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) (n : ℕ) :
    allowedPathFinset rU sU rV sV rW n =
      nonnegLatticePathFinset (finite_nonnegLatticePathSet_allowed_from rU sU rV sV rW 0 n) := by
  rfl

@[simp, grind =]
theorem mem_allowedPathFinset_iff {I J K : Type*} {rU : I → ℕ+} {sU : I → ℕ}
    {rV : J → ℕ+} {sV : J → ℕ} {rW : K → ℕ+} {n : ℕ} {P : List (ℤ × ℤ)} :
    P ∈ allowedPathFinset rU sU rV sV rW n ↔
      IsNonnegLatticePath (allowedStepSet rU sU rV sV rW) (0, 0) (n, 0) P := by
  simp [allowedPathFinset]

/-- At `n = 0`, `allowedPathFinset` consists solely of the empty path `[]`. -/
theorem allowedPathFinset_zero {I J K : Type*} (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) :
    allowedPathFinset rU sU rV sV rW 0 = {[]} := by
  ext P
  rw [Finset.mem_singleton, mem_allowedPathFinset_iff]
  constructor
  · intro hP
    cases P with
    | nil => rfl
    | cons s ss =>
      exfalso
      have hlen := length_le_weight_of_forall_pos 1 0
        (fun t ht ↦ by simpa using (allowedStepSet_bounds rU sU rV sV rW ht).1)
        hP.1 (start := (0, 0))
      rw [hP.pathEnd_eq] at hlen
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero,
        mul_zero, add_zero] at hlen
      omega
  · rintro rfl
    simp

/-- The vector $\mathbf{u}(P)$ recording in order the length of each maximal contiguous block of
steps in $P$ belonging to `U`. -/
noncomputable def ascentLengths (U : Set (ℤ × ℤ)) (P : List (ℤ × ℤ)) : List ℕ+ :=
  runBlockLengths (fun s ↦ @decide (s ∈ U) (Classical.propDecidable _)) P

/-- Explicit unfolding of `ascentLengths`. -/
theorem ascentLengths_def (U : Set (ℤ × ℤ)) (P : List (ℤ × ℤ)) :
    ascentLengths U P =
      runBlockLengths (fun s ↦ @decide (s ∈ U) (Classical.propDecidable _)) P := by
  rfl

@[simp, grind =]
theorem ascentLengths_nil (U : Set (ℤ × ℤ)) : ascentLengths U [] = [] := by
  simp [ascentLengths]

/-- Replacing the noncomputable set membership indicator by a boolean predicate `p` agreeing with
`U` leaves `ascentLengths` unchanged. -/
theorem ascentLengths_eq_runBlockLengths {U : Set (ℤ × ℤ)} (p : ℤ × ℤ → Bool)
    (hp : ∀ s, p s = true ↔ s ∈ U) (P : List (ℤ × ℤ)) :
    ascentLengths U P = runBlockLengths p P := by
  have hfun : (fun s ↦ @decide (s ∈ U) (Classical.propDecidable _)) = p := by
    funext s
    by_cases hs : s ∈ U
    · simp [hs, (hp s).mpr hs]
    · have hpf : p s = false := Bool.eq_false_iff.mpr fun h ↦ hs ((hp s).mp h)
      simp [hs, hpf]
  rw [ascentLengths, hfun]

/-- A nonempty step sequence consisting exclusively of `U`-steps has a single ascent block of
length `L.length`. -/
theorem ascentLengths_all_true {U : Set (ℤ × ℤ)} {L : List (ℤ × ℤ)}
    (hL : ∀ s ∈ L, s ∈ U) (hne : L ≠ []) :
    ascentLengths U L = [Nat.toPNat L.length (List.length_pos_of_ne_nil hne)] := by
  rw [ascentLengths_def]
  exact runBlockLengths_all_true _ (fun s hs ↦ by simp [hL s hs]) hne

/-- Any step `b ∉ U` splits `ascentLengths U` across concatenation. -/
theorem ascentLengths_append_cons_false {U : Set (ℤ × ℤ)} (L₁ : List (ℤ × ℤ)) {b : ℤ × ℤ}
    (hb : b ∉ U) (L₂ : List (ℤ × ℤ)) :
    ascentLengths U (L₁ ++ b :: L₂) = ascentLengths U L₁ ++ ascentLengths U L₂ := by
  rw [ascentLengths_def, ascentLengths_def, ascentLengths_def]
  exact runBlockLengths_append_cons_false _ L₁ (by simp [hb]) L₂

/-- Prefix block extraction for `ascentLengths U` when a nonempty `U`-block `L₁` is followed by
a non-`U` step `b`. -/
theorem ascentLengths_all_true_append_cons_false {U : Set (ℤ × ℤ)} {L₁ : List (ℤ × ℤ)}
    (hL₁ : ∀ s ∈ L₁, s ∈ U) (hne : L₁ ≠ []) {b : ℤ × ℤ} (hb : b ∉ U) (L₂ : List (ℤ × ℤ)) :
    ascentLengths U (L₁ ++ b :: L₂) =
      Nat.toPNat L₁.length (List.length_pos_of_ne_nil hne) :: ascentLengths U L₂ := by
  rw [ascentLengths_append_cons_false L₁ hb L₂, ascentLengths_all_true hL₁ hne,
    List.singleton_append]

/-- Leading steps outside `U` are skipped by `ascentLengths U`. -/
theorem ascentLengths_cons_false {U : Set (ℤ × ℤ)} {b : ℤ × ℤ} (hb : b ∉ U) (L : List (ℤ × ℤ)) :
    ascentLengths U (b :: L) = ascentLengths U L := by
  simpa using ascentLengths_append_cons_false [] hb L

/-- The weighted path sum $p_n = \sum_{P \in \mathcal{P}_n} \prod_{i=1}^{|\mathbf{u}(P)|}
f(\mathbf{u}(P)_i)$ over a commutative ring $R$. -/
noncomputable def weightedPathSum {I J K R : Type*} [CommRing R] (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) (f : ℕ+ → R) (n : ℕ) : R :=
  ∑ P ∈ allowedPathFinset rU sU rV sV rW n, ((ascentLengths (stepSetU rU sU) P).map f).prod

/-- Explicit unfolding of `weightedPathSum`. -/
theorem weightedPathSum_def {I J K R : Type*} [CommRing R] (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) (f : ℕ+ → R) (n : ℕ) :
    weightedPathSum rU sU rV sV rW f n =
      ∑ P ∈ allowedPathFinset rU sU rV sV rW n,
        ((ascentLengths (stepSetU rU sU) P).map f).prod := by
  rfl

@[simp, grind =]
theorem weightedPathSum_zero {I J K R : Type*} [CommRing R] (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) (f : ℕ+ → R) :
    weightedPathSum rU sU rV sV rW f 0 = 1 := by
  simp [weightedPathSum, allowedPathFinset_zero]

end StepSetup

end Papers.arxiv_2501_01152
