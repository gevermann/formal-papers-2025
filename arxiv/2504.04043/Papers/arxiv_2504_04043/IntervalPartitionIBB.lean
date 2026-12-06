module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikram Singh, Min Sun, "An Algorithm to
   Solve Cardinality Constrained Quadratic Optimization Problem with an Application to the Best
   Subset Selection in Regression", arXiv:2504.04043v1, https://arxiv.org/abs/2504.04043, DOI:
   https://doi.org/10.14736/kyb-2026-3-0373. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04043.IntervalBranchAndBound

import Mathlib.Tactic.Linarith

/-!
# Literal Interval-Partition `IBB+` with 2/3-Way 0-Splitting and Multi-Coordinate Branching

Direct formalization of Algorithm `IBB+` (`main.tex` Section 3, Subsection 3.1, Algorithm 1, and
Theorem 3.1) over explicit partitioned coordinate intervals (`{0}`, `[a, 0)`, `(0, b]`, `[a, b]`,
`[a, b] \ {0}`), supporting:

1. General CCQO feasible search boxes $B = [\underline{B}, \overline{B}]$ without requiring
   $0 \in B$;
2. Literal 2-way ($[0, b] = \{0\} \cup (0, b]$, $[a, 0] = [a, 0) \cup \{0\}$) and 3-way
   ($[a, b] = [a, 0) \cup \{0\} \cup (0, b]$) interval 0-partitioning;
3. Single- or multi-coordinate branching;
4. Exact closure-interval lower bounds $\mathrm{lb}\,f(V) = \min_{x \in \overline{V}} f(x)$.

## Main declarations

- `Papers.arxiv_2504_04043.IvlPiece`, `Papers.arxiv_2504_04043.ivlBoxSet`,
  `Papers.arxiv_2504_04043.ivlClosureBoxSet`, `Papers.arxiv_2504_04043.IvlBoxCompat`,
  `Papers.arxiv_2504_04043.ivlInitialBox`, `Papers.arxiv_2504_04043.ivlCollapseToZero`,
  `Papers.arxiv_2504_04043.ivlActiveSet`, `Papers.arxiv_2504_04043.ivlNonzeroSet`,
  `Papers.arxiv_2504_04043.ivlOneSet`, `Papers.arxiv_2504_04043.ivlLb`,
  `Papers.arxiv_2504_04043.ivlUb`: partitioned interval pieces, closure boxes, active/nonzero/
  branchable index sets, and tight closure endpoints.
- `Papers.arxiv_2504_04043.ivlSplitCoord`, `Papers.arxiv_2504_04043.ivlBranchOnList`,
  `Papers.arxiv_2504_04043.ivlPickBranchCoords`, `Papers.arxiv_2504_04043.IvlIBBState`,
  `Papers.arxiv_2504_04043.ivlInitialState`, `Papers.arxiv_2504_04043.ibbIvlProcessChild`,
  `Papers.arxiv_2504_04043.ibbIvlStep`, `Papers.arxiv_2504_04043.ibbIvlRun`,
  `Papers.arxiv_2504_04043.ibbIvlIterCount`: 2/3-way 0-partitioning, multi-coordinate branching,
  and the interval-partition `IBB+` state machine.
- `Papers.arxiv_2504_04043.ibbIvlRun_steps_le`,
  `Papers.arxiv_2504_04043.ibbIvlRun_isCCQOMin`,
  `Papers.arxiv_2504_04043.ibbIvlRun_isCCQOMin_posSemidef`: `4 ^ |κ|` finite-step bound and
  global optimality on arbitrary feasible boxes $B$.

## Source correspondence

From `main.tex` (Sections 1, 3, and 4):

- Subsection 3.1 (2-way and 3-way interval 0-partition): `IvlPiece`, `ivlSplitCoord`,
  `ivlSplitCoord_mem_iff`, `ivlSplitCoord_pairwiseDisjoint`.
- Section 3, Algorithm 1, and Theorem 3.1 (Multi-coordinate branching, general boxes $B$,
  and closure lower bounds $\mathrm{lb}\,f(V) = \min_{x \in \overline{V}} f(x)$):
  `IvlIBBState`, `ibbIvlProcessChild`, `ibbIvlStep`, `ibbIvlRun`, `ibbIvlIterCount`,
  `ibbIvlRun_steps_le`, `ibbIvlRun_isCCQOMin`, `ibbIvlRun_isCCQOMin_posSemidef`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2504_04043

/-! ### Partitioned Coordinate Intervals and Closure Lower Bounds -/

section IntervalPieces

/-- Five interval-piece states resulting from 2-way or 3-way 0-partitioning within `[a, b]`:
singleton `{0}`, unbranched `[a, b]` (with `a ≤ 0 ≤ b`), left negative `[a, 0)`, right positive
`(0, b]`, and zero-free initial interval `[a, b] \ {0}` (when `0 ∉ [a, b]`). -/
inductive IvlPiece : Type
  | zero
  | containsZero
  | neg
  | pos
  | nonzero
  deriving DecidableEq, Repr

/-- Half-open / closed set realization of an interval piece inside `[a, b]`. -/
def IvlPiece.toSet (a b : ℝ) : IvlPiece → Set ℝ
  | .zero => {0}
  | .containsZero => Set.Icc a b
  | .neg => Set.Ico a 0
  | .pos => Set.Ioc 0 b
  | .nonzero => Set.Icc a b \ {0}

lemma IvlPiece.toSet_def (a b : ℝ) (p : IvlPiece) :
    p.toSet a b = match p with
      | .zero => {0}
      | .containsZero => Set.Icc a b
      | .neg => Set.Ico a 0
      | .pos => Set.Ioc 0 b
      | .nonzero => Set.Icc a b \ {0} := by
  cases p <;> rfl

/-- Lower endpoint of the closure interval `p.closureSet a b`. -/
def IvlPiece.lo (a : ℝ) : IvlPiece → ℝ
  | .zero => 0
  | .containsZero => a
  | .neg => a
  | .pos => 0
  | .nonzero => a

/-- Upper endpoint of the closure interval `p.closureSet a b`. -/
def IvlPiece.hi (b : ℝ) : IvlPiece → ℝ
  | .zero => 0
  | .containsZero => b
  | .neg => 0
  | .pos => b
  | .nonzero => b

/-- Closed interval $\overline{p}$ used to evaluate the box lower bound $\mathrm{lb}\,f(V)$. -/
def IvlPiece.closureSet (a b : ℝ) (p : IvlPiece) : Set ℝ :=
  Set.Icc (p.lo a) (p.hi b)

lemma IvlPiece.toSet_subset_closureSet (a b : ℝ) (p : IvlPiece) :
    p.toSet a b ⊆ p.closureSet a b := by
  cases p
  · intro x hx; rw [IvlPiece.toSet, Set.mem_singleton_iff] at hx
    simp [IvlPiece.closureSet, IvlPiece.lo, IvlPiece.hi, hx]
  · intro x hx; exact hx
  · intro x hx; exact ⟨hx.1, hx.2.le⟩
  · intro x hx; exact ⟨hx.1.le, hx.2⟩
  · intro x hx; exact hx.1

/-- Product box subset of `κ → ℝ` determined by bounds `lb, ub` and piece vector `V`. -/
def ivlBoxSet {κ : Type*} (lb ub : κ → ℝ) (V : κ → IvlPiece) : Set (κ → ℝ) :=
  Set.pi Set.univ fun i ↦ (V i).toSet (lb i) (ub i)

@[simp, grind =]
lemma mem_ivlBoxSet_iff {κ : Type*} (lb ub : κ → ℝ) (V : κ → IvlPiece) (x : κ → ℝ) :
    x ∈ ivlBoxSet lb ub V ↔ ∀ i, x i ∈ (V i).toSet (lb i) (ub i) := by
  simp [ivlBoxSet]

/-- Closed box $\overline{V} \subseteq \mathbb{R}^\kappa$ used in Section 4 lower bounds. -/
def ivlClosureBoxSet {κ : Type*} (lb ub : κ → ℝ) (V : κ → IvlPiece) : Set (κ → ℝ) :=
  Set.pi Set.univ fun i ↦ (V i).closureSet (lb i) (ub i)

/-- Lower endpoint vector of `ivlClosureBoxSet lb ub V`. -/
def ivlLb {κ : Type*} (lb : κ → ℝ) (V : κ → IvlPiece) (i : κ) : ℝ :=
  (V i).lo (lb i)

/-- Upper endpoint vector of `ivlClosureBoxSet lb ub V`. -/
def ivlUb {κ : Type*} (ub : κ → ℝ) (V : κ → IvlPiece) (i : κ) : ℝ :=
  (V i).hi (ub i)

/-- Compatibility between bounds `[lb, ub]` and interval-piece vector `V`: every zero-containing
or split piece lies in a subinterval with `lb i ≤ 0 ≤ ub i`, while `.nonzero` marks coordinates
with `lb i ≤ ub i` and `0 ∉ [lb i, ub i]`. -/
def IvlBoxCompat {κ : Type*} (lb ub : κ → ℝ) (V : κ → IvlPiece) : Prop :=
  ∀ i, match V i with
    | .nonzero => lb i ≤ ub i ∧ ¬ (lb i ≤ 0 ∧ 0 ≤ ub i)
    | _ => lb i ≤ 0 ∧ 0 ≤ ub i

/-- Initial interval-piece vector for an arbitrary coordinate box `[lb, ub]`: `[0, 0]` gets `.zero`,
other zero-containing intervals get `.containsZero`, and intervals avoiding `0` get `.nonzero`. -/
noncomputable def ivlInitialBox {κ : Type*} (lb ub : κ → ℝ) (i : κ) : IvlPiece :=
  let _ := Classical.propDecidable
  if lb i ≤ 0 ∧ 0 ≤ ub i then
    if lb i = 0 ∧ ub i = 0 then .zero else .containsZero
  else .nonzero

lemma ivlBoxCompat_initialBox {κ : Type*} {lb ub : κ → ℝ}
    (hle : ∀ i, lb i ≤ ub i) : IvlBoxCompat lb ub (ivlInitialBox lb ub) := by
  intro i
  classical
  dsimp only [ivlInitialBox]
  split_ifs with h0 h00
  · exact h0
  · exact h0
  · exact ⟨hle i, h0⟩

lemma ivlBoxSet_initialBox {κ : Type*} {lb ub : κ → ℝ} :
    ivlBoxSet lb ub (ivlInitialBox lb ub) = boxSet lb ub := by
  ext x
  classical
  simp only [mem_ivlBoxSet_iff, mem_boxSet_iff]
  refine forall_congr' fun i ↦ ?_
  dsimp only [ivlInitialBox]
  split_ifs with h0 h00
  · rw [IvlPiece.toSet, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ hx ▸ h0, fun ⟨h1, h2⟩ ↦ by linarith [h00.1, h00.2]⟩
  · simp [IvlPiece.toSet]
  · rw [IvlPiece.toSet, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Icc]
    refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun hx0 ↦ h0 ?_⟩⟩
    rw [hx0] at hx; exact hx

/-- Collapse remaining `.containsZero` coordinates to `.zero` (terminal convention for `(D3)`). -/
def ivlCollapseToZero {κ : Type*} (V : κ → IvlPiece) (i : κ) : IvlPiece :=
  match V i with
  | .containsZero => .zero
  | p => p

section Finsets

variable {κ : Type*} [Fintype κ]

/-- Coordinates not fixed to `{0}`. -/
def ivlActiveSet (V : κ → IvlPiece) : Finset κ :=
  Finset.univ.filter fun i ↦ V i ≠ .zero

/-- Coordinates strictly bounded away from `0` (`.neg`, `.pos`, or `.nonzero`). -/
def ivlNonzeroSet (V : κ → IvlPiece) : Finset κ :=
  Finset.univ.filter fun i ↦ V i = .neg ∨ V i = .pos ∨ V i = .nonzero

/-- Unbranched coordinates still equal to `.containsZero`. -/
def ivlOneSet (V : κ → IvlPiece) : Finset κ :=
  Finset.univ.filter fun i ↦ V i = .containsZero

@[simp, grind =]
lemma mem_ivlActiveSet_iff (V : κ → IvlPiece) (i : κ) :
    i ∈ ivlActiveSet V ↔ V i ≠ .zero := by
  simp [ivlActiveSet]

@[simp, grind =]
lemma mem_ivlNonzeroSet_iff (V : κ → IvlPiece) (i : κ) :
    i ∈ ivlNonzeroSet V ↔ V i = .neg ∨ V i = .pos ∨ V i = .nonzero := by
  simp [ivlNonzeroSet]

@[simp, grind =]
lemma mem_ivlOneSet_iff (V : κ → IvlPiece) (i : κ) :
    i ∈ ivlOneSet V ↔ V i = .containsZero := by
  simp [ivlOneSet]

lemma ivlOneSet_card_add_ivlNonzeroSet_card_eq_ivlActiveSet_card
    (V : κ → IvlPiece) :
    (ivlOneSet V).card + (ivlNonzeroSet V).card = (ivlActiveSet V).card := by
  classical
  have hdisj : Disjoint (ivlOneSet V) (ivlNonzeroSet V) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [mem_ivlOneSet_iff, mem_ivlNonzeroSet_iff] at h1 h2
    rcases h2 with h2 | h2 | h2 <;> simp [h1] at h2
  have hunion : ivlOneSet V ∪ ivlNonzeroSet V = ivlActiveSet V := by
    ext i
    simp only [Finset.mem_union]
    rw [mem_ivlOneSet_iff, mem_ivlNonzeroSet_iff, mem_ivlActiveSet_iff]
    cases V i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma ivlOneSet_update_card_lt [DecidableEq κ] {V : κ → IvlPiece} {η : κ}
    (hη : V η = .containsZero) (p : IvlPiece) (hp : p ≠ .containsZero) :
    (ivlOneSet (Function.update V η p)).card + 1 = (ivlOneSet V).card := by
  have hmem : η ∈ ivlOneSet V := (mem_ivlOneSet_iff V η).mpr hη
  have hsub : ivlOneSet (Function.update V η p) = (ivlOneSet V).erase η := by
    ext i
    simp only [mem_ivlOneSet_iff, Finset.mem_erase]
    by_cases hi : i = η
    · subst hi; simp [Function.update_self, hp]
    · simp [hi]
  rw [hsub, Finset.card_erase_add_one hmem]

end Finsets

section CompatibilityAndGeometry

variable {κ : Type*}

private lemma ivlBoxCompat_update {lb ub : κ → ℝ} [DecidableEq κ] {V : κ → IvlPiece}
    (hcompat : IvlBoxCompat lb ub V) {η : κ} (h0η : lb η ≤ 0 ∧ 0 ≤ ub η) (p : IvlPiece)
    (hp : p ≠ .nonzero) : IvlBoxCompat lb ub (Function.update V η p) := by
  intro i
  by_cases hi : i = η
  · subst hi
    rw [Function.update_self]
    cases p
    · exact h0η
    · exact h0η
    · exact h0η
    · exact h0η
    · exact False.elim (hp rfl)
  · rw [Function.update_of_ne hi]
    exact hcompat i

private lemma ivlLb_le_ivlUb_of_compat {lb ub : κ → ℝ} {V : κ → IvlPiece}
    (hcompat : IvlBoxCompat lb ub V) (i : κ) : ivlLb lb V i ≤ ivlUb ub V i := by
  have hi := hcompat i
  dsimp only [ivlLb, ivlUb]
  cases hVi : V i <;> simp only [hVi] at hi
  · dsimp only [IvlPiece.lo, IvlPiece.hi]; exact le_rfl
  · dsimp only [IvlPiece.lo, IvlPiece.hi]; exact hi.1.trans hi.2
  · dsimp only [IvlPiece.lo, IvlPiece.hi]; exact hi.1
  · dsimp only [IvlPiece.lo, IvlPiece.hi]; exact hi.2
  · dsimp only [IvlPiece.lo, IvlPiece.hi]; exact hi.1

private lemma zero_mem_of_not_nonzero {lb ub : κ → ℝ} {V : κ → IvlPiece}
    (hcompat : IvlBoxCompat lb ub V) {i : κ} (h1 : V i = .zero ∨ V i = .containsZero) :
    lb i ≤ 0 ∧ 0 ≤ ub i := by
  have hi := hcompat i
  rcases h1 with h | h <;> simp only [h] at hi <;> exact hi

private lemma lo_le_hi_of_zero_or_containsZero {lb ub : κ → ℝ} {V : κ → IvlPiece}
    (hcompat : IvlBoxCompat lb ub V) {i : κ} (hi : V i ≠ .neg ∧ V i ≠ .pos ∧ V i ≠ .nonzero) :
    ivlLb lb V i ≤ 0 ∧ 0 ≤ ivlUb ub V i := by
  have hc := hcompat i
  dsimp only [ivlLb, ivlUb]
  cases hVi : V i
  · dsimp only [IvlPiece.lo, IvlPiece.hi]; exact ⟨le_rfl, le_rfl⟩
  · dsimp only [IvlPiece.lo, IvlPiece.hi]; simpa [hVi] using hc
  · exact False.elim (hi.1 hVi)
  · exact False.elim (hi.2.1 hVi)
  · exact False.elim (hi.2.2 hVi)

private lemma ivlBounds_within_box {lb ub : κ → ℝ} {V : κ → IvlPiece}
    (hcompat : IvlBoxCompat lb ub V) (i : κ) :
    lb i ≤ ivlLb lb V i ∧ ivlUb ub V i ≤ ub i := by
  have hc := hcompat i
  dsimp only [ivlLb, ivlUb]
  cases hVi : V i <;> simp only [hVi] at hc
  · dsimp only [IvlPiece.lo, IvlPiece.hi]; exact hc
  · dsimp only [IvlPiece.lo, IvlPiece.hi]; exact ⟨le_rfl, le_rfl⟩
  · dsimp only [IvlPiece.lo, IvlPiece.hi]; exact ⟨le_rfl, hc.2⟩
  · dsimp only [IvlPiece.lo, IvlPiece.hi]; exact ⟨hc.1, le_rfl⟩
  · dsimp only [IvlPiece.lo, IvlPiece.hi]; exact ⟨le_rfl, le_rfl⟩

lemma nonempty_subBoxSet_ivlActiveSet_of_compat [Fintype κ] {lb ub : κ → ℝ} {V : κ → IvlPiece}
    (hcompat : IvlBoxCompat lb ub V) :
    (subBoxSet (ivlLb lb V) (ivlUb ub V) (ivlActiveSet V)).Nonempty := by
  classical
  refine ⟨fun i ↦ if i ∈ ivlActiveSet V then ivlLb lb V i else 0, ?_⟩
  rw [mem_subBoxSet_iff, mem_boxSet_iff]
  refine ⟨fun i ↦ ?_, fun i hi ↦ by simp [hi]⟩
  by_cases hi : i ∈ ivlActiveSet V
  · simp only [hi, ↓reduceIte]
    exact ⟨le_rfl, ivlLb_le_ivlUb_of_compat hcompat i⟩
  · simp only [hi, ↓reduceIte]
    rw [mem_ivlActiveSet_iff, not_not] at hi
    simp [ivlLb, ivlUb, hi, IvlPiece.lo, IvlPiece.hi]

lemma nonempty_subBoxSet_ivlNonzeroSet_of_compat [Fintype κ] {lb ub : κ → ℝ} {V : κ → IvlPiece}
    (hcompat : IvlBoxCompat lb ub V) :
    (subBoxSet (ivlLb lb V) (ivlUb ub V) (ivlNonzeroSet V)).Nonempty := by
  classical
  refine ⟨fun i ↦ if i ∈ ivlNonzeroSet V then ivlLb lb V i else 0, ?_⟩
  rw [mem_subBoxSet_iff, mem_boxSet_iff]
  refine ⟨fun i ↦ ?_, fun i hi ↦ by simp [hi]⟩
  by_cases hi : i ∈ ivlNonzeroSet V
  · simp only [hi, ↓reduceIte]
    exact ⟨le_rfl, ivlLb_le_ivlUb_of_compat hcompat i⟩
  · simp only [hi, ↓reduceIte]
    rw [mem_ivlNonzeroSet_iff] at hi
    push Not at hi
    exact lo_le_hi_of_zero_or_containsZero hcompat hi

lemma ivlBoxSet_subset_subBoxSet_activeSet {lb ub : κ → ℝ} [Fintype κ] {V : κ → IvlPiece}
    (x : κ → ℝ) (hx : x ∈ ivlBoxSet lb ub V) :
    x ∈ subBoxSet (ivlLb lb V) (ivlUb ub V) (ivlActiveSet V) := by
  rw [mem_ivlBoxSet_iff] at hx
  rw [mem_subBoxSet_iff, mem_boxSet_iff]
  refine ⟨fun i ↦ (V i).toSet_subset_closureSet (lb i) (ub i) (hx i), fun i hi ↦ ?_⟩
  rw [mem_ivlActiveSet_iff, not_not] at hi
  simpa [hi, IvlPiece.toSet] using hx i

private lemma subBoxSet_ivlActiveSet_subset_boxSet_of_compat [Fintype κ] {lb ub : κ → ℝ}
    {V : κ → IvlPiece} (hcompat : IvlBoxCompat lb ub V) :
    subBoxSet (ivlLb lb V) (ivlUb ub V) (ivlActiveSet V) ⊆ boxSet lb ub := by
  intro x hx
  rw [mem_subBoxSet_iff, mem_boxSet_iff] at hx
  rw [mem_boxSet_iff]
  intro i
  have hbd := ivlBounds_within_box hcompat i
  exact ⟨hbd.1.trans (hx.1 i).1, (hx.1 i).2.trans hbd.2⟩

private lemma subBoxSet_ivlNonzeroSet_subset_boxSet_of_compat [Fintype κ] {lb ub : κ → ℝ}
    {V : κ → IvlPiece} (hcompat : IvlBoxCompat lb ub V) :
    subBoxSet (ivlLb lb V) (ivlUb ub V) (ivlNonzeroSet V) ⊆ boxSet lb ub := by
  intro x hx
  rw [mem_subBoxSet_iff, mem_boxSet_iff] at hx
  rw [mem_boxSet_iff]
  intro i
  have hbd := ivlBounds_within_box hcompat i
  exact ⟨hbd.1.trans (hx.1 i).1, (hx.1 i).2.trans hbd.2⟩

lemma ivlBoxSet_infeasible_of_d1 [Fintype κ] {lb ub : κ → ℝ} {k : ℕ} {V : κ → IvlPiece}
    (hD1 : k < (ivlNonzeroSet V).card) :
    ∀ x ∈ ivlBoxSet lb ub V, x ∉ ccqoFeasibleSet lb ub k := by
  classical
  intro x hx hfeas
  have hsub : ivlNonzeroSet V ⊆ Finset.univ.filter fun i ↦ x i ≠ 0 := by
    intro i hi
    rw [mem_ivlNonzeroSet_iff] at hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    have hxi := (mem_ivlBoxSet_iff lb ub V x).mp hx i
    rcases hi with h | h | h <;> rw [h, IvlPiece.toSet] at hxi
    · exact hxi.2.ne
    · exact hxi.1.ne'
    · exact hxi.2
  have hk : k < l0Norm x :=
    lt_of_lt_of_le hD1 (by rw [l0Norm_def]; exact Finset.card_le_card hsub)
  exact not_lt_of_ge ((mem_ccqoFeasibleSet_iff lb ub k x).mp hfeas).2 hk

lemma ivlBoxSet_d3_fathom_of_compat [Fintype κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} {k : ℕ} {V : κ → IvlPiece} (hcompat : IvlBoxCompat lb ub V)
    (hD3 : (ivlNonzeroSet V).card = k) :
    boxArgMinTotal Q q c (ivlLb lb V) (ivlUb ub V) (ivlNonzeroSet V) ∈ ccqoFeasibleSet lb ub k ∧
      ∀ x ∈ ivlBoxSet lb ub V, x ∈ ccqoFeasibleSet lb ub k →
        subsetBoxMin Q q c (ivlLb lb V) (ivlUb ub V) (ivlNonzeroSet V) ≤ ccqoObj Q q c x := by
  classical
  have hneN := nonempty_subBoxSet_ivlNonzeroSet_of_compat hcompat
  refine ⟨?_, ?_⟩
  · have hm : boxArgMinTotal Q q c (ivlLb lb V) (ivlUb ub V) (ivlNonzeroSet V) ∈
        subBoxSet (ivlLb lb V) (ivlUb ub V) (ivlNonzeroSet V) :=
      boxArgMinTotal_mem_subBoxSet Q q c hneN
    exact (mem_ccqoFeasibleSet_iff lb ub k _).mpr
      ⟨subBoxSet_ivlNonzeroSet_subset_boxSet_of_compat hcompat hm,
        hD3 ▸ l0Norm_le_of_eq_zero ((mem_subBoxSet_iff _ _ _ _).mp hm).2⟩
  · intro x hx hfeas
    have hsub : ivlNonzeroSet V ⊆ Finset.univ.filter fun i ↦ x i ≠ 0 := by
      intro i hi
      rw [mem_ivlNonzeroSet_iff] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      have hxi := (mem_ivlBoxSet_iff lb ub V x).mp hx i
      rcases hi with h | h | h <;> rw [h, IvlPiece.toSet] at hxi
      · exact hxi.2.ne
      · exact hxi.1.ne'
      · exact hxi.2
    have hcard : (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ (ivlNonzeroSet V).card := by
      rw [hD3, ← l0Norm_def]; exact ((mem_ccqoFeasibleSet_iff lb ub k x).mp hfeas).2
    have heq : Finset.univ.filter (fun i ↦ x i ≠ 0) = ivlNonzeroSet V :=
      (Finset.eq_of_subset_of_card_le hsub hcard).symm
    have hx_sub : x ∈ subBoxSet (ivlLb lb V) (ivlUb ub V) (ivlNonzeroSet V) := by
      rw [mem_subBoxSet_iff, mem_boxSet_iff]
      refine ⟨fun i ↦ (V i).toSet_subset_closureSet (lb i) (ub i)
        ((mem_ivlBoxSet_iff lb ub V x).mp hx i), fun i hi ↦ ?_⟩
      by_contra hne0
      have him : i ∈ Finset.univ.filter (fun j ↦ x j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩
      rw [heq] at him
      exact hi him
    exact subsetBoxMin_le_of_mem Q q c hx_sub

lemma ivlBoxSet_d24_fathom_of_compat [Fintype κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub : κ → ℝ} {k : ℕ} {V : κ → IvlPiece} (hcompat : IvlBoxCompat lb ub V)
    (hD24 : (ivlActiveSet V).card ≤ k) :
    boxArgMinTotal Q q c (ivlLb lb V) (ivlUb ub V) (ivlActiveSet V) ∈ ccqoFeasibleSet lb ub k ∧
      ∀ x ∈ ivlBoxSet lb ub V,
        subsetBoxMin Q q c (ivlLb lb V) (ivlUb ub V) (ivlActiveSet V) ≤ ccqoObj Q q c x := by
  have hneA := nonempty_subBoxSet_ivlActiveSet_of_compat hcompat
  refine ⟨?_, ?_⟩
  · have hm : boxArgMinTotal Q q c (ivlLb lb V) (ivlUb ub V) (ivlActiveSet V) ∈
        subBoxSet (ivlLb lb V) (ivlUb ub V) (ivlActiveSet V) :=
      boxArgMinTotal_mem_subBoxSet Q q c hneA
    exact (mem_ccqoFeasibleSet_iff lb ub k _).mpr
      ⟨subBoxSet_ivlActiveSet_subset_boxSet_of_compat hcompat hm,
        (l0Norm_le_of_eq_zero ((mem_subBoxSet_iff _ _ _ _).mp hm).2).trans hD24⟩
  · intro x hx
    exact subsetBoxMin_le_of_mem Q q c (ivlBoxSet_subset_subBoxSet_activeSet x hx)

end CompatibilityAndGeometry

end IntervalPieces

/-! ### 2/3-Way Coordinate Splitting and Multi-Coordinate Branching (§3.1, Algorithm 1) -/

section IntervalBranching

variable {κ : Type*}

/-- Literal 2-way or 3-way 0-partition of coordinate `η` when `V η = .containsZero`:
- if `lb η < 0 ∧ 0 < ub η`, splits `[lb η, ub η]` into 3 pieces `[lb η, 0)`, `{0}`, `(0, ub η]`;
- if `lb η = 0`, splits `[0, ub η]` into 2 pieces `{0}`, `(0, ub η]`;
- otherwise (`lb η < 0` and `ub η = 0`), splits `[lb η, 0]` into 2 pieces `[lb η, 0)`, `{0}`. -/
noncomputable def ivlSplitCoord [DecidableEq κ] (lb ub : κ → ℝ) (V : κ → IvlPiece) (η : κ) :
    List (κ → IvlPiece) :=
  @ite _ (lb η < 0 ∧ 0 < ub η) (Classical.propDecidable _)
    [Function.update V η .neg, Function.update V η .zero, Function.update V η .pos]
    (@ite _ (lb η = 0) (Classical.propDecidable _)
      [Function.update V η .zero, Function.update V η .pos]
      [Function.update V η .neg, Function.update V η .zero])

lemma ivlSplitCoord_length_le [DecidableEq κ] (lb ub : κ → ℝ) (V : κ → IvlPiece) (η : κ) :
    (ivlSplitCoord lb ub V η).length ≤ 3 := by
  classical
  dsimp only [ivlSplitCoord]
  split_ifs <;> simp

lemma ivlSplitCoord_compat [DecidableEq κ] {lb ub : κ → ℝ} {V : κ → IvlPiece}
    (hcompat : IvlBoxCompat lb ub V) {η : κ} (hVη : V η = .containsZero) :
    ∀ W ∈ ivlSplitCoord lb ub V η, IvlBoxCompat lb ub W := by
  have h0η : lb η ≤ 0 ∧ 0 ≤ ub η := zero_mem_of_not_nonzero hcompat (Or.inr hVη)
  intro W hW
  dsimp only [ivlSplitCoord] at hW
  split_ifs at hW
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl
    · exact ivlBoxCompat_update hcompat h0η .neg (by decide)
    · exact ivlBoxCompat_update hcompat h0η .zero (by decide)
    · exact ivlBoxCompat_update hcompat h0η .pos (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl
    · exact ivlBoxCompat_update hcompat h0η .zero (by decide)
    · exact ivlBoxCompat_update hcompat h0η .pos (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl
    · exact ivlBoxCompat_update hcompat h0η .neg (by decide)
    · exact ivlBoxCompat_update hcompat h0η .zero (by decide)

lemma ivlSplitCoord_oneSet_card [Fintype κ] [DecidableEq κ] (lb ub : κ → ℝ)
    {V : κ → IvlPiece} {η : κ} (hVη : V η = .containsZero) :
    ∀ W ∈ ivlSplitCoord lb ub V η, (ivlOneSet W).card + 1 = (ivlOneSet V).card := by
  intro W hW
  dsimp only [ivlSplitCoord] at hW
  split_ifs at hW
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl
    · exact ivlOneSet_update_card_lt hVη .neg (by decide)
    · exact ivlOneSet_update_card_lt hVη .zero (by decide)
    · exact ivlOneSet_update_card_lt hVη .pos (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl
    · exact ivlOneSet_update_card_lt hVη .zero (by decide)
    · exact ivlOneSet_update_card_lt hVη .pos (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl
    · exact ivlOneSet_update_card_lt hVη .neg (by decide)
    · exact ivlOneSet_update_card_lt hVη .zero (by decide)

private lemma mem_ivlBoxSet_update_of_mem [DecidableEq κ] {lb ub : κ → ℝ} {V : κ → IvlPiece}
    {η : κ} (x : κ → ℝ) (hx : x ∈ ivlBoxSet lb ub V) (p : IvlPiece)
    (hp : x η ∈ p.toSet (lb η) (ub η)) :
    x ∈ ivlBoxSet lb ub (Function.update V η p) := by
  rw [mem_ivlBoxSet_iff]; intro i
  by_cases hi : i = η
  · subst hi; simp only [Function.update_self]; exact hp
  · simp only [Function.update_of_ne hi]; exact (mem_ivlBoxSet_iff lb ub V x).mp hx i

private lemma mem_ivlBoxSet_of_update_mem [DecidableEq κ] {lb ub : κ → ℝ} {V : κ → IvlPiece}
    {η : κ} (p : IvlPiece) (x : κ → ℝ)
    (hx : x ∈ ivlBoxSet lb ub (Function.update V η p))
    (hVη : x η ∈ p.toSet (lb η) (ub η) → x η ∈ (V η).toSet (lb η) (ub η)) :
    x ∈ ivlBoxSet lb ub V := by
  rw [mem_ivlBoxSet_iff]; intro i
  by_cases hi : i = η
  · subst hi
    exact hVη (by simpa [Function.update_self] using (mem_ivlBoxSet_iff lb ub _ x).mp hx i)
  · simpa [Function.update_of_ne hi] using (mem_ivlBoxSet_iff lb ub _ x).mp hx i

/-- The 2-way or 3-way 0-partition of coordinate `η` exactly decomposes `ivlBoxSet lb ub V`. -/
theorem ivlSplitCoord_mem_iff [DecidableEq κ] {lb ub : κ → ℝ} {V : κ → IvlPiece}
    (hcompat : IvlBoxCompat lb ub V) {η : κ} (hVη : V η = .containsZero) (x : κ → ℝ) :
    x ∈ ivlBoxSet lb ub V ↔ ∃ W ∈ ivlSplitCoord lb ub V η, x ∈ ivlBoxSet lb ub W := by
  have h0η : lb η ≤ 0 ∧ 0 ≤ ub η := zero_mem_of_not_nonzero hcompat (Or.inr hVη)
  dsimp only [ivlSplitCoord]
  split_ifs with hlt heq
  · have hpart := splitAtZero_of_lt_of_pos hlt.1 hlt.2
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    constructor
    · intro hx
      have hxη : x η ∈ Set.Icc (lb η) (ub η) := by
        simpa [hVη, IvlPiece.toSet] using (mem_ivlBoxSet_iff lb ub V x).mp hx η
      rw [hpart] at hxη
      rcases hxη with hneg | hx0 | hpos
      · exact Or.inl (mem_ivlBoxSet_update_of_mem x hx .neg hneg)
      · exact Or.inr (Or.inl (mem_ivlBoxSet_update_of_mem x hx .zero hx0))
      · exact Or.inr (Or.inr (mem_ivlBoxSet_update_of_mem x hx .pos hpos))
    · rintro (hx | hx | hx)
      · refine mem_ivlBoxSet_of_update_mem .neg x hx fun h ↦ ?_
        rw [hVη, IvlPiece.toSet, hpart]; exact Or.inl h
      · refine mem_ivlBoxSet_of_update_mem .zero x hx fun h ↦ ?_
        rw [hVη, IvlPiece.toSet, hpart]; exact Or.inr (Or.inl h)
      · refine mem_ivlBoxSet_of_update_mem .pos x hx fun h ↦ ?_
        rw [hVη, IvlPiece.toSet, hpart]; exact Or.inr (Or.inr h)
  · have hpart : Set.Icc (lb η) (ub η) = {0} ∪ Set.Ioc 0 (ub η) := by
      simpa [heq] using splitAtZero_of_eq_left h0η.2
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    constructor
    · intro hx
      have hxη : x η ∈ Set.Icc (lb η) (ub η) := by
        simpa [hVη, IvlPiece.toSet] using (mem_ivlBoxSet_iff lb ub V x).mp hx η
      rw [hpart] at hxη
      rcases hxη with hx0 | hpos
      · exact Or.inl (mem_ivlBoxSet_update_of_mem x hx .zero hx0)
      · exact Or.inr (mem_ivlBoxSet_update_of_mem x hx .pos hpos)
    · rintro (hx | hx)
      · refine mem_ivlBoxSet_of_update_mem .zero x hx fun h ↦ ?_
        rw [hVη, IvlPiece.toSet, hpart]; exact Or.inl h
      · refine mem_ivlBoxSet_of_update_mem .pos x hx fun h ↦ ?_
        rw [hVη, IvlPiece.toSet, hpart]; exact Or.inr h
  · have hub0 : ub η = 0 := by
      have : ¬ (0 < ub η) := fun hpos ↦ hlt ⟨lt_of_le_of_ne h0η.1 heq, hpos⟩
      linarith [h0η.2]
    have hpart : Set.Icc (lb η) (ub η) = Set.Ico (lb η) 0 ∪ {0} := by
      simpa [hub0] using splitAtZero_of_eq_right h0η.1
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    constructor
    · intro hx
      have hxη : x η ∈ Set.Icc (lb η) (ub η) := by
        simpa [hVη, IvlPiece.toSet] using (mem_ivlBoxSet_iff lb ub V x).mp hx η
      rw [hpart] at hxη
      rcases hxη with hneg | hx0
      · exact Or.inl (mem_ivlBoxSet_update_of_mem x hx .neg hneg)
      · exact Or.inr (mem_ivlBoxSet_update_of_mem x hx .zero hx0)
    · rintro (hx | hx)
      · refine mem_ivlBoxSet_of_update_mem .neg x hx fun h ↦ ?_
        rw [hVη, IvlPiece.toSet, hpart]; exact Or.inl h
      · refine mem_ivlBoxSet_of_update_mem .zero x hx fun h ↦ ?_
        rw [hVη, IvlPiece.toSet, hpart]; exact Or.inr h

/-- The child boxes produced by `ivlSplitCoord lb ub V η` are pairwise disjoint. -/
theorem ivlSplitCoord_pairwiseDisjoint [DecidableEq κ] (lb ub : κ → ℝ) (V : κ → IvlPiece)
    (η : κ) : (ivlSplitCoord lb ub V η).Pairwise fun A B ↦ Disjoint (ivlBoxSet lb ub A)
      (ivlBoxSet lb ub B) := by
  have disjOf : ∀ (p₁ p₂ : IvlPiece),
      Disjoint (p₁.toSet (lb η) (ub η)) (p₂.toSet (lb η) (ub η)) →
      Disjoint (ivlBoxSet lb ub (Function.update V η p₁))
        (ivlBoxSet lb ub (Function.update V η p₂)) := by
    intro p₁ p₂ hdisj
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 := (mem_ivlBoxSet_iff lb ub _ x).mp hx1 η
    have h2 := (mem_ivlBoxSet_iff lb ub _ x).mp hx2 η
    simp only [Function.update_self] at h1 h2
    exact (Set.disjoint_left.mp hdisj) h1 h2
  dsimp only [ivlSplitCoord]
  split_ifs
  · refine List.pairwise_cons.mpr ⟨fun B hB ↦ ?_, List.pairwise_cons.mpr ⟨fun B hB ↦ ?_,
      List.pairwise_singleton _ _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact disjOf .neg .zero (disjoint_Ico_zero (lb η))
      · exact disjOf .neg .pos (disjoint_Ico_Ioc (lb η) (ub η))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl
      exact disjOf .zero .pos (disjoint_zero_Ioc (ub η))
  · refine List.pairwise_cons.mpr ⟨fun B hB ↦ ?_, List.pairwise_singleton _ _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl
    exact disjOf .zero .pos (disjoint_zero_Ioc (ub η))
  · refine List.pairwise_cons.mpr ⟨fun B hB ↦ ?_, List.pairwise_singleton _ _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl
    exact disjOf .neg .zero (disjoint_Ico_zero (lb η))

/-- Recursively apply 2/3-way interval 0-splitting along every `.containsZero` coordinate in
`coords`, realizing multi-coordinate interval branching (`main.tex` Section 3, line 206). -/
noncomputable def ivlBranchOnList [DecidableEq κ] (lb ub : κ → ℝ) (V : κ → IvlPiece) :
    List κ → List (κ → IvlPiece)
  | [] => [V]
  | η :: rest =>
      if V η = .containsZero then
        (ivlSplitCoord lb ub V η).flatMap fun W ↦ ivlBranchOnList lb ub W rest
      else ivlBranchOnList lb ub V rest

/-- Filter `chooseCoords V` to active `.containsZero` coordinates, falling back to a witness
from `ivlOneSet V` when empty. -/
noncomputable def ivlPickBranchCoords [Fintype κ]
    (chooseCoords : (κ → IvlPiece) → List κ) (V : κ → IvlPiece)
    (hne : (ivlOneSet V).Nonempty) : List κ :=
  let cs := (chooseCoords V).filter fun i ↦ decide (V i = .containsZero)
  if cs = [] then [Classical.choose hne] else cs

lemma ivlPickBranchCoords_exists_mem [Fintype κ]
    (chooseCoords : (κ → IvlPiece) → List κ) (V : κ → IvlPiece)
    (hne : (ivlOneSet V).Nonempty) :
    ∃ η ∈ ivlPickBranchCoords chooseCoords V hne, V η = .containsZero := by
  dsimp only [ivlPickBranchCoords]
  split_ifs with hcs
  · refine ⟨Classical.choose hne, by simp, ?_⟩
    exact (mem_ivlOneSet_iff V _).mp (Classical.choose_spec hne)
  · obtain ⟨η, hη⟩ := List.exists_mem_of_ne_nil _ hcs
    have hηf := List.mem_filter.mp hη
    exact ⟨η, hη, by simpa using hηf.2⟩

/-- Queue termination potential `∑ V ∈ L, 4 ^ (ivlOneSet V).card` (since each branched coordinate
replaces 1 node of weight `4 ^ m` by at most `3` children of weight `4 ^ (m - 1)`). -/
def ivlQueuePotential [Fintype κ] (L : List (κ → IvlPiece)) : ℕ :=
  (L.map fun V ↦ 4 ^ (ivlOneSet V).card).sum

@[simp]
lemma ivlQueuePotential_nil [Fintype κ] : ivlQueuePotential ([] : List (κ → IvlPiece)) = 0 := by
  simp [ivlQueuePotential]

@[simp]
lemma ivlQueuePotential_cons [Fintype κ] (V : κ → IvlPiece) (L : List (κ → IvlPiece)) :
    ivlQueuePotential (V :: L) = 4 ^ (ivlOneSet V).card + ivlQueuePotential L := by
  simp [ivlQueuePotential]

lemma ivlQueuePotential_append [Fintype κ] (L₁ L₂ : List (κ → IvlPiece)) :
    ivlQueuePotential (L₁ ++ L₂) = ivlQueuePotential L₁ + ivlQueuePotential L₂ := by
  simp [ivlQueuePotential]

lemma ivlBoxCompat_branchOnList [DecidableEq κ] {lb ub : κ → ℝ} {V : κ → IvlPiece}
    (hcompat : IvlBoxCompat lb ub V) (coords : List κ) :
    ∀ W ∈ ivlBranchOnList lb ub V coords, IvlBoxCompat lb ub W := by
  induction coords generalizing V with
  | nil =>
      intro W hW; simp only [ivlBranchOnList, List.mem_singleton] at hW; rwa [hW]
  | cons η rest ih =>
      intro W hW
      dsimp only [ivlBranchOnList] at hW
      split_ifs at hW with hVη
      · rw [List.mem_flatMap] at hW
        obtain ⟨W₁, hW₁, hW₂⟩ := hW
        exact ih (ivlSplitCoord_compat hcompat hVη W₁ hW₁) W hW₂
      · exact ih hcompat W hW

lemma mem_ivlBoxSet_branchOnList_iff [DecidableEq κ] {lb ub : κ → ℝ} {V : κ → IvlPiece}
    (hcompat : IvlBoxCompat lb ub V) (coords : List κ) (x : κ → ℝ) :
    x ∈ ivlBoxSet lb ub V ↔ ∃ W ∈ ivlBranchOnList lb ub V coords, x ∈ ivlBoxSet lb ub W := by
  induction coords generalizing V with
  | nil => simp [ivlBranchOnList]
  | cons η rest ih =>
      dsimp only [ivlBranchOnList]
      split_ifs with hVη
      · rw [ivlSplitCoord_mem_iff hcompat hVη x]
        constructor
        · rintro ⟨W₁, hW₁, hx1⟩
          rw [ih (ivlSplitCoord_compat hcompat hVη W₁ hW₁)] at hx1
          obtain ⟨W₂, hW₂, hx2⟩ := hx1
          exact ⟨W₂, List.mem_flatMap.mpr ⟨W₁, hW₁, hW₂⟩, hx2⟩
        · rintro ⟨W₂, hW₂, hx2⟩
          rw [List.mem_flatMap] at hW₂
          obtain ⟨W₁, hW₁, hW₂⟩ := hW₂
          exact ⟨W₁, hW₁, (ih (ivlSplitCoord_compat hcompat hVη W₁ hW₁)).mpr ⟨W₂, hW₂, hx2⟩⟩
      · exact ih hcompat

private lemma ivlQueuePotential_flatMap_le [Fintype κ] {L : List (κ → IvlPiece)}
    {f : (κ → IvlPiece) → List (κ → IvlPiece)} {B : ℕ}
    (hf : ∀ W ∈ L, ivlQueuePotential (f W) ≤ B) :
    ivlQueuePotential (L.flatMap f) ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
      rw [List.flatMap_cons, ivlQueuePotential_append, List.length_cons, Nat.succ_mul]
      have hhd := hf hd (by simp)
      have htl := ih fun W hW ↦ hf W (by simp [hW])
      omega

private lemma ivlQueuePotential_branchOnList_le [Fintype κ] [DecidableEq κ] (lb ub : κ → ℝ)
    (V : κ → IvlPiece) (coords : List κ) :
    ivlQueuePotential (ivlBranchOnList lb ub V coords) ≤ 4 ^ (ivlOneSet V).card := by
  induction coords generalizing V with
  | nil => simp [ivlBranchOnList]
  | cons η rest ih =>
      dsimp only [ivlBranchOnList]
      split_ifs with hVη
      · have hpos : 0 < (ivlOneSet V).card :=
          Finset.card_pos.mpr ⟨η, (mem_ivlOneSet_iff V η).mpr hVη⟩
        have hsub : ∀ W ∈ ivlSplitCoord lb ub V η,
            ivlQueuePotential (ivlBranchOnList lb ub W rest) ≤ 4 ^ ((ivlOneSet V).card - 1) := by
          intro W hW
          have hcard := ivlSplitCoord_oneSet_card lb ub hVη W hW
          exact (ih W).trans_eq (by rw [show (ivlOneSet W).card = (ivlOneSet V).card - 1 by omega])
        have hflat := ivlQueuePotential_flatMap_le hsub
        have hlen := ivlSplitCoord_length_le lb ub V η
        have hle3 : (ivlSplitCoord lb ub V η).length * 4 ^ ((ivlOneSet V).card - 1) ≤
            3 * 4 ^ ((ivlOneSet V).card - 1) :=
          Nat.mul_le_mul_right _ hlen
        have hpow : 4 * 4 ^ ((ivlOneSet V).card - 1) = 4 ^ (ivlOneSet V).card := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          rw [hm, Nat.succ_sub_one, Nat.pow_succ, mul_comm]
        omega
      · exact ih V

private lemma ivlQueuePotential_branchOnList_lt [Fintype κ] [DecidableEq κ] (lb ub : κ → ℝ)
    {V : κ → IvlPiece} {coords : List κ} (hex : ∃ η ∈ coords, V η = .containsZero) :
    ivlQueuePotential (ivlBranchOnList lb ub V coords) < 4 ^ (ivlOneSet V).card := by
  induction coords generalizing V with
  | nil => rcases hex with ⟨_, hmem, _⟩; simp at hmem
  | cons η rest ih =>
      dsimp only [ivlBranchOnList]
      split_ifs with hVη
      · have hpos : 0 < (ivlOneSet V).card :=
          Finset.card_pos.mpr ⟨η, (mem_ivlOneSet_iff V η).mpr hVη⟩
        have hsub : ∀ W ∈ ivlSplitCoord lb ub V η,
            ivlQueuePotential (ivlBranchOnList lb ub W rest) ≤ 4 ^ ((ivlOneSet V).card - 1) := by
          intro W hW
          have hcard := ivlSplitCoord_oneSet_card lb ub hVη W hW
          exact (ivlQueuePotential_branchOnList_le lb ub W rest).trans_eq
            (by rw [show (ivlOneSet W).card = (ivlOneSet V).card - 1 by omega])
        have hflat := ivlQueuePotential_flatMap_le hsub
        have hlen := ivlSplitCoord_length_le lb ub V η
        have hle3 : (ivlSplitCoord lb ub V η).length * 4 ^ ((ivlOneSet V).card - 1) ≤
            3 * 4 ^ ((ivlOneSet V).card - 1) :=
          Nat.mul_le_mul_right _ hlen
        have h4pos : 0 < 4 ^ ((ivlOneSet V).card - 1) := Nat.pow_pos (by omega)
        have hpow : 4 * 4 ^ ((ivlOneSet V).card - 1) = 4 ^ (ivlOneSet V).card := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          rw [hm, Nat.succ_sub_one, Nat.pow_succ, mul_comm]
        omega
      · obtain ⟨η', hmem, hη'⟩ := hex
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact False.elim (hVη hη')
        · exact ih ⟨η', hrest, hη'⟩

end IntervalBranching

/-! ### Interval-Partition `IBB+` State Machine, Finite Termination, and Global Optimality -/

section IntervalIBBAlgorithm

variable {κ : Type*} [Fintype κ]

/-- State of the literal interval-partition Algorithm `IBB+`: queue of `IvlPiece` boxes,
incumbent `bestX`, and incumbent value `bestVal`. -/
@[ext]
structure IvlIBBState (κ : Type*) where
  /-- Active queue of unpruned interval-partition boxes. -/
  queue : List (κ → IvlPiece)
  /-- Best feasible point found so far. -/
  bestX : κ → ℝ
  /-- Objective value at `bestX`. -/
  bestVal : ℝ

/-- Initial `IvlIBBState` for an arbitrary feasible box `[lb, ub]` with feasible witness `y₀`. -/
noncomputable def ivlInitialState (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub y₀ : κ → ℝ) : IvlIBBState κ :=
  ⟨[ivlInitialBox lb ub], y₀, ccqoObj Q q c y₀⟩

/-- Update the incumbent of `st` when `x` strictly improves `st.bestVal`. -/
noncomputable def ivlUpdateBest (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (x : κ → ℝ) (st : IvlIBBState κ) : IvlIBBState κ :=
  if ccqoObj Q q c x < st.bestVal then { st with bestX := x, bestVal := ccqoObj Q q c x } else st

@[simp, grind =]
lemma ivlUpdateBest_queue (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ) (x : κ → ℝ)
    (st : IvlIBBState κ) : (ivlUpdateBest Q q c x st).queue = st.queue := by
  dsimp only [ivlUpdateBest]
  by_cases h : ccqoObj Q q c x < st.bestVal <;> simp only [h, ↓reduceIte]

private lemma ivlUpdateBest_bestVal_le (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (x : κ → ℝ) (st : IvlIBBState κ) :
    (ivlUpdateBest Q q c x st).bestVal ≤ st.bestVal := by
  dsimp only [ivlUpdateBest]; split_ifs with h <;> linarith

private lemma ivlUpdateBest_bestVal_le_obj (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (x : κ → ℝ) (st : IvlIBBState κ) :
    (ivlUpdateBest Q q c x st).bestVal ≤ ccqoObj Q q c x := by
  dsimp only [ivlUpdateBest]; split_ifs with h <;> linarith

private lemma ivlUpdateBest_preserves {Q : Matrix κ κ ℝ} {q : κ → ℝ} {c : ℝ}
    {lb ub : κ → ℝ} {k : ℕ} {x : κ → ℝ} {st : IvlIBBState κ}
    (hst : st.bestX ∈ ccqoFeasibleSet lb ub k ∧ st.bestVal = ccqoObj Q q c st.bestX)
    (hx : x ∈ ccqoFeasibleSet lb ub k) :
    (ivlUpdateBest Q q c x st).bestX ∈ ccqoFeasibleSet lb ub k ∧
      (ivlUpdateBest Q q c x st).bestVal = ccqoObj Q q c (ivlUpdateBest Q q c x st).bestX := by
  dsimp only [ivlUpdateBest]; split_ifs <;> [exact ⟨hx, rfl⟩; exact hst]

/-- Child-box processing for the literal interval-partition `IBB+`: applies `(D1)`, `(D3)`,
`(D2)/(D4)` fathoming with closure bounds $\mathrm{lb}\,f(V) = \min_{x \in \overline{V}} f(x)$,
optional feasible sampling (`sampleFeas`), and optional bound pruning. -/
noncomputable def ibbIvlProcessChild (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool)
    (V : κ → IvlPiece) (st : IvlIBBState κ) : IvlIBBState κ :=
  let _ := Classical.propDecidable
  if k < (ivlNonzeroSet V).card then st
  else if (ivlNonzeroSet V).card = k then
    ivlUpdateBest Q q c (boxArgMinTotal Q q c (ivlLb lb V) (ivlUb ub V) (ivlNonzeroSet V)) st
  else if (ivlActiveSet V).card ≤ k then
    ivlUpdateBest Q q c (boxArgMinTotal Q q c (ivlLb lb V) (ivlUb ub V) (ivlActiveSet V)) st
  else
    let xSamp := sampleFeas V
    let st1 := if xSamp ∈ ccqoFeasibleSet lb ub k then ivlUpdateBest Q q c xSamp st else st
    if boundPrune = true ∧
        st1.bestVal < subsetBoxMin Q q c (ivlLb lb V) (ivlUb ub V) (ivlActiveSet V) then
      st1
    else
      { st1 with queue := st1.queue ++ [V] }

private lemma foldl_ibbIvlProcessChild_queuePotential_le (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ) (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool)
    (children : List (κ → IvlPiece)) (st : IvlIBBState κ) :
    ivlQueuePotential (children.foldl
        (fun s W ↦ ibbIvlProcessChild Q q c lb ub k sampleFeas boundPrune W s) st).queue ≤
      ivlQueuePotential st.queue + ivlQueuePotential children := by
  induction children generalizing st with
  | nil => simp
  | cons W rest ih =>
      rw [List.foldl_cons, ivlQueuePotential_cons]
      have hstep : ivlQueuePotential
          (ibbIvlProcessChild Q q c lb ub k sampleFeas boundPrune W st).queue ≤
          ivlQueuePotential st.queue + 4 ^ (ivlOneSet W).card := by
        classical
        dsimp only [ibbIvlProcessChild]
        split_ifs
        · exact Nat.le_add_right _ _
        · rw [ivlUpdateBest_queue]; exact Nat.le_add_right _ _
        · rw [ivlUpdateBest_queue]; exact Nat.le_add_right _ _
        · rw [ivlUpdateBest_queue]; exact Nat.le_add_right _ _
        · simp [ivlQueuePotential_append, ivlUpdateBest_queue]
        · exact Nat.le_add_right _ _
        · simp [ivlQueuePotential_append]
      exact (ih _).trans (by omega)

/-- Single iteration of the literal interval-partition `IBB+` supporting arbitrary node selection,
single/multi-coordinate branching, 2/3-way 0-partitioning, and general feasible boxes `B`. -/
noncomputable def ibbIvlStep [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → IvlPiece) → ℕ) (chooseCoords : (κ → IvlPiece) → List κ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool)
    (st : IvlIBBState κ) : IvlIBBState κ :=
  match st.queue with
  | [] => st
  | _ :: _ =>
      let idx := chooseIdx st.queue % st.queue.length
      match st.queue.drop idx with
      | [] => st
      | V :: rest =>
          let st0 : IvlIBBState κ := { st with queue := st.queue.take idx ++ rest }
          if hne : (ivlOneSet V).Nonempty then
            let cs := ivlPickBranchCoords chooseCoords V hne
            (ivlBranchOnList lb ub V cs).foldl
              (fun s W ↦ ibbIvlProcessChild Q q c lb ub k sampleFeas boundPrune W s) st0
          else
            ibbIvlProcessChild Q q c lb ub k sampleFeas boundPrune V st0

private lemma ibbIvlStep_def [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → IvlPiece) → ℕ) (chooseCoords : (κ → IvlPiece) → List κ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool) (st : IvlIBBState κ) :
    ibbIvlStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st =
      match st.queue with
      | [] => st
      | _ :: _ =>
          let idx := chooseIdx st.queue % st.queue.length
          match st.queue.drop idx with
          | [] => st
          | V :: rest =>
              let st0 : IvlIBBState κ := { st with queue := st.queue.take idx ++ rest }
              if hne : (ivlOneSet V).Nonempty then
                let cs := ivlPickBranchCoords chooseCoords V hne
                (ivlBranchOnList lb ub V cs).foldl
                  (fun s W ↦ ibbIvlProcessChild Q q c lb ub k sampleFeas boundPrune W s) st0
              else
                ibbIvlProcessChild Q q c lb ub k sampleFeas boundPrune V st0 := rfl

omit [Fintype κ] in
private lemma ivl_queue_split_of_ne_nil (L : List (κ → IvlPiece)) (idx : ℕ) (hL : L ≠ []) :
    ∃ (V : κ → IvlPiece) (rest : List (κ → IvlPiece)),
      L.drop (idx % L.length) = V :: rest ∧
      L = L.take (idx % L.length) ++ V :: rest := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hL
  have hi : idx % L.length < L.length := Nat.mod_lt _ hlen
  have hdrop_ne : L.drop (idx % L.length) ≠ [] := by
    intro hnil; rw [List.drop_eq_nil_iff] at hnil; omega
  obtain ⟨V, rest, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
  refine ⟨V, rest, hdrop, ?_⟩
  calc L = L.take (idx % L.length) ++ L.drop (idx % L.length) := (List.take_append_drop _ _).symm
    _ = L.take (idx % L.length) ++ V :: rest := by rw [hdrop]

private lemma ibbIvlStep_eq_of_split [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → IvlPiece) → ℕ) (chooseCoords : (κ → IvlPiece) → List κ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool)
    {st : IvlIBBState κ} (hne : st.queue ≠ [])
    {V : κ → IvlPiece} {rest : List (κ → IvlPiece)}
    (hdrop : st.queue.drop (chooseIdx st.queue % st.queue.length) = V :: rest) :
    ibbIvlStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st =
      let st0 : IvlIBBState κ :=
        { st with queue := st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest }
      if hne1 : (ivlOneSet V).Nonempty then
        let cs := ivlPickBranchCoords chooseCoords V hne1
        (ivlBranchOnList lb ub V cs).foldl
          (fun s W ↦ ibbIvlProcessChild Q q c lb ub k sampleFeas boundPrune W s) st0
      else
        ibbIvlProcessChild Q q c lb ub k sampleFeas boundPrune V st0 := by
  rw [ibbIvlStep_def]
  obtain ⟨_, _, hq⟩ := List.exists_cons_of_ne_nil hne
  rw [hq]
  dsimp only
  rw [← hq, hdrop]

private lemma ivlQueuePotential_ibbIvlStep_lt [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ)
    (c : ℝ) (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → IvlPiece) → ℕ) (chooseCoords : (κ → IvlPiece) → List κ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool)
    {st : IvlIBBState κ} (hne : st.queue ≠ []) :
    ivlQueuePotential
        (ibbIvlStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st).queue <
      ivlQueuePotential st.queue := by
  obtain ⟨V, rest, hdrop, hsplit⟩ := ivl_queue_split_of_ne_nil st.queue (chooseIdx st.queue) hne
  have hpot : ivlQueuePotential st.queue =
      4 ^ (ivlOneSet V).card +
        ivlQueuePotential (st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest) := by
    conv_lhs => rw [hsplit]
    rw [ivlQueuePotential_append, ivlQueuePotential_cons, ivlQueuePotential_append]
    omega
  rw [ibbIvlStep_eq_of_split Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune hne hdrop]
  set st0 : IvlIBBState κ :=
    { st with queue := st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest }
  split_ifs with hne1
  · have hfold := foldl_ibbIvlProcessChild_queuePotential_le Q q c lb ub k sampleFeas boundPrune
      (ivlBranchOnList lb ub V (ivlPickBranchCoords chooseCoords V hne1)) st0
    have hlt := ivlQueuePotential_branchOnList_lt lb ub
      (ivlPickBranchCoords_exists_mem chooseCoords V hne1)
    change ivlQueuePotential ((ivlBranchOnList lb ub V
      (ivlPickBranchCoords chooseCoords V hne1)).foldl
      (fun s W ↦ ibbIvlProcessChild Q q c lb ub k sampleFeas boundPrune W s) st0).queue <
      ivlQueuePotential st.queue
    dsimp only [st0] at hfold ⊢
    omega
  · have hEmpty : ivlOneSet V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne1
    have hcardEq : (ivlNonzeroSet V).card = (ivlActiveSet V).card := by
      have hsum := ivlOneSet_card_add_ivlNonzeroSet_card_eq_ivlActiveSet_card V
      rwa [hEmpty, Finset.card_empty, zero_add] at hsum
    have hqeq :
        (ibbIvlProcessChild Q q c lb ub k sampleFeas boundPrune V st0).queue = st0.queue := by
      classical
      dsimp only [ibbIvlProcessChild]
      split_ifs <;> simp [ivlUpdateBest_queue] <;> omega
    have hpos : 0 < 4 ^ (ivlOneSet V).card := Nat.pow_pos (by omega)
    dsimp only
    rw [hqeq]
    dsimp only [st0]
    omega

private def IvlIBBInv (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ) (st : IvlIBBState κ) : Prop :=
  st.bestX ∈ ccqoFeasibleSet lb ub k ∧
    st.bestVal = ccqoObj Q q c st.bestX ∧
    (∀ V ∈ st.queue, IvlBoxCompat lb ub V) ∧
    ∀ x ∈ ccqoFeasibleSet lb ub k,
      st.bestVal ≤ ccqoObj Q q c x ∨ ∃ V ∈ st.queue, x ∈ ivlBoxSet lb ub V

private lemma ibbIvlInv_initialState (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    {lb ub y₀ : κ → ℝ} {k : ℕ} (hy₀ : y₀ ∈ ccqoFeasibleSet lb ub k) :
    IvlIBBInv Q q c lb ub k (ivlInitialState Q q c lb ub y₀) := by
  have hy₀' := (mem_ccqoFeasibleSet_iff lb ub k y₀).mp hy₀
  have hle : ∀ i, lb i ≤ ub i := fun i ↦
    ((mem_boxSet_iff lb ub y₀).mp hy₀'.1 i).1.trans ((mem_boxSet_iff lb ub y₀).mp hy₀'.1 i).2
  refine ⟨hy₀, rfl, ?_, fun x hx ↦ ?_⟩
  · intro V hV
    simp only [ivlInitialState, List.mem_singleton] at hV
    subst hV
    exact ivlBoxCompat_initialBox hle
  · refine Or.inr ⟨ivlInitialBox lb ub, by simp [ivlInitialState], ?_⟩
    rw [ivlBoxSet_initialBox]
    exact ((mem_ccqoFeasibleSet_iff lb ub k x).mp hx).1

private lemma ibbIvlProcessChild_preserves (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool)
    (V : κ → IvlPiece) (hcompat : IvlBoxCompat lb ub V) {st : IvlIBBState κ}
    (hst : st.bestX ∈ ccqoFeasibleSet lb ub k ∧ st.bestVal = ccqoObj Q q c st.bestX ∧
      ∀ U ∈ st.queue, IvlBoxCompat lb ub U) :
    let st' := ibbIvlProcessChild Q q c lb ub k sampleFeas boundPrune V st
    st'.bestX ∈ ccqoFeasibleSet lb ub k ∧
      st'.bestVal = ccqoObj Q q c st'.bestX ∧
      st'.bestVal ≤ st.bestVal ∧
      (∀ W ∈ st.queue, W ∈ st'.queue) ∧
      (∀ U ∈ st'.queue, IvlBoxCompat lb ub U) ∧
      (∀ x ∈ ccqoFeasibleSet lb ub k, x ∈ ivlBoxSet lb ub V →
        st'.bestVal ≤ ccqoObj Q q c x ∨ ∃ W ∈ st'.queue, x ∈ ivlBoxSet lb ub W) := by
  intro st'
  classical
  dsimp only [st', ibbIvlProcessChild]
  have hneN := nonempty_subBoxSet_ivlNonzeroSet_of_compat hcompat
  have hneA := nonempty_subBoxSet_ivlActiveSet_of_compat hcompat
  by_cases hD1 : k < (ivlNonzeroSet V).card
  · simp only [hD1, ↓reduceIte]
    exact ⟨hst.1, hst.2.1, le_rfl, fun _ hW ↦ hW, hst.2.2, fun x hx hV ↦
      False.elim (ivlBoxSet_infeasible_of_d1 hD1 x hV hx)⟩
  · simp only [hD1, ↓reduceIte]
    by_cases hD3 : (ivlNonzeroSet V).card = k
    · simp only [hD3, ↓reduceIte]
      have hfath := ivlBoxSet_d3_fathom_of_compat Q q c hcompat hD3
      have hf := ivlUpdateBest_preserves ⟨hst.1, hst.2.1⟩ hfath.1
      refine ⟨hf.1, hf.2, ivlUpdateBest_bestVal_le _ _ _ _ _,
        fun _ hW ↦ by simpa [ivlUpdateBest_queue] using hW,
        fun U hU ↦ hst.2.2 U (by simpa [ivlUpdateBest_queue] using hU), fun x hx hV ↦ Or.inl ?_⟩
      calc (ivlUpdateBest Q q c
            (boxArgMinTotal Q q c (ivlLb lb V) (ivlUb ub V) (ivlNonzeroSet V)) st).bestVal
          ≤ ccqoObj Q q c (boxArgMinTotal Q q c (ivlLb lb V) (ivlUb ub V) (ivlNonzeroSet V)) :=
            ivlUpdateBest_bestVal_le_obj _ _ _ _ _
        _ = subsetBoxMin Q q c (ivlLb lb V) (ivlUb ub V) (ivlNonzeroSet V) :=
            ccqoObj_boxArgMinTotal_eq_subsetBoxMin _ _ _ hneN
        _ ≤ ccqoObj Q q c x := hfath.2 x hV hx
    · simp only [hD3, ↓reduceIte]
      by_cases hD24 : (ivlActiveSet V).card ≤ k
      · simp only [hD24, ↓reduceIte]
        have hfath := ivlBoxSet_d24_fathom_of_compat Q q c hcompat hD24
        have hf := ivlUpdateBest_preserves ⟨hst.1, hst.2.1⟩ hfath.1
        refine ⟨hf.1, hf.2, ivlUpdateBest_bestVal_le _ _ _ _ _,
          fun _ hW ↦ by simpa [ivlUpdateBest_queue] using hW,
          fun U hU ↦ hst.2.2 U (by simpa [ivlUpdateBest_queue] using hU), fun x _ hV ↦ Or.inl ?_⟩
        calc (ivlUpdateBest Q q c
              (boxArgMinTotal Q q c (ivlLb lb V) (ivlUb ub V) (ivlActiveSet V)) st).bestVal
            ≤ ccqoObj Q q c (boxArgMinTotal Q q c (ivlLb lb V) (ivlUb ub V) (ivlActiveSet V)) :=
              ivlUpdateBest_bestVal_le_obj _ _ _ _ _
          _ = subsetBoxMin Q q c (ivlLb lb V) (ivlUb ub V) (ivlActiveSet V) :=
              ccqoObj_boxArgMinTotal_eq_subsetBoxMin _ _ _ hneA
          _ ≤ ccqoObj Q q c x := hfath.2 x hV
      · simp only [hD24, ↓reduceIte]
        set st1 : IvlIBBState κ := @ite (IvlIBBState κ) (sampleFeas V ∈ ccqoFeasibleSet lb ub k)
          (Classical.propDecidable _) (ivlUpdateBest Q q c (sampleFeas V) st) st
        have hst1 : st1.bestX ∈ ccqoFeasibleSet lb ub k ∧
            st1.bestVal = ccqoObj Q q c st1.bestX ∧
            st1.bestVal ≤ st.bestVal ∧
            st1.queue = st.queue := by
          by_cases hS : sampleFeas V ∈ ccqoFeasibleSet lb ub k
          · simp only [st1, hS, ↓reduceIte]
            have hf := ivlUpdateBest_preserves ⟨hst.1, hst.2.1⟩ hS
            exact ⟨hf.1, hf.2, ivlUpdateBest_bestVal_le _ _ _ _ _, ivlUpdateBest_queue _ _ _ _ _⟩
          · simp only [st1, hS, ↓reduceIte]
            exact ⟨hst.1, hst.2.1, le_rfl, trivial⟩
        change (@ite (IvlIBBState κ)
            (boundPrune = true ∧
              st1.bestVal < subsetBoxMin Q q c (ivlLb lb V) (ivlUb ub V) (ivlActiveSet V))
            (Classical.propDecidable _) st1 { st1 with queue := st1.queue ++ [V] }).bestX ∈
            ccqoFeasibleSet lb ub k ∧ _
        split_ifs with hBP
        · refine ⟨hst1.1, hst1.2.1, hst1.2.2.1, fun _ hW ↦ by rwa [hst1.2.2.2],
            fun U hU ↦ hst.2.2 U (by rwa [← hst1.2.2.2]), fun x _ hV ↦ Or.inl ?_⟩
          exact hBP.2.le.trans
            (subsetBoxMin_le_of_mem Q q c (ivlBoxSet_subset_subBoxSet_activeSet x hV))
        · refine ⟨hst1.1, hst1.2.1, hst1.2.2.1, fun W hW ↦ ?_, fun U hU ↦ ?_,
            fun x _ hV ↦ Or.inr ⟨V, by simp, hV⟩⟩
          · exact List.mem_append_left [V] (by rwa [hst1.2.2.2])
          · simp only [List.mem_append, List.mem_singleton, hst1.2.2.2] at hU
            rcases hU with hU | rfl <;> [exact hst.2.2 U hU; exact hcompat]

private lemma foldl_ibbIvlProcessChild_preserves (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ) (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool)
    (children : List (κ → IvlPiece)) (hcompat : ∀ W ∈ children, IvlBoxCompat lb ub W)
    {st : IvlIBBState κ}
    (hst : st.bestX ∈ ccqoFeasibleSet lb ub k ∧ st.bestVal = ccqoObj Q q c st.bestX ∧
      ∀ U ∈ st.queue, IvlBoxCompat lb ub U) :
    let st' := children.foldl
      (fun s W ↦ ibbIvlProcessChild Q q c lb ub k sampleFeas boundPrune W s) st
    st'.bestX ∈ ccqoFeasibleSet lb ub k ∧
      st'.bestVal = ccqoObj Q q c st'.bestX ∧
      st'.bestVal ≤ st.bestVal ∧
      (∀ W ∈ st.queue, W ∈ st'.queue) ∧
      (∀ U ∈ st'.queue, IvlBoxCompat lb ub U) ∧
      (∀ W ∈ children, ∀ x ∈ ccqoFeasibleSet lb ub k, x ∈ ivlBoxSet lb ub W →
        st'.bestVal ≤ ccqoObj Q q c x ∨ ∃ U ∈ st'.queue, x ∈ ivlBoxSet lb ub U) := by
  induction children generalizing st with
  | nil =>
      refine ⟨hst.1, hst.2.1, le_rfl, fun _ hW ↦ hW, hst.2.2, fun _ hW ↦ ?_⟩
      simp at hW
  | cons W rest ih =>
      rw [List.foldl_cons]
      have hWcompat := hcompat W (by simp)
      have hp := ibbIvlProcessChild_preserves Q q c lb ub k sampleFeas boundPrune W hWcompat hst
      have ih' := ih (fun U hU ↦ hcompat U (by simp [hU])) ⟨hp.1, hp.2.1, hp.2.2.2.2.1⟩
      refine ⟨ih'.1, ih'.2.1, ih'.2.2.1.trans hp.2.2.1, fun U hU ↦ ih'.2.2.2.1 U (hp.2.2.2.1 U hU),
        ih'.2.2.2.2.1, fun U hU x hx hxU ↦ ?_⟩
      rcases List.mem_cons.mp hU with rfl | hrest
      · rcases hp.2.2.2.2.2 x hx hxU with hle | ⟨U', hU', hxU'⟩
        · exact Or.inl (ih'.2.2.1.trans hle)
        · exact Or.inr ⟨U', ih'.2.2.2.1 U' hU', hxU'⟩
      · exact ih'.2.2.2.2.2 U hrest x hx hxU

private lemma ibbIvlStep_preserves [DecidableEq κ] (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → IvlPiece) → ℕ) (chooseCoords : (κ → IvlPiece) → List κ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool)
    {st : IvlIBBState κ} (hinv : IvlIBBInv Q q c lb ub k st) :
    IvlIBBInv Q q c lb ub k
      (ibbIvlStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st) := by
  by_cases hne : st.queue = []
  · rw [ibbIvlStep_def]; simp only [hne]; exact hinv
  · obtain ⟨V, rest, hdrop, hsplit⟩ := ivl_queue_split_of_ne_nil st.queue (chooseIdx st.queue) hne
    have hmem_split : ∀ W ∈ st.queue,
        W = V ∨ W ∈ st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest := by
      intro W hW
      rw [hsplit, List.mem_append, List.mem_cons] at hW
      rcases hW with hW1 | rfl | hW2
      · exact Or.inr (List.mem_append_left _ hW1)
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ hW2)
    have hVmem : V ∈ st.queue := by rw [hsplit]; exact List.mem_append_right _ (by simp)
    have hVcompat : IvlBoxCompat lb ub V := hinv.2.2.1 V hVmem
    have hrestCompat : ∀ U ∈ st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest,
        IvlBoxCompat lb ub U := by
      intro U hU
      apply hinv.2.2.1 U
      rw [hsplit]
      rw [List.mem_append] at hU ⊢
      rcases hU with hU | hU
      · exact Or.inl hU
      · exact Or.inr (List.mem_cons_of_mem V hU)
    rw [ibbIvlStep_eq_of_split Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune hne hdrop]
    set st0 : IvlIBBState κ :=
      { st with queue := st.queue.take (chooseIdx st.queue % st.queue.length) ++ rest }
    have hst0 : st0.bestX ∈ ccqoFeasibleSet lb ub k ∧
        st0.bestVal = ccqoObj Q q c st0.bestX ∧
        ∀ U ∈ st0.queue, IvlBoxCompat lb ub U :=
      ⟨hinv.1, hinv.2.1, hrestCompat⟩
    by_cases hne1 : (ivlOneSet V).Nonempty
    · simp only [hne1, ↓reduceDIte]
      set cs := ivlPickBranchCoords chooseCoords V hne1
      have hchildrenCompat : ∀ W ∈ ivlBranchOnList lb ub V cs, IvlBoxCompat lb ub W :=
        ivlBoxCompat_branchOnList hVcompat cs
      have hfold := foldl_ibbIvlProcessChild_preserves Q q c lb ub k sampleFeas boundPrune
        (ivlBranchOnList lb ub V cs) hchildrenCompat hst0
      refine ⟨hfold.1, hfold.2.1, hfold.2.2.2.2.1, fun x hx ↦ ?_⟩
      rcases hinv.2.2.2 x hx with hle | ⟨W, hW, hxW⟩
      · exact Or.inl (hfold.2.2.1.trans hle)
      · rcases hmem_split W hW with rfl | hWrest
        · rw [mem_ivlBoxSet_branchOnList_iff hVcompat cs x] at hxW
          obtain ⟨W', hW', hxW'⟩ := hxW
          exact hfold.2.2.2.2.2 W' hW' x hx hxW'
        · exact Or.inr ⟨W, hfold.2.2.2.1 W hWrest, hxW⟩
    · simp only [hne1, ↓reduceDIte]
      have hp1 := ibbIvlProcessChild_preserves Q q c lb ub k sampleFeas boundPrune V hVcompat hst0
      refine ⟨hp1.1, hp1.2.1, hp1.2.2.2.2.1, fun x hx ↦ ?_⟩
      rcases hinv.2.2.2 x hx with hle | ⟨W, hW, hxW⟩
      · exact Or.inl (hp1.2.2.1.trans hle)
      · rcases hmem_split W hW with rfl | hWrest
        · exact hp1.2.2.2.2.2 x hx hxW
        · exact Or.inr ⟨W, hp1.2.2.2.1 W hWrest, hxW⟩

variable [DecidableEq κ]

/-- Total recursive execution of the literal interval-partition Algorithm `IBB+` until the queue
is empty. -/
noncomputable def ibbIvlRun (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → IvlPiece) → ℕ) (chooseCoords : (κ → IvlPiece) → List κ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool)
    (st : IvlIBBState κ) : IvlIBBState κ :=
  if st.queue = [] then st
  else ibbIvlRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (ibbIvlStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st)
termination_by ivlQueuePotential st.queue
decreasing_by
  exact ivlQueuePotential_ibbIvlStep_lt Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (by assumption)

/-- Iteration count taken by `ibbIvlRun` from `st`. -/
noncomputable def ibbIvlIterCount (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → IvlPiece) → ℕ) (chooseCoords : (κ → IvlPiece) → List κ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool)
    (st : IvlIBBState κ) : ℕ :=
  if st.queue = [] then 0
  else 1 + ibbIvlIterCount Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (ibbIvlStep Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st)
termination_by ivlQueuePotential st.queue
decreasing_by
  exact ivlQueuePotential_ibbIvlStep_lt Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (by assumption)

private lemma ibbIvlIterCount_le_ivlQueuePotential (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → IvlPiece) → ℕ) (chooseCoords : (κ → IvlPiece) → List κ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool)
    (st : IvlIBBState κ) :
    ibbIvlIterCount Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st ≤
      ivlQueuePotential st.queue := by
  fun_induction ibbIvlIterCount Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st with
  | case1 st _ => simp
  | case2 st h ih =>
      have hlt := ivlQueuePotential_ibbIvlStep_lt Q q c lb ub k chooseIdx chooseCoords sampleFeas
        boundPrune h
      omega

/-- Starting from `ivlInitialState Q q c lb ub y₀`, the interval-partition Algorithm `IBB+`
terminates in at most `4 ^ Fintype.card κ` iterations (supporting 2-way and 3-way 0-splitting and
multi-coordinate branching). -/
theorem ibbIvlRun_steps_le (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub y₀ : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → IvlPiece) → ℕ) (chooseCoords : (κ → IvlPiece) → List κ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool) :
    ibbIvlIterCount Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
      (ivlInitialState Q q c lb ub y₀) ≤ 4 ^ Fintype.card κ := by
  refine (ibbIvlIterCount_le_ivlQueuePotential Q q c lb ub k chooseIdx chooseCoords sampleFeas
    boundPrune (ivlInitialState Q q c lb ub y₀)).trans ?_
  simp only [ivlInitialState, ivlQueuePotential_cons, ivlQueuePotential_nil, add_zero]
  exact Nat.pow_le_pow_right (by omega)
    ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

private lemma ibbIvlRun_queue_eq_nil (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → IvlPiece) → ℕ) (chooseCoords : (κ → IvlPiece) → List κ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool)
    (st : IvlIBBState κ) :
    (ibbIvlRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st).queue = [] := by
  fun_induction ibbIvlRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st with
  | case1 st h => exact h
  | case2 st _ ih => exact ih

private lemma ibbIvlRun_inv (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ)
    (chooseIdx : List (κ → IvlPiece) → ℕ) (chooseCoords : (κ → IvlPiece) → List κ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool)
    (st : IvlIBBState κ) (hinv : IvlIBBInv Q q c lb ub k st) :
    IvlIBBInv Q q c lb ub k
      (ibbIvlRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st) := by
  fun_induction ibbIvlRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune st with
  | case1 st _ => exact hinv
  | case2 st _ ih =>
      exact ih
        (ibbIvlStep_preserves Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune hinv)

/-- Theorem 3.1 for literal interval-partition `IBB+`: on any feasible box `B = [lb, ub]` (without
requiring `0 ∈ B`), with any node selection, single- or multi-coordinate 2/3-way 0-splitting,
feasible sampling, and bound pruning, `ibbIvlRun` returns a global minimizer in
`IsCCQOMin Q q c lb ub k`. -/
theorem ibbIvlRun_isCCQOMin (Q : Matrix κ κ ℝ) (q : κ → ℝ) (c : ℝ)
    (lb ub : κ → ℝ) (k : ℕ) (hne : (ccqoFeasibleSet lb ub k).Nonempty)
    (chooseIdx : List (κ → IvlPiece) → ℕ) (chooseCoords : (κ → IvlPiece) → List κ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool) :
    IsCCQOMin Q q c lb ub k
      (ibbIvlRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
        (ivlInitialState Q q c lb ub (Classical.choose hne))).bestX := by
  have hinv := ibbIvlRun_inv Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (ivlInitialState Q q c lb ub (Classical.choose hne))
    (ibbIvlInv_initialState Q q c (Classical.choose_spec hne))
  have hnil := ibbIvlRun_queue_eq_nil Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
    (ivlInitialState Q q c lb ub (Classical.choose hne))
  refine (isCCQOMin_def _ _ _ _ _ _ _).mpr ⟨hinv.1, fun x hx ↦ ?_⟩
  rcases hinv.2.2.2 x hx with hle | ⟨V, hV, _⟩
  · rwa [← hinv.2.1]
  · rw [hnil] at hV; cases hV

/-- When `Q` is positive semidefinite, `ccqoObj Q q c` is convex on `κ → ℝ` and `ibbIvlRun`
returns a global minimizer in `IsCCQOMin Q q c lb ub k`. -/
theorem ibbIvlRun_isCCQOMin_posSemidef {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef)
    (q : κ → ℝ) (c : ℝ) (lb ub : κ → ℝ) (k : ℕ) (hne : (ccqoFeasibleSet lb ub k).Nonempty)
    (chooseIdx : List (κ → IvlPiece) → ℕ) (chooseCoords : (κ → IvlPiece) → List κ)
    (sampleFeas : (κ → IvlPiece) → κ → ℝ) (boundPrune : Bool) :
    (∀ x y : κ → ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ccqoObj Q q c (a • x + b • y) ≤ a * ccqoObj Q q c x + b * ccqoObj Q q c y) ∧
    IsCCQOMin Q q c lb ub k
      (ibbIvlRun Q q c lb ub k chooseIdx chooseCoords sampleFeas boundPrune
        (ivlInitialState Q q c lb ub (Classical.choose hne))).bestX :=
  ⟨(ibbRun_isCCQOMin_posSemidef hQ q c lb ub k hne (fun _ ↦ 0) (fun _ ↦ [])
      (fun _ ↦ 0) false).1,
    ibbIvlRun_isCCQOMin Q q c lb ub k hne chooseIdx chooseCoords sampleFeas boundPrune⟩

end IntervalIBBAlgorithm

end Papers.arxiv_2504_04043
