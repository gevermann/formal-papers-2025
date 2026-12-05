module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Diego Laborda, Miguel
   Martínez-Antón, "On the Strength of Linear Relaxations in Ordered Optimization",
   arXiv:2510.09166 (v1), https://arxiv.org/abs/2510.09166. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09166.OrderedMedian
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mixed-Integer Linear Formulations and Relaxations for the Discrete `p`-DOMP

This module formalizes under standard Lean axioms the mixed-integer linear programming (MILP)
formulations, closest-assignment inequalities, and linear programming (LP) relaxation equivalences
for the discrete `p`-ordered median problem (`p`-DOMP) from Section 3 of V. Blanco, D. Laborda,
and M. Martínez-Antón, *On the Strength of Linear Relaxations in Ordered Optimization*
(`arXiv:2510.09166v1`):

## Main declarations

- **Location–allocation variables and natural 3-index MILP** (Boland et al. 2006):
  `IsBinaryVec`, `IsUnitIntervalVec`, `openCenterSet`, `IsLocAllocConstraints`, `assignedCost`,
  `IsNaturalDompFeasible`, `naturalDompObj`, `IsNaturalDompOptimal`, and exact equivalence with
  `p`-DOMP (`exists_isNaturalDompFeasible_of_card_eq`,
  `orderedMedian_openCenterSet_le_naturalDompObj`,
  `isDompOptimal_openCenterSet_of_isNaturalDompOptimal`,
  `exists_isNaturalDompOptimal_of_isDompOptimal`).
- **Blanco–El-Haj Ben-Ali–Puerto (BEP) MILP and LP relaxation**:
  `IsBepConstraints`, `IsBepIpFeasible`, `IsBepLpFeasible`, `bepObj`, `IsBepIpOptimal`,
  `IsBepLpOptimal`, explicit closed-form inner minimizers `bepDualU` and `bepDualV` achieving
  `orderedMedianVec` with sorting-permutation complementary slackness
  (`bepDualU_add_bepDualV_eq_of_isSortingPerm`, `bepObj_bepDual_eq_orderedMedianVec`,
  `exists_bep_uv_compSlack_of_antitone`), and equivalence of BEP MILP with `p`-DOMP
  (`exists_isBepIpOptimal_of_isDompOptimal`, `isDompOptimal_openCenterSet_of_isBepIpOptimal`).
- **Espejo–Marín–Rodríguez-Chía closest-assignment constraints**:
  `closerFinset` (`\Theta_{ij}`), `closestCap` (`P_{ij}`), `closestCoeff` (`Q_{ijj'}`),
  `IsClosestAssignment`, `IsEspejoClosestValid`, validity on closest binary assignments
  (`isEspejoClosestValid_of_isClosestAssignment`), and converse enforcement of closest-center
  allocation (`isClosestAssignment_of_isEspejoClosestValid`), ensuring exactness of BEP MILP with
  closest-assignment constraints even for general signed non-increasing weights.
- **Ogryczak–Tamir (`k`-sum) MILP and BEP–OT LP relaxation equivalence** (Marín–Ponce–Puerto 2020):
  `otObj`, `IsOtConstraints`, `IsOtIpFeasible`, `IsOtLpFeasible`, `IsOtIpOptimal`,
  `IsOtLpOptimal`, explicit projections `(y, z, u, v) ↔ (y, z, t, q)` preserving `(y, z)` and
  optimal values (`exists_isOtLpFeasible_le_bepObj`, `exists_isBepLpFeasible_le_otObj`,
  `exists_isBepLpOptimal_iff_exists_isOtLpOptimal`,
  `exists_isBepIpOptimal_iff_exists_isOtIpOptimal`), plus the Euclidean witness
  `unbounded_ot_without_q_nonneg` demonstrating necessity of `0 ≤ q i s` in the OT model.

## Source correspondence and formalization notes

- `IsNaturalDompFeasible` and `naturalDompObj` correspond to the 3-index binary formulation in
  `contents.tex` lines 82–112.
- `IsBepIpFeasible`, `IsBepLpFeasible`, and the BEP equivalence theorems correspond to the BEP
  formulation (`eq:milp-bep`, `lemma:bep`) in `contents.tex` lines 152–170 and `eq:lp-bep` in
  lines 215–225.
- `IsEspejoClosestValid` and its bidirectional characterization correspond to the closest-assignment
  remark (`closest`) in `contents.tex` lines 171–180.
- In `eq:milp-ot` (`contents.tex` lines 186–196), line 191 prints the bound-index slip
  `\sum_{i=1}^m d_{ij} z_{ij}` for `\sum_{j=1}^m d_{ij} z_{ij}` and line 193 prints `q_{is} \in \R`
  in place of Ogryczak–Tamir's standard nonnegativity `q_{is} \ge 0`. `IsOtConstraints` includes
  `∀ i s, 0 ≤ q i s` (under which BEP–OT LP equivalence holds identically), while
  `unbounded_ot_without_q_nonneg` exhibits a 2-point Euclidean `1`-center instance where omitting
  `0 ≤ q i s` makes the OT objective unbounded below against a nonnegative BEP LP optimum.
-/

@[expose] public section

namespace Papers.arxiv_2510_09166

/-! ### Binary vectors, location–allocation constraints, and the natural 3-index MILP -/

section NaturalFormulation

/-- Predicate stating that a vector `y : Fin n → ℝ` takes binary values in `{0, 1}`. -/
def IsBinaryVec {n : ℕ} (y : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, y j = 0 ∨ y j = 1

lemma isBinaryVec_def {n : ℕ} (y : Fin n → ℝ) :
    IsBinaryVec y ↔ ∀ j : Fin n, y j = 0 ∨ y j = 1 := Iff.rfl

@[simp, grind =]
lemma isBinaryVec_iff {n : ℕ} (y : Fin n → ℝ) :
    IsBinaryVec y ↔ ∀ j : Fin n, y j = 0 ∨ y j = 1 := Iff.rfl

/-- Predicate stating that a matrix `z : Matrix (Fin m) (Fin n) ℝ` takes binary values in
`{0, 1}`. -/
def IsBinaryMat {m n : ℕ} (z : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, z i j = 0 ∨ z i j = 1

lemma isBinaryMat_def {m n : ℕ} (z : Matrix (Fin m) (Fin n) ℝ) :
    IsBinaryMat z ↔ ∀ i : Fin m, ∀ j : Fin n, z i j = 0 ∨ z i j = 1 := Iff.rfl

@[simp, grind =]
lemma isBinaryMat_iff {m n : ℕ} (z : Matrix (Fin m) (Fin n) ℝ) :
    IsBinaryMat z ↔ ∀ i : Fin m, ∀ j : Fin n, z i j = 0 ∨ z i j = 1 := Iff.rfl

/-- Predicate stating that a vector `y : Fin n → ℝ` lies in the unit hypercube `[0, 1]^n`. -/
def IsUnitIntervalVec {n : ℕ} (y : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, 0 ≤ y j ∧ y j ≤ 1

lemma isUnitIntervalVec_def {n : ℕ} (y : Fin n → ℝ) :
    IsUnitIntervalVec y ↔ ∀ j : Fin n, 0 ≤ y j ∧ y j ≤ 1 := Iff.rfl

@[simp, grind =]
lemma isUnitIntervalVec_iff {n : ℕ} (y : Fin n → ℝ) :
    IsUnitIntervalVec y ↔ ∀ j : Fin n, 0 ≤ y j ∧ y j ≤ 1 := Iff.rfl

/-- Predicate stating that a matrix `z : Matrix (Fin m) (Fin n) ℝ` has entries in `[0, 1]`. -/
def IsUnitIntervalMat {m n : ℕ} (z : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, 0 ≤ z i j ∧ z i j ≤ 1

lemma isUnitIntervalMat_def {m n : ℕ} (z : Matrix (Fin m) (Fin n) ℝ) :
    IsUnitIntervalMat z ↔ ∀ i : Fin m, ∀ j : Fin n, 0 ≤ z i j ∧ z i j ≤ 1 := Iff.rfl

@[simp, grind =]
lemma isUnitIntervalMat_iff {m n : ℕ} (z : Matrix (Fin m) (Fin n) ℝ) :
    IsUnitIntervalMat z ↔ ∀ i : Fin m, ∀ j : Fin n, 0 ≤ z i j ∧ z i j ≤ 1 := Iff.rfl

lemma IsBinaryVec.isUnitIntervalVec {n : ℕ} {y : Fin n → ℝ} (hy : IsBinaryVec y) :
    IsUnitIntervalVec y := fun j ↦ by
  rcases hy j with h | h <;> simp [h]

lemma IsBinaryMat.isUnitIntervalMat {m n : ℕ} {z : Matrix (Fin m) (Fin n) ℝ}
    (hz : IsBinaryMat z) : IsUnitIntervalMat z := fun i j ↦ by
  rcases hz i j with h | h <;> simp [h]

/-- Finite set `{j : Fin m | y j = 1}` of open centers selected by a center vector `y`. -/
noncomputable def openCenterSet {m : ℕ} (y : Fin m → ℝ) : Finset (Fin m) :=
  let _ := Classical.decPred fun j : Fin m ↦ y j = 1
  Finset.univ.filter fun j : Fin m ↦ y j = 1

lemma openCenterSet_def {m : ℕ} (y : Fin m → ℝ) :
    openCenterSet y =
      @Finset.filter (Fin m) (fun j ↦ y j = 1) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_openCenterSet_iff {m : ℕ} (y : Fin m → ℝ) (j : Fin m) :
    j ∈ openCenterSet y ↔ y j = 1 := by
  simp [openCenterSet_def]

lemma card_openCenterSet_of_isBinaryVec {m p : ℕ} {y : Fin m → ℝ}
    (hy : IsBinaryVec y) (hsum : ∑ j : Fin m, y j = (p : ℝ)) :
    (openCenterSet y).card = p := by
  have hrew : ∑ j : Fin m, y j = ((openCenterSet y).card : ℝ) := by
    have hite : ∀ j : Fin m, y j = if j ∈ openCenterSet y then (1 : ℝ) else 0 := fun j ↦ by
      rcases hy j with h | h <;> simp [mem_openCenterSet_iff, h]
    simp_rw [hite]; rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun j ↦ j ∈ openCenterSet y) = openCenterSet y := by
      ext j; simp
    rw [hfilt]; simp
  exact_mod_cast hrew.symm.trans hsum

/-- Standard `p`-facility location–allocation constraints: each point `i` is fully assigned
(`∑ j, z i j = 1`), only open centers receive assignments (`z i j ≤ y j`), and total open center
weight equals `p` (`∑ j, y j = p`). -/
def IsLocAllocConstraints {m : ℕ} (p : ℕ) (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) :
    Prop :=
  (∀ i : Fin m, ∑ j : Fin m, z i j = 1) ∧
    (∀ i j : Fin m, z i j ≤ y j) ∧ (∑ j : Fin m, y j = (p : ℝ))

lemma isLocAllocConstraints_def {m : ℕ} (p : ℕ) (y : Fin m → ℝ)
    (z : Matrix (Fin m) (Fin m) ℝ) :
    IsLocAllocConstraints p y z ↔ (∀ i, ∑ j, z i j = 1) ∧
      (∀ i j, z i j ≤ y j) ∧ (∑ j, y j = (p : ℝ)) := Iff.rfl

@[simp, grind =]
lemma isLocAllocConstraints_iff {m : ℕ} (p : ℕ) (y : Fin m → ℝ)
    (z : Matrix (Fin m) (Fin m) ℝ) :
    IsLocAllocConstraints p y z ↔ (∀ i, ∑ j, z i j = 1) ∧
      (∀ i j, z i j ≤ y j) ∧ (∑ j, y j = (p : ℝ)) := Iff.rfl

/-- Assigned distance `\sum_j z_{ij} d_{ij}` of point `i` under assignment matrix `z`. -/
def assignedCost {m : ℕ} (d z : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin m, z i j * d i j

lemma assignedCost_def {m : ℕ} (d z : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    assignedCost d z i = ∑ j : Fin m, z i j * d i j := rfl

@[simp, grind =]
lemma assignedCost_apply {m : ℕ} (d z : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    assignedCost d z i = ∑ j : Fin m, z i j * d i j := rfl

lemma assignedCost_nonneg {m : ℕ} {d z : Matrix (Fin m) (Fin m) ℝ}
    (hd : ∀ i j : Fin m, 0 ≤ d i j) (hz : ∀ i j : Fin m, 0 ≤ z i j) (i : Fin m) :
    0 ≤ assignedCost d z i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hz i j) (hd i j)

private lemma exists_unique_one_of_isBinaryVec_sum_eq_one {n : ℕ} {v : Fin n → ℝ}
    (hv : IsBinaryVec v) (hsum : ∑ j : Fin n, v j = 1) :
    ∃ j₀ : Fin n, v j₀ = 1 ∧ ∀ j : Fin n, j ≠ j₀ → v j = 0 := by
  have hnot_all_zero : ¬ ∀ j : Fin n, v j = 0 := fun hall ↦ by
    have h0 : ∑ j : Fin n, v j = 0 := by simp [hall]
    linarith
  push Not at hnot_all_zero
  obtain ⟨j₀, hj₀_ne⟩ := hnot_all_zero
  have hj₀ : v j₀ = 1 := (hv j₀).resolve_left hj₀_ne
  refine ⟨j₀, hj₀, fun j hj ↦ (hv j).resolve_right fun h1 ↦ ?_⟩
  have hge : (2 : ℝ) ≤ ∑ k : Fin n, v k := by
    calc
      (2 : ℝ) = ∑ k ∈ ({j₀, j} : Finset (Fin n)), v k := by
        rw [Finset.sum_pair hj.symm, hj₀, h1]; norm_num
      _ ≤ ∑ k : Fin n, v k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ ↦ (hv.isUnitIntervalVec k).1
  linarith

/-- Under binary location–allocation constraints, each point `i` is assigned to a unique open
center `j₀ ∈ openCenterSet y`. -/
theorem exists_unique_assigned_center {m p : ℕ} {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ}
    (hy : IsBinaryVec y) (hz : IsBinaryMat z) (hloc : IsLocAllocConstraints p y z) (i : Fin m) :
    ∃ j₀ ∈ openCenterSet y, z i j₀ = 1 ∧ ∀ j : Fin m, j ≠ j₀ → z i j = 0 := by
  obtain ⟨j₀, hj₀1, hj₀0⟩ :=
    exists_unique_one_of_isBinaryVec_sum_eq_one (fun j ↦ hz i j) (hloc.1 i)
  have hy1 : y j₀ = 1 := (hy j₀).resolve_left fun hy0 ↦ by linarith [hloc.2.1 i j₀]
  exact ⟨j₀, (mem_openCenterSet_iff y j₀).2 hy1, hj₀1, hj₀0⟩

lemma closestDist_le_assignedCost_of_binary {m p : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ}
    (hy : IsBinaryVec y) (hz : IsBinaryMat z) (hloc : IsLocAllocConstraints p y z)
    (hQ : (openCenterSet y).Nonempty) (i : Fin m) :
    closestDist d (openCenterSet y) hQ i ≤ assignedCost d z i := by
  obtain ⟨j₀, hj₀Q, hj₀1, hj₀0⟩ := exists_unique_assigned_center hy hz hloc i
  have hass : assignedCost d z i = d i j₀ := by
    rw [assignedCost_def, Finset.sum_eq_single j₀]
    · simp [hj₀1]
    · intro j _ hj; simp [hj₀0 j hj]
    · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
  exact hass ▸ closestDist_le d hQ i hj₀Q

/-- Canonical binary center indicator vector `y j = if j ∈ Q then 1 else 0` for `Q ⊆ Fin m`. -/
noncomputable def centerIndicator {m : ℕ} (Q : Finset (Fin m)) : Fin m → ℝ :=
  fun j ↦ if j ∈ Q then 1 else 0

lemma centerIndicator_def {m : ℕ} (Q : Finset (Fin m)) :
    centerIndicator Q = fun j : Fin m ↦ if j ∈ Q then (1 : ℝ) else 0 := rfl

@[simp, grind =]
lemma centerIndicator_apply {m : ℕ} (Q : Finset (Fin m)) (j : Fin m) :
    centerIndicator Q j = if j ∈ Q then 1 else 0 := rfl

lemma isBinaryVec_centerIndicator {m : ℕ} (Q : Finset (Fin m)) :
    IsBinaryVec (centerIndicator Q) := fun j ↦ by by_cases hj : j ∈ Q <;> simp [hj]

@[simp]
lemma openCenterSet_centerIndicator {m : ℕ} (Q : Finset (Fin m)) :
    openCenterSet (centerIndicator Q) = Q := by ext j; by_cases hj : j ∈ Q <;> simp [hj]

lemma sum_centerIndicator {m : ℕ} (Q : Finset (Fin m)) :
    ∑ j : Fin m, centerIndicator Q j = (Q.card : ℝ) := by
  simp_rw [centerIndicator_apply]; rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun j : Fin m ↦ j ∈ Q) = Q := by ext j; simp
  rw [hfilt]; simp

/-- Feasibility predicate for Boland et al.'s natural 3-index binary MILP formulation of
`p`-DOMP. -/
def IsNaturalDompFeasible {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (x : Fin m → Fin m → Fin m → ℝ) : Prop :=
  (∀ i : Fin m, ∑ j : Fin m, ∑ r : Fin m, x i j r = 1) ∧
    (∀ r : Fin m, ∑ i : Fin m, ∑ j : Fin m, x i j r = 1) ∧
    (∀ i j : Fin m, ∑ r : Fin m, x i j r ≤ y j) ∧
    (∑ j : Fin m, y j = (p : ℝ)) ∧
    (∀ r : Fin m, (h : (r : ℕ) + 1 < m) →
      ∑ i : Fin m, ∑ j : Fin m, d i j * x i j ⟨(r : ℕ) + 1, h⟩ ≤
        ∑ i : Fin m, ∑ j : Fin m, d i j * x i j r) ∧
    IsBinaryVec y ∧
    (∀ i j r : Fin m, x i j r = 0 ∨ x i j r = 1)

lemma isNaturalDompFeasible_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (x : Fin m → Fin m → Fin m → ℝ) :
    IsNaturalDompFeasible d p y x ↔
      (∀ i, ∑ j, ∑ r, x i j r = 1) ∧ (∀ r, ∑ i, ∑ j, x i j r = 1) ∧
        (∀ i j, ∑ r, x i j r ≤ y j) ∧ (∑ j, y j = (p : ℝ)) ∧
        (∀ r : Fin m, (h : (r : ℕ) + 1 < m) →
          ∑ i, ∑ j, d i j * x i j ⟨(r : ℕ) + 1, h⟩ ≤ ∑ i, ∑ j, d i j * x i j r) ∧
        IsBinaryVec y ∧ (∀ i j r, x i j r = 0 ∨ x i j r = 1) := Iff.rfl

@[simp, grind =]
lemma isNaturalDompFeasible_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (x : Fin m → Fin m → Fin m → ℝ) :
    IsNaturalDompFeasible d p y x ↔
      (∀ i, ∑ j, ∑ r, x i j r = 1) ∧ (∀ r, ∑ i, ∑ j, x i j r = 1) ∧
        (∀ i j, ∑ r, x i j r ≤ y j) ∧ (∑ j, y j = (p : ℝ)) ∧
        (∀ r : Fin m, (h : (r : ℕ) + 1 < m) →
          ∑ i, ∑ j, d i j * x i j ⟨(r : ℕ) + 1, h⟩ ≤ ∑ i, ∑ j, d i j * x i j r) ∧
        IsBinaryVec y ∧ (∀ i j r, x i j r = 0 ∨ x i j r = 1) := Iff.rfl

/-- Objective `\sum_r \lambda_r \sum_i \sum_j d_{ij} x_{ijr}` of the natural 3-index MILP
formulation. -/
def naturalDompObj {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (x : Fin m → Fin m → Fin m → ℝ) : ℝ :=
  ∑ r : Fin m, lam r * ∑ i : Fin m, ∑ j : Fin m, d i j * x i j r

lemma naturalDompObj_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (x : Fin m → Fin m → Fin m → ℝ) :
    naturalDompObj d lam x = ∑ r, lam r * ∑ i, ∑ j, d i j * x i j r := rfl

@[simp, grind =]
lemma naturalDompObj_apply {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (x : Fin m → Fin m → Fin m → ℝ) :
    naturalDompObj d lam x = ∑ r, lam r * ∑ i, ∑ j, d i j * x i j r := rfl

/-- Optimality predicate for the natural 3-index binary MILP formulation of `p`-DOMP. -/
def IsNaturalDompOptimal {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (x : Fin m → Fin m → Fin m → ℝ) : Prop :=
  IsNaturalDompFeasible d p y x ∧
    ∀ y' x', IsNaturalDompFeasible d p y' x' → naturalDompObj d lam x ≤ naturalDompObj d lam x'

lemma isNaturalDompOptimal_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (p : ℕ) (y : Fin m → ℝ) (x : Fin m → Fin m → Fin m → ℝ) :
    IsNaturalDompOptimal d lam p y x ↔ IsNaturalDompFeasible d p y x ∧
      ∀ y' x', IsNaturalDompFeasible d p y' x' →
        naturalDompObj d lam x ≤ naturalDompObj d lam x' := Iff.rfl

@[simp, grind =]
lemma isNaturalDompOptimal_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ)
    (p : ℕ) (y : Fin m → ℝ) (x : Fin m → Fin m → Fin m → ℝ) :
    IsNaturalDompOptimal d lam p y x ↔ IsNaturalDompFeasible d p y x ∧
      ∀ y' x', IsNaturalDompFeasible d p y' x' →
        naturalDompObj d lam x ≤ naturalDompObj d lam x' := Iff.rfl

/-- Every `p`-element center subset `Q` (`Q.Nonempty`) induces a feasible solution `(y, x)` of
the natural 3-index MILP with `openCenterSet y = Q` and objective equal to
`orderedMedian d lam Q hQ`. -/
theorem exists_isNaturalDompFeasible_of_card_eq {m p : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) {Q : Finset (Fin m)} (hQcard : Q.card = p) (hQ : Q.Nonempty) :
    ∃ (y : Fin m → ℝ) (x : Fin m → Fin m → Fin m → ℝ),
      IsNaturalDompFeasible d p y x ∧
        openCenterSet y = Q ∧
        naturalDompObj d lam x = orderedMedian d lam Q hQ := by
  classical
  have hc : ∀ i : Fin m, ∃ c ∈ Q, d i c = closestDist d Q hQ i := fun i ↦
    exists_mem_eq_closestDist d hQ i
  choose c hcQ hcd using hc
  let σ : Equiv.Perm (Fin m) := sortDescPerm (closestDist d Q hQ)
  let y : Fin m → ℝ := centerIndicator Q
  let x : Fin m → Fin m → Fin m → ℝ := fun i j r ↦ if i = σ r ∧ j = c i then 1 else 0
  have hsum_r : ∀ i j : Fin m, ∑ r : Fin m, x i j r = if j = c i then 1 else 0 := fun i j ↦ by
    by_cases hj : j = c i
    · subst hj
      have hrew : ∀ r : Fin m, x i (c i) r = if r = σ.symm i then 1 else 0 := fun r ↦ by
        simp [x, eq_comm, σ.eq_symm_apply]
      simp [hrew]
    · simp [x, hj]
  have hcost_r : ∀ r : Fin m,
      ∑ i : Fin m, ∑ j : Fin m, d i j * x i j r = sortedDescVec (closestDist d Q hQ) r := fun r ↦ by
    rw [Finset.sum_eq_single (σ r)]
    · rw [Finset.sum_eq_single (c (σ r))]
      · simp [x, hcd (σ r), sortedDescVec_apply, σ]
      · intro j _ hj; simp [x, hj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [x, hi]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  refine ⟨y, x, ⟨fun i ↦ ?_, fun r ↦ ?_, fun i j ↦ ?_, ?_, fun r hr ↦ ?_,
    isBinaryVec_centerIndicator Q, fun i j r ↦ ?_⟩, openCenterSet_centerIndicator Q, ?_⟩
  · simp_rw [hsum_r i, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [Finset.sum_eq_single (σ r)]
    · rw [Finset.sum_eq_single (c (σ r))]
      · simp [x]
      · intro j _ hj; simp [x, hj]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [x, hi]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [hsum_r i j]
    by_cases hj : j = c i
    · subst hj; simp [y, hcQ i]
    · by_cases hmem : j ∈ Q <;> simp [y, hj, hmem]
  · rw [sum_centerIndicator, hQcard]
  · rw [hcost_r, hcost_r]
    exact antitone_sortedDescVec (closestDist d Q hQ) (Fin.le_def.2 (Nat.le_succ _))
  · by_cases hcond : i = σ r ∧ j = c i <;> simp [x, hcond]
  · rw [naturalDompObj_def, orderedMedian_def, orderedMedianVec_def]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hcost_r]

private lemma antitone_of_succ_le {m : ℕ} {w : Fin m → ℝ}
    (hstep : ∀ r : Fin m, (h : (r : ℕ) + 1 < m) → w ⟨(r : ℕ) + 1, h⟩ ≤ w r) :
    Antitone w :=
  deltaWeight_nonneg_iff_antitone.1 fun r hr ↦ by
    rw [deltaWeight_of_lt w hr]; linarith [hstep r hr]

private lemma sum_eq_zero_or_one_of_isBinaryVec {n : ℕ} {v : Fin n → ℝ}
    (hv : IsBinaryVec v) (hle : ∑ k : Fin n, v k ≤ 1) :
    ∑ k : Fin n, v k = 0 ∨ ∑ k : Fin n, v k = 1 := by
  by_cases hall : ∀ k : Fin n, v k = 0
  · left; simp [hall]
  · right
    push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    have hk₀1 : v k₀ = 1 := (hv k₀).resolve_left hk₀
    have hge : 1 ≤ ∑ k : Fin n, v k := hk₀1 ▸
      Finset.single_le_sum (fun k _ ↦ (hv.isUnitIntervalVec k).1) (Finset.mem_univ k₀)
    linarith

/-- Every feasible `(y, x)` of the natural 3-index MILP projects via `z i j = ∑ r, x i j r` to a
binary location–allocation solution whose ordered median objective equals `naturalDompObj`. -/
theorem exists_locAlloc_eq_naturalDompObj_of_isNaturalDompFeasible {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} (lam : Fin m → ℝ) {y : Fin m → ℝ}
    {x : Fin m → Fin m → Fin m → ℝ} (hfeas : IsNaturalDompFeasible d p y x) :
    let z : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ∑ r : Fin m, x i j r
    IsBinaryMat z ∧ IsLocAllocConstraints p y z ∧
      naturalDompObj d lam x = orderedMedianVec lam (assignedCost d z) := by
  classical
  rcases hfeas with ⟨hx_i, hx_r, hxy, hy_sum, hsort, _, hx_bin⟩
  let z : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ∑ r : Fin m, x i j r
  have hx_nonneg : ∀ i j r : Fin m, 0 ≤ x i j r := fun i j r ↦ by
    rcases hx_bin i j r with h | h <;> simp [h]
  have hz_nonneg : ∀ i j : Fin m, 0 ≤ z i j := fun i j ↦ by
    dsimp [z]; exact Finset.sum_nonneg fun r _ ↦ hx_nonneg i j r
  have hz_bin : IsBinaryMat z := fun i j ↦
    sum_eq_zero_or_one_of_isBinaryVec (fun r ↦ hx_bin i j r)
      ((Finset.single_le_sum (fun j' _ ↦ hz_nonneg i j') (Finset.mem_univ j)).trans_eq (hx_i i))
  have hloc : IsLocAllocConstraints p y z := ⟨hx_i, hxy, hy_sum⟩
  let a : Fin m → Fin m → ℝ := fun i r ↦ ∑ j : Fin m, x i j r
  have ha_nonneg : ∀ i r : Fin m, 0 ≤ a i r := fun i r ↦
    Finset.sum_nonneg fun j _ ↦ hx_nonneg i j r
  have ha_row : ∀ i : Fin m, ∑ r : Fin m, a i r = 1 := fun i ↦ by
    dsimp [a]; rw [Finset.sum_comm]; exact hx_i i
  have ha_bin : ∀ i r : Fin m, a i r = 0 ∨ a i r = 1 := fun i r ↦
    sum_eq_zero_or_one_of_isBinaryVec (fun j ↦ hx_bin i j r)
      ((Finset.single_le_sum (fun r' _ ↦ ha_nonneg i r') (Finset.mem_univ r)).trans_eq (ha_row i))
  choose f hf1 hf0 using fun r : Fin m ↦
    exists_unique_one_of_isBinaryVec_sum_eq_one (fun i ↦ ha_bin i r) (hx_r r)
  have hf_inj : Function.Injective f := fun r₁ r₂ hEq ↦ by_contra fun hne ↦ by
    have hle : (2 : ℝ) ≤ ∑ r : Fin m, a (f r₁) r := by
      calc
        (2 : ℝ) = ∑ r ∈ ({r₁, r₂} : Finset (Fin m)), a (f r₁) r := by
          rw [Finset.sum_pair hne, hf1 r₁, hEq, hf1 r₂]; norm_num
        _ ≤ ∑ r : Fin m, a (f r₁) r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun r _ _ ↦ ha_nonneg (f r₁) r
    linarith [ha_row (f r₁)]
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
  have hzero_other : ∀ r' i : Fin m, i ≠ σ r' → ∀ j : Fin m, x i j r' = 0 := fun r' i hi j ↦ by
    have ha0 : a i r' = 0 := hf0 r' i hi
    by_contra hne0
    have hx1 : x i j r' = 1 := (hx_bin i j r').resolve_left hne0
    have hge1 : 1 ≤ a i r' := by
      calc
        (1 : ℝ) = x i j r' := hx1.symm
        _ ≤ ∑ j' : Fin m, x i j' r' :=
          Finset.single_le_sum (fun j' _ ↦ hx_nonneg i j' r') (Finset.mem_univ j)
    linarith
  have hcost_eq : ∀ r : Fin m,
      ∑ i : Fin m, ∑ j : Fin m, d i j * x i j r = assignedCost d z (σ r) := fun r ↦ by
    have hzero_other_r : ∀ r' : Fin m, r' ≠ r → ∀ j : Fin m, x (σ r) j r' = 0 :=
      fun r' hr' j ↦ hzero_other r' (σ r) (fun hEq ↦ hr' (σ.injective hEq).symm) j
    rw [Finset.sum_eq_single (σ r)]
    · rw [assignedCost_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hzj : z (σ r) j = x (σ r) j r := by
        dsimp [z]
        rw [Finset.sum_eq_single r]
        · intro r' _ hr'; exact hzero_other_r r' hr' j
        · intro hmem; exact (hmem (Finset.mem_univ r)).elim
      rw [hzj, mul_comm]
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hzero_other r i hi j]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hσ_sort : IsSortingPerm (assignedCost d z) σ := by
    rw [isSortingPerm_def]
    refine antitone_of_succ_le fun r hr ↦ ?_
    simpa only [Function.comp_apply, ← hcost_eq] using hsort r hr
  refine ⟨hz_bin, hloc, ?_⟩
  rw [naturalDompObj_def, orderedMedianVec_eq_sum_of_isSortingPerm lam _ hσ_sort]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hcost_eq]

/-- Under nonnegative weights `0 ≤ lam r` and `1 ≤ p`, every feasible `(y, x)` of the natural
3-index MILP has `orderedMedian` on `openCenterSet y` at most `naturalDompObj d lam x`. -/
theorem orderedMedian_openCenterSet_le_naturalDompObj {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} (hlam : ∀ r : Fin m, 0 ≤ lam r)
    (hp : 1 ≤ p) {y : Fin m → ℝ} {x : Fin m → Fin m → Fin m → ℝ}
    (hfeas : IsNaturalDompFeasible d p y x) :
    ∃ hQ : (openCenterSet y).Nonempty, (openCenterSet y).card = p ∧
      orderedMedian d lam (openCenterSet y) hQ ≤ naturalDompObj d lam x := by
  have hproj := exists_locAlloc_eq_naturalDompObj_of_isNaturalDompFeasible lam hfeas
  rcases hproj with ⟨hz_bin, hloc, hobj⟩
  have hcard : (openCenterSet y).card = p :=
    card_openCenterSet_of_isBinaryVec hfeas.2.2.2.2.2.1 hloc.2.2
  have hQ : (openCenterSet y).Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨hQ, hcard, ?_⟩
  rw [hobj, orderedMedian_def]
  exact orderedMedianVec_mono_right hlam fun i ↦
    closestDist_le_assignedCost_of_binary d hfeas.2.2.2.2.2.1 hz_bin hloc hQ i

/-- Every optimal `(y, x)` of the natural 3-index MILP induces an optimal `p`-DOMP center set
`openCenterSet y` with matching objective value when `∀ r, 0 ≤ lam r` and `1 ≤ p`. -/
theorem isDompOptimal_openCenterSet_of_isNaturalDompOptimal {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} (hlam : ∀ r : Fin m, 0 ≤ lam r)
    (hp : 1 ≤ p) {y : Fin m → ℝ} {x : Fin m → Fin m → Fin m → ℝ}
    (hopt : IsNaturalDompOptimal d lam p y x) :
    IsDompOptimal d lam p (openCenterSet y) ∧
      ∀ hQ : (openCenterSet y).Nonempty,
        orderedMedian d lam (openCenterSet y) hQ = naturalDompObj d lam x := by
  obtain ⟨hQ, hcard, hle⟩ := orderedMedian_openCenterSet_le_naturalDompObj hlam hp hopt.1
  obtain ⟨y₁, x₁, hfeas₁, _, hobj₁⟩ :=
    exists_isNaturalDompFeasible_of_card_eq d lam hcard hQ
  have hge : naturalDompObj d lam x ≤ orderedMedian d lam (openCenterSet y) hQ :=
    (hopt.2 y₁ x₁ hfeas₁).trans_eq hobj₁
  have heq : orderedMedian d lam (openCenterSet y) hQ = naturalDompObj d lam x :=
    le_antisymm hle hge
  refine ⟨⟨hcard, hQ, fun Q' hQ'card hQ' ↦ ?_⟩, fun _ ↦ heq⟩
  obtain ⟨y', x', hfeas', _, hobj'⟩ :=
    exists_isNaturalDompFeasible_of_card_eq d lam hQ'card hQ'
  calc
    orderedMedian d lam (openCenterSet y) hQ = naturalDompObj d lam x := heq
    _ ≤ naturalDompObj d lam x' := hopt.2 y' x' hfeas'
    _ = orderedMedian d lam Q' hQ' := hobj'

/-- Every optimal `p`-DOMP center set `Q` lifts to an optimal solution `(y, x)` of the natural
3-index MILP when `∀ r, 0 ≤ lam r` and `1 ≤ p`. -/
theorem exists_isNaturalDompOptimal_of_isDompOptimal {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} (hlam : ∀ r : Fin m, 0 ≤ lam r)
    (hp : 1 ≤ p) {Q : Finset (Fin m)} (hopt : IsDompOptimal d lam p Q) :
    ∃ (y : Fin m → ℝ) (x : Fin m → Fin m → Fin m → ℝ),
      IsNaturalDompOptimal d lam p y x ∧ openCenterSet y = Q ∧
        naturalDompObj d lam x = orderedMedian d lam Q hopt.nonempty := by
  obtain ⟨y, x, hfeas, hQeq, hobj⟩ :=
    exists_isNaturalDompFeasible_of_card_eq d lam hopt.card hopt.nonempty
  refine ⟨y, x, ⟨hfeas, fun y' x' hfeas' ↦ ?_⟩, hQeq, hobj⟩
  obtain ⟨hQ', hcard', hle'⟩ := orderedMedian_openCenterSet_le_naturalDompObj hlam hp hfeas'
  calc
    naturalDompObj d lam x = orderedMedian d lam Q hopt.nonempty := hobj
    _ ≤ orderedMedian d lam (openCenterSet y') hQ' := hopt.le hopt.nonempty hcard' hQ'
    _ ≤ naturalDompObj d lam x' := hle'

end NaturalFormulation

/-! ### Blanco–El-Haj Ben-Ali–Puerto (BEP) MILP and LP relaxation -/

section BepFormulation

/-- Linear constraint system shared by the BEP MILP and its LP relaxation. -/
def IsBepConstraints {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) : Prop :=
  IsLocAllocConstraints p y z ∧
    ∀ i r : Fin m, lam r * assignedCost d z i ≤ u i + v r

lemma isBepConstraints_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    IsBepConstraints d lam p y z u v ↔
      IsLocAllocConstraints p y z ∧
        ∀ i r : Fin m, lam r * assignedCost d z i ≤ u i + v r := Iff.rfl

@[simp, grind =]
lemma isBepConstraints_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    IsBepConstraints d lam p y z u v ↔
      (∀ i : Fin m, ∑ j : Fin m, z i j = 1) ∧
        (∀ i j : Fin m, z i j ≤ y j) ∧
        (∑ j : Fin m, y j = (p : ℝ)) ∧
        (∀ i r : Fin m, lam r * ∑ j : Fin m, z i j * d i j ≤ u i + v r) :=
  and_assoc.trans (and_congr_right fun _ ↦ and_assoc)

/-- Mixed-integer feasibility region `\mathcal{P}_{\mathrm{IP}}` of the BEP MILP formulation. -/
def IsBepIpFeasible {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) : Prop :=
  IsBinaryVec y ∧ IsBinaryMat z ∧ IsBepConstraints d lam p y z u v

lemma isBepIpFeasible_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    IsBepIpFeasible d lam p y z u v ↔
      IsBinaryVec y ∧ IsBinaryMat z ∧ IsBepConstraints d lam p y z u v := Iff.rfl

@[simp, grind =]
lemma isBepIpFeasible_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    IsBepIpFeasible d lam p y z u v ↔
      IsBinaryVec y ∧ IsBinaryMat z ∧ IsBepConstraints d lam p y z u v := Iff.rfl

/-- Linear programming relaxation feasible region `\mathcal{P}_{\mathrm{LP}}` of the BEP
formulation. -/
def IsBepLpFeasible {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) : Prop :=
  IsUnitIntervalVec y ∧ IsUnitIntervalMat z ∧ IsBepConstraints d lam p y z u v

lemma isBepLpFeasible_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    IsBepLpFeasible d lam p y z u v ↔
      IsUnitIntervalVec y ∧ IsUnitIntervalMat z ∧ IsBepConstraints d lam p y z u v := Iff.rfl

@[simp, grind =]
lemma isBepLpFeasible_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    IsBepLpFeasible d lam p y z u v ↔
      IsUnitIntervalVec y ∧ IsUnitIntervalMat z ∧ IsBepConstraints d lam p y z u v := Iff.rfl

lemma IsBepIpFeasible.isBepLpFeasible {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} {p : ℕ} {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (h : IsBepIpFeasible d lam p y z u v) :
    IsBepLpFeasible d lam p y z u v :=
  ⟨h.1.isUnitIntervalVec, h.2.1.isUnitIntervalMat, h.2.2⟩

/-- Objective `\sum_i u_i + \sum_r v_r` of the BEP MILP and its LP relaxation. -/
def bepObj {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, u i) + ∑ r : Fin m, v r

lemma bepObj_def {m : ℕ} (u v : Fin m → ℝ) :
    bepObj u v = (∑ i : Fin m, u i) + ∑ r : Fin m, v r := rfl

@[simp, grind =]
lemma bepObj_apply {m : ℕ} (u v : Fin m → ℝ) :
    bepObj u v = (∑ i : Fin m, u i) + ∑ r : Fin m, v r := rfl

/-- Optimality predicate for the BEP MILP over `\mathcal{P}_{\mathrm{IP}}`. -/
def IsBepIpOptimal {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) : Prop :=
  IsBepIpFeasible d lam p y z u v ∧
    ∀ y' z' u' v', IsBepIpFeasible d lam p y' z' u' v' → bepObj u v ≤ bepObj u' v'

lemma isBepIpOptimal_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    IsBepIpOptimal d lam p y z u v ↔ IsBepIpFeasible d lam p y z u v ∧
      ∀ y' z' u' v', IsBepIpFeasible d lam p y' z' u' v' → bepObj u v ≤ bepObj u' v' := Iff.rfl

@[simp, grind =]
lemma isBepIpOptimal_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    IsBepIpOptimal d lam p y z u v ↔ IsBepIpFeasible d lam p y z u v ∧
      ∀ y' z' u' v', IsBepIpFeasible d lam p y' z' u' v' → bepObj u v ≤ bepObj u' v' := Iff.rfl

/-- Optimality predicate for the BEP LP relaxation over `\mathcal{P}_{\mathrm{LP}}`. -/
def IsBepLpOptimal {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) : Prop :=
  IsBepLpFeasible d lam p y z u v ∧
    ∀ y' z' u' v', IsBepLpFeasible d lam p y' z' u' v' → bepObj u v ≤ bepObj u' v'

lemma isBepLpOptimal_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    IsBepLpOptimal d lam p y z u v ↔ IsBepLpFeasible d lam p y z u v ∧
      ∀ y' z' u' v', IsBepLpFeasible d lam p y' z' u' v' → bepObj u v ≤ bepObj u' v' := Iff.rfl

@[simp, grind =]
lemma isBepLpOptimal_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    IsBepLpOptimal d lam p y z u v ↔ IsBepLpFeasible d lam p y z u v ∧
      ∀ y' z' u' v', IsBepLpFeasible d lam p y' z' u' v' → bepObj u v ≤ bepObj u' v' := Iff.rfl

/-- Weak assignment-duality lower bound: if `lam r * δ i ≤ u i + v r` for all `i, r`, then for
every permutation `σ` of `Fin m`, `\sum_r \lambda_r \delta_{\sigma(r)} \le \sum_i u_i + \sum_r v_r`.
-/
theorem sum_mul_perm_le_bepObj {m : ℕ} {lam δ u v : Fin m → ℝ}
    (huv : ∀ i r : Fin m, lam r * δ i ≤ u i + v r) (σ : Equiv.Perm (Fin m)) :
    ∑ r : Fin m, lam r * δ (σ r) ≤ bepObj u v := by
  calc
    ∑ r : Fin m, lam r * δ (σ r)
      ≤ ∑ r : Fin m, (u (σ r) + v r) := Finset.sum_le_sum fun r _ ↦ huv (σ r) r
    _ = (∑ r : Fin m, u (σ r)) + ∑ r : Fin m, v r := Finset.sum_add_distrib
    _ = (∑ i : Fin m, u i) + ∑ r : Fin m, v r := by rw [Equiv.sum_comp σ u]
    _ = bepObj u v := rfl

/-- Whenever `lam r * δ i ≤ u i + v r` for all `i, r`, `orderedMedianVec lam δ ≤ bepObj u v`. -/
theorem orderedMedianVec_le_bepObj {m : ℕ} {lam δ u v : Fin m → ℝ}
    (huv : ∀ i r : Fin m, lam r * δ i ≤ u i + v r) :
    orderedMedianVec lam δ ≤ bepObj u v := by
  rw [orderedMedianVec_eq_sum_of_isSortingPerm lam δ (isSortingPerm_sortDescPerm δ)]
  exact sum_mul_perm_le_bepObj huv (sortDescPerm δ)

/-- Canonical closed-form `u`-potentials minimizing `\sum_i u_i + \sum_r v_r` subject to
`lam r * δ i ≤ u i + v r` for a non-increasing weight vector `lam`. -/
noncomputable def bepDualU {m : ℕ} (lam δ : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ s : Fin m, deltaWeight lam s *
    if (s : ℕ) + 1 < m then max (δ i - sortedDescVec δ s) 0 else δ i

lemma bepDualU_def {m : ℕ} (lam δ : Fin m → ℝ) (i : Fin m) :
    bepDualU lam δ i = ∑ s : Fin m, deltaWeight lam s *
      if (s : ℕ) + 1 < m then max (δ i - sortedDescVec δ s) 0 else δ i := rfl

@[simp, grind =]
lemma bepDualU_apply {m : ℕ} (lam δ : Fin m → ℝ) (i : Fin m) :
    bepDualU lam δ i = ∑ s : Fin m, deltaWeight lam s *
      if (s : ℕ) + 1 < m then max (δ i - sortedDescVec δ s) 0 else δ i := rfl

/-- Canonical closed-form `v`-potentials paired with `bepDualU lam δ`. -/
noncomputable def bepDualV {m : ℕ} (lam δ : Fin m → ℝ) (r : Fin m) : ℝ :=
  ∑ s : Fin m, if r ≤ s ∧ (s : ℕ) + 1 < m then deltaWeight lam s * sortedDescVec δ s else 0

lemma bepDualV_def {m : ℕ} (lam δ : Fin m → ℝ) (r : Fin m) :
    bepDualV lam δ r =
      ∑ s : Fin m, if r ≤ s ∧ (s : ℕ) + 1 < m then deltaWeight lam s * sortedDescVec δ s else 0 :=
  rfl

@[simp, grind =]
lemma bepDualV_apply {m : ℕ} (lam δ : Fin m → ℝ) (r : Fin m) :
    bepDualV lam δ r =
      ∑ s : Fin m, if r ≤ s ∧ (s : ℕ) + 1 < m then deltaWeight lam s * sortedDescVec δ s else 0 :=
  rfl

/-- Potential feasibility of `(bepDualU lam δ, bepDualV lam δ)`: for every non-increasing `lam`
(even with negative entries), `lam r * δ i ≤ bepDualU lam δ i + bepDualV lam δ r`. -/
theorem mul_le_bepDualU_add_bepDualV {m : ℕ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    (δ : Fin m → ℝ) (i r : Fin m) :
    lam r * δ i ≤ bepDualU lam δ i + bepDualV lam δ r := by
  rw [← sum_ite_le_deltaWeight lam r, Finset.sum_mul, bepDualU_def, bepDualV_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hs : (s : ℕ) + 1 < m
  · have hδs : 0 ≤ deltaWeight lam s := deltaWeight_nonneg_iff_antitone.2 hlam s hs
    by_cases hrs : r ≤ s
    · simp only [hrs, hs, and_self, ite_true]; rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (δ i - sortedDescVec δ s) 0]) hδs
    · simp only [hrs, hs, false_and, ite_false, zero_mul, add_zero]
      exact mul_nonneg hδs (le_max_right _ _)
  · have hrs : r ≤ s := Fin.le_def.2 (by have := r.isLt; omega)
    simp [hs, hrs]

/-- Sorting-permutation complementary slackness: for every sorting permutation `σ` of `δ` and
every rank `r`, `bepDualU lam δ (σ r) + bepDualV lam δ r = lam r * δ (σ r)`. -/
theorem bepDualU_add_bepDualV_eq_of_isSortingPerm {m : ℕ} (lam δ : Fin m → ℝ)
    {σ : Equiv.Perm (Fin m)} (hσ : IsSortingPerm δ σ) (r : Fin m) :
    bepDualU lam δ (σ r) + bepDualV lam δ r = lam r * δ (σ r) := by
  have hd_eq : δ (σ r) = sortedDescVec δ r :=
    congrFun (sortedDescVec_eq_comp_of_isSortingPerm hσ).symm r
  rw [← sum_ite_le_deltaWeight lam r, Finset.sum_mul, bepDualU_def, bepDualV_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hd_eq]
  by_cases hs : (s : ℕ) + 1 < m
  · by_cases hrs : r ≤ s
    · simp only [hrs, hs, and_self, ite_true,
        max_eq_left (sub_nonneg.2 (antitone_sortedDescVec δ hrs))]; ring
    · simp [hrs, hs, max_eq_right (sub_nonpos.2 (antitone_sortedDescVec δ (le_of_not_ge hrs)))]
  · have hrs : r ≤ s := Fin.le_def.2 (by have := r.isLt; omega)
    simp [hs, hrs]

/-- The explicit potentials `(bepDualU lam δ, bepDualV lam δ)` achieve exact objective value
`orderedMedianVec lam δ`. -/
theorem bepObj_bepDual_eq_orderedMedianVec {m : ℕ} (lam δ : Fin m → ℝ) :
    bepObj (bepDualU lam δ) (bepDualV lam δ) = orderedMedianVec lam δ := by
  let σ : Equiv.Perm (Fin m) := sortDescPerm δ
  calc
    bepObj (bepDualU lam δ) (bepDualV lam δ)
      = (∑ r : Fin m, bepDualU lam δ (σ r)) + ∑ r : Fin m, bepDualV lam δ r := by
        rw [bepObj_def, Equiv.sum_comp σ]
    _ = ∑ r : Fin m, (bepDualU lam δ (σ r) + bepDualV lam δ r) := Finset.sum_add_distrib.symm
    _ = ∑ r : Fin m, lam r * δ (σ r) := Finset.sum_congr rfl fun r _ ↦
        bepDualU_add_bepDualV_eq_of_isSortingPerm lam δ (isSortingPerm_sortDescPerm δ) r
    _ = orderedMedianVec lam δ :=
        (orderedMedianVec_eq_sum_of_isSortingPerm lam δ (isSortingPerm_sortDescPerm δ)).symm

/-- Existence of optimal BEP potentials `(u, v)` achieving `orderedMedianVec lam δ` with exact
complementary slackness along every sorting permutation of `δ`. -/
theorem exists_bep_uv_compSlack_of_antitone {m : ℕ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    (δ : Fin m → ℝ) :
    ∃ u v : Fin m → ℝ,
      (∀ i r : Fin m, lam r * δ i ≤ u i + v r) ∧
      bepObj u v = orderedMedianVec lam δ ∧
      ∀ σ : Equiv.Perm (Fin m), IsSortingPerm δ σ → ∀ r : Fin m, u (σ r) + v r = lam r * δ (σ r) :=
  ⟨bepDualU lam δ, bepDualV lam δ, mul_le_bepDualU_add_bepDualV hlam δ,
    bepObj_bepDual_eq_orderedMedianVec lam δ,
    fun _ hσ r ↦ bepDualU_add_bepDualV_eq_of_isSortingPerm lam δ hσ r⟩

/-- Every `p`-element center subset `Q` (`Q.Nonempty`) lifts to a BEP MILP-feasible solution
`(y, z, u, v)` with `openCenterSet y = Q`, `assignedCost d z = closestDist d Q hQ`, and
`bepObj u v = orderedMedian d lam Q hQ`. -/
theorem exists_isBepIpFeasible_of_card_eq {m p : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    {lam : Fin m → ℝ} (hlam : Antitone lam) {Q : Finset (Fin m)} (hQcard : Q.card = p)
    (hQ : Q.Nonempty) :
    ∃ (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ),
      IsBepIpFeasible d lam p y z u v ∧ openCenterSet y = Q ∧
        assignedCost d z = closestDist d Q hQ ∧ bepObj u v = orderedMedian d lam Q hQ := by
  classical
  choose c hcQ hcd using fun i : Fin m ↦ exists_mem_eq_closestDist d hQ i
  let y : Fin m → ℝ := centerIndicator Q
  let z : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ if j = c i then 1 else 0
  have hz_bin : IsBinaryMat z := fun i j ↦ by by_cases hj : j = c i <;> simp [z, hj]
  have hzy : ∀ i j : Fin m, z i j ≤ y j := fun i j ↦ by
    by_cases hj : j = c i
    · subst hj; simp [z, y, hcQ i]
    · by_cases hm : j ∈ Q <;> simp [z, y, hj, hm]
  have hass : assignedCost d z = closestDist d Q hQ := by
    ext i; rw [assignedCost_def, Finset.sum_eq_single (c i)]
    · simp [z, hcd i]
    · intro j _ hj; simp [z, hj]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  let δ : Fin m → ℝ := assignedCost d z
  refine ⟨y, z, bepDualU lam δ, bepDualV lam δ,
    ⟨isBinaryVec_centerIndicator Q, hz_bin, ⟨fun i ↦ by simp [z], hzy, ?_⟩,
      mul_le_bepDualU_add_bepDualV hlam δ⟩,
    openCenterSet_centerIndicator Q, hass, ?_⟩
  · rw [sum_centerIndicator, hQcard]
  · rw [bepObj_bepDual_eq_orderedMedianVec, orderedMedian_def, ← hass]

/-- Under nonnegative weights `0 ≤ lam r` and `1 ≤ p`, every BEP MILP-feasible `(y, z, u, v)` has
`orderedMedian` on `openCenterSet y` at most `bepObj u v`. -/
theorem orderedMedian_openCenterSet_le_bepObj {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} (hlam_nonneg : ∀ r : Fin m, 0 ≤ lam r)
    (hp : 1 ≤ p) {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hfeas : IsBepIpFeasible d lam p y z u v) :
    ∃ hQ : (openCenterSet y).Nonempty, (openCenterSet y).card = p ∧
      orderedMedian d lam (openCenterSet y) hQ ≤ bepObj u v := by
  have hcard : (openCenterSet y).card = p :=
    card_openCenterSet_of_isBinaryVec hfeas.1 hfeas.2.2.1.2.2
  have hQ : (openCenterSet y).Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨hQ, hcard, ?_⟩
  rw [orderedMedian_def]
  exact (orderedMedianVec_mono_right hlam_nonneg fun i ↦
    closestDist_le_assignedCost_of_binary d hfeas.1 hfeas.2.1 hfeas.2.2.1 hQ i).trans
    (orderedMedianVec_le_bepObj hfeas.2.2.2)

/-- Forward direction of the BEP MILP validity theorem: for non-increasing nonnegative `lam` and
`1 ≤ p`, every optimal `p`-DOMP center set `Q` lifts to an optimal BEP MILP solution `(y, z, u, v)`
with matching objective value. -/
theorem exists_isBepIpOptimal_of_isDompOptimal {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    (hlam_nonneg : ∀ r : Fin m, 0 ≤ lam r) (hp : 1 ≤ p)
    {Q : Finset (Fin m)} (hopt : IsDompOptimal d lam p Q) :
    ∃ (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ),
      IsBepIpOptimal d lam p y z u v ∧ openCenterSet y = Q ∧
        assignedCost d z = closestDist d Q hopt.nonempty ∧
        bepObj u v = orderedMedian d lam Q hopt.nonempty := by
  obtain ⟨y, z, u, v, hfeas, hQeq, hass, hobj⟩ :=
    exists_isBepIpFeasible_of_card_eq d hlam hopt.card hopt.nonempty
  refine ⟨y, z, u, v, ⟨hfeas, fun y' z' u' v' hfeas' ↦ ?_⟩, hQeq, hass, hobj⟩
  obtain ⟨hQ', hcard', hle'⟩ := orderedMedian_openCenterSet_le_bepObj hlam_nonneg hp hfeas'
  exact hobj.trans_le ((hopt.le hopt.nonempty hcard' hQ').trans hle')

/-- Converse direction of the BEP MILP validity theorem: for non-increasing nonnegative `lam` and
`1 ≤ p`, every optimal BEP MILP solution `(y, z, u, v)` induces an optimal `p`-DOMP center set
`openCenterSet y` with matching objective value. -/
theorem isDompOptimal_openCenterSet_of_isBepIpOptimal {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    (hlam_nonneg : ∀ r : Fin m, 0 ≤ lam r) (hp : 1 ≤ p)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hopt : IsBepIpOptimal d lam p y z u v) :
    IsDompOptimal d lam p (openCenterSet y) ∧
      ∀ hQ : (openCenterSet y).Nonempty,
        orderedMedian d lam (openCenterSet y) hQ = bepObj u v := by
  obtain ⟨hQ, hcard, hle⟩ := orderedMedian_openCenterSet_le_bepObj hlam_nonneg hp hopt.1
  obtain ⟨y₁, z₁, u₁, v₁, hfeas₁, _, _, hobj₁⟩ :=
    exists_isBepIpFeasible_of_card_eq d hlam hcard hQ
  have heq : orderedMedian d lam (openCenterSet y) hQ = bepObj u v :=
    le_antisymm hle ((hopt.2 y₁ z₁ u₁ v₁ hfeas₁).trans_eq hobj₁)
  refine ⟨⟨hcard, hQ, fun Q' hQ'card hQ' ↦ ?_⟩, fun _ ↦ heq⟩
  obtain ⟨y', z', u', v', hfeas', _, _, hobj'⟩ :=
    exists_isBepIpFeasible_of_card_eq d hlam hQ'card hQ'
  exact heq.trans_le ((hopt.2 y' z' u' v' hfeas').trans_eq hobj')

end BepFormulation

/-! ### Espejo–Marín–Rodríguez-Chía closest-assignment constraints -/

section ClosestAssignment

/-- Set `\Theta_{ij} = \{l \in [m] : d_{il} < d_{ij}\}` of candidate centers strictly closer to
point `i` than center `j`. -/
noncomputable def closerFinset {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    Finset (Fin m) :=
  let _ := Classical.decPred fun l : Fin m ↦ d i l < d i j
  Finset.univ.filter fun l : Fin m ↦ d i l < d i j

lemma closerFinset_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    closerFinset d i j =
      @Finset.filter (Fin m) (fun l ↦ d i l < d i j) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_closerFinset_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (i j l : Fin m) :
    l ∈ closerFinset d i j ↔ d i l < d i j := by
  simp [closerFinset_def]

lemma closerFinset_subset_of_lt {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {i j j' : Fin m}
    (h : d i j' < d i j) :
    closerFinset d i j' ⊆ closerFinset d i j := fun l hl ↦
  (mem_closerFinset_iff d i j l).2 (((mem_closerFinset_iff d i j' l).1 hl).trans h)

/-- Right-hand side cap `P_{ij} = \min\{p, |\Theta_{ij}|\}` in the Espejo et al. closest-assignment
inequalities. -/
noncomputable def closestCap {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ) (i j : Fin m) : ℕ :=
  min p (closerFinset d i j).card

lemma closestCap_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ) (i j : Fin m) :
    closestCap d p i j = min p (closerFinset d i j).card := rfl

@[simp, grind =]
lemma closestCap_apply {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ) (i j : Fin m) :
    closestCap d p i j = min p (closerFinset d i j).card := rfl

/-- Assignment coefficient `Q_{ijj'} = |\Theta_{ij'}| + \min\{0, p - |\Theta_{ij}|\}` in the
Espejo et al. closest-assignment inequalities. -/
noncomputable def closestCoeff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (i j j' : Fin m) : ℤ :=
  ((closerFinset d i j').card : ℤ) + min 0 ((p : ℤ) - ((closerFinset d i j).card : ℤ))

lemma closestCoeff_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ) (i j j' : Fin m) :
    closestCoeff d p i j j' =
      ((closerFinset d i j').card : ℤ) + min 0 ((p : ℤ) - ((closerFinset d i j).card : ℤ)) := rfl

@[simp, grind =]
lemma closestCoeff_apply {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ) (i j j' : Fin m) :
    closestCoeff d p i j j' =
      ((closerFinset d i j').card : ℤ) + min 0 ((p : ℤ) - ((closerFinset d i j).card : ℤ)) := rfl

/-- Closest-open-center assignment property: whenever point `i` is assigned to `j` (`z i j = 1`),
no open center `c` (`y c = 1`) is strictly closer to `i` than `j`. -/
def IsClosestAssignment {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (z : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j : Fin m, z i j = 1 → ∀ c : Fin m, y c = 1 → d i j ≤ d i c

lemma isClosestAssignment_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (z : Matrix (Fin m) (Fin m) ℝ) :
    IsClosestAssignment d y z ↔
      ∀ i j : Fin m, z i j = 1 → ∀ c : Fin m, y c = 1 → d i j ≤ d i c := Iff.rfl

@[simp, grind =]
lemma isClosestAssignment_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (z : Matrix (Fin m) (Fin m) ℝ) :
    IsClosestAssignment d y z ↔
      ∀ i j : Fin m, z i j = 1 → ∀ c : Fin m, y c = 1 → d i j ≤ d i c := Iff.rfl

/-- Under `IsClosestAssignment`, the assigned cost of a binary location–allocation `(y, z)` equals
the exact closest distance `closestDist d (openCenterSet y) hQ`. -/
theorem assignedCost_eq_closestDist_of_isClosestAssignment {m p : ℕ}
    (d : Matrix (Fin m) (Fin m) ℝ) {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ}
    (hy : IsBinaryVec y) (hz : IsBinaryMat z) (hloc : IsLocAllocConstraints p y z)
    (hcl : IsClosestAssignment d y z) (hQ : (openCenterSet y).Nonempty) :
    assignedCost d z = closestDist d (openCenterSet y) hQ := by
  ext i
  refine le_antisymm ?_ (closestDist_le_assignedCost_of_binary d hy hz hloc hQ i)
  obtain ⟨j₀, _, hj₀1, hj₀0⟩ := exists_unique_assigned_center hy hz hloc i
  have hass : assignedCost d z i = d i j₀ := by
    rw [assignedCost_def, Finset.sum_eq_single j₀]
    · simp [hj₀1]
    · intro j _ hj; simp [hj₀0 j hj]
    · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
  rw [hass, le_closestDist_iff]
  intro c hc
  exact hcl i j₀ hj₀1 c ((mem_openCenterSet_iff y c).1 hc)

private noncomputable def espejoNearFinset {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (i j : Fin m) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j' : Fin m ↦
    d i j' < d i j ∧
      ((closerFinset d i j).card : ℤ) - ((closerFinset d i j').card : ℤ) ≤ (p : ℤ))
    (Classical.decPred _) Finset.univ

private lemma mem_espejoNearFinset_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (i j j' : Fin m) :
    j' ∈ espejoNearFinset d p i j ↔
      d i j' < d i j ∧
        ((closerFinset d i j).card : ℤ) - ((closerFinset d i j').card : ℤ) ≤ (p : ℤ) := by
  simp [espejoNearFinset]

private noncomputable def espejoFarFinset {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j' : Fin m ↦ d i j ≤ d i j') (Classical.decPred _) Finset.univ

private lemma mem_espejoFarFinset_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ)
    (i j j' : Fin m) :
    j' ∈ espejoFarFinset d i j ↔ d i j ≤ d i j' := by
  simp [espejoFarFinset]

/-- Espejo–Marín–Rodríguez-Chía `O(m^2)` closest-assignment inequality family. -/
def IsEspejoClosestValid {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j : Fin m,
    (∑ j' ∈ @Finset.filter (Fin m) (fun j' : Fin m ↦
        d i j' < d i j ∧
          ((closerFinset d i j).card : ℤ) - ((closerFinset d i j').card : ℤ) ≤ (p : ℤ))
        (Classical.decPred _) Finset.univ,
      (closestCoeff d p i j j' : ℝ) * z i j') +
    (closestCap d p i j : ℝ) *
      (∑ j' ∈ @Finset.filter (Fin m) (fun j' : Fin m ↦ d i j ≤ d i j')
        (Classical.decPred _) Finset.univ, z i j') +
    (∑ j' ∈ closerFinset d i j, y j') ≤ (closestCap d p i j : ℝ)

lemma isEspejoClosestValid_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) :
    IsEspejoClosestValid d p y z ↔
      ∀ i j : Fin m,
        (∑ j' ∈ @Finset.filter (Fin m) (fun j' : Fin m ↦
            d i j' < d i j ∧
              ((closerFinset d i j).card : ℤ) - ((closerFinset d i j').card : ℤ) ≤ (p : ℤ))
            (Classical.decPred _) Finset.univ,
          (closestCoeff d p i j j' : ℝ) * z i j') +
        (closestCap d p i j : ℝ) *
          (∑ j' ∈ @Finset.filter (Fin m) (fun j' : Fin m ↦ d i j ≤ d i j')
            (Classical.decPred _) Finset.univ, z i j') +
        (∑ j' ∈ closerFinset d i j, y j') ≤ (closestCap d p i j : ℝ) := Iff.rfl

@[simp, grind =]
lemma isEspejoClosestValid_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) :
    IsEspejoClosestValid d p y z ↔
      ∀ i j : Fin m,
        (∑ j' ∈ @Finset.filter (Fin m) (fun j' : Fin m ↦
            d i j' < d i j ∧
              ((closerFinset d i j).card : ℤ) - ((closerFinset d i j').card : ℤ) ≤ (p : ℤ))
            (Classical.decPred _) Finset.univ,
          (closestCoeff d p i j j' : ℝ) * z i j') +
        (closestCap d p i j : ℝ) *
          (∑ j' ∈ @Finset.filter (Fin m) (fun j' : Fin m ↦ d i j ≤ d i j')
            (Classical.decPred _) Finset.univ, z i j') +
        (∑ j' ∈ closerFinset d i j, y j') ≤ (closestCap d p i j : ℝ) := Iff.rfl

/-- Validity of Espejo et al.'s closest-assignment inequalities: every binary location–allocation
solution `(y, z)` that assigns each point to a closest open center satisfies
`IsEspejoClosestValid d p y z`. -/
theorem isEspejoClosestValid_of_isClosestAssignment {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ}
    (hy : IsBinaryVec y) (hz : IsBinaryMat z) (hloc : IsLocAllocConstraints p y z)
    (hcl : IsClosestAssignment d y z) :
    IsEspejoClosestValid d p y z := by
  intro i j
  change (∑ j' ∈ espejoNearFinset d p i j, (closestCoeff d p i j j' : ℝ) * z i j') +
      (closestCap d p i j : ℝ) * (∑ j' ∈ espejoFarFinset d i j, z i j') +
      (∑ j' ∈ closerFinset d i j, y j') ≤ (closestCap d p i j : ℝ)
  classical
  obtain ⟨j₀, _, hj₀1, hj₀0⟩ := exists_unique_assigned_center hy hz hloc i
  let A : Finset (Fin m) := openCenterSet y ∩ closerFinset d i j
  have hy_sum_closer : ∑ j' ∈ closerFinset d i j, y j' = (A.card : ℝ) := by
    have hite : ∀ j' : Fin m, y j' = if j' ∈ openCenterSet y then (1 : ℝ) else 0 := fun j' ↦ by
      rcases hy j' with h | h <;> simp [mem_openCenterSet_iff, h]
    simp_rw [hite]
    rw [← Finset.sum_filter,
      show (closerFinset d i j).filter (fun j' ↦ j' ∈ openCenterSet y) = A by
        ext j'; simp [A, and_comm]]
    simp
  have hcard_Q : (openCenterSet y).card = p := card_openCenterSet_of_isBinaryVec hy hloc.2.2
  have hA_le_cap : A.card ≤ closestCap d p i j := le_min
    (hcard_Q ▸ Finset.card_le_card Finset.inter_subset_left)
    (Finset.card_le_card Finset.inter_subset_right)
  by_cases hlt : d i j₀ < d i j
  · have hsum2 : ∑ j' ∈ espejoFarFinset d i j, z i j' = 0 := Finset.sum_eq_zero fun j' hj' ↦
      hj₀0 j' fun hEq ↦ hlt.not_ge (hEq ▸ (mem_espejoFarFinset_iff d i j j').1 hj')
    have hA_sub : A ⊆ closerFinset d i j \ closerFinset d i j₀ := fun c hc ↦
      Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hc).2, fun hc0 ↦
        not_lt.2 (hcl i j₀ hj₀1 c ((mem_openCenterSet_iff y c).1 (Finset.mem_inter.1 hc).1))
          ((mem_closerFinset_iff d i j₀ c).1 hc0)⟩
    have hsub_th : closerFinset d i j₀ ⊆ closerFinset d i j := closerFinset_subset_of_lt hlt
    have hA_le_diff : (A.card : ℤ) ≤
        ((closerFinset d i j).card : ℤ) - ((closerFinset d i j₀).card : ℤ) := by
      have h1 := Finset.card_le_card hA_sub
      have h3 := Finset.card_le_card hsub_th
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub_th] at h1
      omega
    by_cases hcond : ((closerFinset d i j).card : ℤ) - ((closerFinset d i j₀).card : ℤ) ≤ (p : ℤ)
    · have hsum1 : ∑ j' ∈ espejoNearFinset d p i j, (closestCoeff d p i j j' : ℝ) * z i j' =
          (closestCoeff d p i j j₀ : ℝ) := by
        rw [Finset.sum_eq_single j₀ (fun j' _ hj'ne ↦ by simp [hj₀0 j' hj'ne])
          fun hnot ↦ (hnot ((mem_espejoNearFinset_iff d p i j j₀).2 ⟨hlt, hcond⟩)).elim]
        simp [hj₀1]
      rw [hsum1, hsum2, hy_sum_closer]
      simp only [mul_zero, add_zero]
      have hint : closestCoeff d p i j j₀ + (A.card : ℤ) ≤ (closestCap d p i j : ℤ) := by
        simp only [closestCoeff_apply, closestCap_apply]; omega
      exact_mod_cast hint
    · have hsum1 : ∑ j' ∈ espejoNearFinset d p i j, (closestCoeff d p i j j' : ℝ) * z i j' = 0 :=
        Finset.sum_eq_zero fun j' hj' ↦ by
          have hj'ne : j' ≠ j₀ := fun hEq ↦
            hcond (hEq ▸ ((mem_espejoNearFinset_iff d p i j j').1 hj').2)
          simp [hj₀0 j' hj'ne]
      rw [hsum1, hsum2, hy_sum_closer]
      simp only [mul_zero, add_zero, zero_add]
      exact_mod_cast hA_le_cap
  · have hge : d i j ≤ d i j₀ := le_of_not_gt hlt
    have hA_empty : A = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun c hc ↦
      ((mem_closerFinset_iff d i j c).1 (Finset.mem_inter.1 hc).2).not_ge
        (hge.trans (hcl i j₀ hj₀1 c ((mem_openCenterSet_iff y c).1 (Finset.mem_inter.1 hc).1)))
    have hsum1 : ∑ j' ∈ espejoNearFinset d p i j, (closestCoeff d p i j j' : ℝ) * z i j' = 0 :=
      Finset.sum_eq_zero fun j' hj' ↦ by
        have hj'ne : j' ≠ j₀ := fun hEq ↦
          hlt (hEq ▸ ((mem_espejoNearFinset_iff d p i j j').1 hj').1)
        simp [hj₀0 j' hj'ne]
    have hsum2 : ∑ j' ∈ espejoFarFinset d i j, z i j' = 1 := by
      rw [Finset.sum_eq_single j₀ (fun j' _ hj'ne ↦ hj₀0 j' hj'ne)
        fun hnot ↦ (hnot ((mem_espejoFarFinset_iff d i j j₀).2 hge)).elim]
      exact hj₀1
    rw [hsum1, hsum2, hy_sum_closer, hA_empty]; simp

/-- Converse enforcement of closest-center assignment: every binary location–allocation `(y, z)`
satisfying `IsEspejoClosestValid d p y z` assigns each point to a closest open center. -/
theorem isClosestAssignment_of_isEspejoClosestValid {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ}
    (hy : IsBinaryVec y) (hz : IsBinaryMat z) (hloc : IsLocAllocConstraints p y z)
    (hesp : IsEspejoClosestValid d p y z) :
    IsClosestAssignment d y z := by
  intro i j hj1 c hc1
  by_contra hnot
  have hlt : d i c < d i j := lt_of_not_ge hnot
  obtain ⟨j₀, _, _, hj₀0⟩ := exists_unique_assigned_center hy hz hloc i
  have hjj₀ : j = j₀ := by_contra fun hne ↦ by linarith [hj₀0 j hne]
  subst hjj₀
  have hineq := hesp i j
  change (∑ j' ∈ espejoNearFinset d p i j, (closestCoeff d p i j j' : ℝ) * z i j') +
      (closestCap d p i j : ℝ) * (∑ j' ∈ espejoFarFinset d i j, z i j') +
      (∑ j' ∈ closerFinset d i j, y j') ≤ (closestCap d p i j : ℝ) at hineq
  have hsum1 : ∑ j' ∈ espejoNearFinset d p i j, (closestCoeff d p i j j' : ℝ) * z i j' = 0 :=
    Finset.sum_eq_zero fun j' hj' ↦ by
      have hj'ne : j' ≠ j := fun hEq ↦
        lt_irrefl (d i j) (hEq ▸ ((mem_espejoNearFinset_iff d p i j j').1 hj').1)
      simp [hj₀0 j' hj'ne]
  have hsum2 : ∑ j' ∈ espejoFarFinset d i j, z i j' = 1 := by
    rw [Finset.sum_eq_single j (fun j' _ hj'ne ↦ hj₀0 j' hj'ne)
      fun hmem ↦ (hmem ((mem_espejoFarFinset_iff d i j j).2 le_rfl)).elim]
    exact hj1
  have hy_ge1 : (1 : ℝ) ≤ ∑ j' ∈ closerFinset d i j, y j' :=
    calc (1 : ℝ) = y c := hc1.symm
      _ ≤ ∑ j' ∈ closerFinset d i j, y j' := Finset.single_le_sum
        (fun j' _ ↦ (hy.isUnitIntervalVec j').1) ((mem_closerFinset_iff d i j c).2 hlt)
  rw [hsum1, hsum2, mul_one, zero_add] at hineq
  linarith

/-- With Espejo et al.'s closest-assignment constraints imposed, the BEP MILP solves `p`-DOMP
for every non-increasing `lam` (without assuming `0 ≤ lam r`). -/
theorem orderedMedian_openCenterSet_le_bepObj_of_espejo {m p : ℕ}
    {d : Matrix (Fin m) (Fin m) ℝ} {lam : Fin m → ℝ} (hp : 1 ≤ p)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hfeas : IsBepIpFeasible d lam p y z u v) (hesp : IsEspejoClosestValid d p y z) :
    ∃ hQ : (openCenterSet y).Nonempty, (openCenterSet y).card = p ∧
      orderedMedian d lam (openCenterSet y) hQ ≤ bepObj u v := by
  have hcard : (openCenterSet y).card = p :=
    card_openCenterSet_of_isBinaryVec hfeas.1 hfeas.2.2.1.2.2
  have hQ : (openCenterSet y).Nonempty := Finset.card_pos.1 (by omega)
  have hcl : IsClosestAssignment d y z :=
    isClosestAssignment_of_isEspejoClosestValid hfeas.1 hfeas.2.1 hfeas.2.2.1 hesp
  have hass : assignedCost d z = closestDist d (openCenterSet y) hQ :=
    assignedCost_eq_closestDist_of_isClosestAssignment d hfeas.1 hfeas.2.1 hfeas.2.2.1 hcl hQ
  refine ⟨hQ, hcard, ?_⟩
  rw [orderedMedian_def, ← hass]
  exact orderedMedianVec_le_bepObj hfeas.2.2.2

end ClosestAssignment

/-! ### Ogryczak–Tamir (`k`-sum) MILP and BEP–OT LP relaxation equivalence -/

section OtFormulation

/-- Objective `\sum_s \Delta_s ((s + 1) t_s + \sum_i q_{is})` of Ogryczak and Tamir's `k`-sum
linearization. -/
def otObj {m : ℕ} (lam t : Fin m → ℝ) (q : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ s : Fin m, deltaWeight lam s * ((((s : ℕ) + 1 : ℝ) * t s) + ∑ i : Fin m, q i s)

lemma otObj_def {m : ℕ} (lam t : Fin m → ℝ) (q : Matrix (Fin m) (Fin m) ℝ) :
    otObj lam t q =
      ∑ s : Fin m, deltaWeight lam s * ((((s : ℕ) + 1 : ℝ) * t s) + ∑ i : Fin m, q i s) := rfl

@[simp, grind =]
lemma otObj_apply {m : ℕ} (lam t : Fin m → ℝ) (q : Matrix (Fin m) (Fin m) ℝ) :
    otObj lam t q =
      ∑ s : Fin m, deltaWeight lam s * ((((s : ℕ) + 1 : ℝ) * t s) + ∑ i : Fin m, q i s) := rfl

/-- Linear constraints of the Ogryczak–Tamir `k`-sum formulation including standard nonnegativity
`0 ≤ q i s` of the excess variables. -/
def IsOtConstraints {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsLocAllocConstraints p y z ∧
    (∀ i s : Fin m, assignedCost d z i - t s ≤ q i s) ∧ (∀ i s : Fin m, 0 ≤ q i s)

lemma isOtConstraints_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) :
    IsOtConstraints d p y z t q ↔ IsLocAllocConstraints p y z ∧
      (∀ i s, assignedCost d z i - t s ≤ q i s) ∧ (∀ i s, 0 ≤ q i s) := Iff.rfl

@[simp, grind =]
lemma isOtConstraints_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) :
    IsOtConstraints d p y z t q ↔ IsLocAllocConstraints p y z ∧
      (∀ i s, assignedCost d z i - t s ≤ q i s) ∧ (∀ i s, 0 ≤ q i s) := Iff.rfl

/-- Mixed-integer feasibility predicate for the Ogryczak–Tamir MILP formulation. -/
def IsOtIpFeasible {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsBinaryVec y ∧ IsBinaryMat z ∧ IsOtConstraints d p y z t q

lemma isOtIpFeasible_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) :
    IsOtIpFeasible d p y z t q ↔
      IsBinaryVec y ∧ IsBinaryMat z ∧ IsOtConstraints d p y z t q := Iff.rfl

@[simp, grind =]
lemma isOtIpFeasible_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) :
    IsOtIpFeasible d p y z t q ↔
      IsBinaryVec y ∧ IsBinaryMat z ∧ IsOtConstraints d p y z t q := Iff.rfl

/-- LP relaxation feasibility predicate for the Ogryczak–Tamir formulation. -/
def IsOtLpFeasible {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsUnitIntervalVec y ∧ IsUnitIntervalMat z ∧ IsOtConstraints d p y z t q

lemma isOtLpFeasible_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) :
    IsOtLpFeasible d p y z t q ↔
      IsUnitIntervalVec y ∧ IsUnitIntervalMat z ∧ IsOtConstraints d p y z t q := Iff.rfl

@[simp, grind =]
lemma isOtLpFeasible_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) :
    IsOtLpFeasible d p y z t q ↔
      IsUnitIntervalVec y ∧ IsUnitIntervalMat z ∧ IsOtConstraints d p y z t q := Iff.rfl

lemma IsOtIpFeasible.isOtLpFeasible {m : ℕ} {d : Matrix (Fin m) (Fin m) ℝ} {p : ℕ}
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {t : Fin m → ℝ}
    {q : Matrix (Fin m) (Fin m) ℝ} (h : IsOtIpFeasible d p y z t q) :
    IsOtLpFeasible d p y z t q :=
  ⟨h.1.isUnitIntervalVec, h.2.1.isUnitIntervalMat, h.2.2⟩

/-- Optimality predicate for the Ogryczak–Tamir LP relaxation. -/
def IsOtLpOptimal {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsOtLpFeasible d p y z t q ∧
    ∀ y' z' t' q', IsOtLpFeasible d p y' z' t' q' → otObj lam t q ≤ otObj lam t' q'

lemma isOtLpOptimal_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) :
    IsOtLpOptimal d lam p y z t q ↔ IsOtLpFeasible d p y z t q ∧
      ∀ y' z' t' q', IsOtLpFeasible d p y' z' t' q' → otObj lam t q ≤ otObj lam t' q' := Iff.rfl

@[simp, grind =]
lemma isOtLpOptimal_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) :
    IsOtLpOptimal d lam p y z t q ↔ IsOtLpFeasible d p y z t q ∧
      ∀ y' z' t' q', IsOtLpFeasible d p y' z' t' q' → otObj lam t q ≤ otObj lam t' q' := Iff.rfl

/-- Optimality predicate for the Ogryczak–Tamir MILP. -/
def IsOtIpOptimal {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsOtIpFeasible d p y z t q ∧
    ∀ y' z' t' q', IsOtIpFeasible d p y' z' t' q' → otObj lam t q ≤ otObj lam t' q'

lemma isOtIpOptimal_def {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) :
    IsOtIpOptimal d lam p y z t q ↔ IsOtIpFeasible d p y z t q ∧
      ∀ y' z' t' q', IsOtIpFeasible d p y' z' t' q' → otObj lam t q ≤ otObj lam t' q' := Iff.rfl

@[simp, grind =]
lemma isOtIpOptimal_iff {m : ℕ} (d : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (p : ℕ)
    (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ) :
    IsOtIpOptimal d lam p y z t q ↔ IsOtIpFeasible d p y z t q ∧
      ∀ y' z' t' q', IsOtIpFeasible d p y' z' t' q' → otObj lam t q ≤ otObj lam t' q' := Iff.rfl

/-- Pointwise `k`-sum lower bound: if `δ i - t s ≤ q i s` and `0 ≤ q i s` for all `i`, then
`thetaSum s δ ≤ ((s : ℕ) + 1) * t s + ∑ i, q i s`. -/
theorem thetaSum_le_otSlice {m : ℕ} (δ t : Fin m → ℝ) (q : Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m) (htq : ∀ i : Fin m, δ i - t s ≤ q i s) (hq0 : ∀ i : Fin m, 0 ≤ q i s) :
    thetaSum s δ ≤ (((s : ℕ) + 1 : ℝ) * t s) + ∑ i : Fin m, q i s := by
  obtain ⟨S, hScard, hSsum⟩ := exists_finset_card_eq_sum_eq_thetaSum s δ
  calc
    thetaSum s δ = ∑ i ∈ S, ((δ i - t s) + t s) := by
      rw [← hSsum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i ∈ S, (δ i - t s)) + ((S.card : ℝ) * t s) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ i ∈ S, q i s) + (((s : ℕ) + 1 : ℝ) * t s) := by
      rw [hScard, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Finset.sum_le_sum fun i _ ↦ htq i) _
    _ ≤ (∑ i : Fin m, q i s) + (((s : ℕ) + 1 : ℝ) * t s) :=
      add_le_add_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ hq0 i) _
    _ = (((s : ℕ) + 1 : ℝ) * t s) + ∑ i : Fin m, q i s := add_comm _ _

/-- Under non-increasing nonnegative weights `lam`, any `(t, q)` satisfying `δ i - t s ≤ q i s`
and `0 ≤ q i s` satisfies `orderedMedianVec lam δ ≤ otObj lam t q`. -/
theorem orderedMedianVec_le_otObj {m : ℕ} {lam : Fin m → ℝ} (hlam : Antitone lam)
    (hlam_nonneg : ∀ r : Fin m, 0 ≤ lam r) {δ t : Fin m → ℝ} {q : Matrix (Fin m) (Fin m) ℝ}
    (htq : ∀ i s : Fin m, δ i - t s ≤ q i s) (hq0 : ∀ i s : Fin m, 0 ≤ q i s) :
    orderedMedianVec lam δ ≤ otObj lam t q := by
  rw [orderedMedianVec_eq_sum_deltaWeight_thetaSum, otObj_def]
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left
      (thetaSum_le_otSlice δ t q s (fun i ↦ htq i s) (fun i ↦ hq0 i s))
      (deltaWeight_nonneg_of_antitone_of_nonneg hlam hlam_nonneg s)

/-- Canonical `q`-excess matrix `max (δ i - sortedDescVec δ s) 0` achieving `thetaSum` in the
Ogryczak–Tamir model alongside `t = sortedDescVec δ`. -/
noncomputable def otDualQ {m : ℕ} (δ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i s ↦ max (δ i - sortedDescVec δ s) 0

lemma otDualQ_def {m : ℕ} (δ : Fin m → ℝ) :
    otDualQ δ = Matrix.of fun i s ↦ max (δ i - sortedDescVec δ s) 0 := rfl

@[simp, grind =]
lemma otDualQ_apply {m : ℕ} (δ : Fin m → ℝ) (i s : Fin m) :
    otDualQ δ i s = max (δ i - sortedDescVec δ s) 0 := rfl

private lemma otSlice_sortedDescVec_eq_thetaSum {m : ℕ} (δ : Fin m → ℝ) (s : Fin m) :
    (((s : ℕ) + 1 : ℝ) * sortedDescVec δ s) + ∑ i : Fin m, otDualQ δ i s = thetaSum s δ := by
  have hsum : ∑ i : Fin m, otDualQ δ i s =
      ∑ ℓ : Fin m, if ℓ ≤ s then sortedDescVec δ ℓ - sortedDescVec δ s else 0 := by
    rw [← Equiv.sum_comp (sortDescPerm δ) (fun i ↦ otDualQ δ i s)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    change max (sortedDescVec δ ℓ - sortedDescVec δ s) 0 = _
    by_cases hℓs : ℓ ≤ s
    · simp [hℓs, max_eq_left (sub_nonneg.2 (antitone_sortedDescVec δ hℓs))]
    · simp [hℓs, max_eq_right (sub_nonpos.2 (antitone_sortedDescVec δ (le_of_not_ge hℓs)))]
  have hcard : (∑ ℓ : Fin m, if ℓ ≤ s then sortedDescVec δ s else 0) =
      ((s : ℕ) + 1 : ℝ) * sortedDescVec δ s := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun ℓ : Fin m ↦ ℓ ≤ s) = Finset.Iic s := by
      ext ℓ; simp
    rw [hfilt, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [hsum, ← hcard, ← Finset.sum_add_distrib, thetaSum_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓs : ℓ ≤ s <;> simp [hℓs]

/-- The canonical pair `(sortedDescVec δ, otDualQ δ)` achieves `otObj lam = orderedMedianVec lam δ`
for every weight vector `lam`. -/
theorem otObj_sortedDescVec_eq_orderedMedianVec {m : ℕ} (lam δ : Fin m → ℝ) :
    otObj lam (sortedDescVec δ) (otDualQ δ) = orderedMedianVec lam δ := by
  rw [otObj_def, orderedMedianVec_eq_sum_deltaWeight_thetaSum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [otSlice_sortedDescVec_eq_thetaSum]

/-- Polyhedral projection from BEP LP to OT LP: every BEP LP-feasible `(y, z, u, v)` maps to an
OT LP-feasible `(y, z, t, q)` with the same `(y, z)` and `otObj lam t q ≤ bepObj u v`. -/
theorem exists_isOtLpFeasible_le_bepObj {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    (lam : Fin m → ℝ) {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {u v : Fin m → ℝ}
    (hfeas : IsBepLpFeasible d lam p y z u v) :
    ∃ (t : Fin m → ℝ) (q : Matrix (Fin m) (Fin m) ℝ),
      IsOtLpFeasible d p y z t q ∧
        otObj lam t q = orderedMedianVec lam (assignedCost d z) ∧
        otObj lam t q ≤ bepObj u v := by
  let δ : Fin m → ℝ := assignedCost d z
  refine ⟨sortedDescVec δ, otDualQ δ,
    ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, fun i s ↦ le_max_left _ _, fun i s ↦ le_max_right _ _⟩,
    otObj_sortedDescVec_eq_orderedMedianVec lam δ, ?_⟩
  rw [otObj_sortedDescVec_eq_orderedMedianVec]
  exact orderedMedianVec_le_bepObj hfeas.2.2.2

/-- Polyhedral projection from OT LP to BEP LP: for non-increasing nonnegative `lam`, every
OT LP-feasible `(y, z, t, q)` maps to a BEP LP-feasible `(y, z, u, v)` with the same `(y, z)` and
`bepObj u v ≤ otObj lam t q`. -/
theorem exists_isBepLpFeasible_le_otObj {m p : ℕ} {d : Matrix (Fin m) (Fin m) ℝ}
    {lam : Fin m → ℝ} (hlam : Antitone lam) (hlam_nonneg : ∀ r : Fin m, 0 ≤ lam r)
    {y : Fin m → ℝ} {z : Matrix (Fin m) (Fin m) ℝ} {t : Fin m → ℝ}
    {q : Matrix (Fin m) (Fin m) ℝ} (hfeas : IsOtLpFeasible d p y z t q) :
    ∃ u v : Fin m → ℝ,
      IsBepLpFeasible d lam p y z u v ∧
        bepObj u v = orderedMedianVec lam (assignedCost d z) ∧
        bepObj u v ≤ otObj lam t q := by
  let δ : Fin m → ℝ := assignedCost d z
  refine ⟨bepDualU lam δ, bepDualV lam δ,
    ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, mul_le_bepDualU_add_bepDualV hlam δ⟩,
    bepObj_bepDual_eq_orderedMedianVec lam δ, ?_⟩
  rw [bepObj_bepDual_eq_orderedMedianVec]
  exact orderedMedianVec_le_otObj hlam hlam_nonneg hfeas.2.2.2.1 hfeas.2.2.2.2

/-- Equivalence of LP relaxation optima between BEP and OT (Marín–Ponce–Puerto 2020): for
non-increasing nonnegative `lam`, `(y, z)` extends to an optimal BEP LP solution with value `val`
if and only if `(y, z)` extends to an optimal OT LP solution with the same value `val`. -/
theorem exists_isBepLpOptimal_iff_exists_isOtLpOptimal {m p : ℕ}
    (d : Matrix (Fin m) (Fin m) ℝ) {lam : Fin m → ℝ} (hlam : Antitone lam)
    (hlam_nonneg : ∀ r : Fin m, 0 ≤ lam r) (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ)
    (val : ℝ) :
    (∃ u v : Fin m → ℝ, IsBepLpOptimal d lam p y z u v ∧ bepObj u v = val) ↔
      (∃ (t : Fin m → ℝ) (q : Matrix (Fin m) (Fin m) ℝ),
        IsOtLpOptimal d lam p y z t q ∧ otObj lam t q = val) := by
  constructor
  · rintro ⟨u, v, ⟨hfeas, hmin⟩, rfl⟩
    obtain ⟨t, q, hot_feas, hot_eq, hot_le⟩ := exists_isOtLpFeasible_le_bepObj lam hfeas
    obtain ⟨u₁, v₁, hbep₁, hbep₁_eq, _⟩ :=
      exists_isBepLpFeasible_le_otObj hlam hlam_nonneg hot_feas
    have hval : otObj lam t q = bepObj u v := le_antisymm hot_le
      ((hmin y z u₁ v₁ hbep₁).trans_eq (hbep₁_eq.trans hot_eq.symm))
    refine ⟨t, q, ⟨hot_feas, fun y' z' t' q' hfeas' ↦ ?_⟩, hval⟩
    obtain ⟨u', v', hbep', _, hle'⟩ := exists_isBepLpFeasible_le_otObj hlam hlam_nonneg hfeas'
    exact hval.trans_le ((hmin y' z' u' v' hbep').trans hle')
  · rintro ⟨t, q, ⟨hfeas, hmin⟩, rfl⟩
    obtain ⟨u, v, hbep_feas, hbep_eq, hbep_le⟩ :=
      exists_isBepLpFeasible_le_otObj hlam hlam_nonneg hfeas
    obtain ⟨t₁, q₁, hot₁, hot₁_eq, _⟩ := exists_isOtLpFeasible_le_bepObj lam hbep_feas
    have hval : bepObj u v = otObj lam t q := le_antisymm hbep_le
      ((hmin y z t₁ q₁ hot₁).trans_eq (hot₁_eq.trans hbep_eq.symm))
    refine ⟨u, v, ⟨hbep_feas, fun y' z' u' v' hfeas' ↦ ?_⟩, hval⟩
    obtain ⟨t', q', hot', _, hle'⟩ := exists_isOtLpFeasible_le_bepObj lam hfeas'
    exact hval.trans_le ((hmin y' z' t' q' hot').trans hle')

/-- Equivalence of MILP optima between BEP and OT: for non-increasing nonnegative `lam`, binary
`(y, z)` extends to an optimal BEP MILP solution with value `val` if and only if `(y, z)` extends
to an optimal OT MILP solution with the same value `val`. -/
theorem exists_isBepIpOptimal_iff_exists_isOtIpOptimal {m p : ℕ}
    (d : Matrix (Fin m) (Fin m) ℝ) {lam : Fin m → ℝ} (hlam : Antitone lam)
    (hlam_nonneg : ∀ r : Fin m, 0 ≤ lam r) (y : Fin m → ℝ) (z : Matrix (Fin m) (Fin m) ℝ)
    (val : ℝ) :
    (∃ u v : Fin m → ℝ, IsBepIpOptimal d lam p y z u v ∧ bepObj u v = val) ↔
      (∃ (t : Fin m → ℝ) (q : Matrix (Fin m) (Fin m) ℝ),
        IsOtIpOptimal d lam p y z t q ∧ otObj lam t q = val) := by
  constructor
  · rintro ⟨u, v, ⟨hfeas, hmin⟩, rfl⟩
    let δ : Fin m → ℝ := assignedCost d z
    have hval : otObj lam (sortedDescVec δ) (otDualQ δ) = bepObj u v := le_antisymm
      ((otObj_sortedDescVec_eq_orderedMedianVec lam δ).trans_le
        (orderedMedianVec_le_bepObj hfeas.2.2.2))
      ((hmin y z (bepDualU lam δ) (bepDualV lam δ)
        ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, mul_le_bepDualU_add_bepDualV hlam δ⟩).trans_eq
        ((bepObj_bepDual_eq_orderedMedianVec lam δ).trans
          (otObj_sortedDescVec_eq_orderedMedianVec lam δ).symm))
    refine ⟨sortedDescVec δ, otDualQ δ, ⟨⟨hfeas.1, hfeas.2.1, hfeas.2.2.1,
      fun _ _ ↦ le_max_left _ _, fun _ _ ↦ le_max_right _ _⟩, fun y' z' t' q' hf' ↦ ?_⟩, hval⟩
    exact hval.trans_le ((hmin y' z' (bepDualU lam (assignedCost d z'))
      (bepDualV lam (assignedCost d z'))
      ⟨hf'.1, hf'.2.1, hf'.2.2.1, mul_le_bepDualU_add_bepDualV hlam _⟩).trans
      ((bepObj_bepDual_eq_orderedMedianVec lam _).trans_le
        (orderedMedianVec_le_otObj hlam hlam_nonneg hf'.2.2.2.1 hf'.2.2.2.2)))
  · rintro ⟨t, q, ⟨hfeas, hmin⟩, rfl⟩
    let δ : Fin m → ℝ := assignedCost d z
    have hval : bepObj (bepDualU lam δ) (bepDualV lam δ) = otObj lam t q := le_antisymm
      ((bepObj_bepDual_eq_orderedMedianVec lam δ).trans_le
        (orderedMedianVec_le_otObj hlam hlam_nonneg hfeas.2.2.2.1 hfeas.2.2.2.2))
      ((hmin y z (sortedDescVec δ) (otDualQ δ)
        ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, fun _ _ ↦ le_max_left _ _,
          fun _ _ ↦ le_max_right _ _⟩).trans_eq
        ((otObj_sortedDescVec_eq_orderedMedianVec lam δ).trans
          (bepObj_bepDual_eq_orderedMedianVec lam δ).symm))
    refine ⟨bepDualU lam δ, bepDualV lam δ, ⟨⟨hfeas.1, hfeas.2.1, hfeas.2.2.1,
      mul_le_bepDualU_add_bepDualV hlam δ⟩, fun y' z' u' v' hf' ↦ ?_⟩, hval⟩
    exact hval.trans_le ((hmin y' z' (sortedDescVec (assignedCost d z'))
      (otDualQ (assignedCost d z')) ⟨hf'.1, hf'.2.1, hf'.2.2.1, fun _ _ ↦ le_max_left _ _,
        fun _ _ ↦ le_max_right _ _⟩).trans
      ((otObj_sortedDescVec_eq_orderedMedianVec lam _).trans_le
        (orderedMedianVec_le_bepObj hf'.2.2.2)))

/-- Concrete 2-point Euclidean `1`-center witness showing that omitting `0 ≤ q i s` (allowing
arbitrary real excess variables `q_{is} ∈ ℝ`) makes the OT objective unbounded below
(`∀ B, ∃ ..., otObj < B`), whereas every BEP LP-feasible solution has nonnegative objective
(`0 ≤ bepObj`). -/
theorem unbounded_ot_without_q_nonneg :
    ∃ (P : Fin 2 → EuclideanSpace ℝ (Fin 2)), Function.Injective P ∧
      (∀ (y' : Fin 2 → ℝ) (z' : Matrix (Fin 2) (Fin 2) ℝ) (u' v' : Fin 2 → ℝ),
        IsBepLpFeasible (pointDistMatrix P) (centerWeights 2) 1 y' z' u' v' →
          0 ≤ bepObj u' v') ∧
      (∀ B : ℝ, ∃ (y : Fin 2 → ℝ) (z : Matrix (Fin 2) (Fin 2) ℝ) (t : Fin 2 → ℝ)
          (q : Matrix (Fin 2) (Fin 2) ℝ),
        IsBinaryVec y ∧ IsBinaryMat z ∧ IsLocAllocConstraints 1 y z ∧
          (∀ i s : Fin 2, assignedCost (pointDistMatrix P) z i - t s ≤ q i s) ∧
          otObj (centerWeights 2) t q < B) := by
  let P : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then 0 else EuclideanSpace.single 0 1
  have hP_inj : Function.Injective P := fun i j hij ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hij
    fin_cases i <;> fin_cases j <;> simp [P] at h0 ⊢
  refine ⟨P, hP_inj, ?_, ?_⟩
  · intro y' z' u' v' hfeas
    have h0 : 0 ≤ orderedMedianVec (centerWeights 2) (assignedCost (pointDistMatrix P) z') :=
      orderedMedianVec_nonneg (centerWeights_nonneg 2) fun i ↦
        assignedCost_nonneg (pointDistMatrix_nonneg P) (fun a b ↦ (hfeas.2.1 a b).1) i
    exact h0.trans (orderedMedianVec_le_bepObj hfeas.2.2.2)
  · intro B
    let d : Matrix (Fin 2) (Fin 2) ℝ := pointDistMatrix P
    let y : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    let z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let M : ℝ := max 0 (assignedCost d z 0 + assignedCost d z 1 - B + 1)
    let t : Fin 2 → ℝ := fun _ ↦ M
    let q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i s ↦ assignedCost d z i - t s
    refine ⟨y, z, t, q, fun j ↦ by fin_cases j <;> simp [y],
      fun _ j ↦ by fin_cases j <;> simp [z],
      ⟨fun _ ↦ by simp [z], fun _ j ↦ by fin_cases j <;> simp [y, z], by simp [y]⟩,
      fun _ _ ↦ le_rfl, ?_⟩
    have hdw0 : deltaWeight (centerWeights 2) 0 = 1 := by
      rw [deltaWeight_of_lt (centerWeights 2) (by decide : (0 : ℕ) + 1 < 2)]
      simp [centerWeights_apply]
    have hdw1 : deltaWeight (centerWeights 2) 1 = 0 := by
      simpa [centerWeights_apply] using deltaWeight_last (m := 2) (centerWeights 2)
    have hot : otObj (centerWeights 2) t q = assignedCost d z 0 + assignedCost d z 1 - M := by
      rw [otObj_def, Fin.sum_univ_two, hdw0, hdw1]
      simp [Fin.sum_univ_two, t, q]; ring
    linarith [le_max_right (0 : ℝ) (assignedCost d z 0 + assignedCost d z 1 - B + 1)]

end OtFormulation

end Papers.arxiv_2510_09166
