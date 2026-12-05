module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Learning-Augmented Permutation Optimization

Formalizes the foundational definitions of Bampis, Escoffier, Fotakis, Patsilinakos, and Xefteris,
*Polynomial Time Learning-Augmented Algorithms for NP-hard Permutation Problems*
(`arXiv:2502.00841`), Sections 2.1 and 3:

* Noisy pairwise comparison queries (`QueryMatrix`) and the probabilistic prediction model
  (`IsNoisyPredictionModel`, `def:pred`).
* Agreement score (`score`, `eq:score`) and `s`-optimality (`IsSOptimal`) for Noisy Sorting
  Without Resampling (NSWR).
* Permutation optimization objectives, `k`-closeness (`IsKClose`), position displacement
  (`posDisplacement`), and `k`-position-enhanced instances (`IsKPositionEnhancedMin`,
  `IsKPositionEnhancedMax`).
* Subpermutations (`subperm`), prefix/middle/suffix index sets (`leftSet`, `midSet`, `rightSet`),
  the decomposition property (`Decomposition`, `IsDecomposable`, `def:decomp`), and
  `c`-locality (`CLocal`, `CLocalPosIndep`, `IsCLocal`, `def:c-local`).

We index elements and positions by `Fin n` (`0`-indexed). A permutation `σ : Equiv.Perm (Fin n)`
represents the ordering `(a_{σ 0}, a_{σ 1}, ..., a_{σ (n - 1)})`, so `σ i` is the element placed
at position `i` and `σ.symm x` is the position of element `x`.
-/

public section

namespace Papers.arxiv_2502_00841

open Finset

/-! ### Pairwise Prediction Queries and NSWR Score (`def:pred`, `eq:score`) -/

/-- A table of antisymmetric `{-1, 1}` pairwise prediction queries on `n` elements (`def:pred`).
Entry `val i j` represents `q(a_i, a_j) ∈ {-1, 1}` for `i ≠ j`, with `val i j = -val j i`. -/
@[ext]
structure QueryMatrix (n : ℕ) where
  /-- Pairwise comparison outcome `q(a_i, a_j)`. -/
  val : Fin n → Fin n → ℤ
  /-- Antisymmetry `q(a_i, a_j) = -q(a_j, a_i)`. -/
  antisymm : ∀ i j, val i j = -val j i
  /-- Off-diagonal queries take values in `{-1, 1}`. -/
  pm_one : ∀ i j, i ≠ j → val i j = 1 ∨ val i j = -1

namespace QueryMatrix

variable {n : ℕ}

/-- Every diagonal entry of an antisymmetric query matrix is `0`. -/
@[simp]
theorem val_self (q : QueryMatrix n) (i : Fin n) : q.val i i = 0 := by
  have h := q.antisymm i i
  omega

/-- Every entry of a query matrix lies in `[-1, 1]`. -/
theorem abs_val_le_one (q : QueryMatrix n) (i j : Fin n) : |q.val i j| ≤ 1 := by
  by_cases h : i = j
  · subst h; simp
  · rcases q.pm_one i j h with h1 | h1 <;> simp [h1]

/-- Real cast of every query entry lies in `Set.Icc (-1 : ℝ) 1`. -/
theorem val_cast_mem_Icc (q : QueryMatrix n) (i j : Fin n) :
    (q.val i j : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := q.abs_val_le_one i j
  rw [abs_le] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- For distinct indices, `q.val i j ≠ 1` if and only if `q.val i j = -1`. -/
theorem val_ne_one_iff (q : QueryMatrix n) {i j : Fin n} (hij : i ≠ j) :
    q.val i j ≠ 1 ↔ q.val i j = -1 := by
  rcases q.pm_one i j hij with h | h <;> simp [h]

/-- Relabel the elements of a query matrix by a permutation `σ`, setting
`(relabel σ q).val i j = q.val (σ i) (σ j)`. -/
def relabel (σ : Equiv.Perm (Fin n)) (q : QueryMatrix n) : QueryMatrix n where
  val i j := q.val (σ i) (σ j)
  antisymm i j := q.antisymm (σ i) (σ j)
  pm_one i j hij := q.pm_one (σ i) (σ j) (fun h ↦ hij (σ.injective h))

@[simp]
theorem relabel_val (σ : Equiv.Perm (Fin n)) (q : QueryMatrix n) (i j : Fin n) :
    (q.relabel σ).val i j = q.val (σ i) (σ j) := by
  rfl

end QueryMatrix

/-- The probabilistic prediction model (`def:pred`, `arXiv:2502.00841` Section 2.1):
relative to a hidden permutation `σStar : Equiv.Perm (Fin n)` and bias `ε ∈ (0, 1/2)`,
for each `i < j` the query `q(a_{σStar i}, a_{σStar j})` equals `1` with probability at least
`1 / 2 + ε`, and all upper-triangular queries `{q(a_ℓ, a_t) : ℓ < t}` are mutually independent. -/
structure IsNoisyPredictionModel {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : MeasureTheory.Measure Ω) (σStar : Equiv.Perm (Fin n)) (ε : ℝ)
    (q : Ω → QueryMatrix n) : Prop where
  /-- The underlying measure is a probability measure. -/
  isProb : MeasureTheory.IsProbabilityMeasure μ
  /-- The bias `ε` is strictly positive. -/
  eps_pos : 0 < ε
  /-- The bias `ε` is strictly less than `1 / 2`. -/
  eps_lt_half : ε < 1 / 2
  /-- Each query entry is measurable. -/
  measurable_entry : ∀ i j : Fin n, Measurable fun ω ↦ (q ω).val i j
  /-- Each correctly ordered pair agrees with `σStar` with probability at least `1 / 2 + ε`. -/
  prob_correct : ∀ i j : Fin n, i < j →
    (1 : ℝ) / 2 + ε ≤ μ.real {ω | (q ω).val (σStar i) (σStar j) = 1}
  /-- The queries `{q(a_ℓ, a_t) : ℓ < t}` are mutually independent. -/
  indep : ProbabilityTheory.iIndepFun
    (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ fun ω ↦ (q ω).val p.1.1 p.1.2) μ

/-- The agreement score `s_q(π) = ∑_{i < j} q(a_{π i}, a_{π j})` (`eq:score`). -/
def score {n : ℕ} (q : QueryMatrix n) (π : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n with i < j, q.val (π i) (π j)

/-- Sum formula for `score q π`. -/
theorem score_eq_sum {n : ℕ} (q : QueryMatrix n) (π : Equiv.Perm (Fin n)) :
    score q π = ∑ i : Fin n, ∑ j : Fin n with i < j, q.val (π i) (π j) := by
  rfl

/-- A permutation `π` is `s`-optimal for `q` if it maximizes `score q` over all permutations. -/
def IsSOptimal {n : ℕ} (q : QueryMatrix n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Equiv.Perm (Fin n), score q τ ≤ score q π

/-- Characterization of `IsSOptimal`. -/
theorem isSOptimal_iff {n : ℕ} {q : QueryMatrix n} {π : Equiv.Perm (Fin n)} :
    IsSOptimal q π ↔ ∀ τ : Equiv.Perm (Fin n), score q τ ≤ score q π := by
  rfl

/-- Applying `IsSOptimal` to any competing permutation `τ`. -/
theorem IsSOptimal.le {n : ℕ} {q : QueryMatrix n} {π : Equiv.Perm (Fin n)}
    (h : IsSOptimal q π) (τ : Equiv.Perm (Fin n)) : score q τ ≤ score q π := by
  exact h τ

/-- Relabeling the query matrix by `σ` shifts `score` by left multiplication `σ * π`. -/
theorem score_relabel {n : ℕ} (q : QueryMatrix n) (σ π : Equiv.Perm (Fin n)) :
    score (q.relabel σ) π = score q (σ * π) := by
  simp only [score, QueryMatrix.relabel_val, Equiv.Perm.mul_apply]

/-- `π` is `s`-optimal for `q.relabel σ` if and only if `σ * π` is `s`-optimal for `q`. -/
theorem isSOptimal_relabel_iff {n : ℕ} (q : QueryMatrix n) (σ π : Equiv.Perm (Fin n)) :
    IsSOptimal (q.relabel σ) π ↔ IsSOptimal q (σ * π) := by
  constructor
  · intro h τ
    have h1 := h (σ.symm * τ)
    have hcancel : σ * (σ.symm * τ) = τ := by
      ext i
      simp
    rw [score_relabel, score_relabel, hcancel] at h1
    exact h1
  · intro h τ
    rw [score_relabel, score_relabel]
    exact h (σ * τ)

/-- Every finite query matrix admits at least one `s`-optimal permutation. -/
theorem exists_isSOptimal {n : ℕ} (q : QueryMatrix n) :
    ∃ π : Equiv.Perm (Fin n), IsSOptimal q π := by
  obtain ⟨π, -, hmax⟩ := Finset.exists_max_image Finset.univ (score q) Finset.univ_nonempty
  exact ⟨π, fun τ ↦ hmax τ (Finset.mem_univ τ)⟩

/-- Express `score q π` as a sum over ordered index pairs `(i, j)` with `i < j`. -/
theorem score_eq_sum_lt {n : ℕ} (q : QueryMatrix n) (π : Equiv.Perm (Fin n)) :
    score q π =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
        q.val (π p.1) (π p.2) := by
  classical
  rw [score, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]

/-- The set of inverted element pairs `(a, b)` of a permutation `π`: pairs with `a < b`
such that `b` precedes `a` in `π` (`π.symm b < π.symm a`). -/
def inversions {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ π.symm p.2 < π.symm p.1

/-- Membership characterization of `inversions π`. -/
theorem mem_inversions {n : ℕ} {π : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ inversions π ↔ p.1 < p.2 ∧ π.symm p.2 < π.symm p.1 := by
  simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `score q 1 - score q π` equals twice the sum of `q(a, b)` over all inverted pairs `(a, b)`
of `π`. -/
theorem score_one_sub_score {n : ℕ} (q : QueryMatrix n) (π : Equiv.Perm (Fin n)) :
    score q 1 - score q π = 2 * ∑ p ∈ inversions π, q.val p.1 p.2 := by
  classical
  set S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  have h1 : score q 1 = ∑ p ∈ S, q.val p.1 p.2 := by
    simpa only [Equiv.Perm.coe_one, id_eq] using score_eq_sum_lt q 1
  have h2 : score q π =
      ∑ p ∈ S, if π.symm p.1 < π.symm p.2 then q.val p.1 p.2 else -q.val p.1 p.2 := by
    rw [score_eq_sum_lt]
    refine Finset.sum_bij
      (fun p _ ↦ if π p.1 < π p.2 then (π p.1, π p.2) else (π p.2, π p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hne : π p.1 ≠ π p.2 := fun h ↦ hp.ne (π.injective h)
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      split_ifs at heq with h₁ h₂ h₂
      · obtain ⟨ha, hb⟩ := Prod.mk.inj heq
        exact Prod.ext (π.injective ha) (π.injective hb)
      · obtain ⟨ha, hb⟩ := Prod.mk.inj heq
        have h1' : p₁.1 = p₂.2 := π.injective ha
        have h2' : p₁.2 = p₂.1 := π.injective hb
        omega
      · obtain ⟨ha, hb⟩ := Prod.mk.inj heq
        have h1' : p₁.2 = p₂.1 := π.injective ha
        have h2' : p₁.1 = p₂.2 := π.injective hb
        omega
      · obtain ⟨ha, hb⟩ := Prod.mk.inj heq
        exact Prod.ext (π.injective hb) (π.injective ha)
    · intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      by_cases hlt : π.symm r.1 < π.symm r.2
      · refine ⟨(π.symm r.1, π.symm r.2), ?_, ?_⟩
        · simp [hlt]
        · simp [hr]
      · have hne : π.symm r.1 ≠ π.symm r.2 := fun h ↦ hr.ne (π.symm.injective h)
        have hgt : π.symm r.2 < π.symm r.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        refine ⟨(π.symm r.2, π.symm r.1), ?_, ?_⟩
        · simp [hgt]
        · have hnot : ¬ r.2 < r.1 := not_lt.mpr hr.le
          simp [hnot]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_cases hlt : π p.1 < π p.2
      · simp only [hlt, ↓reduceIte, Equiv.symm_apply_apply, hp]
      · have hnot : ¬ p.2 < p.1 := not_lt.mpr hp.le
        simp only [hlt, ↓reduceIte, Equiv.symm_apply_apply, hnot]
        exact q.antisymm (π p.1) (π p.2)
  have hinv : inversions π = S.filter (fun p ↦ π.symm p.2 < π.symm p.1) := by
    ext p
    simp [inversions, S]
  rw [h1, h2, ← Finset.sum_sub_distrib, hinv, Finset.sum_filter (s := S), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hne : π.symm p.1 ≠ π.symm p.2 := fun h ↦ hp.ne (π.symm.injective h)
  by_cases hlt : π.symm p.1 < π.symm p.2
  · have hnot : ¬ π.symm p.2 < π.symm p.1 := not_lt.mpr hlt.le
    simp [hlt, hnot]
  · have hgt : π.symm p.2 < π.symm p.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    simp only [hlt, ↓reduceIte, hgt]
    ring

/-- For an `s`-optimal permutation `π`, the sum of `q(a, b)` over its inversions is at most `0`. -/
theorem sum_inversions_le_zero_of_isSOptimal {n : ℕ} {q : QueryMatrix n}
    {π : Equiv.Perm (Fin n)} (hopt : IsSOptimal q π) :
    ∑ p ∈ inversions π, q.val p.1 p.2 ≤ 0 := by
  have h := score_one_sub_score q π
  have hle : score q 1 ≤ score q π := hopt 1
  omega

/-! ### Optimality, `k`-Closeness, and Position Enhancement -/

/-- `σ` is a global minimizer of objective `f`. -/
def IsOptimalMin {n : ℕ} {α : Type*} [LE α]
    (f : Equiv.Perm (Fin n) → α) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Equiv.Perm (Fin n), f σ ≤ f τ

/-- Characterization of `IsOptimalMin`. -/
theorem isOptimalMin_iff {n : ℕ} {α : Type*} [LE α]
    {f : Equiv.Perm (Fin n) → α} {σ : Equiv.Perm (Fin n)} :
    IsOptimalMin f σ ↔ ∀ τ : Equiv.Perm (Fin n), f σ ≤ f τ := by
  rfl

/-- Applying `IsOptimalMin` to a competing permutation `τ`. -/
theorem IsOptimalMin.le {n : ℕ} {α : Type*} [LE α]
    {f : Equiv.Perm (Fin n) → α} {σ : Equiv.Perm (Fin n)}
    (h : IsOptimalMin f σ) (τ : Equiv.Perm (Fin n)) : f σ ≤ f τ := by
  exact h τ

/-- `σ` is a global maximizer of objective `f`. -/
def IsOptimalMax {n : ℕ} {α : Type*} [LE α]
    (f : Equiv.Perm (Fin n) → α) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Equiv.Perm (Fin n), f τ ≤ f σ

/-- Characterization of `IsOptimalMax`. -/
theorem isOptimalMax_iff {n : ℕ} {α : Type*} [LE α]
    {f : Equiv.Perm (Fin n) → α} {σ : Equiv.Perm (Fin n)} :
    IsOptimalMax f σ ↔ ∀ τ : Equiv.Perm (Fin n), f τ ≤ f σ := by
  rfl

/-- Applying `IsOptimalMax` to a competing permutation `τ`. -/
theorem IsOptimalMax.ge {n : ℕ} {α : Type*} [LE α]
    {f : Equiv.Perm (Fin n) → α} {σ : Equiv.Perm (Fin n)}
    (h : IsOptimalMax f σ) (τ : Equiv.Perm (Fin n)) : f τ ≤ f σ := by
  exact h τ

/-- Maximization of `f` is equivalent to minimization of `OrderDual.toDual ∘ f`. -/
theorem isOptimalMax_iff_isOptimalMin_dual {n : ℕ} {α : Type*} [LE α]
    (f : Equiv.Perm (Fin n) → α) (σ : Equiv.Perm (Fin n)) :
    IsOptimalMax f σ ↔ IsOptimalMin (fun τ ↦ OrderDual.toDual (f τ)) σ := by
  rfl

/-- A permutation `σ` is `k`-close to the identity ordering if `|σ(i) - i| ≤ k` for every `i`. -/
def IsKClose {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, Int.natAbs ((σ i : ℤ) - (i : ℤ)) ≤ k

/-- Characterization of `IsKClose`. -/
theorem isKClose_iff {n : ℕ} {k : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsKClose k σ ↔ ∀ i : Fin n, Int.natAbs ((σ i : ℤ) - (i : ℤ)) ≤ k := by
  rfl

/-- Pointwise displacement bound from `IsKClose`. -/
theorem IsKClose.apply {n : ℕ} {k : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsKClose k σ) (i : Fin n) : Int.natAbs ((σ i : ℤ) - (i : ℤ)) ≤ k := by
  exact h i

/-- `IsKClose k` is invariant under inversion of permutations:
`|σ(i) - i| ≤ k` for all `i` iff `|σ⁻¹(x) - x| ≤ k` for all `x`. -/
theorem isKClose_symm_iff {n : ℕ} {k : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsKClose k σ.symm ↔ IsKClose k σ := by
  constructor
  · intro h i
    have hi := h (σ i)
    rw [Equiv.symm_apply_apply] at hi
    rwa [← Int.natAbs_neg, neg_sub] at hi
  · intro h x
    have hx := h (σ.symm x)
    rw [Equiv.apply_symm_apply] at hx
    rwa [← Int.natAbs_neg, neg_sub] at hx

/-- The identity permutation is `k`-close for every `k`. -/
theorem isKClose_one {n : ℕ} (k : ℕ) : IsKClose k (1 : Equiv.Perm (Fin n)) := by
  intro i
  simp

/-- Monotonicity of `IsKClose` in the displacement bound `k`. -/
theorem IsKClose.mono {n : ℕ} {k₁ k₂ : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsKClose k₁ σ) (hle : k₁ ≤ k₂) : IsKClose k₂ σ :=
  fun i ↦ (h i).trans hle

/-- Every permutation of `Fin n` is `n`-close to the identity. -/
theorem isKClose_self_len {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsKClose n σ := by
  intro i
  have h1 : (σ i).val < n := (σ i).isLt
  have h2 : i.val < n := i.isLt
  omega

/-- The maximum position displacement `max_x |σ⁻¹(x) - π⁻¹(x)|` between two orderings `σ` and `π`.
In rank notation (where `rank_σ(x) = σ.symm x` is the position of element `x`), this equals
`max_x |rank_σ(x) - rank_π(x)|`, matching Braverman–Mossel and Lemma 1 (`lemma:polytime`). -/
def posDisplacement {n : ℕ} (σ π : Equiv.Perm (Fin n)) : ℕ :=
  Finset.univ.sup fun x : Fin n ↦ Int.natAbs ((σ.symm x : ℤ) - (π.symm x : ℤ))

/-- `posDisplacement σ π ≤ k` if and only if for every element `x`, `|σ⁻¹(x) - π⁻¹(x)| ≤ k`. -/
theorem posDisplacement_le_iff {n : ℕ} {σ π : Equiv.Perm (Fin n)} {k : ℕ} :
    posDisplacement σ π ≤ k ↔ ∀ x : Fin n, Int.natAbs ((σ.symm x : ℤ) - (π.symm x : ℤ)) ≤ k := by
  simp only [posDisplacement, Finset.sup_le_iff, Finset.mem_univ, forall_const]

/-- Pointwise bound: every element's displacement is at most `posDisplacement σ π`. -/
theorem abs_sub_le_posDisplacement {n : ℕ} (σ π : Equiv.Perm (Fin n)) (x : Fin n) :
    Int.natAbs ((σ.symm x : ℤ) - (π.symm x : ℤ)) ≤ posDisplacement σ π :=
  posDisplacement_le_iff.mp le_rfl x

/-- Trivial upper bound `posDisplacement σ π ≤ n`. -/
theorem posDisplacement_le_self_len {n : ℕ} (σ π : Equiv.Perm (Fin n)) :
    posDisplacement σ π ≤ n := by
  rw [posDisplacement_le_iff]
  intro x
  have h1 := (σ.symm x).isLt
  have h2 := (π.symm x).isLt
  omega

/-- For `n > 0`, `posDisplacement σ π` is attained by some element `x : Fin n`. -/
theorem exists_eq_posDisplacement {n : ℕ} (hn : 0 < n) (σ π : Equiv.Perm (Fin n)) :
    ∃ x : Fin n, Int.natAbs ((σ.symm x : ℤ) - (π.symm x : ℤ)) = posDisplacement σ π := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun y : Fin n ↦ Int.natAbs ((σ.symm y : ℤ) - (π.symm y : ℤ)))
  exact ⟨x, hx.symm⟩

/-- `posDisplacement σ π ≤ k` if and only if the reindexed permutation `π.symm * σ` is `k`-close
to the identity (formalizing the equivalence in the proof of Lemma 1, `lemma:polytime`). -/
theorem posDisplacement_le_iff_isKClose {n : ℕ} {σ π : Equiv.Perm (Fin n)} {k : ℕ} :
    posDisplacement σ π ≤ k ↔ IsKClose k (π.symm * σ) := by
  rw [posDisplacement_le_iff]
  constructor
  · intro h i
    have hi := h (σ i)
    rw [Equiv.symm_apply_apply] at hi
    rw [Equiv.Perm.mul_apply, ← Int.natAbs_neg, neg_sub]
    exact hi
  · intro h x
    have hx := h (σ.symm x)
    rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at hx
    rwa [← Int.natAbs_neg, neg_sub] at hx

/-- Symmetry of position displacement. -/
theorem posDisplacement_comm {n : ℕ} (σ π : Equiv.Perm (Fin n)) :
    posDisplacement σ π = posDisplacement π σ := by
  unfold posDisplacement
  congr 1
  ext x
  rw [← Int.natAbs_neg, neg_sub]

/-- Triangle inequality for position displacement. -/
theorem posDisplacement_triangle {n : ℕ} (σ τ π : Equiv.Perm (Fin n)) :
    posDisplacement σ π ≤ posDisplacement σ τ + posDisplacement τ π := by
  rw [posDisplacement_le_iff]
  intro x
  have h1 : Int.natAbs ((σ.symm x : ℤ) - (τ.symm x : ℤ)) ≤ posDisplacement σ τ :=
    posDisplacement_le_iff.mp le_rfl x
  have h2 : Int.natAbs ((τ.symm x : ℤ) - (π.symm x : ℤ)) ≤ posDisplacement τ π :=
    posDisplacement_le_iff.mp le_rfl x
  have htri : (σ.symm x : ℤ) - (π.symm x : ℤ) =
      ((σ.symm x : ℤ) - (τ.symm x : ℤ)) + ((τ.symm x : ℤ) - (π.symm x : ℤ)) := by ring
  rw [htri]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)

/-- Left-invariance of position displacement under relabeling of elements. -/
theorem posDisplacement_mul_left {n : ℕ} (ρ σ π : Equiv.Perm (Fin n)) :
    posDisplacement (ρ * σ) (ρ * π) = posDisplacement σ π := by
  have hsymm : ∀ (τ : Equiv.Perm (Fin n)) (x : Fin n), (ρ * τ).symm x = τ.symm (ρ.symm x) := by
    intro τ x
    apply (ρ * τ).injective
    simp
  apply le_antisymm <;> rw [posDisplacement_le_iff] <;> intro x
  · have h := posDisplacement_le_iff.mp (le_rfl : posDisplacement σ π ≤ posDisplacement σ π)
      (ρ.symm x)
    rwa [hsymm σ x, hsymm π x]
  · have h := posDisplacement_le_iff.mp
      (le_rfl : posDisplacement (ρ * σ) (ρ * π) ≤ posDisplacement (ρ * σ) (ρ * π)) (ρ x)
    simpa only [hsymm σ (ρ x), hsymm π (ρ x), Equiv.symm_apply_apply] using h

/-- A minimization permutation problem `f` is `k`-position enhanced if it admits a global
minimizer `σ*` with `|σ*(i) - i| ≤ k` for all `i` (Definition 3, Section 2.1). -/
def IsKPositionEnhancedMin {n : ℕ} {α : Type*} [LE α]
    (f : Equiv.Perm (Fin n) → α) (k : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), IsOptimalMin f σ ∧ IsKClose k σ

/-- Characterization of `IsKPositionEnhancedMin`. -/
theorem isKPositionEnhancedMin_iff {n : ℕ} {α : Type*} [LE α]
    {f : Equiv.Perm (Fin n) → α} {k : ℕ} :
    IsKPositionEnhancedMin f k ↔ ∃ σ : Equiv.Perm (Fin n), IsOptimalMin f σ ∧ IsKClose k σ := by
  rfl

/-- A maximization permutation problem `f` is `k`-position enhanced if it admits a global
maximizer `σ*` with `|σ*(i) - i| ≤ k` for all `i` (Definition 3, Section 2.1). -/
def IsKPositionEnhancedMax {n : ℕ} {α : Type*} [LE α]
    (f : Equiv.Perm (Fin n) → α) (k : ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), IsOptimalMax f σ ∧ IsKClose k σ

/-- Characterization of `IsKPositionEnhancedMax`. -/
theorem isKPositionEnhancedMax_iff {n : ℕ} {α : Type*} [LE α]
    {f : Equiv.Perm (Fin n) → α} {k : ℕ} :
    IsKPositionEnhancedMax f k ↔ ∃ σ : Equiv.Perm (Fin n), IsOptimalMax f σ ∧ IsKClose k σ := by
  rfl

/-! ### Subpermutations, Interval Sets, Decomposability, and `c`-Locality -/

/-- The subpermutation `σ(i, j)` of `σ` restricted to positions `t ∈ [i, j]` (`0`-indexed). -/
def subperm {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : ℕ) : List (Fin n) :=
  ((List.finRange n).filter fun t : Fin n ↦ decide (i ≤ t.val ∧ t.val ≤ j)).map σ

/-- The set `L_σ(i - 1)` of elements placed strictly to the left of position `i`. -/
def leftSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ (σ.symm x).val < i

/-- The set `R_σ(j + 1)` of elements placed strictly to the right of position `j`. -/
def rightSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ j < (σ.symm x).val

/-- The set `S_σ(i, j)` of elements placed in positions `[i, j]`. -/
def midSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ i ≤ (σ.symm x).val ∧ (σ.symm x).val ≤ j

/-- No elements lie strictly before position `0`. -/
@[simp]
theorem leftSet_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : leftSet σ 0 = ∅ := by
  ext x
  simp [leftSet]

/-- No elements lie strictly after position `n - 1`. -/
@[simp]
theorem rightSet_pred {n : ℕ} (σ : Equiv.Perm (Fin n)) : rightSet σ (n - 1) = ∅ := by
  ext x
  simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_lt]
  have hx := (σ.symm x).isLt
  omega

/-- Membership in `leftSet σ i`. -/
theorem mem_leftSet {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : ℕ} {x : Fin n} :
    x ∈ leftSet σ i ↔ (σ.symm x).val < i := by
  simp [leftSet]

/-- Membership in `rightSet σ j`. -/
theorem mem_rightSet {n : ℕ} {σ : Equiv.Perm (Fin n)} {j : ℕ} {x : Fin n} :
    x ∈ rightSet σ j ↔ j < (σ.symm x).val := by
  simp [rightSet]

/-- Membership in `midSet σ i j`. -/
theorem mem_midSet {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j : ℕ} {x : Fin n} :
    x ∈ midSet σ i j ↔ i ≤ (σ.symm x).val ∧ (σ.symm x).val ≤ j := by
  simp [midSet]

/-- Membership in `subperm σ i j` coincides with membership in `midSet σ i j`. -/
theorem mem_subperm {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j : ℕ} {x : Fin n} :
    x ∈ subperm σ i j ↔ i ≤ (σ.symm x).val ∧ (σ.symm x).val ≤ j := by
  simp only [subperm, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa only [Equiv.symm_apply_apply] using ht
  · intro hx
    exact ⟨σ.symm x, hx, Equiv.apply_symm_apply σ x⟩

/-- Every subpermutation has no duplicate elements. -/
theorem subperm_nodup {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : ℕ) :
    (subperm σ i j).Nodup :=
  ((List.nodup_finRange n).filter _).map σ.injective

/-- Converting `subperm σ i j` to a `Finset` yields `midSet σ i j`. -/
theorem subperm_toFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : ℕ) :
    (subperm σ i j).toFinset = midSet σ i j := by
  ext x
  simp [mem_subperm, mem_midSet]

/-- On the full range `[0, n - 1]`, `subperm σ 0 (n - 1)` lists all elements in `σ`-order. -/
theorem subperm_full {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    subperm σ 0 (n - 1) = (List.finRange n).map σ := by
  unfold subperm
  congr 1
  rw [List.filter_eq_self]
  intro t _
  have ht := t.isLt
  simp only [decide_eq_true_eq]
  omega

/-- Auxiliary lemma: filtering `List.finRange n` by `i ≤ t ≤ j` splits at `s` when `i ≤ s + 1`
and `s ≤ j`. -/
private theorem finRange_filter_split (n i s j : ℕ) (his : i ≤ s + 1) (hsj : s ≤ j) :
    (List.finRange n).filter (fun t : Fin n ↦ decide (i ≤ t.val ∧ t.val ≤ j)) =
      (List.finRange n).filter (fun t : Fin n ↦ decide (i ≤ t.val ∧ t.val ≤ s)) ++
      (List.finRange n).filter (fun t : Fin n ↦ decide (s + 1 ≤ t.val ∧ t.val ≤ j)) := by
  have hsorted : ∀ l : List (Fin n), l.Pairwise (· < ·) →
      l.filter (fun t ↦ decide (i ≤ t.val ∧ t.val ≤ j)) =
      l.filter (fun t ↦ decide (i ≤ t.val ∧ t.val ≤ s)) ++
      l.filter (fun t ↦ decide (s + 1 ≤ t.val ∧ t.val ≤ j)) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.pairwise_cons] at hl
      have htl := ih hl.2
      simp only [List.filter_cons]
      by_cases ha_le : a.val ≤ s
      · by_cases ha_ge : i ≤ a.val
        · have h1 : decide (i ≤ a.val ∧ a.val ≤ j) = true := by simp; omega
          have h2 : decide (i ≤ a.val ∧ a.val ≤ s) = true := by simp; omega
          have h3 : decide (s + 1 ≤ a.val ∧ a.val ≤ j) = false := by simp; omega
          rw [h1, h2, h3, htl]
          rfl
        · have h1 : decide (i ≤ a.val ∧ a.val ≤ j) = false := by simp; omega
          have h2 : decide (i ≤ a.val ∧ a.val ≤ s) = false := by simp; omega
          have h3 : decide (s + 1 ≤ a.val ∧ a.val ≤ j) = false := by simp; omega
          rw [h1, h2, h3, htl]
          rfl
      · have hzero : tl.filter (fun t : Fin n ↦ decide (i ≤ t.val ∧ t.val ≤ s)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have hab : a.val < b.val := hl.1 b hb
          simp only [decide_eq_true_eq]
          omega
        by_cases ha_j : a.val ≤ j
        · have h1 : decide (i ≤ a.val ∧ a.val ≤ j) = true := by simp; omega
          have h2 : decide (i ≤ a.val ∧ a.val ≤ s) = false := by simp; omega
          have h3 : decide (s + 1 ≤ a.val ∧ a.val ≤ j) = true := by simp; omega
          rw [h1, h2, h3, htl, hzero]
          rfl
        · have h1 : decide (i ≤ a.val ∧ a.val ≤ j) = false := by simp; omega
          have h2 : decide (i ≤ a.val ∧ a.val ≤ s) = false := by simp; omega
          have h3 : decide (s + 1 ≤ a.val ∧ a.val ≤ j) = false := by simp; omega
          rw [h1, h2, h3, htl]
          rfl
  exact hsorted (List.finRange n) (List.pairwise_lt_finRange n)

/-- Splitting a subpermutation `σ(i, j)` at `s` (`i ≤ s + 1`, `s ≤ j`) concatenates
`σ(i, s)` and `σ(s + 1, j)`. -/
theorem subperm_split {n : ℕ} (σ : Equiv.Perm (Fin n)) {i s j : ℕ}
    (his : i ≤ s + 1) (hsj : s ≤ j) :
    subperm σ i j = subperm σ i s ++ subperm σ (s + 1) j := by
  unfold subperm
  rw [← List.map_append, finRange_filter_split n i s j his hsj]

/-- Explicit `ofFn` formula for `subperm σ i j` when `i ≤ j < n`. -/
theorem subperm_eq_ofFn {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : ℕ} (hij : i ≤ j) (hjn : j < n) :
    subperm σ i j = List.ofFn (fun t : Fin (j + 1 - i) ↦ σ ⟨i + t.val, by omega⟩) := by
  have hsub : (List.finRange n).filter (fun t : Fin n ↦ decide (i ≤ t.val ∧ t.val ≤ j)) =
      List.ofFn (fun t : Fin (j + 1 - i) ↦ (⟨i + t.val, by omega⟩ : Fin n)) := by
    have hnd1 : ((List.finRange n).filter
        (fun t : Fin n ↦ decide (i ≤ t.val ∧ t.val ≤ j))).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange n).filter _
    have hnd2 : (List.ofFn (fun t : Fin (j + 1 - i) ↦ (⟨i + t.val, by omega⟩ : Fin n))).Pairwise
        (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.getElem_ofFn, Fin.lt_def]
      omega
    have hperm : ((List.finRange n).filter
        (fun t : Fin n ↦ decide (i ≤ t.val ∧ t.val ≤ j))).Perm
        (List.ofFn (fun t : Fin (j + 1 - i) ↦ (⟨i + t.val, by omega⟩ : Fin n))) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
        (hnd2.imp fun h ↦ ne_of_lt h)]
      intro t
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn]
      constructor
      · intro ht
        refine ⟨⟨t.val - i, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨a, rfl⟩
        have ha : a.val < j + 1 - i := a.isLt
        exact ⟨Nat.le_add_right _ _, by dsimp only; omega⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ absurd (h₁.trans h₂) (lt_irrefl _)) hnd1 hnd2
  unfold subperm
  rw [hsub, List.map_ofFn]
  rfl

/-- Length of `subperm σ i j` for `i ≤ j < n`. -/
theorem subperm_length {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : ℕ} (hij : i ≤ j) (hjn : j < n) :
    (subperm σ i j).length = j + 1 - i := by
  rw [subperm_eq_ofFn σ hij hjn, List.length_ofFn]

/-- `getElem` of `subperm σ i j` for `i ≤ j < n`. -/
theorem subperm_getElem {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : ℕ} (hij : i ≤ j) (hjn : j < n)
    (t : ℕ) (ht : t < (subperm σ i j).length) :
    (subperm σ i j)[t] = σ ⟨i + t, by rw [subperm_length σ hij hjn] at ht; omega⟩ := by
  have ht' : t < j + 1 - i := by rwa [subperm_length σ hij hjn] at ht
  simp only [subperm_eq_ofFn σ hij hjn, List.getElem_ofFn]

/-- A singleton subpermutation `subperm σ i i` for `i < n` is `[σ ⟨i, hi⟩]`. -/
theorem subperm_singleton {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    subperm σ i i = [σ ⟨i, hi⟩] := by
  rw [subperm_eq_ofFn σ le_rfl hi]
  apply List.ext_getElem (by simp)
  intro t ht _
  have ht0 : t = 0 := by simp at ht; omega
  subst ht0
  simp

/-- A length-2 subpermutation `subperm σ i (i + 1)` for `i + 1 < n`. -/
theorem subperm_pair {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i + 1 < n) :
    subperm σ i (i + 1) = [σ ⟨i, by omega⟩, σ ⟨i + 1, hi⟩] := by
  rw [subperm_eq_ofFn σ (by omega) hi]
  apply List.ext_getElem (by simp; omega)
  intro t ht _
  have ht2 : t < 2 := by simp at ht; omega
  rcases t with _ | _ | t
  · simp
  · simp
  · omega

/-- `leftSet`, `midSet`, and `rightSet` partition `Finset.univ` for `i ≤ j + 1`. -/
theorem leftSet_union_midSet {n : ℕ} (σ : Equiv.Perm (Fin n)) {i s : ℕ} (his : i ≤ s + 1) :
    leftSet σ (s + 1) = leftSet σ i ∪ midSet σ i s := by
  ext x
  simp only [mem_leftSet, Finset.mem_union, mem_midSet]
  omega

/-- `midSet (s + 1) j` and `rightSet j` combine into `rightSet s` for `s ≤ j`. -/
theorem midSet_union_rightSet {n : ℕ} (σ : Equiv.Perm (Fin n)) {s j : ℕ} (hsj : s ≤ j) :
    rightSet σ s = midSet σ (s + 1) j ∪ rightSet σ j := by
  ext x
  simp only [mem_rightSet, Finset.mem_union, mem_midSet]
  omega

/-- `midSet σ i j` splits into `midSet σ i s ∪ midSet σ (s + 1) j` for `i ≤ s + 1` and `s ≤ j`. -/
theorem midSet_union_split {n : ℕ} (σ : Equiv.Perm (Fin n)) {i s j : ℕ}
    (his : i ≤ s + 1) (hsj : s ≤ j) :
    midSet σ i j = midSet σ i s ∪ midSet σ (s + 1) j := by
  ext x
  simp only [mem_midSet, Finset.mem_union]
  omega

/-- Cardinality of `leftSet σ i` for `i ≤ n`. -/
theorem card_leftSet {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : i ≤ n) :
    (leftSet σ i).card = i := by
  have h : leftSet σ i = (Finset.univ.filter fun t : Fin n ↦ t.val < i).image σ := by
    ext x
    simp only [mem_leftSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨σ.symm x, hx, Equiv.apply_symm_apply σ x⟩,
      by rintro ⟨t, ht, rfl⟩; simpa using ht⟩
  rw [h, Finset.card_image_of_injective _ σ.injective]
  have h2 : (Finset.univ.filter fun t : Fin n ↦ t.val < i) =
      (Finset.range i).attach.image fun x ↦ (⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hi⟩ :
        Fin n) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    exact ⟨fun ht ↦ ⟨t.val, ht, Fin.ext rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ha⟩
  rw [h2, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)

/-- Cardinality of `midSet σ i j` for `i ≤ j < n`. -/
theorem card_midSet {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : ℕ} (hij : i ≤ j) (hjn : j < n) :
    (midSet σ i j).card = j + 1 - i := by
  rw [← subperm_toFinset, List.toFinset_card_of_nodup (subperm_nodup σ i j),
    subperm_length σ hij hjn]

/-- Cardinality of `rightSet σ j` for `j < n`. -/
theorem card_rightSet {n : ℕ} (σ : Equiv.Perm (Fin n)) {j : ℕ} (hjn : j < n) :
    (rightSet σ j).card = n - 1 - j := by
  have hdisj : Disjoint (leftSet σ (j + 1)) (rightSet σ j) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_leftSet] at hx1
    rw [mem_rightSet] at hx2
    omega
  have hunion : leftSet σ (j + 1) ∪ rightSet σ j = Finset.univ := by
    ext x
    simp only [Finset.mem_union, mem_leftSet, mem_rightSet, Finset.mem_univ, iff_true]
    omega
  have hcard : (leftSet σ (j + 1)).card + (rightSet σ j).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hleft := card_leftSet σ (show j + 1 ≤ n by omega)
  omega

/-- The **decomposition property** (`def:decomp`, `arXiv:2502.00841` Section 3.1):
an objective `f : Equiv.Perm (Fin n) → α` is decomposable via `(g, h)` if
1. `f(σ) = g(0, n - 1, ∅, ∅, σ(0, n - 1))`, and
2. for every `i < s < j < n`, `g` on `[i, j]` splits as the sum of `g` on `[i, s]`, `g` on
   `[s + 1, j]`, and a set-only function `h(L_σ(i - 1), R_σ(j + 1), S_σ(i, s), S_σ(s + 1, j))`. -/
structure Decomposition {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Equiv.Perm (Fin n) → α) where
  /-- Subproblem objective `g(i, j, L, R, σ(i, j))`. -/
  g : ℕ → ℕ → Finset (Fin n) → Finset (Fin n) → List (Fin n) → α
  /-- Set-only combination term `h(L, R, S₁, S₂)` independent of element orderings. -/
  h : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → α
  /-- Full-problem representation (`def:decomp`, item 1). -/
  root_eq : ∀ σ : Equiv.Perm (Fin n), f σ = g 0 (n - 1) ∅ ∅ (subperm σ 0 (n - 1))
  /-- Subproblem split recurrence (`def:decomp`, item 2) for every `i < s < j < n`. -/
  split_eq : ∀ (σ : Equiv.Perm (Fin n)) (i s j : ℕ), i < s → s < j → j < n →
    g i j (leftSet σ i) (rightSet σ j) (subperm σ i j) =
      g i s (leftSet σ i) (rightSet σ s) (subperm σ i s) +
      g (s + 1) j (leftSet σ (s + 1)) (rightSet σ j) (subperm σ (s + 1) j) +
      h (leftSet σ i) (rightSet σ j) (midSet σ i s) (midSet σ (s + 1) j)

/-- A permutation objective `f` fulfills the decomposition property if a `Decomposition f`
exists. -/
def IsDecomposable {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : Equiv.Perm (Fin n) → α) : Prop :=
  Nonempty (Decomposition f)

/-- Construct `IsDecomposable f` from an explicit `Decomposition f`. -/
theorem IsDecomposable.of_decomposition {n : ℕ} {α : Type*} [AddCommMonoid α]
    {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) : IsDecomposable f := by
  exact ⟨d⟩

/-- Characterization of `IsDecomposable`. -/
theorem isDecomposable_iff {n : ℕ} {α : Type*} [AddCommMonoid α]
    {f : Equiv.Perm (Fin n) → α} : IsDecomposable f ↔ Nonempty (Decomposition f) := by
  rfl

/-- Dualizing a decomposition converts maximization problems into minimization problems over
`αᵒᵈ`. -/
def Decomposition.toDual {n : ℕ} {α : Type*} [AddCommMonoid α]
    {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) :
    Decomposition (fun σ ↦ OrderDual.toDual (f σ)) where
  g i j L R s := OrderDual.toDual (d.g i j L R s)
  h L R S₁ S₂ := OrderDual.toDual (d.h L R S₁ S₂)
  root_eq σ := congrArg OrderDual.toDual (d.root_eq σ)
  split_eq σ i s j his hsj hjn := congrArg OrderDual.toDual (d.split_eq σ i s j his hsj hjn)

/-- The `c`-local window `(σ(max(r - c, 0)), ..., σ(r))` ending at position `r` (`def:c-local`,
Footnote 1). -/
def localWindow {n : ℕ} (c : ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n) : List (Fin n) :=
  subperm σ (r.val - c) r.val

/-- Express `localWindow c σ r` as `subperm σ (r.val - c) r.val`. -/
theorem localWindow_eq_subperm {n : ℕ} (c : ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    localWindow c σ r = subperm σ (r.val - c) r.val := by
  rfl

/-- Length of `localWindow c σ r` is `min (r + 1) (c + 1)` (i.e., `r - (r - c) + 1`). -/
theorem localWindow_length {n : ℕ} (c : ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    (localWindow c σ r).length = r.val + 1 - (r.val - c) :=
  subperm_length σ (Nat.sub_le r.val c) r.isLt

/-- The **`c`-locality property** (`def:c-local`, `arXiv:2502.00841` Section 3.2):
an objective `f(σ)` decomposes as `∑ r, cost r (localWindow c σ r)`. Allowing `cost` to depend
on position `r` covers both position-independent `c`-local problems and position-dependent ones
such as Keyword Auctions with Externalities (via slot click-through rates `λ_r`) and start-pinned
TSP. -/
structure CLocal {n : ℕ} {α : Type*} [AddCommMonoid α]
    (c : ℕ) (f : Equiv.Perm (Fin n) → α) where
  /-- Cost of the local window ending at position `r`. -/
  cost : Fin n → List (Fin n) → α
  /-- Sum decomposition over all positions `r : Fin n`. -/
  sum_eq : ∀ σ : Equiv.Perm (Fin n), f σ = ∑ r : Fin n, cost r (localWindow c σ r)

/-- Position-independent `c`-locality, where `cost` depends only on the window elements. -/
structure CLocalPosIndep {n : ℕ} {α : Type*} [AddCommMonoid α]
    (c : ℕ) (f : Equiv.Perm (Fin n) → α) where
  /-- Position-independent local cost on the window `(σ(max(r-c, 0)), ..., σ(r))`. -/
  cost : List (Fin n) → α
  /-- Sum decomposition over all positions `r : Fin n`. -/
  sum_eq : ∀ σ : Equiv.Perm (Fin n), f σ = ∑ r : Fin n, cost (localWindow c σ r)

/-- Every position-independent `c`-local objective is `c`-local. -/
def CLocalPosIndep.toCLocal {n : ℕ} {α : Type*} [AddCommMonoid α] {c : ℕ}
    {f : Equiv.Perm (Fin n) → α} (h : CLocalPosIndep c f) : CLocal c f where
  cost _ w := h.cost w
  sum_eq := h.sum_eq

/-- Dualizing a `c`-local representation converts maximization into minimization over `αᵒᵈ`. -/
def CLocal.toDual {n : ℕ} {α : Type*} [AddCommMonoid α] {c : ℕ}
    {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) :
    CLocal c (fun σ ↦ OrderDual.toDual (f σ)) where
  cost r w := OrderDual.toDual (loc.cost r w)
  sum_eq σ := by
    rw [loc.sum_eq σ]
    rfl

/-- A permutation objective `f` is `c`-local if a `CLocal c f` representation exists. -/
def IsCLocal {n : ℕ} {α : Type*} [AddCommMonoid α]
    (c : ℕ) (f : Equiv.Perm (Fin n) → α) : Prop :=
  Nonempty (CLocal c f)

/-- Construct `IsCLocal c f` from an explicit `CLocal c f`. -/
theorem IsCLocal.of_cLocal {n : ℕ} {α : Type*} [AddCommMonoid α] {c : ℕ}
    {f : Equiv.Perm (Fin n) → α} (loc : CLocal c f) : IsCLocal c f := by
  exact ⟨loc⟩

/-- Characterization of `IsCLocal`. -/
theorem isCLocal_iff {n : ℕ} {α : Type*} [AddCommMonoid α] {c : ℕ}
    {f : Equiv.Perm (Fin n) → α} : IsCLocal c f ↔ Nonempty (CLocal c f) := by
  rfl

end Papers.arxiv_2502_00841
