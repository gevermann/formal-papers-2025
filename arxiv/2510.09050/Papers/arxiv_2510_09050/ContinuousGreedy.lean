module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Rajibul Islam, Suman Banerjee,
   "Multi-product Influence Maximization in Billboard Advertisement", arXiv:2510.09050,
   https://arxiv.org/abs/2510.09050. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multilinear Extension and Continuous Greedy Algorithm

Formalizes Section 2.3 (multilinear extension, `main.tex:160-167`) and Section 3.1
(Algorithm 1 `Algo:1` and Theorem `Th:CG`, `main.tex:231-260`, citing Feldman–Naor–Schwartz
2011) of Dildar Ali, Rajibul Islam, and Suman Banerjee, *Multi-product Influence Maximization in
Billboard Advertisement* (`arXiv:2510.09050`).

## Main definitions

* `unitCube`: the continuous relaxation cube `[0, 1]^α`.
* `indicatorVec`: characteristic vector `1_S ∈ {0, 1}^α`.
* `multilinearWeight`, `multilinearExt`: the multilinear extension
  `F(x) = ∑_{S ⊆ N} f(S) ∏_{i ∈ S} x_i ∏_{j ∉ S} (1 - x_j)` (`main.tex:164`).
* `bernoulliSubsetPMF`: independent Bernoulli subset distribution `Pr[i ∈ S] = x_i`
  (`main.tex:166`).
* `marginalVec`: `w_e(y) = F(y ⊔ 1_{e}) - F(y)` (`main.tex:167, 248`).
* `continuousGreedyStep`, `continuousGreedyLoop`, `IsContinuousGreedyTrace`: Algorithm 1
  (`Algo:1`, `main.tex:239-260`).

## Main results

* `sum_bernoulliSubsetPMF_mul_eq_multilinearExt`: `F(x) = E_{S ~ x}[f(S)]`.
* `multilinearExt_linear_progress`: for normalized monotone submodular `f`,
  `F(x*) - F(y) ≤ ∑ e, x* e * w_e(y)`.
* `exists_continuousGreedyTrace`: every nonempty compact `P ⊆ [0, 1]^α` admits an Algorithm 1
  direction sequence.
* `continuousGreedy_approx`: **Theorem `Th:CG`** (`main.tex:233-235`) proved unconditionally
  under standard Lean axioms with quantitative error `T / (2 n^3)` (which is `o(1)` as `n → ∞`).
* `continuousGreedy_mem_of_convex_downClosed`: for `T ≤ 1` and convex down-closed `P`, the
  returned vector lies in `P`.
* `multiConstraintContinuousGreedy_approx`: multi-objective continuous greedy guarantee used in
  `MultiSubmodularCover.lean`.
-/

public section

open Cslib.Algorithms.Lean.Submodular

namespace Papers.arxiv_2510_09050

/-! ## Unit Hypercube and Characteristic Vectors -/

section UnitCube

/-- The unit hypercube `[0, 1]^α`. -/
def unitCube (α : Type*) : Set (α → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Membership characterization for `unitCube`. -/
theorem mem_unitCube {α : Type*} {x : α → ℝ} :
    x ∈ unitCube α ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- Characteristic vector `1_S : α → ℝ` of a finite subset `S`. -/
def indicatorVec {α : Type*} [DecidableEq α] (S : Finset α) : α → ℝ :=
  fun i => if i ∈ S then 1 else 0

/-- Evaluation of `indicatorVec S` at coordinate `i`. -/
theorem indicatorVec_apply {α : Type*} [DecidableEq α] (S : Finset α) (i : α) :
    indicatorVec S i = if i ∈ S then 1 else 0 := by
  rfl

/-- `indicatorVec S` lies in `[0, 1]^α`. -/
theorem indicatorVec_mem_unitCube {α : Type*} [DecidableEq α] (S : Finset α) :
    indicatorVec S ∈ unitCube α := by
  intro i
  unfold indicatorVec
  split_ifs <;> simp

/-- `indicatorVec ∅ = 0`. -/
@[simp]
theorem indicatorVec_empty {α : Type*} [DecidableEq α] :
    indicatorVec (∅ : Finset α) = 0 := by
  ext i
  simp [indicatorVec]

/-- Coordinate-wise `y ⊔ 1_{e}` equals `Function.update y e 1` for `y ∈ [0, 1]^α`. -/
theorem sup_indicatorVec_singleton_eq_update {α : Type*} [DecidableEq α]
    {y : α → ℝ} (hy : y ∈ unitCube α) (e : α) :
    y ⊔ indicatorVec {e} = Function.update y e 1 := by
  ext i
  simp only [Pi.sup_apply, indicatorVec, Finset.mem_singleton]
  by_cases hi : i = e
  · subst hi
    simp [sup_eq_right.mpr (hy i).2]
  · simp [hi, sup_eq_left.mpr (hy i).1]

/-- One multiplicative update step `y_e(t + δ) = y_e(t) + δ I_e(t) (1 - y_e(t))` of Algorithm 1
(`Algo:1`, `main.tex:252`). -/
def continuousGreedyStep {α : Type*} (δ : ℝ) (dir y : α → ℝ) : α → ℝ :=
  fun e => y e + δ * dir e * (1 - y e)

/-- `k`-step iteration of Algorithm 1 starting from `y(0) = 0` (`Algo:1`, `main.tex:244-255`). -/
def continuousGreedyLoop {α : Type*} (δ : ℝ) (dirs : ℕ → α → ℝ) : ℕ → α → ℝ
  | 0 => 0
  | k + 1 => continuousGreedyStep δ (dirs k) (continuousGreedyLoop δ dirs k)

/-- Number of iterations `⌈n^5 T⌉` of Algorithm 1 (`Algo:1`, `main.tex:244`). -/
noncomputable def continuousGreedyNumSteps (n : ℕ) (T : ℝ) : ℕ :=
  Nat.ceil ((n : ℝ) ^ 5 * T)

/-- Step size `δ = T / ⌈n^5 T⌉` of Algorithm 1 (`Algo:1`, `main.tex:244`). -/
noncomputable def continuousGreedyStepSize (n : ℕ) (T : ℝ) : ℝ :=
  T / (continuousGreedyNumSteps n T : ℝ)

/-- `continuousGreedyStep` stays inside `[0, 1]^α` when `δ ∈ [0, 1]` and `dir, y ∈ [0, 1]^α`. -/
theorem continuousGreedyStep_mem_unitCube {α : Type*} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {dir y : α → ℝ} (hdir : dir ∈ unitCube α) (hy : y ∈ unitCube α) :
    continuousGreedyStep δ dir y ∈ unitCube α := by
  intro e
  unfold continuousGreedyStep
  have hy0 := (hy e).1
  have hy1 := (hy e).2
  have hd0 := (hdir e).1
  have hd1 := (hdir e).2
  constructor
  · have hterm : 0 ≤ δ * dir e * (1 - y e) :=
      mul_nonneg (mul_nonneg hδ0 hd0) (sub_nonneg.mpr hy1)
    linarith
  · have hprod : δ * dir e ≤ 1 := by nlinarith
    nlinarith

/-- `continuousGreedyLoop` stays inside `[0, 1]^α` at every step `k ≤ K`. -/
theorem continuousGreedyLoop_mem_unitCube {α : Type*} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {dirs : ℕ → α → ℝ} {K : ℕ} (hdirs : ∀ k < K, dirs k ∈ unitCube α) :
    ∀ k ≤ K, continuousGreedyLoop δ dirs k ∈ unitCube α := by
  intro k hk
  induction k with
  | zero =>
    intro e
    simp [continuousGreedyLoop]
  | succ m ih =>
    exact continuousGreedyStep_mem_unitCube hδ0 hδ1 (hdirs m hk) (ih (Nat.le_of_succ_le hk))

/-- For `T ≤ 1` and a convex down-closed polytope `P ⊆ [0, 1]^α` containing `0`, the point
returned by Algorithm 1 lies in `P`. -/
theorem continuousGreedy_mem_of_convex_downClosed {α : Type*} {P : Set (α → ℝ)}
    (hP : P ⊆ unitCube α)
    (h0 : (0 : α → ℝ) ∈ P) (hconv : Convex ℝ P)
    (hdown : ∀ y x : α → ℝ, (∀ e, 0 ≤ y e) → (∀ e, y e ≤ x e) → x ∈ P → y ∈ P)
    {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hKδ : (K : ℝ) * δ ≤ 1)
    {dirs : ℕ → α → ℝ} (hdirs : ∀ k < K, dirs k ∈ P) :
    continuousGreedyLoop δ dirs K ∈ P := by
  have hdirs_cube : ∀ k < K, dirs k ∈ unitCube α := fun k hk => hP (hdirs k hk)
  have hle_sum : ∀ k ≤ K, ∀ e : α,
      continuousGreedyLoop δ dirs k e ≤ δ * ∑ j ∈ Finset.range k, dirs j e := by
    intro k hk
    induction k with
    | zero => intro e; simp [continuousGreedyLoop]
    | succ m ih =>
      intro e
      have hdm := hdirs_cube m hk
      have hym := continuousGreedyLoop_mem_unitCube hδ0 hδ1 hdirs_cube m (Nat.le_of_succ_le hk)
      have hstep : continuousGreedyStep δ (dirs m) (continuousGreedyLoop δ dirs m) e ≤
          continuousGreedyLoop δ dirs m e + δ * dirs m e := by
        unfold continuousGreedyStep
        have hδd : 0 ≤ δ * dirs m e := mul_nonneg hδ0 (hdm e).1
        nlinarith [(hym e).1]
      have ihm := ih (Nat.le_of_succ_le hk) e
      rw [Finset.sum_range_succ, mul_add]
      change continuousGreedyStep δ (dirs m) (continuousGreedyLoop δ dirs m) e ≤ _
      linarith
  let avg : α → ℝ := ∑ j ∈ Finset.range K, ((1 : ℝ) / (K : ℝ)) • dirs j
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have havg_mem : avg ∈ P := by
    refine hconv.sum_mem (fun j _ => by positivity) ?_
      (fun j hj => hdirs j (Finset.mem_range.mp hj))
    simp [Finset.sum_const, nsmul_eq_mul, hKpos.ne']
  let scaled : α → ℝ := ((K : ℝ) * δ) • avg + (1 - (K : ℝ) * δ) • (0 : α → ℝ)
  have hscaled_mem : scaled ∈ P :=
    hconv havg_mem h0 (mul_nonneg hKpos.le hδ0) (sub_nonneg.mpr hKδ) (by ring)
  refine hdown _ scaled
    (fun e => (continuousGreedyLoop_mem_unitCube hδ0 hδ1 hdirs_cube K le_rfl e).1)
    (fun e => ?_) hscaled_mem
  have hscaled_eq : scaled e = δ * ∑ j ∈ Finset.range K, dirs j e := by
    simp only [scaled, avg, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero,
      add_zero, Finset.sum_apply, ← Finset.mul_sum]
    field_simp
  rw [hscaled_eq]
  exact hle_sum K le_rfl e

end UnitCube

/-! ## Multilinear Extension and Algebraic Identities -/

section MultilinearExtension

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Product Bernoulli weight `∏_{i ∈ S} x_i ∏_{j ∉ S} (1 - x_j)` (`main.tex:164`). -/
def multilinearWeight (x : α → ℝ) (S : Finset α) : ℝ :=
  (∏ i ∈ S, x i) * ∏ j ∈ Sᶜ, (1 - x j)

/-- Multilinear extension `F(x) = ∑_{S ⊆ N} f(S) ∏_{i ∈ S} x_i ∏_{j ∉ S} (1 - x_j)`
(`main.tex:164`). -/
def multilinearExt (f : Finset α → ℝ) (x : α → ℝ) : ℝ :=
  ∑ S : Finset α, f S * multilinearWeight x S

/-- Coordinate marginal vector `w_e(y) = F(y ⊔ 1_{e}) - F(y)` (`main.tex:167, 248`). -/
def marginalVec (f : Finset α → ℝ) (y : α → ℝ) (e : α) : ℝ :=
  multilinearExt f (y ⊔ indicatorVec {e}) - multilinearExt f y

/-- Discrete partial difference `F(x[e ↦ 1]) - F(x[e ↦ 0])`. -/
def partialDiff (f : Finset α → ℝ) (x : α → ℝ) (e : α) : ℝ :=
  multilinearExt f (Function.update x e 1) - multilinearExt f (Function.update x e 0)

/-- `multilinearWeight x S ≥ 0` when `x ∈ [0, 1]^α`. -/
theorem multilinearWeight_nonneg {x : α → ℝ} (hx : x ∈ unitCube α) (S : Finset α) :
    0 ≤ multilinearWeight x S :=
  mul_nonneg (Finset.prod_nonneg fun i _ => (hx i).1)
    (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hx j).2)

/-- The multilinear weights sum to `1` over all subsets `S ⊆ α`. -/
theorem sum_multilinearWeight (x : α → ℝ) :
    ∑ S : Finset α, multilinearWeight x S = 1 := by
  have hprod : (∏ i ∈ (Finset.univ : Finset α), (x i + (1 - x i))) = 1 := by
    simp
  rw [Finset.prod_add] at hprod
  have hpow : (Finset.univ : Finset α).powerset = Finset.univ := by
    ext S
    simp
  rw [hpow] at hprod
  rw [← hprod]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold multilinearWeight
  congr 1

/-- `multilinearWeight (1_S) T` is `1` if `T = S` and `0` otherwise. -/
theorem multilinearWeight_indicatorVec (S T : Finset α) :
    multilinearWeight (indicatorVec S) T = if T = S then 1 else 0 := by
  unfold multilinearWeight indicatorVec
  split_ifs with hTS
  · subst hTS
    have h1 : ∏ i ∈ T, (if i ∈ T then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun i hi => ite_eq_left hi
    have h2 : ∏ j ∈ Tᶜ, (1 - if j ∈ T then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun j hj => by
        rw [ite_eq_right (Finset.mem_compl.mp hj), sub_zero]
    rw [h1, h2, mul_one]
  · by_cases hsub : T ⊆ S
    · have hne : ¬ S ⊆ T := fun h => hTS (Finset.Subset.antisymm hsub h)
      obtain ⟨j, hjS, hjT⟩ := Finset.not_subset.mp hne
      have hjc : j ∈ Tᶜ := Finset.mem_compl.mpr hjT
      have h2 : ∏ k ∈ Tᶜ, (1 - if k ∈ S then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero hjc (by simp [hjS])
      rw [h2, mul_zero]
    · obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hsub
      have h1 : ∏ k ∈ T, (if k ∈ S then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero hiT (by simp [hiS])
      rw [h1, zero_mul]

/-- The multilinear extension agrees with `f` on characteristic vectors: `F(1_S) = f(S)`. -/
@[simp]
theorem multilinearExt_indicatorVec (f : Finset α → ℝ) (S : Finset α) :
    multilinearExt f (indicatorVec S) = f S := by
  unfold multilinearExt
  simp [multilinearWeight_indicatorVec]

/-- `F(0) = f(∅)`. -/
@[simp]
theorem multilinearExt_zero (f : Finset α → ℝ) :
    multilinearExt f 0 = f ∅ := by
  rw [← indicatorVec_empty, multilinearExt_indicatorVec]

/-- Product weight on coordinates other than `e`, for subsets `S` not containing `e`. -/
private def weightWithout (e : α) (x : α → ℝ) (S : Finset α) : ℝ :=
  (∏ i ∈ S, x i) * ∏ j ∈ Sᶜ.erase e, (1 - x j)

private theorem weightWithout_nonneg (e : α) {x : α → ℝ} (hx : x ∈ unitCube α) (S : Finset α) :
    0 ≤ weightWithout e x S :=
  mul_nonneg (Finset.prod_nonneg fun i _ => (hx i).1)
    (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hx j).2)

private theorem weightWithout_update_self (e : α) (x : α → ℝ) (t : ℝ) {S : Finset α}
    (he : e ∉ S) :
    weightWithout e (Function.update x e t) S = weightWithout e x S := by
  unfold weightWithout
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ e := fun h => he (h ▸ hi)
    exact Function.update_of_ne hne t x
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ e := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hne t x]

private theorem multilinearWeight_of_notMem {e : α} {S : Finset α} (he : e ∉ S) (x : α → ℝ) :
    multilinearWeight x S = (1 - x e) * weightWithout e x S := by
  unfold multilinearWeight weightWithout
  have hec : e ∈ Sᶜ := Finset.mem_compl.mpr he
  rw [← Finset.mul_prod_erase Sᶜ (fun j => 1 - x j) hec]
  ring

private theorem multilinearWeight_insert_of_notMem {e : α} {S : Finset α} (he : e ∉ S)
    (x : α → ℝ) :
    multilinearWeight x (insert e S) = x e * weightWithout e x S := by
  unfold multilinearWeight weightWithout
  have hcompl : (insert e S)ᶜ = Sᶜ.erase e := by
    ext j
    simp [Finset.mem_erase, Finset.mem_compl]
  rw [Finset.prod_insert he, hcompl]
  ring

private theorem multilinearExt_decomp_coord (f : Finset α → ℝ) (x : α → ℝ) (e : α) :
    multilinearExt f x =
      ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∉ S),
        (x e * f (insert e S) + (1 - x e) * f S) * weightWithout e x S := by
  unfold multilinearExt
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun S : Finset α => e ∈ S)]
  have hbij :
      (∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∈ S), f S * multilinearWeight x S) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∉ S),
          f (insert e S) * (x e * weightWithout e x S) := by
    refine Finset.sum_bij (fun S _ => S.erase e) ?_ ?_ ?_ ?_
    · intro S _
      simp
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : e ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : e ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro S hS
      have he : e ∉ S := (Finset.mem_filter.mp hS).2
      exact ⟨insert e S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self e S⟩,
        Finset.erase_insert he⟩
    · intro S hS
      have h1 : e ∈ S := (Finset.mem_filter.mp hS).2
      have h2 : e ∉ S.erase e := Finset.notMem_erase e S
      rw [Finset.insert_erase h1]
      have hw := multilinearWeight_insert_of_notMem h2 x
      rw [Finset.insert_erase h1] at hw
      rw [hw]
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have he : e ∉ S := (Finset.mem_filter.mp hS).2
  rw [multilinearWeight_of_notMem he x]
  ring

/-- Single-coordinate multilinearity of `F`: updating coordinate `e` to `t` interpolates
linearly between `t = 0` and `t = 1`. -/
theorem multilinearExt_update (f : Finset α → ℝ) (x : α → ℝ) (e : α) (t : ℝ) :
    multilinearExt f (Function.update x e t) =
      t * multilinearExt f (Function.update x e 1) +
        (1 - t) * multilinearExt f (Function.update x e 0) := by
  rw [multilinearExt_decomp_coord f (Function.update x e t) e,
    multilinearExt_decomp_coord f (Function.update x e 1) e,
    multilinearExt_decomp_coord f (Function.update x e 0) e,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have he : e ∉ S := (Finset.mem_filter.mp hS).2
  simp only [Function.update_self, weightWithout_update_self e x _ he]
  ring

/-- Exact difference of `F` when changing a single coordinate `e` from `s` to `t`. -/
theorem multilinearExt_update_sub (f : Finset α → ℝ) (x : α → ℝ) (e : α) (s t : ℝ) :
    multilinearExt f (Function.update x e t) - multilinearExt f (Function.update x e s) =
      (t - s) * partialDiff f x e := by
  rw [multilinearExt_update f x e t, multilinearExt_update f x e s]
  unfold partialDiff
  ring

/-- Formula for `partialDiff f x e` as a multilinear extension of `marginalGain f · e` with
coordinate `e` set to `0`. -/
theorem partialDiff_eq_multilinearExt_marginalGain (f : Finset α → ℝ) (x : α → ℝ) (e : α) :
    partialDiff f x e =
      multilinearExt (fun S => marginalGain f S e) (Function.update x e 0) := by
  unfold partialDiff
  rw [multilinearExt_decomp_coord f (Function.update x e 1) e,
    multilinearExt_decomp_coord f (Function.update x e 0) e,
    multilinearExt_decomp_coord (fun S => marginalGain f S e) (Function.update x e 0) e,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have he : e ∉ S := (Finset.mem_filter.mp hS).2
  simp only [Function.update_self, weightWithout_update_self e x _ he, marginalGain]
  ring

/-- Exact relation `w_e(y) = (1 - y_e) * partialDiff f y e` for `y ∈ [0, 1]^α`. -/
theorem marginalVec_eq_one_sub_mul_partialDiff (f : Finset α → ℝ)
    {y : α → ℝ} (hy : y ∈ unitCube α) (e : α) :
    marginalVec f y e = (1 - y e) * partialDiff f y e := by
  unfold marginalVec
  rw [sup_indicatorVec_singleton_eq_update hy e]
  have hsub := multilinearExt_update_sub f y e (y e) 1
  rwa [Function.update_eq_self] at hsub

/-- Nonnegativity of `partialDiff` for monotone `f` on `[0, 1]^α`. -/
theorem partialDiff_nonneg {f : Finset α → ℝ} (hmono : Monotone f)
    {x : α → ℝ} (hx : x ∈ unitCube α) (e : α) :
    0 ≤ partialDiff f x e := by
  rw [partialDiff_eq_multilinearExt_marginalGain]
  unfold multilinearExt
  refine Finset.sum_nonneg fun S _ => mul_nonneg (marginalGain_nonneg_of_monotone hmono S e) ?_
  refine multilinearWeight_nonneg ?_ S
  intro i
  by_cases hi : i = e
  · subst hi
    simp
  · simpa [Function.update_of_ne hi] using hx i

/-- Nonnegativity of `marginalVec` for monotone `f` on `[0, 1]^α`. -/
theorem marginalVec_nonneg {f : Finset α → ℝ} (hmono : Monotone f)
    {y : α → ℝ} (hy : y ∈ unitCube α) (e : α) :
    0 ≤ marginalVec f y e := by
  rw [marginalVec_eq_one_sub_mul_partialDiff f hy e]
  exact mul_nonneg (sub_nonneg.mpr (hy e).2) (partialDiff_nonneg hmono hy e)

/-- `F` is nonnegative on `[0, 1]^α` whenever `f` is nonnegative. -/
theorem multilinearExt_nonneg {f : Finset α → ℝ} (hf : ∀ S, 0 ≤ f S)
    {x : α → ℝ} (hx : x ∈ unitCube α) :
    0 ≤ multilinearExt f x :=
  Finset.sum_nonneg fun S _ => mul_nonneg (hf S) (multilinearWeight_nonneg hx S)

/-- `F(x) ≤ M` whenever `f(S) ≤ M` for all `S` and `x ∈ [0, 1]^α`. -/
theorem multilinearExt_le_const {f : Finset α → ℝ} {M : ℝ} (hf : ∀ S, f S ≤ M)
    {x : α → ℝ} (hx : x ∈ unitCube α) :
    multilinearExt f x ≤ M := by
  calc
    multilinearExt f x
        ≤ ∑ S : Finset α, M * multilinearWeight x S :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hf S)
            (multilinearWeight_nonneg hx S)
    _ = M * ∑ S : Finset α, multilinearWeight x S := by rw [Finset.mul_sum]
    _ = M := by rw [sum_multilinearWeight, mul_one]

/-- Singleton lower bound `x_e * f({e}) ≤ F(x)` for normalized monotone `f` and `x ∈ [0, 1]^α`. -/
theorem mul_singleton_le_multilinearExt {f : Finset α → ℝ} (hf0 : 0 ≤ f ∅)
    (hmono : Monotone f) {x : α → ℝ} (hx : x ∈ unitCube α) (e : α) :
    x e * f {e} ≤ multilinearExt f x := by
  rw [multilinearExt_decomp_coord f x e]
  have hsum_w :
      ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∉ S), weightWithout e x S = 1 := by
    have h1 := sum_multilinearWeight (Function.update x e 0)
    have h2 := multilinearExt_decomp_coord (fun _ => (1 : ℝ)) (Function.update x e 0) e
    unfold multilinearExt at h2
    simp only [one_mul, Function.update_self, zero_mul, sub_zero, zero_add] at h2
    rw [h1] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [weightWithout_update_self e x 0 (Finset.mem_filter.mp hS).2]
  calc
    x e * f {e}
        = (x e * f {e}) *
            ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∉ S), weightWithout e x S := by
              rw [hsum_w, mul_one]
    _ = ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∉ S),
          (x e * f {e}) * weightWithout e x S := by rw [Finset.mul_sum]
    _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∉ S),
          (x e * f (insert e S) + (1 - x e) * f S) * weightWithout e x S := by
            refine Finset.sum_le_sum fun S _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (weightWithout_nonneg e hx S)
            have h1 : f {e} ≤ f (insert e S) :=
              hmono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self e S))
            have h2 : 0 ≤ (1 - x e) * f S :=
              mul_nonneg (sub_nonneg.mpr (hx e).2)
                (nonneg_of_empty_nonneg_of_monotone hf0 hmono S)
            nlinarith [(hx e).1]

/-- Second partial difference lower bound: for normalized monotone submodular `f`, distinct
`e₁ ≠ e₂`, and `s ≤ t`,
`partialDiff f (x[e₁ ↦ t]) e₂ - partialDiff f (x[e₁ ↦ s]) e₂ ≥ -(t - s) * f {e₂}`. -/
theorem partialDiff_update_sub_ge {f : Finset α → ℝ} (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f)
    {x : α → ℝ} (hx : x ∈ unitCube α) {e₁ e₂ : α} (hne : e₁ ≠ e₂)
    {s t : ℝ} (hst : s ≤ t) :
    -((t - s) * f {e₂}) ≤
      partialDiff f (Function.update x e₁ t) e₂ - partialDiff f (Function.update x e₁ s) e₂ := by
  rw [partialDiff_eq_multilinearExt_marginalGain, partialDiff_eq_multilinearExt_marginalGain]
  rw [Function.update_comm hne, Function.update_comm hne]
  rw [multilinearExt_update_sub (fun S => marginalGain f S e₂) (Function.update x e₂ 0) e₁ s t]
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hx2 : Function.update x e₂ 0 ∈ unitCube α := by
    intro i
    by_cases hi : i = e₂
    · subst hi; simp
    · simpa [Function.update_of_ne hi] using hx i
  have hbound :
      -f {e₂} ≤ partialDiff (fun S => marginalGain f S e₂) (Function.update x e₂ 0) e₁ := by
    rw [partialDiff_eq_multilinearExt_marginalGain]
    set z := Function.update (Function.update x e₂ 0) e₁ 0
    have hz : z ∈ unitCube α := by
      intro i
      by_cases hi : i = e₁
      · subst hi; simp [z]
      · simpa [z, Function.update_of_ne hi] using hx2 i
    calc
      -f {e₂} = (-f {e₂}) * ∑ S : Finset α, multilinearWeight z S := by
            rw [sum_multilinearWeight, mul_one]
      _ = ∑ S : Finset α, (-f {e₂}) * multilinearWeight z S := by rw [Finset.mul_sum]
      _ ≤ ∑ S : Finset α, marginalGain (fun T => marginalGain f T e₂) S e₁ *
            multilinearWeight z S := by
            refine Finset.sum_le_sum fun S _ =>
              mul_le_mul_of_nonneg_right ?_ (multilinearWeight_nonneg hz S)
            have h1 : 0 ≤ marginalGain f (insert e₁ S) e₂ :=
              marginalGain_nonneg_of_monotone hmono (insert e₁ S) e₂
            have h2 : marginalGain f S e₂ ≤ f {e₂} := by
              have hmg := hsub.marginalGain_le_of_monotone hmono e₂ (Finset.empty_subset S)
              rwa [marginalGain_empty_of_map_empty hf0] at hmg
            have hdef : marginalGain (fun T => marginalGain f T e₂) S e₁ =
                marginalGain f (insert e₁ S) e₂ - marginalGain f S e₂ := rfl
            rw [hdef]
            linarith
  nlinarith

/-- Helper: updating `y` by `+ Δ` on coordinates in `U`. -/
private def stepVec (y Δ : α → ℝ) (U : Finset α) : α → ℝ :=
  fun e => if e ∈ U then y e + Δ e else y e

omit [Fintype α] in
private theorem stepVec_mem_unitCube {y Δ : α → ℝ} (hy : y ∈ unitCube α)
    (hΔ0 : ∀ e, 0 ≤ Δ e) (hΔ1 : ∀ e, y e + Δ e ≤ 1) (U : Finset α) :
    stepVec y Δ U ∈ unitCube α := by
  intro e
  unfold stepVec
  split_ifs
  · exact ⟨by linarith [(hy e).1, hΔ0 e], hΔ1 e⟩
  · exact hy e

private theorem partialDiff_stepVec_sub_ge {f : Finset α → ℝ} (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f)
    {y Δ : α → ℝ} (hy : y ∈ unitCube α) (hΔ0 : ∀ e, 0 ≤ Δ e) (hΔ1 : ∀ e, y e + Δ e ≤ 1)
    (U : Finset α) {e : α} (he : e ∉ U) :
    -((∑ u ∈ U, Δ u) * f {e}) ≤ partialDiff f (stepVec y Δ U) e - partialDiff f y e := by
  induction U using Finset.induction with
  | empty =>
    have h0 : stepVec y Δ ∅ = y := by ext i; simp [stepVec]
    simp [h0]
  | insert u U' hu ih =>
    have heu : u ≠ e := fun h => he (h ▸ Finset.mem_insert_self u U')
    have heU' : e ∉ U' := fun h => he (Finset.mem_insert_of_mem h)
    have hupd : stepVec y Δ (insert u U') = Function.update (stepVec y Δ U') u (y u + Δ u) := by
      ext i
      unfold stepVec
      by_cases hi : i = u
      · subst hi; simp
      · simp [hi]
    have hself : Function.update (stepVec y Δ U') u (y u) = stepVec y Δ U' := by
      ext i
      unfold stepVec
      by_cases hi : i = u
      · subst hi; simp [hu]
      · simp [Function.update_of_ne hi]
    have hstep := partialDiff_update_sub_ge hf0 hmono hsub
      (stepVec_mem_unitCube hy hΔ0 hΔ1 U') heu (s := y u) (t := y u + Δ u) (by linarith [hΔ0 u])
    rw [← hupd, hself] at hstep
    have hih := ih heU'
    rw [Finset.sum_insert hu]
    linarith

/-- One-step lower bound for the multilinear extension under a nonnegative coordinate step `Δ`
with `Δ e ≤ δ` and `Δ e * f {e} ≤ δ * M`:
`F(y + Δ) - F(y) ≥ ∑ e, Δ e * partialDiff f y e - (n * (n - 1) / 2) * δ^2 * M`. -/
theorem multilinearExt_add_ge {f : Finset α → ℝ} (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f)
    {y Δ : α → ℝ} (hy : y ∈ unitCube α) (hΔ0 : ∀ e, 0 ≤ Δ e) (hΔ1 : ∀ e, y e + Δ e ≤ 1)
    {δ M : ℝ} (hΔ_le : ∀ e, Δ e ≤ δ) (hM : ∀ e, Δ e * f {e} ≤ δ * M) :
    (∑ e : α, Δ e * partialDiff f y e) -
        ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / 2) * δ ^ 2 * M ≤
      multilinearExt f (fun e => y e + Δ e) - multilinearExt f y := by
  have hgen : ∀ U : Finset α,
      (∑ e ∈ U, Δ e * partialDiff f y e) -
          ((U.card : ℝ) * ((U.card : ℝ) - 1) / 2) * δ ^ 2 * M ≤
        multilinearExt f (stepVec y Δ U) - multilinearExt f y := by
    intro U
    induction U using Finset.induction with
    | empty =>
      have h0 : stepVec y Δ ∅ = y := by ext i; simp [stepVec]
      simp [h0]
    | insert e U' he ih =>
      have hupd : stepVec y Δ (insert e U') = Function.update (stepVec y Δ U') e (y e + Δ e) := by
        ext i
        unfold stepVec
        by_cases hi : i = e
        · subst hi; simp
        · simp [hi]
      have hself : Function.update (stepVec y Δ U') e (y e) = stepVec y Δ U' := by
        ext i
        unfold stepVec
        by_cases hi : i = e
        · subst hi; simp [he]
        · simp [Function.update_of_ne hi]
      have hdiff :
          multilinearExt f (stepVec y Δ (insert e U')) - multilinearExt f (stepVec y Δ U') =
            Δ e * partialDiff f (stepVec y Δ U') e := by
        have hm := multilinearExt_update_sub f (stepVec y Δ U') e (y e) (y e + Δ e)
        rw [← hupd, hself] at hm
        rw [hm]
        ring
      have hpd := partialDiff_stepVec_sub_ge hf0 hmono hsub hy hΔ0 hΔ1 U' he
      have hsumΔ_nonneg : 0 ≤ ∑ u ∈ U', Δ u := Finset.sum_nonneg fun u _ => hΔ0 u
      have hsumΔ_le : ∑ u ∈ U', Δ u ≤ (U'.card : ℝ) * δ := by
        calc
          ∑ u ∈ U', Δ u ≤ ∑ _u ∈ U', δ := Finset.sum_le_sum fun u _ => hΔ_le u
          _ = (U'.card : ℝ) * δ := by simp
      have herr :
          Δ e * ((∑ u ∈ U', Δ u) * f {e}) ≤ (U'.card : ℝ) * δ ^ 2 * M := by
        calc
          Δ e * ((∑ u ∈ U', Δ u) * f {e})
              = (∑ u ∈ U', Δ u) * (Δ e * f {e}) := by ring
          _ ≤ (∑ u ∈ U', Δ u) * (δ * M) :=
              mul_le_mul_of_nonneg_left (hM e) hsumΔ_nonneg
          _ ≤ ((U'.card : ℝ) * δ) * (δ * M) := by
              have hδM : 0 ≤ δ * M := by
                have hf_nonneg : 0 ≤ f {e} :=
                  nonneg_of_empty_nonneg_of_monotone hf0.ge hmono {e}
                exact (mul_nonneg (hΔ0 e) hf_nonneg).trans (hM e)
              exact mul_le_mul_of_nonneg_right hsumΔ_le hδM
          _ = (U'.card : ℝ) * δ ^ 2 * M := by ring
      have hstep_lb :
          Δ e * partialDiff f y e - (U'.card : ℝ) * δ ^ 2 * M ≤
            Δ e * partialDiff f (stepVec y Δ U') e := by
        have hmul := mul_le_mul_of_nonneg_left hpd (hΔ0 e)
        linarith
      have hcard : ((insert e U').card : ℝ) = (U'.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
      rw [Finset.sum_insert he, hcard]
      have halg :
          ((U'.card : ℝ) + 1) * ((U'.card : ℝ) + 1 - 1) / 2 =
            (U'.card : ℝ) * ((U'.card : ℝ) - 1) / 2 + (U'.card : ℝ) := by ring
      rw [halg]
      linarith
  have huniv : stepVec y Δ Finset.univ = fun e => y e + Δ e := by
    ext e
    simp [stepVec]
  simpa [huniv] using hgen Finset.univ

/-- Sum of `multilinearWeight x S` over subsets containing `e` equals `x e`. -/
theorem sum_multilinearWeight_mem (x : α → ℝ) (e : α) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∈ S), multilinearWeight x S = x e := by
  have h1 := multilinearExt_decomp_coord (fun S : Finset α => if e ∈ S then (1 : ℝ) else 0) x e
  have hlhs :
      multilinearExt (fun S : Finset α => if e ∈ S then (1 : ℝ) else 0) x =
        ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∈ S), multilinearWeight x S := by
    unfold multilinearExt
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases he : e ∈ S <;> simp [he]
  rw [hlhs] at h1
  rw [h1]
  have hsum_w :
      ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∉ S), weightWithout e x S = 1 := by
    have ha := sum_multilinearWeight (Function.update x e 0)
    have hb := multilinearExt_decomp_coord (fun _ => (1 : ℝ)) (Function.update x e 0) e
    unfold multilinearExt at hb
    simp only [one_mul, Function.update_self, zero_mul, sub_zero, zero_add] at hb
    rw [ha] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [weightWithout_update_self e x 0 (Finset.mem_filter.mp hS).2]
  have hsimp :
      ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∉ S),
          (x e * (if e ∈ insert e S then (1 : ℝ) else 0) +
            (1 - x e) * (if e ∈ S then (1 : ℝ) else 0)) * weightWithout e x S =
        x e * ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∉ S), weightWithout e x S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have he : e ∉ S := (Finset.mem_filter.mp hS).2
    simp [he]
  rw [hsimp, hsum_w, mul_one]

/-- Expectation of `marginalGain f R e` under `R ~ y` equals `marginalVec f y e`. -/
theorem sum_multilinearWeight_marginalGain (f : Finset α → ℝ)
    {y : α → ℝ} (hy : y ∈ unitCube α) (e : α) :
    ∑ R : Finset α, multilinearWeight y R * marginalGain f R e = marginalVec f y e := by
  have hdecomp := multilinearExt_decomp_coord (fun R => marginalGain f R e) y e
  have h1 :
      ∑ R : Finset α, multilinearWeight y R * marginalGain f R e =
        multilinearExt (fun R => marginalGain f R e) y := by
    unfold multilinearExt
    refine Finset.sum_congr rfl fun R _ => mul_comm _ _
  rw [h1, hdecomp, marginalVec_eq_one_sub_mul_partialDiff f hy e,
    partialDiff_eq_multilinearExt_marginalGain,
    multilinearExt_decomp_coord (fun R => marginalGain f R e) (Function.update y e 0) e,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have he : e ∉ S := (Finset.mem_filter.mp hS).2
  simp only [marginalGain_of_mem (Finset.mem_insert_self e S), Function.update_self,
    weightWithout_update_self e y 0 he]
  ring

/-- Core submodular linear-progress inequality: for monotone submodular `f` and
`y, x* ∈ [0, 1]^α`, `F(x*) - F(y) ≤ ∑ e, x* e * w_e(y)`. -/
theorem multilinearExt_linear_progress {f : Finset α → ℝ}
    (hmono : Monotone f) (hsub : IsSubmodular f)
    {y xStar : α → ℝ} (hy : y ∈ unitCube α) (hx : xStar ∈ unitCube α) :
    multilinearExt f xStar - multilinearExt f y ≤
      ∑ e : α, xStar e * marginalVec f y e := by
  have h1 : multilinearExt f xStar ≤
      ∑ R : Finset α, ∑ S : Finset α,
        multilinearWeight y R * multilinearWeight xStar S * f (R ∪ S) := by
    calc
      multilinearExt f xStar
          = (∑ R : Finset α, multilinearWeight y R) *
              ∑ S : Finset α, f S * multilinearWeight xStar S := by
                rw [sum_multilinearWeight, one_mul]; rfl
      _ = ∑ R : Finset α, ∑ S : Finset α,
            multilinearWeight y R * multilinearWeight xStar S * f S := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun R _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => by ring
      _ ≤ ∑ R : Finset α, ∑ S : Finset α,
            multilinearWeight y R * multilinearWeight xStar S * f (R ∪ S) := by
              refine Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun S _ => ?_
              exact mul_le_mul_of_nonneg_left (hmono Finset.subset_union_right)
                (mul_nonneg (multilinearWeight_nonneg hy R) (multilinearWeight_nonneg hx S))
  have h2 : multilinearExt f y =
      ∑ R : Finset α, ∑ S : Finset α,
        multilinearWeight y R * multilinearWeight xStar S * f R := by
    calc
      multilinearExt f y
          = (∑ R : Finset α, f R * multilinearWeight y R) *
              ∑ S : Finset α, multilinearWeight xStar S := by
                rw [sum_multilinearWeight, mul_one]; rfl
      _ = ∑ R : Finset α, ∑ S : Finset α,
            multilinearWeight y R * multilinearWeight xStar S * f R := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun R _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => by ring
  have h3 :
      (∑ R : Finset α, ∑ S : Finset α,
          multilinearWeight y R * multilinearWeight xStar S * (f (R ∪ S) - f R)) ≤
        ∑ e : α, xStar e * marginalVec f y e := by
    calc
      (∑ R : Finset α, ∑ S : Finset α,
            multilinearWeight y R * multilinearWeight xStar S * (f (R ∪ S) - f R))
          ≤ ∑ R : Finset α, ∑ S : Finset α,
              multilinearWeight y R * multilinearWeight xStar S *
                ∑ e ∈ S, marginalGain f R e := by
                  refine Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun S _ => ?_
                  refine mul_le_mul_of_nonneg_left ?_
                    (mul_nonneg (multilinearWeight_nonneg hy R) (multilinearWeight_nonneg hx S))
                  have hmg := hsub.sub_le_sum_marginalGain_sdiff R S
                  refine hmg.trans ?_
                  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                    fun e _ _ => marginalGain_nonneg_of_monotone hmono R e
      _ = ∑ R : Finset α, ∑ S : Finset α, ∑ e : α,
            (if e ∈ S then multilinearWeight xStar S else 0) *
              (multilinearWeight y R * marginalGain f R e) := by
                refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun S _ => ?_
                rw [Finset.mul_sum]
                have hite :
                    ∑ e ∈ S,
                        multilinearWeight y R * multilinearWeight xStar S * marginalGain f R e =
                      ∑ e : α, if e ∈ S then
                        multilinearWeight y R * multilinearWeight xStar S * marginalGain f R e
                      else 0 := by
                  rw [← Finset.sum_filter]
                  refine Finset.sum_congr (by ext e; simp) fun _ _ => rfl
                rw [hite]
                refine Finset.sum_congr rfl fun e _ => ?_
                split_ifs <;> ring
      _ = ∑ e : α,
            (∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∈ S), multilinearWeight xStar S) *
              (∑ R : Finset α, multilinearWeight y R * marginalGain f R e) := by
                have hswap1 :
                    (∑ R : Finset α, ∑ S : Finset α, ∑ e : α,
                      (if e ∈ S then multilinearWeight xStar S else 0) *
                        (multilinearWeight y R * marginalGain f R e)) =
                    ∑ R : Finset α, ∑ e : α, ∑ S : Finset α,
                      (if e ∈ S then multilinearWeight xStar S else 0) *
                        (multilinearWeight y R * marginalGain f R e) :=
                  Finset.sum_congr rfl fun R _ => Finset.sum_comm
                rw [hswap1, Finset.sum_comm]
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.sum_filter, Finset.sum_mul]
                have hpull :
                    (∑ R : Finset α, ∑ S : Finset α,
                      (if e ∈ S then multilinearWeight xStar S else 0) *
                        (multilinearWeight y R * marginalGain f R e)) =
                    ∑ S : Finset α,
                      (if e ∈ S then multilinearWeight xStar S else 0) *
                        ∑ R : Finset α, multilinearWeight y R * marginalGain f R e := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun S _ => ?_
                  rw [← Finset.mul_sum]
                rw [hpull]
      _ = ∑ e : α, xStar e * marginalVec f y e := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [sum_multilinearWeight_mem xStar e, sum_multilinearWeight_marginalGain f hy e]
  have hsub_eq :
      (∑ R : Finset α, ∑ S : Finset α,
          multilinearWeight y R * multilinearWeight xStar S * f (R ∪ S)) -
      (∑ R : Finset α, ∑ S : Finset α,
          multilinearWeight y R * multilinearWeight xStar S * f R) =
      ∑ R : Finset α, ∑ S : Finset α,
          multilinearWeight y R * multilinearWeight xStar S * (f (R ∪ S) - f R) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  linarith

/-! ## Bernoulli Product Distribution Bridge -/

/-- Independent Bernoulli random subset distribution `Pr[i ∈ S] = x_i` (`main.tex:166`),
defined via the product weights `multilinearWeight x`. -/
noncomputable def bernoulliSubsetPMF (x : α → ℝ) (hx : x ∈ unitCube α) : PMF (Finset α) :=
  PMF.ofFintype (fun S : Finset α => ENNReal.ofReal (multilinearWeight x S)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => multilinearWeight_nonneg hx S),
      sum_multilinearWeight, ENNReal.ofReal_one]

/-- Exact mass of `bernoulliSubsetPMF x hx` at `S : Finset α`. -/
theorem toReal_bernoulliSubsetPMF (x : α → ℝ) (hx : x ∈ unitCube α) (S : Finset α) :
    (bernoulliSubsetPMF x hx S).toReal = multilinearWeight x S := by
  unfold bernoulliSubsetPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (multilinearWeight_nonneg hx S)]

/-- Expectation of `f` under `bernoulliSubsetPMF x hx` equals `multilinearExt f x`
(`main.tex:164-166`). -/
theorem sum_bernoulliSubsetPMF_mul_eq_multilinearExt (f : Finset α → ℝ)
    (x : α → ℝ) (hx : x ∈ unitCube α) :
    ∑ S : Finset α, (bernoulliSubsetPMF x hx S).toReal * f S = multilinearExt f x := by
  unfold multilinearExt
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [toReal_bernoulliSubsetPMF x hx S, mul_comm]

/-- Marginal inclusion probability `Pr_{S ~ x}[e ∈ S] = x e` (`main.tex:166`). -/
theorem bernoulliSubsetPMF_prob_mem (x : α → ℝ) (hx : x ∈ unitCube α) (e : α) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∈ S),
      (bernoulliSubsetPMF x hx S).toReal = x e := by
  calc
    ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∈ S),
        (bernoulliSubsetPMF x hx S).toReal
        = ∑ S ∈ Finset.univ.filter (fun S : Finset α => e ∈ S),
            multilinearWeight x S :=
          Finset.sum_congr rfl fun S _ => toReal_bernoulliSubsetPMF x hx S
    _ = x e := sum_multilinearWeight_mem x e

/-! ## Section 3.1: Algorithm 1 (`Algo:1`) and Theorem `Th:CG` -/

/-- Valid Algorithm 1 direction sequence on polytope `P`: at each step `k < ⌈n^5 T⌉`, `dirs k ∈ P`
maximizes `x ↦ ∑ e, x e * w_e(y_k)` over `P` (`Algo:1`, Line 6, `main.tex:250`). -/
def IsContinuousGreedyTrace (f : Finset α → ℝ) (P : Set (α → ℝ)) (T : ℝ)
    (dirs : ℕ → α → ℝ) : Prop :=
  let n := Fintype.card α
  let K := continuousGreedyNumSteps n T
  let δ := continuousGreedyStepSize n T
  ∀ k < K,
    dirs k ∈ P ∧
      IsMaxOn (fun x : α → ℝ => ∑ e : α, x e * marginalVec f (continuousGreedyLoop δ dirs k) e)
        P (dirs k)

/-- Existence of a valid Algorithm 1 direction sequence for any nonempty compact `P`. -/
theorem exists_continuousGreedyTrace (f : Finset α → ℝ) {P : Set (α → ℝ)}
    (hcomp : IsCompact P) (hne : P.Nonempty) (T : ℝ) :
    ∃ dirs : ℕ → α → ℝ, IsContinuousGreedyTrace f P T dirs := by
  classical
  let δ := continuousGreedyStepSize (Fintype.card α) T
  have hmax : ∀ y : α → ℝ,
      ∃ d ∈ P, IsMaxOn (fun x : α → ℝ => ∑ e : α, x e * marginalVec f y e) P d := by
    intro y
    have hcont : Continuous (fun x : α → ℝ => ∑ e : α, x e * marginalVec f y e) := by
      suffices ∀ s : Finset α, Continuous (fun x : α → ℝ => ∑ e ∈ s, x e * marginalVec f y e) from
        this Finset.univ
      intro s
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | insert a t ha ih =>
        have h1 : Continuous (fun x : α → ℝ => x a * marginalVec f y a) :=
          (continuous_apply a).mul continuous_const
        have h2 : Continuous (fun x : α → ℝ =>
            x a * marginalVec f y a + ∑ e ∈ t, x e * marginalVec f y e) :=
          continuous_add.comp (h1.prodMk ih)
        simpa only [Finset.sum_insert ha] using h2
    exact hcomp.exists_isMaxOn hne hcont.continuousOn
  let chooseDir : (α → ℝ) → α → ℝ := fun y => (hmax y).choose
  let buildY : ℕ → α → ℝ :=
    Nat.rec 0 fun _ prev => continuousGreedyStep δ (chooseDir prev) prev
  let dirs : ℕ → α → ℝ := fun k => chooseDir (buildY k)
  have hloop : ∀ k, continuousGreedyLoop δ dirs k = buildY k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      change continuousGreedyStep δ (dirs m) (continuousGreedyLoop δ dirs m) =
        continuousGreedyStep δ (chooseDir (buildY m)) (buildY m)
      rw [ih]
  refine ⟨dirs, ?_⟩
  intro k _
  rw [hloop k]
  exact (hmax (buildY k)).choose_spec

/-- Linear recurrence unrolling lemma: if `g(k+1) ≤ (1 - δ) * g(k) + E` for `k < K` with
`δ ∈ [0, 1]` and `E ≥ 0`, then `g(K) ≤ (1 - δ)^K * g(0) + K * E`. -/
private theorem recurrence_unroll {g : ℕ → ℝ} {δ E : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hE : 0 ≤ E) (K : ℕ) (hstep : ∀ k < K, g (k + 1) ≤ (1 - δ) * g k + E) :
    g K ≤ (1 - δ) ^ K * g 0 + (K : ℝ) * E := by
  induction K with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hs := hstep m (Nat.lt_succ_self m)
    have h1 : (1 - δ) ^ (m + 1) = (1 - δ) * (1 - δ) ^ m := by ring
    have h2 : (1 - δ) * ((m : ℝ) * E) ≤ (m : ℝ) * E := by
      have hmE : 0 ≤ (m : ℝ) * E := mul_nonneg (Nat.cast_nonneg m) hE
      nlinarith
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by simp
    rw [h1, hcast]
    nlinarith

/-- Progress of `continuousGreedyLoop` for a single normalized monotone submodular function `f`
with linear-progress bound `c - F(y_k) ≤ ∑ e, dir e * w_e(y_k)` and step error bound
`∀ e, dir e * f {e} ≤ M`. -/
theorem continuousGreedyLoop_progress {f : Finset α → ℝ} (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f)
    {K : ℕ} {δ c M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : 0 ≤ c) (hM0 : 0 ≤ M)
    {dirs : ℕ → α → ℝ}
    (hdirs : ∀ k < K, dirs k ∈ unitCube α)
    (hprog : ∀ k < K,
      c - multilinearExt f (continuousGreedyLoop δ dirs k) ≤
        ∑ e : α, dirs k e * marginalVec f (continuousGreedyLoop δ dirs k) e)
    (hM : ∀ k < K, ∀ e : α, dirs k e * f {e} ≤ M) :
    (1 - Real.exp (-(K : ℝ) * δ)) * c -
        (K : ℝ) * ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / 2) * δ ^ 2 * M ≤
      multilinearExt f (continuousGreedyLoop δ dirs K) := by
  let y := continuousGreedyLoop δ dirs
  let E := ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / 2) * δ ^ 2 * M
  have hE0 : 0 ≤ E := by
    have hn : 0 ≤ (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / 2 := by
      rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
      · simp [h0]
      · have hge1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hpos
        nlinarith
    positivity
  have hstep : ∀ k < K, c - multilinearExt f (y (k + 1)) ≤
      (1 - δ) * (c - multilinearExt f (y k)) + E := by
    intro k hk
    have hyk : y k ∈ unitCube α := continuousGreedyLoop_mem_unitCube hδ0 hδ1 hdirs k hk.le
    have hdk : dirs k ∈ unitCube α := hdirs k hk
    let Δ : α → ℝ := fun e => δ * dirs k e * (1 - y k e)
    have hΔ0 : ∀ e, 0 ≤ Δ e := fun e =>
      mul_nonneg (mul_nonneg hδ0 (hdk e).1) (sub_nonneg.mpr (hyk e).2)
    have hΔ1 : ∀ e, y k e + Δ e ≤ 1 := fun e =>
      (continuousGreedyStep_mem_unitCube hδ0 hδ1 hdk hyk e).2
    have hΔ_le : ∀ e, Δ e ≤ δ := fun e => by
      dsimp only [Δ]
      have h1 : dirs k e * (1 - y k e) ≤ 1 := by
        nlinarith [(hdk e).1, (hdk e).2, (hyk e).1, (hyk e).2]
      nlinarith
    have hΔM : ∀ e, Δ e * f {e} ≤ δ * M := fun e => by
      dsimp only [Δ]
      have hf1 : 0 ≤ f {e} := nonneg_of_empty_nonneg_of_monotone hf0.ge hmono {e}
      have hdf : 0 ≤ dirs k e * f {e} := mul_nonneg (hdk e).1 hf1
      have h1 : dirs k e * (1 - y k e) * f {e} ≤ dirs k e * f {e} := by
        nlinarith [(hyk e).1]
      calc
        δ * dirs k e * (1 - y k e) * f {e}
            = δ * (dirs k e * (1 - y k e) * f {e}) := by ring
        _ ≤ δ * (dirs k e * f {e}) := mul_le_mul_of_nonneg_left h1 hδ0
        _ ≤ δ * M := mul_le_mul_of_nonneg_left (hM k hk e) hδ0
    have hlb := multilinearExt_add_ge hf0 hmono hsub hyk hΔ0 hΔ1 hΔ_le hΔM
    have hlin : ∑ e : α, Δ e * partialDiff f (y k) e =
        δ * ∑ e : α, dirs k e * marginalVec f (y k) e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [marginalVec_eq_one_sub_mul_partialDiff f hyk e]
      dsimp only [Δ]
      ring
    rw [hlin] at hlb
    have hy_next : (fun e => y k e + Δ e) = y (k + 1) := rfl
    rw [hy_next] at hlb
    have hpk : δ * (c - multilinearExt f (y k)) ≤
        δ * ∑ e : α, dirs k e * marginalVec f (y k) e :=
      mul_le_mul_of_nonneg_left (hprog k hk) hδ0
    dsimp only [E]
    linarith
  have hunroll := recurrence_unroll (g := fun k => c - multilinearExt f (y k)) hδ0 hδ1 hE0 K hstep
  have hy0 : multilinearExt f (y 0) = 0 := by
    change multilinearExt f 0 = 0
    rw [multilinearExt_zero, hf0]
  rw [hy0, sub_zero] at hunroll
  have hexp : (1 - δ) ^ K ≤ Real.exp (-(K : ℝ) * δ) := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by
      have := Real.add_one_le_exp (-δ)
      linarith
    calc
      (1 - δ) ^ K ≤ (Real.exp (-δ)) ^ K := pow_le_pow_left₀ (sub_nonneg.mpr hδ1) h1 K
      _ = Real.exp ((K : ℝ) * (-δ)) := (Real.exp_nat_mul (-δ) K).symm
      _ = Real.exp (-(K : ℝ) * δ) := by ring_nf
  have hc_mul : (1 - δ) ^ K * c ≤ Real.exp (-(K : ℝ) * δ) * c :=
    mul_le_mul_of_nonneg_right hexp hc
  dsimp only [E] at hunroll
  linarith

/-- **Theorem `Th:CG` (Continuous Greedy Approximation Guarantee)** (`main.tex:233-235`,
citing Feldman–Naor–Schwartz 2011): for any normalized monotone submodular `f`, compact nonempty
`P ⊆ [0, 1]^α`, stopping time `T > 0`, and optimal point `x* ∈ P` with `∀ x ∈ P, F(x) ≤ F(x*)`,
every Algorithm 1 trace (`Algo:1`, `main.tex:239-260`) produces `y(T) ∈ [0, 1]^α` satisfying
`F(y(T)) ≥ (1 - e^{-T} - T / (2 n^3)) * F(x*)` (for `n = |α| ≥ 1`). -/
theorem continuousGreedy_approx {f : Finset α → ℝ} (hf0 : f ∅ = 0)
    (hmono : Monotone f) (hsub : IsSubmodular f)
    {P : Set (α → ℝ)} (hP : P ⊆ unitCube α)
    {T : ℝ} (hT : 0 < T) (hn : 0 < Fintype.card α)
    {xStar : α → ℝ} (hxStar : xStar ∈ P)
    (hopt : ∀ x ∈ P, multilinearExt f x ≤ multilinearExt f xStar)
    {dirs : ℕ → α → ℝ} (htrace : IsContinuousGreedyTrace f P T dirs) :
    let K := continuousGreedyNumSteps (Fintype.card α) T
    let δ := continuousGreedyStepSize (Fintype.card α) T
    continuousGreedyLoop δ dirs K ∈ unitCube α ∧
      (1 - Real.exp (-T) - T / (2 * (Fintype.card α : ℝ) ^ 3)) * multilinearExt f xStar ≤
        multilinearExt f (continuousGreedyLoop δ dirs K) := by
  intro K δ
  have hnR : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by linarith
  have hK_ge : (Fintype.card α : ℝ) ^ 5 * T ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_ge
  have hδ0 : 0 ≤ δ := div_nonneg hT.le hK_pos.le
  have hδ1 : δ ≤ 1 := by
    rw [show δ = T / (K : ℝ) from rfl, div_le_one hK_pos]
    have hpow : (1 : ℝ) ≤ (Fintype.card α : ℝ) ^ 5 := one_le_pow₀ hnR
    nlinarith
  have hdirs_cube : ∀ k < K, dirs k ∈ unitCube α := fun k hk => hP (htrace k hk).1
  refine ⟨continuousGreedyLoop_mem_unitCube hδ0 hδ1 hdirs_cube K le_rfl, ?_⟩
  have hF_nonneg : 0 ≤ multilinearExt f xStar :=
    multilinearExt_nonneg (fun S => nonneg_of_empty_nonneg_of_monotone hf0.ge hmono S) (hP hxStar)
  have hprog := continuousGreedyLoop_progress hf0 hmono hsub hδ0 hδ1 hF_nonneg hF_nonneg
    hdirs_cube
    (fun k hk => by
      have hyk := continuousGreedyLoop_mem_unitCube hδ0 hδ1 hdirs_cube k hk.le
      have hlin := multilinearExt_linear_progress hmono hsub hyk (hP hxStar)
      exact hlin.trans ((htrace k hk).2 hxStar))
    (fun k hk e =>
      (mul_singleton_le_multilinearExt hf0.ge hmono (hdirs_cube k hk) e).trans
        (hopt (dirs k) (htrace k hk).1))
  have hKδ : (K : ℝ) * δ = T := mul_div_cancel₀ T hK_pos.ne'
  rw [neg_mul, hKδ] at hprog
  have herr_le :
      (K : ℝ) * ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / 2) * δ ^ 2 ≤
        T / (2 * (Fintype.card α : ℝ) ^ 3) := by
    have hKδ2 : (K : ℝ) * δ ^ 2 = T ^ 2 / (K : ℝ) := by
      rw [show δ = T / (K : ℝ) from rfl]
      field_simp
    have h1 : (K : ℝ) * ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / 2) * δ ^ 2 =
        ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / 2) * (T ^ 2 / (K : ℝ)) := by
      rw [← hKδ2]; ring
    rw [h1]
    have h2 : (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / 2 ≤
        (Fintype.card α : ℝ) ^ 2 / 2 := by nlinarith
    have h3 : T ^ 2 / (K : ℝ) ≤ T / (Fintype.card α : ℝ) ^ 5 := by
      rw [div_le_div_iff₀ hK_pos (by positivity)]
      nlinarith
    calc
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / 2) * (T ^ 2 / (K : ℝ))
          ≤ ((Fintype.card α : ℝ) ^ 2 / 2) * (T / (Fintype.card α : ℝ) ^ 5) :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = T / (2 * (Fintype.card α : ℝ) ^ 3) := by field_simp
  have hmul := mul_le_mul_of_nonneg_right herr_le hF_nonneg
  nlinarith

/-- Multi-constraint continuous greedy guarantee: for normalized monotone submodular functions
`g_j : Finset α → [0, 1]`, nonnegative costs `w`, budget `B`, and `K ≥ 1` steps of size `1 / K`,
any LP-feasible direction sequence `dirs k ∈ [0, 1]^α` with `w · dirs k ≤ B` and
`∀ j, 1 - G_j(y_k) ≤ dirs k · w^{(j)}(y_k)` yields `y_K ∈ [0, 1]^α` satisfying
`w · y_K ≤ B` and `∀ j, G_j(y_K) ≥ 1 - e^{-1} - n^2 / (2 K)`. -/
theorem multiConstraintContinuousGreedy_approx {ι : Type*}
    {g : ι → Finset α → ℝ}
    (hg0 : ∀ j, g j ∅ = 0)
    (hmono : ∀ j, Monotone (g j))
    (hsub : ∀ j, IsSubmodular (g j))
    (hg1 : ∀ j S, g j S ≤ 1)
    {w : α → ℝ} (hw : ∀ e, 0 ≤ w e) {B : ℝ}
    {K : ℕ} (hK : 0 < K)
    {dirs : ℕ → α → ℝ}
    (hdirs_cube : ∀ k < K, dirs k ∈ unitCube α)
    (hdirs_cost : ∀ k < K, ∑ e : α, w e * dirs k e ≤ B)
    (hdirs_prog : ∀ k < K, ∀ j : ι,
      1 - multilinearExt (g j) (continuousGreedyLoop (1 / (K : ℝ)) dirs k) ≤
        ∑ e : α, dirs k e * marginalVec (g j) (continuousGreedyLoop (1 / (K : ℝ)) dirs k) e) :
    let δ : ℝ := 1 / (K : ℝ)
    let yK := continuousGreedyLoop δ dirs K
    yK ∈ unitCube α ∧
      (∑ e : α, w e * yK e ≤ B) ∧
      ∀ j : ι,
        1 - Real.exp (-1) - ((Fintype.card α : ℝ) ^ 2) / (2 * (K : ℝ)) ≤
          multilinearExt (g j) yK := by
  intro δ yK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    exact (div_le_one hKpos).mpr hKge1
  refine ⟨continuousGreedyLoop_mem_unitCube hδ0 hδ1 hdirs_cube K le_rfl, ?_, ?_⟩
  · have hcost_le : ∀ k ≤ K,
        ∑ e : α, w e * continuousGreedyLoop δ dirs k e ≤ (k : ℝ) * δ * B := by
      intro k hk
      induction k with
      | zero => simp [continuousGreedyLoop]
      | succ m ih =>
        have hym := continuousGreedyLoop_mem_unitCube hδ0 hδ1 hdirs_cube m (Nat.le_of_succ_le hk)
        have hdm := hdirs_cube m hk
        have hstep :
            ∑ e : α, w e * continuousGreedyStep δ (dirs m) (continuousGreedyLoop δ dirs m) e ≤
              (∑ e : α, w e * continuousGreedyLoop δ dirs m e) +
                δ * ∑ e : α, w e * dirs m e := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun e _ => ?_
          unfold continuousGreedyStep
          have h1 : dirs m e * (1 - continuousGreedyLoop δ dirs m e) ≤ dirs m e := by
            nlinarith [(hdm e).1, (hym e).1]
          have h2 : δ * (dirs m e * (1 - continuousGreedyLoop δ dirs m e)) ≤ δ * dirs m e :=
            mul_le_mul_of_nonneg_left h1 hδ0
          have h3 := mul_le_mul_of_nonneg_left h2 (hw e)
          linarith
        have hcm := mul_le_mul_of_nonneg_left (hdirs_cost m hk) hδ0
        have ihm := ih (Nat.le_of_succ_le hk)
        change ∑ e : α, w e * continuousGreedyStep δ (dirs m) (continuousGreedyLoop δ dirs m) e ≤ _
        push_cast
        linarith
    have hKδ : (K : ℝ) * δ = 1 := by
      dsimp only [δ]
      field_simp
    simpa [yK, hKδ] using hcost_le K le_rfl
  · intro j
    have hprog := continuousGreedyLoop_progress (hg0 j) (hmono j) (hsub j) hδ0 hδ1
      zero_le_one zero_le_one hdirs_cube (fun k hk => hdirs_prog k hk j)
      (fun k hk e => by
        have hg_nonneg : 0 ≤ g j {e} :=
          nonneg_of_empty_nonneg_of_monotone (hg0 j).ge (hmono j) {e}
        nlinarith [(hdirs_cube k hk e).1, (hdirs_cube k hk e).2, hg1 j {e}])
    have hKδ : (K : ℝ) * δ = 1 := by
      dsimp only [δ]
      field_simp
    rw [neg_mul, hKδ, mul_one, mul_one] at hprog
    have herr :
        (K : ℝ) * ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / 2) * δ ^ 2 ≤
          ((Fintype.card α : ℝ) ^ 2) / (2 * (K : ℝ)) := by
      have hKδ2 : (K : ℝ) * δ ^ 2 = 1 / (K : ℝ) := by
        dsimp only [δ]
        field_simp
      have hn0 : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
      calc
        (K : ℝ) * ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / 2) * δ ^ 2
            = ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / 2) * ((K : ℝ) * δ ^ 2) := by
                ring
        _ = ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / 2) * (1 / (K : ℝ)) := by
              rw [hKδ2]
        _ ≤ ((Fintype.card α : ℝ) ^ 2 / 2) * (1 / (K : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              nlinarith
        _ = ((Fintype.card α : ℝ) ^ 2) / (2 * (K : ℝ)) := by ring
    linarith

end MultilinearExtension

end Papers.arxiv_2510_09050
