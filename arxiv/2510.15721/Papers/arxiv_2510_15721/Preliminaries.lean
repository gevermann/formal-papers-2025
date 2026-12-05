module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Dexter Kwan, "Quantum
   Worst-Case to Average-Case Reduction for Matrix-Vector Multiplication", arXiv:2510.15721,
   https://arxiv.org/abs/2510.15721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import CslibFrontier.Probability.Chernoff

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-!
# Preliminaries: Union Bound, Samplers, and Hardness Self-Amplification

This module formalizes Section 3.1, Section 3.4, and Section 3.5 of
Aggarwal and Kwan, *Quantum Worst-Case to Average-Case Reduction for Matrix-Vector Multiplication*
(`arXiv:2510.15721`):

* Lemma 3.1 (`union_bound`, `union_bound_fin_inter`): countable and finite-intersection union
  bounds.
* Definitions 3.3 and 3.4 (`WeightedBipartiteGraph`, `WeightedBipartiteGraph.IsSampler`,
  `WeightedBipartiteGraph.IsUnweightedSampler`): edge-weighted bipartite sampler graphs.
* Lemma 3.5 (`direct_product_lemma`, `direct_product_lemma_sharp`): the Direct Product Lemma
  of Hirahara and Shimizu (STOC 2023), proved unconditionally via
  `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`.
* Lemma 3.6 (`direct_product_theorem_verifiable`): the Direct Product Theorem for Verifiable
  Functions (Hirahara and Shimizu, STOC 2023), proved unconditionally from the Direct Product
  Lemma.
-/

namespace Papers.arxiv_2510_15721

open Finset BigOperators

/-! ### Section 3.1: Union Bound -/

/-- **Lemma 3.1 (Union Bound)**: for any countable family of events in a measure space, the
measure of their union is at most the sum of their measures. -/
public theorem union_bound {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (A : ℕ → Set Ω) : μ (⋃ i, A i) ≤ ∑' i, μ (A i) :=
  MeasureTheory.measure_iUnion_le A

/-- Finite intersection form of the union bound (Section 3.1): if each of `n` events holds with
probability at least `1 - δ` under a probability mass function `p`, then their intersection holds
with probability at least `1 - n * δ`. -/
public theorem union_bound_fin_inter {Ω : Type*} [Fintype Ω] (p : PMF Ω) {n : ℕ}
    (A : Fin n → Set Ω) [∀ i, DecidablePred (· ∈ A i)] {δ : ℝ}
    (hA : ∀ i, 1 - δ ≤ ∑ x with x ∈ A i, (p x).toReal) :
    1 - (n : ℝ) * δ ≤ ∑ x with ∀ i, x ∈ A i, (p x).toReal := by
  have hsum_one : ∑ x : Ω, (p x).toReal = 1 := by
    have htsum : ∑' x : Ω, p x = 1 := p.tsum_coe
    rw [tsum_fintype] at htsum
    have hne : ∀ x : Ω, p x ≠ ⊤ := fun x => PMF.apply_ne_top p x
    rw [← ENNReal.toReal_sum (fun x _ => hne x), htsum, ENNReal.toReal_one]
  have hcomp : ∀ i, ∑ x with x ∉ A i, (p x).toReal ≤ δ := by
    intro i
    have hpart : ∑ x with x ∈ A i, (p x).toReal + ∑ x with x ∉ A i, (p x).toReal = 1 := by
      rw [← hsum_one]
      exact Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ A i) (fun x => (p x).toReal)
    linarith [hA i]
  have hbad : ∑ x with ¬ (∀ i, x ∈ A i), (p x).toReal ≤ (n : ℝ) * δ := by
    have hle : ∑ x with ¬ (∀ i, x ∈ A i), (p x).toReal ≤
        ∑ i : Fin n, ∑ x with x ∉ A i, (p x).toReal := by
      calc ∑ x with ¬ (∀ i, x ∈ A i), (p x).toReal
          ≤ ∑ x : Ω, ∑ i : Fin n, if x ∉ A i then (p x).toReal else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : ∀ i, x ∈ A i
            · have h0 : (if ¬ (∀ i, x ∈ A i) then (p x).toReal else 0) = 0 := by simp [hx]
              rw [h0]
              exact Finset.sum_nonneg fun i _ => by
                by_cases hxi : x ∉ A i
                · simp [hxi, ENNReal.toReal_nonneg]
                · simp [hxi]
            · simp only [hx, not_false_eq_true, ↓reduceIte]
              push Not at hx
              obtain ⟨i₀, hi₀⟩ := hx
              calc (p x).toReal = (if x ∉ A i₀ then (p x).toReal else 0) := by simp [hi₀]
                _ ≤ ∑ i : Fin n, if x ∉ A i then (p x).toReal else 0 :=
                    Finset.single_le_sum (f := fun i => if x ∉ A i then (p x).toReal else 0)
                      (fun i _ => by
                        by_cases hxi : x ∉ A i
                        · simp [hxi, ENNReal.toReal_nonneg]
                        · simp [hxi])
                      (mem_univ i₀)
        _ = ∑ i : Fin n, ∑ x : Ω, if x ∉ A i then (p x).toReal else 0 := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ x with x ∉ A i, (p x).toReal := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_filter]
    calc ∑ x with ¬ (∀ i, x ∈ A i), (p x).toReal
        ≤ ∑ i : Fin n, ∑ x with x ∉ A i, (p x).toReal := hle
      _ ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => hcomp i
      _ = (n : ℝ) * δ := by simp
  have hpart : ∑ x with ∀ i, x ∈ A i, (p x).toReal +
      ∑ x with ¬ (∀ i, x ∈ A i), (p x).toReal = 1 := by
    rw [← hsum_one]
    exact Finset.sum_filter_add_sum_filter_not univ (fun x => ∀ i, x ∈ A i) (fun x => (p x).toReal)
  linarith

/-! ### Section 3.4: Edge-Weighted Bipartite Graphs and Samplers -/

/-- An edge-weighted bipartite graph `Q = (X, Y, W)` whose edge weights form a joint probability
distribution over `X × Y`. -/
public structure WeightedBipartiteGraph (X Y : Type*) [Fintype X] [Fintype Y] where
  /-- Normalized edge weight `W(x, y) ∈ [0, 1]`. -/
  weight : X → Y → ℝ
  /-- Edge weights are nonnegative. -/
  weight_nonneg : ∀ x y, 0 ≤ weight x y
  /-- Edge weights sum to `1`. -/
  sum_weight : ∑ x : X, ∑ y : Y, weight x y = 1

namespace WeightedBipartiteGraph

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Marginal distribution `μ(x) = ∑_y W(x, y)` on `X`. -/
public def marginalX (G : WeightedBipartiteGraph X Y) (x : X) : ℝ :=
  ∑ y : Y, G.weight x y

/-- Marginal distribution `ν(y) = ∑_x W(x, y)` on `Y`. -/
public def marginalY (G : WeightedBipartiteGraph X Y) (y : Y) : ℝ :=
  ∑ x : X, G.weight x y

public theorem marginalX_nonneg (G : WeightedBipartiteGraph X Y) (x : X) :
    0 ≤ G.marginalX x :=
  Finset.sum_nonneg fun y _ => G.weight_nonneg x y

public theorem marginalY_nonneg (G : WeightedBipartiteGraph X Y) (y : Y) :
    0 ≤ G.marginalY y :=
  Finset.sum_nonneg fun x _ => G.weight_nonneg x y

public theorem sum_marginalX (G : WeightedBipartiteGraph X Y) :
    ∑ x : X, G.marginalX x = 1 :=
  G.sum_weight

public theorem sum_marginalY (G : WeightedBipartiteGraph X Y) :
    ∑ y : Y, G.marginalY y = 1 := by
  simp only [marginalY]
  rw [Finset.sum_comm]
  exact G.sum_weight

/-- Expectation `E[w] = ∑_{y ∈ Y} ν(y) w(y)` of a measure `w : Y → ℝ`. -/
@[expose] public def expectY (G : WeightedBipartiteGraph X Y) (w : Y → ℝ) : ℝ :=
  ∑ y : Y, G.marginalY y * w y

public theorem expectY_eq (G : WeightedBipartiteGraph X Y) (w : Y → ℝ) :
    G.expectY w = ∑ y : Y, G.marginalY y * w y := rfl

/-- Conditional expectation `E[w(Y) | X = x] = (∑_y W(x, y) w(y)) / μ(x)`. -/
@[expose] public noncomputable def condExpectY (G : WeightedBipartiteGraph X Y)
    (w : Y → ℝ) (x : X) : ℝ :=
  (∑ y : Y, G.weight x y * w y) / G.marginalX x

/-- A `[0, 1]`-valued measure `w : Y → ℝ` is `ε`-dense if `E[w] ≥ ε`. -/
@[expose] public def IsDenseMeasure (G : WeightedBipartiteGraph X Y) (w : Y → ℝ) (ε : ℝ) : Prop :=
  (∀ y, w y ∈ Set.Icc (0 : ℝ) 1) ∧ ε ≤ G.expectY w

/-- A subset `U ⊆ Y` is `ε`-dense if `Pr[Y ∈ U] ≥ ε` under the marginal `ν`. -/
@[expose] public def IsDenseSubset (G : WeightedBipartiteGraph X Y) (U : Finset Y) (ε : ℝ) : Prop :=
  ε ≤ ∑ y ∈ U, G.marginalY y

/-- **Definition 3.3 (Sampler)**: `G` is a `(δ, c)`-sampler for density `ε` if for every
`ε`-dense measure `w : Y → [0, 1]`,
`Pr_{x ~ μ}[E[w(Y) | X = x] ≤ E[w(Y)] (1 - c)] ≤ δ`. -/
@[expose] public def IsSampler (G : WeightedBipartiteGraph X Y) (δ c ε : ℝ) : Prop :=
  ∀ w : Y → ℝ, G.IsDenseMeasure w ε →
    (∑ x : X, if 0 < G.marginalX x ∧ G.condExpectY w x ≤ G.expectY w * (1 - c)
      then G.marginalX x else 0) ≤ δ

/-- **Definition 3.4 (Sampler, unweighted / subset form)**: `G` is a `(δ, c)`-sampler for density
`ε` on subsets if for every `ε`-dense subset `U ⊆ Y`,
`Pr_{x ~ μ}[Pr[Y ∈ U | X = x] ≤ Pr[Y ∈ U] (1 - c)] ≤ δ`. -/
@[expose] public def IsUnweightedSampler (G : WeightedBipartiteGraph X Y) (δ c ε : ℝ) : Prop :=
  ∀ U : Finset Y, G.IsDenseSubset U ε →
    (∑ x : X, if 0 < G.marginalX x ∧
        (∑ y ∈ U, G.weight x y) / G.marginalX x ≤ (∑ y ∈ U, G.marginalY y) * (1 - c)
      then G.marginalX x else 0) ≤ δ

/-- Every weighted `(δ, c)`-sampler is also an unweighted `(δ, c)`-sampler for the same
parameters. -/
public theorem IsSampler.toUnweighted {G : WeightedBipartiteGraph X Y} {δ c ε : ℝ}
    (h : G.IsSampler δ c ε) : G.IsUnweightedSampler δ c ε := by
  classical
  intro U hU
  let w : Y → ℝ := fun y => if y ∈ U then 1 else 0
  have hexp : G.expectY w = ∑ y ∈ U, G.marginalY y := by
    simp only [expectY, w, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, univ_inter]
  have hcond : ∀ x, G.condExpectY w x = (∑ y ∈ U, G.weight x y) / G.marginalX x := by
    intro x
    simp only [condExpectY, w, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, univ_inter]
  have hw : G.IsDenseMeasure w ε := by
    refine ⟨fun y => ?_, by rwa [hexp]⟩
    simp only [w]
    split_ifs <;> simp
  have hres := h w hw
  simpa only [hexp, hcond] using hres

end WeightedBipartiteGraph

/-! ### Section 3.5: Direct Product Query Graph and Hardness Self-Amplification -/

section DirectProduct

/-- Product distribution weight `μ^k(y) = ∏_{j : Fin k} μ(y j)` as a real number. -/
@[expose] public noncomputable def prodWeight {X : Type*} (μ : PMF X) {k : ℕ}
    (y : Fin k → X) : ℝ :=
  ∏ j : Fin k, (μ (y j)).toReal

public theorem prodWeight_eq {X : Type*} (μ : PMF X) {k : ℕ} (y : Fin k → X) :
    prodWeight μ y = ∏ j : Fin k, (μ (y j)).toReal := rfl

public theorem prodWeight_nonneg {X : Type*} (μ : PMF X) {k : ℕ} (y : Fin k → X) :
    0 ≤ prodWeight μ y :=
  Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

public theorem prodWeight_eq_pi {X : Type*} [Finite X] (μ : PMF X) {k : ℕ} (y : Fin k → X) :
    prodWeight μ y = (Cslib.Probability.PMF.pi (fun _ : Fin k => μ) y).toReal := by
  rw [prodWeight, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]

public theorem sum_prodWeight {X : Type*} [Fintype X] (μ : PMF X) (k : ℕ) :
    ∑ y : Fin k → X, prodWeight μ y = 1 := by
  have hsum : ∑ x : X, (μ x).toReal = 1 := by
    have htsum : ∑' x : X, μ x = 1 := μ.tsum_coe
    rw [tsum_fintype] at htsum
    rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top μ x), htsum, ENNReal.toReal_one]
  simp only [prodWeight]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (x : X) => (μ x).toReal)]
  simp [hsum]

/-- The edge-weighted bipartite query graph `Q = (X, X^k, W)` of the direct product reduction `R`:
on input `x ~ μ`, sample `i ~ Unif(Fin k)` and `(x₁, …, xₖ) ~ μ^k`, and query
`(x₁, …, x_{i-1}, x, x_{i+1}, …, xₖ)`. Equivalently, sample `y ~ μ^k` and `i ~ Unif(Fin k)` and
pair `(y i, y)`. -/
public noncomputable def directProductGraph {X : Type*} [Fintype X] [DecidableEq X]
    (μ : PMF X) (k : ℕ) (hk : 0 < k) :
    WeightedBipartiteGraph X (Fin k → X) where
  weight x y := prodWeight μ y * ((#{i : Fin k | y i = x} : ℝ) / k)
  weight_nonneg x y := by
    have hp := prodWeight_nonneg μ y
    positivity
  sum_weight := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [Finset.sum_comm]
    have hrow : ∀ y : Fin k → X,
        ∑ x : X, prodWeight μ y * ((#{i : Fin k | y i = x} : ℝ) / k) = prodWeight μ y := by
      intro y
      rw [← Finset.mul_sum, ← Finset.sum_div]
      have hcard : ∑ x : X, (#{i : Fin k | y i = x} : ℝ) = k := by
        norm_cast
        have hpart : ∑ x : X, #{i : Fin k | y i = x} = #(univ : Finset (Fin k)) := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
          simp
        simpa using hpart
      rw [hcard, div_self hk0, mul_one]
    simp_rw [hrow]
    exact sum_prodWeight μ k

public theorem directProductGraph_marginalY {X : Type*} [Fintype X] [DecidableEq X]
    (μ : PMF X) {k : ℕ} (hk : 0 < k) (y : Fin k → X) :
    (directProductGraph μ k hk).marginalY y = prodWeight μ y := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [WeightedBipartiteGraph.marginalY, directProductGraph]
  rw [← Finset.mul_sum, ← Finset.sum_div]
  have hcard : ∑ x : X, (#{i : Fin k | y i = x} : ℝ) = k := by
    norm_cast
    have hpart : ∑ x : X, #{i : Fin k | y i = x} = #(univ : Finset (Fin k)) := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    simpa using hpart
  rw [hcard, div_self hk0, mul_one]

private theorem sum_prodWeight_update {X : Type*} [Fintype X] [DecidableEq X]
    (μ : PMF X) {k : ℕ} (i : Fin k) (x : X) (g : (Fin k → X) → ℝ) :
    ∑ y : Fin k → X, (if y i = x then prodWeight μ y * g y else 0) =
      (μ x).toReal * ∑ y : Fin k → X, prodWeight μ y * g (Function.update y i x) := by
  have hsum_one : ∑ a : X, (μ a).toReal = 1 := by
    have htsum : ∑' a : X, μ a = 1 := μ.tsum_coe
    rw [tsum_fintype] at htsum
    rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a), htsum, ENNReal.toReal_one]
  let e : (Fin k → X) ≃ X × ({j : Fin k // j ≠ i} → X) :=
    Equiv.piSplitAt i (fun _ => X)
  have hprod : ∀ (a : X) (z : {j : Fin k // j ≠ i} → X),
      prodWeight μ (e.symm (a, z)) =
        (μ a).toReal * ∏ j : {j : Fin k // j ≠ i}, (μ (z j)).toReal := by
    intro a z
    simp only [prodWeight]
    rw [← Finset.mul_prod_erase univ (fun j => (μ (e.symm (a, z) j)).toReal) (mem_univ i)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun j hj => ⟨j, (mem_erase.mp hj).1⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨j, hj⟩ _ => ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, rfl⟩) ?_
      intro j hj
      have hne : j ≠ i := (mem_erase.mp hj).1
      simp [e, hne]
  have hupd : ∀ (a : X) (z : {j : Fin k // j ≠ i} → X),
      Function.update (e.symm (a, z)) i x = e.symm (x, z) := by
    intro a z
    ext j
    by_cases hj : j = i
    · subst hj; simp [e]
    · simp [e, hj]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  conv_rhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hlhs : ∑ a : X, ∑ z : {j : Fin k // j ≠ i} → X,
      (if e.symm (a, z) i = x then prodWeight μ (e.symm (a, z)) * g (e.symm (a, z)) else 0) =
      (μ x).toReal * ∑ z : {j : Fin k // j ≠ i} → X,
        (∏ j : {j : Fin k // j ≠ i}, (μ (z j)).toReal) * g (e.symm (x, z)) := by
    have hinner : ∀ a : X,
        (∑ z : {j : Fin k // j ≠ i} → X,
          if e.symm (a, z) i = x then prodWeight μ (e.symm (a, z)) * g (e.symm (a, z)) else 0) =
        if a = x then (μ x).toReal * ∑ z : {j : Fin k // j ≠ i} → X,
          (∏ j : {j : Fin k // j ≠ i}, (μ (z j)).toReal) * g (e.symm (x, z)) else 0 := by
      intro a
      by_cases hax : a = x
      · subst hax
        simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have heq : e.symm (a, z) i = a := by simp [e]
        rw [heq]
        simp [hprod a z, mul_assoc]
      · simp only [hax, ↓reduceIte]
        refine Finset.sum_eq_zero fun z _ => ?_
        have heq : e.symm (a, z) i = a := by simp [e]
        rw [heq]
        simp [hax]
    simp_rw [hinner]
    simp
  have hrhs : ∑ a : X, ∑ z : {j : Fin k // j ≠ i} → X,
      prodWeight μ (e.symm (a, z)) * g (Function.update (e.symm (a, z)) i x) =
      ∑ z : {j : Fin k // j ≠ i} → X,
        (∏ j : {j : Fin k // j ≠ i}, (μ (z j)).toReal) * g (e.symm (x, z)) := by
    simp_rw [hprod, hupd, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum_one, one_mul]
  rw [hlhs, hrhs]

/-- Joint weighted sum identity for `directProductGraph`: summing `W(x, y) w(y)` over `y` equals
`μ(x)` times the average of `w(Function.update y i x)` over `i ~ Fin k` and `y ~ μ^k`. -/
public theorem directProductGraph_sum_weight_mul {X : Type*} [Fintype X] [DecidableEq X]
    (μ : PMF X) {k : ℕ} (hk : 0 < k) (w : (Fin k → X) → ℝ) (x : X) :
    ∑ y : Fin k → X, (directProductGraph μ k hk).weight x y * w y =
      (μ x).toReal * ((∑ i : Fin k, ∑ y : Fin k → X,
        prodWeight μ y * w (Function.update y i x)) / k) := by
  simp only [directProductGraph]
  have h1 : ∀ y : Fin k → X,
      prodWeight μ y * ((#{i : Fin k | y i = x} : ℝ) / k) * w y =
        (∑ i : Fin k, if y i = x then prodWeight μ y * w y else 0) / k := by
    intro y
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  simp_rw [h1, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [sum_prodWeight_update μ _ x w]
  rw [← Finset.mul_sum, mul_div_assoc]

public theorem directProductGraph_marginalX {X : Type*} [Fintype X] [DecidableEq X]
    (μ : PMF X) {k : ℕ} (hk : 0 < k) (x : X) :
    (directProductGraph μ k hk).marginalX x = (μ x).toReal := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h := directProductGraph_sum_weight_mul μ hk (fun _ => 1) x
  simp only [mul_one] at h
  change ∑ y : Fin k → X, (directProductGraph μ k hk).weight x y = (μ x).toReal
  rw [h]
  simp only [sum_prodWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, div_self hk0, mul_one]

/-- Conditional expectation in `directProductGraph` equals the exact reduction expectation:
sample `i ~ Fin k` and `y ~ μ^k`, and evaluate `w` at `Function.update y i x`. -/
public theorem directProductGraph_condExpectY {X : Type*} [Fintype X] [DecidableEq X]
    (μ : PMF X) {k : ℕ} (hk : 0 < k) (w : (Fin k → X) → ℝ) {x : X} (hx : 0 < (μ x).toReal) :
    (directProductGraph μ k hk).condExpectY w x =
      (∑ i : Fin k, ∑ y : Fin k → X, prodWeight μ y * w (Function.update y i x)) / k := by
  rw [WeightedBipartiteGraph.condExpectY, directProductGraph_marginalX,
    directProductGraph_sum_weight_mul, mul_div_cancel_left₀ _ hx.ne']

/-- **Sharp Direct Product Lemma** (strengthening Lemma 3.5 by keeping the `1 - c / 2` factor):
if `0 < c < 1`, `0 ≤ δ`, and `2 (1 - c / 2) exp(-k c² δ / 8) ≤ c ε`, then
`directProductGraph μ k hk` is a `(δ, c)`-sampler for density `ε`. -/
public theorem direct_product_lemma_sharp {X : Type*} [Fintype X] [DecidableEq X]
    (μ : PMF X) {k : ℕ} (hk : 0 < k) {δ c ε : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 ≤ δ)
    (hcond : 2 * (1 - c / 2) * Real.exp (-((k : ℝ) * c ^ 2 * δ / 8)) ≤ c * ε) :
    (directProductGraph μ k hk).IsSampler δ c ε := by
  intro w ⟨hw_range, hw_dense⟩
  classical
  set G := directProductGraph μ k hk
  set ε' := G.expectY w
  have hε' : ε ≤ ε' := hw_dense
  let B : Finset X := univ.filter fun x =>
    0 < G.marginalX x ∧ G.condExpectY w x ≤ ε' * (1 - c)
  change ∑ x : X, (if 0 < G.marginalX x ∧ G.condExpectY w x ≤ ε' * (1 - c)
      then G.marginalX x else 0) ≤ δ
  rw [← Finset.sum_filter]
  change ∑ x ∈ B, G.marginalX x ≤ δ
  by_contra hlt
  push Not at hlt
  set p := ∑ x ∈ B, G.marginalX x
  have hp_gt : δ < p := hlt
  have hp_pos : 0 < p := hδ.trans_lt hp_gt
  have hp_eq : p = ∑ x ∈ B, (μ x).toReal :=
    Finset.sum_congr rfl fun x _ => directProductGraph_marginalX μ hk x
  set S := ∑ x ∈ B, ∑ y : Fin k → X, G.weight x y * w y
  have hS_upper : S ≤ p * (ε' * (1 - c)) := by
    calc S = ∑ x ∈ B, G.marginalX x * G.condExpectY w x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hmx : 0 < G.marginalX x := (mem_filter.mp hx).2.1
          rw [WeightedBipartiteGraph.condExpectY, mul_div_cancel₀ _ hmx.ne']
      _ ≤ ∑ x ∈ B, G.marginalX x * (ε' * (1 - c)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hmx : 0 < G.marginalX x := (mem_filter.mp hx).2.1
          have hce := (mem_filter.mp hx).2.2
          exact mul_le_mul_of_nonneg_left hce hmx.le
      _ = p * (ε' * (1 - c)) := by rw [← Finset.sum_mul]
  let score : Fin k → X → ℝ := fun _ x => if x ∈ B then 1 else 0
  let N : (Fin k → X) → ℝ := fun y => ∑ i : Fin k, score i (y i)
  have hS_eq : S = ∑ y : Fin k → X, prodWeight μ y * w y * (N y / k) := by
    simp only [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [G, directProductGraph]
    have hcount : ∑ x ∈ B, (#{i : Fin k | y i = x} : ℝ) = N y := by
      simp only [N, score, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : y i ∈ B
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : y i ≠ x := fun h => hi (h ▸ hx)
        simp [hne]
    calc ∑ x ∈ B, prodWeight μ y * ((#{i : Fin k | y i = x} : ℝ) / k) * w y
        = prodWeight μ y * w y * ((∑ x ∈ B, (#{i : Fin k | y i = x} : ℝ)) / k) := by
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = prodWeight μ y * w y * (N y / k) := by rw [hcount]
  let E_bad : Set (Fin k → X) := {y | N y ≤ (1 - c / 2) * ((k : ℝ) * p)}
  let P_bad : ℝ := ∑ y with N y ≤ (1 - c / 2) * ((k : ℝ) * p), prodWeight μ y
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hS_lower : (1 - c / 2) * p * (ε' - P_bad) ≤ S := by
    have h1 : (1 - c / 2) * p * (ε' - P_bad) ≤
        ∑ y with ¬ (N y ≤ (1 - c / 2) * ((k : ℝ) * p)),
          prodWeight μ y * w y * ((1 - c / 2) * p) := by
      have hexp : ε' = ∑ y : Fin k → X, prodWeight μ y * w y := by
        simp only [ε', WeightedBipartiteGraph.expectY]
        refine Finset.sum_congr rfl fun y _ => by rw [directProductGraph_marginalY]
      have hsplit : ∑ y with ¬ (N y ≤ (1 - c / 2) * ((k : ℝ) * p)), prodWeight μ y * w y +
          ∑ y with N y ≤ (1 - c / 2) * ((k : ℝ) * p), prodWeight μ y * w y = ε' := by
        rw [hexp, add_comm]
        exact Finset.sum_filter_add_sum_filter_not univ _ _
      have hbad_le : ∑ y with N y ≤ (1 - c / 2) * ((k : ℝ) * p), prodWeight μ y * w y ≤ P_bad := by
        refine Finset.sum_le_sum fun y _ => ?_
        calc prodWeight μ y * w y ≤ prodWeight μ y * 1 :=
              mul_le_mul_of_nonneg_left (hw_range y).2 (prodWeight_nonneg μ y)
          _ = prodWeight μ y := mul_one _
      rw [← Finset.sum_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
    have h2 : ∑ y with ¬ (N y ≤ (1 - c / 2) * ((k : ℝ) * p)),
          prodWeight μ y * w y * ((1 - c / 2) * p) ≤ S := by
      rw [hS_eq]
      calc ∑ y with ¬ (N y ≤ (1 - c / 2) * ((k : ℝ) * p)),
              prodWeight μ y * w y * ((1 - c / 2) * p)
          ≤ ∑ y with ¬ (N y ≤ (1 - c / 2) * ((k : ℝ) * p)),
              prodWeight μ y * w y * (N y / k) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hny : (1 - c / 2) * ((k : ℝ) * p) < N y := not_le.mp (mem_filter.mp hy).2
            have hdiv : (1 - c / 2) * p ≤ N y / k := by
              rw [le_div_iff₀ hk_pos]
              linarith
            exact mul_le_mul_of_nonneg_left hdiv
              (mul_nonneg (prodWeight_nonneg μ y) (hw_range y).1)
        _ ≤ ∑ y : Fin k → X, prodWeight μ y * w y * (N y / k) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun y => ?_
            have hNy : 0 ≤ N y := Finset.sum_nonneg fun i _ => by
              simp only [score]; split_ifs <;> linarith
            exact mul_nonneg (mul_nonneg (prodWeight_nonneg μ y) (hw_range y).1)
              (div_nonneg hNy hk_pos.le)
    exact h1.trans h2
  have hP_bad_eq : P_bad =
      ((Cslib.Probability.PMF.pi (fun _ : Fin k => μ)).toOuterMeasure E_bad).toReal := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun y _ => by
        by_cases hy : y ∈ E_bad
        · simp only [Set.indicator_of_mem hy]; exact PMF.apply_ne_top _ _
        · simp [Set.indicator_of_notMem hy])]
    simp only [P_bad, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : N y ≤ (1 - c / 2) * ((k : ℝ) * p)
    · have hy' : y ∈ E_bad := hy
      simp [hy, hy', prodWeight_eq_pi]
    · have hy' : y ∉ E_bad := hy
      simp [hy, hy']
  have hchernoff : P_bad ≤ Real.exp (-((k : ℝ) * c ^ 2 * p / 8)) := by
    rw [hP_bad_eq]
    have hmean : (k : ℝ) * p ≤ ∑ i : Fin k, ∑ x : X, (μ x).toReal * score i x := by
      have hinner : ∀ i : Fin k, ∑ x : X, (μ x).toReal * score i x = p := by
        intro i
        rw [hp_eq]
        simp only [score, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, univ_inter]
      simp_rw [hinner]
      simp
    have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin k => μ) score
      (fun _ x _ => by simp only [score]; split_ifs <;> simp) hmean (by linarith : (0 : ℝ) ≤ c / 2)
    have hring : -((c / 2) ^ 2 * ((k : ℝ) * p) / 2) = -((k : ℝ) * c ^ 2 * p / 8) := by ring
    rwa [hring] at hch
  have hexp_strict : Real.exp (-((k : ℝ) * c ^ 2 * p / 8)) <
      Real.exp (-((k : ℝ) * c ^ 2 * δ / 8)) := by
    apply Real.exp_lt_exp.mpr
    have hkc : 0 < (k : ℝ) * c ^ 2 / 8 := by positivity
    nlinarith
  have hP_lt : P_bad < Real.exp (-((k : ℝ) * c ^ 2 * δ / 8)) := hchernoff.trans_lt hexp_strict
  have hcomb : (1 - c / 2) * p * (ε' - P_bad) ≤ p * (ε' * (1 - c)) := hS_lower.trans hS_upper
  have hcancel : (1 - c / 2) * (ε' - P_bad) ≤ ε' * (1 - c) := by
    have : p * ((1 - c / 2) * (ε' - P_bad)) ≤ p * (ε' * (1 - c)) := by linarith
    exact le_of_mul_le_mul_left this hp_pos
  have hkey : c * ε' ≤ 2 * (1 - c / 2) * P_bad := by linarith
  have h1c : 0 < 2 * (1 - c / 2) := by linarith
  have hstrict : 2 * (1 - c / 2) * P_bad < 2 * (1 - c / 2) *
      Real.exp (-((k : ℝ) * c ^ 2 * δ / 8)) :=
    mul_lt_mul_of_pos_left hP_lt h1c
  have hce : c * ε ≤ c * ε' := mul_le_mul_of_nonneg_left hε' hc0.le
  linarith

/-- **Lemma 3.5 (Direct Product Lemma)** [Hirahara and Shimizu, STOC 2023]:
the query graph of the `k`-wise direct product reduction is a `(δ, c)`-sampler for density `ε`
whenever `2 exp(-k c² δ / 8) ≤ c ε`. -/
public theorem direct_product_lemma {X : Type*} [Fintype X] [DecidableEq X]
    (μ : PMF X) {k : ℕ} (hk : 0 < k) {δ c ε : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hδ : 0 ≤ δ)
    (hcond : 2 * Real.exp (-((k : ℝ) * c ^ 2 * δ / 8)) ≤ c * ε) :
    (directProductGraph μ k hk).IsSampler δ c ε := by
  refine direct_product_lemma_sharp μ hk hc0 hc1 hδ ?_
  have hle : 2 * (1 - c / 2) * Real.exp (-((k : ℝ) * c ^ 2 * δ / 8)) ≤
      2 * Real.exp (-((k : ℝ) * c ^ 2 * δ / 8)) := by
    have hexp : 0 ≤ Real.exp (-((k : ℝ) * c ^ 2 * δ / 8)) := (Real.exp_pos _).le
    nlinarith
  exact hle.trans hcond

/-! ### Lemma 3.6: Direct Product Theorem for Verifiable Functions -/

/-- One trial of the direct-product reduction `R^M(x)` with exact verification of `f`:
sample `i ~ Unif(Fin k)` and `y ~ μ^k`, query `M (Function.update y i x)`, and return `some (z i)`
if `z i = f x` and `none` otherwise. -/
public noncomputable def directProductTrial {X Out : Type*} [Finite X] [DecidableEq Out]
    (f : X → Out) (μ : PMF X) {k : ℕ} (hk : 0 < k)
    (M : (Fin k → X) → PMF (Fin k → Out)) (x : X) : PMF (Option Out) :=
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin k)).bind fun i =>
    (Cslib.Probability.PMF.pi (fun _ : Fin k => μ)).bind fun y =>
      (M (Function.update y i x)).map fun z =>
        if z i = f x then some (z i) else none

/-- Repeat a verifiable trial `R` times independently, returning the first verified `some a`
if any trial succeeds and `none` otherwise. -/
public noncomputable def repeatVerifiable {Out : Type*}
    (trial : PMF (Option Out)) : ℕ → PMF (Option Out)
  | 0 => PMF.pure none
  | R + 1 => trial.bind fun r =>
      match r with
      | some a => PMF.pure (some a)
      | none => repeatVerifiable trial R

private theorem pmf_option_none_add_some {Out : Type*} (q : PMF (Option Out)) (a : Out)
    (hsupp : ∀ b, b ≠ a → q (some b) = 0) :
    q none + q (some a) = 1 := by
  classical
  have htot : ∑' o : Option Out, q o = 1 := q.tsum_coe
  have hfin : ∑' o : Option Out, q o = ∑ o ∈ ({none, some a} : Finset (Option Out)), q o := by
    refine tsum_eq_sum fun o ho => ?_
    cases o with
    | none => exact absurd (by simp) ho
    | some b =>
      have hba : b ≠ a := fun h => ho (by simp [h])
      exact hsupp b hba
  rw [hfin] at htot
  have hne : (none : Option Out) ≠ some a := by simp
  simpa [Finset.sum_pair hne] using htot

private theorem repeatVerifiable_none {Out : Type*} (trial : PMF (Option Out)) (R : ℕ) :
    (repeatVerifiable trial R none).toReal = (trial none).toReal ^ R := by
  induction R with
  | zero => simp [repeatVerifiable]
  | succ R ih =>
    simp only [repeatVerifiable, PMF.bind_apply]
    have htsum : (∑' r : Option Out, trial r *
        (match r with | some a => PMF.pure (some a) | none => repeatVerifiable trial R) none) =
        trial none * repeatVerifiable trial R none := by
      refine tsum_eq_single none fun r hr => ?_
      cases r with
      | none => exact absurd rfl hr
      | some a => simp
    rw [htsum, ENNReal.toReal_mul, ih, pow_succ']

private theorem repeatVerifiable_some {Out : Type*}
    (trial : PMF (Option Out)) (a : Out)
    (hsupport : ∀ b, b ≠ a → trial (some b) = 0) (R : ℕ) :
    (repeatVerifiable trial R (some a)).toReal = 1 - (trial none).toReal ^ R := by
  have hsupp : ∀ b, b ≠ a → repeatVerifiable trial R (some b) = 0 := by
    induction R with
    | zero => intro b _; simp [repeatVerifiable]
    | succ R ih =>
      intro b hb
      simp only [repeatVerifiable, PMF.bind_apply, tsum_eq_zero_iff]
      intro r
      cases r with
      | none => simp [ih b hb]
      | some c =>
        by_cases hcb : c = b
        · subst hcb; simp [hsupport c hb]
        · simp [PMF.pure_apply, Ne.symm hcb]
  have hsum_all := pmf_option_none_add_some (repeatVerifiable trial R) a hsupp
  have h1 : (repeatVerifiable trial R none).toReal +
      (repeatVerifiable trial R (some a)).toReal = 1 := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hsum_all,
      ENNReal.toReal_one]
  rw [repeatVerifiable_none] at h1
  linarith

private theorem directProductTrial_some_eq_zero {X Out : Type*} [Finite X] [DecidableEq Out]
    (f : X → Out) (μ : PMF X) {k : ℕ} (hk : 0 < k)
    (M : (Fin k → X) → PMF (Fin k → Out)) (x : X) {b : Out} (hb : b ≠ f x) :
    directProductTrial f μ hk M x (some b) = 0 := by
  simp only [directProductTrial, PMF.bind_apply, PMF.map_apply, tsum_eq_zero_iff]
  intro i; simp only [mul_eq_zero]; right
  rw [tsum_eq_zero_iff]; intro y; simp only [mul_eq_zero]; right
  rw [tsum_eq_zero_iff]; intro z
  by_cases hzi : z i = f x
  · simp [hzi, hb]
  · simp [hzi]

private theorem directProductTrial_some_ge {X Out : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq Out] (f : X → Out) (μ : PMF X) {k : ℕ} (hk : 0 < k)
    (M : (Fin k → X) → PMF (Fin k → Out)) (x : X) (hx : 0 < (μ x).toReal) :
    (directProductGraph μ k hk).condExpectY
        (fun y => (M y (fun j => f (y j))).toReal) x ≤
      (directProductTrial f μ hk M x (some (f x))).toReal := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [directProductGraph_condExpectY μ hk _ hx]
  have htrial : (directProductTrial f μ hk M x (some (f x))).toReal =
      (∑ i : Fin k, ∑ y : Fin k → X, prodWeight μ y *
        ((M (Function.update y i x)).toOuterMeasure {z | z i = f x}).toReal) / k := by
    simp only [directProductTrial, PMF.bind_apply, PMF.map_apply,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [tsum_fintype, ENNReal.toReal_sum (fun i _ => by
      refine ENNReal.mul_ne_top (by simp [hk.ne']) ?_
      exact ne_top_of_le_ne_top ENNReal.one_ne_top (by
        calc ∑' y, Cslib.Probability.PMF.pi (fun _ : Fin k => μ) y * _
            ≤ ∑' y, Cslib.Probability.PMF.pi (fun _ : Fin k => μ) y * 1 := by
              refine tsum_le_tsum fun y => mul_le_mul_of_nonneg_left ?_ zero_le
              rw [← (M (Function.update y i x)).tsum_coe]
              exact tsum_le_tsum fun z => by split_ifs <;> simp
          _ = 1 := by
              simp only [mul_one]
              exact (Cslib.Probability.PMF.pi (fun _ : Fin k => μ)).tsum_coe))]
    rw [div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    congr 1
    rw [tsum_fintype, ENNReal.toReal_sum (fun y _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [← (M (Function.update y i x)).tsum_coe]
        exact tsum_le_tsum fun z => by split_ifs <;> simp)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.toReal_mul, ← prodWeight_eq_pi]
    congr 1
    rw [PMF.toOuterMeasure_apply]
    congr 1
    refine tsum_congr fun z => ?_
    by_cases hz : z i = f x
    · simp [hz]
    · simp [hz]
  rw [htrial]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun y _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (prodWeight_nonneg μ y)
  have hmem : (fun j => f (Function.update y i x j)) ∈ {z : Fin k → Out | z i = f x} := by
    simp
  have hle : M (Function.update y i x) (fun j => f (Function.update y i x j)) ≤
      (M (Function.update y i x)).toOuterMeasure {z | z i = f x} := by
    rw [PMF.toOuterMeasure_apply]
    calc M (Function.update y i x) (fun j => f (Function.update y i x j))
        = Set.indicator {z | z i = f x} (M (Function.update y i x))
            (fun j => f (Function.update y i x j)) := by simp [hmem]
      _ ≤ ∑' z, Set.indicator {z | z i = f x} (M (Function.update y i x)) z :=
          le_tsum (f := Set.indicator {z | z i = f x} (M (Function.update y i x))) _
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [PMF.toOuterMeasure_apply, ← (M (Function.update y i x)).tsum_coe]
    exact tsum_le_tsum fun z => Set.indicator_le_self _ _ z)) hle

/-- **Lemma 3.6 (Direct Product Theorem for Verifiable Function)**
[Hirahara and Shimizu, STOC 2023]:
if `k > 0`, `δ ∈ (0, 1)`, `ε > 0`, `4 exp(-δ k / 32) ≤ ε`, and `M` solves the `k`-wise direct
product `(f^k, μ^k)` with success probability at least `ε`, then repeating the verifiable
1-query reduction `R = ⌈4 log(2 / δ) / ε⌉` times yields a randomized algorithm `M'` that solves
`(f, μ)` with success probability at least `1 - δ`. -/
public theorem direct_product_theorem_verifiable {X Out : Type*} [Fintype X] [DecidableEq Out]
    (f : X → Out) (μ : PMF X) {k : ℕ} (hk : 0 < k) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε)
    (hcond : 4 * Real.exp (-(δ * k / 32)) ≤ ε)
    (M : (Fin k → X) → PMF (Fin k → Out))
    (hM : ε ≤ ∑ y : Fin k → X, prodWeight μ y * (M y (fun j => f (y j))).toReal) :
    let R : ℕ := Nat.ceil (4 * Real.log (2 / δ) / ε)
    (R : ℝ) ≤ 4 * Real.log (2 / δ) / ε + 1 ∧
      1 - δ ≤ ∑ x : X, (μ x).toReal *
        (repeatVerifiable (directProductTrial f μ hk M x) R (some (f x))).toReal := by
  classical
  set R : ℕ := Nat.ceil (4 * Real.log (2 / δ) / ε)
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hR_nonneg : 0 ≤ 4 * Real.log (2 / δ) / ε := by positivity
  refine ⟨(Nat.ceil_lt_add_one hR_nonneg).le, ?_⟩
  set c : ℝ := (Real.sqrt 2)⁻¹
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hc0 : 0 < c := inv_pos.mpr hsq2_pos
  have hc1 : c < 1 := inv_lt_one_of_one_lt₀ hsq2_gt
  have hc_sq : c ^ 2 = 1 / 2 := by
    simp only [c, inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have hsampler_cond : 2 * Real.exp (-((k : ℝ) * c ^ 2 * (δ / 2) / 8)) ≤ c * ε := by
    have hexp_eq : -((k : ℝ) * c ^ 2 * (δ / 2) / 8) = -(δ * k / 32) := by
      rw [hc_sq]; ring
    rw [hexp_eq]
    have h4c : 2 ≤ 4 * c := by
      have hsq2_le : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left zero_le_two]; norm_num
      simp only [c]
      rw [← div_eq_mul_inv, le_div_iff₀ hsq2_pos]
      linarith
    calc 2 * Real.exp (-(δ * k / 32))
        ≤ (4 * c) * Real.exp (-(δ * k / 32)) :=
          mul_le_mul_of_nonneg_right h4c (Real.exp_pos _).le
      _ = c * (4 * Real.exp (-(δ * k / 32))) := by ring
      _ ≤ c * ε := mul_le_mul_of_nonneg_left hcond hc0.le
  have hsampler :=
    direct_product_lemma μ hk hc0 hc1 (by linarith : (0 : ℝ) ≤ δ / 2) hsampler_cond
  let w : (Fin k → X) → ℝ := fun y => (M y (fun j => f (y j))).toReal
  have hw_dense : (directProductGraph μ k hk).IsDenseMeasure w ε := by
    refine ⟨fun y => ⟨ENNReal.toReal_nonneg, ?_⟩, ?_⟩
    · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    · simp only [WeightedBipartiteGraph.expectY]
      simpa [directProductGraph_marginalY] using hM
  have hbad := hsampler w hw_dense
  have h1mc : (1 / 4 : ℝ) ≤ 1 - c := by
    have hsq2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) zero_le_two]; norm_num
    have hcle : c ≤ 3 / 4 := by
      simp only [c]
      rw [inv_le_iff_one_le_mul₀ hsq2_pos]
      linarith
    linarith
  have hR_exp : Real.exp (-(R : ℝ) * (ε / 4)) ≤ δ / 2 := by
    have hRge : 4 * Real.log (2 / δ) / ε ≤ R := Nat.le_ceil _
    have hmul : Real.log (2 / δ) ≤ (R : ℝ) * (ε / 4) := by
      have := mul_le_mul_of_nonneg_right hRge (by positivity : (0 : ℝ) ≤ ε / 4)
      have hsimp : 4 * Real.log (2 / δ) / ε * (ε / 4) = Real.log (2 / δ) := by
        field_simp
      linarith
    calc Real.exp (-(R : ℝ) * (ε / 4))
        ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
      _ = (2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = δ / 2 := by field_simp
  have hgood_succ : ∀ x : X, 0 < (μ x).toReal →
      (directProductGraph μ k hk).expectY w * (1 - c) <
        (directProductGraph μ k hk).condExpectY w x →
      1 - δ / 2 ≤ (repeatVerifiable (directProductTrial f μ hk M x) R (some (f x))).toReal := by
    intro x hx hce
    rw [repeatVerifiable_some _ _ (fun b hb => directProductTrial_some_eq_zero f μ hk M x hb)]
    have htsum := pmf_option_none_add_some (directProductTrial f μ hk M x) (f x)
      (fun b hb => directProductTrial_some_eq_zero f μ hk M x hb)
    have hnone_eq : (directProductTrial f μ hk M x none).toReal =
        1 - (directProductTrial f μ hk M x (some (f x))).toReal := by
      have h1 : (directProductTrial f μ hk M x none).toReal +
          (directProductTrial f μ hk M x (some (f x))).toReal = 1 := by
        rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), htsum,
          ENNReal.toReal_one]
      linarith
    have hprob_ge : ε / 4 ≤ (directProductTrial f μ hk M x (some (f x))).toReal := by
      have h1 : ε / 4 ≤ (directProductGraph μ k hk).expectY w * (1 - c) := by
        have : ε * (1 / 4) ≤ (directProductGraph μ k hk).expectY w * (1 - c) :=
          mul_le_mul hw_dense.2 h1mc (by norm_num) (hε.le.trans hw_dense.2)
        linarith
      exact h1.trans (hce.le.trans (directProductTrial_some_ge f μ hk M x hx))
    have hnone_le : (directProductTrial f μ hk M x none).toReal ≤ Real.exp (-(ε / 4)) := by
      have hle : (directProductTrial f μ hk M x none).toReal ≤ 1 - ε / 4 := by linarith
      exact hle.trans (by linarith [Real.add_one_le_exp (-(ε / 4))])
    have hpow : (directProductTrial f μ hk M x none).toReal ^ R ≤ δ / 2 := by
      calc (directProductTrial f μ hk M x none).toReal ^ R
          ≤ (Real.exp (-(ε / 4))) ^ R :=
            pow_le_pow_left₀ ENNReal.toReal_nonneg hnone_le R
        _ = Real.exp (-(R : ℝ) * (ε / 4)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ δ / 2 := hR_exp
    linarith
  let Bad : Finset X := univ.filter fun x =>
    0 < (directProductGraph μ k hk).marginalX x ∧
      (directProductGraph μ k hk).condExpectY w x ≤
        (directProductGraph μ k hk).expectY w * (1 - c)
  have hsum_one : ∑ x : X, (μ x).toReal = 1 := by
    have htsum : ∑' x : X, μ x = 1 := μ.tsum_coe
    rw [tsum_fintype] at htsum
    rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top μ x), htsum, ENNReal.toReal_one]
  have hBad_le : ∑ x ∈ Bad, (μ x).toReal ≤ δ / 2 := by
    have h1 : ∑ x ∈ Bad, (directProductGraph μ k hk).marginalX x ≤ δ / 2 := by
      simpa only [Bad, Finset.sum_filter] using hbad
    refine (Finset.sum_congr rfl fun x _ => (directProductGraph_marginalX μ hk x).symm).trans_le h1
  have hGood_ge : 1 - δ / 2 ≤ ∑ x with x ∉ Bad, (μ x).toReal := by
    have hpart : ∑ x ∈ Bad, (μ x).toReal + ∑ x with x ∉ Bad, (μ x).toReal = 1 := by
      rw [← hsum_one]
      have h1 :=
        Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ Bad) (fun x => (μ x).toReal)
      simpa [Finset.filter_mem_eq_inter] using h1
    linarith
  calc 1 - δ ≤ (1 - δ / 2) * (1 - δ / 2) := by nlinarith
    _ ≤ (∑ x with x ∉ Bad, (μ x).toReal) * (1 - δ / 2) :=
        mul_le_mul_of_nonneg_right hGood_ge (by linarith)
    _ = ∑ x with x ∉ Bad, (μ x).toReal * (1 - δ / 2) := Finset.sum_mul _ _ _
    _ ≤ ∑ x with x ∉ Bad, (μ x).toReal *
          (repeatVerifiable (directProductTrial f μ hk M x) R (some (f x))).toReal := by
        refine Finset.sum_le_sum fun x hx => ?_
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := μ x)) with hx0 | hxpos
        · rw [← hx0]; simp
        · have hx_notBad : x ∉ Bad := (mem_filter.mp hx).2
          have hmx : 0 < (directProductGraph μ k hk).marginalX x := by
            rwa [directProductGraph_marginalX]
          have hce : (directProductGraph μ k hk).expectY w * (1 - c) <
              (directProductGraph μ k hk).condExpectY w x := by
            by_contra hle
            push Not at hle
            exact hx_notBad (mem_filter.mpr ⟨mem_univ x, hmx, hle⟩)
          exact mul_le_mul_of_nonneg_left (hgood_succ x hxpos hce) hxpos.le
    _ ≤ ∑ x : X, (μ x).toReal *
          (repeatVerifiable (directProductTrial f μ hk M x) R (some (f x))).toReal := by
        refine Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg

end DirectProduct

end Papers.arxiv_2510_15721
