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

public import Papers.arxiv_2510_15721.Preliminaries
public import Papers.arxiv_2510_15721.TwoPhaseVerify
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 5 Reduction Stages: Lemma 5.1 through Corollary 5.5

This module formalizes the intermediate stages of the quantum worst-case to average-case
reduction for Matrix-Vector Multiplication in Section 5.1 of Aggarwal and Kwan
(`arXiv:2510.15721`):

* `IsGoodVector` and **Lemma 5.1** (`good_vectors_density`): at least `(α / 2) * |F^n|` vectors
  are good (`Pr_{M, ALG}[ALG^{M, v} = Mv] ≥ α / 2`).
* **Lemma 5.2** (`alg1Circuit`, `alg1_exists`): given a good vector `v` and `k * d ≤ n` with
  `4 exp(-k / 3200) ≤ α`, constructs `ALG₁` solving `M ∈ F^{d × n}` with `≥ 0.99` success
  probability on `≥ 0.99` of matrices `M`, using `O(α⁻¹ (Q(n) + n^{3/2}))` matrix queries.
* **Corollary 5.3** (`alg2Circuit`, `alg2_exists`): via Blum–Luby–Rubinfeld matrix splitting
  `M = R₁ + (M - R₁)`, constructs `ALG₂` succeeding on every `M ∈ F^{d × n}` (for good `v`) with
  probability `≥ 0.96`.
* **Lemma 5.4** (`alg3Circuit`, `alg3_exists`): embeds `M ∈ F^{d × d}` and `v ∈ F^d` into a random
  block of `(M', vbar)` and amplifies via `twoPhaseVerifyCircuit` to construct `ALG₃` solving
  every `M ∈ F^{d × d}` with `≥ 0.99` success probability on `≥ 0.99` of vectors `v ∈ F^d`, using
  `O(α⁻² (Q(n) + n^{3/2}))` matrix queries.
* **Corollary 5.5** (`alg4Circuit`, `alg4_exists`): via vector splitting `v = r₁ + (v - r₁)`,
  constructs `ALG₄` succeeding on every `M ∈ F^{d × d}` and every `v ∈ F^d` with probability
  `≥ 0.96`, using `O(α⁻² (Q(n) + n^{3/2}))` matrix queries.

All stages are proved for general `k * d ≤ n` (strictly generalizing `k ∣ n` with `d = n / k`)
by filling the remaining `n - k * d` rows/coordinates with uniform randomness, so Theorem 5.6
applies unconditionally to every `n ≥ 1`.
-/

namespace Papers.arxiv_2510_15721

open scoped BigOperators
open Finset Matrix CtrlCircuit

/-! ### Reusable Probability and Nonemptiness Helpers -/

section Helpers

/-- Every `QuantumQueryAlg` has a nonempty workspace (since `‖A.init‖ = 1`). -/
public theorem QuantumQueryAlg.nonempty_W {m n : ℕ} {F Out : Type}
    [AddGroup F] [Fintype F] [Fintype Out] (A : QuantumQueryAlg m n F Out) :
    Nonempty A.W := by
  by_contra h
  have : IsEmpty A.W := not_nonempty_iff.mp h
  have : IsEmpty (MvMBasis m n F Out A.W) := by
    refine ⟨fun b => IsEmpty.false b.2.2.2⟩
  have h0 : ‖A.init‖ ^ 2 = 0 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  rw [A.norm_init, one_pow] at h0
  norm_num at h0

/-- Under the standing parameter condition `4 * exp(-k / 3200) ≤ α` of Section 5.1, the `k`-wise
direct product query graph is a `(0.01, 2 / 3)`-sampler for density `α / 2`. -/
public theorem directProduct_sampler_of_cond {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {k : ℕ} (hk : 0 < k) {α : ℝ} (hcond : 4 * Real.exp (-(k : ℝ) / 3200) ≤ α) :
    (directProductGraph (Cslib.Probability.PMF.uniformOfFintype X) k hk).IsSampler
      (1 / 100) (2 / 3) (α / 2) := by
  refine direct_product_lemma_sharp (Cslib.Probability.PMF.uniformOfFintype X) hk
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 100) ?_
  have hexp_le : Real.exp (-((k : ℝ) * (2 / 3 : ℝ) ^ 2 * (1 / 100 : ℝ) / 8)) ≤
      Real.exp (-(k : ℝ) / 3200) := by
    apply Real.exp_le_exp.mpr
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hcoef : 2 * (1 - (2 / 3 : ℝ) / 2) = 4 / 3 := by norm_num
  rw [hcoef]
  nlinarith

/-- Uniform-distribution consequence of `directProduct_sampler_of_cond`: for any `[0, 1]`-valued
weight `w` on `X^k` with uniform average at least `α / 2`, at least a `0.99` fraction of `x ∈ X`
have conditional direct-product average at least `α / 6`. -/
public theorem directProduct_uniform_good_fraction {X : Type*} [Fintype X]
    [Nonempty X] {k : ℕ} (hk : 0 < k) {α : ℝ}
    (hcond : 4 * Real.exp (-(k : ℝ) / 3200) ≤ α)
    (w : (Fin k → X) → ℝ) (hw_range : ∀ y, 0 ≤ w y ∧ w y ≤ 1)
    (hw_avg : α / 2 ≤ (∑ y : Fin k → X, w y) / (Fintype.card (Fin k → X) : ℝ)) :
    let _ : DecidableEq X := Classical.decEq X
    (99 / 100 : ℝ) * (Fintype.card X : ℝ) ≤
      ((univ.filter fun x : X =>
        α / 6 ≤ (∑ i : Fin k, ∑ y : Fin k → X, w (Function.update y i x)) /
          ((k : ℝ) * (Fintype.card (Fin k → X) : ℝ))).card : ℝ) := by
  classical
  let μ := Cslib.Probability.PMF.uniformOfFintype X
  let G := directProductGraph μ k hk
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hXk_pos : (0 : ℝ) < (Fintype.card (Fin k → X) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  have hprod_eq : ∀ y : Fin k → X, prodWeight μ y = (Fintype.card (Fin k → X) : ℝ)⁻¹ := by
    intro y
    rw [prodWeight_eq]
    have hpt : ∀ j : Fin k, (μ (y j)).toReal = (Fintype.card X : ℝ)⁻¹ := fun j => by
      simp [μ, Cslib.Probability.PMF.uniformOfFintype_apply]
    simp_rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow]
  have hexp_eq : G.expectY w = (∑ y : Fin k → X, w y) / (Fintype.card (Fin k → X) : ℝ) := by
    rw [WeightedBipartiteGraph.expectY_eq]
    have hterm : ∀ y : Fin k → X, G.marginalY y * w y =
        (Fintype.card (Fin k → X) : ℝ)⁻¹ * w y := fun y => by
      dsimp only [G]
      rw [directProductGraph_marginalY, hprod_eq]
    simp_rw [hterm, ← Finset.mul_sum, div_eq_inv_mul]
  have hcond_eq : ∀ x : X,
      G.condExpectY w x =
        (∑ i : Fin k, ∑ y : Fin k → X, w (Function.update y i x)) /
          ((k : ℝ) * (Fintype.card (Fin k → X) : ℝ)) := by
    intro x
    have hxpos : 0 < (μ x).toReal := by
      simp only [μ, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      exact inv_pos.mpr hXpos
    dsimp only [G]
    rw [directProductGraph_condExpectY μ hk w hxpos]
    have hprod_term : ∀ i : Fin k, ∀ y : Fin k → X,
        prodWeight μ y * w (Function.update y i x) =
          (Fintype.card (Fin k → X) : ℝ)⁻¹ * w (Function.update y i x) := fun i y => by
      rw [hprod_eq]
    have hsum1 : ∀ i : Fin k,
        (∑ y : Fin k → X, prodWeight μ y * w (Function.update y i x)) =
          (Fintype.card (Fin k → X) : ℝ)⁻¹ * ∑ y : Fin k → X, w (Function.update y i x) :=
      fun i => by simp_rw [hprod_term, ← Finset.mul_sum]
    simp_rw [hsum1, ← Finset.mul_sum]
    ring
  have hdense : G.IsDenseMeasure w (α / 2) := by
    refine ⟨hw_range, ?_⟩
    rw [hexp_eq]
    exact hw_avg
  have hbad := (directProduct_sampler_of_cond (X := X) hk hcond) w hdense
  have hmarg : ∀ x : X, G.marginalX x = (Fintype.card X : ℝ)⁻¹ := fun x => by
    dsimp only [G]
    rw [directProductGraph_marginalX]
    simp [μ, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hbad_card :
      ((univ.filter fun x : X =>
        ¬ (α / 6 ≤ (∑ i : Fin k, ∑ y : Fin k → X, w (Function.update y i x)) /
          ((k : ℝ) * (Fintype.card (Fin k → X) : ℝ)))).card : ℝ) ≤
      (1 / 100 : ℝ) * (Fintype.card X : ℝ) := by
    have hsub : (∑ x : X,
        if ¬ (α / 6 ≤ G.condExpectY w x) then G.marginalX x else 0) ≤
        ∑ x : X, if 0 < G.marginalX x ∧ G.condExpectY w x ≤ G.expectY w * (1 - 2 / 3) then
          G.marginalX x else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h1 : ¬ (α / 6 ≤ G.condExpectY w x)
      · have h2 : 0 < G.marginalX x ∧ G.condExpectY w x ≤ G.expectY w * (1 - 2 / 3) := by
          refine ⟨by rw [hmarg]; exact inv_pos.mpr hXpos, ?_⟩
          have hlt : G.condExpectY w x < α / 6 := not_le.mp h1
          have hexp_ge : α / 2 ≤ G.expectY w := hdense.2
          linarith
        simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, le_rfl]
      · simp only [h1, ↓reduceIte]
        split_ifs
        · exact G.marginalX_nonneg x
        · exact le_rfl
    have hle : (∑ x : X,
        if ¬ (α / 6 ≤ G.condExpectY w x) then (Fintype.card X : ℝ)⁻¹ else 0) ≤ 1 / 100 := by
      have hrewrite : (∑ x : X,
          if ¬ (α / 6 ≤ G.condExpectY w x) then (Fintype.card X : ℝ)⁻¹ else 0) =
          ∑ x : X, if ¬ (α / 6 ≤ G.condExpectY w x) then G.marginalX x else 0 := by
        refine Finset.sum_congr rfl fun x _ => by rw [hmarg]
      rw [hrewrite]
      exact hsub.trans hbad
    have hcard_eq : (∑ x : X,
        if ¬ (α / 6 ≤ G.condExpectY w x) then (Fintype.card X : ℝ)⁻¹ else 0) =
        ((univ.filter fun x : X => ¬ (α / 6 ≤ G.condExpectY w x)).card : ℝ) *
          (Fintype.card X : ℝ)⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hcard_eq] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hXpos.le
    rw [mul_assoc, inv_mul_cancel₀ hXpos.ne', mul_one] at hmul
    simpa only [hcond_eq] using hmul
  have hpart :
      ((univ.filter fun x : X =>
        α / 6 ≤ (∑ i : Fin k, ∑ y : Fin k → X, w (Function.update y i x)) /
          ((k : ℝ) * (Fintype.card (Fin k → X) : ℝ))).card : ℝ) +
      ((univ.filter fun x : X =>
        ¬ (α / 6 ≤ (∑ i : Fin k, ∑ y : Fin k → X, w (Function.update y i x)) /
          ((k : ℝ) * (Fintype.card (Fin k → X) : ℝ)))).card : ℝ) =
      (Fintype.card X : ℝ) := by
    have hsum := Finset.sum_filter_add_sum_filter_not (univ : Finset X)
      (fun x : X => α / 6 ≤ (∑ i : Fin k, ∑ y : Fin k → X, w (Function.update y i x)) /
        ((k : ℝ) * (Fintype.card (Fin k → X) : ℝ)))
      (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  linarith

/-- Blum–Luby–Rubinfeld linear-splitting amplification helper: if a `[0, ∞)`-valued function `p`
on a finite abelian group `G` is at least `0.99` on at least a `0.99` fraction of `G`, then for
every `x ∈ G`, the average of `p r * p (x - r)` over uniform `r ∈ G` is at least `0.96`. -/
public theorem blr_split_success {G : Type*} [AddCommGroup G] [Fintype G]
    (p : G → ℝ) (hp_nonneg : ∀ r, 0 ≤ p r)
    (hgood : (99 / 100 : ℝ) * (Fintype.card G : ℝ) ≤
      (let _ : DecidablePred (fun r : G => (99 / 100 : ℝ) ≤ p r) := Classical.decPred _
       (univ.filter fun r : G => (99 / 100 : ℝ) ≤ p r).card : ℝ)) (x : G) :
    (96 / 100 : ℝ) ≤ (∑ r : G, p r * p (x - r)) / (Fintype.card G : ℝ) := by
  classical
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let S₁ : Finset G := univ.filter fun r => (99 / 100 : ℝ) ≤ p r
  let S₂ : Finset G := univ.filter fun r => (99 / 100 : ℝ) ≤ p (x - r)
  have hcard2 : S₂.card = S₁.card := by
    refine Finset.card_bij (fun r _ => x - r) ?_ ?_ ?_
    · intro r hr; simp only [S₁, S₂, mem_filter, mem_univ, true_and] at hr ⊢; exact hr
    · intro a _ b _ hab; exact sub_right_inj.mp hab
    · intro b hb
      refine ⟨x - b, ?_, sub_sub_cancel x b⟩
      simp only [S₁, S₂, mem_filter, mem_univ, true_and] at hb ⊢
      rw [sub_sub_cancel]
      exact hb
  have hinter : (98 / 100 : ℝ) * (Fintype.card G : ℝ) ≤ ((S₁ ∩ S₂).card : ℝ) := by
    have hunion : (S₁ ∪ S₂).card ≤ Fintype.card G := by
      calc (S₁ ∪ S₂).card ≤ (univ : Finset G).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card G := Finset.card_univ
    have hadd := Finset.card_union_add_card_inter S₁ S₂
    have haddR : ((S₁ ∪ S₂).card : ℝ) + ((S₁ ∩ S₂).card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by
      exact_mod_cast hadd
    have hunionR : ((S₁ ∪ S₂).card : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hunion
    have hcard2R : (S₂.card : ℝ) = (S₁.card : ℝ) := by exact_mod_cast hcard2
    have hS1 : (99 / 100 : ℝ) * (Fintype.card G : ℝ) ≤ (S₁.card : ℝ) := by
      convert hgood
    linarith
  have hsum_ge : ((S₁ ∩ S₂).card : ℝ) * ((99 / 100 : ℝ) * (99 / 100 : ℝ)) ≤
      ∑ r : G, p r * p (x - r) := by
    calc ((S₁ ∩ S₂).card : ℝ) * ((99 / 100 : ℝ) * (99 / 100 : ℝ))
        = ∑ _r ∈ S₁ ∩ S₂, (99 / 100 : ℝ) * (99 / 100 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ S₁ ∩ S₂, p r * p (x - r) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [mem_inter] at hr
          have h1 : (99 / 100 : ℝ) ≤ p r := (mem_filter.mp hr.1).2
          have h2 : (99 / 100 : ℝ) ≤ p (x - r) := (mem_filter.mp hr.2).2
          exact mul_le_mul h1 h2 (by norm_num) (hp_nonneg r)
      _ ≤ ∑ r : G, p r * p (x - r) :=
          Finset.sum_le_univ_sum_of_nonneg fun r => mul_nonneg (hp_nonneg r) (hp_nonneg (x - r))
  rw [le_div_iff₀ hGpos]
  nlinarith

end Helpers

/-! ### Lemma 5.1: Density of Good Vectors -/

section Lemma51

variable {n : ℕ} {F : Type} [Ring F] [Fintype F] [DecidableEq F]

/-- **Section 5.1 (Good vector)**: a vector `v ∈ F^n` is good for `A` at threshold `α` if
`Pr_{M, A}[A^{M, v} = M *ᵥ v] ≥ α / 2`. -/
@[expose] public def IsGoodVector (A : QuantumMvMAlg n n F) (α : ℝ) (v : Fin n → F) : Prop :=
  α / 2 ≤ (∑ M : Matrix (Fin n) (Fin n) F, successProb A M v) /
    (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ)

/-- **Lemma 5.1**: if `A` has average-case success probability at least `α`, then at least
`(α / 2) * |F^n|` vectors in `F^n` are good. -/
public theorem good_vectors_density (A : QuantumMvMAlg n n F) {α : ℝ}
    (havg : α ≤ avgSuccessProb A) :
    let _ : DecidablePred (IsGoodVector A α) := Classical.decPred _
    α / 2 * (Fintype.card (Fin n → F) : ℝ) ≤
      ((univ.filter fun v : Fin n → F => IsGoodVector A α v).card : ℝ) := by
  classical
  by_cases hα0 : 0 ≤ α
  · let p : (Fin n → F) → ℝ := fun v =>
      (∑ M : Matrix (Fin n) (Fin n) F, successProb A M v) /
        (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ)
    have hMpos : (0 : ℝ) < (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hVpos : (0 : ℝ) < (Fintype.card (Fin n → F) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hp_le_one : ∀ v, p v ≤ 1 := fun v => by
      simp only [p]
      rw [div_le_one hMpos]
      calc ∑ M : Matrix (Fin n) (Fin n) F, successProb A M v
          ≤ ∑ _M : Matrix (Fin n) (Fin n) F, (1 : ℝ) :=
            Finset.sum_le_sum fun M _ => by
              rw [successProb_eq]; exact A.outputProb_le_one M v (M *ᵥ v)
        _ = (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) := by simp
    have hsum_p : α * (Fintype.card (Fin n → F) : ℝ) ≤ ∑ v : Fin n → F, p v := by
      have havg' : α ≤ (∑ v : Fin n → F, p v) / (Fintype.card (Fin n → F) : ℝ) := by
        rw [avgSuccessProb_eq] at havg
        have hcomm : (∑ M : Matrix (Fin n) (Fin n) F, ∑ v : Fin n → F, successProb A M v) /
              ((Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) * (Fintype.card (Fin n → F) : ℝ)) =
            (∑ v : Fin n → F, p v) / (Fintype.card (Fin n → F) : ℝ) := by
          rw [Finset.sum_comm]
          simp only [p, ← Finset.sum_div]
          rw [div_div]
        rwa [hcomm] at havg
      exact (le_div_iff₀ hVpos).mp havg'
    let S : Finset (Fin n → F) := univ.filter fun v => IsGoodVector A α v
    have hsplit : ∑ v : Fin n → F, p v =
        (∑ v ∈ S, p v) + (∑ v ∈ univ.filter (fun v => ¬ IsGoodVector A α v), p v) := by
      exact (Finset.sum_filter_add_sum_filter_not univ (fun v => IsGoodVector A α v) p).symm
    have h1 : ∑ v ∈ S, p v ≤ (S.card : ℝ) := by
      calc ∑ v ∈ S, p v ≤ ∑ _v ∈ S, (1 : ℝ) := Finset.sum_le_sum fun v _ => hp_le_one v
        _ = (S.card : ℝ) := by simp
    have h2 : ∑ v ∈ univ.filter (fun v => ¬ IsGoodVector A α v), p v ≤
        (α / 2) * (Fintype.card (Fin n → F) : ℝ) := by
      calc ∑ v ∈ univ.filter (fun v => ¬ IsGoodVector A α v), p v
          ≤ ∑ _v ∈ univ.filter (fun v => ¬ IsGoodVector A α v), (α / 2) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hnot : ¬ (α / 2 ≤ p v) := (mem_filter.mp hv).2
            exact (not_le.mp hnot).le
        _ = ((univ.filter (fun v => ¬ IsGoodVector A α v)).card : ℝ) * (α / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (Fin n → F) : ℝ) * (α / 2) := by
            have hcard : ((univ.filter (fun v => ¬ IsGoodVector A α v)).card : ℝ) ≤
                (Fintype.card (Fin n → F) : ℝ) := by
              exact_mod_cast (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
            exact mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = (α / 2) * (Fintype.card (Fin n → F) : ℝ) := by ring
    linarith
  · have hnonpos : α / 2 * (Fintype.card (Fin n → F) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    exact hnonpos.trans (Nat.cast_nonneg _)

end Lemma51

/-! ### Lemma 5.2 and Corollary 5.3 (`ALG₁` and `ALG₂` on `d × n` Matrices) -/

section Stage1And2

variable {n d k : ℕ} {F : Type} [CommRing F] [Fintype F] [DecidableEq F]

/-- Assemble `k` blocks of size `d × n` and a remainder `r × n` matrix into an `n × n` matrix
(where `k * d ≤ n` and `r = n - k * d`). -/
@[expose] public def assembleRowBlocks (hd : 0 < d) (hkd : k * d ≤ n)
    (Ms : Fin k → Matrix (Fin d) (Fin n) F) (Mrem : Matrix (Fin (n - k * d)) (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  fun row col =>
    if h : row.val < k * d then
      Ms ⟨row.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm k d))⟩
        ⟨row.val % d, Nat.mod_lt row.val hd⟩ col
    else
      Mrem ⟨row.val - k * d, by omega⟩ col

/-- Equivalence between `Matrix (Fin n) (Fin n) F` and
`(Fin k → Matrix (Fin d) (Fin n) F) × Matrix (Fin (n - k * d)) (Fin n) F`. -/
private def rowBlocksEquiv (hd : 0 < d) (hkd : k * d ≤ n) :
    ((Fin k → Matrix (Fin d) (Fin n) F) × Matrix (Fin (n - k * d)) (Fin n) F) ≃
      Matrix (Fin n) (Fin n) F where
  toFun := fun ⟨Ms, Mrem⟩ => assembleRowBlocks hd hkd Ms Mrem
  invFun := fun M =>
    ⟨fun i r c => M ⟨i.val * d + r.val, by
        have hi : i.val + 1 ≤ k := i.isLt
        have : (i.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d hi
        have : i.val * d + r.val < (i.val + 1) * d := by nlinarith [r.isLt]
        omega⟩ c,
     fun r c => M ⟨k * d + r.val, by omega⟩ c⟩
  left_inv := fun ⟨Ms, Mrem⟩ => by
    refine Prod.ext ?_ ?_
    · ext i r c
      have hlt : i.val * d + r.val < k * d := by
        have hi : i.val + 1 ≤ k := i.isLt
        have : (i.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d hi
        nlinarith [r.isLt]
      have hdiv : (i.val * d + r.val) / d = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (i.val * d + r.val) % d = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      simp only [assembleRowBlocks, hlt, ↓reduceDIte]
      have h1 : (⟨(i.val * d + r.val) / d,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm k d))⟩ : Fin k) = i :=
        Fin.ext hdiv
      have h2 : (⟨(i.val * d + r.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = r := Fin.ext hmod
      rw [h1, h2]
    · ext r c
      have hnot : ¬ (k * d + r.val < k * d) := by omega
      simp only [assembleRowBlocks, hnot, ↓reduceDIte]
      have hsub : (⟨k * d + r.val - k * d, by omega⟩ : Fin (n - k * d)) = r :=
        Fin.ext (by dsimp; omega)
      rw [hsub]
  right_inv := fun M => by
    ext row col
    by_cases h : row.val < k * d
    · simp only [assembleRowBlocks, h, ↓reduceDIte]
      have hdm : row.val / d * d + row.val % d = row.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod row.val d
      have hfin : (⟨row.val / d * d + row.val % d, by omega⟩ : Fin n) = row :=
        Fin.ext hdm
      rw [hfin]
    · simp only [assembleRowBlocks, h, ↓reduceDIte]
      have hfin : (⟨k * d + (row.val - k * d), by omega⟩ : Fin n) = row := Fin.ext (by dsimp; omega)
      rw [hfin]

/-- Local oracle map embedding a `d × n` matrix `M` into block `i : Fin k` of `assembleRowBlocks`
while leaving the vector `v : Fin n → F` unchanged. -/
@[expose] public def alg1LocalMap (hd : 0 < d) (hkd : k * d ≤ n) (i : Fin k)
    (Ms : Fin k → Matrix (Fin d) (Fin n) F) (Mrem : Matrix (Fin (n - k * d)) (Fin n) F) :
    LocalOracleMap n n d n F where
  matEntry row col :=
    if h : i.val * d ≤ row.val ∧ row.val < (i.val + 1) * d then
      some (⟨row.val - i.val * d, by rw [Nat.add_mul, one_mul] at h; omega⟩, col)
    else none
  matShift row col :=
    if i.val * d ≤ row.val ∧ row.val < (i.val + 1) * d then 0
    else if h : row.val < k * d then
      Ms ⟨row.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm k d))⟩
        ⟨row.val % d, Nat.mod_lt row.val hd⟩ col
    else Mrem ⟨row.val - k * d, by omega⟩ col
  vecEntry col := some col
  vecShift _ := 0

omit [Fintype F] [DecidableEq F] in
private theorem alg1LocalMap_applyMat (hd : 0 < d) (hkd : k * d ≤ n) (i : Fin k)
    (Ms : Fin k → Matrix (Fin d) (Fin n) F) (Mrem : Matrix (Fin (n - k * d)) (Fin n) F)
    (M : Matrix (Fin d) (Fin n) F) :
    (alg1LocalMap hd hkd i Ms Mrem).applyMat M =
      assembleRowBlocks hd hkd (Function.update Ms i M) Mrem := by
  ext row col
  simp only [LocalOracleMap.applyMat, alg1LocalMap, assembleRowBlocks]
  by_cases hin : i.val * d ≤ row.val ∧ row.val < (i.val + 1) * d
  · have hlt : row.val < k * d := by
      have hi : i.val + 1 ≤ k := i.isLt
      have : (i.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d hi
      omega
    have h2 : row.val - i.val * d < d := by
      have hmul : (i.val + 1) * d = i.val * d + d := by rw [Nat.add_mul, one_mul]
      omega
    have h1 : row.val = d * i.val + (row.val - i.val * d) := by
      rw [Nat.mul_comm d i.val]; omega
    have hdiv : row.val / d = i.val := by
      conv_lhs => rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt h2, add_zero]
    have hmod : row.val % d = row.val - i.val * d := by
      conv_lhs => rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    have hq : (⟨row.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm k d))⟩ :
        Fin k) = i := Fin.ext hdiv
    have hr : (⟨row.val % d, Nat.mod_lt row.val hd⟩ : Fin d) =
        ⟨row.val - i.val * d, h2⟩ := Fin.ext hmod
    simp only [hin, and_self, ↓reduceDIte, ↓reduceIte, add_zero, hlt, hq, hr, Function.update_self]
  · simp only [hin, ↓reduceDIte, ↓reduceIte]
    by_cases hlt : row.val < k * d
    · simp only [hlt, ↓reduceDIte]
      have hne : (⟨row.val / d,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm k d))⟩ : Fin k) ≠ i := by
        intro heq
        have hdiv : row.val / d = i.val := congrArg Fin.val heq
        have hdm := Nat.div_add_mod row.val d
        rw [Nat.mul_comm, hdiv] at hdm
        have hmlt := Nat.mod_lt row.val hd
        apply hin
        constructor
        · omega
        · rw [Nat.add_mul, one_mul]; omega
      rw [Function.update_of_ne hne]
    · simp only [hlt, ↓reduceDIte]

omit [Fintype F] [DecidableEq F] in
private theorem alg1LocalMap_applyVec (hd : 0 < d) (hkd : k * d ≤ n) (i : Fin k)
    (Ms : Fin k → Matrix (Fin d) (Fin n) F) (Mrem : Matrix (Fin (n - k * d)) (Fin n) F)
    (v : Fin n → F) :
    (alg1LocalMap hd hkd i Ms Mrem).applyVec v = v := by
  ext col; simp [LocalOracleMap.applyVec, alg1LocalMap]

/-- Extract the `i`-th `d`-entry slice from a vector `w : Fin n → F`. -/
@[expose] public def extractBlockVec (hkd : k * d ≤ n) (i : Fin k) (w : Fin n → F) : Fin d → F :=
  fun r => w ⟨i.val * d + r.val, by
    have hi : i.val + 1 ≤ k := i.isLt
    have : (i.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d hi
    have : i.val * d + r.val < (i.val + 1) * d := by nlinarith [r.isLt]
    omega⟩

omit [Fintype F] [DecidableEq F] in
private theorem extractBlockVec_assembleRowBlocks (hd : 0 < d) (hkd : k * d ≤ n) (i : Fin k)
    (Ms : Fin k → Matrix (Fin d) (Fin n) F) (Mrem : Matrix (Fin (n - k * d)) (Fin n) F)
    (M : Matrix (Fin d) (Fin n) F) (v : Fin n → F) :
    extractBlockVec hkd i (assembleRowBlocks hd hkd (Function.update Ms i M) Mrem *ᵥ v) =
      M *ᵥ v := by
  ext r
  simp only [extractBlockVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun col _ => ?_
  congr 1
  have hlt : i.val * d + r.val < k * d := by
    have hi : i.val + 1 ≤ k := i.isLt
    have : (i.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d hi
    nlinarith [r.isLt]
  have hdiv : (i.val * d + r.val) / d = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]
  have hmod : (i.val * d + r.val) % d = r.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  simp only [assembleRowBlocks, hlt, ↓reduceDIte]
  have h1 : (⟨(i.val * d + r.val) / d,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm k d))⟩ : Fin k) = i := Fin.ext hdiv
  have h2 : (⟨(i.val * d + r.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = r := Fin.ext hmod
  rw [h1, h2, Function.update_self]

/-- Sample space for one direct-product trial of `ALG₁`. -/
public abbrev Alg1Sample (n d k : ℕ) (F : Type) :=
  Fin k × (Fin k → Matrix (Fin d) (Fin n) F) × Matrix (Fin (n - k * d)) (Fin n) F

/-- One randomized direct-product trial of `ALG₁`: embeds `M ∈ F^{d × n}` into a random block of
an `n × n` matrix, runs `A` once (`ops = A.ops`), and extracts block `i`. -/
public noncomputable def alg1TrialCircuit (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) :
    CtrlCircuit d n F (Fin d → F)
      (Alg1Sample n d k F × ((Fin n → F) × LiftWork n n F A.W)) A.ops :=
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hk hd) hkd
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  CtrlCircuit.uniformMix fun s : Alg1Sample n d k F =>
    ((CtrlCircuit.ofRaw A).liftLocal hd hn (alg1LocalMap hd hkd s.1 s.2.1 s.2.2)).mapOut
      (fun _ => 0) (extractBlockVec hkd s.1)

/-- Workspace for `alg1Circuit`. -/
@[expose] public noncomputable def Alg1Work (n d k : ℕ) (F W : Type) (R₁ : ℕ) : Type :=
  TwoPhaseVerifyWork d n F (Alg1Sample n d k F × ((Fin n → F) × LiftWork n n F W)) R₁

omit [CommRing F] [DecidableEq F] in
public noncomputable instance instFintypeAlg1Work {W : Type} [Fintype W] (R₁ : ℕ) :
    Fintype (Alg1Work n d k F W R₁) := by
  unfold Alg1Work
  infer_instance

omit [Fintype F] [DecidableEq F] in
public theorem nonempty_alg1Work {W : Type} [Nonempty W]
    (hd : 0 < d) (hk : 0 < k) (hn : 0 < n) (R₁ : ℕ) :
    Nonempty (Alg1Work n d k F W R₁) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold Alg1Work
  exact nonempty_twoPhaseVerifyWork hd hn R₁

/-- Concrete controlled circuit `ALG₁` (Lemma 5.2): applies `twoPhaseVerifyCircuit` with `R₁`
candidates to `alg1TrialCircuit`. Works uniformly for every good vector `v` via `U_v`. -/
public noncomputable def alg1Circuit (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) (R₁ : ℕ) :
    CtrlCircuit d n F (Fin d → F) (Alg1Work n d k F A.W R₁)
      (twoPhaseVerifyOps d n A.ops R₁) :=
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hk hd) hkd
  have : Nonempty A.W := A.nonempty_W
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let w₀ : Alg1Sample n d k F × ((Fin n → F) × LiftWork n n F A.W) := Classical.arbitrary _
  twoPhaseVerifyCircuit hd hn w₀ (alg1TrialCircuit hd hk hkd A) R₁

/-- Success-probability guarantee for `alg1Circuit` (Lemma 5.2): for any good vector `v` and
`R₁ = ⌈36 / α⌉ + 1`, at least a `0.99` fraction of `M ∈ F^{d × n}` have
`outputProb M v (M *ᵥ v) ≥ 0.99`. -/
public theorem alg1Circuit_good_fraction (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) {α : ℝ} (hα : 0 < α)
    (hcond : 4 * Real.exp (-(k : ℝ) / 3200) ≤ α)
    {v : Fin n → F} (hv : IsGoodVector A α v) :
    let R₁ : ℕ := Nat.ceil (36 / α) + 1
    (99 / 100 : ℝ) * (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) ≤
      ((univ.filter fun M : Matrix (Fin d) (Fin n) F =>
        (99 / 100 : ℝ) ≤ (alg1Circuit hd hk hkd A R₁).outputProb M v (M *ᵥ v)).card : ℝ) := by
  intro R₁
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hk hd) hkd
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let w : (Fin k → Matrix (Fin d) (Fin n) F) → ℝ := fun Ms =>
    (∑ Mrem : Matrix (Fin (n - k * d)) (Fin n) F,
      successProb A (assembleRowBlocks hd hkd Ms Mrem) v) /
      (Fintype.card (Matrix (Fin (n - k * d)) (Fin n) F) : ℝ)
  have hRem_pos : (0 : ℝ) < (Fintype.card (Matrix (Fin (n - k * d)) (Fin n) F) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hw_range : ∀ Ms, 0 ≤ w Ms ∧ w Ms ≤ 1 := fun Ms => by
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => by
        rw [successProb_eq]; exact A.outputProb_nonneg _ _ _) hRem_pos.le
    · rw [div_le_one hRem_pos]
      calc ∑ Mrem : Matrix (Fin (n - k * d)) (Fin n) F,
            successProb A (assembleRowBlocks hd hkd Ms Mrem) v
          ≤ ∑ _Mrem : Matrix (Fin (n - k * d)) (Fin n) F, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by rw [successProb_eq]; exact A.outputProb_le_one _ _ _
        _ = (Fintype.card (Matrix (Fin (n - k * d)) (Fin n) F) : ℝ) := by simp
  have hw_avg : α / 2 ≤ (∑ Ms : Fin k → Matrix (Fin d) (Fin n) F, w Ms) /
      (Fintype.card (Fin k → Matrix (Fin d) (Fin n) F) : ℝ) := by
    have hcard : (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) =
        (Fintype.card (Fin k → Matrix (Fin d) (Fin n) F) : ℝ) *
        (Fintype.card (Matrix (Fin (n - k * d)) (Fin n) F) : ℝ) := by
      have h1 := Fintype.card_congr (rowBlocksEquiv (F := F) hd hkd)
      rw [Fintype.card_prod] at h1
      exact_mod_cast h1.symm
    have hsum_eq : ∑ M : Matrix (Fin n) (Fin n) F, successProb A M v =
        ∑ Ms : Fin k → Matrix (Fin d) (Fin n) F,
          ∑ Mrem : Matrix (Fin (n - k * d)) (Fin n) F,
            successProb A (assembleRowBlocks hd hkd Ms Mrem) v := by
      rw [← Equiv.sum_comp (rowBlocksEquiv hd hkd), Fintype.sum_prod_type]
      rfl
    have hv' : α / 2 ≤ (∑ M : Matrix (Fin n) (Fin n) F, successProb A M v) /
        (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) := by
      simpa only [IsGoodVector] using hv
    rw [hsum_eq, hcard] at hv'
    have hdiv : (∑ Ms : Fin k → Matrix (Fin d) (Fin n) F, w Ms) /
        (Fintype.card (Fin k → Matrix (Fin d) (Fin n) F) : ℝ) =
        (∑ Ms : Fin k → Matrix (Fin d) (Fin n) F,
          ∑ Mrem : Matrix (Fin (n - k * d)) (Fin n) F,
            successProb A (assembleRowBlocks hd hkd Ms Mrem) v) /
          ((Fintype.card (Fin k → Matrix (Fin d) (Fin n) F) : ℝ) *
           (Fintype.card (Matrix (Fin (n - k * d)) (Fin n) F) : ℝ)) := by
      simp only [w, ← Finset.sum_div, div_div, mul_comm]
    rwa [hdiv]
  have hgood := directProduct_uniform_good_fraction hk hcond w hw_range hw_avg
  -- For every good `M`, `alg1TrialCircuit` succeeds with probability ≥ α / 6.
  have htrial_ge : ∀ M : Matrix (Fin d) (Fin n) F,
      (∑ i : Fin k, ∑ Ms : Fin k → Matrix (Fin d) (Fin n) F,
        w (Function.update Ms i M)) /
        ((k : ℝ) * (Fintype.card (Fin k → Matrix (Fin d) (Fin n) F) : ℝ)) ≤
      (alg1TrialCircuit hd hk hkd A).outputProb M v (M *ᵥ v) := by
    intro M
    rw [alg1TrialCircuit, CtrlCircuit.uniformMix_outputProb]
    have hcard_s : (Fintype.card (Alg1Sample n d k F) : ℝ) =
        (k : ℝ) * (Fintype.card (Fin k → Matrix (Fin d) (Fin n) F) : ℝ) *
          (Fintype.card (Matrix (Fin (n - k * d)) (Fin n) F) : ℝ) := by
      simp only [Alg1Sample, Fintype.card_prod, Fintype.card_fin]
      push_cast; ring
    have hsum_ge :
        ∑ i : Fin k, ∑ Ms : Fin k → Matrix (Fin d) (Fin n) F,
          ∑ Mrem : Matrix (Fin (n - k * d)) (Fin n) F,
            successProb A (assembleRowBlocks hd hkd (Function.update Ms i M) Mrem) v ≤
        ∑ s : Alg1Sample n d k F,
          (((CtrlCircuit.ofRaw A).liftLocal hd hn (alg1LocalMap hd hkd s.1 s.2.1 s.2.2)).mapOut
            (fun _ => 0) (extractBlockVec hkd s.1)).outputProb M v (M *ᵥ v) := by
      simp only [Alg1Sample, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun Ms _ =>
        Finset.sum_le_sum fun Mrem _ => ?_
      rw [CtrlCircuit.mapOut_outputProb]
      let Mbar := assembleRowBlocks hd hkd (Function.update Ms i M) Mrem
      have hsingle :
          (if extractBlockVec hkd i (Mbar *ᵥ v) = M *ᵥ v then
            ((CtrlCircuit.ofRaw A).liftLocal hd hn (alg1LocalMap hd hkd i Ms Mrem)).outputProb
              M v (Mbar *ᵥ v)
          else 0) ≤
          ∑ y : Fin n → F,
            if extractBlockVec hkd i y = M *ᵥ v then
              ((CtrlCircuit.ofRaw A).liftLocal hd hn (alg1LocalMap hd hkd i Ms Mrem)).outputProb
                M v y
            else 0 :=
        Finset.single_le_sum
          (f := fun y : Fin n → F =>
            if extractBlockVec hkd i y = M *ᵥ v then
              ((CtrlCircuit.ofRaw A).liftLocal hd hn (alg1LocalMap hd hkd i Ms Mrem)).outputProb
                M v y
            else 0)
          (fun y _ => by
            split_ifs
            · exact CtrlCircuit.outputProb_nonneg _ M v y
            · exact le_rfl)
          (mem_univ (Mbar *ᵥ v))
      refine le_trans ?_ hsingle
      rw [extractBlockVec_assembleRowBlocks hd hkd i Ms Mrem M v]
      simp only [↓reduceIte]
      rw [CtrlCircuit.liftLocal_outputProb, alg1LocalMap_applyMat, alg1LocalMap_applyVec,
        CtrlCircuit.ofRaw_outputProb, successProb_eq]
    have hlhs :
        (∑ i : Fin k, ∑ Ms : Fin k → Matrix (Fin d) (Fin n) F, w (Function.update Ms i M)) /
          ((k : ℝ) * (Fintype.card (Fin k → Matrix (Fin d) (Fin n) F) : ℝ)) =
        (∑ i : Fin k, ∑ Ms : Fin k → Matrix (Fin d) (Fin n) F,
          ∑ Mrem : Matrix (Fin (n - k * d)) (Fin n) F,
            successProb A (assembleRowBlocks hd hkd (Function.update Ms i M) Mrem) v) /
          (Fintype.card (Alg1Sample n d k F) : ℝ) := by
      simp only [w, ← Finset.sum_div, hcard_s, div_div]
      congr 1; ring
    rw [hlhs]
    exact div_le_div_of_nonneg_right hsum_ge (Nat.cast_nonneg _)
  -- Compare filter cardinalities via `twoPhaseVerifyCircuit_success`.
  refine le_trans hgood ?_
  exact_mod_cast Finset.card_le_card fun M hM => by
    simp only [mem_filter, mem_univ, true_and] at hM ⊢
    have h6 : α / 6 ≤ (alg1TrialCircuit hd hk hkd A).outputProb M v (M *ᵥ v) := by
      have hM' : α / 6 ≤ (∑ i : Fin k, ∑ Ms : Fin k → Matrix (Fin d) (Fin n) F,
          w (Function.update Ms i M)) /
          ((k : ℝ) * (Fintype.card (Fin k → Matrix (Fin d) (Fin n) F) : ℝ)) := by
        simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_mul] using hM
      exact hM'.trans (htrial_ge M)
    have : Nonempty A.W := A.nonempty_W
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h36 : (6 : ℝ) / (α / 6) = 36 / α := by ring
    have hsucc := twoPhaseVerifyCircuit_success hd hn
      (Classical.arbitrary (Alg1Sample n d k F × ((Fin n → F) × LiftWork n n F A.W)))
      (alg1TrialCircuit hd hk hkd A) M v (by positivity : 0 < α / 6) h6
    rw [h36] at hsucc
    exact hsucc

/-- **Lemma 5.2 (`alg1_exists`)**: for any good vector `v` and `k * d ≤ n` with
`4 exp(-k / 3200) ≤ α`, there exists a quantum query algorithm `ALG₁ : QuantumMvMAlg d n F`
making `O(α⁻¹ * (A.matrixQueries + n √d))` matrix queries (`≤ O(α⁻¹ (Q(n) + n^{3/2}))`) such that
at least a `0.99` fraction of `M ∈ F^{d × n}` satisfy `successProb ALG₁ M v ≥ 0.99`. -/
public theorem alg1_exists (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hcond : 4 * Real.exp (-(k : ℝ) / 3200) ≤ α)
    {v : Fin n → F} (hv : IsGoodVector A α v) :
    ∃ (ALG₁ : QuantumMvMAlg d n F),
      (ALG₁.matrixQueries : ℝ) ≤
        76 * α⁻¹ * ((A.matrixQueries : ℝ) + 32032 * (n : ℝ) * (Real.sqrt d + 1)) ∧
      (99 / 100 : ℝ) * (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) ≤
        ((univ.filter fun M : Matrix (Fin d) (Fin n) F =>
          (99 / 100 : ℝ) ≤ successProb ALG₁ M v).card : ℝ) := by
  let R₁ : ℕ := Nat.ceil (36 / α) + 1
  have hR₁_pos : 0 < R₁ := Nat.succ_pos _
  have hR₁_le : (R₁ : ℝ) ≤ 38 * α⁻¹ := by
    have h1 : (Nat.ceil (36 / α) : ℝ) < 36 / α + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ α⁻¹ := one_le_inv₀ hα |>.mpr hα1
    have h3 : (R₁ : ℝ) = (Nat.ceil (36 / α) : ℝ) + 1 := by push_cast [R₁]; rfl
    rw [div_eq_mul_inv] at h1 h3
    linarith
  let _ : DecidableEq (Alg1Work n d k F A.W R₁) := Classical.decEq _
  let C := alg1Circuit hd hk hkd A R₁
  refine ⟨C.toRaw, ?_, ?_⟩
  · have hmq : (C.toRaw.matrixQueries : ℝ) =
        2 * ((twoPhaseVerifyOps d n A.ops R₁).countP MvMOracleOp.isMatrix : ℝ) := by
      rw [CtrlCircuit.toRaw_matrixQueries]; push_cast; rfl
    rw [hmq]
    have hle := twoPhaseVerifyOps_countP_isMatrix_le hd n A.ops hR₁_pos
    rw [← A.matrixQueries_eq] at hle
    have hinner : 0 ≤ (A.matrixQueries : ℝ) + 32032 * (n : ℝ) * (Real.sqrt d + 1) := by positivity
    calc 2 * ((twoPhaseVerifyOps d n A.ops R₁).countP MvMOracleOp.isMatrix : ℝ)
        ≤ 2 * ((R₁ : ℝ) * ((A.matrixQueries : ℝ) + 32032 * (n : ℝ) * (Real.sqrt d + 1))) := by
          linarith
      _ ≤ 2 * ((38 * α⁻¹) * ((A.matrixQueries : ℝ) + 32032 * (n : ℝ) * (Real.sqrt d + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR₁_le hinner) (by norm_num)
      _ = 76 * α⁻¹ * ((A.matrixQueries : ℝ) + 32032 * (n : ℝ) * (Real.sqrt d + 1)) := by ring
  · have hgood := alg1Circuit_good_fraction hd hk hkd A hα hcond hv
    simpa only [C, successProb_eq, CtrlCircuit.toRaw_outputProb] using hgood

/-- Local oracle map replacing the matrix oracle by a constant `R₁` (keeping `v` unchanged). -/
@[expose] public def constMatMap (M₁ : Matrix (Fin d) (Fin n) F) : LocalOracleMap d n d n F where
  matEntry _ _ := none
  matShift := M₁
  vecEntry col := some col
  vecShift _ := 0

/-- Local oracle map shifting the matrix oracle `M` to `M - M₁` (keeping `v` unchanged). -/
@[expose] public def subMatMap (M₁ : Matrix (Fin d) (Fin n) F) : LocalOracleMap d n d n F where
  matEntry r c := some (r, c)
  matShift r c := -M₁ r c
  vecEntry col := some col
  vecShift _ := 0

omit [Fintype F] [DecidableEq F] in
private theorem constMatMap_apply (M₁ M : Matrix (Fin d) (Fin n) F) (v : Fin n → F) :
    (constMatMap M₁).applyMat M = M₁ ∧ (constMatMap M₁).applyVec v = v := by
  constructor <;> ext <;> simp [LocalOracleMap.applyMat, LocalOracleMap.applyVec, constMatMap]

omit [Fintype F] [DecidableEq F] in
private theorem subMatMap_apply (M₁ M : Matrix (Fin d) (Fin n) F) (v : Fin n → F) :
    (subMatMap M₁).applyMat M = M - M₁ ∧ (subMatMap M₁).applyVec v = v := by
  constructor <;> ext <;>
    simp [LocalOracleMap.applyMat, LocalOracleMap.applyVec, subMatMap, sub_eq_add_neg]

/-- Operation schedule for `alg2Circuit`: two calls to `alg1Circuit`. -/
public noncomputable abbrev alg2Ops (d n : ℕ) (ops : List MvMOracleOp) (R₁ : ℕ) :
    List MvMOracleOp :=
  twoPhaseVerifyOps d n ops R₁ ++ twoPhaseVerifyOps d n ops R₁

public theorem alg2Ops_countP_isMatrix (d n : ℕ) (ops : List MvMOracleOp) (R₁ : ℕ) :
    (alg2Ops d n ops R₁).countP MvMOracleOp.isMatrix =
      2 * (twoPhaseVerifyOps d n ops R₁).countP MvMOracleOp.isMatrix := by
  rw [alg2Ops, List.countP_append, two_mul]

/-- Workspace for `alg2Circuit`. -/
@[expose] public noncomputable def Alg2Work (n d k : ℕ) (F W : Type) (R₁ : ℕ) : Type :=
  Matrix (Fin d) (Fin n) F ×
    SeqWork d n F (Fin d → F)
      (LiftWork d n F (Alg1Work n d k F W R₁))
      ((Fin d → F) × LiftWork d n F (Alg1Work n d k F W R₁))

omit [CommRing F] [DecidableEq F] in
public noncomputable instance instFintypeAlg2Work {W : Type} [Fintype W] (R₁ : ℕ) :
    Fintype (Alg2Work n d k F W R₁) := by
  unfold Alg2Work
  infer_instance

omit [Fintype F] [DecidableEq F] in
public theorem nonempty_alg2Work {W : Type} [Nonempty W]
    (hd : 0 < d) (hk : 0 < k) (hn : 0 < n) (R₁ : ℕ) :
    Nonempty (Alg2Work n d k F W R₁) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Alg1Work n d k F W R₁) := nonempty_alg1Work hd hk hn R₁
  unfold Alg2Work
  exact inferInstance

/-- Concrete controlled circuit `ALG₂` (Corollary 5.3): samples `M₁ ~ Unif(F^{d × n})`, runs
`ALG₁` on `(M₁, v)` and `(M - M₁, v)`, and outputs their sum. Works uniformly for every good `v`. -/
public noncomputable def alg2Circuit (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) (R₁ : ℕ) :
    CtrlCircuit d n F (Fin d → F) (Alg2Work n d k F A.W R₁)
      (alg2Ops d n A.ops R₁) :=
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hk hd) hkd
  have : Nonempty A.W := A.nonempty_W
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Alg1Work n d k F A.W R₁) := nonempty_alg1Work hd hk hn R₁
  let _ : DecidableEq ((Fin d → F) × LiftWork d n F (Alg1Work n d k F A.W R₁)) :=
    Classical.decEq _
  let b₂₀ : CtrlBasis d n F (Fin d → F)
      ((Fin d → F) × LiftWork d n F (Alg1Work n d k F A.W R₁)) :=
    Classical.arbitrary _
  let C₁ := alg1Circuit hd hk hkd A R₁
  CtrlCircuit.uniformMix fun M₁ : Matrix (Fin d) (Fin n) F =>
    CtrlCircuit.seq b₂₀
      (C₁.liftLocal hd hn (constMatMap M₁))
      (fun y₁ => (C₁.liftLocal hd hn (subMatMap M₁)).mapOut (fun _ => 0) (fun y₂ => y₁ + y₂))

/-- Worst-case guarantee for `alg2Circuit` (Corollary 5.3): for every good vector `v` and every
matrix `M ∈ F^{d × n}`, `alg2Circuit` succeeds with probability at least `0.96`. -/
public theorem alg2Circuit_success (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) {α : ℝ} (hα : 0 < α)
    (hcond : 4 * Real.exp (-(k : ℝ) / 3200) ≤ α)
    {v : Fin n → F} (hv : IsGoodVector A α v) (M : Matrix (Fin d) (Fin n) F) :
    let R₁ : ℕ := Nat.ceil (36 / α) + 1
    (96 / 100 : ℝ) ≤ (alg2Circuit hd hk hkd A R₁).outputProb M v (M *ᵥ v) := by
  intro R₁
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hk hd) hkd
  let C₁ := alg1Circuit hd hk hkd A R₁
  have hgood := alg1Circuit_good_fraction hd hk hkd A hα hcond hv
  have hblr := blr_split_success
    (fun X : Matrix (Fin d) (Fin n) F => C₁.outputProb X v (X *ᵥ v))
    (fun X => C₁.outputProb_nonneg X v (X *ᵥ v)) (by convert hgood) M
  refine hblr.trans ?_
  change (∑ M₁ : Matrix (Fin d) (Fin n) F,
      C₁.outputProb M₁ v (M₁ *ᵥ v) * C₁.outputProb (M - M₁) v ((M - M₁) *ᵥ v)) /
      (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) ≤
    (alg2Circuit hd hk hkd A R₁).outputProb M v (M *ᵥ v)
  have : Nonempty A.W := A.nonempty_W
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Alg1Work n d k F A.W R₁) := by
    unfold Alg1Work; exact nonempty_twoPhaseVerifyWork hd hn R₁
  let _ : DecidableEq ((Fin d → F) × LiftWork d n F (Alg1Work n d k F A.W R₁)) :=
    Classical.decEq _
  let b₂₀ : CtrlBasis d n F (Fin d → F)
      ((Fin d → F) × LiftWork d n F (Alg1Work n d k F A.W R₁)) :=
    Classical.arbitrary _
  have hmix : (alg2Circuit hd hk hkd A R₁).outputProb M v (M *ᵥ v) =
      (∑ M₁ : Matrix (Fin d) (Fin n) F,
        (CtrlCircuit.seq b₂₀
          (C₁.liftLocal hd hn (constMatMap M₁))
          (fun y₁ => (C₁.liftLocal hd hn (subMatMap M₁)).mapOut
            (fun _ => 0) (fun y₂ => y₁ + y₂))).outputProb M v (M *ᵥ v)) /
        (Fintype.card (Matrix (Fin d) (Fin n) F) : ℝ) :=
    CtrlCircuit.uniformMix_outputProb _ M v (M *ᵥ v)
  rw [hmix]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun M₁ _ => ?_
  rw [CtrlCircuit.seq_outputProb]
  have hsingle :
      (C₁.liftLocal hd hn (constMatMap M₁)).outputProb M v (M₁ *ᵥ v) *
        ((C₁.liftLocal hd hn (subMatMap M₁)).mapOut (fun _ => 0)
          (fun y₂ => M₁ *ᵥ v + y₂)).outputProb M v (M *ᵥ v) ≤
      ∑ y₁ : Fin d → F,
        (C₁.liftLocal hd hn (constMatMap M₁)).outputProb M v y₁ *
          ((C₁.liftLocal hd hn (subMatMap M₁)).mapOut (fun _ => 0)
            (fun y₂ => y₁ + y₂)).outputProb M v (M *ᵥ v) :=
    Finset.single_le_sum
      (f := fun y₁ : Fin d → F =>
        (C₁.liftLocal hd hn (constMatMap M₁)).outputProb M v y₁ *
          ((C₁.liftLocal hd hn (subMatMap M₁)).mapOut (fun _ => 0)
            (fun y₂ => y₁ + y₂)).outputProb M v (M *ᵥ v))
      (fun y₁ _ =>
        mul_nonneg (CtrlCircuit.outputProb_nonneg _ M v y₁)
          (CtrlCircuit.outputProb_nonneg _ M v _))
      (mem_univ (M₁ *ᵥ v))
  refine le_trans ?_ hsingle
  rw [CtrlCircuit.liftLocal_outputProb, (constMatMap_apply M₁ M v).1, (constMatMap_apply M₁ M v).2]
  refine mul_le_mul_of_nonneg_left ?_ (C₁.outputProb_nonneg M₁ v (M₁ *ᵥ v))
  rw [CtrlCircuit.mapOut_outputProb]
  have hsum_vec : M₁ *ᵥ v + (M - M₁) *ᵥ v = M *ᵥ v := by
    rw [← Matrix.add_mulVec, add_sub_cancel]
  have hy2 :
      (if M₁ *ᵥ v + (M - M₁) *ᵥ v = M *ᵥ v then
        (C₁.liftLocal hd hn (subMatMap M₁)).outputProb M v ((M - M₁) *ᵥ v)
      else 0) ≤
      ∑ y₂ : Fin d → F,
        if M₁ *ᵥ v + y₂ = M *ᵥ v then
          (C₁.liftLocal hd hn (subMatMap M₁)).outputProb M v y₂
        else 0 :=
    Finset.single_le_sum
      (f := fun y₂ : Fin d → F =>
        if M₁ *ᵥ v + y₂ = M *ᵥ v then
          (C₁.liftLocal hd hn (subMatMap M₁)).outputProb M v y₂
        else 0)
      (fun y₂ _ => by
        split_ifs
        · exact CtrlCircuit.outputProb_nonneg _ M v y₂
        · exact le_rfl)
      (mem_univ ((M - M₁) *ᵥ v))
  refine le_trans ?_ hy2
  rw [hsum_vec]
  simp only [↓reduceIte]
  rw [CtrlCircuit.liftLocal_outputProb, (subMatMap_apply M₁ M v).1, (subMatMap_apply M₁ M v).2]

/-- **Corollary 5.3 (`alg2_exists`)**: for any good vector `v` and `k * d ≤ n` with
`4 exp(-k / 3200) ≤ α`, there exists `ALG₂ : QuantumMvMAlg d n F` making
`O(α⁻¹ * (A.matrixQueries + n √d))` matrix queries and succeeding on every `M ∈ F^{d × n}` with
probability at least `0.96`. -/
public theorem alg2_exists (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hcond : 4 * Real.exp (-(k : ℝ) / 3200) ≤ α)
    {v : Fin n → F} (hv : IsGoodVector A α v) :
    ∃ (ALG₂ : QuantumMvMAlg d n F),
      (ALG₂.matrixQueries : ℝ) ≤
        152 * α⁻¹ * ((A.matrixQueries : ℝ) + 32032 * (n : ℝ) * (Real.sqrt d + 1)) ∧
      ∀ M : Matrix (Fin d) (Fin n) F, (96 / 100 : ℝ) ≤ successProb ALG₂ M v := by
  let R₁ : ℕ := Nat.ceil (36 / α) + 1
  have hR₁_pos : 0 < R₁ := Nat.succ_pos _
  have hR₁_le : (R₁ : ℝ) ≤ 38 * α⁻¹ := by
    have h1 : (Nat.ceil (36 / α) : ℝ) < 36 / α + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ α⁻¹ := one_le_inv₀ hα |>.mpr hα1
    have h3 : (R₁ : ℝ) = (Nat.ceil (36 / α) : ℝ) + 1 := by push_cast [R₁]; rfl
    rw [div_eq_mul_inv] at h1 h3
    linarith
  let _ : DecidableEq (Alg2Work n d k F A.W R₁) := Classical.decEq _
  let C := alg2Circuit hd hk hkd A R₁
  refine ⟨C.toRaw, ?_, ?_⟩
  · have hmq : (C.toRaw.matrixQueries : ℝ) =
        4 * ((twoPhaseVerifyOps d n A.ops R₁).countP MvMOracleOp.isMatrix : ℝ) := by
      rw [CtrlCircuit.toRaw_matrixQueries, alg2Ops, List.countP_append]
      push_cast; ring
    rw [hmq]
    have hle := twoPhaseVerifyOps_countP_isMatrix_le hd n A.ops hR₁_pos
    rw [← A.matrixQueries_eq] at hle
    have hinner : 0 ≤ (A.matrixQueries : ℝ) + 32032 * (n : ℝ) * (Real.sqrt d + 1) := by positivity
    calc 4 * ((twoPhaseVerifyOps d n A.ops R₁).countP MvMOracleOp.isMatrix : ℝ)
        ≤ 4 * ((R₁ : ℝ) * ((A.matrixQueries : ℝ) + 32032 * (n : ℝ) * (Real.sqrt d + 1))) := by
          linarith
      _ ≤ 4 * ((38 * α⁻¹) * ((A.matrixQueries : ℝ) + 32032 * (n : ℝ) * (Real.sqrt d + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR₁_le hinner) (by norm_num)
      _ = 152 * α⁻¹ * ((A.matrixQueries : ℝ) + 32032 * (n : ℝ) * (Real.sqrt d + 1)) := by ring
  · intro M
    rw [successProb_eq, CtrlCircuit.toRaw_outputProb]
    exact alg2Circuit_success hd hk hkd A hα hcond hv M

end Stage1And2

end Papers.arxiv_2510_15721
