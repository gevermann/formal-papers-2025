module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2512_17071.EdgeCondExp

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Sequences

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Norm Bounds and Almost Orthogonality Along Inverse Towers

Formalizes the finite-level pullback, bad-edge proportion, norm stabilization (`lemma:alpha_norms`),
and almost-orthogonality (`lemma:almost_orthogonal`) estimates from Section 3.4
(`subsec:no_other_circ`) of Kun–Tóth (`arXiv:2512.17071`):
1. Pullback invariance of `finiteEdgeInner`, `finiteEdgeNormSq`, `finiteEdgeNorm`, and pullback
   contraction of `finiteEdgeSupNorm` along `d`-proper graph sequences, together with bad-edge
   inner-product and norm-difference bounds outside a small vertex set `U`.
2. General stabilization and exact `V_0`-cube product/sum norm bounds (`lemma:alpha_norms`) for
   finite-level circulations `α_i^n` and their `L^2` limits `α_i`.
3. Almost orthogonality (`lemma:almost_orthogonal`) of finite-level conditional expectations
   `γ_n` to `α_i^n` and `α_i^m`, producing levels `n < m` with simultaneous `L^2`, inner-product,
   and `L^∞` control.

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology Papers.arxiv_2512_17071

section PullbackAndBadEdgeEstimates

lemma vertexLevelMeasure_toReal {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)] (n : ℕ) (U : Set (V n)) :
    (vertexLevelMeasure V n U).toReal = (U.ncard : ℝ) / (Fintype.card (V n) : ℝ) := by
  rw [vertexLevelMeasure_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

theorem finiteEdgeInner_pullback {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) {m n : ℕ} (hmn : m ≤ n) (φ ψ : V m × V m → ℝ) :
    finiteEdgeInner (G n) (fun q : V n × V n ↦ φ (bondSeq f hmn q.1, bondSeq f hmn q.2))
      (fun q : V n × V n ↦ ψ (bondSeq f hmn q.1, bondSeq f hmn q.2)) =
      finiteEdgeInner (G m) φ ψ := by
  rw [← inner_toLp_liftEdgeFun_eq_finiteEdgeInner G f hprop n _ _,
    ← inner_toLp_liftEdgeFun_eq_finiteEdgeInner G f hprop m φ ψ]
  congr 1
  · refine Lp.ext ?_
    filter_upwards [(memLp_liftEdgeFun G f hprop n _ 2).coeFn_toLp,
      (memLp_liftEdgeFun G f hprop m _ 2).coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2, liftEdgeFun_comp_bond f hmn]
  · refine Lp.ext ?_
    filter_upwards [(memLp_liftEdgeFun G f hprop n _ 2).coeFn_toLp,
      (memLp_liftEdgeFun G f hprop m _ 2).coeFn_toLp] with p hp1 hp2
    rw [hp1, hp2, liftEdgeFun_comp_bond f hmn]

theorem finiteEdgeNormSq_pullback {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) {m n : ℕ} (hmn : m ≤ n) (φ : V m × V m → ℝ) :
    finiteEdgeNormSq (G n) (fun q : V n × V n ↦ φ (bondSeq f hmn q.1, bondSeq f hmn q.2)) =
      finiteEdgeNormSq (G m) φ := by
  simp only [finiteEdgeNormSq_def]; exact finiteEdgeInner_pullback hprop hmn φ φ

theorem finiteEdgeNorm_pullback {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) {m n : ℕ} (hmn : m ≤ n) (φ : V m × V m → ℝ) :
    finiteEdgeNorm (G n) (fun q : V n × V n ↦ φ (bondSeq f hmn q.1, bondSeq f hmn q.2)) =
      finiteEdgeNorm (G m) φ := by
  simp only [finiteEdgeNorm_def, finiteEdgeNormSq_pullback hprop hmn φ]

theorem finiteEdgeSupNorm_pullback_le {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) {m n : ℕ} (hmn : m ≤ n) (φ : V m × V m → ℝ) :
    finiteEdgeSupNorm (G n) (fun q : V n × V n ↦ φ (bondSeq f hmn q.1, bondSeq f hmn q.2)) ≤
      finiteEdgeSupNorm (G m) φ :=
  (finiteEdgeSupNorm_le_iff (finiteEdgeSupNorm_nonneg (G m) φ)).mpr fun _ _ huv ↦
    abs_le_finiteEdgeSupNorm (G m) φ (hprop.adj_map hmn huv)

lemma finiteEdgeNorm_sub_le {V : Type*} [Fintype V] (H : SimpleGraph V) (f g : V × V → ℝ) :
    finiteEdgeNorm H (f - g) ≤ finiteEdgeNorm H f + finiteEdgeNorm H g := by
  have hf_nn : 0 ≤ finiteEdgeNorm H f := by rw [finiteEdgeNorm_def]; positivity
  have hg_nn : 0 ≤ finiteEdgeNorm H g := by rw [finiteEdgeNorm_def]; positivity
  have hsq : finiteEdgeNormSq H (f - g) ≤ (finiteEdgeNorm H f + finiteEdgeNorm H g) ^ 2 := by
    have heq : finiteEdgeNormSq H (f - g) =
        finiteEdgeNormSq H f - 2 * finiteEdgeInner H f g + finiteEdgeNormSq H g := by
      simp only [finiteEdgeNormSq_def, sub_eq_add_neg, finiteEdgeInner_add_left,
        finiteEdgeInner_add_right, ← neg_one_smul ℝ g, finiteEdgeInner_smul_left,
        finiteEdgeInner_smul_right, finiteEdgeInner_comm H g f]
      ring
    have hcs : -finiteEdgeInner H f g ≤ finiteEdgeNorm H f * finiteEdgeNorm H g :=
      (neg_le_abs _).trans (abs_finiteEdgeInner_le H f g)
    rw [heq, add_sq, finiteEdgeNorm_sq, finiteEdgeNorm_sq]; linarith
  rw [finiteEdgeNorm_def]; exact Real.sqrt_le_iff.mpr ⟨add_nonneg hf_nn hg_nn, hsq⟩

private lemma sum_adj_ite_fst_mem {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {d : ℕ}
    (hreg : ∀ u : V, (H.neighborSet u).ncard = d) (U : Set V) [DecidablePred (· ∈ U)] (B : ℝ) :
    (∑ u : V, ∑ v : V, if H.Adj u v ∧ u ∈ U then B else 0) =
      ((d * U.ncard : ℕ) : ℝ) * B := by
  have hrow : ∀ u : V, (∑ v : V, if H.Adj u v ∧ u ∈ U then B else 0) =
      if u ∈ U then (d : ℝ) * B else 0 := fun u ↦ by
    by_cases hu : u ∈ U
    · simp only [hu, and_true, ↓reduceIte, ← Finset.sum_filter]
      have hcard : (Finset.univ.filter fun v : V ↦ H.Adj u v).card = d := by
        rw [← hreg u, ← Set.ncard_coe_finset]; congr 1; ext v; simp [SimpleGraph.mem_neighborSet]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    · simp [hu]
  simp_rw [hrow, ← Finset.sum_filter]
  have hUcard : (Finset.univ.filter fun u : V ↦ u ∈ U).card = U.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp
  rw [Finset.sum_const, hUcard, nsmul_eq_mul, Nat.cast_mul]; ring

theorem abs_finiteEdgeInner_one_le_of_eq_zero_outside {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) {d : ℕ} (hreg : ∀ u : V, (H.neighborSet u).ncard = d) (hd : 1 ≤ d)
    (U : Set V) {θ : ℝ} (hU : (U.ncard : ℝ) / (Fintype.card V : ℝ) ≤ θ)
    (g : V × V → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg_zero : ∀ u v : V, H.Adj u v → u ∉ U → v ∉ U → g (u, v) = 0)
    (hg_bound : ∀ u v : V, H.Adj u v → |g (u, v)| ≤ B) :
    |finiteEdgeInner H g (fun _ ↦ 1)| ≤ 2 * θ * B := by
  classical
  have hpt : ∀ u v : V, (if H.Adj u v then |g (u, v)| else 0) ≤
      (if H.Adj u v ∧ u ∈ U then B else 0) + (if H.Adj u v ∧ v ∈ U then B else 0) :=
    fun u v ↦ by
      by_cases huv : H.Adj u v
      · simp only [huv, true_and, ↓reduceIte]
        by_cases hu : u ∈ U
        · simp only [hu, ↓reduceIte]
          have h2 : 0 ≤ if v ∈ U then B else 0 := by split_ifs <;> [exact hB; exact le_rfl]
          linarith [hg_bound u v huv]
        · by_cases hv : v ∈ U
          · simp only [hu, hv, ↓reduceIte, zero_add]; exact hg_bound u v huv
          · simp [hu, hv, hg_zero u v huv hu hv]
      · simp [huv]
  have hsum_abs : |∑ u : V, ∑ v : V, if H.Adj u v then g (u, v) else 0| ≤
      2 * ((d * U.ncard : ℕ) : ℝ) * B := by
    calc |∑ u : V, ∑ v : V, if H.Adj u v then g (u, v) else 0|
        ≤ ∑ u : V, |∑ v : V, if H.Adj u v then g (u, v) else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : V, ∑ v : V, |if H.Adj u v then g (u, v) else 0| :=
          Finset.sum_le_sum fun u _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u : V, ∑ v : V, if H.Adj u v then |g (u, v)| else 0 :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      _ ≤ ∑ u : V, ∑ v : V,
            ((if H.Adj u v ∧ u ∈ U then B else 0) + (if H.Adj u v ∧ v ∈ U then B else 0)) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpt u v
      _ = (∑ u : V, ∑ v : V, if H.Adj u v ∧ u ∈ U then B else 0) +
            (∑ u : V, ∑ v : V, if H.Adj u v ∧ v ∈ U then B else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = 2 * ((d * U.ncard : ℕ) : ℝ) * B := by
          have h1 := sum_adj_ite_fst_mem H hreg U B
          have h2 : (∑ u : V, ∑ v : V, if H.Adj u v ∧ v ∈ U then B else 0) =
              ((d * U.ncard : ℕ) : ℝ) * B := by
            rw [Finset.sum_comm, ← sum_adj_ite_fst_mem H hreg U B]
            exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by
              simp only [H.adj_comm v u]
          rw [h1, h2]; ring
  have hdir : (dirEdgeCount H : ℝ) = (d : ℝ) * (Fintype.card V : ℝ) := by
    rw [dirEdgeCount_eq_mul_of_regular H hreg, Nat.cast_mul]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hdir_pos : (0 : ℝ) < dirEdgeCount H := by rw [hdir]; positivity
  rw [finiteEdgeInner_def]; simp only [mul_one]
  rw [abs_div, abs_of_pos hdir_pos, div_le_iff₀ hdir_pos]
  calc |∑ u : V, ∑ v : V, if H.Adj u v then g (u, v) else 0|
      ≤ 2 * ((d * U.ncard : ℕ) : ℝ) * B := hsum_abs
    _ = 2 * ((U.ncard : ℝ) / (Fintype.card V : ℝ)) * B * (dirEdgeCount H : ℝ) := by
        rw [hdir, Nat.cast_mul]; field_simp [hd_pos.ne', hV_pos.ne']
    _ ≤ 2 * θ * B * (dirEdgeCount H : ℝ) := by gcongr

theorem finiteEdgeNormSq_le_of_eq_zero_outside {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) {d : ℕ} (hreg : ∀ u : V, (H.neighborSet u).ncard = d) (hd : 1 ≤ d)
    (U : Set V) {θ : ℝ} (hU : (U.ncard : ℝ) / (Fintype.card V : ℝ) ≤ θ)
    (g : V × V → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg_zero : ∀ u v : V, H.Adj u v → u ∉ U → v ∉ U → g (u, v) = 0)
    (hg_bound : ∀ u v : V, H.Adj u v → |g (u, v)| ≤ B) :
    finiteEdgeNormSq H g ≤ 2 * θ * B ^ 2 := by
  have hle := abs_finiteEdgeInner_one_le_of_eq_zero_outside H hreg hd U hU (fun q ↦ g q ^ 2)
    (sq_nonneg B) (fun u v huv hu hv ↦ by simp [hg_zero u v huv hu hv])
    (fun u v huv ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (g (u, v)), hg_bound u v huv]) (hg_bound u v huv))
  have heq : finiteEdgeInner H (fun q ↦ g q ^ 2) (fun _ ↦ 1) = finiteEdgeNormSq H g := by
    simp only [finiteEdgeNormSq_def, finiteEdgeInner_def, mul_one, sq]
  rw [heq] at hle; exact (le_abs_self _).trans hle

theorem abs_finiteEdgeNormSq_sub_le_of_eq_outside {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) {d : ℕ} (hreg : ∀ u : V, (H.neighborSet u).ncard = d) (hd : 1 ≤ d)
    (U : Set V) {θ : ℝ} (hU : (U.ncard : ℝ) / (Fintype.card V : ℝ) ≤ θ)
    (φ₁ φ₂ : V × V → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (heq : ∀ u v : V, H.Adj u v → u ∉ U → v ∉ U → φ₁ (u, v) = φ₂ (u, v))
    (h1 : ∀ u v : V, H.Adj u v → |φ₁ (u, v)| ≤ M)
    (h2 : ∀ u v : V, H.Adj u v → |φ₂ (u, v)| ≤ M) :
    |finiteEdgeNormSq H φ₁ - finiteEdgeNormSq H φ₂| ≤ 2 * θ * M ^ 2 := by
  classical
  have hle := abs_finiteEdgeInner_one_le_of_eq_zero_outside H hreg hd U hU
    (fun q ↦ φ₁ q ^ 2 - φ₂ q ^ 2) (sq_nonneg M)
    (fun u v huv hu hv ↦ by rw [heq u v huv hu hv, sub_self])
    (fun u v huv ↦ by
      have hs1 : φ₁ (u, v) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (φ₁ (u, v)), h1 u v huv]) (h1 u v huv)
      have hs2 : φ₂ (u, v) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (φ₂ (u, v)), h2 u v huv]) (h2 u v huv)
      exact abs_le.mpr ⟨by linarith [sq_nonneg (φ₁ (u, v))], by linarith [sq_nonneg (φ₂ (u, v))]⟩)
  have hsub : finiteEdgeInner H (fun q ↦ φ₁ q ^ 2 - φ₂ q ^ 2) (fun _ ↦ 1) =
      finiteEdgeNormSq H φ₁ - finiteEdgeNormSq H φ₂ := by
    simp only [finiteEdgeNormSq_def, finiteEdgeInner_def, mul_one, ← sub_div]
    congr 1; simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  rwa [hsub] at hle

theorem abs_finiteEdgeInner_sub_le_of_eq_outside {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) {d : ℕ} (hreg : ∀ u : V, (H.neighborSet u).ncard = d) (hd : 1 ≤ d)
    (U : Set V) {θ : ℝ} (hU : (U.ncard : ℝ) / (Fintype.card V : ℝ) ≤ θ)
    (φ₁ φ₂ ψ₁ ψ₂ : V × V → ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (heq : ∀ u v : V, H.Adj u v → u ∉ U → v ∉ U → φ₁ (u, v) = φ₂ (u, v) ∧ ψ₁ (u, v) = ψ₂ (u, v))
    (hφ₁ : ∀ u v : V, H.Adj u v → |φ₁ (u, v)| ≤ M₁)
    (hφ₂ : ∀ u v : V, H.Adj u v → |φ₂ (u, v)| ≤ M₁)
    (hψ₁ : ∀ u v : V, H.Adj u v → |ψ₁ (u, v)| ≤ M₂)
    (hψ₂ : ∀ u v : V, H.Adj u v → |ψ₂ (u, v)| ≤ M₂) :
    |finiteEdgeInner H φ₁ ψ₁ - finiteEdgeInner H φ₂ ψ₂| ≤ 4 * θ * M₁ * M₂ := by
  classical
  have hle := abs_finiteEdgeInner_one_le_of_eq_zero_outside H hreg hd U hU
    (fun q ↦ φ₁ q * ψ₁ q - φ₂ q * ψ₂ q) (B := 2 * M₁ * M₂) (by positivity)
    (fun u v huv hu hv ↦ by obtain ⟨hp, hq⟩ := heq u v huv hu hv; rw [hp, hq, sub_self])
    (fun u v huv ↦ by
      have hm1 : |φ₁ (u, v) * ψ₁ (u, v)| ≤ M₁ * M₂ := by
        rw [abs_mul]; exact mul_le_mul (hφ₁ u v huv) (hψ₁ u v huv) (abs_nonneg _) hM₁
      have hm2 : |φ₂ (u, v) * ψ₂ (u, v)| ≤ M₁ * M₂ := by
        rw [abs_mul]; exact mul_le_mul (hφ₂ u v huv) (hψ₂ u v huv) (abs_nonneg _) hM₁
      linarith [abs_sub (φ₁ (u, v) * ψ₁ (u, v)) (φ₂ (u, v) * ψ₂ (u, v))])
  have hsub : finiteEdgeInner H (fun q ↦ φ₁ q * ψ₁ q - φ₂ q * ψ₂ q) (fun _ ↦ 1) =
      finiteEdgeInner H φ₁ ψ₁ - finiteEdgeInner H φ₂ ψ₂ := by
    simp only [finiteEdgeInner_def, mul_one, ← sub_div]
    congr 1; simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  rw [hsub] at hle; linarith

end PullbackAndBadEdgeEstimates

section AlphaNormBounds

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]

/-- General one-step `L^2` norm-squared change for stabilizing edge functions along a `d`-proper
sequence (`Lemma lemma:alpha_norms`, general stabilization form). -/
theorem abs_finiteEdgeNormSq_succ_sub_le {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ}
    (hU : ∀ n, ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M) (n : ℕ) :
    |finiteEdgeNormSq (G (n + 1)) (α (n + 1)) - finiteEdgeNormSq (G n) (α n)| ≤
      2 * θ n * M ^ 2 := by
  let α_pull : V (n + 1) × V (n + 1) → ℝ := fun q ↦ α n (f n q.1, f n q.2)
  have hpull : finiteEdgeNormSq (G (n + 1)) α_pull = finiteEdgeNormSq (G n) (α n) := by
    simpa only [α_pull, bondSeq_succ_self] using
      finiteEdgeNormSq_pullback hprop (Nat.le_succ n) (α n)
  rw [← hpull]
  exact abs_finiteEdgeNormSq_sub_le_of_eq_outside (G (n + 1)) (isDProperSeq_reg hprop (n + 1)) hd
    (U n) (hU n) (α (n + 1)) α_pull hM (hstab n) (hbound (n + 1))
    (fun u v huv ↦ hbound n (f n u) (f n v) (isDProperSeq_hom hprop n u v huv))

theorem alpha_normSq_ge_sub_sum {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (hd : 1 ≤ d) (α : ∀ n, V n × V n → ℝ)
    (U : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ}
    (hU : ∀ n, ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M)
    (h0 : 1 ≤ finiteEdgeNormSq (G 0) (α 0)) (n : ℕ) :
    1 - 2 * M ^ 2 * ∑ j ∈ Finset.range n, θ j ≤ finiteEdgeNormSq (G n) (α n) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hstep := (abs_le.mp
      (abs_finiteEdgeNormSq_succ_sub_le hprop hd α U hU hstab hM hbound n)).1
    rw [Finset.sum_range_succ, mul_add]; linarith

theorem alpha_normSq_le_add_sum {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (hd : 1 ≤ d) (α : ∀ n, V n × V n → ℝ)
    (U : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ}
    (hU : ∀ n, ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M)
    (h0 : finiteEdgeNormSq (G 0) (α 0) ≤ 1) (n : ℕ) :
    finiteEdgeNormSq (G n) (α n) ≤ 1 + 2 * M ^ 2 * ∑ j ∈ Finset.range n, θ j := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hstep := (le_abs_self _).trans
      (abs_finiteEdgeNormSq_succ_sub_le hprop hd α U hU hstab hM hbound n)
    rw [Finset.sum_range_succ, mul_add]; linarith

private lemma tendsto_finiteEdgeNormSq_stabilizedEdgeLimit {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d)
    (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ} (hsumm_θ : Summable θ)
    (hU : ∀ n, ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M) :
    Tendsto (fun n : ℕ ↦ finiteEdgeNormSq (G n) (α n)) atTop
      (𝓝 (‖(memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound 2).toLp
        (stabilizedEdgeLimit f α)‖ ^ 2)) := by
  have hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal) :=
    Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ by rw [vertexLevelMeasure_toReal (n + 1)]; exact hU n) hsumm_θ
  have htend_Lp := (tendsto_Lp_stabilizedEdgeLimit hprop α U hsumm_U hstab hbound).norm.pow 2
  have hnorm_eq : ∀ n : ℕ,
      ‖(memLp_liftEdgeFun G f hprop n (α n) 2).toLp (liftEdgeFun f n (α n))‖ ^ 2 =
        finiteEdgeNormSq (G n) (α n) := fun n ↦ by
    rw [norm_toLp_liftEdgeFun_eq_finiteEdgeNorm, finiteEdgeNorm_sq]
  simpa only [hnorm_eq] using htend_Lp

theorem norm_stabilizedEdgeLimit_sq_ge_sub_tsum {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ} (hsumm_θ : Summable θ)
    (hU : ∀ n, ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M)
    (h0 : 1 ≤ finiteEdgeNormSq (G 0) (α 0)) :
    1 - 2 * M ^ 2 * ∑' j : ℕ, θ j ≤
      ‖(memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound 2).toLp
        (stabilizedEdgeLimit f α)‖ ^ 2 := by
  have htend_lhs : Tendsto (fun n : ℕ ↦ 1 - 2 * M ^ 2 * ∑ j ∈ Finset.range n, θ j)
      atTop (𝓝 (1 - 2 * M ^ 2 * ∑' j : ℕ, θ j)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hsumm_θ.hasSum.tendsto_sum_nat)
  exact le_of_tendsto_of_tendsto htend_lhs
    (tendsto_finiteEdgeNormSq_stabilizedEdgeLimit hprop α U hsumm_θ hU hstab hbound)
    (Eventually.of_forall (alpha_normSq_ge_sub_sum hprop hd α U hU hstab hM hbound h0))

theorem norm_stabilizedEdgeLimit_sq_le_add_tsum {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ} (hsumm_θ : Summable θ)
    (hU : ∀ n, ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M)
    (h0 : finiteEdgeNormSq (G 0) (α 0) ≤ 1) :
    ‖(memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound 2).toLp
        (stabilizedEdgeLimit f α)‖ ^ 2 ≤ 1 + 2 * M ^ 2 * ∑' j : ℕ, θ j := by
  have htend_rhs : Tendsto (fun n : ℕ ↦ 1 + 2 * M ^ 2 * ∑ j ∈ Finset.range n, θ j)
      atTop (𝓝 (1 + 2 * M ^ 2 * ∑' j : ℕ, θ j)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hsumm_θ.hasSum.tendsto_sum_nat)
  exact le_of_tendsto_of_tendsto
    (tendsto_finiteEdgeNormSq_stabilizedEdgeLimit hprop α U hsumm_θ hU hstab hbound) htend_rhs
    (Eventually.of_forall (alpha_normSq_le_add_sum hprop hd α U hU hstab hM hbound h0))

/-- Exact paper identity (`tex:490`) for the `V_0 × V` restriction of `α^{n+1}` when `f_n` is a
local bijection on `V_0 = Uᶜ` and `V_0` has uniform fiber cardinality over `V_n`. -/
theorem V0_edgeNormSq_eq_of_localBij_uniform {V₀ V₁ : Type*} [Fintype V₀] [Nonempty V₀]
    [Fintype V₁] [Nonempty V₁] (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] (f : V₁ → V₀)
    {d : ℕ} (hreg₀ : ∀ x : V₀, (G₀.neighborSet x).ncard = d)
    (hreg₁ : ∀ u : V₁, (G₁.neighborSet u).ncard = d) (hd : 1 ≤ d)
    (U : Set V₁) [DecidablePred (· ∈ U)]
    (hbij : ∀ u : V₁, u ∉ U → Set.BijOn f (G₁.neighborSet u) (G₀.neighborSet (f u)))
    (hunif : ∃ k₀ : ℕ, ∀ x : V₀, {u : V₁ | u ∉ U ∧ f u = x}.ncard = k₀)
    (α₀ : V₀ × V₀ → ℝ) (α₁ : V₁ × V₁ → ℝ)
    (hstab : ∀ u v : V₁, G₁.Adj u v → u ∉ U → α₁ (u, v) = α₀ (f u, f v)) :
    (∑ u : V₁, if u ∉ U then ∑ v : V₁, if G₁.Adj u v then α₁ (u, v) ^ 2 else 0 else 0) /
        (dirEdgeCount G₁ : ℝ) =
      (((Uᶜ : Set V₁).ncard : ℝ) / (Fintype.card V₁ : ℝ)) * finiteEdgeNormSq G₀ α₀ := by
  classical
  rcases hunif with ⟨k₀, hk₀⟩
  let g : V₀ → ℝ := fun x ↦ ∑ w : V₀, if G₀.Adj x w then α₀ (x, w) ^ 2 else 0
  have hrow : ∀ u : V₁, u ∉ U →
      (∑ v : V₁, if G₁.Adj u v then α₁ (u, v) ^ 2 else 0) = g (f u) := fun u hu ↦ by
    have h1 : (∑ v : V₁, if G₁.Adj u v then α₁ (u, v) ^ 2 else 0) =
        ∑ v ∈ Finset.univ.filter (fun v : V₁ ↦ G₁.Adj u v), α₀ (f u, f v) ^ 2 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun v hv ↦ by rw [hstab u v (Finset.mem_filter.mp hv).2 hu]
    have h2 : g (f u) = ∑ w ∈ Finset.univ.filter (fun w : V₀ ↦ G₀.Adj (f u) w),
        α₀ (f u, w) ^ 2 := by
      dsimp only [g]; rw [← Finset.sum_filter]
    rw [h1, h2]
    refine Finset.sum_bij (fun v _ ↦ f v)
      (fun v hv ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hbij u hu).mapsTo (Finset.mem_filter.mp hv).2⟩)
      (fun v₁ hv₁ v₂ hv₂ h ↦ (hbij u hu).injOn
        (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2 h)
      (fun w hw ↦ let ⟨v, hv, hfv⟩ := (hbij u hu).surjOn (Finset.mem_filter.mp hw).2
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hfv⟩)
      (fun _ _ ↦ rfl)
  have hsum_V0 : (∑ u : V₁, if u ∉ U then ∑ v : V₁, if G₁.Adj u v then α₁ (u, v) ^ 2 else 0
      else 0) = (k₀ : ℝ) * (dirEdgeCount G₀ : ℝ) * finiteEdgeNormSq G₀ α₀ := by
    have hfilt : (∑ u : V₁, if u ∉ U then ∑ v : V₁, if G₁.Adj u v then α₁ (u, v) ^ 2 else 0
        else 0) = ∑ u ∈ Finset.univ.filter (fun u : V₁ ↦ u ∉ U), g (f u) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun u hu ↦ hrow u (Finset.mem_filter.mp hu).2
    rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ x : V₀, (∑ u ∈ (Finset.univ.filter (fun u : V₁ ↦ u ∉ U)).filter
        (fun u : V₁ ↦ f u = x), g (f u)) = (k₀ : ℝ) * g x := fun x ↦ by
      have heq : (Finset.univ.filter (fun u : V₁ ↦ u ∉ U)).filter (fun u : V₁ ↦ f u = x) =
          Finset.univ.filter (fun u : V₁ ↦ u ∉ U ∧ f u = x) := by ext u; simp [and_comm]
      have hcard : (Finset.univ.filter (fun u : V₁ ↦ u ∉ U ∧ f u = x)).card = k₀ := by
        rw [← hk₀ x, ← Set.ncard_coe_finset]; congr 1; ext u; simp
      rw [Finset.sum_congr rfl (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]),
        Finset.sum_const, heq, hcard, nsmul_eq_mul]
    simp_rw [hfib, ← Finset.mul_sum]
    have hgsum : (∑ x : V₀, g x) = (dirEdgeCount G₀ : ℝ) * finiteEdgeNormSq G₀ α₀ := by
      have hdir0 : (dirEdgeCount G₀ : ℝ) ≠ 0 := by
        rw [dirEdgeCount_eq_mul_of_regular G₀ hreg₀, Nat.cast_mul]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      rw [finiteEdgeNormSq_def, finiteEdgeInner_def, mul_div_cancel₀ _ hdir0]
      simp only [g, sq]
    rw [hgsum, mul_assoc]
  have hcompl_card : (Uᶜ : Set V₁).ncard = Fintype.card V₀ * k₀ := by
    have h1 : (Uᶜ : Set V₁).ncard = (Finset.univ.filter (fun u : V₁ ↦ u ∉ U)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext u; simp
    have h2 : (Finset.univ.filter (fun u : V₁ ↦ u ∉ U)).card =
        ∑ x : V₀, ((Finset.univ.filter (fun u : V₁ ↦ u ∉ U)).filter (fun u : V₁ ↦ f u = x)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
    have h3 : ∀ x : V₀, ((Finset.univ.filter (fun u : V₁ ↦ u ∉ U)).filter
        (fun u : V₁ ↦ f u = x)).card = k₀ := fun x ↦ by
      rw [← hk₀ x, ← Set.ncard_coe_finset]; congr 1; ext u; simp [and_comm]
    rw [h1, h2]; simp_rw [h3, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hsum_V0, hcompl_card, Nat.cast_mul, dirEdgeCount_eq_mul_of_regular G₀ hreg₀,
    dirEdgeCount_eq_mul_of_regular G₁ hreg₁, Nat.cast_mul, Nat.cast_mul]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hV1 : (Fintype.card V₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hd0, hV1]

omit [∀ n, Nonempty (V n)] [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)] in
theorem alpha_normSq_step_ge_of_V0 {G : ∀ n, SimpleGraph (V n)} [∀ n, DecidableRel (G n).Adj]
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (_hprop : IsDProperSeq G f d) (_hd : 1 ≤ d)
    (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1))) [∀ n, DecidablePred (· ∈ U n)]
    {θ : ℕ → ℝ}
    (hV0 : ∀ n, (1 - θ n) * finiteEdgeNormSq (G n) (α n) ≤
      (∑ u : V (n + 1), if u ∉ U n then
        ∑ v : V (n + 1), if (G (n + 1)).Adj u v then α (n + 1) (u, v) ^ 2 else 0 else 0) /
        (dirEdgeCount (G (n + 1)) : ℝ)) (n : ℕ) :
    (1 - θ n) * finiteEdgeNormSq (G n) (α n) ≤ finiteEdgeNormSq (G (n + 1)) (α (n + 1)) := by
  refine (hV0 n).trans ?_
  rw [finiteEdgeNormSq_def, finiteEdgeInner_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ ↦ ?_) (Nat.cast_nonneg _)
  by_cases hu : u ∉ U n
  · simp only [hu]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs <;> simp [sq]
  · simp only [hu, ↓reduceIte]
    exact Finset.sum_nonneg fun v _ ↦ by split_ifs <;> [exact mul_self_nonneg _; exact le_rfl]

theorem alpha_normSq_step_le_of_V0 {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d) (α : ∀ n, V n × V n → ℝ)
    (U : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ}
    (hU : ∀ n, ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hstab_left : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M) (n : ℕ) :
    finiteEdgeNormSq (G (n + 1)) (α (n + 1)) ≤ finiteEdgeNormSq (G n) (α n) + θ n * M ^ 2 := by
  classical
  have hsplit : (∑ u : V (n + 1), ∑ v : V (n + 1),
      if (G (n + 1)).Adj u v then α (n + 1) (u, v) * α (n + 1) (u, v) else 0) =
      (∑ u : V (n + 1), if u ∉ U n then
        ∑ v : V (n + 1), if (G (n + 1)).Adj u v then α (n + 1) (u, v) ^ 2 else 0 else 0) +
      (∑ u : V (n + 1), ∑ v : V (n + 1),
        if (G (n + 1)).Adj u v ∧ u ∈ U n then α (n + 1) (u, v) ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ U n <;> simp [hu, sq]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hV_pos : (0 : ℝ) < Fintype.card (V (n + 1)) := Nat.cast_pos.mpr Fintype.card_pos
  have hdir : (dirEdgeCount (G (n + 1)) : ℝ) = (d : ℝ) * (Fintype.card (V (n + 1)) : ℝ) := by
    rw [dirEdgeCount_eq_mul_of_regular (G (n + 1)) (isDProperSeq_reg hprop (n + 1)), Nat.cast_mul]
  have hdir_pos : (0 : ℝ) < dirEdgeCount (G (n + 1)) := by rw [hdir]; positivity
  have h1 : (∑ u : V (n + 1), if u ∉ U n then
      ∑ v : V (n + 1), if (G (n + 1)).Adj u v then α (n + 1) (u, v) ^ 2 else 0 else 0) ≤
      (dirEdgeCount (G (n + 1)) : ℝ) * finiteEdgeNormSq (G n) (α n) := by
    have hpull : finiteEdgeNormSq (G (n + 1)) (fun q ↦ α n (f n q.1, f n q.2)) =
        finiteEdgeNormSq (G n) (α n) := by
      simpa only [bondSeq_succ_self] using finiteEdgeNormSq_pullback hprop (Nat.le_succ n) (α n)
    rw [← hpull, finiteEdgeNormSq_def, finiteEdgeInner_def, mul_div_cancel₀ _ hdir_pos.ne']
    refine Finset.sum_le_sum fun u _ ↦ ?_
    by_cases hu : u ∉ U n
    · simp only [hu, sq]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      split_ifs with huv
      · rw [hstab_left n u v huv hu]
      · exact le_rfl
    · simp only [hu, ↓reduceIte]
      exact Finset.sum_nonneg fun v _ ↦ by
        split_ifs
        · exact mul_self_nonneg _
        · exact le_rfl
  have h2 : (∑ u : V (n + 1), ∑ v : V (n + 1),
      if (G (n + 1)).Adj u v ∧ u ∈ U n then α (n + 1) (u, v) ^ 2 else 0) ≤
      ((d * (U n).ncard : ℕ) : ℝ) * M ^ 2 := by
    calc (∑ u : V (n + 1), ∑ v : V (n + 1),
          if (G (n + 1)).Adj u v ∧ u ∈ U n then α (n + 1) (u, v) ^ 2 else 0)
        ≤ ∑ u : V (n + 1), ∑ v : V (n + 1),
            if (G (n + 1)).Adj u v ∧ u ∈ U n then M ^ 2 else 0 := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          split_ifs with h
          · rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (α (n + 1) (u, v)), hbound (n + 1) u v h.1])
              (hbound (n + 1) u v h.1)
          · exact le_rfl
      _ = ((d * (U n).ncard : ℕ) : ℝ) * M ^ 2 :=
          sum_adj_ite_fst_mem (G (n + 1)) (isDProperSeq_reg hprop (n + 1)) (U n) (M ^ 2)
  rw [finiteEdgeNormSq_def, finiteEdgeInner_def, hsplit, div_le_iff₀ hdir_pos]
  calc (∑ u : V (n + 1), if u ∉ U n then
        ∑ v : V (n + 1), if (G (n + 1)).Adj u v then α (n + 1) (u, v) ^ 2 else 0 else 0) +
      (∑ u : V (n + 1), ∑ v : V (n + 1),
        if (G (n + 1)).Adj u v ∧ u ∈ U n then α (n + 1) (u, v) ^ 2 else 0)
      ≤ (dirEdgeCount (G (n + 1)) : ℝ) * finiteEdgeNormSq (G n) (α n) +
          ((d * (U n).ncard : ℕ) : ℝ) * M ^ 2 := add_le_add h1 h2
    _ = (finiteEdgeNormSq (G n) (α n) +
          (((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ)) * M ^ 2) *
          (dirEdgeCount (G (n + 1)) : ℝ) := by
        rw [hdir, Nat.cast_mul]; field_simp [hd_pos.ne', hV_pos.ne']
    _ ≤ (finiteEdgeNormSq (G n) (α n) + θ n * M ^ 2) * (dirEdgeCount (G (n + 1)) : ℝ) := by
        gcongr; exact hU n

omit [∀ n, Nonempty (V n)] [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)] in
theorem alpha_normSq_ge_prod_one_sub {G : ∀ n, SimpleGraph (V n)} [∀ n, DecidableRel (G n).Adj]
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1))) [∀ n, DecidablePred (· ∈ U n)]
    {θ : ℕ → ℝ} (hθ_le : ∀ n, θ n ≤ 1)
    (hV0 : ∀ n, (1 - θ n) * finiteEdgeNormSq (G n) (α n) ≤
      (∑ u : V (n + 1), if u ∉ U n then
        ∑ v : V (n + 1), if (G (n + 1)).Adj u v then α (n + 1) (u, v) ^ 2 else 0 else 0) /
        (dirEdgeCount (G (n + 1)) : ℝ))
    (h0 : 1 ≤ finiteEdgeNormSq (G 0) (α 0)) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 - θ j) ≤ finiteEdgeNormSq (G n) (α n) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Finset.prod_range_succ']
    calc (∏ j ∈ Finset.range n, (1 - θ (j + 1))) * (1 - θ 0)
        = (1 - θ n) * ∏ j ∈ Finset.range n, (1 - θ j) := by
          rw [← Finset.prod_range_succ' (fun j ↦ 1 - θ j) n, Finset.prod_range_succ, mul_comm]
      _ ≤ (1 - θ n) * finiteEdgeNormSq (G n) (α n) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hθ_le n))
      _ ≤ finiteEdgeNormSq (G (n + 1)) (α (n + 1)) :=
          alpha_normSq_step_ge_of_V0 hprop hd α U hV0 n

theorem alpha_normSq_le_add_sum_single {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d) (α : ∀ n, V n × V n → ℝ)
    (U : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ}
    (hU : ∀ n, ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hstab_left : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M)
    (h0 : finiteEdgeNormSq (G 0) (α 0) ≤ 1) (n : ℕ) :
    finiteEdgeNormSq (G n) (α n) ≤ 1 + ∑ j ∈ Finset.range n, θ j * M ^ 2 := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (alpha_normSq_step_le_of_V0 hprop hd α U hU hstab_left hbound n).trans
      (add_le_add_left ih _)

theorem prod_one_sub_le_norm_stabilizedEdgeLimit_sq {G : ∀ n, SimpleGraph (V n)}
    [∀ n, DecidableRel (G n).Adj] {f : ∀ n, V (n + 1) → V n} {d : ℕ}
    (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1))) [∀ n, DecidablePred (· ∈ U n)]
    {θ : ℕ → ℝ} (hθ_nn : ∀ n, 0 ≤ θ n) (hθ_le : ∀ n, θ n ≤ 1) (hsumm_θ : Summable θ)
    (hU : ∀ n, ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    (hV0 : ∀ n, (1 - θ n) * finiteEdgeNormSq (G n) (α n) ≤
      (∑ u : V (n + 1), if u ∉ U n then
        ∑ v : V (n + 1), if (G (n + 1)).Adj u v then α (n + 1) (u, v) ^ 2 else 0 else 0) /
        (dirEdgeCount (G (n + 1)) : ℝ))
    {M : ℝ} (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M)
    (h0 : 1 ≤ finiteEdgeNormSq (G 0) (α 0)) :
    ∏' j : ℕ, (1 - θ j) ≤
      ‖(memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound 2).toLp
        (stabilizedEdgeLimit f α)‖ ^ 2 := by
  have hmult : Multipliable fun j : ℕ ↦ 1 - θ j :=
    multipliable_one_sub_of_summable (hsumm_θ.congr fun j ↦ (Real.norm_of_nonneg (hθ_nn j)).symm)
  exact le_of_tendsto_of_tendsto hmult.hasProd.tendsto_prod_nat
    (tendsto_finiteEdgeNormSq_stabilizedEdgeLimit hprop α U hsumm_θ hU hstab hbound)
    (Eventually.of_forall (alpha_normSq_ge_prod_one_sub hprop hd α U hθ_le hV0 h0))

theorem norm_stabilizedEdgeLimit_sq_le_add_tsum_single {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d) (hd : 1 ≤ d)
    (α : ∀ n, V n × V n → ℝ) (U : ∀ n, Set (V (n + 1))) {θ : ℕ → ℝ} (hsumm_θ : Summable θ)
    (hU : ∀ n, ((U n).ncard : ℝ) / (Fintype.card (V (n + 1)) : ℝ) ≤ θ n)
    (hstab_left : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M)
    (h0 : finiteEdgeNormSq (G 0) (α 0) ≤ 1) :
    ‖(memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound 2).toLp
        (stabilizedEdgeLimit f α)‖ ^ 2 ≤ 1 + ∑' j : ℕ, θ j * M ^ 2 := by
  have hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v) := fun n u v huv hu _ ↦ hstab_left n u v huv hu
  have htend_rhs : Tendsto (fun n : ℕ ↦ 1 + ∑ j ∈ Finset.range n, θ j * M ^ 2)
      atTop (𝓝 (1 + ∑' j : ℕ, θ j * M ^ 2)) :=
    tendsto_const_nhds.add (hsumm_θ.mul_right (M ^ 2)).hasSum.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto
    (tendsto_finiteEdgeNormSq_stabilizedEdgeLimit hprop α U hsumm_θ hU hstab hbound) htend_rhs
    (Eventually.of_forall (alpha_normSq_le_add_sum_single hprop hd α U hU hstab_left hbound h0))

end AlphaNormBounds

section AlmostOrthogonal

variable {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
  [∀ n, MeasurableSpace (V n)] [∀ n, MeasurableSingletonClass (V n)]

/-- `Lemma lemma:almost_orthogonal` (`tex:594-600`): if `γ` is orthogonal in `L^2(η)` to the
stabilized limit `α`, then `⟨γ_n, α^n⟩ → 0` as `n → ∞`. -/
theorem tendsto_finiteEdgeInner_levelCondExp_zero {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d)
    (γ : Lp ℝ 2 (invLimEdgeMeasure G f hprop)) (α : ∀ n, V n × V n → ℝ)
    (U : ∀ n, Set (V (n + 1)))
    (hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M)
    (horth : @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _ γ
      ((memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound 2).toLp
        (stabilizedEdgeLimit f α)) = 0) :
    Tendsto (fun n : ℕ ↦ finiteEdgeInner (G n) (levelCondExp G f hprop γ n) (α n))
      atTop (𝓝 0) := by
  have htend_γ : Tendsto (fun n ↦
      (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n)) atTop (𝓝 γ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_sub_rev] using edgeCondExp_tendsto_L2 G f hprop γ
  have htend_α := tendsto_Lp_stabilizedEdgeLimit hprop α U hsumm_U hstab hbound
  have htend_inner : Tendsto (fun n ↦
      @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _
        ((memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n))
        ((memLp_liftEdgeFun G f hprop n (α n) 2).toLp (liftEdgeFun f n (α n))))
      atTop (𝓝 (@inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _ γ
        ((memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound 2).toLp
          (stabilizedEdgeLimit f α)))) :=
    htend_γ.inner htend_α
  rw [horth] at htend_inner
  refine htend_inner.congr fun n ↦ ?_
  rw [show (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n) =
      (memLp_liftEdgeFun G f hprop n (levelCondExp G f hprop γ n) 2).toLp
        (liftEdgeFun f n (levelCondExp G f hprop γ n)) from
    Lp.ext (ae_of_all _ fun _ ↦ by simp only [edgeCondExp_def])]
  exact inner_toLp_liftEdgeFun_eq_finiteEdgeInner G f hprop n _ _

theorem eventually_abs_finiteEdgeInner_levelCondExp_le {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d)
    (γ : Lp ℝ 2 (invLimEdgeMeasure G f hprop)) (α : ∀ n, V n × V n → ℝ)
    (U : ∀ n, Set (V (n + 1)))
    (hsumm_U : Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U n)).toReal))
    (hstab : ∀ n u v, (G (n + 1)).Adj u v → u ∉ U n → v ∉ U n →
      α (n + 1) (u, v) = α n (f n u, f n v))
    {M : ℝ} (hbound : ∀ n u v, (G n).Adj u v → |α n (u, v)| ≤ M)
    (horth : @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _ γ
      ((memLp_stabilizedEdgeLimit_of_bound G f hprop α hbound 2).toLp
        (stabilizedEdgeLimit f α)) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, |finiteEdgeInner (G n) (levelCondExp G f hprop γ n) (α n)| ≤ δ := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_finiteEdgeInner_levelCondExp_zero hprop γ α U hsumm_U hstab hbound horth) δ hδ
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
    simpa only [Real.dist_eq, sub_zero] using (hN n hn).le⟩

theorem eventually_forall_abs_finiteEdgeInner_levelCondExp_le {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d)
    (γ : Lp ℝ 2 (invLimEdgeMeasure G f hprop)) {k : ℕ}
    (α : Fin k → ∀ n, V n × V n → ℝ) (U : Fin k → ∀ n, Set (V (n + 1)))
    (hsumm_U : ∀ i : Fin k, Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U i n)).toReal))
    (hstab : ∀ i : Fin k, ∀ n u v, (G (n + 1)).Adj u v → u ∉ U i n → v ∉ U i n →
      α i (n + 1) (u, v) = α i n (f n u, f n v))
    {M : ℝ} (hbound : ∀ i : Fin k, ∀ n u v, (G n).Adj u v → |α i n (u, v)| ≤ M)
    (horth : ∀ i : Fin k, @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _ γ
      ((memLp_stabilizedEdgeLimit_of_bound G f hprop (α i) (hbound i) 2).toLp
        (stabilizedEdgeLimit f (α i))) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin k,
      |finiteEdgeInner (G n) (levelCondExp G f hprop γ n) (α i n)| ≤ δ :=
  eventually_all.mpr fun i ↦ eventually_abs_finiteEdgeInner_levelCondExp_le hprop γ (α i) (U i)
    (hsumm_U i) (hstab i) (hbound i) (horth i) hδ

lemma levelCondExp_pullback_antisymm {G : ∀ n, SimpleGraph (V n)} {f : ∀ n, V (n + 1) → V n}
    {d : ℕ} (hprop : IsDProperSeq G f d) {γ : InvLimVert V f × InvLimVert V f → ℝ}
    (hγ : AEStronglyMeasurable γ (invLimEdgeMeasure G f hprop))
    (hanti : ∀ᵐ p ∂invLimEdgeMeasure G f hprop, γ p.swap = -γ p)
    {n m : ℕ} (hnm : n ≤ m) (u v : V m) :
    levelCondExp G f hprop γ n (bondSeq f hnm v, bondSeq f hnm u) =
      -levelCondExp G f hprop γ n (bondSeq f hnm u, bondSeq f hnm v) :=
  levelCondExp_swap G f hprop hγ hanti n (bondSeq f hnm u, bondSeq f hnm v)

/-- Existence of levels `n < m` (`tex:602-603`) such that `‖γ - γ_n‖ < ε`, `|⟨γ_n, α^m_i⟩| ≤ δ`,
`‖γ_n‖_{∞, G_m} < M_m - (ε / 2) * M`, and any eventual predicate `P m` holds simultaneously. -/
theorem exists_level_approx_pullback_bounds_eventually {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d)
    (γ : Lp ℝ 2 (invLimEdgeMeasure G f hprop)) {k : ℕ}
    (α : Fin k → ∀ n, V n × V n → ℝ) (U : Fin k → ∀ n, Set (V (n + 1)))
    (hsumm_U : ∀ i : Fin k, Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U i n)).toReal))
    (hstab : ∀ i : Fin k, ∀ n u v, (G (n + 1)).Adj u v → u ∉ U i n → v ∉ U i n →
      α i (n + 1) (u, v) = α i n (f n u, f n v))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ i : Fin k, ∀ n u v, (G n).Adj u v → |α i n (u, v)| ≤ M)
    (horth : ∀ i : Fin k, @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _ γ
      ((memLp_stabilizedEdgeLimit_of_bound G f hprop (α i) (hbound i) 2).toLp
        (stabilizedEdgeLimit f (α i))) = 0)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {M_seq : ℕ → ℝ} (hM_tend : Tendsto M_seq atTop atTop)
    {P : ℕ → Prop} (hP : ∀ᶠ m : ℕ in atTop, P m) :
    ∃ (n m : ℕ) (hnm : n ≤ m), n < m ∧ P m ∧
      ‖γ - (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n)‖ < ε ∧
      (∀ i : Fin k, |finiteEdgeInner (G m)
        (fun q : V m × V m ↦ levelCondExp G f hprop γ n (bondSeq f hnm q.1, bondSeq f hnm q.2))
        (α i m)| ≤ δ) ∧
      finiteEdgeSupNorm (G m)
        (fun q : V m × V m ↦ levelCondExp G f hprop γ n (bondSeq f hnm q.1, bondSeq f hnm q.2)) <
        M_seq m - (ε / 2) * M := by
  let η := invLimEdgeMeasure G f hprop
  let γ_lp : ℕ → Lp ℝ 2 η := fun n ↦
    (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n)
  let c : ℝ := min ε ((δ / 2) / (M + 1))
  have hc_pos : 0 < c := lt_min hε (div_pos (half_pos hδ) (by linarith))
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (edgeCondExp_tendsto_L2 G f hprop γ) c hc_pos
  have hγn_dist : ‖γ - γ_lp n‖ < c := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hn n le_rfl
  have hγn_eps : ‖γ - γ_lp n‖ < ε := hγn_dist.trans_le (min_le_left _ _)
  have hγn_delta : ‖γ - γ_lp n‖ * (M + 1) < δ / 2 := by
    have h1 := hγn_dist.trans_le (min_le_right _ _); rwa [lt_div_iff₀ (by linarith)] at h1
  have hm_orth : ∀ᶠ m : ℕ in atTop, ∀ i : Fin k,
      |@inner ℝ (Lp ℝ 2 η) _ γ
        ((memLp_liftEdgeFun G f hprop m (α i m) 2).toLp (liftEdgeFun f m (α i m)))| < δ / 2 := by
    rw [eventually_all]; intro i
    have htend_i : Tendsto (fun m : ℕ ↦
        @inner ℝ (Lp ℝ 2 η) _ γ
          ((memLp_liftEdgeFun G f hprop m (α i m) 2).toLp (liftEdgeFun f m (α i m))))
        atTop (𝓝 0) := by
      rw [← horth i]
      exact tendsto_const_nhds.inner
        (tendsto_Lp_stabilizedEdgeLimit hprop (α i) (U i) (hsumm_U i) (hstab i) (hbound i))
    obtain ⟨N_i, hN_i⟩ := Metric.tendsto_atTop.mp htend_i (δ / 2) (half_pos hδ)
    exact Filter.eventually_atTop.mpr ⟨N_i, fun m hm ↦ by
      simpa only [Real.dist_eq, sub_zero] using hN_i m hm⟩
  have hm_sup : ∀ᶠ m : ℕ in atTop,
      finiteEdgeSupNorm (G n) (levelCondExp G f hprop γ n) < M_seq m - (ε / 2) * M := by
    have htend_sub : Tendsto (fun m : ℕ ↦ M_seq m - (ε / 2) * M) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-((ε / 2) * M)) hM_tend
    exact (tendsto_atTop.mp htend_sub
      (finiteEdgeSupNorm (G n) (levelCondExp G f hprop γ n) + 1)).mono fun m hm ↦ by linarith
  obtain ⟨m, hnm_lt, hPm, hm_orth_m, hm_sup_m⟩ :=
    ((eventually_gt_atTop n).and (hP.and (hm_orth.and hm_sup))).exists
  have hnm : n ≤ m := hnm_lt.le
  let γ_n_m : V m × V m → ℝ := fun q ↦
    levelCondExp G f hprop γ n (bondSeq f hnm q.1, bondSeq f hnm q.2)
  refine ⟨n, m, hnm, hnm_lt, hPm, hγn_eps, fun i ↦ ?_, ?_⟩
  · have hinner_eq : finiteEdgeInner (G m) γ_n_m (α i m) =
        @inner ℝ (Lp ℝ 2 η) _ (γ_lp n)
          ((memLp_liftEdgeFun G f hprop m (α i m) 2).toLp (liftEdgeFun f m (α i m))) := by
      rw [← inner_toLp_liftEdgeFun_eq_finiteEdgeInner G f hprop m γ_n_m (α i m)]
      congr 1; refine Lp.ext ?_
      filter_upwards [(memLp_liftEdgeFun G f hprop m γ_n_m 2).coeFn_toLp,
        (memLp_edgeCondExp G f hprop γ n 2).coeFn_toLp] with p hp1 hp2
      rw [hp1, hp2, edgeCondExp_apply]
      simp [γ_n_m, liftEdgeFun_apply, p.1.bond hnm, p.2.bond hnm]
    have hα_norm : ‖(memLp_liftEdgeFun G f hprop m (α i m) 2).toLp (liftEdgeFun f m (α i m))‖ ≤
        M + 1 := by
      rw [norm_toLp_liftEdgeFun_eq_finiteEdgeNorm]
      exact ((finiteEdgeNorm_le_finiteEdgeSupNorm (G m) (α i m)).trans
        ((finiteEdgeSupNorm_le_iff hM).mpr (hbound i m))).trans (by linarith)
    have hsplit : @inner ℝ (Lp ℝ 2 η) _ (γ_lp n)
        ((memLp_liftEdgeFun G f hprop m (α i m) 2).toLp (liftEdgeFun f m (α i m))) =
        @inner ℝ (Lp ℝ 2 η) _ (γ_lp n - γ)
          ((memLp_liftEdgeFun G f hprop m (α i m) 2).toLp (liftEdgeFun f m (α i m))) +
        @inner ℝ (Lp ℝ 2 η) _ γ
          ((memLp_liftEdgeFun G f hprop m (α i m) 2).toLp (liftEdgeFun f m (α i m))) := by
      rw [← inner_add_left, sub_add_cancel]
    rw [hinner_eq, hsplit]
    have hcs : |@inner ℝ (Lp ℝ 2 η) _ (γ_lp n - γ)
        ((memLp_liftEdgeFun G f hprop m (α i m) 2).toLp (liftEdgeFun f m (α i m)))| < δ / 2 := by
      calc |@inner ℝ (Lp ℝ 2 η) _ (γ_lp n - γ)
              ((memLp_liftEdgeFun G f hprop m (α i m) 2).toLp (liftEdgeFun f m (α i m)))|
          ≤ ‖γ_lp n - γ‖ *
              ‖(memLp_liftEdgeFun G f hprop m (α i m) 2).toLp (liftEdgeFun f m (α i m))‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖γ - γ_lp n‖ *
              ‖(memLp_liftEdgeFun G f hprop m (α i m) 2).toLp (liftEdgeFun f m (α i m))‖ := by
            rw [norm_sub_rev]
        _ ≤ ‖γ - γ_lp n‖ * (M + 1) := mul_le_mul_of_nonneg_left hα_norm (norm_nonneg _)
        _ < δ / 2 := hγn_delta
    linarith [abs_add_le
      (@inner ℝ (Lp ℝ 2 η) _ (γ_lp n - γ)
        ((memLp_liftEdgeFun G f hprop m (α i m) 2).toLp (liftEdgeFun f m (α i m))))
      (@inner ℝ (Lp ℝ 2 η) _ γ
        ((memLp_liftEdgeFun G f hprop m (α i m) 2).toLp (liftEdgeFun f m (α i m)))),
      hm_orth_m i]
  · exact (finiteEdgeSupNorm_pullback_le hprop hnm (levelCondExp G f hprop γ n)).trans_lt hm_sup_m

/-- Existence of levels `n < m` (`tex:602-603`) such that `‖γ - γ_n‖ < ε`, `|⟨γ_n, α^m_i⟩| ≤ δ`,
and `‖γ_n‖_{∞, G_m} < M_m - (ε / 2) * M`. -/
theorem exists_level_approx_pullback_bounds {G : ∀ n, SimpleGraph (V n)}
    {f : ∀ n, V (n + 1) → V n} {d : ℕ} (hprop : IsDProperSeq G f d)
    (γ : Lp ℝ 2 (invLimEdgeMeasure G f hprop)) {k : ℕ}
    (α : Fin k → ∀ n, V n × V n → ℝ) (U : Fin k → ∀ n, Set (V (n + 1)))
    (hsumm_U : ∀ i : Fin k, Summable (fun n ↦ (vertexLevelMeasure V (n + 1) (U i n)).toReal))
    (hstab : ∀ i : Fin k, ∀ n u v, (G (n + 1)).Adj u v → u ∉ U i n → v ∉ U i n →
      α i (n + 1) (u, v) = α i n (f n u, f n v))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ i : Fin k, ∀ n u v, (G n).Adj u v → |α i n (u, v)| ≤ M)
    (horth : ∀ i : Fin k, @inner ℝ (Lp ℝ 2 (invLimEdgeMeasure G f hprop)) _ γ
      ((memLp_stabilizedEdgeLimit_of_bound G f hprop (α i) (hbound i) 2).toLp
        (stabilizedEdgeLimit f (α i))) = 0)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {M_seq : ℕ → ℝ} (hM_tend : Tendsto M_seq atTop atTop) :
    ∃ (n m : ℕ) (hnm : n ≤ m), n < m ∧
      ‖γ - (memLp_edgeCondExp G f hprop γ n 2).toLp (edgeCondExp G f hprop γ n)‖ < ε ∧
      (∀ i : Fin k, |finiteEdgeInner (G m)
        (fun q : V m × V m ↦ levelCondExp G f hprop γ n (bondSeq f hnm q.1, bondSeq f hnm q.2))
        (α i m)| ≤ δ) ∧
      finiteEdgeSupNorm (G m)
        (fun q : V m × V m ↦ levelCondExp G f hprop γ n (bondSeq f hnm q.1, bondSeq f hnm q.2)) <
        M_seq m - (ε / 2) * M := by
  obtain ⟨n, m, hnm, hlt, _, h1, h2, h3⟩ :=
    exists_level_approx_pullback_bounds_eventually hprop γ α U hsumm_U hstab hM hbound horth
      hε hδ hM_tend (Eventually.of_forall fun _ ↦ True.intro)
  exact ⟨n, m, hnm, hlt, h1, h2, h3⟩

end AlmostOrthogonal

end Papers.arxiv_2512_17071
