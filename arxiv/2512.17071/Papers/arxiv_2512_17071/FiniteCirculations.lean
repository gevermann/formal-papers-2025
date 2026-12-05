module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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
# Finite Circulations and Discrete Rational Grids

Formalizes Section 2.1 and Section 2.2 finite-graph preliminaries of Kun–Tóth
(`arXiv:2512.17071`):
1. Directed edge count (`dirEdgeCount`), vertex net outflow (`finiteVertexSum`), and
   finite-graph circulations (`IsFiniteCirculation`).
2. Normalized directed-edge $L^2$ inner product (`finiteEdgeInner`), $L^2$ norm
   (`finiteEdgeNorm`, `finiteEdgeNormSq`), and supremum norm (`finiteEdgeSupNorm`), with
   Cauchy–Schwarz and `L^2 ≤ L^∞`.
3. Discrete rational grid `[K]_i` (`ratGrid`) and a concrete discrepancy witness
   (`ratGridLiteralDiscrepancy`) for the literal Farey notation (`ratGridLiteral`).

Proven under standard Lean axioms.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2512_17071

section FiniteCirculations

/-- Number of directed edges of a finite graph `H`, equal to `∑ u, |(H.neighborSet u)|`. -/
noncomputable def dirEdgeCount {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ :=
  ∑ u : V, (H.neighborSet u).ncard

lemma dirEdgeCount_def {V : Type*} [Fintype V] (H : SimpleGraph V) :
    dirEdgeCount H = ∑ u : V, (H.neighborSet u).ncard := by rfl

lemma dirEdgeCount_eq_sum_degree {V : Type*} [Fintype V] (H : SimpleGraph V)
    [∀ u, Fintype (H.neighborSet u)] : dirEdgeCount H = ∑ u : V, H.degree u := by
  simp [dirEdgeCount_def, SimpleGraph.ncard_neighborSet]

lemma dirEdgeCount_eq_mul_of_regular {V : Type*} [Fintype V] (H : SimpleGraph V) {d : ℕ}
    (hreg : ∀ u : V, (H.neighborSet u).ncard = d) : dirEdgeCount H = d * Fintype.card V := by
  simp [dirEdgeCount_def, hreg, mul_comm]

lemma dirEdgeCount_eq_ncard_adjSet {V : Type*} [Fintype V] (H : SimpleGraph V) :
    dirEdgeCount H = {p : V × V | H.Adj p.1 p.2}.ncard := by
  classical
  have hdec : {p : V × V | H.Adj p.1 p.2} =
      ((Finset.univ.filter fun p : V × V ↦ H.Adj p.1 p.2) : Set (V × V)) := by ext; simp
  rw [hdec, Set.ncard_coe_finset, Finset.card_filter, Fintype.sum_prod_type, dirEdgeCount_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hu : H.neighborSet u = ((Finset.univ.filter fun v : V ↦ H.Adj u v) : Set V) := by
    ext v; simp [SimpleGraph.mem_neighborSet]
  rw [hu, Set.ncard_coe_finset, Finset.card_filter]

/-- Net outflow of an edge function `f : V × V → ℝ` at vertex `u` in a finite graph `H`. -/
noncomputable def finiteVertexSum {V : Type*} [Fintype V] (H : SimpleGraph V)
    (f : V × V → ℝ) (u : V) : ℝ := by
  classical exact ∑ v : V, if H.Adj u v then f (u, v) else 0

lemma finiteVertexSum_def {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V × V → ℝ) (u : V) :
    finiteVertexSum H f u = by
      classical exact ∑ v : V, if H.Adj u v then f (u, v) else 0 := by rfl

lemma finiteVertexSum_eq_sum_neighborFinset {V : Type*} [Fintype V] (H : SimpleGraph V)
    [∀ u, Fintype (H.neighborSet u)] (f : V × V → ℝ) (u : V) :
    finiteVertexSum H f u = ∑ v ∈ H.neighborFinset u, f (u, v) := by
  classical
  rw [finiteVertexSum_def, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl

@[simp] lemma finiteVertexSum_zero {V : Type*} [Fintype V] (H : SimpleGraph V) (u : V) :
    finiteVertexSum H 0 u = 0 := by simp [finiteVertexSum_def]

lemma finiteVertexSum_add {V : Type*} [Fintype V] (H : SimpleGraph V) (f g : V × V → ℝ) (u : V) :
    finiteVertexSum H (f + g) u = finiteVertexSum H f u + finiteVertexSum H g u := by
  classical
  simp only [finiteVertexSum_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring

lemma finiteVertexSum_smul {V : Type*} [Fintype V] (H : SimpleGraph V) (c : ℝ) (f : V × V → ℝ)
    (u : V) : finiteVertexSum H (c • f) u = c * finiteVertexSum H f u := by
  classical
  simp only [finiteVertexSum_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring

/-- A function `f : V × V → ℝ` is a finite-graph circulation on `H` if it is antisymmetric on
adjacent pairs and has zero outflow at every vertex. -/
def IsFiniteCirculation {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V × V → ℝ) : Prop :=
  (∀ u v, H.Adj u v → f (v, u) = -f (u, v)) ∧ ∀ u, finiteVertexSum H f u = 0

lemma isFiniteCirculation_def {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V × V → ℝ) :
    IsFiniteCirculation H f =
      ((∀ u v, H.Adj u v → f (v, u) = -f (u, v)) ∧ ∀ u, finiteVertexSum H f u = 0) := by rfl

@[simp, grind =] lemma isFiniteCirculation_iff {V : Type*} [Fintype V] {H : SimpleGraph V}
    {f : V × V → ℝ} :
    IsFiniteCirculation H f ↔
      (∀ u v, H.Adj u v → f (v, u) = -f (u, v)) ∧ ∀ u, finiteVertexSum H f u = 0 := by rfl

lemma isFiniteCirculation_iff_neighborFinset {V : Type*} [Fintype V] {H : SimpleGraph V}
    [∀ u, Fintype (H.neighborSet u)] {f : V × V → ℝ} :
    IsFiniteCirculation H f ↔
      (∀ u v, H.Adj u v → f (v, u) = -f (u, v)) ∧
        ∀ u, ∑ v ∈ H.neighborFinset u, f (u, v) = 0 := by
  simp [isFiniteCirculation_iff, finiteVertexSum_eq_sum_neighborFinset]

lemma IsFiniteCirculation.zero {V : Type*} [Fintype V] (H : SimpleGraph V) :
    IsFiniteCirculation H 0 := ⟨fun _ _ _ ↦ by simp, fun u ↦ finiteVertexSum_zero H u⟩

lemma IsFiniteCirculation.add {V : Type*} [Fintype V] {H : SimpleGraph V} {f g : V × V → ℝ}
    (hf : IsFiniteCirculation H f) (hg : IsFiniteCirculation H g) :
    IsFiniteCirculation H (f + g) :=
  ⟨fun u v huv ↦ by simp [hf.1 u v huv, hg.1 u v huv]; ring,
    fun u ↦ by rw [finiteVertexSum_add, hf.2 u, hg.2 u, add_zero]⟩

lemma IsFiniteCirculation.smul {V : Type*} [Fintype V] {H : SimpleGraph V} (c : ℝ)
    {f : V × V → ℝ} (hf : IsFiniteCirculation H f) : IsFiniteCirculation H (c • f) :=
  ⟨fun u v huv ↦ by simp [hf.1 u v huv], fun u ↦ by rw [finiteVertexSum_smul, hf.2 u, mul_zero]⟩

lemma IsFiniteCirculation.neg {V : Type*} [Fintype V] {H : SimpleGraph V} {f : V × V → ℝ}
    (hf : IsFiniteCirculation H f) : IsFiniteCirculation H (-f) := by
  simpa [neg_one_smul] using hf.smul (-1)

lemma IsFiniteCirculation.sub {V : Type*} [Fintype V] {H : SimpleGraph V} {f g : V × V → ℝ}
    (hf : IsFiniteCirculation H f) (hg : IsFiniteCirculation H g) :
    IsFiniteCirculation H (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Normalized directed-edge $L^2$ inner product `(∑_{(u,v) ∈ E(H)} f(u,v) g(u,v)) / |E(H)|`. -/
noncomputable def finiteEdgeInner {V : Type*} [Fintype V] (H : SimpleGraph V)
    (f g : V × V → ℝ) : ℝ := by
  classical exact (∑ u : V, ∑ v : V, if H.Adj u v then f (u, v) * g (u, v) else 0) /
    (dirEdgeCount H : ℝ)

lemma finiteEdgeInner_def {V : Type*} [Fintype V] (H : SimpleGraph V) (f g : V × V → ℝ) :
    finiteEdgeInner H f g = by
      classical exact (∑ u : V, ∑ v : V, if H.Adj u v then f (u, v) * g (u, v) else 0) /
        (dirEdgeCount H : ℝ) := by rfl

lemma finiteEdgeInner_eq_sum_neighborFinset {V : Type*} [Fintype V] (H : SimpleGraph V)
    [∀ u, Fintype (H.neighborSet u)] (f g : V × V → ℝ) :
    finiteEdgeInner H f g =
      (∑ u : V, ∑ v ∈ H.neighborFinset u, f (u, v) * g (u, v)) /
        (∑ u : V, (H.degree u : ℝ)) := by
  classical
  rw [finiteEdgeInner_def, dirEdgeCount_eq_sum_degree, Nat.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl

lemma finiteEdgeInner_comm {V : Type*} [Fintype V] (H : SimpleGraph V) (f g : V × V → ℝ) :
    finiteEdgeInner H f g = finiteEdgeInner H g f := by
  classical simp only [finiteEdgeInner_def, mul_comm]

lemma finiteEdgeInner_add_left {V : Type*} [Fintype V] (H : SimpleGraph V)
    (f₁ f₂ g : V × V → ℝ) :
    finiteEdgeInner H (f₁ + f₂) g = finiteEdgeInner H f₁ g + finiteEdgeInner H f₂ g := by
  classical
  simp only [finiteEdgeInner_def, Pi.add_apply, ← add_div]
  congr 1; simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring

lemma finiteEdgeInner_smul_left {V : Type*} [Fintype V] (H : SimpleGraph V) (c : ℝ)
    (f g : V × V → ℝ) : finiteEdgeInner H (c • f) g = c * finiteEdgeInner H f g := by
  classical
  simp only [finiteEdgeInner_def, Pi.smul_apply, smul_eq_mul, mul_div_assoc']
  congr 1; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring

lemma finiteEdgeInner_add_right {V : Type*} [Fintype V] (H : SimpleGraph V)
    (f g₁ g₂ : V × V → ℝ) :
    finiteEdgeInner H f (g₁ + g₂) = finiteEdgeInner H f g₁ + finiteEdgeInner H f g₂ := by
  rw [finiteEdgeInner_comm, finiteEdgeInner_add_left, finiteEdgeInner_comm,
    finiteEdgeInner_comm H f g₂]

lemma finiteEdgeInner_smul_right {V : Type*} [Fintype V] (H : SimpleGraph V) (c : ℝ)
    (f g : V × V → ℝ) : finiteEdgeInner H f (c • g) = c * finiteEdgeInner H f g := by
  rw [finiteEdgeInner_comm, finiteEdgeInner_smul_left, finiteEdgeInner_comm]

@[simp] lemma finiteEdgeInner_zero_left {V : Type*} [Fintype V] (H : SimpleGraph V)
    (g : V × V → ℝ) : finiteEdgeInner H 0 g = 0 := by
  simpa using finiteEdgeInner_smul_left H 0 0 g

@[simp] lemma finiteEdgeInner_zero_right {V : Type*} [Fintype V] (H : SimpleGraph V)
    (f : V × V → ℝ) : finiteEdgeInner H f 0 = 0 := by
  rw [finiteEdgeInner_comm, finiteEdgeInner_zero_left]

lemma finiteEdgeInner_self_nonneg {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V × V → ℝ) :
    0 ≤ finiteEdgeInner H f f := by
  classical
  rw [finiteEdgeInner_def]
  exact div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
    split_ifs <;> [exact mul_self_nonneg _; exact le_rfl]) (Nat.cast_nonneg _)

/-- Squared normalized edge $L^2$ norm `finiteEdgeInner H f f`. -/
noncomputable def finiteEdgeNormSq {V : Type*} [Fintype V] (H : SimpleGraph V)
    (f : V × V → ℝ) : ℝ := finiteEdgeInner H f f

lemma finiteEdgeNormSq_def {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V × V → ℝ) :
    finiteEdgeNormSq H f = finiteEdgeInner H f f := by rfl

lemma finiteEdgeNormSq_nonneg {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V × V → ℝ) :
    0 ≤ finiteEdgeNormSq H f := finiteEdgeInner_self_nonneg H f

/-- Normalized edge $L^2$ norm `√(finiteEdgeNormSq H f)`. -/
noncomputable def finiteEdgeNorm {V : Type*} [Fintype V] (H : SimpleGraph V)
    (f : V × V → ℝ) : ℝ := Real.sqrt (finiteEdgeNormSq H f)

lemma finiteEdgeNorm_def {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V × V → ℝ) :
    finiteEdgeNorm H f = Real.sqrt (finiteEdgeNormSq H f) := by rfl

lemma finiteEdgeNorm_sq {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V × V → ℝ) :
    (finiteEdgeNorm H f) ^ 2 = finiteEdgeNormSq H f :=
  Real.sq_sqrt (finiteEdgeNormSq_nonneg H f)

lemma finiteEdgeInner_sq_le {V : Type*} [Fintype V] (H : SimpleGraph V) (f g : V × V → ℝ) :
    (finiteEdgeInner H f g) ^ 2 ≤ finiteEdgeNormSq H f * finiteEdgeNormSq H g := by
  classical
  let s : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ H.Adj p.1 p.2
  have hsum : ∀ a b : V × V → ℝ,
      (∑ u : V, ∑ v : V, if H.Adj u v then a (u, v) * b (u, v) else 0) =
        ∑ p ∈ s, a p * b p := fun a b ↦ by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
  rw [finiteEdgeNormSq_def, finiteEdgeNormSq_def, finiteEdgeInner_def, finiteEdgeInner_def,
    finiteEdgeInner_def, hsum f g, hsum f f, hsum g g, div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq s f g

lemma abs_finiteEdgeInner_le {V : Type*} [Fintype V] (H : SimpleGraph V) (f g : V × V → ℝ) :
    |finiteEdgeInner H f g| ≤ finiteEdgeNorm H f * finiteEdgeNorm H g := by
  rw [← Real.sqrt_sq_eq_abs, finiteEdgeNorm_def, finiteEdgeNorm_def,
    ← Real.sqrt_mul (finiteEdgeNormSq_nonneg H f)]
  exact Real.sqrt_le_sqrt (finiteEdgeInner_sq_le H f g)

/-- Edge supremum norm `sup_{(u, v) ∈ E(H)} |f (u, v)|` (`0` when `H` has no edges). -/
noncomputable def finiteEdgeSupNorm {V : Type*} [Fintype V] (H : SimpleGraph V)
    (f : V × V → ℝ) : ℝ := by
  classical
  exact (((Finset.univ.filter fun p : V × V ↦ H.Adj p.1 p.2).sup
    (fun p ↦ (⟨|f p|, abs_nonneg _⟩ : ℝ≥0)) : ℝ≥0) : ℝ)

lemma finiteEdgeSupNorm_def {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V × V → ℝ) :
    finiteEdgeSupNorm H f = by
      classical
      exact (((Finset.univ.filter fun p : V × V ↦ H.Adj p.1 p.2).sup
        (fun p ↦ (⟨|f p|, abs_nonneg _⟩ : ℝ≥0)) : ℝ≥0) : ℝ) := by rfl

lemma finiteEdgeSupNorm_nonneg {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V × V → ℝ) :
    0 ≤ finiteEdgeSupNorm H f := by rw [finiteEdgeSupNorm_def]; exact NNReal.coe_nonneg _

lemma abs_le_finiteEdgeSupNorm {V : Type*} [Fintype V] (H : SimpleGraph V) (f : V × V → ℝ)
    {u v : V} (huv : H.Adj u v) : |f (u, v)| ≤ finiteEdgeSupNorm H f := by
  classical
  rw [finiteEdgeSupNorm_def]
  exact Finset.le_sup (f := fun p : V × V ↦ (⟨|f p|, abs_nonneg _⟩ : ℝ≥0))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩)

lemma finiteEdgeSupNorm_le_iff {V : Type*} [Fintype V] {H : SimpleGraph V} {f : V × V → ℝ}
    {C : ℝ} (hC : 0 ≤ C) :
    finiteEdgeSupNorm H f ≤ C ↔ ∀ u v, H.Adj u v → |f (u, v)| ≤ C := by
  classical
  refine ⟨fun h u v huv ↦ (abs_le_finiteEdgeSupNorm H f huv).trans h, fun h ↦ ?_⟩
  rw [finiteEdgeSupNorm_def, ← NNReal.coe_mk C hC, NNReal.coe_le_coe]
  exact Finset.sup_le fun ⟨u, v⟩ hp ↦ NNReal.coe_le_coe.mp (h u v (Finset.mem_filter.mp hp).2)

lemma finiteEdgeNormSq_le_finiteEdgeSupNorm_sq {V : Type*} [Fintype V] (H : SimpleGraph V)
    (f : V × V → ℝ) : finiteEdgeNormSq H f ≤ (finiteEdgeSupNorm H f) ^ 2 := by
  classical
  rw [finiteEdgeNormSq_def, finiteEdgeInner_def]
  by_cases h0 : dirEdgeCount H = 0
  · simp [h0, sq_nonneg]
  · let s : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ H.Adj p.1 p.2
    have hcnt : s.card = dirEdgeCount H := by
      rw [dirEdgeCount_eq_ncard_adjSet, show {p : V × V | H.Adj p.1 p.2} = (s : Set _) by
        ext; simp [s], Set.ncard_coe_finset]
    have hsum : (∑ u : V, ∑ v : V, if H.Adj u v then f (u, v) * f (u, v) else 0) =
        ∑ p ∈ s, f p * f p := by rw [← Fintype.sum_prod_type', Finset.sum_filter]
    rw [hsum, div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    calc ∑ p ∈ s, f p * f p
        ≤ ∑ _p ∈ s, (finiteEdgeSupNorm H f) ^ 2 := Finset.sum_le_sum fun p hp ↦ by
          rw [← sq, ← sq_abs]
          have huv := (Finset.mem_filter.mp hp).2
          exact sq_le_sq' (by linarith [abs_nonneg (f p), abs_le_finiteEdgeSupNorm H f huv])
            (abs_le_finiteEdgeSupNorm H f huv)
      _ = (finiteEdgeSupNorm H f) ^ 2 * (dirEdgeCount H : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hcnt]

lemma finiteEdgeNorm_le_finiteEdgeSupNorm {V : Type*} [Fintype V] (H : SimpleGraph V)
    (f : V × V → ℝ) : finiteEdgeNorm H f ≤ finiteEdgeSupNorm H f :=
  Real.sqrt_le_iff.mpr
    ⟨finiteEdgeSupNorm_nonneg H f, finiteEdgeNormSq_le_finiteEdgeSupNorm_sq H f⟩

/-- Discrete rational grid `[K]_i = { m / i | 1 ≤ m ≤ K * i }`. -/
def ratGrid (K i : ℕ) : Finset ℚ :=
  (Finset.Icc 1 (K * i)).image (fun m : ℕ ↦ (m : ℚ) / (i : ℚ))

lemma ratGrid_def (K i : ℕ) :
    ratGrid K i = (Finset.Icc 1 (K * i)).image (fun m : ℕ ↦ (m : ℚ) / (i : ℚ)) := by rfl

lemma mem_ratGrid_iff {K i : ℕ} {q : ℚ} :
    q ∈ ratGrid K i ↔ ∃ m : ℕ, 1 ≤ m ∧ m ≤ K * i ∧ q = (m : ℚ) / (i : ℚ) := by
  simp only [ratGrid_def, Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨m, hm, hq⟩ ↦ ⟨m, hm.1, hm.2, hq.symm⟩,
    fun ⟨m, h1, h2, hq⟩ ↦ ⟨m, ⟨h1, h2⟩, hq.symm⟩⟩

lemma ratGrid_card {K i : ℕ} (hi : 0 < i) : (ratGrid K i).card = K * i := by
  rw [ratGrid_def, Finset.card_image_of_injective]
  · simp
  · exact fun _ _ h ↦ Nat.cast_injective ((div_left_inj₀ (Nat.cast_ne_zero.mpr hi.ne')).mp h)

lemma ratGrid_pos {K i : ℕ} (hi : 0 < i) {q : ℚ} (hq : q ∈ ratGrid K i) : 0 < q := by
  rcases mem_ratGrid_iff.mp hq with ⟨m, hm, _, rfl⟩
  exact div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hi)

lemma ratGrid_le {K i : ℕ} (hi : 0 < i) {q : ℚ} (hq : q ∈ ratGrid K i) : q ≤ K := by
  rcases mem_ratGrid_iff.mp hq with ⟨m, _, hm, rfl⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hi)]; exact_mod_cast hm

lemma ratGrid_add_mem_of_dvd {K i D m : ℕ} (hi : 0 < i) (hD : 0 < D) (hdvd : D ∣ i)
    {q : ℚ} (hq : q ∈ ratGrid K i) (hbound : q + (m : ℚ) / D ≤ K) :
    q + (m : ℚ) / D ∈ ratGrid K i := by
  rcases mem_ratGrid_iff.mp hq with ⟨a, ha1, _, rfl⟩
  rcases hdvd with ⟨s, rfl⟩
  have hs : 0 < s := Nat.pos_of_mul_pos_left hi
  have heq : ((a + m * s : ℕ) : ℚ) / ((D * s : ℕ) : ℚ) =
      (a : ℚ) / ((D * s : ℕ) : ℚ) + (m : ℚ) / D := by
    push_cast; field_simp [Nat.cast_ne_zero.mpr hD.ne', Nat.cast_ne_zero.mpr hs.ne']
  rw [← heq, div_le_iff₀ (Nat.cast_pos.mpr hi)] at hbound
  exact mem_ratGrid_iff.mpr ⟨a + m * s, by omega, by exact_mod_cast hbound, heq.symm⟩

/-- The paper's literal Farey-style definition of `[K]_i` (assuming `1 ≤ q ≤ i`). -/
def ratGridLiteral (K i : ℕ) : Set ℚ :=
  {r : ℚ | ∃ p q : ℤ, 1 ≤ q ∧ q ≤ i ∧ 0 < (p : ℚ) / q ∧ (p : ℚ) / q ≤ K ∧ r = (p : ℚ) / q}

lemma ratGridLiteral_def (K i : ℕ) :
    ratGridLiteral K i =
      {r : ℚ | ∃ p q : ℤ, 1 ≤ q ∧ q ≤ i ∧ 0 < (p : ℚ) / q ∧ (p : ℚ) / q ≤ K ∧
        r = (p : ℚ) / q} := by rfl

/-- Discrepancy witness for `ratGridLiteral`: even for `K = 1, i = 3`, `1 / 3 ∈ [1]_3` has
`1 / 3 + 1 / 2 ∉ [1]_3` and `|[1]_3| = 4 ≠ 1 * 3`. -/
theorem ratGridLiteralDiscrepancy :
    (1 / 3 : ℚ) ∈ ratGridLiteral 1 3 ∧ (1 / 3 + 1 / 2 : ℚ) ∉ ratGridLiteral 1 3 ∧
      (ratGridLiteral 1 3).ncard ≠ 1 * 3 := by
  have hmem : (1 / 3 : ℚ) ∈ ratGridLiteral 1 3 :=
    ⟨1, 3, by omega, by omega, by norm_num, by norm_num, by norm_num⟩
  have hnmem : (1 / 3 + 1 / 2 : ℚ) ∉ ratGridLiteral 1 3 := by
    rintro ⟨p, q, hq1, _, _, _, heq⟩
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast (by omega : (0 : ℤ) < q)
    have h56 : (5 : ℚ) / 6 = (p : ℚ) / q := by norm_num at heq; exact heq
    have hmul : (5 : ℤ) * q = 6 * p := by
      exact_mod_cast (show (5 : ℚ) * q = 6 * p by field_simp [hq_pos.ne'] at h56; exact h56)
    omega
  have hset : ratGridLiteral 1 3 = {(1 / 3 : ℚ), 1 / 2, 2 / 3, 1} := by
    ext r
    simp only [ratGridLiteral, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, q, hq1, hq3, hpq0, hpq1, rfl⟩
      have hq_pos : (0 : ℚ) < q := by exact_mod_cast (by omega : (0 : ℤ) < q)
      have hp_pos : (0 : ℤ) < p := by exact_mod_cast (div_pos_iff_of_pos_right hq_pos).mp hpq0
      have hp_le : p ≤ q := by push_cast at hpq1; exact_mod_cast (div_le_one hq_pos).mp hpq1
      interval_cases q <;> interval_cases p <;> norm_num
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, 3, by omega, by omega, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨1, 2, by omega, by omega, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨2, 3, by omega, by omega, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨1, 1, by omega, by omega, by norm_num, by norm_num, by norm_num⟩
  have hcard : (ratGridLiteral 1 3).ncard = 4 := by
    rw [hset, show ({(1 / 3 : ℚ), 1 / 2, 2 / 3, 1} : Set ℚ) =
        (({1 / 3, 1 / 2, 2 / 3, 1} : Finset ℚ) : Set ℚ) by ext; simp,
      Set.ncard_coe_finset, Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  exact ⟨hmem, hnmem, by omega⟩

end FiniteCirculations

end Papers.arxiv_2512_17071
