module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.BorsukUlam
public import Papers.arxiv_2504_05861.Defs
public import Papers.arxiv_2504_05861.MilnorThom
public import Papers.arxiv_2504_05861.SolymosiTao
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Connected Polynomial Partitioning: Helpers, 1D Base Case, Extraction, and Case I

This helper module provides the shared analytic/topological lemmas, the `d = 1` base case
(`cor_polypartition_open_one`), the heavy degree-`≤ Δ_0` hypersurface extraction loop
(`heavy_hypersurface_extraction`), and Case I (`caseI_step`) for **Corollary 2.3**
(`cor:polypartition`, `main.tex:388-395`) in `PolyPartitionConnected.lean`.
-/

namespace Papers.arxiv_2504_05861

public section

/-! ### 1. Shared Crossing, Hölder, Embedding, and Segment Helpers -/

section Helpers

/-- Crossing reduction from semialgebraic sets of complexity `(s, Δ)` to degree-`≤ Δ` polynomial
zero sets on any family of connected cells. -/
lemma card_crossed_semialg_le_of_poly {d q s Δ : ℕ}
    {cells : Fin q → Set (Fin d → ℝ)} (hconn : ∀ c, IsConnected (cells c)) {B : ℝ}
    (hB : ∀ h : MvPolynomial (Fin d) ℝ, h.totalDegree ≤ Δ →
      (({c : Fin q | Crosses (polyZeroSet h) (cells c)}).ncard : ℝ) ≤ B)
    {S : Set (Fin d → ℝ)} (hS : HasBoundedDescriptionComplexity s Δ S) :
    (({c : Fin q | Crosses S (cells c)}).ncard : ℝ) ≤ (s : ℝ) * B := by
  classical
  obtain ⟨p, Ψ, hp_deg, rfl⟩ := hS
  let X : Finset (Fin q) := Finset.univ.filter fun c ↦
    Crosses {x : Fin d → ℝ | Ψ fun j ↦ SignType.sign (MvPolynomial.eval x (p j))} (cells c)
  have hX_ncard : ({c : Fin q | Crosses
      {x : Fin d → ℝ | Ψ fun j ↦ SignType.sign (MvPolynomial.eval x (p j))} (cells c)}).ncard =
      X.card := by
    have heq : {c : Fin q | Crosses
        {x : Fin d → ℝ | Ψ fun j ↦ SignType.sign (MvPolynomial.eval x (p j))} (cells c)} =
        (X : Set (Fin q)) := by ext c; simp [X]
    rw [heq, Set.ncard_coe_finset]
  rw [hX_ncard]
  have hsub : X ⊆ (Finset.univ : Finset (Fin s)).biUnion fun j ↦
      Finset.univ.filter fun c : Fin q ↦ Crosses (polyZeroSet (p j)) (cells c) := by
    intro c hc
    obtain ⟨⟨a, haC, haS⟩, ⟨b, hbC, hbS⟩⟩ := (Finset.mem_filter.mp hc).2
    have hdiff : ∃ j : Fin s,
        SignType.sign (MvPolynomial.eval a (p j)) ≠
        SignType.sign (MvPolynomial.eval b (p j)) := by
      by_contra hall; push Not at hall
      have hfun : (fun j ↦ SignType.sign (MvPolynomial.eval a (p j))) =
          (fun j ↦ SignType.sign (MvPolynomial.eval b (p j))) := funext hall
      have haS' : Ψ (fun j ↦ SignType.sign (MvPolynomial.eval a (p j))) := haS
      rw [hfun] at haS'
      exact hbS haS'
    obtain ⟨j, hj⟩ := hdiff
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ c, ?_, ?_⟩⟩
    · by_cases ha0 : MvPolynomial.eval a (p j) = 0
      · exact ⟨a, haC, ha0⟩
      · by_cases hb0 : MvPolynomial.eval b (p j) = 0
        · exact ⟨b, hbC, hb0⟩
        · have himg : IsPreconnected ((fun z ↦ MvPolynomial.eval z (p j)) '' cells c) :=
            (hconn c).isPreconnected.image _ (MvPolynomial.continuous_eval (p j)).continuousOn
          rcases lt_or_gt_of_ne ha0 with han | hap <;> rcases lt_or_gt_of_ne hb0 with hbn | hbp
          · exact (hj (by rw [sign_neg han, sign_neg hbn])).elim
          · obtain ⟨z, hzC, hz0⟩ := himg.Icc_subset ⟨a, haC, rfl⟩ ⟨b, hbC, rfl⟩ ⟨han.le, hbp.le⟩
            exact ⟨z, hzC, hz0⟩
          · obtain ⟨z, hzC, hz0⟩ := himg.Icc_subset ⟨b, hbC, rfl⟩ ⟨a, haC, rfl⟩ ⟨hbn.le, hap.le⟩
            exact ⟨z, hzC, hz0⟩
          · exact (hj (by rw [sign_pos hap, sign_pos hbp])).elim
    · by_cases ha0 : MvPolynomial.eval a (p j) = 0
      · refine ⟨b, hbC, fun hb0 ↦ hj ?_⟩
        have hb0' : MvPolynomial.eval b (p j) = 0 := hb0
        rw [ha0, hb0']
      · exact ⟨a, haC, ha0⟩
  have hcard_le : (X.card : ℝ) ≤ ∑ j : Fin s,
      ((Finset.univ.filter fun c : Fin q ↦ Crosses (polyZeroSet (p j)) (cells c)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (X.card : ℝ)
      ≤ ∑ j : Fin s, ((Finset.univ.filter fun c : Fin q ↦
          Crosses (polyZeroSet (p j)) (cells c)).card : ℝ) := hcard_le
    _ ≤ ∑ _j : Fin s, B := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hnc : ({c : Fin q | Crosses (polyZeroSet (p j)) (cells c)}).ncard =
            (Finset.univ.filter fun c : Fin q ↦
              Crosses (polyZeroSet (p j)) (cells c)).card := by
          have heq : {c : Fin q | Crosses (polyZeroSet (p j)) (cells c)} =
              ((Finset.univ.filter fun c : Fin q ↦
                Crosses (polyZeroSet (p j)) (cells c)) : Set (Fin q)) := by ext c; simp
          rw [heq, Set.ncard_coe_finset]
        rw [← hnc]
        exact hB (p j) (hp_deg j)
    _ = (s : ℝ) * B := by simp

/-- Discrete Hölder inequality for exponents `0 ≤ θ ≤ 1`:
`∑ i ∈ I, (a i) ^ θ ≤ |I| ^ (1 - θ) * (∑ i ∈ I, a i) ^ θ`. -/
lemma holder_sum_rpow_le {α : Type*} (I : Finset α) (a : α → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ∑ i ∈ I, (a i) ^ θ ≤ (I.card : ℝ) ^ (1 - θ) * (∑ i ∈ I, a i) ^ θ := by
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos
  · simp
  rcases eq_or_lt_of_le hθ₁ with rfl | hθ_lt1
  · simp
  let S : ℝ := ∑ i ∈ I, a i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg ha
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hall0 : ∀ i ∈ I, a i = 0 := fun i hi ↦
      le_antisymm (by
        have hle := Finset.single_le_sum ha hi
        linarith) (ha i hi)
    have hsum0 : ∑ i ∈ I, (a i) ^ θ = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [hall0 i hi, Real.zero_rpow hθ_pos.ne']
    rw [hsum0]; positivity
  let N : ℝ := (I.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr hIne)
  have h1θ_pos : 0 < 1 - θ := by linarith
  have hterm : ∀ i ∈ I, (a i) ^ θ / (N ^ (1 - θ) * S ^ θ) ≤ (1 - θ) / N + θ * (a i / S) := by
    intro i hi
    have h1 := Real.geom_mean_le_arith_mean2_weighted h1θ_pos.le hθ_pos.le
      (show (0 : ℝ) ≤ 1 / N by positivity)
      (show (0 : ℝ) ≤ a i / S from div_nonneg (ha i hi) hS_pos.le) (by ring)
    have hpow1 : (1 / N) ^ (1 - θ) = 1 / N ^ (1 - θ) := by
      rw [Real.div_rpow zero_le_one hN_pos.le, Real.one_rpow]
    have hpow2 : (a i / S) ^ θ = (a i) ^ θ / S ^ θ := Real.div_rpow (ha i hi) hS_pos.le θ
    rw [hpow1, hpow2] at h1
    have hmul : (1 / N ^ (1 - θ)) * ((a i) ^ θ / S ^ θ) = (a i) ^ θ / (N ^ (1 - θ) * S ^ θ) := by
      ring
    rw [hmul] at h1
    linarith [show (1 - θ) * (1 / N) = (1 - θ) / N by ring]
  have hsum_le : (∑ i ∈ I, (a i) ^ θ) / (N ^ (1 - θ) * S ^ θ) ≤ 1 := by
    calc (∑ i ∈ I, (a i) ^ θ) / (N ^ (1 - θ) * S ^ θ)
        = ∑ i ∈ I, (a i) ^ θ / (N ^ (1 - θ) * S ^ θ) := Finset.sum_div _ _ _
      _ ≤ ∑ i ∈ I, ((1 - θ) / N + θ * (a i / S)) := Finset.sum_le_sum hterm
      _ = (∑ _i ∈ I, (1 - θ) / N) + θ * (∑ i ∈ I, a i / S) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = N * ((1 - θ) / N) + θ * (S / S) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
      _ = 1 := by
          rw [mul_div_cancel₀ _ hN_pos.ne', div_self hS_pos.ne']; ring
  exact (div_le_one (by positivity)).mp hsum_le

/-- Pulling a connected set back across an open embedding `φ : E → Y` preserves connectedness. -/
lemma isConnected_pullback_openEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {E : Set X} {φ : E → Y} (hφ : Topology.IsOpenEmbedding φ)
    {T : Set Y} (hT_sub : T ⊆ Set.range φ) (hT_conn : IsConnected T) :
    IsConnected (Subtype.val '' (φ ⁻¹' T)) := by
  let S : Set X := Subtype.val '' (φ ⁻¹' T)
  have hSne : S.Nonempty := by
    obtain ⟨y, hy⟩ := hT_conn.nonempty
    obtain ⟨x, rfl⟩ := hT_sub hy
    exact ⟨x.1, x, hy, rfl⟩
  refine ⟨hSne, fun U₁ U₂ hU₁ hU₂ hSU h1ne h2ne ↦ ?_⟩
  let V₁ : Set Y := φ '' (Subtype.val ⁻¹' U₁)
  let V₂ : Set Y := φ '' (Subtype.val ⁻¹' U₂)
  have hV₁ : IsOpen V₁ := hφ.isOpenMap _ (hU₁.preimage continuous_subtype_val)
  have hV₂ : IsOpen V₂ := hφ.isOpenMap _ (hU₂.preimage continuous_subtype_val)
  have hTV : T ⊆ V₁ ∪ V₂ := by
    intro y hy
    obtain ⟨x, rfl⟩ := hT_sub hy
    have hxS : x.1 ∈ S := ⟨x, hy, rfl⟩
    rcases hSU hxS with h1 | h2
    · exact Or.inl ⟨x, h1, rfl⟩
    · exact Or.inr ⟨x, h2, rfl⟩
  have hTV₁ : (T ∩ V₁).Nonempty := by
    obtain ⟨_, ⟨x, hxT, rfl⟩, hxU⟩ := h1ne
    exact ⟨φ x, hxT, x, hxU, rfl⟩
  have hTV₂ : (T ∩ V₂).Nonempty := by
    obtain ⟨_, ⟨x, hxT, rfl⟩, hxU⟩ := h2ne
    exact ⟨φ x, hxT, x, hxU, rfl⟩
  obtain ⟨y, hyT, ⟨x₁, hx₁U, hx₁y⟩, ⟨x₂, hx₂U, hx₂y⟩⟩ :=
    hT_conn.isPreconnected V₁ V₂ hV₁ hV₂ hTV hTV₁ hTV₂
  have hx12 : x₁ = x₂ := hφ.injective (hx₁y.trans hx₂y.symm)
  subst hx12
  exact ⟨x₁.1, ⟨x₁, by change φ x₁ ∈ T; rw [hx₁y]; exact hyT, rfl⟩, hx₁U, hx₂U⟩

/-- Explicit closed line segment between `a` and `b` in `Fin d → ℝ`. -/
def closedSeg {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  (fun t : ℝ ↦ (1 - t) • a + t • b) '' Set.Icc (0 : ℝ) 1

lemma left_mem_closedSeg {d : ℕ} (a b : Fin d → ℝ) : a ∈ closedSeg a b :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

lemma right_mem_closedSeg {d : ℕ} (a b : Fin d → ℝ) : b ∈ closedSeg a b :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩

lemma isConnected_closedSeg {d : ℕ} (a b : Fin d → ℝ) : IsConnected (closedSeg a b) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - t) • a + t • b) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  exact (isConnected_Icc zero_le_one).image _ hcont.continuousOn

lemma closedSeg_subset_ball {d : ℕ} {a b : Fin d → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hb : b ∈ Metric.ball a ε) : closedSeg a b ⊆ Metric.ball a ε := by
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε] at hb ⊢
  intro j
  rw [Real.dist_eq]
  have hsub : ((1 - t) • a + t • b) j - a j = t * (b j - a j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsub, abs_mul, abs_of_nonneg ht0]
  have hbj : |b j - a j| < ε := by simpa [Real.dist_eq] using hb j
  calc t * |b j - a j| ≤ 1 * |b j - a j| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
    _ = |b j - a j| := one_mul _
    _ < ε := hbj

lemma dist_right_le_of_mem_closedSeg {d : ℕ} {a b z : Fin d → ℝ}
    (hz : z ∈ closedSeg a b) : dist z b ≤ dist a b := by
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  rw [dist_pi_le_iff dist_nonneg]
  intro j
  rw [Real.dist_eq]
  have hsub : ((1 - t) • a + t • b) j - b j = (1 - t) * (a j - b j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsub, abs_mul, abs_of_nonneg (by linarith)]
  calc (1 - t) * |a j - b j| ≤ 1 * |a j - b j| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = dist (a j) (b j) := by rw [one_mul, Real.dist_eq]
    _ ≤ dist a b := dist_le_pi_dist a b j

/-- Combining a connected base set `C` with finitely many connected sets meeting `C`. -/
lemma isConnected_union_finset_biUnion {X ι : Type*} [TopologicalSpace X]
    {C : Set X} (hC : IsConnected C) (s : Finset ι) (F : ι → Set X)
    (hF_conn : ∀ i ∈ s, IsPreconnected (F i)) (hF_hit : ∀ i ∈ s, (C ∩ F i).Nonempty) :
    IsConnected (C ∪ ⋃ i ∈ s, F i) := by
  classical
  refine ⟨hC.nonempty.mono Set.subset_union_left, ?_⟩
  induction s using Finset.induction_on with
  | empty => simpa using hC.isPreconnected
  | @insert a t hat ih =>
    have heq : C ∪ ⋃ i ∈ insert a t, F i = (C ∪ ⋃ i ∈ t, F i) ∪ F a := by
      ext x; simp [or_left_comm, or_comm]
    rw [heq]
    have hpre_t := ih (fun i hi ↦ hF_conn i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hF_hit i (Finset.mem_insert_of_mem hi))
    obtain ⟨x, hxC, hxF⟩ := hF_hit a (Finset.mem_insert_self a t)
    exact hpre_t.union x (Or.inl hxC) hxF (hF_conn a (Finset.mem_insert_self a t))

end Helpers

/-! ### 2. Base Case `d = 1` -/

section BaseCase1D

/-- Base case `d = 1` of the open-domain connected polynomial partition theorem. -/
lemma cor_polypartition_open_one (s_0 Δ_0 : ℕ) :
    ∃ C_q C_cross : ℝ, 0 < C_q ∧ 0 < C_cross ∧
      ∀ (U : Set (Fin 1 → ℝ)), IsConnected U →
        ∀ {m M : ℕ} (P : Fin m → (Fin 1 → ℝ)) (Q : Finset (Fin m)),
          (∀ i ∈ Q, P i ∈ U) → 1 ≤ M →
          let κ : ℝ := max 1 ((Q.card : ℝ) / (M : ℝ))
          ∃ (q : ℕ) (partOf : Q → Fin q) (cells : Fin q → Set (Fin 1 → ℝ)),
            (q : ℝ) ≤ C_q * κ ∧
            (∀ c : Fin q, ({i : Q | partOf i = c}).ncard ≤ M) ∧
            (∀ c : Fin q, IsConnected (cells c)) ∧
            (∀ c : Fin q, cells c ⊆ U) ∧
            (∀ i : Q, P i.1 ∈ cells (partOf i)) ∧
            (∀ (S : Set (Fin 1 → ℝ)), HasBoundedDescriptionComplexity s_0 Δ_0 S →
              (({c : Fin q | Crosses S (cells c)}).ncard : ℝ) ≤
                C_cross * κ ^ ((1 : ℝ) - (1 : ℝ) / ((1 : ℕ) : ℝ))) := by
  classical
  refine ⟨2, 2 * ((s_0 * Δ_0 : ℕ) : ℝ) + 1, by positivity, by positivity,
    fun U hU_conn m M P Q hQU hM ↦ ?_⟩
  dsimp only
  have hexp0 : (1 : ℝ) - (1 : ℝ) / ((1 : ℕ) : ℝ) = 0 := by norm_num
  rw [hexp0]
  simp only [Real.rpow_zero, mul_one]
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · refine ⟨0, fun i ↦ (Finset.notMem_empty i.1 i.2).elim, Fin.elim0, ?_,
      fun c ↦ Fin.elim0 c, fun c ↦ Fin.elim0 c, fun c ↦ Fin.elim0 c,
      fun i ↦ (Finset.notMem_empty i.1 i.2).elim, fun S _ ↦ ?_⟩
    · simp only [Nat.cast_zero]; positivity
    · have hemp : {c : Fin 0 | Crosses S (Fin.elim0 c)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun c _ ↦ Fin.elim0 c
      rw [hemp, Set.ncard_empty, Nat.cast_zero]; positivity
  let n : ℕ := Q.card
  have hn_pos : 0 < n := Finset.card_pos.mpr hQne
  let eQ : Fin n ≃ Q := Q.equivFin.symm
  let xVal : Fin n → ℝ := fun r ↦ P (eQ r).1 0
  let σ : Equiv.Perm (Fin n) := Tuple.sort xVal
  have hmono : Monotone (fun r : Fin n ↦ xVal (σ r)) := Tuple.monotone_sort xVal
  let ordQ : Fin n ≃ Q := σ.trans eQ
  let q : ℕ := (n - 1) / M + 1
  have hq_le : (q : ℝ) ≤ 2 * max 1 ((n : ℝ) / (M : ℝ)) := by
    have hdiv : (((n - 1) / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
      have h1 : (((n - 1) / M) * M : ℕ) ≤ n :=
        (Nat.div_mul_le_self (n - 1) M).trans (Nat.sub_le n 1)
      have h1R : (((n - 1) / M : ℕ) : ℝ) * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))).mpr h1R
    have hmax1 : (1 : ℝ) ≤ max 1 ((n : ℝ) / (M : ℝ)) := le_max_left _ _
    have hmax2 : (n : ℝ) / (M : ℝ) ≤ max 1 ((n : ℝ) / (M : ℝ)) := le_max_right _ _
    dsimp only [q]
    push_cast
    linarith
  let partOf : Q → Fin q := fun i ↦
    ⟨(ordQ.symm i).1 / M, by
      have hle : (ordQ.symm i).1 ≤ n - 1 := Nat.le_sub_one_of_lt (ordQ.symm i).2
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)⟩
  let loIdx (c : Fin q) : Fin n :=
    ⟨c.1 * M, by
      have hc : c.1 ≤ (n - 1) / M := Nat.lt_succ_iff.mp c.2
      have h1 : c.1 * M ≤ ((n - 1) / M) * M := Nat.mul_le_mul_right M hc
      have h2 : ((n - 1) / M) * M ≤ n - 1 := Nat.div_mul_le_self (n - 1) M
      omega⟩
  let hiIdx (c : Fin q) : Fin n := ⟨min (n - 1) ((c.1 + 1) * M - 1), by omega⟩
  let lo (c : Fin q) : ℝ := xVal (σ (loIdx c))
  let hi (c : Fin q) : ℝ := xVal (σ (hiIdx c))
  have hlo_le_hi : ∀ c : Fin q, lo c ≤ hi c := fun c ↦ by
    apply hmono
    change (loIdx c).1 ≤ (hiIdx c).1
    dsimp only [loIdx, hiIdx]
    have hlt : c.1 * M < n := (loIdx c).2
    have hstep : c.1 * M ≤ (c.1 + 1) * M - 1 := by
      have : (c.1 + 1) * M = c.1 * M + M := by ring
      omega
    exact le_min (by omega) hstep
  have hhi_le_lo : ∀ c₁ c₂ : Fin q, c₁ < c₂ → hi c₁ ≤ lo c₂ := fun c₁ c₂ hlt ↦ by
    apply hmono
    change (hiIdx c₁).1 ≤ (loIdx c₂).1
    dsimp only [hiIdx, loIdx]
    have h1 : (c₁.1 + 1) * M ≤ c₂.1 * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hlt)
    exact (min_le_right _ _).trans (by omega)
  let cells (c : Fin q) : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | lo c ≤ x 0 ∧ x 0 ≤ hi c}
  have hcells_conn : ∀ c : Fin q, IsConnected (cells c) := fun c ↦ by
    have heq : cells c = (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) '' Set.Icc (lo c) (hi c) := by
      ext x
      simp only [cells, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · intro hx; exact ⟨x 0, hx, funext fun j ↦ by simp [Fin.eq_zero j]⟩
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [heq]
    exact (isConnected_Icc (hlo_le_hi c)).image _ (continuous_pi fun _ ↦ continuous_id).continuousOn
  have hcells_sub : ∀ c : Fin q, cells c ⊆ U := fun c x hx ↦ by
    have himg : IsPreconnected ((fun y : Fin 1 → ℝ ↦ y 0) '' U) :=
      hU_conn.isPreconnected.image _ (continuous_apply 0).continuousOn
    have hloU : lo c ∈ (fun y : Fin 1 → ℝ ↦ y 0) '' U :=
      ⟨P (ordQ (loIdx c)).1, hQU _ (ordQ (loIdx c)).2, rfl⟩
    have hhiU : hi c ∈ (fun y : Fin 1 → ℝ ↦ y 0) '' U :=
      ⟨P (ordQ (hiIdx c)).1, hQU _ (ordQ (hiIdx c)).2, rfl⟩
    obtain ⟨y, hyU, hy0⟩ := himg.Icc_subset hloU hhiU hx
    have hyx : y = x := funext fun j ↦ by rw [Fin.eq_zero j]; exact hy0
    rwa [← hyx]
  have hmem_cell : ∀ i : Q, P i.1 ∈ cells (partOf i) := fun i ↦ by
    let r : Fin n := ordQ.symm i
    have hPi : P i.1 0 = xVal (σ r) := by
      have h1 : ordQ r = i := ordQ.apply_symm_apply i
      conv_lhs => rw [← h1]
      rfl
    change lo (partOf i) ≤ P i.1 0 ∧ P i.1 0 ≤ hi (partOf i)
    rw [hPi]
    constructor
    · apply hmono
      change (loIdx (partOf i)).1 ≤ r.1
      exact Nat.div_mul_le_self r.1 M
    · apply hmono
      change r.1 ≤ (hiIdx (partOf i)).1
      dsimp only [hiIdx, partOf]
      refine le_min (Nat.le_sub_one_of_lt r.2) ?_
      have hlt : r.1 < (r.1 / M + 1) * M := by
        have := Nat.div_add_mod r.1 M
        have := Nat.mod_lt r.1 (by omega : 0 < M)
        nlinarith
      change r.1 ≤ (r.1 / M + 1) * M - 1
      omega
  have hfiber : ∀ c : Fin q, ({i : Q | partOf i = c}).ncard ≤ M := fun c ↦ by
    let S : Finset Q := Finset.univ.filter fun i : Q ↦ partOf i = c
    have hnc : ({i : Q | partOf i = c}).ncard = S.card := by
      have : {i : Q | partOf i = c} = (S : Set Q) := by ext i; simp [S]
      rw [this, Set.ncard_coe_finset]
    rw [hnc]
    have hinj : Set.InjOn (fun i : Q ↦ (ordQ.symm i).1 - c.1 * M) S := by
      intro i₁ hi₁ i₂ hi₂ hsub
      dsimp only at hsub
      have h1 : (ordQ.symm i₁).1 / M = c.1 := congrArg Fin.val (Finset.mem_filter.mp hi₁).2
      have h2 : (ordQ.symm i₂).1 / M = c.1 := congrArg Fin.val (Finset.mem_filter.mp hi₂).2
      have hge1 : c.1 * M ≤ (ordQ.symm i₁).1 := h1 ▸ Nat.div_mul_le_self _ M
      have hge2 : c.1 * M ≤ (ordQ.symm i₂).1 := h2 ▸ Nat.div_mul_le_self _ M
      exact ordQ.symm.injective (Fin.ext (by omega))
    have hsub_rng : (S.image fun i : Q ↦ (ordQ.symm i).1 - c.1 * M) ⊆ Finset.range M := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.mem_range]
      have h1 : (ordQ.symm i).1 / M = c.1 := congrArg Fin.val (Finset.mem_filter.mp hi).2
      have hlt : (ordQ.symm i).1 < (c.1 + 1) * M := by
        have := Nat.div_add_mod (ordQ.symm i).1 M
        have := Nat.mod_lt (ordQ.symm i).1 (by omega : 0 < M)
        nlinarith
      have : (c.1 + 1) * M = c.1 * M + M := by ring
      omega
    calc S.card = (S.image fun i : Q ↦ (ordQ.symm i).1 - c.1 * M).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range M).card := Finset.card_le_card hsub_rng
      _ = M := Finset.card_range M
  have hpoly_cross : ∀ h : MvPolynomial (Fin 1) ℝ, h.totalDegree ≤ Δ_0 →
      (({c : Fin q | Crosses (polyZeroSet h) (cells c)}).ncard : ℝ) ≤ (2 * Δ_0 : ℕ) := by
    intro h hh_deg
    let X : Finset (Fin q) := Finset.univ.filter fun c ↦ Crosses (polyZeroSet h) (cells c)
    have hnc : ({c : Fin q | Crosses (polyZeroSet h) (cells c)}).ncard = X.card := by
      have : {c : Fin q | Crosses (polyZeroSet h) (cells c)} = (X : Set (Fin q)) := by
        ext c; simp [X]
      rw [this, Set.ncard_coe_finset]
    rw [hnc]
    norm_cast
    rcases X.eq_empty_or_nonempty with hXemp | hXne
    · rw [hXemp, Finset.card_empty]; exact Nat.zero_le _
    let p : Polynomial ℝ := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) h
    have hp_eval : ∀ z : Fin 1 → ℝ, p.eval (z 0) = MvPolynomial.eval z h := by
      intro z
      suffices ∀ (g : MvPolynomial (Fin 1) ℝ),
          (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℝ)) g).eval (z 0) =
            MvPolynomial.eval z g from this h
      intro g
      induction g using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp [ha, hb]
      | mul_X a i ha => simp [Fin.eq_zero i, ha]
    have hp_ne : p ≠ 0 := by
      intro h0
      obtain ⟨c₀, hc₀⟩ := hXne
      obtain ⟨_, ⟨b, _, hb⟩⟩ := (Finset.mem_filter.mp hc₀).2
      apply hb
      change MvPolynomial.eval b h = 0
      rw [← hp_eval b, h0, Polynomial.eval_zero]
    have hp_deg : p.natDegree ≤ Δ_0 := by
      rw [Polynomial.natDegree_le_iff_degree_le]
      have hsum : p = ∑ α ∈ h.support, Polynomial.C (h.coeff α) * Polynomial.X ^ (α 0) := by
        conv_lhs => rw [show p = MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) h from rfl,
          MvPolynomial.as_sum h, map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        simp
      rw [hsum]
      refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun α hα ↦ ?_)
      have hle : α 0 ≤ Δ_0 := by
        have h1 : α.degree ≤ h.totalDegree := MvPolynomial.le_totalDegree hα
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_one] at h1
        exact h1.trans hh_deg
      exact (Polynomial.degree_C_mul_X_pow_le (α 0) (h.coeff α)).trans (by exact_mod_cast hle)
    have hlt_of_X : ∀ c ∈ X, lo c < hi c := fun c hc ↦ by
      rcases lt_or_eq_of_le (hlo_le_hi c) with hlt | heq
      · exact hlt
      · exfalso
        obtain ⟨⟨a, haC, haZ⟩, ⟨b, hbC, hbZ⟩⟩ := (Finset.mem_filter.mp hc).2
        have hab : a = b := funext fun j ↦ by
          rw [Fin.eq_zero j]
          have ha0 : a 0 = lo c := le_antisymm (heq ▸ haC.2) haC.1
          have hb0 : b 0 = lo c := le_antisymm (heq ▸ hbC.2) hbC.1
          rw [ha0, hb0]
        exact hbZ (hab ▸ haZ)
    let X_left : Finset (Fin q) := X.filter fun c ↦ p.eval (lo c) = 0
    let X_right : Finset (Fin q) := X.filter fun c ↦ p.eval (lo c) ≠ 0
    have hX_split : X.card = X_left.card + X_right.card := by
      have hdisj : Disjoint X_left X_right := by
        rw [Finset.disjoint_left]; intro c hc1 hc2
        exact (Finset.mem_filter.mp hc2).2 (Finset.mem_filter.mp hc1).2
      have hunion : X_left ∪ X_right = X := by
        ext c; simp only [X_left, X_right, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hleft_le : X_left.card ≤ Δ_0 := by
      have hinj : Set.InjOn lo X_left := by
        intro c₁ hc₁ c₂ hc₂ heq
        rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
        · exfalso
          have h1 := hlt_of_X c₁ (Finset.mem_filter.mp hc₁).1
          have h2 := hhi_le_lo c₁ c₂ hlt
          linarith
        · rfl
        · exfalso
          have h1 := hlt_of_X c₂ (Finset.mem_filter.mp hc₂).1
          have h2 := hhi_le_lo c₂ c₁ hgt
          linarith
      have hsub : X_left.image lo ⊆ p.roots.toFinset := by
        intro t ht
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot]
        exact (Finset.mem_filter.mp hc).2
      calc X_left.card = (X_left.image lo).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
        _ ≤ Δ_0 := hp_deg
    have hright_ex : ∀ c : X_right, ∃ t : ℝ, lo c.1 < t ∧ t ≤ hi c.1 ∧ p.eval t = 0 := by
      intro c
      have hcX : c.1 ∈ X := (Finset.mem_filter.mp c.2).1
      have hne_lo : p.eval (lo c.1) ≠ 0 := (Finset.mem_filter.mp c.2).2
      obtain ⟨⟨a, haC, haZ⟩, _⟩ := (Finset.mem_filter.mp hcX).2
      have ha0 : p.eval (a 0) = 0 := by rw [hp_eval]; exact haZ
      have hne_a : lo c.1 ≠ a 0 := fun hEq ↦ hne_lo (hEq ▸ ha0)
      exact ⟨a 0, lt_of_le_of_ne haC.1 hne_a, haC.2, ha0⟩
    choose t_of ht_gt ht_le ht_root using hright_ex
    have hright_le : X_right.card ≤ Δ_0 := by
      have hinj : Function.Injective t_of := by
        intro c₁ c₂ heq
        by_contra hne
        rcases lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h)) with hlt | hgt
        · have h1 := hhi_le_lo c₁.1 c₂.1 hlt
          linarith [ht_le c₁, ht_gt c₂]
        · have h1 := hhi_le_lo c₂.1 c₁.1 hgt
          linarith [ht_le c₂, ht_gt c₁]
      have hsub : (Finset.univ : Finset X_right).image t_of ⊆ p.roots.toFinset := by
        intro t ht
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot]
        exact ht_root c
      calc X_right.card = Fintype.card X_right := (Fintype.card_coe _).symm
        _ = ((Finset.univ : Finset X_right).image t_of).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
        _ ≤ Δ_0 := hp_deg
    omega
  refine ⟨q, partOf, cells, hq_le, hfiber, hcells_conn, hcells_sub, hmem_cell, fun S hS ↦ ?_⟩
  have h1 := card_crossed_semialg_le_of_poly hcells_conn hpoly_cross hS
  have h2 : (s_0 : ℝ) * ((2 * Δ_0 : ℕ) : ℝ) ≤ 2 * ((s_0 * Δ_0 : ℕ) : ℝ) + 1 := by
    push_cast; linarith
  exact h1.trans h2

end BaseCase1D

/-! ### 3. Heavy Hypersurface Extraction Loop -/

section HeavyExtraction

/-- Repeatedly extract disjoint heavy degree-`≤ Δ_0` hypersurface subsets `A_α ⊆ Q` of size `> T`
until every nonzero polynomial of degree `≤ Δ_0` vanishes on at most `T` points of the remainder
`Q_rem = Q \ ⋃ α, A_α`. -/
lemma heavy_hypersurface_extraction {d Δ_0 m : ℕ}
    (P : Fin m → (Fin d → ℝ)) (Q : Finset (Fin m)) (T : ℕ) :
    ∃ (t : ℕ) (A : Fin t → Finset (Fin m)) (g : Fin t → MvPolynomial (Fin d) ℝ),
      (∀ α, A α ⊆ Q) ∧
      (∀ α β, α ≠ β → Disjoint (A α) (A β)) ∧
      (∀ α, g α ≠ 0 ∧ (g α).totalDegree ≤ Δ_0 ∧
        ∀ i ∈ A α, MvPolynomial.eval (P i) (g α) = 0) ∧
      (∀ α, T < (A α).card) ∧
      (∀ h : MvPolynomial (Fin d) ℝ, h ≠ 0 → h.totalDegree ≤ Δ_0 →
        ((Q \ Finset.univ.biUnion A).filter fun i ↦ MvPolynomial.eval (P i) h = 0).card ≤ T) := by
  classical
  induction hcard : Q.card using Nat.strong_induction_on generalizing Q with
  | ind n ih =>
    by_cases hex : ∃ g : MvPolynomial (Fin d) ℝ, g ≠ 0 ∧ g.totalDegree ≤ Δ_0 ∧
        T < (Q.filter fun i ↦ MvPolynomial.eval (P i) g = 0).card
    · obtain ⟨g₀, hg₀_ne, hg₀_deg, hg₀_card⟩ := hex
      let A₀ : Finset (Fin m) := Q.filter fun i ↦ MvPolynomial.eval (P i) g₀ = 0
      have hA₀_sub : A₀ ⊆ Q := Finset.filter_subset _ _
      have hQ'_lt : (Q \ A₀).card < n := by
        have h1 : (Q \ A₀).card + A₀.card = Q.card := Finset.card_sdiff_add_card_eq_card hA₀_sub
        have h2 : T < A₀.card := hg₀_card
        omega
      obtain ⟨t, A', g', hA'_sub, hA'_disj, hg', hA'_big, hrem⟩ :=
        ih (Q \ A₀).card hQ'_lt (Q \ A₀) rfl
      refine ⟨t + 1, Fin.cons A₀ A', Fin.cons g₀ g', ?_, ?_, ?_, ?_, ?_⟩
      · intro α
        refine Fin.cases hA₀_sub (fun β ↦ (hA'_sub β).trans Finset.sdiff_subset) α
      · intro α β
        refine Fin.cases ?_ (fun α' ↦ ?_) α <;> refine Fin.cases ?_ (fun β' ↦ ?_) β <;> intro hne
        · exact (hne rfl).elim
        · exact Finset.disjoint_of_subset_right (hA'_sub β') disjoint_sdiff_self_right
        · exact Finset.disjoint_of_subset_left (hA'_sub α') disjoint_sdiff_self_left
        · exact hA'_disj α' β' (fun h ↦ hne (congrArg Fin.succ h))
      · intro α
        refine Fin.cases ⟨hg₀_ne, hg₀_deg, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
          (fun β ↦ hg' β) α
      · intro α
        exact Fin.cases hg₀_card (fun β ↦ hA'_big β) α
      · have hsdiff_eq : Q \ Finset.univ.biUnion (Fin.cons A₀ A') =
            (Q \ A₀) \ Finset.univ.biUnion A' := by
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
          tauto
        rw [hsdiff_eq]
        exact hrem
    · push Not at hex
      refine ⟨0, Fin.elim0, Fin.elim0, fun α ↦ Fin.elim0 α, fun α ↦ Fin.elim0 α,
        fun α ↦ Fin.elim0 α, fun α ↦ Fin.elim0 α, ?_⟩
      have hemp : Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset (Fin m)) = ∅ := by simp
      rw [hemp, Finset.sdiff_empty]
      exact hex

end HeavyExtraction

/-! ### 4. Case I Single Step (Heavy Hypersurfaces via Universal CAD) -/

section CaseI

/-- Pure Hölder exponent aggregation helper for Case I (`d ≥ 2`). -/
private lemma holder_caseI_algebra {d M_cells : ℕ} (hd2 : 2 ≤ d)
    {C_c_sub κ cardIdx sumA : ℝ} (hCc : 1 ≤ C_c_sub) (hκ : 1 ≤ κ)
    (hcard_nn : 0 ≤ cardIdx) (hsum_nn : 0 ≤ sumA)
    (hcard_le : cardIdx ≤ (M_cells : ℝ) * (2 * κ) ^ ((1 : ℝ) / (d : ℝ)))
    (hsum_le : sumA ≤ (1 + 2 * (M_cells : ℝ)) * κ) :
    C_c_sub * (cardIdx ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) *
      sumA ^ ((1 : ℝ) - (1 : ℝ) / ((d - 1 : ℕ) : ℝ))) ≤
      (C_c_sub * (2 * (M_cells : ℝ) + 1) * (2 + 4 * (M_cells : ℝ))) *
        κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := (1 : ℝ) - (1 : ℝ) / ((d - 1 : ℕ) : ℝ)
  have hθ_nn : 0 ≤ θ := by
    have : (1 : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hd1_pos).mpr (by exact_mod_cast (show 1 ≤ d - 1 by omega))
    dsimp only [θ]; linarith
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]; linarith [show (0 : ℝ) ≤ 1 / ((d - 1 : ℕ) : ℝ) by positivity]
  have hA_pow : cardIdx ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) ≤
      (2 * (M_cells : ℝ) + 1) * κ ^ ((1 : ℝ) / ((d : ℝ) * ((d - 1 : ℕ) : ℝ))) := by
    have hbase_le : cardIdx ≤ (2 * (M_cells : ℝ) + 1) * κ ^ ((1 : ℝ) / (d : ℝ)) := by
      have h2pow : (2 * κ) ^ ((1 : ℝ) / (d : ℝ)) =
          (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * κ ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.mul_rpow zero_le_two (by linarith)
      have h2le : (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                ((div_le_one hd_pos).mpr (by exact_mod_cast (show 1 ≤ d by omega)))
          _ = 2 := Real.rpow_one 2
      calc cardIdx ≤ (M_cells : ℝ) * (2 * κ) ^ ((1 : ℝ) / (d : ℝ)) := hcard_le
        _ = (M_cells : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * κ ^ ((1 : ℝ) / (d : ℝ)) := by
            rw [h2pow]; ring
        _ ≤ (2 * (M_cells : ℝ) + 1) * κ ^ ((1 : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (by nlinarith [Nat.cast_nonneg (α := ℝ) M_cells]) (by positivity)
    calc cardIdx ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))
        ≤ ((2 * (M_cells : ℝ) + 1) * κ ^ ((1 : ℝ) / (d : ℝ))) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow hcard_nn hbase_le (by positivity)
      _ = (2 * (M_cells : ℝ) + 1) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) *
            (κ ^ ((1 : ℝ) / (d : ℝ))) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (2 * (M_cells : ℝ) + 1) * κ ^ ((1 : ℝ) / ((d : ℝ) * ((d - 1 : ℕ) : ℝ))) := by
          rw [← Real.rpow_mul (by linarith),
            show ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) =
              (1 : ℝ) / ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) by ring]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2 * (M_cells : ℝ) + 1) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ))
              ≤ (2 * (M_cells : ℝ) + 1) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) M_cells])
                  ((div_le_one hd1_pos).mpr (by exact_mod_cast (show 1 ≤ d - 1 by omega)))
            _ = 2 * (M_cells : ℝ) + 1 := Real.rpow_one _
  have hB_pow : sumA ^ θ ≤ (2 + 4 * (M_cells : ℝ)) * κ ^ θ := by
    have hle : sumA ≤ (2 + 4 * (M_cells : ℝ)) * κ := by
      linarith [hsum_le, Nat.cast_nonneg (α := ℝ) M_cells]
    calc sumA ^ θ ≤ ((2 + 4 * (M_cells : ℝ)) * κ) ^ θ := Real.rpow_le_rpow hsum_nn hle hθ_nn
      _ = (2 + 4 * (M_cells : ℝ)) ^ θ * κ ^ θ := Real.mul_rpow (by positivity) (by linarith)
      _ ≤ (2 + 4 * (M_cells : ℝ)) * κ ^ θ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2 + 4 * (M_cells : ℝ)) ^ θ ≤ (2 + 4 * (M_cells : ℝ)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le
                  (by linarith [Nat.cast_nonneg (α := ℝ) M_cells]) hθ_le1
            _ = 2 + 4 * (M_cells : ℝ) := Real.rpow_one _
  have hexp_sum : (1 : ℝ) / ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) + θ = (1 : ℝ) - (1 : ℝ) / (d : ℝ) := by
    have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith
    dsimp only [θ]; rw [hd1_eq]
    field_simp [hd_pos.ne', hd1_ne]; ring
  calc C_c_sub * (cardIdx ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) * sumA ^ θ)
      ≤ C_c_sub * (((2 * (M_cells : ℝ) + 1) * κ ^ ((1 : ℝ) / ((d : ℝ) * ((d - 1 : ℕ) : ℝ)))) *
          ((2 + 4 * (M_cells : ℝ)) * κ ^ θ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hA_pow hB_pow (by positivity) (by positivity))
          (by linarith)
    _ = (C_c_sub * (2 * (M_cells : ℝ) + 1) * (2 + 4 * (M_cells : ℝ))) *
          (κ ^ ((1 : ℝ) / ((d : ℝ) * ((d - 1 : ℕ) : ℝ))) * κ ^ θ) := by ring
    _ = (C_c_sub * (2 * (M_cells : ℝ) + 1) * (2 + 4 * (M_cells : ℝ))) *
          κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by
        rw [← Real.rpow_add (by linarith), hexp_sum]

/-- **Case I single step** (`d ≥ 2`): given `t` disjoint heavy degree-`≤ Δ_0` hypersurface sets
`A α ⊆ Q` with `t ≤ (k')^(1/d)`, `Q* = ⋃ α, A α`, slice each `U ∩ Z(g α)` by universal CAD and
invoke the lower-dimensional induction hypothesis on each positive-dimensional CAD fiber. -/
lemma caseI_step {d s_U Δ_U Δ_0 M_cells s_W Δ_W s_Z Δ_Z : ℕ} (hd2 : 2 ≤ d)
    {C_q_sub C_c_sub : ℝ} (hCq_sub : 1 ≤ C_q_sub) (hCc_sub : 1 ≤ C_c_sub)
    (hIH : ∀ e : ℕ, 1 ≤ e → e < d →
      ∀ (W : Set (Fin e → ℝ)), IsOpen W → IsConnected W →
        HasBoundedDescriptionComplexity s_W Δ_W W →
        ∀ {m M : ℕ} (P : Fin m → (Fin e → ℝ)) (Q : Finset (Fin m)),
          (∀ i ∈ Q, P i ∈ W) → 1 ≤ M →
          let κ : ℝ := max 1 ((Q.card : ℝ) / (M : ℝ))
          ∃ (q : ℕ) (partOf : Q → Fin q) (cells : Fin q → Set (Fin e → ℝ)),
            (q : ℝ) ≤ C_q_sub * κ ∧
            (∀ c : Fin q, ({i : Q | partOf i = c}).ncard ≤ M) ∧
            (∀ c : Fin q, IsConnected (cells c)) ∧
            (∀ c : Fin q, cells c ⊆ W) ∧
            (∀ i : Q, P i.1 ∈ cells (partOf i)) ∧
            (∀ (Z : Set (Fin e → ℝ)), HasBoundedDescriptionComplexity s_Z Δ_Z Z →
              (({c : Fin q | Crosses Z (cells c)}).ncard : ℝ) ≤
                C_c_sub * κ ^ ((1 : ℝ) - (1 : ℝ) / (e : ℝ))))
    (hCAD : ∀ (U : Set (Fin d → ℝ)), HasBoundedDescriptionComplexity s_U Δ_U U →
      ∀ (g : MvPolynomial (Fin d) ℝ), g ≠ 0 → g.totalDegree ≤ Δ_0 →
        ∃ (r : ℕ) (_ : r ≤ M_cells)
          (E : Fin r → Set (Fin d → ℝ))
          (e : Fin r → ℕ) (_ : ∀ γ, e γ < d)
          (ι : ∀ γ, Fin (e γ) → Fin d),
          (∀ γ, E γ ⊆ U ∩ polyZeroSet g) ∧
          (∀ x ∈ U ∩ polyZeroSet g, ∃ γ, x ∈ E γ) ∧
          (∀ γ, IsConnected (E γ)) ∧
          (∀ γ, Topology.IsOpenEmbedding (fun x : E γ ↦ x.1 ∘ ι γ)) ∧
          (∀ γ, HasBoundedDescriptionComplexity s_W Δ_W ((fun x ↦ x ∘ ι γ) '' E γ)) ∧
          (∀ γ (h : MvPolynomial (Fin d) ℝ), h.totalDegree ≤ Δ_0 →
            HasBoundedDescriptionComplexity s_Z Δ_Z
              ((fun x ↦ x ∘ ι γ) '' (E γ ∩ polyZeroSet h))))
    {U : Set (Fin d → ℝ)} (hU_comp : HasBoundedDescriptionComplexity s_U Δ_U U)
    {m M : ℕ} (hM : 1 ≤ M) (P : Fin m → (Fin d → ℝ)) (Q : Finset (Fin m))
    (hQU : ∀ i ∈ Q, P i ∈ U) (hQM : M < Q.card)
    {t : ℕ} (A : Fin t → Finset (Fin m)) (g : Fin t → MvPolynomial (Fin d) ℝ)
    (hA_sub : ∀ α, A α ⊆ Q) (hA_disj : ∀ α β, α ≠ β → Disjoint (A α) (A β))
    (hg : ∀ α, g α ≠ 0 ∧ (g α).totalDegree ≤ Δ_0 ∧
      ∀ i ∈ A α, MvPolynomial.eval (P i) (g α) = 0)
    (ht_le : (t : ℝ) ≤ ((Q.card / M + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :
    let Qstar : Finset (Fin m) := Finset.univ.biUnion A
    let κ : ℝ := max 1 ((Q.card : ℝ) / (M : ℝ))
    ∃ (q : ℕ) (partOf : Qstar → Fin q) (cells : Fin q → Set (Fin d → ℝ)),
      (q : ℝ) ≤ (C_q_sub * (1 + 2 * (M_cells : ℝ))) * κ ∧
      (∀ c : Fin q, ({i : Qstar | partOf i = c}).ncard ≤ M) ∧
      (∀ c : Fin q, IsConnected (cells c)) ∧
      (∀ c : Fin q, cells c ⊆ U) ∧
      (∀ i : Qstar, P i.1 ∈ cells (partOf i)) ∧
      (∀ h : MvPolynomial (Fin d) ℝ, h.totalDegree ≤ Δ_0 →
        (({c : Fin q | Crosses (polyZeroSet h) (cells c)}).ncard : ℝ) ≤
          (C_c_sub * (2 * (M_cells : ℝ) + 1) * (2 + 4 * (M_cells : ℝ))) *
            κ ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ))) := by
  classical
  dsimp only
  let Qstar : Finset (Fin m) := Finset.univ.biUnion A
  let κ : ℝ := max 1 ((Q.card : ℝ) / (M : ℝ))
  have hM_posR : (0 : ℝ) < (M : ℝ) := by positivity
  have hκ_eq : κ = (Q.card : ℝ) / (M : ℝ) :=
    max_eq_right ((one_le_div hM_posR).mpr (by exact_mod_cast hQM.le))
  have hκ_ge1 : (1 : ℝ) ≤ κ := le_max_left _ _
  have hk'_le_2κ : ((Q.card / M + 1 : ℕ) : ℝ) ≤ 2 * κ := by
    have hdiv : ((Q.card / M : ℕ) : ℝ) ≤ κ := by
      rw [hκ_eq, le_div_iff₀ hM_posR]
      exact_mod_cast Nat.div_mul_le_self Q.card M
    push_cast; linarith
  have hCAD_all : ∀ α : Fin t,
      ∃ (r : ℕ) (_ : r ≤ M_cells)
        (E : Fin r → Set (Fin d → ℝ))
        (e : Fin r → ℕ) (_ : ∀ γ, e γ < d)
        (ι : ∀ γ, Fin (e γ) → Fin d),
        (∀ γ, E γ ⊆ U ∩ polyZeroSet (g α)) ∧
        (∀ x ∈ U ∩ polyZeroSet (g α), ∃ γ, x ∈ E γ) ∧
        (∀ γ, IsConnected (E γ)) ∧
        (∀ γ, Topology.IsOpenEmbedding (fun x : E γ ↦ x.1 ∘ ι γ)) ∧
        (∀ γ, HasBoundedDescriptionComplexity s_W Δ_W ((fun x ↦ x ∘ ι γ) '' E γ)) ∧
        (∀ γ (h : MvPolynomial (Fin d) ℝ), h.totalDegree ≤ Δ_0 →
          HasBoundedDescriptionComplexity s_Z Δ_Z
            ((fun x ↦ x ∘ ι γ) '' (E γ ∩ polyZeroSet h))) :=
    fun α ↦ hCAD U hU_comp (g α) (hg α).1 (hg α).2.1
  choose r_of hr_le E_of e_of he_lt ι_of hE_sub hE_cov hE_conn hE_emb hW_comp hZ_comp
    using hCAD_all
  have hγ_ex : ∀ (α : Fin t) (i : A α), ∃ γ : Fin (r_of α), P i.1 ∈ E_of α γ := by
    intro α i
    exact hE_cov α (P i.1) ⟨hQU i.1 (hA_sub α i.2), (hg α).2.2 i.1 i.2⟩
  choose γ_of hγ_mem using hγ_ex
  let Idx := Σ α : Fin t, Fin (r_of α)
  let B (p : Idx) : Finset (Fin m) :=
    (A p.1).attach.filter (fun i ↦ γ_of p.1 i = p.2) |>.image Subtype.val
  have hB_sub_A : ∀ p : Idx, B p ⊆ A p.1 := fun p i hi ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact j.2
  have hB_mem_E : ∀ (p : Idx) (i : Fin m), i ∈ B p → P i ∈ E_of p.1 p.2 := fun p i hi ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [← (Finset.mem_filter.mp hj).2]; exact hγ_mem p.1 j
  have hB_disj : ∀ p₁ p₂ : Idx, p₁ ≠ p₂ → Disjoint (B p₁) (B p₂) := by
    intro p₁ p₂ hne
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    by_cases hα : p₁.1 = p₂.1
    · rcases p₁ with ⟨α, γ₁⟩; rcases p₂ with ⟨α', γ₂⟩; dsimp only at hα; subst hα
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hi1
      obtain ⟨j₂, hj₂, hj12⟩ := Finset.mem_image.mp hi2
      have heq : j₁ = j₂ := Subtype.ext hj12.symm
      subst heq
      have hγ : γ₁ = γ₂ := (Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2
      exact hne (by subst hγ; rfl)
    · exact Finset.disjoint_left.mp (hA_disj p₁.1 p₂.1 hα) (hB_sub_A p₁ hi1) (hB_sub_A p₂ hi2)
  have hB_union : Finset.univ.biUnion B = Qstar := by
    ext i
    simp only [Qstar, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨α, γ⟩, hi⟩; exact ⟨α, hB_sub_A ⟨α, γ⟩ hi⟩
    · rintro ⟨α, hi⟩
      refine ⟨⟨α, γ_of α ⟨i, hi⟩⟩, Finset.mem_image.mpr ⟨⟨i, hi⟩, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩
  have hpiece : ∀ p : Idx,
      ∃ (q_p : ℕ) (part_p : B p → Fin q_p) (cells_p : Fin q_p → Set (Fin d → ℝ)),
        (q_p : ℝ) ≤ C_q_sub * (((B p).card : ℝ) / (M : ℝ) + 1) ∧
        (∀ c : Fin q_p, ({i : B p | part_p i = c}).ncard ≤ M) ∧
        (∀ c : Fin q_p, IsConnected (cells_p c)) ∧
        (∀ c : Fin q_p, cells_p c ⊆ U) ∧
        (∀ i : B p, P i.1 ∈ cells_p (part_p i)) ∧
        (∀ h : MvPolynomial (Fin d) ℝ, h.totalDegree ≤ Δ_0 →
          (({c : Fin q_p | Crosses (polyZeroSet h) (cells_p c)}).ncard : ℝ) ≤
            C_c_sub * (((B p).card : ℝ) / (M : ℝ) + 1) ^
              ((1 : ℝ) - (1 : ℝ) / ((d - 1 : ℕ) : ℝ))) := by
    intro p
    rcases (B p).eq_empty_or_nonempty with hBemp | hBne
    · refine ⟨0, fun i ↦ (hBemp ▸ i.2 |> Finset.notMem_empty i.1).elim, Fin.elim0, ?_,
        fun c ↦ Fin.elim0 c, fun c ↦ Fin.elim0 c, fun c ↦ Fin.elim0 c,
        fun i ↦ (hBemp ▸ i.2 |> Finset.notMem_empty i.1).elim, fun h _ ↦ ?_⟩
      · simp only [Nat.cast_zero]; positivity
      · have hemp : {c : Fin 0 | Crosses (polyZeroSet h) (Fin.elim0 c)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun c _ ↦ Fin.elim0 c
        rw [hemp, Set.ncard_empty, Nat.cast_zero]; positivity
    rcases Nat.eq_zero_or_pos (e_of p.1 p.2) with he0 | he_pos
    · have hsubsing : (E_of p.1 p.2).Subsingleton := by
        intro x hx y hy
        have hEq : (⟨x, hx⟩ : E_of p.1 p.2) = ⟨y, hy⟩ := by
          apply (hE_emb p.1 p.2).injective
          ext j; rw [he0] at j; exact Fin.elim0 j
        exact congrArg Subtype.val hEq
      let q_p : ℕ := (B p).card / M + 1
      let eB : Fin (B p).card ≃ B p := (B p).equivFin.symm
      let part_p : B p → Fin q_p := fun i ↦
        ⟨(eB.symm i).1 / M, Nat.lt_succ_of_le (Nat.div_le_div_right (eB.symm i).2.le)⟩
      refine ⟨q_p, part_p, fun _ ↦ E_of p.1 p.2, ?_, ?_, fun _ ↦ hE_conn p.1 p.2,
        fun _ ↦ (hE_sub p.1 p.2).trans Set.inter_subset_left, fun i ↦ hB_mem_E p i.1 i.2,
        fun h _ ↦ ?_⟩
      · have hdiv : (((B p).card / M : ℕ) : ℝ) ≤ ((B p).card : ℝ) / (M : ℝ) := by
          rw [le_div_iff₀ hM_posR]; exact_mod_cast Nat.div_mul_le_self (B p).card M
        have h1 : (q_p : ℝ) ≤ ((B p).card : ℝ) / (M : ℝ) + 1 := by
          dsimp only [q_p]; push_cast; linarith
        exact h1.trans (le_mul_of_one_le_left (by positivity) hCq_sub)
      · intro c
        let Sc : Finset (B p) := Finset.univ.filter fun i : B p ↦ part_p i = c
        have hnc : ({i : B p | part_p i = c}).ncard = Sc.card := by
          have : {i : B p | part_p i = c} = (Sc : Set (B p)) := by ext i; simp [Sc]
          rw [this, Set.ncard_coe_finset]
        rw [hnc]
        have hinj : Set.InjOn (fun i : B p ↦ (eB.symm i).1 - c.1 * M) Sc := by
          intro i₁ hi₁ i₂ hi₂ hsub
          dsimp only at hsub
          have h1 : (eB.symm i₁).1 / M = c.1 := congrArg Fin.val (Finset.mem_filter.mp hi₁).2
          have h2 : (eB.symm i₂).1 / M = c.1 := congrArg Fin.val (Finset.mem_filter.mp hi₂).2
          have hge1 : c.1 * M ≤ (eB.symm i₁).1 := h1 ▸ Nat.div_mul_le_self _ M
          have hge2 : c.1 * M ≤ (eB.symm i₂).1 := h2 ▸ Nat.div_mul_le_self _ M
          exact eB.symm.injective (Fin.ext (by omega))
        have hsub_rng : (Sc.image fun i : B p ↦ (eB.symm i).1 - c.1 * M) ⊆ Finset.range M := by
          intro t ht
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
          rw [Finset.mem_range]
          have h1 : (eB.symm i).1 / M = c.1 := congrArg Fin.val (Finset.mem_filter.mp hi).2
          have hlt : (eB.symm i).1 < (c.1 + 1) * M := by
            have := Nat.div_add_mod (eB.symm i).1 M
            have := Nat.mod_lt (eB.symm i).1 (by omega : 0 < M)
            nlinarith
          have : (c.1 + 1) * M = c.1 * M + M := by ring
          omega
        calc Sc.card = (Sc.image fun i : B p ↦ (eB.symm i).1 - c.1 * M).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range M).card := Finset.card_le_card hsub_rng
          _ = M := Finset.card_range M
      · have hemp : {c : Fin q_p | Crosses (polyZeroSet h) (E_of p.1 p.2)} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun c ⟨⟨a, haE, haZ⟩, ⟨b, hbE, hbZ⟩⟩ ↦ ?_
          exact hbZ (hsubsing haE hbE ▸ haZ)
        rw [hemp, Set.ncard_empty, Nat.cast_zero]; positivity
    · let e := e_of p.1 p.2
      let ι := ι_of p.1 p.2
      let φ : E_of p.1 p.2 → (Fin e → ℝ) := fun x ↦ x.1 ∘ ι
      have hφ : Topology.IsOpenEmbedding φ := hE_emb p.1 p.2
      let W : Set (Fin e → ℝ) := (fun x ↦ x ∘ ι) '' E_of p.1 p.2
      have hW_eq_rng : W = Set.range φ := by ext y; simp [W, φ]
      have hW_open : IsOpen W := hW_eq_rng ▸ hφ.isOpen_range
      have hW_conn : IsConnected W :=
        (hE_conn p.1 p.2).image _ (continuous_pi fun j ↦ continuous_apply (ι j)).continuousOn
      obtain ⟨q_p, part_p, cells_W, hqp_le, hfib_p, hconn_W, hsub_W, hmem_W, hcross_W⟩ :=
        hIH e he_pos (he_lt p.1 p.2) W hW_open hW_conn (hW_comp p.1 p.2)
          (fun i ↦ P i ∘ ι) (B p) (fun i hi ↦ ⟨P i, hB_mem_E p i hi, rfl⟩) hM
      let cells_p (c : Fin q_p) : Set (Fin d → ℝ) := Subtype.val '' (φ ⁻¹' cells_W c)
      have hκp_le : max 1 (((B p).card : ℝ) / (M : ℝ)) ≤ ((B p).card : ℝ) / (M : ℝ) + 1 :=
        max_le (by linarith [div_nonneg (Nat.cast_nonneg (B p).card) hM_posR.le]) (by linarith)
      refine ⟨q_p, part_p, cells_p,
        hqp_le.trans (mul_le_mul_of_nonneg_left hκp_le (by linarith)),
        hfib_p,
        fun c ↦ isConnected_pullback_openEmbedding hφ (hW_eq_rng ▸ hsub_W c) (hconn_W c),
        fun c _ hx ↦ by
          obtain ⟨x, _, rfl⟩ := hx
          exact (hE_sub p.1 p.2 x.2).1,
        fun i ↦ ⟨⟨P i.1, hB_mem_E p i.1 i.2⟩, hmem_W i, rfl⟩,
        fun h hh_deg ↦ ?_⟩
      let Z_h : Set (Fin e → ℝ) := (fun x ↦ x ∘ ι) '' (E_of p.1 p.2 ∩ polyZeroSet h)
      have hcross_sub : {c : Fin q_p | Crosses (polyZeroSet h) (cells_p c)} ⊆
          {c : Fin q_p | Crosses Z_h (cells_W c)} := by
        intro c hc
        rcases hc with ⟨⟨a, ⟨xa, hxaW, hxa_eq⟩, haZ⟩, ⟨b, ⟨xb, hxbW, hxb_eq⟩, hbZ⟩⟩
        subst hxa_eq hxb_eq
        refine ⟨⟨φ xa, hxaW, xa.1, ⟨xa.2, haZ⟩, rfl⟩, ⟨φ xb, hxbW, ?_⟩⟩
        rintro ⟨y, ⟨hyE, hyZ⟩, hyEq⟩
        have hxy : (⟨y, hyE⟩ : E_of p.1 p.2) = xb := hφ.injective hyEq
        exact hbZ ((congrArg Subtype.val hxy) ▸ hyZ)
      have hnc_le : (({c : Fin q_p | Crosses (polyZeroSet h) (cells_p c)}).ncard : ℝ) ≤
          (({c : Fin q_p | Crosses Z_h (cells_W c)}).ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard hcross_sub (Set.toFinite _))
      have hexp_le : (1 : ℝ) - (1 : ℝ) / (e : ℝ) ≤ (1 : ℝ) - (1 : ℝ) / ((d - 1 : ℕ) : ℝ) := by
        have he_le : (e : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
          have : e ≤ d - 1 := Nat.le_sub_one_of_lt (he_lt p.1 p.2)
          exact_mod_cast this
        have hdiv : (1 : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (e : ℝ) :=
          one_div_le_one_div_of_le (by exact_mod_cast he_pos) he_le
        linarith
      have hκp_ge1 : (1 : ℝ) ≤ max 1 (((B p).card : ℝ) / (M : ℝ)) := le_max_left _ _
      have hrpow_le : (max 1 (((B p).card : ℝ) / (M : ℝ))) ^ ((1 : ℝ) - (1 : ℝ) / (e : ℝ)) ≤
          (((B p).card : ℝ) / (M : ℝ) + 1) ^ ((1 : ℝ) - (1 : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
        calc (max 1 (((B p).card : ℝ) / (M : ℝ))) ^ ((1 : ℝ) - (1 : ℝ) / (e : ℝ))
            ≤ (max 1 (((B p).card : ℝ) / (M : ℝ))) ^ ((1 : ℝ) - (1 : ℝ) / ((d - 1 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hκp_ge1 hexp_le
          _ ≤ (((B p).card : ℝ) / (M : ℝ) + 1) ^ ((1 : ℝ) - (1 : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
              refine Real.rpow_le_rpow (by linarith) hκp_le ?_
              have hd1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d - 1 by omega)
              have : (1 : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hd1
              linarith
      exact hnc_le.trans ((hcross_W Z_h (hZ_comp p.1 p.2 h hh_deg)).trans
        (mul_le_mul_of_nonneg_left hrpow_le (by linarith)))
  choose q_of part_of cells_of hq_of hfib_of hconn_of hsub_of hmem_of hcross_of using hpiece
  let CellIdx := Σ p : Idx, Fin (q_of p)
  let q_tot : ℕ := Fintype.card CellIdx
  let eCell : CellIdx ≃ Fin q_tot := Fintype.equivFin CellIdx
  have hQstar_ex : ∀ i : Qstar, ∃ p : Idx, i.1 ∈ B p := fun i ↦ by
    have hi : i.1 ∈ Finset.univ.biUnion B := hB_union.symm ▸ i.2
    obtain ⟨p, _, hip⟩ := Finset.mem_biUnion.mp hi
    exact ⟨p, hip⟩
  choose p_of hp_mem using hQstar_ex
  let partOf : Qstar → Fin q_tot := fun i ↦ eCell ⟨p_of i, part_of (p_of i) ⟨i.1, hp_mem i⟩⟩
  let cells : Fin q_tot → Set (Fin d → ℝ) := fun c ↦ cells_of (eCell.symm c).1 (eCell.symm c).2
  have hIdx_card : (Fintype.card Idx : ℝ) ≤ (M_cells : ℝ) * (2 * κ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hnat : Fintype.card Idx ≤ t * M_cells := by
      rw [Fintype.card_sigma]
      calc ∑ α : Fin t, Fintype.card (Fin (r_of α))
          = ∑ α : Fin t, r_of α := by simp
        _ ≤ ∑ _α : Fin t, M_cells := Finset.sum_le_sum fun α _ ↦ hr_le α
        _ = t * M_cells := by simp
    have hnatR : (Fintype.card Idx : ℝ) ≤ (t : ℝ) * (M_cells : ℝ) := by exact_mod_cast hnat
    have ht_2κ : (t : ℝ) ≤ (2 * κ) ^ ((1 : ℝ) / (d : ℝ)) :=
      ht_le.trans (Real.rpow_le_rpow (by positivity) hk'_le_2κ (by positivity))
    calc (Fintype.card Idx : ℝ) ≤ (t : ℝ) * (M_cells : ℝ) := hnatR
      _ ≤ (2 * κ) ^ ((1 : ℝ) / (d : ℝ)) * (M_cells : ℝ) :=
          mul_le_mul_of_nonneg_right ht_2κ (Nat.cast_nonneg _)
      _ = (M_cells : ℝ) * (2 * κ) ^ ((1 : ℝ) / (d : ℝ)) := mul_comm _ _
  have hIdx_le_κ : (Fintype.card Idx : ℝ) ≤ 2 * (M_cells : ℝ) * κ := by
    have hpow : (2 * κ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 2 * κ := by
      calc (2 * κ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (2 * κ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith)
              ((div_le_one (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (d : ℝ))).mpr
                (by exact_mod_cast (show 1 ≤ d by omega)))
        _ = 2 * κ := Real.rpow_one _
    calc (Fintype.card Idx : ℝ) ≤ (M_cells : ℝ) * (2 * κ) ^ ((1 : ℝ) / (d : ℝ)) := hIdx_card
      _ ≤ (M_cells : ℝ) * (2 * κ) := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = 2 * (M_cells : ℝ) * κ := by ring
  have hsum_B : ∑ p : Idx, (B p).card ≤ Q.card := by
    have hdisj_set : Set.PairwiseDisjoint ((Finset.univ : Finset Idx) : Set Idx) B :=
      fun p₁ _ p₂ _ hne ↦ hB_disj p₁ p₂ hne
    rw [← Finset.card_biUnion hdisj_set, hB_union]
    refine Finset.card_le_card fun i hi ↦ ?_
    obtain ⟨α, _, hiα⟩ := Finset.mem_biUnion.mp hi
    exact hA_sub α hiα
  have hsum_a : ∑ p : Idx, (((B p).card : ℝ) / (M : ℝ) + 1) ≤ (1 + 2 * (M_cells : ℝ)) * κ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    have h1 : (∑ p : Idx, ((B p).card : ℝ)) / (M : ℝ) ≤ κ := by
      rw [hκ_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hsum_B) hM_posR.le
    linarith
  have hq_tot_le : (q_tot : ℝ) ≤ (C_q_sub * (1 + 2 * (M_cells : ℝ))) * κ := by
    have hcard : q_tot = ∑ p : Idx, q_of p := by simp [q_tot, CellIdx, Fintype.card_sigma]
    rw [hcard, Nat.cast_sum]
    calc ∑ p : Idx, (q_of p : ℝ)
        ≤ ∑ p : Idx, C_q_sub * (((B p).card : ℝ) / (M : ℝ) + 1) :=
          Finset.sum_le_sum fun p _ ↦ hq_of p
      _ = C_q_sub * ∑ p : Idx, (((B p).card : ℝ) / (M : ℝ) + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_q_sub * ((1 + 2 * (M_cells : ℝ)) * κ) := mul_le_mul_of_nonneg_left hsum_a (by linarith)
      _ = (C_q_sub * (1 + 2 * (M_cells : ℝ))) * κ := by ring
  refine ⟨q_tot, partOf, cells, hq_tot_le, ?_,
    fun c ↦ hconn_of (eCell.symm c).1 (eCell.symm c).2,
    fun c ↦ hsub_of (eCell.symm c).1 (eCell.symm c).2,
    fun i ↦ by
      have hcell_eq : ∀ z : CellIdx, cells (eCell z) = cells_of z.1 z.2 := fun z ↦ by
        dsimp only [cells]; rw [eCell.symm_apply_apply]
      dsimp only [partOf]
      rw [hcell_eq]
      exact hmem_of (p_of i) ⟨i.1, hp_mem i⟩,
    fun h hh_deg ↦ ?_⟩
  · intro c
    let p₀ := (eCell.symm c).1
    let c₀ := (eCell.symm c).2
    have hsub_fib : {i : Qstar | partOf i = c} ⊆
        (fun j : B p₀ ↦ ⟨j.1, hB_union ▸ Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_univ _, j.2⟩⟩) ''
          {j : B p₀ | part_of p₀ j = c₀} := by
      intro i hi
      have heq : (⟨p_of i, part_of (p_of i) ⟨i.1, hp_mem i⟩⟩ : CellIdx) = ⟨p₀, c₀⟩ := by
        have h1 : partOf i = eCell ⟨p₀, c₀⟩ := by simpa [p₀, c₀] using hi
        exact eCell.injective h1
      have hp_eq : p_of i = p₀ := congrArg Sigma.fst heq
      have hj_mem : i.1 ∈ B p₀ := hp_eq ▸ hp_mem i
      have hmem_fib : ∀ (p₁ : Idx) (h1 : i.1 ∈ B p₁) (c₁ : Fin (q_of p₁)),
          (⟨p₁, c₁⟩ : CellIdx) = ⟨p₀, c₀⟩ → part_of p₁ ⟨i.1, h1⟩ = c₁ →
          part_of p₀ ⟨i.1, hj_mem⟩ = c₀ := by
        rintro p₁ h1 c₁ hEq hpc
        cases hEq
        exact hpc
      exact ⟨⟨i.1, hj_mem⟩,
        hmem_fib (p_of i) (hp_mem i) (part_of (p_of i) ⟨i.1, hp_mem i⟩) heq rfl, Subtype.ext rfl⟩
    exact ((Set.ncard_le_ncard hsub_fib (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite _))).trans (hfib_of p₀ c₀)
  · let Xc : Finset (Fin q_tot) := Finset.univ.filter fun c ↦ Crosses (polyZeroSet h) (cells c)
    have hnc : ({c : Fin q_tot | Crosses (polyZeroSet h) (cells c)}).ncard = Xc.card := by
      have : {c : Fin q_tot | Crosses (polyZeroSet h) (cells c)} = (Xc : Set (Fin q_tot)) := by
        ext c; simp [Xc]
      rw [this, Set.ncard_coe_finset]
    rw [hnc]
    have hsum_cross : (Xc.card : ℝ) ≤ ∑ p : Idx,
        (({c : Fin (q_of p) | Crosses (polyZeroSet h) (cells_of p c)}).ncard : ℝ) := by
      have hbi : Xc ⊆ (Finset.univ : Finset Idx).biUnion fun p ↦
          (Finset.univ.filter fun c : Fin (q_of p) ↦ Crosses (polyZeroSet h) (cells_of p c)).image
            (fun c ↦ eCell ⟨p, c⟩) := by
        intro c hc
        refine Finset.mem_biUnion.mpr ⟨(eCell.symm c).1, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨(eCell.symm c).2, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩, by simp⟩⟩
      have hnat : Xc.card ≤ ∑ p : Idx,
          (Finset.univ.filter fun c : Fin (q_of p) ↦
            Crosses (polyZeroSet h) (cells_of p c)).card := by
        calc Xc.card ≤ ∑ p : Idx, ((Finset.univ.filter fun c : Fin (q_of p) ↦
                Crosses (polyZeroSet h) (cells_of p c)).image (fun c ↦ eCell ⟨p, c⟩)).card :=
              (Finset.card_le_card hbi).trans Finset.card_biUnion_le
          _ ≤ ∑ p : Idx, (Finset.univ.filter fun c : Fin (q_of p) ↦
                Crosses (polyZeroSet h) (cells_of p c)).card :=
              Finset.sum_le_sum fun p _ ↦ Finset.card_image_le
      have hcast : (Xc.card : ℝ) ≤ ∑ p : Idx,
          ((Finset.univ.filter fun c : Fin (q_of p) ↦
            Crosses (polyZeroSet h) (cells_of p c)).card : ℝ) := by exact_mod_cast hnat
      refine hcast.trans (le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_))
      have : {c : Fin (q_of p) | Crosses (polyZeroSet h) (cells_of p c)} =
          ((Finset.univ.filter fun c : Fin (q_of p) ↦
            Crosses (polyZeroSet h) (cells_of p c)) : Set (Fin (q_of p))) := by ext c; simp
      rw [this, Set.ncard_coe_finset]
    let θ : ℝ := (1 : ℝ) - (1 : ℝ) / ((d - 1 : ℕ) : ℝ)
    have hθ_nn : 0 ≤ θ := by
      have hd1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d - 1 by omega)
      have : (1 : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (by omega))).mpr hd1
      dsimp only [θ]; linarith
    have hθ_le1 : θ ≤ 1 := by
      dsimp only [θ]; linarith [show (0 : ℝ) ≤ 1 / ((d - 1 : ℕ) : ℝ) by positivity]
    have hHolder := holder_sum_rpow_le (Finset.univ : Finset Idx)
      (fun p ↦ ((B p).card : ℝ) / (M : ℝ) + 1) (fun _ _ ↦ by positivity) hθ_nn hθ_le1
    rw [Finset.card_univ, show 1 - θ = (1 : ℝ) / ((d - 1 : ℕ) : ℝ) by dsimp only [θ]; ring]
      at hHolder
    have hstep1 : (Xc.card : ℝ) ≤
        C_c_sub * ((Fintype.card Idx : ℝ) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) *
          (∑ p : Idx, (((B p).card : ℝ) / (M : ℝ) + 1)) ^ θ) := by
      calc (Xc.card : ℝ)
          ≤ ∑ p : Idx, (({c : Fin (q_of p) | Crosses (polyZeroSet h) (cells_of p c)}).ncard : ℝ) :=
            hsum_cross
        _ ≤ ∑ p : Idx, C_c_sub * (((B p).card : ℝ) / (M : ℝ) + 1) ^ θ :=
            Finset.sum_le_sum fun p _ ↦ hcross_of p h hh_deg
        _ = C_c_sub * ∑ p : Idx, (((B p).card : ℝ) / (M : ℝ) + 1) ^ θ := (Finset.mul_sum _ _ _).symm
        _ ≤ C_c_sub * ((Fintype.card Idx : ℝ) ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) *
              (∑ p : Idx, (((B p).card : ℝ) / (M : ℝ) + 1)) ^ θ) :=
            mul_le_mul_of_nonneg_left hHolder (by linarith)
    exact hstep1.trans (holder_caseI_algebra hd2 hCc_sub hκ_ge1 (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) hIdx_card hsum_a)

end CaseI

end

end Papers.arxiv_2504_05861
