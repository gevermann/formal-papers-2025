module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dahoon Lee, Chenglin Fan, Euiwoong Lee,
   "1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP",
   arXiv:2507.15417, https://arxiv.org/abs/2507.15417. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15417.ClusterLP
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PMF Expectation, Clustering Combinators, and Algorithm 1 (Cluster-Based Rounding)

This module formalizes finite-support real expectation for `PMF`, unconditional clustering
combinators (`overrideCluster`, `mergeDisjoint`), and Algorithm 1 (`alg:alg1`, Cluster-Based
Rounding, `main.tex:275-299`) of Dahoon Lee, Chenglin Fan, and Euiwoong Lee,
*1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP*
(`arXiv:2507.15417`):

- `pmfExpect`, `bernoulliPMF`, and derandomization (`exists_mem_support_le_pmfExpect`).
- `ChromaticClustering.overrideCluster` and `ChromaticClustering.mergeDisjoint`.
- `clusterBasedRounding` (`alg:alg1`): exact per-edge violation probabilities
  (`clusterBasedRounding_prob_viol_pos`, `clusterBasedRounding_prob_viol_neg`) and the
  `2`-approximation bound (`clusterBasedRounding_expect_obj_le`, Theorem at `main.tex:292-299`).
-/

public section

namespace Papers.arxiv_2507_15417

open scoped ENNReal NNReal

/-! ### Finite-support PMF expectation and Bernoulli coin -/

/-- `CCCLabel L` is finite whenever `L` is finite. -/
instance CCCLabel.instFinite {L : Type*} [Finite L] : Finite (CCCLabel L) := by
  refine Finite.of_injective (fun x : CCCLabel L ↦
    match x with
    | .diag => (none : Option (Option L))
    | .neg => some none
    | .color c => some (some c)) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

/-- `ChromaticClustering V L` is finite whenever `V` and `L` are finite. -/
instance ChromaticClustering.instFinite {V L : Type*} [Finite V] [Finite L] :
    Finite (ChromaticClustering V L) :=
  Finite.of_injective ChromaticClustering.val fun _ _ h ↦ ChromaticClustering.ext h

/-- Expectation of a real-valued function under a `PMF`. -/
noncomputable def pmfExpect {α : Type*} (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑' a, (μ a).toReal * f a

/-- For finite types, `pmfExpect` equals a finite sum. -/
theorem pmfExpect_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    pmfExpect μ f = ∑ a : α, (μ a).toReal * f a :=
  tsum_fintype _

/-- Expectation under a point mass `PMF.pure`. -/
theorem pmfExpect_pure {α : Type*} (a : α) (f : α → ℝ) :
    pmfExpect (PMF.pure a) f = f a := by
  classical
  unfold pmfExpect
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

/-- Expectation of a constant under any `PMF` on a finite type. -/
theorem pmfExpect_const {α : Type*} [Finite α] (μ : PMF α) (c : ℝ) :
    pmfExpect μ (fun _ ↦ c) = c := by
  cases nonempty_fintype α
  rw [pmfExpect_eq_sum, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Linearity of `pmfExpect` under addition (finite types). -/
theorem pmfExpect_add {α : Type*} [Finite α] (μ : PMF α) (f g : α → ℝ) :
    pmfExpect μ (fun a ↦ f a + g a) = pmfExpect μ f + pmfExpect μ g := by
  cases nonempty_fintype α
  simp only [pmfExpect_eq_sum, mul_add, Finset.sum_add_distrib]

/-- Linearity of `pmfExpect` under scalar multiplication. -/
theorem pmfExpect_const_mul {α : Type*} [Finite α] (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect μ (fun a ↦ c * f a) = c * pmfExpect μ f := by
  cases nonempty_fintype α
  simp only [pmfExpect_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Linearity of `pmfExpect` over finite sums. -/
theorem pmfExpect_finset_sum {α ι : Type*} [Finite α] (μ : PMF α) (s : Finset ι)
    (f : ι → α → ℝ) :
    pmfExpect μ (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, pmfExpect μ (f i) := by
  cases nonempty_fintype α
  simp only [pmfExpect_eq_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- Expectation under `PMF.map` (finite types). -/
theorem pmfExpect_map {α β : Type*} [Finite α] [Finite β] (μ : PMF α) (g : α → β) (f : β → ℝ) :
    pmfExpect (μ.map g) f = pmfExpect μ (fun a ↦ f (g a)) := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [pmfExpect_eq_sum, pmfExpect_eq_sum]
  exact Cslib.Probability.PMF.sum_map_mul μ g f

/-- Expectation under `PMF.bind` (finite types). -/
theorem pmfExpect_bind {α β : Type*} [Finite α] [Finite β] (μ : PMF α) (k : α → PMF β)
    (f : β → ℝ) :
    pmfExpect (μ.bind k) f = pmfExpect μ (fun a ↦ pmfExpect (k a) f) := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  simp only [pmfExpect_eq_sum]
  exact Cslib.Probability.PMF.sum_bind_mul μ k f

/-- Monotonicity of `pmfExpect` on `μ.support`. -/
theorem pmfExpect_le_of_forall {α : Type*} [Finite α] (μ : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ μ.support, f a ≤ g a) :
    pmfExpect μ f ≤ pmfExpect μ g := by
  cases nonempty_fintype α
  simp only [pmfExpect_eq_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : a ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
  · have hz : μ a = 0 := (PMF.apply_eq_zero_iff μ a).2 ha
    simp [hz]

/-- Congruence of `pmfExpect` on `μ.support`. -/
theorem pmfExpect_congr_on_support {α : Type*} [Finite α] (μ : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ μ.support, f a = g a) :
    pmfExpect μ f = pmfExpect μ g :=
  le_antisymm (pmfExpect_le_of_forall μ fun a ha ↦ (h a ha).le)
    (pmfExpect_le_of_forall μ fun a ha ↦ (h a ha).ge)

/-- Deterministic derandomization: every `PMF` on a finite type attains at most its expectation
at some point in its support. -/
theorem exists_mem_support_le_pmfExpect {α : Type*} [Finite α] (μ : PMF α) (f : α → ℝ) :
    ∃ a ∈ μ.support, f a ≤ pmfExpect μ f := by
  cases nonempty_fintype α
  by_contra hnot
  push Not at hnot
  rcases μ.support_nonempty with ⟨a₀, ha₀⟩
  set M := pmfExpect μ f
  have hlt : pmfExpect μ (fun _ ↦ M) < pmfExpect μ f := by
    simp only [pmfExpect_eq_sum]
    refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
    · by_cases ha : a ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hnot a ha).le ENNReal.toReal_nonneg
      · have hz : μ a = 0 := (PMF.apply_eq_zero_iff μ a).2 ha
        simp [hz]
    · have hpos : 0 < (μ a₀).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff μ a₀).1 ha₀) (PMF.apply_lt_top μ a₀).ne
      exact mul_lt_mul_of_pos_left (hnot a₀ ha₀) hpos
  rw [pmfExpect_const] at hlt
  exact lt_irrefl _ hlt

/-- Bernoulli `PMF Bool` taking `true` with probability `p ∈ [0, 1]` and `false` with `1 - p`. -/
noncomputable def bernoulliPMF (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add h0 (by linarith)]
    simp)

/-- `true` probability of `bernoulliPMF p` is `p`. -/
theorem bernoulliPMF_true_toReal (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulliPMF p h0 h1 true).toReal = p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal h0]

/-- `false` probability of `bernoulliPMF p` is `1 - p`. -/
theorem bernoulliPMF_false_toReal (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulliPMF p h0 h1 false).toReal = 1 - p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal (show 0 ≤ 1 - p by linarith)]

/-- Expected CCC objective equals half the sum of expected ordered-pair disagreements. -/
theorem pmfExpect_obj_eq_half_sum {V L : Type*} [Fintype V] [Finite L] [DecidableEq L]
    (φ : CCCInstance V L) (μ : PMF (ChromaticClustering V L)) :
    pmfExpect μ (fun Φ ↦ (obj φ Φ : ℝ)) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        pmfExpect μ (fun Φ ↦ if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) := by
  have h1 : ∀ Φ : ChromaticClustering V L, (obj φ Φ : ℝ) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0 := by
    intro Φ
    have h2 := two_mul_obj_eq_sum_ite φ Φ
    linarith
  simp_rw [h1]
  rw [pmfExpect_const_mul, pmfExpect_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [pmfExpect_finset_sum]

/-! ### Unconditional clustering combinators -/

namespace ChromaticClustering

/-- Override a subset `C : Finset V` to become a standalone cluster of color `c` inside `Φ`,
detaching `C` from `V \ C` and keeping `Φ` unchanged on `(V \ C) × (V \ C)`. -/
def overrideCluster {V L : Type*} [DecidableEq V]
    (C : Finset V) (c : L) (Φ : ChromaticClustering V L) : ChromaticClustering V L where
  val u v :=
    if u = v then CCCLabel.diag
    else if u ∈ C ∧ v ∈ C then CCCLabel.color c
    else if u ∉ C ∧ v ∉ C then Φ.val u v
    else CCCLabel.neg
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;>
        simp [huv, Ne.symm huv, hu, hv, Φ.symm u v]
  eq_diag_iff u v := by
    by_cases huv : u = v
    · simp [huv]
    · by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;>
        simp [huv, hu, hv, Φ.val_ne_diag huv]
  color_trans u v d h w hwu hwv := by
    have huv : u ≠ v := by intro heq; subst heq; simp at h
    by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
    · simp only [huv, hu, hv, and_self, ↓reduceIte, CCCLabel.color.injEq] at h
      subst h
      by_cases hw : w ∈ C <;> simp [Ne.symm hwu, Ne.symm hwv, hu, hv, hw]
    · simp [huv, hu, hv] at h
    · simp [huv, hu, hv] at h
    · simp only [huv, hu, hv, and_self, not_false_eq_true, ↓reduceIte] at h
      by_cases hw : w ∈ C
      · simp [Ne.symm hwu, Ne.symm hwv, hu, hv, hw]
      · simp only [Ne.symm hwu, Ne.symm hwv, hu, hv, hw, and_self, not_false_eq_true, ↓reduceIte]
        exact Φ.color_trans u v d h w hwu hwv

/-- `overrideCluster` assigns `color c` to distinct pairs inside `C`. -/
theorem overrideCluster_val_mem {V L : Type*} [DecidableEq V]
    (C : Finset V) (c : L) (Φ : ChromaticClustering V L)
    {u v : V} (huv : u ≠ v) (hu : u ∈ C) (hv : v ∈ C) :
    (overrideCluster C c Φ).val u v = CCCLabel.color c := by
  simp [overrideCluster, huv, hu, hv]

/-- `overrideCluster` preserves `Φ` on pairs disjoint from `C`. -/
theorem overrideCluster_val_not_mem {V L : Type*} [DecidableEq V]
    (C : Finset V) (c : L) (Φ : ChromaticClustering V L)
    {u v : V} (hu : u ∉ C) (hv : v ∉ C) :
    (overrideCluster C c Φ).val u v = Φ.val u v := by
  by_cases huv : u = v
  · subst huv; simp
  · simp [overrideCluster, huv, hu, hv]

/-- `overrideCluster` assigns `neg` to pairs straddling `C` and `V \ C`. -/
theorem overrideCluster_val_cross {V L : Type*} [DecidableEq V]
    (C : Finset V) (c : L) (Φ : ChromaticClustering V L)
    {u v : V} (hcross : (u ∈ C ∧ v ∉ C) ∨ (u ∉ C ∧ v ∈ C)) :
    (overrideCluster C c Φ).val u v = CCCLabel.neg := by
  have huv : u ≠ v := by
    rintro rfl
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h1 h2
  rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [overrideCluster, huv, h1, h2]

/-- Merge color-wise clusterings supported on pairwise-disjoint vertex classes `cls c`. -/
noncomputable def mergeDisjoint {V L : Type*} [DecidableEq V]
    (cls : L → Finset V) (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (cls c₁) (cls c₂))
    (Φs : L → ChromaticClustering V L) : ChromaticClustering V L where
  val u v := by
    classical
    exact if u = v then CCCLabel.diag
      else if h : ∃ c : L, u ∈ cls c ∧ v ∈ cls c then (Φs h.choose).val u v
      else CCCLabel.neg
  symm u v := by
    classical
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, Ne.symm huv, ↓reduceIte]
      by_cases h : ∃ c : L, u ∈ cls c ∧ v ∈ cls c
      · have h' : ∃ c : L, v ∈ cls c ∧ u ∈ cls c := by
          rcases h with ⟨c, hu, hv⟩; exact ⟨c, hv, hu⟩
        rw [dite_eq_left h, dite_eq_left h']
        have heq : h.choose = h'.choose := by
          by_contra hne
          exact Finset.disjoint_left.1 (hdisj hne) h.choose_spec.1 h'.choose_spec.2
        rw [heq, (Φs h'.choose).symm]
      · have h' : ¬ ∃ c : L, v ∈ cls c ∧ u ∈ cls c := by
          rintro ⟨c, hv, hu⟩; exact h ⟨c, hu, hv⟩
        rw [dite_eq_right h, dite_eq_right h']
  eq_diag_iff u v := by
    classical
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      split_ifs with h
      · simp [(Φs h.choose).val_ne_diag huv]
      · simp
  color_trans u v d h w hwu hwv := by
    classical
    have huv : u ≠ v := by intro heq; subst heq; simp at h
    simp only [huv, ↓reduceIte] at h
    split_ifs at h with hcls
    · set c := hcls.choose
      have hc : u ∈ cls c ∧ v ∈ cls c := hcls.choose_spec
      simp only [Ne.symm hwu, Ne.symm hwv, ↓reduceIte]
      by_cases hw : w ∈ cls c
      · have huw : ∃ c' : L, u ∈ cls c' ∧ w ∈ cls c' := ⟨c, hc.1, hw⟩
        have hvw : ∃ c' : L, v ∈ cls c' ∧ w ∈ cls c' := ⟨c, hc.2, hw⟩
        rw [dite_eq_left huw, dite_eq_left hvw]
        have heq1 : huw.choose = c := by
          by_contra hne
          exact Finset.disjoint_left.1 (hdisj hne) huw.choose_spec.1 hc.1
        have heq2 : hvw.choose = c := by
          by_contra hne
          exact Finset.disjoint_left.1 (hdisj hne) hvw.choose_spec.1 hc.2
        rw [heq1, heq2]
        exact (Φs c).color_trans u v d h w hwu hwv
      · have huw : ¬ ∃ c' : L, u ∈ cls c' ∧ w ∈ cls c' := by
          rintro ⟨c', hu', hw'⟩
          have heq : c' = c := by
            by_contra hne
            exact Finset.disjoint_left.1 (hdisj hne) hu' hc.1
          exact hw (heq ▸ hw')
        have hvw : ¬ ∃ c' : L, v ∈ cls c' ∧ w ∈ cls c' := by
          rintro ⟨c', hv', hw'⟩
          have heq : c' = c := by
            by_contra hne
            exact Finset.disjoint_left.1 (hdisj hne) hv' hc.2
          exact hw (heq ▸ hw')
        rw [dite_eq_right huw, dite_eq_right hvw]
        simp

/-- Evaluation of `mergeDisjoint` inside a color class `cls c`. -/
theorem mergeDisjoint_val_mem {V L : Type*} [DecidableEq V]
    (cls : L → Finset V) (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (cls c₁) (cls c₂))
    (Φs : L → ChromaticClustering V L) {c : L} {u v : V} (hu : u ∈ cls c) (hv : v ∈ cls c) :
    (mergeDisjoint cls hdisj Φs).val u v = (Φs c).val u v := by
  classical
  by_cases huv : u = v
  · subst huv; simp
  · have h : ∃ c' : L, u ∈ cls c' ∧ v ∈ cls c' := ⟨c, hu, hv⟩
    change (if u = v then _ else _) = _
    rw [ite_eq_right huv, dite_eq_left h]
    have heq : h.choose = c := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj hne) h.choose_spec.1 hu
    rw [heq]

/-- Evaluation of `mergeDisjoint` on distinct vertices not in any common class `cls c`. -/
theorem mergeDisjoint_val_not_mem {V L : Type*} [DecidableEq V]
    (cls : L → Finset V) (hdisj : Pairwise fun c₁ c₂ ↦ Disjoint (cls c₁) (cls c₂))
    (Φs : L → ChromaticClustering V L) {u v : V} (huv : u ≠ v)
    (hno : ∀ c : L, ¬ (u ∈ cls c ∧ v ∈ cls c)) :
    (mergeDisjoint cls hdisj Φs).val u v = CCCLabel.neg := by
  classical
  have h : ¬ ∃ c : L, u ∈ cls c ∧ v ∈ cls c := by rintro ⟨c, hc⟩; exact hno c hc
  change (if u = v then _ else _) = _
  rw [ite_eq_right huv, dite_eq_right h]

end ChromaticClustering

/-! ### Algorithm 1: Cluster-Based Rounding (`alg:alg1`, `main.tex:275-299`) -/

section ClusterBasedRounding

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]

/-- Total Chromatic Cluster LP mass intersecting `V'`. -/
def hittingMass (z : ClusterLPSol V L) (V' : Finset V) : ℝ :=
  ∑ p : Finset V × L with (V' ∩ p.1).Nonempty, z p.1 p.2

/-- If `V'` is nonempty and `z` is feasible, then `hittingMass z V' ≥ 1 > 0`. -/
theorem one_le_hittingMass {z : ClusterLPSol V L} (hz : z.Feasible)
    {V' : Finset V} (hV' : V'.Nonempty) :
    1 ≤ hittingMass z V' := by
  rcases hV' with ⟨u, hu⟩
  rw [← hz.cover_eq_one u]
  unfold hittingMass
  calc ∑ c : L, ∑ S : Finset V with u ∈ S, z S c
      = ∑ p : Finset V × L with u ∈ p.1, z p.1 p.2 := by
        simp only [Finset.sum_filter]
        rw [Fintype.sum_prod_type_right]
    _ ≤ ∑ p : Finset V × L with (V' ∩ p.1).Nonempty, z p.1 p.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p _ _ ↦ hz.nonneg p.1 p.2)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨u, Finset.mem_inter.2 ⟨hu, hp⟩⟩

/-- Single conditional draw of `(S, c)` proportional to `z S c` among sets intersecting `V'`. -/
noncomputable def sampleHittingCluster (z : ClusterLPSol V L) (hz : z.Feasible)
    (V' : Finset V) (hV' : V'.Nonempty) : PMF (Finset V × L) :=
  PMF.ofFintype
    (fun p ↦ if (V' ∩ p.1).Nonempty then ENNReal.ofReal (z p.1 p.2 / hittingMass z V') else 0)
    (by
      have hWpos : 0 < hittingMass z V' := lt_of_lt_of_le zero_lt_one (one_le_hittingMass hz hV')
      have hsum : ∑ p : Finset V × L,
          (if (V' ∩ p.1).Nonempty then ENNReal.ofReal (z p.1 p.2 / hittingMass z V') else 0) =
          ENNReal.ofReal (∑ p : Finset V × L with (V' ∩ p.1).Nonempty,
            z p.1 p.2 / hittingMass z V') := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ div_nonneg (hz.nonneg p.1 p.2) hWpos.le),
          Finset.sum_filter]
      rw [hsum, ← Finset.sum_div, show (∑ p : Finset V × L with (V' ∩ p.1).Nonempty, z p.1 p.2) =
        hittingMass z V' from rfl, div_self hWpos.ne', ENNReal.ofReal_one])

/-- `toReal` evaluation of `sampleHittingCluster`. -/
theorem sampleHittingCluster_toReal (z : ClusterLPSol V L) (hz : z.Feasible)
    (V' : Finset V) (hV' : V'.Nonempty) (p : Finset V × L) :
    (sampleHittingCluster z hz V' hV' p).toReal =
      if (V' ∩ p.1).Nonempty then z p.1 p.2 / hittingMass z V' else 0 := by
  have hWpos : 0 < hittingMass z V' := lt_of_lt_of_le zero_lt_one (one_le_hittingMass hz hV')
  unfold sampleHittingCluster
  rw [PMF.ofFintype_apply]
  split_ifs
  · exact ENNReal.toReal_ofReal (div_nonneg (hz.nonneg p.1 p.2) hWpos.le)
  · simp

/-- Algorithm 1 (`alg:alg1`, `main.tex:275-289`) restricted to remaining vertex set `V'`:
repeatedly samples `(S, c)` hitting `V'` with probability proportional to `z S c`, forms cluster
`V' ∩ S` of color `c`, and recurses on `V' \ S`. -/
noncomputable def clusterBasedRoundingOn (z : ClusterLPSol V L) (hz : z.Feasible)
    (V' : Finset V) : PMF (ChromaticClustering V L) :=
  if hV' : V'.Nonempty then
    (sampleHittingCluster z hz V' hV').bind fun p ↦
      if hhit : (V' ∩ p.1).Nonempty then
        have hlt : (V' \ p.1).card < V'.card := by
          rcases hhit with ⟨x, hx⟩
          have hxV : x ∈ V' := (Finset.mem_inter.1 hx).1
          have hxS : x ∈ p.1 := (Finset.mem_inter.1 hx).2
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨Finset.sdiff_subset, fun heq ↦ (Finset.mem_sdiff.1 (heq ▸ hxV)).2 hxS⟩)
        (clusterBasedRoundingOn z hz (V' \ p.1)).map
          (ChromaticClustering.overrideCluster (V' ∩ p.1) p.2)
      else
        PMF.pure (ChromaticClustering.allSingletons V L)
  else
    PMF.pure (ChromaticClustering.allSingletons V L)
termination_by V'.card

/-- Algorithm 1 (`alg:alg1`, `main.tex:275-289`): Cluster-Based Rounding on all of `V`. -/
noncomputable def clusterBasedRounding (z : ClusterLPSol V L) (hz : z.Feasible) :
    PMF (ChromaticClustering V L) :=
  clusterBasedRoundingOn z hz Finset.univ

/-- Total mass of clusters hitting `{u, v}` equals `2 - ∑ c, (1 - x_{uv}^c)`. -/
theorem pair_hitting_mass {z : ClusterLPSol V L} (hz : z.Feasible) (u v : V) :
    (∑ p : Finset V × L with u ∈ p.1 ∨ v ∈ p.1, z p.1 p.2) =
      2 - ∑ c : L, (1 - z.xe u v c) := by
  have hsplit : ∀ c : L, (∑ S : Finset V with u ∈ S ∨ v ∈ S, z S c) =
      (∑ S : Finset V with u ∈ S, z S c) + (∑ S : Finset V with v ∈ S, z S c) -
      (∑ S : Finset V with u ∈ S ∧ v ∈ S, z S c) := by
    intro c
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  have h1 : (∑ p : Finset V × L with u ∈ p.1 ∨ v ∈ p.1, z p.1 p.2) =
      ∑ c : L, ∑ S : Finset V with u ∈ S ∨ v ∈ S, z S c := by
    simp only [Finset.sum_filter]
    rw [Fintype.sum_prod_type_right]
  rw [h1]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hz.cover_eq_one u, hz.cover_eq_one v]
  simp_rw [ClusterLPSol.one_sub_xe]
  ring

/-- Exact probability under Algorithm 1 that distinct `u, v ∈ V'` are placed together in a cluster
of color `c'` (`main.tex:296`). -/
theorem clusterBasedRoundingOn_prob_color [DecidableEq L] (z : ClusterLPSol V L) (hz : z.Feasible)
    (V' : Finset V) {u v : V} (huv : u ≠ v) (hu : u ∈ V') (hv : v ∈ V') (c' : L) :
    pmfExpect (clusterBasedRoundingOn z hz V')
      (fun Φ ↦ if Φ.val u v = CCCLabel.color c' then (1 : ℝ) else 0) =
      (1 - z.xe u v c') / (2 - ∑ c : L, (1 - z.xe u v c)) := by
  induction hn : V'.card using Nat.strong_induction_on generalizing V' with
  | ind k ih =>
    have hV' : V'.Nonempty := ⟨u, hu⟩
    have hWpos : 0 < hittingMass z V' := lt_of_lt_of_le zero_lt_one (one_le_hittingMass hz hV')
    have hWuv_ge : 1 ≤ 2 - ∑ c : L, (1 - z.xe u v c) := by
      linarith [hz.sum_one_sub_xe_le_one u v]
    have hWuv_pos : 0 < 2 - ∑ c : L, (1 - z.xe u v c) := lt_of_lt_of_le zero_lt_one hWuv_ge
    rw [clusterBasedRoundingOn, dite_eq_left hV', pmfExpect_bind, pmfExpect_eq_sum]
    set P := (1 - z.xe u v c') / (2 - ∑ c : L, (1 - z.xe u v c))
    have hterm : ∀ p : Finset V × L,
        (sampleHittingCluster z hz V' hV' p).toReal *
          pmfExpect (if hhit : (V' ∩ p.1).Nonempty then
            (clusterBasedRoundingOn z hz (V' \ p.1)).map
              (ChromaticClustering.overrideCluster (V' ∩ p.1) p.2)
          else PMF.pure (ChromaticClustering.allSingletons V L))
            (fun Φ ↦ if Φ.val u v = CCCLabel.color c' then (1 : ℝ) else 0) =
        if (V' ∩ p.1).Nonempty then
          (z p.1 p.2 / hittingMass z V') *
            (if u ∈ p.1 ∧ v ∈ p.1 then (if p.2 = c' then 1 else 0)
             else if u ∉ p.1 ∧ v ∉ p.1 then P else 0)
        else 0 := by
      intro p
      rw [sampleHittingCluster_toReal]
      by_cases hhit : (V' ∩ p.1).Nonempty
      · rw [ite_eq_left hhit, ite_eq_left hhit, dite_eq_left hhit, pmfExpect_map]
        congr 1
        by_cases hboth : u ∈ p.1 ∧ v ∈ p.1
        · rw [ite_eq_left hboth]
          have hconst : ∀ Φ : ChromaticClustering V L,
              (if (ChromaticClustering.overrideCluster (V' ∩ p.1) p.2 Φ).val u v =
                  CCCLabel.color c' then (1 : ℝ) else 0) =
                if p.2 = c' then 1 else 0 := by
            intro Φ
            rw [ChromaticClustering.overrideCluster_val_mem (V' ∩ p.1) p.2 Φ huv
              (Finset.mem_inter.2 ⟨hu, hboth.1⟩) (Finset.mem_inter.2 ⟨hv, hboth.2⟩)]
            by_cases hc : p.2 = c' <;> simp [hc]
          simp_rw [hconst]
          exact pmfExpect_const _ _
        · rw [ite_eq_right hboth]
          by_cases hneither : u ∉ p.1 ∧ v ∉ p.1
          · rw [ite_eq_left hneither]
            have hconst : ∀ Φ : ChromaticClustering V L,
                (if (ChromaticClustering.overrideCluster (V' ∩ p.1) p.2 Φ).val u v =
                    CCCLabel.color c' then (1 : ℝ) else 0) =
                  if Φ.val u v = CCCLabel.color c' then 1 else 0 := by
              intro Φ
              rw [ChromaticClustering.overrideCluster_val_not_mem (V' ∩ p.1) p.2 Φ
                (fun h ↦ hneither.1 (Finset.mem_inter.1 h).2)
                (fun h ↦ hneither.2 (Finset.mem_inter.1 h).2)]
            simp_rw [hconst]
            have hlt : (V' \ p.1).card < k := by
              rw [← hn]
              rcases hhit with ⟨x, hx⟩
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
                ⟨Finset.sdiff_subset, fun heq ↦
                  (Finset.mem_sdiff.1 (heq ▸ (Finset.mem_inter.1 hx).1)).2
                    (Finset.mem_inter.1 hx).2⟩)
            exact ih _ hlt (V' \ p.1) (Finset.mem_sdiff.2 ⟨hu, hneither.1⟩)
              (Finset.mem_sdiff.2 ⟨hv, hneither.2⟩) rfl
          · rw [ite_eq_right hneither]
            have hcross : (u ∈ V' ∩ p.1 ∧ v ∉ V' ∩ p.1) ∨ (u ∉ V' ∩ p.1 ∧ v ∈ V' ∩ p.1) := by
              by_cases huS : u ∈ p.1
              · have hvS : v ∉ p.1 := fun h ↦ hboth ⟨huS, h⟩
                exact Or.inl ⟨Finset.mem_inter.2 ⟨hu, huS⟩, fun h ↦ hvS (Finset.mem_inter.1 h).2⟩
              · have hvS : v ∈ p.1 := by
                  by_contra hvS; exact hneither ⟨huS, hvS⟩
                exact Or.inr ⟨fun h ↦ huS (Finset.mem_inter.1 h).2, Finset.mem_inter.2 ⟨hv, hvS⟩⟩
            have hconst : ∀ Φ : ChromaticClustering V L,
                (if (ChromaticClustering.overrideCluster (V' ∩ p.1) p.2 Φ).val u v =
                    CCCLabel.color c' then (1 : ℝ) else 0) = 0 := by
              intro Φ
              rw [ChromaticClustering.overrideCluster_val_cross (V' ∩ p.1) p.2 Φ hcross]
              simp
            simp_rw [hconst]
            exact pmfExpect_const _ 0
      · simp [hhit]
    simp_rw [hterm]
    have hsplit : (∑ p : Finset V × L,
        if (V' ∩ p.1).Nonempty then
          (z p.1 p.2 / hittingMass z V') *
            (if u ∈ p.1 ∧ v ∈ p.1 then (if p.2 = c' then 1 else 0)
             else if u ∉ p.1 ∧ v ∉ p.1 then P else 0)
        else 0) =
        ((1 - z.xe u v c') + (hittingMass z V' - (2 - ∑ c : L, (1 - z.xe u v c))) * P) /
          hittingMass z V' := by
      have h1 : (∑ p : Finset V × L,
          if (V' ∩ p.1).Nonempty then
            (z p.1 p.2 / hittingMass z V') *
              (if u ∈ p.1 ∧ v ∈ p.1 then (if p.2 = c' then 1 else 0)
               else if u ∉ p.1 ∧ v ∉ p.1 then P else 0)
          else 0) =
          (∑ p : Finset V × L,
            if u ∈ p.1 ∧ v ∈ p.1 ∧ p.2 = c' then z p.1 p.2 else 0) / hittingMass z V' +
          (∑ p : Finset V × L,
            if (V' ∩ p.1).Nonempty ∧ u ∉ p.1 ∧ v ∉ p.1 then z p.1 p.2 else 0) * P /
              hittingMass z V' := by
        rw [Finset.sum_div, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hhit : (V' ∩ p.1).Nonempty
        · by_cases huS : u ∈ p.1 <;> by_cases hvS : v ∈ p.1 <;> by_cases hc : p.2 = c' <;>
            simp [hhit, huS, hvS, hc] <;> ring
        · have huS : u ∉ p.1 := fun h ↦ hhit ⟨u, Finset.mem_inter.2 ⟨hu, h⟩⟩
          simp [hhit, huS]
      rw [h1]
      have hnum1 : (∑ p : Finset V × L,
          if u ∈ p.1 ∧ v ∈ p.1 ∧ p.2 = c' then z p.1 p.2 else 0) = 1 - z.xe u v c' := by
        rw [ClusterLPSol.one_sub_xe, Fintype.sum_prod_type_right]
        rw [Finset.sum_eq_single c']
        · simp [Finset.sum_filter]
        · intro c _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ c') hnot
      have hnum2 : (∑ p : Finset V × L,
          if (V' ∩ p.1).Nonempty ∧ u ∉ p.1 ∧ v ∉ p.1 then z p.1 p.2 else 0) =
          hittingMass z V' - (2 - ∑ c : L, (1 - z.xe u v c)) := by
        rw [← pair_hitting_mass hz u v]
        unfold hittingMass
        simp only [Finset.sum_filter]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases huS : u ∈ p.1
        · have hhit : (V' ∩ p.1).Nonempty := ⟨u, Finset.mem_inter.2 ⟨hu, huS⟩⟩
          simp [hhit, huS]
        · by_cases hvS : v ∈ p.1
          · have hhit : (V' ∩ p.1).Nonempty := ⟨v, Finset.mem_inter.2 ⟨hv, hvS⟩⟩
            simp [hhit, huS, hvS]
          · by_cases hhit : (V' ∩ p.1).Nonempty <;> simp [hhit, huS, hvS]
      rw [hnum1, hnum2]
      ring
    rw [hsplit]
    dsimp only [P]
    field_simp [hWpos.ne', hWuv_pos.ne']
    ring

/-- Exact probability under Algorithm 1 that distinct `u, v ∈ V'` are placed in the same cluster
of some color (`main.tex:296`). -/
theorem clusterBasedRoundingOn_prob_same [DecidableEq L] (z : ClusterLPSol V L) (hz : z.Feasible)
    (V' : Finset V) {u v : V} (huv : u ≠ v) (hu : u ∈ V') (hv : v ∈ V') :
    pmfExpect (clusterBasedRoundingOn z hz V')
      (fun Φ ↦ if Φ.val u v ≠ CCCLabel.neg then (1 : ℝ) else 0) =
      (∑ c : L, (1 - z.xe u v c)) / (2 - ∑ c : L, (1 - z.xe u v c)) := by
  have hdecomp : ∀ Φ : ChromaticClustering V L,
      (if Φ.val u v ≠ CCCLabel.neg then (1 : ℝ) else 0) =
        ∑ c : L, if Φ.val u v = CCCLabel.color c then (1 : ℝ) else 0 := by
    intro Φ
    cases hval : Φ.val u v with
    | diag => exact absurd hval (Φ.val_ne_diag huv)
    | neg => simp
    | color c =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, CCCLabel.color.injEq]
      rw [Finset.sum_eq_single c]
      · simp
      · intro d _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ c) hnot
  simp_rw [hdecomp]
  rw [pmfExpect_finset_sum]
  simp_rw [clusterBasedRoundingOn_prob_color z hz V' huv hu hv]
  rw [← Finset.sum_div]

/-- Per-edge violation probability of Algorithm 1 on a positive edge `φ(u, v) = color c'`
(`main.tex:296`). -/
theorem clusterBasedRounding_prob_viol_pos [DecidableEq L] (z : ClusterLPSol V L) (hz : z.Feasible)
    {u v : V} (huv : u ≠ v) (c' : L) :
    pmfExpect (clusterBasedRounding z hz)
      (fun Φ ↦ if CCCLabel.color c' ≠ Φ.val u v then (1 : ℝ) else 0) =
      (2 * z.xe u v c' - ∑ c ∈ Finset.univ.erase c', (1 - z.xe u v c)) /
        (2 - ∑ c : L, (1 - z.xe u v c)) ∧
    pmfExpect (clusterBasedRounding z hz)
      (fun Φ ↦ if CCCLabel.color c' ≠ Φ.val u v then (1 : ℝ) else 0) ≤
      (2 * z.xe u v c') / (1 + z.xe u v c') := by
  have h1 : ∀ Φ : ChromaticClustering V L,
      (if CCCLabel.color c' ≠ Φ.val u v then (1 : ℝ) else 0) =
        1 + (-1 : ℝ) * (if Φ.val u v = CCCLabel.color c' then (1 : ℝ) else 0) := by
    intro Φ
    by_cases h : Φ.val u v = CCCLabel.color c'
    · rw [h]; simp
    · simp [h, Ne.symm h]
  have heq_prob : pmfExpect (clusterBasedRounding z hz)
      (fun Φ ↦ if CCCLabel.color c' ≠ Φ.val u v then (1 : ℝ) else 0) =
      1 - (1 - z.xe u v c') / (2 - ∑ c : L, (1 - z.xe u v c)) := by
    simp_rw [h1]
    rw [pmfExpect_add, pmfExpect_const, pmfExpect_const_mul, clusterBasedRounding,
      clusterBasedRoundingOn_prob_color z hz Finset.univ huv
        (Finset.mem_univ u) (Finset.mem_univ v) c']
    ring
  have hstd := hz.toStandardLPFeasible
  have hx_bounds := hstd.xe_bounds u v c'
  simp only [ClusterLPSol.toStandardLPSol_xe] at hx_bounds
  have hsum_le : ∑ c : L, (1 - z.xe u v c) ≤ 1 := hz.sum_one_sub_xe_le_one u v
  have hden1 : 0 < 2 - ∑ c : L, (1 - z.xe u v c) := by linarith
  have hden2 : 0 < 1 + z.xe u v c' := by linarith
  have hsplit_sum : ∑ c : L, (1 - z.xe u v c) =
      (1 - z.xe u v c') + ∑ c ∈ Finset.univ.erase c', (1 - z.xe u v c) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c')]
  have hA_nn : 0 ≤ ∑ c ∈ Finset.univ.erase c', (1 - z.xe u v c) :=
    Finset.sum_nonneg fun c _ ↦ by
      have hb := hstd.xe_bounds u v c
      simp only [ClusterLPSol.toStandardLPSol_xe] at hb
      linarith
  have hexact : 1 - (1 - z.xe u v c') / (2 - ∑ c : L, (1 - z.xe u v c)) =
      (2 * z.xe u v c' - ∑ c ∈ Finset.univ.erase c', (1 - z.xe u v c)) /
        (2 - ∑ c : L, (1 - z.xe u v c)) := by
    field_simp [hden1.ne']
    linarith
  refine ⟨heq_prob.trans hexact, ?_⟩
  rw [heq_prob, hexact, div_le_div_iff₀ hden1 hden2]
  nlinarith

/-- Per-edge violation probability of Algorithm 1 on a negative edge `φ(u, v) = γ`
(`main.tex:296`). -/
theorem clusterBasedRounding_prob_viol_neg [DecidableEq L] (z : ClusterLPSol V L) (hz : z.Feasible)
    {u v : V} (huv : u ≠ v) :
    pmfExpect (clusterBasedRounding z hz)
      (fun Φ ↦ if CCCLabel.neg ≠ Φ.val u v then (1 : ℝ) else 0) =
      (∑ c : L, (1 - z.xe u v c)) / (2 - ∑ c : L, (1 - z.xe u v c)) ∧
    pmfExpect (clusterBasedRounding z hz)
      (fun Φ ↦ if CCCLabel.neg ≠ Φ.val u v then (1 : ℝ) else 0) ≤
      ∑ c : L, (1 - z.xe u v c) := by
  have heq : pmfExpect (clusterBasedRounding z hz)
      (fun Φ ↦ if CCCLabel.neg ≠ Φ.val u v then (1 : ℝ) else 0) =
      (∑ c : L, (1 - z.xe u v c)) / (2 - ∑ c : L, (1 - z.xe u v c)) := by
    have hcomm : ∀ Φ : ChromaticClustering V L,
        (if CCCLabel.neg ≠ Φ.val u v then (1 : ℝ) else 0) =
          if Φ.val u v ≠ CCCLabel.neg then (1 : ℝ) else 0 := by
      intro Φ; simp only [ne_comm]
    simp_rw [hcomm]
    exact clusterBasedRoundingOn_prob_same z hz Finset.univ huv
      (Finset.mem_univ u) (Finset.mem_univ v)
  refine ⟨heq, ?_⟩
  rw [heq]
  have hsum_le : ∑ c : L, (1 - z.xe u v c) ≤ 1 := hz.sum_one_sub_xe_le_one u v
  have hsum_nn : 0 ≤ ∑ c : L, (1 - z.xe u v c) :=
    Finset.sum_nonneg fun c _ ↦ by
      have hb := hz.toStandardLPFeasible.xe_bounds u v c
      simp only [ClusterLPSol.toStandardLPSol_xe] at hb
      linarith
  have hden_ge : 1 ≤ 2 - ∑ c : L, (1 - z.xe u v c) := by linarith
  exact div_le_self hsum_nn hden_ge

/-- Theorem at `main.tex:292-299`: Algorithm 1 (`clusterBasedRounding`) achieves expected cost at
most `2 * obj(z)`. -/
theorem clusterBasedRounding_expect_obj_le [DecidableEq L] (φ : CCCInstance V L)
    (z : ClusterLPSol V L) (hz : z.Feasible) :
    pmfExpect (clusterBasedRounding z hz) (fun Φ ↦ (obj φ Φ : ℝ)) ≤ 2 * z.obj φ := by
  rw [pmfExpect_obj_eq_half_sum, ClusterLPSol.obj_eq_standardLPObj, standardLPObj_eq_half_sum]
  have h2 : 2 * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, lpEdgeCost φ z.toStandardLPSol.xe u v) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (2 * lpEdgeCost φ z.toStandardLPSol.xe u v) := by
    simp_rw [← Finset.mul_sum]; ring
  rw [h2]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_)
    (by norm_num)
  by_cases huv : u = v
  · subst huv
    simp [pmfExpect_const]
  · cases hφ : φ.edge u v with
    | diag => exact absurd hφ (φ.edge_ne_diag huv)
    | color c =>
      rw [lpEdgeCost_of_color hφ, ClusterLPSol.toStandardLPSol_xe]
      have hprob := (clusterBasedRounding_prob_viol_pos z hz huv c).2
      have hx0 : 0 ≤ z.xe u v c := by
        simpa [ClusterLPSol.toStandardLPSol_xe] using (hz.toStandardLPFeasible.xe_bounds u v c).1
      exact hprob.trans (div_le_self (by linarith) (by linarith))
    | neg =>
      rw [lpEdgeCost_of_neg hφ]
      simp only [ClusterLPSol.toStandardLPSol_xe]
      have hprob := (clusterBasedRounding_prob_viol_neg z hz huv).2
      have hnn : 0 ≤ ∑ c : L, (1 - z.xe u v c) :=
        Finset.sum_nonneg fun c _ ↦ by
          have hb := hz.toStandardLPFeasible.xe_bounds u v c
          simp only [ClusterLPSol.toStandardLPSol_xe] at hb
          linarith
      linarith

end ClusterBasedRounding

end Papers.arxiv_2507_15417
