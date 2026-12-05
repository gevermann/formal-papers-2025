module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayara Antunes, Bernardo Carvalho,
   Welington Cordeiro, "L-shadowing for the induced hyperspace homeomorphism", arXiv:2512.08677
   (v1), https://arxiv.org/abs/2512.08677. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08677.Defs

import PaperLib.Dynamics.Topological.Expansivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Basic

/-!
# Periodic-Point-Free Two-Loop Product Shift System

This module formalizes the periodic-point-free example with the L-shadowing property from Section 3
of Antunes, Carvalho, and Cordeiro, *L-shadowing for the induced hyperspace homeomorphism*
(`arXiv:2512.08677v1`): the two-loop directed-graph subshifts $X_{(p, q)}$ of finite type on
$\{0, \dots, p + q - 2\}^{\mathbb{Z}}$, their countable product system
$F = \prod_{n \in \mathbb{N}} \sigma_n$ along a strictly increasing sequence of primes $(p_n)$,
periodic-point-freeness of $F$, and Proposition 3.17 showing that $F$ is neither asymptotically
expansive nor uniformly contracting on its asymptotic local stable and unstable sets.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_08677.twoLoopEdge`,
  `Papers.arxiv_2512_08677.twoLoopSubshiftSet`,
  `Papers.arxiv_2512_08677.TwoLoopShift`,
  `Papers.arxiv_2512_08677.instMetricSpaceTwoLoopShift`,
  `Papers.arxiv_2512_08677.instCompactSpaceTwoLoopShift`,
  `Papers.arxiv_2512_08677.twoLoopShiftHomeo`: the two-loop directed graph with loops of lengths
  $p$ and $q$ sharing vertex $0$, its compact subshift of finite type $X_{(p, q)}$ with weighted
  $2^{-|k|}$ metric compatible with the subspace product topology, and its shift homeomorphism.
- `Papers.arxiv_2512_08677.twoLoopShiftHomeo_min_le_period`: lower bound $\min(p, q) \le m$ on
  the period of any periodic point of the two-loop shift for coprime $p, q \ge 2$.
- `Papers.arxiv_2512_08677.PeriodicFreeProductSpace`,
  `Papers.arxiv_2512_08677.instMetricSpacePeriodicFreeProductSpace`,
  `Papers.arxiv_2512_08677.periodicFreeProductHomeo`,
  `Papers.arxiv_2512_08677.periodicFreeProductHomeo_no_periodicPts`: the compact countable
  product system $F$ along a strictly increasing prime sequence $(p_n)$ with weighted $2^{-(n+1)}$
  product metric and absence of periodic points.
- `Papers.arxiv_2512_08677.not_isAsymptoticallyExpansive_periodicFreeProductHomeo`,
  `Papers.arxiv_2512_08677.not_uniformAsympContraction_periodicFreeProductHomeo`,
  `Papers.arxiv_2512_08677.not_hasUniformLocalContraction_periodicFreeProductHomeo`:
  failure of asymptotic expansiveness and failure of uniform contraction on asymptotic local
  stable/unstable sets for $F$.

## Source correspondence

Corresponds to Section 3 ("L-shadowing without periodic points", lines 907–1025) of
`PetropolisII__1_.tex` (`arXiv:2512.08677v1`):
- Two-loop subshift $X_{(p, q)}$ and shift $\sigma_{(p, q)}$: `twoLoopEdge`, `twoLoopSubshiftSet`,
  `TwoLoopShift`, `instMetricSpaceTwoLoopShift`, `instCompactSpaceTwoLoopShift`,
  `twoLoopShiftHomeo`, `twoLoopShiftHomeo_min_le_period`.
- Product system $F = \prod_{n} \sigma_n$ without periodic points: `PeriodicFreeProductSpace`,
  `instMetricSpacePeriodicFreeProductSpace`, `periodicFreeProductHomeo`,
  `periodicFreeProductHomeo_no_periodicPts`.
- Proposition 3.17: `not_isAsymptoticallyExpansive_periodicFreeProductHomeo`,
  `not_uniformAsympContraction_periodicFreeProductHomeo`,
  `not_hasUniformLocalContraction_periodicFreeProductHomeo`.

## Formalization Notes

None in this module (in line 932 of `PetropolisII__1_.tex`, the upper summation limit in the
choice of $r$ contains a minor typographic slip $p_{n_\varepsilon - 1}$ for $p_{n_\varepsilon + 1}$,
which is immediately corrected in lines 985, 993, 1002, and 1012).
-/

@[expose] public section

namespace Papers.arxiv_2512_08677

open Filter Topology TopologicalSpace Dynamics

/-! ### Two-sided geometric series helpers -/

section SeriesHelpers

private lemma hasSum_int_of_nat_neg {f : ℤ → ℝ} {a b : ℝ}
    (ha : HasSum (fun n : ℕ ↦ f (n : ℤ)) a)
    (hb : HasSum (fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ))) b) :
    HasSum f (a + b) := by
  let f₁ : ℤ → ℝ := fun k ↦ if 0 ≤ k then f k else 0
  let f₂ : ℤ → ℝ := fun k ↦ if k < 0 then f k else 0
  have hinj₁ : Function.Injective (fun n : ℕ ↦ (n : ℤ)) := fun _ _ h ↦ Nat.cast_injective h
  have hinj₂ : Function.Injective (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)) :=
    fun _ _ (h : -((_ + 1 : ℕ) : ℤ) = -((_ + 1 : ℕ) : ℤ)) ↦ by omega
  have h1 : HasSum f₁ a := by
    refine (hinj₁.hasSum_iff (f := f₁) fun k hk ↦ ?_).mp ?_
    · dsimp only [f₁]
      exact ite_eq_right_iff.mpr fun hge ↦ absurd ⟨k.toNat, Int.toNat_of_nonneg hge⟩ hk
    · have hcomp : (f₁ ∘ fun n : ℕ ↦ (n : ℤ)) = fun n : ℕ ↦ f (n : ℤ) := by
        funext n; dsimp only [Function.comp_def, f₁]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg n) h
      rwa [hcomp]
  have h2 : HasSum f₂ b := by
    refine (hinj₂.hasSum_iff (f := f₂) fun k hk ↦ ?_).mp ?_
    · dsimp only [f₂]
      refine ite_eq_right_iff.mpr fun hlt ↦ absurd ⟨(-k - 1).toNat, ?_⟩ hk
      dsimp only
      have hto : ((-k - 1).toNat : ℤ) = -k - 1 := Int.toNat_of_nonneg (by omega)
      rw [Nat.cast_add_one, hto]
      omega
    · have hcomp : (f₂ ∘ fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)) =
          fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ)) := by
        funext n; dsimp only [Function.comp_def, f₂]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : -((n + 1 : ℕ) : ℤ) < 0) h
      rwa [hcomp]
  have heq : (fun k ↦ f₁ k + f₂ k) = f := by
    funext k; dsimp only [f₁, f₂]
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : k < 0) h), zero_add]
  exact heq ▸ h1.add h2

private lemma summable_int_iff_nat {f : ℤ → ℝ} :
    Summable f ↔
      Summable (fun n : ℕ ↦ f (n : ℤ)) ∧ Summable (fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ))) :=
  ⟨fun hf ↦ ⟨hf.comp_injective (fun _ _ h ↦ Nat.cast_injective h),
    hf.comp_injective (fun _ _ h ↦ by omega)⟩,
   fun ⟨hp, hn⟩ ↦ (hasSum_int_of_nat_neg hp.hasSum hn.hasSum).summable⟩

private lemma tsum_int_eq_nat_add_neg {f : ℤ → ℝ} (hf : Summable f) :
    ∑' k : ℤ, f k =
      (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
  obtain ⟨hpos, hneg⟩ := summable_int_iff_nat.mp hf
  exact (hasSum_int_of_nat_neg hpos.hasSum hneg.hasSum).tsum_eq

private lemma summable_two_pow_neg_natAbs :
    Summable (fun k : ℤ ↦ (1 / 2 : ℝ) ^ k.natAbs) := by
  rw [summable_int_iff_nat]
  refine ⟨?_, ?_⟩
  · simpa only [Int.natAbs_natCast] using summable_geometric_two
  · have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)).natAbs) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      funext n; rw [Int.natAbs_neg, Int.natAbs_natCast, pow_succ']
    rw [h]
    exact summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_two_pow_neg_natAbs :
    (∑' k : ℤ, (1 / 2 : ℝ) ^ k.natAbs) = 3 := by
  rw [tsum_int_eq_nat_add_neg summable_two_pow_neg_natAbs]
  have hpos : (∑' n : ℕ, (1 / 2 : ℝ) ^ ((n : ℤ)).natAbs) = 2 := by
    simpa only [Int.natAbs_natCast] using tsum_geometric_two
  have hneg : (∑' n : ℕ, (1 / 2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)).natAbs) = 1 := by
    have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)).natAbs) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      funext n; rw [Int.natAbs_neg, Int.natAbs_natCast, pow_succ']
    rw [h, summable_geometric_two.tsum_mul_left (1 / 2 : ℝ), tsum_geometric_two]
    norm_num
  linarith

private lemma tsum_two_pow_neg_natAbs_le_partial_add_tail {f : ℤ → ℝ}
    (hnonneg : ∀ k : ℤ, 0 ≤ f k) (hle1 : ∀ k : ℤ, f k ≤ (1 / 2 : ℝ) ^ k.natAbs) (N : ℕ) :
    ∑' k : ℤ, f k ≤ (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k) + (2 : ℝ) / (2 : ℝ) ^ N := by
  have hf : Summable f := summable_two_pow_neg_natAbs.of_nonneg_of_le hnonneg hle1
  obtain ⟨hf_pos, hf_neg⟩ := summable_int_iff_nat.mp hf
  have hsplit_pos : ∑' n : ℕ, f (n : ℤ) =
      (∑ n ∈ Finset.range (N + 1), f (n : ℤ)) + ∑' k : ℕ, f ((k + (N + 1) : ℕ) : ℤ) :=
    (hf_pos.sum_add_tsum_nat_add (N + 1)).symm
  have hsplit_neg : ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) =
      (∑ n ∈ Finset.range N, f (-((n + 1 : ℕ) : ℤ))) +
        ∑' k : ℕ, f (-((k + N + 1 : ℕ) : ℤ)) :=
    (hf_neg.sum_add_tsum_nat_add N).symm
  have htail_pos : (∑' k : ℕ, f ((k + (N + 1) : ℕ) : ℤ)) ≤ 1 / (2 : ℝ) ^ N := by
    have hs : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k) :=
      summable_geometric_two.mul_left _
    have hle : ∀ k : ℕ,
        f ((k + (N + 1) : ℕ) : ℤ) ≤ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      refine (hle1 _).trans_eq ?_
      rw [Int.natAbs_natCast, ← pow_add, add_comm (N + 1) k]
    calc ∑' k : ℕ, f ((k + (N + 1) : ℕ) : ℤ)
        ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k :=
          (hf_pos.comp_injective (add_left_injective (N + 1))).tsum_le_tsum hle hs
      _ = (1 / 2 : ℝ) ^ (N + 1) * 2 := by
          rw [summable_geometric_two.tsum_mul_left, tsum_geometric_two]
      _ = 1 / (2 : ℝ) ^ N := by
          rw [one_div_pow, pow_succ]; field_simp
  have htail_neg : (∑' k : ℕ, f (-((k + N + 1 : ℕ) : ℤ))) ≤ 1 / (2 : ℝ) ^ N := by
    have hs : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k) :=
      summable_geometric_two.mul_left _
    have hle : ∀ k : ℕ,
        f (-((k + N + 1 : ℕ) : ℤ)) ≤ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      refine (hle1 _).trans_eq ?_
      rw [Int.natAbs_neg, Int.natAbs_natCast, ← pow_add, show N + 1 + k = k + N + 1 by omega]
    calc ∑' k : ℕ, f (-((k + N + 1 : ℕ) : ℤ))
        ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k :=
          (hf_neg.comp_injective (add_left_injective N)).tsum_le_tsum hle hs
      _ = (1 / 2 : ℝ) ^ (N + 1) * 2 := by
          rw [summable_geometric_two.tsum_mul_left, tsum_geometric_two]
      _ = 1 / (2 : ℝ) ^ N := by
          rw [one_div_pow, pow_succ]; field_simp
  have hfin : (∑ n ∈ Finset.range (N + 1), f (n : ℤ)) +
      (∑ n ∈ Finset.range N, f (-((n + 1 : ℕ) : ℤ))) ≤
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k := by
    have hmap1 : ∑ n ∈ Finset.range (N + 1), f (n : ℤ) =
        ∑ k ∈ (Finset.range (N + 1)).image (fun n : ℕ ↦ (n : ℤ)), f k := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
    have hmap2 : ∑ n ∈ Finset.range N, f (-((n + 1 : ℕ) : ℤ)) =
        ∑ k ∈ (Finset.range N).image (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)), f k := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    rw [hmap1, hmap2, ← Finset.sum_union]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hnonneg k)
      intro k hk
      rcases Finset.mem_union.mp hk with hk1 | hk2
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk1
        rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk2
        rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨n₁, _, rfl⟩ := Finset.mem_image.mp hk1
      obtain ⟨n₂, _, h2⟩ := Finset.mem_image.mp hk2
      omega
  have h2pow : (1 : ℝ) / (2 : ℝ) ^ N + (1 : ℝ) / (2 : ℝ) ^ N = (2 : ℝ) / (2 : ℝ) ^ N := by ring
  rw [tsum_int_eq_nat_add_neg hf, hsplit_pos, hsplit_neg]
  linarith

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ j ∈ s, Tendsto (f j) atTop (nhds 0)) :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ s, f j m) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    have hfn : (fun m : ℕ ↦ ∑ j ∈ insert a s, f j m) =
        fun m : ℕ ↦ f a m + ∑ j ∈ s, f j m :=
      funext fun m ↦ Finset.sum_insert ha
    rw [hfn]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa only [add_zero] using h1.add h2

end SeriesHelpers

/-! ### Two-loop directed graph subshift $X_{(p, q)}$ -/

section TwoLoopGraphShift

/-- Directed edge relation on `Fin (p + q - 1)` consisting of two directed cycles sharing vertex
`0`: loop 1 of length `p` (`0 → 1 → ... → p - 1 → 0`) and loop 2 of length `q`
(`0 → p → p + 1 → ... → p + q - 2 → 0`). -/
def twoLoopEdge (p q : ℕ) (u v : Fin (p + q - 1)) : Prop :=
  2 ≤ p ∧ 2 ≤ q ∧
    ((u.val < p - 1 ∧ v.val = u.val + 1) ∨
     (u.val = p - 1 ∧ v.val = 0) ∨
     (u.val = 0 ∧ v.val = p) ∨
     (p ≤ u.val ∧ u.val < p + q - 2 ∧ v.val = u.val + 1) ∨
     (u.val = p + q - 2 ∧ v.val = 0))

/-- Definitional unfolding of `twoLoopEdge`. -/
lemma twoLoopEdge_def (p q : ℕ) (u v : Fin (p + q - 1)) :
    twoLoopEdge p q u v =
      (2 ≤ p ∧ 2 ≤ q ∧
        ((u.val < p - 1 ∧ v.val = u.val + 1) ∨
         (u.val = p - 1 ∧ v.val = 0) ∨
         (u.val = 0 ∧ v.val = p) ∨
         (p ≤ u.val ∧ u.val < p + q - 2 ∧ v.val = u.val + 1) ∨
         (u.val = p + q - 2 ∧ v.val = 0))) := rfl

/-- Characterization of `twoLoopEdge`. -/
@[simp, grind =]
lemma twoLoopEdge_iff {p q : ℕ} {u v : Fin (p + q - 1)} :
    twoLoopEdge p q u v ↔
      2 ≤ p ∧ 2 ≤ q ∧
        ((u.val < p - 1 ∧ v.val = u.val + 1) ∨
         (u.val = p - 1 ∧ v.val = 0) ∨
         (u.val = 0 ∧ v.val = p) ∨
         (p ≤ u.val ∧ u.val < p + q - 2 ∧ v.val = u.val + 1) ∨
         (u.val = p + q - 2 ∧ v.val = 0)) := Iff.rfl

/-- Set of bi-infinite walks on the two-loop directed graph with loops of lengths `p` and `q`. -/
def twoLoopSubshiftSet (p q : ℕ) : Set (ℤ → Fin (p + q - 1)) :=
  {x | ∀ k : ℤ, twoLoopEdge p q (x k) (x (k + 1))}

/-- Definitional unfolding of `twoLoopSubshiftSet`. -/
lemma twoLoopSubshiftSet_def (p q : ℕ) :
    twoLoopSubshiftSet p q = {x | ∀ k : ℤ, twoLoopEdge p q (x k) (x (k + 1))} := rfl

/-- Membership characterization for `twoLoopSubshiftSet`. -/
@[simp, grind =]
lemma mem_twoLoopSubshiftSet_iff {p q : ℕ} {x : ℤ → Fin (p + q - 1)} :
    x ∈ twoLoopSubshiftSet p q ↔ ∀ k : ℤ, twoLoopEdge p q (x k) (x (k + 1)) := Iff.rfl

/-- `twoLoopSubshiftSet p q` is closed in the product topology on `ℤ → Fin (p + q - 1)`. -/
theorem isClosed_twoLoopSubshiftSet (p q : ℕ) : IsClosed (twoLoopSubshiftSet p q) := by
  have heq : twoLoopSubshiftSet p q =
      ⋂ k : ℤ, {x : ℤ → Fin (p + q - 1) | twoLoopEdge p q (x k) (x (k + 1))} := by
    ext x; simp [twoLoopSubshiftSet_def]
  rw [heq]
  refine isClosed_iInter fun k ↦ ?_
  have hcont : Continuous (fun x : ℤ → Fin (p + q - 1) ↦ (x k, x (k + 1))) :=
    (continuous_apply k).prodMk (continuous_apply (k + 1))
  have hset : {x : ℤ → Fin (p + q - 1) | twoLoopEdge p q (x k) (x (k + 1))} =
      (fun x : ℤ → Fin (p + q - 1) ↦ (x k, x (k + 1))) ⁻¹'
        {pair : Fin (p + q - 1) × Fin (p + q - 1) | twoLoopEdge p q pair.1 pair.2} := rfl
  rw [hset]
  exact (isClosed_discrete _).preimage hcont

/-- The two-loop subshift of finite type $X_{(p, q)}$ as a subtype of `ℤ → Fin (p + q - 1)`. -/
abbrev TwoLoopShift (p q : ℕ) : Type :=
  twoLoopSubshiftSet p q

/-- Extensionality for elements of `TwoLoopShift p q`. -/
@[ext]
theorem TwoLoopShift.ext {p q : ℕ} {x y : TwoLoopShift p q} (h : ∀ k : ℤ, x.1 k = y.1 k) :
    x = y :=
  Subtype.ext (funext h)

private lemma twoLoopDist_term_nonneg {p q : ℕ} (x y : TwoLoopShift p q) (k : ℤ) :
    0 ≤ (if x.1 k = y.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs := by
  split_ifs <;> positivity

private lemma twoLoopDist_term_le {p q : ℕ} (x y : TwoLoopShift p q) (k : ℤ) :
    (if x.1 k = y.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs ≤ (1 / 2 : ℝ) ^ k.natAbs := by
  rw [one_div_pow, div_eq_mul_inv, one_div]
  refine mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (by norm_num) k.natAbs)) ?_
  split_ifs <;> norm_num

private lemma summable_twoLoopDist_term {p q : ℕ} (x y : TwoLoopShift p q) :
    Summable (fun k : ℤ ↦ (if x.1 k = y.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs) :=
  summable_two_pow_neg_natAbs.of_nonneg_of_le
    (twoLoopDist_term_nonneg x y) (twoLoopDist_term_le x y)

/-- Weighted metric $d(x, y) = \sum_{k \in \mathbb{Z}} \rho(x_k, y_k) / 2^{|k|}$ on
`TwoLoopShift p q`. -/
noncomputable def twoLoopDist {p q : ℕ} (x y : TwoLoopShift p q) : ℝ :=
  ∑' k : ℤ, (if x.1 k = y.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs

/-- Definitional unfolding of `twoLoopDist`. -/
lemma twoLoopDist_def {p q : ℕ} (x y : TwoLoopShift p q) :
    twoLoopDist x y =
      ∑' k : ℤ, (if x.1 k = y.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs := rfl

/-- Auxiliary metric space structure on `TwoLoopShift p q` prior to replacing its topology with the
subspace product topology. -/
@[instance_reducible]
noncomputable def rawMetricSpaceTwoLoopShift (p q : ℕ) : MetricSpace (TwoLoopShift p q) where
  dist := twoLoopDist
  dist_self x := by
    simp [twoLoopDist_def]
  dist_comm x y := by
    simp only [twoLoopDist_def, eq_comm]
  dist_triangle x y z := by
    simp only [twoLoopDist_def]
    have hle : ∀ k : ℤ,
        (if x.1 k = z.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs ≤
          (if x.1 k = y.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs +
            (if y.1 k = z.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs := fun k ↦ by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg (by norm_num) _)
      split_ifs <;> simp_all
    exact ((summable_twoLoopDist_term x z).tsum_le_tsum hle
      ((summable_twoLoopDist_term x y).add (summable_twoLoopDist_term y z))).trans_eq
      ((summable_twoLoopDist_term x y).tsum_add (summable_twoLoopDist_term y z))
  eq_of_dist_eq_zero {x y} hxy := by
    rw [twoLoopDist_def] at hxy
    ext k
    have hle : (if x.1 k = y.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs ≤ 0 :=
      ((summable_twoLoopDist_term x y).le_tsum k fun j _ ↦ twoLoopDist_term_nonneg x y j).trans_eq
        hxy
    have hzero : (if x.1 k = y.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs = 0 :=
      le_antisymm hle (twoLoopDist_term_nonneg x y k)
    have hpos : (2 : ℝ) ^ k.natAbs ≠ 0 := by positivity
    have hnum : (if x.1 k = y.1 k then (0 : ℝ) else 1) = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right hpos
    by_contra hne
    split_ifs at hnum with h
    · exact absurd (congrArg Fin.val h) hne
    · norm_num at hnum

private lemma isOpen_twoLoop_cylinder (p q : ℕ) (x : TwoLoopShift p q) (N : ℕ) :
    IsOpen (⋂ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), {y : TwoLoopShift p q | y.1 k = x.1 k}) := by
  refine isOpen_biInter_finset fun k _ ↦ ?_
  have hck : Continuous (fun y : TwoLoopShift p q ↦ y.1 k) :=
    (continuous_apply k).comp continuous_subtype_val
  exact (isOpen_discrete ({x.1 k} : Set (Fin (p + q - 1)))).preimage hck

/-- The metric topology of `rawMetricSpaceTwoLoopShift p q` coincides with the subspace product
topology on `TwoLoopShift p q`. -/
theorem topology_eq_rawMetricSpaceTwoLoopShift (p q : ℕ) :
    (instTopologicalSpaceSubtype : TopologicalSpace (TwoLoopShift p q)) =
      (rawMetricSpaceTwoLoopShift p q).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let tSub : TopologicalSpace (TwoLoopShift p q) := instTopologicalSpaceSubtype
  refine TopologicalSpace.ext_nhds fun x ↦ le_antisymm ?_ ?_
  · intro V hV
    rw [@Metric.mem_nhds_iff (TwoLoopShift p q)
      (rawMetricSpaceTwoLoopShift p q).toPseudoMetricSpace] at hV
    obtain ⟨ε, hε, hball⟩ := hV
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 : ℝ) / (2 : ℝ) ^ N < ε := by
      have htend : Tendsto (fun N : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ N) atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (2 : ℝ)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
      refine ⟨N, ?_⟩
      have h0 := hN N le_rfl
      rwa [one_div_pow, ← div_eq_mul_one_div] at h0
    let U : Set (TwoLoopShift p q) :=
      ⋂ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), {y : TwoLoopShift p q | y.1 k = x.1 k}
    have hxU : x ∈ U := by
      simp [U]
    have hUnhds : U ∈ @nhds (TwoLoopShift p q) tSub x :=
      (isOpen_twoLoop_cylinder p q x N).mem_nhds hxU
    refine Filter.mem_of_superset hUnhds fun y hy ↦ hball ?_
    have hpart : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (if y.1 k = x.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hyk : y.1 k = x.1 k := by
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hy
        exact hy k hk
      simp [hyk]
    change @dist (TwoLoopShift p q) (rawMetricSpaceTwoLoopShift p q).toDist y x < ε
    calc @dist (TwoLoopShift p q) (rawMetricSpaceTwoLoopShift p q).toDist y x
        ≤ (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (if y.1 k = x.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs) +
            (2 : ℝ) / (2 : ℝ) ^ N :=
          tsum_two_pow_neg_natAbs_le_partial_add_tail
            (twoLoopDist_term_nonneg y x) (twoLoopDist_term_le y x) N
      _ = (2 : ℝ) / (2 : ℝ) ^ N := by rw [hpart, zero_add]
      _ < ε := hN
  · intro W hW
    change W ∈ @nhds (TwoLoopShift p q) tSub x at hW
    rw [nhds_induced, Filter.mem_comap] at hW
    obtain ⟨W', hW', hsub⟩ := hW
    have htend_pi : Tendsto (fun y : TwoLoopShift p q ↦ y.1)
        (@nhds (TwoLoopShift p q)
          (rawMetricSpaceTwoLoopShift p q).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace x)
        (nhds x.1) := by
      rw [tendsto_pi_nhds]
      intro k
      have hdisc : nhds (x.1 k) = pure (x.1 k) :=
        congrFun (nhds_discrete (Fin (p + q - 1))) (x.1 k)
      rw [hdisc, tendsto_pure]
      let δ : ℝ := (1 / 2 : ℝ) ^ k.natAbs
      have hδ : 0 < δ := by positivity
      refine Filter.eventually_of_mem
        (@Metric.ball_mem_nhds _ (rawMetricSpaceTwoLoopShift p q).toPseudoMetricSpace x δ hδ)
        fun y hy ↦ ?_
      have hyd : @dist (TwoLoopShift p q) (rawMetricSpaceTwoLoopShift p q).toDist y x < δ := hy
      by_contra hne
      have hterm : (1 / 2 : ℝ) ^ k.natAbs ≤
          @dist (TwoLoopShift p q) (rawMetricSpaceTwoLoopShift p q).toDist y x := by
        have hle :=
          (summable_twoLoopDist_term y x).le_tsum k fun j _ ↦ twoLoopDist_term_nonneg y x j
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hle
        rw [one_div_pow]
        exact hle
      linarith
    exact Filter.mem_of_superset (htend_pi hW') hsub

/-- Metric space structure on `TwoLoopShift p q` with weighted $2^{-|k|}$ metric whose induced
topology agrees definitionally with the subspace product topology. -/
noncomputable instance instMetricSpaceTwoLoopShift (p q : ℕ) : MetricSpace (TwoLoopShift p q) :=
  (rawMetricSpaceTwoLoopShift p q).replaceTopology (topology_eq_rawMetricSpaceTwoLoopShift p q)

/-- Distance formula on `TwoLoopShift p q`. -/
@[simp, grind =]
lemma dist_twoLoopShift_eq {p q : ℕ} (x y : TwoLoopShift p q) :
    dist x y = ∑' k : ℤ, (if x.1 k = y.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs := rfl

private lemma dist_twoLoopShift_le_three {p q : ℕ} (x y : TwoLoopShift p q) :
    dist x y ≤ 3 := by
  rw [dist_twoLoopShift_eq]
  calc ∑' k : ℤ, (if x.1 k = y.1 k then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs
      ≤ ∑' k : ℤ, (1 / 2 : ℝ) ^ k.natAbs :=
        (summable_twoLoopDist_term x y).tsum_le_tsum
          (twoLoopDist_term_le x y) summable_two_pow_neg_natAbs
    _ = 3 := tsum_two_pow_neg_natAbs

/-- `TwoLoopShift p q` is compact for all `p, q : ℕ`. -/
instance instCompactSpaceTwoLoopShift (p q : ℕ) : CompactSpace (TwoLoopShift p q) :=
  isCompact_iff_compactSpace.mp (isClosed_twoLoopSubshiftSet p q).isCompact

/-- Shift homeomorphism $\sigma_{(p, q)} : X_{(p, q)} \simeq_t X_{(p, q)}$ sending
$(x_k)_{k \in \mathbb{Z}}$ to $(x_{k+1})_{k \in \mathbb{Z}}$. -/
def twoLoopShiftHomeo (p q : ℕ) : TwoLoopShift p q ≃ₜ TwoLoopShift p q where
  toFun x := ⟨fun k ↦ x.1 (k + 1), fun k ↦ by
    simpa only [add_assoc] using x.2 (k + 1)⟩
  invFun x := ⟨fun k ↦ x.1 (k - 1), fun k ↦ by
    have hx := x.2 (k - 1)
    have h1 : k - 1 + 1 = k := Int.sub_add_cancel k 1
    have h2 : k + 1 - 1 = k := Int.add_sub_cancel k 1
    dsimp only
    rw [h1] at hx
    rwa [h2]⟩
  left_inv x := TwoLoopShift.ext fun k ↦ congrArg x.1 (Int.sub_add_cancel k 1)
  right_inv x := TwoLoopShift.ext fun k ↦ congrArg x.1 (Int.add_sub_cancel k 1)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
    exact (continuous_apply (k + 1)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
    exact (continuous_apply (k - 1)).comp continuous_subtype_val

/-- Forward coordinate evaluation of `twoLoopShiftHomeo`. -/
@[simp, grind =]
lemma twoLoopShiftHomeo_apply {p q : ℕ} (x : TwoLoopShift p q) (k : ℤ) :
    (twoLoopShiftHomeo p q x).1 k = x.1 (k + 1) := rfl

/-- Inverse coordinate evaluation of `twoLoopShiftHomeo`. -/
@[simp, grind =]
lemma twoLoopShiftHomeo_symm_apply {p q : ℕ} (x : TwoLoopShift p q) (k : ℤ) :
    ((twoLoopShiftHomeo p q).symm x).1 k = x.1 (k - 1) := rfl

private lemma twoLoopShiftHomeo_iterate_apply {p q : ℕ} (n : ℕ) (x : TwoLoopShift p q) (k : ℤ) :
    ((⇑(twoLoopShiftHomeo p q))^[n] x).1 k = x.1 (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', twoLoopShiftHomeo_apply, ih]
    exact congrArg x.1 (by omega)

private lemma twoLoopShiftHomeo_symm_iterate_apply {p q : ℕ} (n : ℕ) (x : TwoLoopShift p q)
    (k : ℤ) :
    ((⇑(twoLoopShiftHomeo p q).symm)^[n] x).1 k = x.1 (k - n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', twoLoopShiftHomeo_symm_apply, ih]
    exact congrArg x.1 (by omega)

/-- Integer-power coordinate evaluation of `twoLoopShiftHomeo`. -/
@[simp]
lemma twoLoopShiftHomeo_zpow_apply {p q : ℕ} (n : ℤ) (x : TwoLoopShift p q) (k : ℤ) :
    ((twoLoopShiftHomeo p q ^ n) x).1 k = x.1 (k + n) := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate, twoLoopShiftHomeo_iterate_apply]
  | negSucc m =>
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate,
      twoLoopShiftHomeo_symm_iterate_apply]
    exact congrArg x.1 (by omega)

end TwoLoopGraphShift

/-! ### Period lower bound for the two-loop subshift -/

section TwoLoopPeriodBound

private lemma twoLoop_loop1_progress {p q : ℕ} (hp : 2 ≤ p)
    (x : TwoLoopShift p q) (k₀ : ℤ) {a : ℕ} (ha1 : 1 ≤ a)
    (hstart : (x.1 k₀).val = a) (j : ℕ) (hj : j ≤ p - 1 - a) :
    (x.1 (k₀ + (j : ℤ))).val = a + j := by
  induction j with
  | zero => simpa using hstart
  | succ j ih =>
    have hj_le : j ≤ p - 1 - a := Nat.le_of_succ_le hj
    have hprev : (x.1 (k₀ + (j : ℤ))).val = a + j := ih hj_le
    have hedge := x.2 (k₀ + (j : ℤ))
    rw [twoLoopEdge_iff] at hedge
    rcases hedge with ⟨_, _, h1 | h2 | h3 | h4 | h5⟩
    · have hstep : (x.1 (k₀ + (j : ℤ) + 1)).val = a + j + 1 := by omega
      have hk : k₀ + ((j + 1 : ℕ) : ℤ) = k₀ + (j : ℤ) + 1 := by omega
      rwa [hk, ← add_assoc]
    · omega
    · omega
    · omega
    · omega

private lemma twoLoop_loop2_progress {p q : ℕ}
    (x : TwoLoopShift p q) (k₀ : ℤ) {a : ℕ} (ha1 : p ≤ a)
    (hstart : (x.1 k₀).val = a) (j : ℕ) (hj : j ≤ p + q - 2 - a) :
    (x.1 (k₀ + (j : ℤ))).val = a + j := by
  induction j with
  | zero => simpa using hstart
  | succ j ih =>
    have hj_le : j ≤ p + q - 2 - a := Nat.le_of_succ_le hj
    have hprev : (x.1 (k₀ + (j : ℤ))).val = a + j := ih hj_le
    have hedge := x.2 (k₀ + (j : ℤ))
    rw [twoLoopEdge_iff] at hedge
    rcases hedge with ⟨_, _, h1 | h2 | h3 | h4 | h5⟩
    · omega
    · omega
    · omega
    · have hstep : (x.1 (k₀ + (j : ℤ) + 1)).val = a + j + 1 := by omega
      have hk : k₀ + ((j + 1 : ℕ) : ℤ) = k₀ + (j : ℤ) + 1 := by omega
      rwa [hk, ← add_assoc]
    · omega

private lemma twoLoop_exists_visit_zero {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (x : TwoLoopShift p q) : ∃ k₀ : ℤ, (x.1 k₀).val = 0 := by
  have hlt : (x.1 0).val < p + q - 1 := (x.1 0).isLt
  set a := (x.1 0).val
  by_cases ha0 : a = 0
  · exact ⟨0, ha0⟩
  · by_cases hap : a ≤ p - 1
    · have hreach := twoLoop_loop1_progress hp x 0 (by omega) rfl (p - 1 - a) le_rfl
      have hedge := x.2 (0 + ((p - 1 - a : ℕ) : ℤ))
      rw [twoLoopEdge_iff] at hedge
      rcases hedge with ⟨_, _, h1 | h2 | h3 | h4 | h5⟩ <;> try omega
      exact ⟨0 + ((p - 1 - a : ℕ) : ℤ) + 1, h2.2⟩
    · have hreach := twoLoop_loop2_progress x 0 (by omega) rfl (p + q - 2 - a) le_rfl
      have hedge := x.2 (0 + ((p + q - 2 - a : ℕ) : ℤ))
      rw [twoLoopEdge_iff] at hedge
      rcases hedge with ⟨_, _, h1 | h2 | h3 | h4 | h5⟩ <;> try omega
      exact ⟨0 + ((p + q - 2 - a : ℕ) : ℤ) + 1, h5.2⟩

private lemma twoLoop_return_ge_min {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (x : TwoLoopShift p q) (k₀ : ℤ) (hk₀ : (x.1 k₀).val = 0)
    {m : ℕ} (hm : 1 ≤ m) (hret : (x.1 (k₀ + (m : ℤ))).val = 0) :
    min p q ≤ m := by
  have hedge := x.2 k₀
  rw [twoLoopEdge_iff] at hedge
  rcases hedge with ⟨_, _, h1 | h2 | h3 | h4 | h5⟩
  · have hk1 : (x.1 (k₀ + 1)).val = 1 := by omega
    have hnonzero : ∀ j : ℕ, 1 ≤ j → j < p → (x.1 (k₀ + (j : ℤ))).val ≠ 0 := by
      intro j hj1 hjp
      have hprog := twoLoop_loop1_progress hp x (k₀ + 1) le_rfl hk1 (j - 1) (by omega)
      have hk : k₀ + 1 + ((j - 1 : ℕ) : ℤ) = k₀ + (j : ℤ) := by omega
      rw [hk] at hprog
      omega
    by_contra hlt
    exact hnonzero m hm (by omega) hret
  · omega
  · have hk1 : (x.1 (k₀ + 1)).val = p := h3.2
    have hnonzero : ∀ j : ℕ, 1 ≤ j → j < q → (x.1 (k₀ + (j : ℤ))).val ≠ 0 := by
      intro j hj1 hjq
      have hprog := twoLoop_loop2_progress x (k₀ + 1) le_rfl hk1 (j - 1) (by omega)
      have hk : k₀ + 1 + ((j - 1 : ℕ) : ℤ) = k₀ + (j : ℤ) := by omega
      rw [hk] at hprog
      omega
    by_contra hlt
    exact hnonzero m hm (by omega) hret
  · omega
  · omega

/-- Every periodic point of `twoLoopShiftHomeo p q` with positive period `m ≥ 1` has period at
least `min p q`. -/
theorem twoLoopShiftHomeo_min_le_period {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (_hpq : Nat.Coprime p q) (x : TwoLoopShift p q) {m : ℕ} (hm : 1 ≤ m)
    (hper : (twoLoopShiftHomeo p q ^ (m : ℤ)) x = x) :
    min p q ≤ m := by
  obtain ⟨k₀, hk₀⟩ := twoLoop_exists_visit_zero hp hq x
  have hret : (x.1 (k₀ + (m : ℤ))).val = 0 := by
    have hev := congrArg (fun y : TwoLoopShift p q ↦ (y.1 k₀).val) hper
    simpa only [twoLoopShiftHomeo_zpow_apply, hk₀] using hev
  exact twoLoop_return_ge_min hp hq x k₀ hk₀ hm hret

end TwoLoopPeriodBound

/-! ### Countable product system without periodic points -/

section PeriodicFreeProduct

/-- Countable product space $X = \prod_{n \in \mathbb{N}} X_{(p_n, p_{n+1})}$. -/
abbrev PeriodicFreeProductSpace (p : ℕ → ℕ) : Type :=
  ∀ n : ℕ, TwoLoopShift (p n) (p (n + 1))

private lemma periodicFreeProductDist_term_nonneg {p : ℕ → ℕ}
    (x y : PeriodicFreeProductSpace p) (n : ℕ) :
    0 ≤ dist (x n) (y n) / (2 : ℝ) ^ (n + 1) :=
  div_nonneg dist_nonneg (pow_nonneg (by norm_num) _)

private lemma periodicFreeProductDist_term_le {p : ℕ → ℕ}
    (x y : PeriodicFreeProductSpace p) (n : ℕ) :
    dist (x n) (y n) / (2 : ℝ) ^ (n + 1) ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
  calc dist (x n) (y n) / (2 : ℝ) ^ (n + 1)
      ≤ 3 / (2 : ℝ) ^ (n + 1) :=
        div_le_div_of_nonneg_right (dist_twoLoopShift_le_three (x n) (y n))
          (pow_nonneg (by norm_num) _)
    _ = (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
        rw [pow_succ', one_div_pow, div_eq_mul_inv, mul_inv, one_div]; ring

private lemma summable_periodicFreeProductDist_term {p : ℕ → ℕ}
    (x y : PeriodicFreeProductSpace p) :
    Summable (fun n : ℕ ↦ dist (x n) (y n) / (2 : ℝ) ^ (n + 1)) :=
  (summable_geometric_two.mul_left (3 / 2 : ℝ)).of_nonneg_of_le
    (periodicFreeProductDist_term_nonneg x y) (periodicFreeProductDist_term_le x y)

/-- Weighted product distance $d(x, y) = \sum_{n=0}^{\infty} d_n(x_n, y_n) / 2^{n+1}$ on
`PeriodicFreeProductSpace p`. -/
noncomputable def periodicFreeProductDist {p : ℕ → ℕ}
    (x y : PeriodicFreeProductSpace p) : ℝ :=
  ∑' n : ℕ, dist (x n) (y n) / (2 : ℝ) ^ (n + 1)

/-- Definitional unfolding of `periodicFreeProductDist`. -/
lemma periodicFreeProductDist_def {p : ℕ → ℕ} (x y : PeriodicFreeProductSpace p) :
    periodicFreeProductDist x y = ∑' n : ℕ, dist (x n) (y n) / (2 : ℝ) ^ (n + 1) := rfl

/-- Auxiliary metric space structure on `PeriodicFreeProductSpace p` prior to replacing its
topology with `Pi.topologicalSpace`. -/
@[instance_reducible]
noncomputable def rawMetricSpacePeriodicFreeProductSpace (p : ℕ → ℕ) :
    MetricSpace (PeriodicFreeProductSpace p) where
  dist := periodicFreeProductDist
  dist_self x := by
    simp [periodicFreeProductDist_def]
  dist_comm x y := by
    simp only [periodicFreeProductDist_def, dist_comm]
  dist_triangle x y z := by
    simp only [periodicFreeProductDist_def]
    have hle : ∀ n : ℕ,
        dist (x n) (z n) / (2 : ℝ) ^ (n + 1) ≤
          dist (x n) (y n) / (2 : ℝ) ^ (n + 1) + dist (y n) (z n) / (2 : ℝ) ^ (n + 1) :=
      fun n ↦ by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (dist_triangle (x n) (y n) (z n))
          (pow_nonneg (by norm_num) _)
    exact ((summable_periodicFreeProductDist_term x z).tsum_le_tsum hle
      ((summable_periodicFreeProductDist_term x y).add
        (summable_periodicFreeProductDist_term y z))).trans_eq
      ((summable_periodicFreeProductDist_term x y).tsum_add
        (summable_periodicFreeProductDist_term y z))
  eq_of_dist_eq_zero {x y} hxy := by
    rw [periodicFreeProductDist_def] at hxy
    funext n
    have hle : dist (x n) (y n) / (2 : ℝ) ^ (n + 1) ≤ 0 :=
      ((summable_periodicFreeProductDist_term x y).le_tsum n fun j _ ↦
        periodicFreeProductDist_term_nonneg x y j).trans_eq hxy
    have hzero : dist (x n) (y n) / (2 : ℝ) ^ (n + 1) = 0 :=
      le_antisymm hle (periodicFreeProductDist_term_nonneg x y n)
    have hpos : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have hd : dist (x n) (y n) = 0 := (div_eq_zero_iff.mp hzero).resolve_right hpos
    exact eq_of_dist_eq_zero hd

/-- The metric topology of `rawMetricSpacePeriodicFreeProductSpace p` coincides with
`Pi.topologicalSpace`. -/
theorem topology_eq_rawMetricSpacePeriodicFreeProductSpace (p : ℕ → ℕ) :
    (Pi.topologicalSpace : TopologicalSpace (PeriodicFreeProductSpace p)) =
      (rawMetricSpacePeriodicFreeProductSpace
        p).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let tPi : TopologicalSpace (PeriodicFreeProductSpace p) := Pi.topologicalSpace
  refine TopologicalSpace.ext_nhds fun x ↦ le_antisymm ?_ ?_
  · intro V hV
    rw [@Metric.mem_nhds_iff (PeriodicFreeProductSpace p)
      (rawMetricSpacePeriodicFreeProductSpace p).toPseudoMetricSpace] at hV
    obtain ⟨ε, hε, hball⟩ := hV
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (3 : ℝ) / (2 : ℝ) ^ N < ε / 2 := by
      have htend : Tendsto (fun N : ℕ ↦ (3 : ℝ) * (1 / 2 : ℝ) ^ N) atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (3 : ℝ)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds (half_pos hε)))
      refine ⟨N, ?_⟩
      have h0 := hN N le_rfl
      rwa [one_div_pow, ← div_eq_mul_one_div] at h0
    let δ : ℝ := ε / (2 * (N + 1 : ℝ))
    have hδ : 0 < δ := by positivity
    let U : Set (PeriodicFreeProductSpace p) :=
      Set.pi (↑(Finset.range N)) (fun n ↦ Metric.ball (x n) δ)
    have hU : @IsOpen (PeriodicFreeProductSpace p) Pi.topologicalSpace U :=
      @isOpen_set_pi ℕ (fun n ↦ TwoLoopShift (p n) (p (n + 1)))
        (fun _ ↦ instTopologicalSpaceSubtype) (Finset.range N)
        (fun n ↦ Metric.ball (x n) δ) (Finset.finite_toSet _)
        (fun _ _ ↦ Metric.isOpen_ball)
    have hxU : x ∈ U := fun _ _ ↦ Metric.mem_ball_self hδ
    have hUnhds : U ∈ @nhds (PeriodicFreeProductSpace p) tPi x :=
      hU.mem_nhds hxU
    refine Filter.mem_of_superset hUnhds fun y hy ↦ hball ?_
    have hf : Summable (fun n : ℕ ↦ dist (y n) (x n) / (2 : ℝ) ^ (n + 1)) :=
      summable_periodicFreeProductDist_term y x
    have hsplit : ∑' n : ℕ, dist (y n) (x n) / (2 : ℝ) ^ (n + 1) =
        (∑ n ∈ Finset.range N, dist (y n) (x n) / (2 : ℝ) ^ (n + 1)) +
          ∑' k : ℕ, dist (y (k + N)) (x (k + N)) / (2 : ℝ) ^ (k + N + 1) :=
      (hf.sum_add_tsum_nat_add N).symm
    have hpart : (∑ n ∈ Finset.range N, dist (y n) (x n) / (2 : ℝ) ^ (n + 1)) ≤
        (N : ℝ) * δ := by
      calc ∑ n ∈ Finset.range N, dist (y n) (x n) / (2 : ℝ) ^ (n + 1)
          ≤ ∑ _ ∈ Finset.range N, δ := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hyn : dist (y n) (x n) < δ := Metric.mem_ball.mp (hy n (Finset.mem_coe.mpr hn))
            calc dist (y n) (x n) / (2 : ℝ) ^ (n + 1)
                ≤ dist (y n) (x n) / 1 :=
                  div_le_div_of_nonneg_left dist_nonneg zero_lt_one (one_le_pow₀ (by norm_num))
              _ = dist (y n) (x n) := div_one _
              _ ≤ δ := hyn.le
        _ = (N : ℝ) * δ := by simp
    have hNδ : (N : ℝ) * δ < ε / 2 := by
      dsimp only [δ]
      have hN1 : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have htail : (∑' k : ℕ, dist (y (k + N)) (x (k + N)) / (2 : ℝ) ^ (k + N + 1)) ≤
        (3 : ℝ) / (2 : ℝ) ^ N := by
      have hs : Summable (fun k : ℕ ↦ (3 : ℝ) * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k) :=
        summable_geometric_two.mul_left _
      have hle : ∀ k : ℕ, dist (y (k + N)) (x (k + N)) / (2 : ℝ) ^ (k + N + 1) ≤
          (3 : ℝ) * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := fun k ↦ by
        calc dist (y (k + N)) (x (k + N)) / (2 : ℝ) ^ (k + N + 1)
            ≤ 3 / (2 : ℝ) ^ (k + N + 1) :=
              div_le_div_of_nonneg_right (dist_twoLoopShift_le_three _ _)
                (pow_nonneg (by norm_num) _)
          _ = (3 : ℝ) * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := by
              rw [show k + N + 1 = (N + 1) + k by omega, pow_add, one_div_pow, one_div_pow,
                div_eq_mul_inv, mul_inv]
              ring
      calc ∑' k : ℕ, dist (y (k + N)) (x (k + N)) / (2 : ℝ) ^ (k + N + 1)
          ≤ ∑' k : ℕ, (3 : ℝ) * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k :=
            (hf.comp_injective (add_left_injective N)).tsum_le_tsum hle hs
        _ = (3 : ℝ) * (1 / 2 : ℝ) ^ (N + 1) * 2 := by
            rw [summable_geometric_two.tsum_mul_left, tsum_geometric_two]
        _ = (3 : ℝ) / (2 : ℝ) ^ N := by
            rw [one_div_pow, pow_succ]; field_simp
    change @dist (PeriodicFreeProductSpace p)
      (rawMetricSpacePeriodicFreeProductSpace p).toDist y x < ε
    have hdist : @dist (PeriodicFreeProductSpace p)
        (rawMetricSpacePeriodicFreeProductSpace p).toDist y x =
        ∑' n : ℕ, dist (y n) (x n) / (2 : ℝ) ^ (n + 1) := rfl
    linarith
  · intro W hW
    change W ∈ @nhds (PeriodicFreeProductSpace p) tPi x at hW
    have htend_pi : Tendsto (fun y : PeriodicFreeProductSpace p ↦ y)
        (@nhds (PeriodicFreeProductSpace p)
          (rawMetricSpacePeriodicFreeProductSpace
            p).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace x)
        (@nhds (PeriodicFreeProductSpace p) tPi x) := by
      rw [tendsto_pi_nhds]
      intro n
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ := ε / (2 : ℝ) ^ (n + 1)
      have hδ : 0 < δ := by positivity
      refine Filter.eventually_of_mem
        (@Metric.ball_mem_nhds _
          (rawMetricSpacePeriodicFreeProductSpace p).toPseudoMetricSpace x δ hδ)
        fun y hy ↦ ?_
      have hyd : @dist (PeriodicFreeProductSpace p)
          (rawMetricSpacePeriodicFreeProductSpace p).toDist y x < δ := hy
      have hterm : dist (y n) (x n) / (2 : ℝ) ^ (n + 1) ≤
          @dist (PeriodicFreeProductSpace p)
            (rawMetricSpacePeriodicFreeProductSpace p).toDist y x :=
        (summable_periodicFreeProductDist_term y x).le_tsum n fun j _ ↦
          periodicFreeProductDist_term_nonneg y x j
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hlt : dist (y n) (x n) / (2 : ℝ) ^ (n + 1) < ε / (2 : ℝ) ^ (n + 1) :=
        hterm.trans_lt hyd
      exact (div_lt_div_iff_of_pos_right hpos).mp hlt
    exact htend_pi hW

/-- Metric space structure on `PeriodicFreeProductSpace p` with weighted $2^{-(n+1)}$ metric whose
induced topology agrees definitionally with `Pi.topologicalSpace`. -/
noncomputable instance instMetricSpacePeriodicFreeProductSpace (p : ℕ → ℕ) :
    MetricSpace (PeriodicFreeProductSpace p) :=
  (rawMetricSpacePeriodicFreeProductSpace p).replaceTopology
    (topology_eq_rawMetricSpacePeriodicFreeProductSpace p)

/-- Distance formula on `PeriodicFreeProductSpace p`. -/
@[simp, grind =]
lemma dist_periodicFreeProductSpace_eq {p : ℕ → ℕ} (x y : PeriodicFreeProductSpace p) :
    dist x y = ∑' n : ℕ, dist (x n) (y n) / (2 : ℝ) ^ (n + 1) := rfl

/-- Product shift homeomorphism $F = \prod_{n \in \mathbb{N}} \sigma_n$ on
`PeriodicFreeProductSpace p`. -/
def periodicFreeProductHomeo (p : ℕ → ℕ) :
    PeriodicFreeProductSpace p ≃ₜ PeriodicFreeProductSpace p :=
  Homeomorph.piCongrRight fun n ↦ twoLoopShiftHomeo (p n) (p (n + 1))

/-- Coordinatewise action of `periodicFreeProductHomeo`. -/
@[simp, grind =]
lemma periodicFreeProductHomeo_apply {p : ℕ → ℕ} (x : PeriodicFreeProductSpace p) (n : ℕ) :
    periodicFreeProductHomeo p x n = twoLoopShiftHomeo (p n) (p (n + 1)) (x n) := rfl

/-- Coordinatewise action of `(periodicFreeProductHomeo p).symm`. -/
@[simp, grind =]
lemma periodicFreeProductHomeo_symm_apply {p : ℕ → ℕ} (x : PeriodicFreeProductSpace p) (n : ℕ) :
    (periodicFreeProductHomeo p).symm x n = (twoLoopShiftHomeo (p n) (p (n + 1))).symm (x n) := rfl

private lemma periodicFreeProductHomeo_iterate_apply {p : ℕ → ℕ} (m : ℕ)
    (x : PeriodicFreeProductSpace p) (n : ℕ) :
    ((⇑(periodicFreeProductHomeo p))^[m] x) n =
      (⇑(twoLoopShiftHomeo (p n) (p (n + 1))))^[m] (x n) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', periodicFreeProductHomeo_apply, ih,
      Function.iterate_succ_apply']

private lemma periodicFreeProductHomeo_symm_iterate_apply {p : ℕ → ℕ} (m : ℕ)
    (x : PeriodicFreeProductSpace p) (n : ℕ) :
    ((⇑(periodicFreeProductHomeo p).symm)^[m] x) n =
      (⇑(twoLoopShiftHomeo (p n) (p (n + 1))).symm)^[m] (x n) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', periodicFreeProductHomeo_symm_apply, ih,
      Function.iterate_succ_apply']

/-- Coordinatewise action of any integer power `periodicFreeProductHomeo p ^ k`. -/
@[simp]
lemma periodicFreeProductHomeo_zpow_apply {p : ℕ → ℕ} (k : ℤ)
    (x : PeriodicFreeProductSpace p) (n : ℕ) :
    ((periodicFreeProductHomeo p ^ k) x) n =
      (twoLoopShiftHomeo (p n) (p (n + 1)) ^ k) (x n) := by
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate, periodicFreeProductHomeo_iterate_apply]
  | negSucc m =>
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [hneg, ← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate,
      periodicFreeProductHomeo_symm_iterate_apply]

/-- For any strictly increasing sequence of primes, `periodicFreeProductHomeo p` has no periodic
points of positive period. -/
theorem periodicFreeProductHomeo_no_periodicPts {p : ℕ → ℕ}
    (hp_prime : ∀ n, (p n).Prime) (hp_mono : StrictMono p)
    (x : PeriodicFreeProductSpace p) {m : ℕ} (hm : 1 ≤ m) :
    (periodicFreeProductHomeo p ^ (m : ℤ)) x ≠ x := by
  intro hper
  let n : ℕ := m + 1
  have hp1 : 2 ≤ p n := (hp_prime n).two_le
  have hp2 : 2 ≤ p (n + 1) := (hp_prime (n + 1)).two_le
  have hlt : p n < p (n + 1) := hp_mono (Nat.lt_succ_self n)
  have hcop : Nat.Coprime (p n) (p (n + 1)) :=
    (Nat.coprime_primes (hp_prime n) (hp_prime (n + 1))).mpr hlt.ne
  have hcoord : (twoLoopShiftHomeo (p n) (p (n + 1)) ^ (m : ℤ)) (x n) = x n := by
    have h := congrFun hper n
    simpa only [periodicFreeProductHomeo_zpow_apply] using h
  have hmin : min (p n) (p (n + 1)) ≤ m :=
    twoLoopShiftHomeo_min_le_period hp1 hp2 hcop (x n) hm hcoord
  have hge : m + 1 ≤ p n := hp_mono.id_le n
  omega

end PeriodicFreeProduct

/-! ### Failure of asymptotic expansiveness and uniform asymptotic contraction -/

section CounterexampleSequences

private def periodicLoop1Raw (P Q : ℕ) (hP : 2 ≤ P) (hQ : 2 ≤ Q) (k : ℤ) : Fin (P + Q - 1) :=
  ⟨(k % (P : ℤ)).toNat, by
    have hP_pos : (0 : ℤ) < P := by omega
    have hnonneg : 0 ≤ k % (P : ℤ) := Int.emod_nonneg k hP_pos.ne'
    have hlt : k % (P : ℤ) < P := Int.emod_lt_of_pos k hP_pos
    omega⟩

private lemma periodicLoop1Raw_val {P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q) (k : ℤ) :
    (periodicLoop1Raw P Q hP hQ k).val = (k % (P : ℤ)).toNat := rfl

private lemma periodicLoop1Raw_nat_shift_val {P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q)
    (i j : ℕ) :
    (periodicLoop1Raw P Q hP hQ ((i * P : ℤ) + (j : ℤ))).val = j % P := by
  rw [periodicLoop1Raw_val]
  have hmod : ((i * P : ℤ) + (j : ℤ)) % (P : ℤ) = ((j % P : ℕ) : ℤ) := by
    have h1 : (i * P : ℤ) = (P : ℤ) * (i : ℤ) := by ring
    rw [h1, Int.mul_add_emod_self_left, Int.natCast_emod]
  rw [hmod, Int.toNat_natCast]

private lemma periodicLoop1Raw_mem {P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q) :
    periodicLoop1Raw P Q hP hQ ∈ twoLoopSubshiftSet P Q := by
  intro k
  rw [twoLoopEdge_iff]
  refine ⟨hP, hQ, ?_⟩
  dsimp only [periodicLoop1Raw]
  have hP_pos : (0 : ℤ) < P := by omega
  have h0 : 0 ≤ k % (P : ℤ) := Int.emod_nonneg k hP_pos.ne'
  have hlt : k % (P : ℤ) < P := Int.emod_lt_of_pos k hP_pos
  have hu : ((k % (P : ℤ)).toNat : ℤ) = k % (P : ℤ) := Int.toNat_of_nonneg h0
  by_cases hlast : (k % (P : ℤ)).toNat = P - 1
  · right; left
    refine ⟨hlast, ?_⟩
    have hrem : k % (P : ℤ) = (P : ℤ) - 1 := by omega
    have hmod1 : (k + 1) % (P : ℤ) = 0 := by
      have h1 : k + 1 = (P : ℤ) * (k / (P : ℤ) + 1) := by
        have hdiv := Int.emod_add_mul_ediv k (P : ℤ)
        linarith
      rw [h1, Int.mul_emod_right]
    rw [hmod1]; rfl
  · left
    refine ⟨by omega, ?_⟩
    have hmod1 : (k + 1) % (P : ℤ) = k % (P : ℤ) + 1 := by
      have hdiv := Int.emod_add_mul_ediv k (P : ℤ)
      have h1 : k + 1 = (k % (P : ℤ) + 1) + (P : ℤ) * (k / (P : ℤ)) := by linarith
      rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod1]
    omega

private def periodicLoop1Seq (P Q : ℕ) (hP : 2 ≤ P) (hQ : 2 ≤ Q) : TwoLoopShift P Q :=
  ⟨periodicLoop1Raw P Q hP hQ, periodicLoop1Raw_mem hP hQ⟩

private def perturbedLoopRaw (P Q : ℕ) (hP : 2 ≤ P) (hQ : 2 ≤ Q) (i : ℕ) (k : ℤ) :
    Fin (P + Q - 1) :=
  if k ≤ (i * P : ℤ) then
    periodicLoop1Raw P Q hP hQ k
  else if k < (i * P : ℤ) + ((P * Q : ℕ) : ℤ) then
    let j : ℕ := (k - (i * P : ℤ)).toNat
    if j % Q = 0 then
      ⟨0, by omega⟩
    else
      ⟨P + j % Q - 1, by
        have hmod_lt : j % Q < Q := Nat.mod_lt j (by omega)
        omega⟩
  else
    periodicLoop1Raw P Q hP hQ k

private lemma perturbedLoopRaw_eq_of_le {P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q) (i : ℕ)
    {k : ℤ} (hk : k ≤ (i * P : ℤ)) :
    perturbedLoopRaw P Q hP hQ i k = periodicLoop1Raw P Q hP hQ k := by
  dsimp only [perturbedLoopRaw]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

private lemma perturbedLoopRaw_eq_of_ge {P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q) (i : ℕ)
    {k : ℤ} (hk : (i * P : ℤ) + ((P * Q : ℕ) : ℤ) ≤ k) :
    perturbedLoopRaw P Q hP hQ i k = periodicLoop1Raw P Q hP hQ k := by
  dsimp only [perturbedLoopRaw]
  have hPQ : 1 ≤ P * Q := Nat.mul_pos (by omega) (by omega)
  have h1 : ¬ k ≤ (i * P : ℤ) := by omega
  have h2 : ¬ k < (i * P : ℤ) + ((P * Q : ℕ) : ℤ) := not_lt_of_ge hk
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]

private lemma perturbedLoopRaw_val_of_mid {P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q) (i : ℕ)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ P * Q - 1) :
    (perturbedLoopRaw P Q hP hQ i ((i * P : ℤ) + (j : ℤ))).val =
      if j % Q = 0 then 0 else P + j % Q - 1 := by
  dsimp only [perturbedLoopRaw]
  have hPQ : 4 ≤ P * Q := Nat.mul_le_mul hP hQ
  have h1 : ¬ ((i * P : ℤ) + (j : ℤ) ≤ (i * P : ℤ)) := by omega
  have h2 : (i * P : ℤ) + (j : ℤ) < (i * P : ℤ) + ((P * Q : ℕ) : ℤ) := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
  have hj_eq : (((i * P : ℤ) + (j : ℤ)) - (i * P : ℤ)).toNat = j := by
    have hsub : ((i * P : ℤ) + (j : ℤ)) - (i * P : ℤ) = (j : ℤ) := by ring
    rw [hsub, Int.toNat_natCast]
  split_ifs with hmod₁ hmod₂ hmod₂
  · rfl
  · rw [hj_eq] at hmod₁; exact absurd hmod₁ hmod₂
  · rw [hj_eq] at hmod₁; exact absurd hmod₂ hmod₁
  · dsimp only; rw [hj_eq]

private lemma perturbedLoopRaw_mem {P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q) (i : ℕ) :
    perturbedLoopRaw P Q hP hQ i ∈ twoLoopSubshiftSet P Q := by
  intro k
  have hPQ : 4 ≤ P * Q := Nat.mul_le_mul hP hQ
  by_cases hk1 : k < (i * P : ℤ)
  · rw [perturbedLoopRaw_eq_of_le hP hQ i hk1.le,
      perturbedLoopRaw_eq_of_le hP hQ i (by omega)]
    exact periodicLoop1Raw_mem hP hQ k
  · by_cases hk2 : k = (i * P : ℤ)
    · rw [hk2, perturbedLoopRaw_eq_of_le hP hQ i le_rfl, twoLoopEdge_iff]
      refine ⟨hP, hQ, ?_⟩
      right; right; left
      have hu : (periodicLoop1Raw P Q hP hQ (i * P : ℤ)).val = 0 := by
        simpa using periodicLoop1Raw_nat_shift_val hP hQ i 0
      have hv : (perturbedLoopRaw P Q hP hQ i ((i * P : ℤ) + 1)).val = P := by
        have hv1 := perturbedLoopRaw_val_of_mid hP hQ i (j := 1) le_rfl (by omega)
        have hmod : 1 % Q = 1 := Nat.mod_eq_of_lt (by omega)
        rw [Nat.cast_one, hmod, ite_eq_right_iff.mpr (by omega)] at hv1
        omega
      exact ⟨hu, hv⟩
    · by_cases hk3 : (i * P : ℤ) + ((P * Q : ℕ) : ℤ) ≤ k
      · rw [perturbedLoopRaw_eq_of_ge hP hQ i hk3,
          perturbedLoopRaw_eq_of_ge hP hQ i (by omega)]
        exact periodicLoop1Raw_mem hP hQ k
      · set j : ℕ := (k - (i * P : ℤ)).toNat
        have hj1 : 1 ≤ j := by omega
        have hj2 : j ≤ P * Q - 1 := by omega
        have hkj : k = (i * P : ℤ) + (j : ℤ) := by omega
        have hval_k := perturbedLoopRaw_val_of_mid hP hQ i hj1 hj2
        rw [← hkj] at hval_k
        rw [twoLoopEdge_iff]
        refine ⟨hP, hQ, ?_⟩
        by_cases hlast : j = P * Q - 1
        · right; right; right; right
          have hk_next : k + 1 = ((i + Q) * P : ℤ) := by
            have h1 : ((i + Q) * P : ℤ) = (i * P : ℤ) + ((P * Q : ℕ) : ℤ) := by
              push_cast; ring
            omega
          have hge : (i * P : ℤ) + ((P * Q : ℕ) : ℤ) ≤ ((i + Q) * P : ℤ) := by
            have h1 : ((i + Q) * P : ℤ) = (i * P : ℤ) + ((P * Q : ℕ) : ℤ) := by
              push_cast; ring
            omega
          rw [hk_next, perturbedLoopRaw_eq_of_ge hP hQ i hge]
          have hmod_last : j % Q = Q - 1 := by
            have hsub : j + 1 = P * Q := by omega
            have hmod0 : (j + 1) % Q = 0 := by
              rw [hsub, Nat.mul_mod_left]
            have hltQ : j % Q < Q := Nat.mod_lt j (by omega)
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < Q)] at hmod0
            by_cases hlt : j % Q + 1 < Q
            · rw [Nat.mod_eq_of_lt hlt] at hmod0; omega
            · omega
          have hu : (perturbedLoopRaw P Q hP hQ i k).val = P + Q - 2 := by
            split_ifs at hval_k <;> omega
          have hv : (periodicLoop1Raw P Q hP hQ ((i + Q) * P : ℤ)).val = 0 := by
            simpa using periodicLoop1Raw_nat_shift_val hP hQ (i + Q) 0
          exact ⟨hu, hv⟩
        · have hj1_le : j + 1 ≤ P * Q - 1 := by omega
          have hval_next := perturbedLoopRaw_val_of_mid hP hQ i (by omega) hj1_le
          have hk1_eq : (i * P : ℤ) + ((j + 1 : ℕ) : ℤ) = k + 1 := by omega
          rw [hk1_eq] at hval_next
          have hltQ : j % Q < Q := Nat.mod_lt j (by omega)
          by_cases hmod0 : j % Q = 0
          · right; right; left
            have hmod_next : (j + 1) % Q = 1 := by
              rw [Nat.add_mod, hmod0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            split_ifs at hval_k hval_next <;> omega
          · by_cases hmod_last : j % Q = Q - 1
            · right; right; right; right
              have hmod_next : (j + 1) % Q = 0 := by
                rw [Nat.add_mod, hmod_last, Nat.mod_eq_of_lt (by omega : 1 < Q)]
                have hQ_eq : Q - 1 + 1 = Q := by omega
                rw [hQ_eq, Nat.mod_self]
              split_ifs at hval_k hval_next
              omega
            · right; right; right; left
              have hmod_next : (j + 1) % Q = j % Q + 1 := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < Q), Nat.mod_eq_of_lt (by omega)]
              split_ifs at hval_k hval_next with h1
              · omega
              · rw [hval_k, hval_next, hmod_next]
                omega

private def perturbedLoopSeq (P Q : ℕ) (hP : 2 ≤ P) (hQ : 2 ≤ Q) (i : ℕ) :
    TwoLoopShift P Q :=
  ⟨perturbedLoopRaw P Q hP hQ i, perturbedLoopRaw_mem hP hQ i⟩

private lemma perturbedLoopSeq_ne_iff {P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q)
    (hcop : Nat.Coprime P Q) (i : ℕ) (k : ℤ) :
    (periodicLoop1Seq P Q hP hQ).1 k ≠ (perturbedLoopSeq P Q hP hQ i).1 k ↔
      k ∈ (Finset.Icc 1 (P * Q - 1)).image (fun j : ℕ ↦ (i * P : ℤ) + (j : ℤ)) := by
  have hPQ : 4 ≤ P * Q := Nat.mul_le_mul hP hQ
  constructor
  · intro hne
    by_cases hk1 : k ≤ (i * P : ℤ)
    · exact absurd (perturbedLoopRaw_eq_of_le hP hQ i hk1).symm hne
    · by_cases hk2 : (i * P : ℤ) + ((P * Q : ℕ) : ℤ) ≤ k
      · exact absurd (perturbedLoopRaw_eq_of_ge hP hQ i hk2).symm hne
      · refine Finset.mem_image.mpr ⟨(k - (i * P : ℤ)).toNat, ?_, by omega⟩
        rw [Finset.mem_Icc]
        omega
  · intro hmem
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_Icc] at hj
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [periodicLoop1Seq, perturbedLoopSeq] at hval
    rw [periodicLoop1Raw_nat_shift_val hP hQ i j,
      perturbedLoopRaw_val_of_mid hP hQ i hj.1 hj.2] at hval
    by_cases hmodQ : j % Q = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmodQ h)] at hval
      have hQdvd : Q ∣ j := Nat.dvd_of_mod_eq_zero hmodQ
      have hPdvd : P ∣ j := Nat.dvd_of_mod_eq_zero hval
      have hPQdvd : P * Q ∣ j := hcop.mul_dvd_of_dvd_of_dvd hPdvd hQdvd
      have hle : P * Q ≤ j := Nat.le_of_dvd (by omega) hPQdvd
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmodQ)] at hval
      have hltP : j % P < P := Nat.mod_lt j (by omega)
      omega

private lemma dist_zpow_periodicLoop1_perturbedLoop {P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q)
    (hcop : Nat.Coprime P Q) (i : ℕ) (m : ℤ) :
    dist ((twoLoopShiftHomeo P Q ^ m) (periodicLoop1Seq P Q hP hQ))
      ((twoLoopShiftHomeo P Q ^ m) (perturbedLoopSeq P Q hP hQ i)) =
      ∑ j ∈ Finset.Icc 1 (P * Q - 1),
        (1 / 2 : ℝ) ^ ((i * P : ℤ) + (j : ℤ) - m).natAbs := by
  rw [dist_twoLoopShift_eq]
  let S : Finset ℤ :=
    (Finset.Icc 1 (P * Q - 1)).image (fun j : ℕ ↦ (i * P : ℤ) + (j : ℤ) - m)
  have hsupp : ∀ k : ℤ, k ∉ S →
      (if ((twoLoopShiftHomeo P Q ^ m) (periodicLoop1Seq P Q hP hQ)).1 k =
        ((twoLoopShiftHomeo P Q ^ m) (perturbedLoopSeq P Q hP hQ i)).1 k
      then (0 : ℝ) else 1) / (2 : ℝ) ^ k.natAbs = 0 := by
    intro k hk
    rw [twoLoopShiftHomeo_zpow_apply, twoLoopShiftHomeo_zpow_apply]
    have heq : (periodicLoop1Seq P Q hP hQ).1 (k + m) =
        (perturbedLoopSeq P Q hP hQ i).1 (k + m) := by
      by_contra hne
      have hmem := (perturbedLoopSeq_ne_iff hP hQ hcop i (k + m)).mp hne
      obtain ⟨j, hj, hkj⟩ := Finset.mem_image.mp hmem
      exact hk (Finset.mem_image.mpr ⟨j, hj, by omega⟩)
    simp [heq]
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [twoLoopShiftHomeo_zpow_apply, twoLoopShiftHomeo_zpow_apply]
  have hne : (periodicLoop1Seq P Q hP hQ).1 ((i * P : ℤ) + (j : ℤ) - m + m) ≠
      (perturbedLoopSeq P Q hP hQ i).1 ((i * P : ℤ) + (j : ℤ) - m + m) := by
    have hk : (i * P : ℤ) + (j : ℤ) - m + m = (i * P : ℤ) + (j : ℤ) := by omega
    rw [hk, perturbedLoopSeq_ne_iff hP hQ hcop]
    exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), one_div_pow, one_div]

private noncomputable def basePeriodicProductPoint (p : ℕ → ℕ)
    (hp_prime : ∀ n, (p n).Prime) : PeriodicFreeProductSpace p :=
  fun n ↦ periodicLoop1Seq (p n) (p (n + 1)) (hp_prime n).two_le (hp_prime (n + 1)).two_le

private noncomputable def perturbedProductPoint (p : ℕ → ℕ)
    (hp_prime : ∀ n, (p n).Prime) (n₀ i : ℕ) : PeriodicFreeProductSpace p :=
  fun n ↦
    if h : n = n₀ then
      h ▸ perturbedLoopSeq (p n₀) (p (n₀ + 1)) (hp_prime n₀).two_le (hp_prime (n₀ + 1)).two_le i
    else
      basePeriodicProductPoint p hp_prime n

private lemma dist_zpow_base_perturbed {p : ℕ → ℕ}
    (hp_prime : ∀ n, (p n).Prime) (hp_mono : StrictMono p) (n₀ i : ℕ) (m : ℤ) :
    dist ((periodicFreeProductHomeo p ^ m) (basePeriodicProductPoint p hp_prime))
      ((periodicFreeProductHomeo p ^ m) (perturbedProductPoint p hp_prime n₀ i)) =
      (1 / (2 : ℝ) ^ (n₀ + 1)) *
        ∑ j ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1),
          (1 / 2 : ℝ) ^ ((i * p n₀ : ℤ) + (j : ℤ) - m).natAbs := by
  rw [dist_periodicFreeProductSpace_eq]
  have hsupp : ∀ n : ℕ, n ∉ ({n₀} : Finset ℕ) →
      dist (((periodicFreeProductHomeo p ^ m) (basePeriodicProductPoint p hp_prime)) n)
        (((periodicFreeProductHomeo p ^ m) (perturbedProductPoint p hp_prime n₀ i)) n) /
        (2 : ℝ) ^ (n + 1) = 0 := by
    intro n hn
    rw [Finset.mem_singleton] at hn
    rw [periodicFreeProductHomeo_zpow_apply, periodicFreeProductHomeo_zpow_apply]
    dsimp only [perturbedProductPoint, basePeriodicProductPoint]
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hn), dist_self, zero_div]
  rw [tsum_eq_sum hsupp, Finset.sum_singleton, periodicFreeProductHomeo_zpow_apply,
    periodicFreeProductHomeo_zpow_apply]
  dsimp only [perturbedProductPoint, basePeriodicProductPoint]
  split_ifs with h
  · have hcop : Nat.Coprime (p n₀) (p (n₀ + 1)) :=
      (Nat.coprime_primes (hp_prime n₀) (hp_prime (n₀ + 1))).mpr
        (hp_mono (Nat.lt_succ_self n₀)).ne
    rw [dist_zpow_periodicLoop1_perturbedLoop (hp_prime n₀).two_le (hp_prime (n₀ + 1)).two_le hcop
      i m, div_eq_mul_inv, ← one_div, mul_comm]
  · exact absurd rfl h

private lemma dist_zpow_base_perturbed_le {p : ℕ → ℕ}
    (hp_prime : ∀ n, (p n).Prime) (n₀ i : ℕ) (m : ℤ) :
    dist ((periodicFreeProductHomeo p ^ m) (basePeriodicProductPoint p hp_prime))
      ((periodicFreeProductHomeo p ^ m) (perturbedProductPoint p hp_prime n₀ i)) ≤
      3 / (2 : ℝ) ^ (n₀ + 1) := by
  rw [dist_periodicFreeProductSpace_eq]
  have hsupp : ∀ n : ℕ, n ∉ ({n₀} : Finset ℕ) →
      dist (((periodicFreeProductHomeo p ^ m) (basePeriodicProductPoint p hp_prime)) n)
        (((periodicFreeProductHomeo p ^ m) (perturbedProductPoint p hp_prime n₀ i)) n) /
        (2 : ℝ) ^ (n + 1) = 0 := by
    intro n hn
    rw [Finset.mem_singleton] at hn
    rw [periodicFreeProductHomeo_zpow_apply, periodicFreeProductHomeo_zpow_apply]
    dsimp only [perturbedProductPoint, basePeriodicProductPoint]
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hn), dist_self, zero_div]
  rw [tsum_eq_sum hsupp, Finset.sum_singleton]
  exact div_le_div_of_nonneg_right (dist_twoLoopShift_le_three _ _) (pow_nonneg (by norm_num) _)

private lemma perturbedProductPoint_mem_asympLocalStable_and_unstable {p : ℕ → ℕ}
    (hp_prime : ∀ n, (p n).Prime) (hp_mono : StrictMono p) {ε : ℝ}
    {n₀ : ℕ} (hn₀ : 3 / (2 : ℝ) ^ (n₀ + 1) ≤ ε) (i : ℕ) :
    perturbedProductPoint p hp_prime n₀ i ∈
      asympLocalStableSet (periodicFreeProductHomeo p) ε (basePeriodicProductPoint p hp_prime) ∩
        asympLocalUnstableSet (periodicFreeProductHomeo p) ε
          (basePeriodicProductPoint p hp_prime) := by
  let F := periodicFreeProductHomeo p
  let x := basePeriodicProductPoint p hp_prime
  let z := perturbedProductPoint p hp_prime n₀ i
  have hs_loc : z ∈ localStableSet F ε x := by
    rw [mem_localStableSet_iff]
    intro m
    exact (dist_zpow_base_perturbed_le hp_prime n₀ i m).trans hn₀
  have hu_loc : z ∈ localUnstableSet F ε x := by
    rw [mem_localUnstableSet_iff]
    intro m
    exact (dist_zpow_base_perturbed_le hp_prime n₀ i (-(m : ℤ))).trans hn₀
  have hip : (0 : ℤ) ≤ (i * p n₀ : ℤ) :=
    mul_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg (p n₀))
  have hs_asymp : z ∈ stableSet F x := by
    rw [mem_stableSet_iff]
    have hfn : (fun m : ℕ ↦ dist ((F ^ (m : ℤ)) x) ((F ^ (m : ℤ)) z)) =
        fun m : ℕ ↦ (1 / (2 : ℝ) ^ (n₀ + 1)) *
          ∑ j ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1),
            (1 / 2 : ℝ) ^ ((i * p n₀ : ℤ) + (j : ℤ) - (m : ℤ)).natAbs :=
      funext fun m ↦ dist_zpow_base_perturbed hp_prime hp_mono n₀ i (m : ℤ)
    rw [hfn]
    have hsum : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1),
        (1 / 2 : ℝ) ^ ((i * p n₀ : ℤ) + (j : ℤ) - (m : ℤ)).natAbs) atTop (nhds 0) := by
      refine tendsto_finset_sum_zero _ _ fun j _ ↦ ?_
      have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hsub : Tendsto (fun m : ℕ ↦ ((i * p n₀ : ℤ) + (j : ℤ) - (m : ℤ)).natAbs)
          atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        refine ⟨i * p n₀ + j + B, fun m hm ↦ by omega⟩
      exact htend.comp hsub
    simpa only [mul_zero] using hsum.const_mul (1 / (2 : ℝ) ^ (n₀ + 1))
  have hu_asymp : z ∈ unstableSet F x := by
    rw [mem_unstableSet_iff]
    have hfn : (fun m : ℕ ↦ dist ((F ^ (-(m : ℤ))) x) ((F ^ (-(m : ℤ))) z)) =
        fun m : ℕ ↦ (1 / (2 : ℝ) ^ (n₀ + 1)) *
          ∑ j ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1),
            (1 / 2 : ℝ) ^ ((i * p n₀ : ℤ) + (j : ℤ) - (-(m : ℤ))).natAbs :=
      funext fun m ↦ dist_zpow_base_perturbed hp_prime hp_mono n₀ i (-(m : ℤ))
    rw [hfn]
    have hsum : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1),
        (1 / 2 : ℝ) ^ ((i * p n₀ : ℤ) + (j : ℤ) - (-(m : ℤ))).natAbs) atTop (nhds 0) := by
      refine tendsto_finset_sum_zero _ _ fun j _ ↦ ?_
      have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hadd : Tendsto (fun m : ℕ ↦ ((i * p n₀ : ℤ) + (j : ℤ) - (-(m : ℤ))).natAbs)
          atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        refine ⟨B, fun m hm ↦ by omega⟩
      exact htend.comp hadd
    simpa only [mul_zero] using hsum.const_mul (1 / (2 : ℝ) ^ (n₀ + 1))
  exact ⟨⟨hs_asymp, hs_loc⟩, ⟨hu_asymp, hu_loc⟩⟩

private lemma exists_scale_index_and_radius {p : ℕ → ℕ}
    (hp_prime : ∀ n, (p n).Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n₀ : ℕ) (r : ℝ),
      3 / (2 : ℝ) ^ (n₀ + 1) ≤ ε ∧
      0 < r ∧
      r = (1 / (2 : ℝ) ^ (n₀ + 2)) *
        ∑ j ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1), (1 / 2 : ℝ) ^ j := by
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, 3 / (2 : ℝ) ^ (n₀ + 1) < ε := by
    have htend : Tendsto (fun n : ℕ ↦ (3 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) atTop (nhds 0) := by
      have hcomp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      simpa only [mul_zero] using hcomp.const_mul (3 : ℝ)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
    refine ⟨n₀, ?_⟩
    have h0 := hn₀ n₀ le_rfl
    rwa [one_div_pow, ← div_eq_mul_one_div] at h0
  let r : ℝ := (1 / (2 : ℝ) ^ (n₀ + 2)) *
    ∑ j ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1), (1 / 2 : ℝ) ^ j
  have hr_pos : 0 < r := by
    have hPQ : 4 ≤ p n₀ * p (n₀ + 1) :=
      Nat.mul_le_mul (hp_prime n₀).two_le (hp_prime (n₀ + 1)).two_le
    have hmem : 1 ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hterm : (1 / 2 : ℝ) ^ 1 ≤ ∑ j ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1), (1 / 2 : ℝ) ^ j :=
      Finset.single_le_sum (fun j _ ↦ by positivity) hmem
    have hsum_pos : (0 : ℝ) < ∑ j ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1), (1 / 2 : ℝ) ^ j := by
      linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ 1 by norm_num]
    exact mul_pos (by positivity) hsum_pos
  exact ⟨n₀, r, hn₀.le, hr_pos, rfl⟩

private lemma r_le_dist_at_multiple {p : ℕ → ℕ}
    (hp_prime : ∀ n, (p n).Prime) (hp_mono : StrictMono p) {n₀ : ℕ} {r : ℝ}
    (hr_eq : r = (1 / (2 : ℝ) ^ (n₀ + 2)) *
      ∑ j ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1), (1 / 2 : ℝ) ^ j)
    (i : ℕ) :
    r ≤ dist ((periodicFreeProductHomeo p ^ ((i * p n₀ : ℕ) : ℤ))
      (basePeriodicProductPoint p hp_prime))
      ((periodicFreeProductHomeo p ^ ((i * p n₀ : ℕ) : ℤ))
        (perturbedProductPoint p hp_prime n₀ i)) := by
  rw [dist_zpow_base_perturbed hp_prime hp_mono n₀ i ((i * p n₀ : ℕ) : ℤ)]
  have hsum_eq : (∑ j ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1),
      (1 / 2 : ℝ) ^ ((i * p n₀ : ℤ) + (j : ℤ) - ((i * p n₀ : ℕ) : ℤ)).natAbs) =
      ∑ j ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1), (1 / 2 : ℝ) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiff : ((i * p n₀ : ℤ) + (j : ℤ) - ((i * p n₀ : ℕ) : ℤ)).natAbs = j := by
      push_cast; omega
    rw [hdiff]
  rw [hsum_eq, hr_eq]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 (p n₀ * p (n₀ + 1) - 1), (1 / 2 : ℝ) ^ j :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  have hpow : (1 / (2 : ℝ) ^ (n₀ + 2)) ≤ 1 / (2 : ℝ) ^ (n₀ + 1) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact mul_le_mul_of_nonneg_right hpow hsum_nonneg

/-- For any strictly increasing sequence of primes, `periodicFreeProductHomeo p` is not
asymptotically expansive. -/
theorem not_isAsymptoticallyExpansive_periodicFreeProductHomeo {p : ℕ → ℕ}
    (hp_prime : ∀ n, (p n).Prime) (hp_mono : StrictMono p) :
    ¬ IsAsymptoticallyExpansive (periodicFreeProductHomeo p) := by
  rw [isAsymptoticallyExpansive_iff]
  rintro ⟨ε, hε, hexp⟩
  obtain ⟨n₀, r, hn₀, hr_pos, hr_eq⟩ := exists_scale_index_and_radius hp_prime hε
  let F := periodicFreeProductHomeo p
  let x := basePeriodicProductPoint p hp_prime
  let z := perturbedProductPoint p hp_prime n₀ 0
  have hz_mem : z ∈ asympLocalStableSet F ε x ∩ asympLocalUnstableSet F ε x :=
    perturbedProductPoint_mem_asympLocalStable_and_unstable hp_prime hp_mono hn₀ 0
  rw [hexp x, Set.mem_singleton_iff] at hz_mem
  have h0 : periodicFreeProductHomeo p ^ ((0 * p n₀ : ℕ) : ℤ) = 1 := by simp
  have hdist : r ≤ dist x z := by
    have h := r_le_dist_at_multiple hp_prime hp_mono hr_eq 0
    rwa [h0, Homeomorph.one_apply, Homeomorph.one_apply] at h
  rw [hz_mem, dist_self] at hdist
  linarith

/-- For any strictly increasing sequence of primes and any $\varepsilon > 0$, there exists $r > 0$
such that for every schedule $\underline{k} = (k_r)_{r > 0}$ with $k_r \to +\infty$ as
$r \to 0^+$, there exist $x \in X$, $z \in V^s_\varepsilon(x) \cap V^u_\varepsilon(x)$, and
$n \ge k_r$ with $\mathrm{dist}(F^n(x), F^n(z)) \ge r$. -/
theorem not_uniformAsympContraction_periodicFreeProductHomeo {p : ℕ → ℕ}
    (hp_prime : ∀ n, (p n).Prime) (hp_mono : StrictMono p) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ k : ℝ → ℕ, Tendsto k (nhdsWithin 0 (Set.Ioi 0)) atTop →
      ∃ x : PeriodicFreeProductSpace p,
        ∃ z ∈ asympLocalStableSet (periodicFreeProductHomeo p) ε x ∩
          asympLocalUnstableSet (periodicFreeProductHomeo p) ε x,
        ∃ n ≥ k r,
          r ≤ dist ((periodicFreeProductHomeo p ^ (n : ℤ)) x)
            ((periodicFreeProductHomeo p ^ (n : ℤ)) z) := by
  obtain ⟨n₀, r, hn₀, hr_pos, hr_eq⟩ := exists_scale_index_and_radius hp_prime hε
  refine ⟨r, hr_pos, fun k _ ↦ ?_⟩
  let i : ℕ := k r
  refine ⟨basePeriodicProductPoint p hp_prime,
    perturbedProductPoint p hp_prime n₀ i,
    perturbedProductPoint_mem_asympLocalStable_and_unstable hp_prime hp_mono hn₀ i,
    i * p n₀, ?_, r_le_dist_at_multiple hp_prime hp_mono hr_eq i⟩
  have hP_pos : 1 ≤ p n₀ := (hp_prime n₀).one_lt.le
  exact Nat.le_mul_of_pos_right i (by omega)

/-- For any strictly increasing sequence of primes, `periodicFreeProductHomeo p` does not have
uniform local contractions on its local stable and unstable sets. -/
theorem not_hasUniformLocalContraction_periodicFreeProductHomeo {p : ℕ → ℕ}
    (hp_prime : ∀ n, (p n).Prime) (hp_mono : StrictMono p) :
    ¬ HasUniformLocalContraction (periodicFreeProductHomeo p) := by
  rw [hasUniformLocalContraction_iff]
  rintro ⟨ε, hε, hcontr⟩
  obtain ⟨r, hr_pos, hfail⟩ :=
    not_uniformAsympContraction_periodicFreeProductHomeo hp_prime hp_mono ε hε
  obtain ⟨K, hK⟩ := hcontr (r / 2) (half_pos hr_pos)
  have htend_sched : Tendsto (fun s : ℝ ↦ max K ⌊s⁻¹⌋₊) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_atTop_mono (fun s : ℝ ↦ le_max_right K ⌊s⁻¹⌋₊)
      (tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero)
  obtain ⟨x, z, hz_mem, n, hn_sched, hn_dist⟩ := hfail (fun s : ℝ ↦ max K ⌊s⁻¹⌋₊) htend_sched
  have hnK : K ≤ n := (le_max_left K ⌊r⁻¹⌋₊).trans hn_sched
  have hz_loc : z ∈ localStableSet (periodicFreeProductHomeo p) ε x := hz_mem.1.2
  have himg : (periodicFreeProductHomeo p ^ (n : ℤ)) z ∈
      localStableSet (periodicFreeProductHomeo p) (r / 2)
        ((periodicFreeProductHomeo p ^ (n : ℤ)) x) :=
    (hK x n hnK).1 (Set.mem_image_of_mem _ hz_loc)
  rw [mem_localStableSet_iff] at himg
  have hle : dist ((periodicFreeProductHomeo p ^ (n : ℤ)) x)
      ((periodicFreeProductHomeo p ^ (n : ℤ)) z) ≤ r / 2 := by
    simpa only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] using himg 0
  linarith

end CounterexampleSequences

end Papers.arxiv_2512_08677
