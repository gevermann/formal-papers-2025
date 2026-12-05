module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Gamboa Quintero, Ida Kantor,
   "Minimum blocking sets for families of partitions", arXiv:2505.15362,
   https://arxiv.org/abs/2505.15362. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2505_15362.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Blocking Set Bounds and Recurrences

This module formalizes the link hypergraph construction, the higher-dimensional double-counting
lower bound, the trivial star upper bound, the halving and single-point deletion recurrences, and
the recursive leading-term constants `γ_d < 0.86 / (d - 1)!` from Guillermo Gamboa Quintero and Ida
Kantor, *Minimum blocking sets for families of partitions* (`arXiv:2505.15362`), proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2505_15362.linkHypergraph`: the link hypergraph `L_E(X)` on `V \ X` whose
  hyperedges are all subsets `τ ⊆ V \ X` with `X ∪ τ ∈ E`, together with uniformity
  (`linkHypergraph_subset_powersetCard`), degree-counting (`card_linkHypergraph`), link-graph
  compatibility (`graphOfPairs_linkHypergraph_singleton_eq_linkGraph`), and blocking-set
  inheritance (`IsBlockingSet.linkHypergraph`).
* `Papers.arxiv_2505_15362.choose_mul_le_minBlockingSize_mul_choose`,
  `Papers.arxiv_2505_15362.lower_bound_minBlockingSize_rat`,
  `Papers.arxiv_2505_15362.lower_bound_minBlockingSize`, and
  `Papers.arxiv_2505_15362.asymptotic_lower_bound_minBlockingSize`: the exact binomial, rational,
  real, and asymptotic higher-dimensional lower bounds on `φ_d(n)` for `d ≥ 3`.
* `Papers.arxiv_2505_15362.starBlockingSet`,
  `Papers.arxiv_2505_15362.minBlockingSize_le_pred_choose`, and
  `Papers.arxiv_2505_15362.asymptotic_upper_bound_minBlockingSize_trivial`: the star blocking
  construction `{e ∈ V.powersetCard d | x ∈ e}` of size `(n - 1).choose (d - 1)` and its asymptotic
  bound `φ_d(n) ≤ n ^ (d - 1) / (d - 1)! - o(n ^ (d - 1))`.
* `Papers.arxiv_2505_15362.halvingBlockingSet`,
  `Papers.arxiv_2505_15362.isBlockingSet_halvingBlockingSet`, and
  `Papers.arxiv_2505_15362.minBlockingSize_two_mul`: the disjoint-halves blocking construction and
  the recurrence `φ_d(2k) ≤ φ_d(k) + ∑ i ∈ Ico 1 d, k.choose i * φ_{d - i}(k)`.
* `Papers.arxiv_2505_15362.deletionBlockingSet`,
  `Papers.arxiv_2505_15362.isBlockingSet_deletionBlockingSet`,
  `Papers.arxiv_2505_15362.minBlockingSize_le_add_pred_of_lt`,
  `Papers.arxiv_2505_15362.minBlockingSize_le_add_pred`, and
  `Papers.arxiv_2505_15362.minBlockingSize_le_two_mul_div_two_add`: the single-vertex deletion
  blocking construction and the resulting one-step and parity-reduction recurrences.
* `Papers.arxiv_2505_15362.gammaConst`,
  `Papers.arxiv_2505_15362.gammaConst_le_inv_factorial`, and
  `Papers.arxiv_2505_15362.gammaConst_lt_point86_div_factorial`: the recursive constants `γ_d` and
  their upper bounds `γ_d ≤ 1 / (d - 1)!` (`1 ≤ d`) and `γ_d < 0.86 / (d - 1)!` (`3 ≤ d`).

## Source correspondence

* Section 4 (`\label{sec:lbhighd}`, `Spanning_Turan_250721.tex`, lines 189–230): `linkHypergraph`
  (Definition 4, lines 193–195), `IsBlockingSet.linkHypergraph` (lines 217–218),
  `choose_mul_le_minBlockingSize_mul_choose` (line 222), `lower_bound_minBlockingSize_rat` and
  `lower_bound_minBlockingSize` (`\label{thm:lower_bound}`, Theorem 4, lines 203–207), and
  `asymptotic_lower_bound_minBlockingSize` (lines 208–211).
* Section 5 (`\label{sec:ubhighd}`, lines 232–285, 297–302, and 326–341): `starBlockingSet`,
  `minBlockingSize_le_pred_choose`, and `asymptotic_upper_bound_minBlockingSize_trivial`
  (`\label{eq:trivub}`, lines 234–237); `halvingBlockingSet`, `isBlockingSet_halvingBlockingSet`,
  and `minBlockingSize_two_mul` (`\label{formula3}`, Lemma 1, lines 246–260); `deletionBlockingSet`,
  `isBlockingSet_deletionBlockingSet`, and `minBlockingSize_le_add_pred_of_lt`
  (`\label{recurrence1}`, Lemma 2, lines 265–273); `minBlockingSize_le_two_mul_div_two_add`
  (`\label{indbound}`, lines 298–302); `gammaConst` (lines 278–283); `gammaConst_le_inv_factorial`
  (line 326); and `gammaConst_lt_point86_div_factorial` (Theorem 6, lines 329–341).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_15362

/-! ### Private algebraic and asymptotic helpers -/

section Helpers

private lemma nat_descFactorial_eq_prod_range (n : ℕ) :
    ∀ k : ℕ, n.descFactorial k = ∏ i ∈ Finset.range k, (n - i)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, nat_descFactorial_eq_prod_range n k,
      mul_comm]

private lemma cast_descFactorial_eq_prod_sub {R : Type*} [CommRing R] (n k : ℕ) :
    (n.descFactorial k : R) = ∏ i ∈ Finset.range k, ((n : R) - (i : R)) := by
  by_cases hkn : k ≤ n
  · rw [nat_descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := le_trans (Finset.mem_range.1 hi).le hkn
    exact Nat.cast_sub hin
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero]
    exact (Finset.prod_eq_zero (Finset.mem_range.2 hlt) (sub_self _)).symm

private lemma cast_choose_mul_factorial_eq_prod_sub {R : Type*} [CommRing R] (n k : ℕ) :
    (n.choose k : R) * (k.factorial : R) = ∏ i ∈ Finset.range k, ((n : R) - (i : R)) := by
  have h := congrArg (Nat.cast (R := R)) (Nat.descFactorial_eq_factorial_mul_choose n k)
  rw [Nat.cast_mul, mul_comm] at h
  exact h.symm.trans (cast_descFactorial_eq_prod_sub n k)

private lemma two_mul_factorial_mul_choose_sub_two {d : ℕ} (hd : 2 ≤ d) :
    2 * ((d - 2).factorial * d.choose (d - 2)) = d.factorial := by
  have hsymm : d.choose (d - 2) = d.choose 2 := Nat.choose_symm hd
  have hdesc : d.descFactorial 2 = 2 * d.choose 2 := by
    simpa using Nat.descFactorial_eq_factorial_mul_choose d 2
  calc
    2 * ((d - 2).factorial * d.choose (d - 2))
      = (d - 2).factorial * (2 * d.choose 2) := by rw [hsymm]; ring
    _ = (d - 2).factorial * d.descFactorial 2 := by rw [← hdesc]
    _ = d.factorial := Nat.factorial_mul_descFactorial hd

private lemma abs_pow_sub_prod_le {m : ℕ} (hm : 1 ≤ m) (a : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 1 ≤ x → |x ^ m - ∏ i ∈ Finset.range m, (x - a i)| ≤ C * x ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  induction k with
  | zero =>
    refine ⟨|a 0|, abs_nonneg _, fun x _ ↦ ?_⟩
    simp [sub_sub_cancel]
  | succ k ih =>
    obtain ⟨C, hC, hbound⟩ := ih (Nat.succ_pos k)
    refine ⟨C * (1 + |a (k + 1)|) + |a (k + 1)|, by positivity, fun x hx ↦ ?_⟩
    have hx0 : 0 ≤ x := le_trans zero_le_one hx
    let P : ℝ := ∏ i ∈ Finset.range (k + 1), (x - a i)
    have hprod : ∏ i ∈ Finset.range (k + 2), (x - a i) = P * (x - a (k + 1)) :=
      Finset.prod_range_succ _ (k + 1)
    have hsplit :
        x ^ (k + 2) - P * (x - a (k + 1)) =
          (x ^ (k + 1) - P) * (x - a (k + 1)) + a (k + 1) * x ^ (k + 1) := by
      ring
    have habs_lin : |x - a (k + 1)| ≤ (1 + |a (k + 1)|) * x := by
      calc
        |x - a (k + 1)| = |x + -a (k + 1)| := by ring_nf
        _ ≤ |x| + |-a (k + 1)| := abs_add_le _ _
        _ = x + |a (k + 1)| := by rw [abs_of_nonneg hx0, abs_neg]
        _ ≤ x + |a (k + 1)| * x := by
          gcongr
          exact le_mul_of_one_le_right (abs_nonneg _) hx
        _ = (1 + |a (k + 1)|) * x := by ring
    have hIH : |x ^ (k + 1) - P| ≤ C * x ^ k := by
      simpa [P] using hbound x hx
    rw [hprod, hsplit]
    calc
      |(x ^ (k + 1) - P) * (x - a (k + 1)) + a (k + 1) * x ^ (k + 1)|
        ≤ |(x ^ (k + 1) - P) * (x - a (k + 1))| + |a (k + 1) * x ^ (k + 1)| := abs_add_le _ _
      _ = |x ^ (k + 1) - P| * |x - a (k + 1)| + |a (k + 1)| * |x ^ (k + 1)| := by
        rw [abs_mul, abs_mul]
      _ ≤ (C * x ^ k) * ((1 + |a (k + 1)|) * x) + |a (k + 1)| * x ^ (k + 1) := by
        rw [abs_of_nonneg (pow_nonneg hx0 _)]
        gcongr
      _ = (C * (1 + |a (k + 1)|) + |a (k + 1)|) * x ^ (k + 1) := by ring

private lemma isLittleO_of_eventually_abs_le_pow {f : ℕ → ℝ} {k m : ℕ} (hkm : k < m) {C : ℝ}
    {N₀ : ℕ} (hf : ∀ n : ℕ, N₀ ≤ n → |f n| ≤ C * (n : ℝ) ^ k) :
    f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ m) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let N : ℕ := max (max N₀ 1) (⌈C / ε⌉₊ + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_ceil : ⌈C / ε⌉₊ ≤ n :=
    le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
  have hx1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hx0 : (0 : ℝ) ≤ (n : ℝ) := le_trans zero_le_one hx1
  have hC_le : C ≤ ε * (n : ℝ) := by
    have hdiv : C / ε ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn_ceil)
    rwa [div_le_iff₀ hε, mul_comm] at hdiv
  have hpow_le : (n : ℝ) ^ (k + 1) ≤ (n : ℝ) ^ m :=
    pow_le_pow_right₀ hx1 (Nat.succ_le_of_lt hkm)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 m)]
  calc
    |f n| ≤ C * (n : ℝ) ^ k := hf n hnN₀
    _ ≤ (ε * (n : ℝ)) * (n : ℝ) ^ k := by gcongr
    _ = ε * (n : ℝ) ^ (k + 1) := by rw [mul_assoc, ← pow_succ']
    _ ≤ ε * (n : ℝ) ^ m := by gcongr

end Helpers

/-! ### Link hypergraph `L_E(X)` and higher-dimensional lower bound -/

section LinkHypergraph

/-- For a ground set `V`, a family `E` of subsets, and a subset `X`, the link hypergraph
`linkHypergraph V E X` consists of all subsets `τ` of `V \ X` whose union `X ∪ τ` belongs to `E`. -/
def linkHypergraph {α : Type*} [DecidableEq α] (V : Finset α) (E : Finset (Finset α))
    (X : Finset α) : Finset (Finset α) :=
  (V \ X).powerset.filter (fun τ ↦ X ∪ τ ∈ E)

/-- Unfolding characterization of `linkHypergraph`. -/
theorem linkHypergraph_def {α : Type*} [DecidableEq α] (V : Finset α) (E : Finset (Finset α))
    (X : Finset α) :
    linkHypergraph V E X = (V \ X).powerset.filter (fun τ ↦ X ∪ τ ∈ E) := by
  rfl

@[simp, grind =]
theorem mem_linkHypergraph {α : Type*} [DecidableEq α] {V : Finset α} {E : Finset (Finset α)}
    {X τ : Finset α} :
    τ ∈ linkHypergraph V E X ↔ τ ⊆ V \ X ∧ X ∪ τ ∈ E := by
  simp [linkHypergraph]

/-- Monotonicity of `linkHypergraph V E X` in the hyperedge family `E`. -/
theorem linkHypergraph_mono {α : Type*} [DecidableEq α] {V : Finset α} {E E' : Finset (Finset α)}
    {X : Finset α} (h : E ⊆ E') :
    linkHypergraph V E X ⊆ linkHypergraph V E' X := by
  intro τ hτ
  rw [mem_linkHypergraph] at hτ ⊢
  exact ⟨hτ.1, h hτ.2⟩

@[simp, grind =]
theorem linkHypergraph_empty_edges {α : Type*} [DecidableEq α] (V X : Finset α) :
    linkHypergraph V ∅ X = ∅ := by
  ext τ
  simp

/-- When `E ⊆ V.powersetCard d`, the link at `∅` recovers `E`. -/
theorem linkHypergraph_empty_right {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {E : Finset (Finset α)} (hE : E ⊆ V.powersetCard d) :
    linkHypergraph V E ∅ = E := by
  ext τ
  simp only [mem_linkHypergraph, Finset.sdiff_empty, Finset.empty_union, and_iff_right_iff_imp]
  exact fun hτ ↦ (Finset.mem_powersetCard.1 (hE hτ)).1

/-- Uniformity of the link hypergraph: if `E ⊆ V.powersetCard d`, then every hyperedge of
`linkHypergraph V E X` is a `(d - X.card)`-element subset of `V \ X`. -/
theorem linkHypergraph_subset_powersetCard {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {E : Finset (Finset α)} {X : Finset α} (hE : E ⊆ V.powersetCard d) :
    linkHypergraph V E X ⊆ (V \ X).powersetCard (d - X.card) := by
  intro τ hτ
  obtain ⟨hτVX, hXτE⟩ := mem_linkHypergraph.1 hτ
  have hcard : (X ∪ τ).card = d := (Finset.mem_powersetCard.1 (hE hXτE)).2
  have hdisj : Disjoint X τ :=
    Finset.disjoint_left.2 fun a haX haτ ↦ (Finset.mem_sdiff.1 (hτVX haτ)).2 haX
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  exact Finset.mem_powersetCard.2 ⟨hτVX, by omega⟩

/-- When `E ⊆ V.powersetCard d`, the hyperedges of `linkHypergraph V E X` are in bijection with
the hyperedges of `E` containing `X`. -/
theorem card_linkHypergraph {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {E : Finset (Finset α)} {X : Finset α} (hE : E ⊆ V.powersetCard d) :
    (linkHypergraph V E X).card = (E.filter (X ⊆ ·)).card := by
  refine Finset.card_bij (fun τ _ ↦ X ∪ τ) ?_ ?_ ?_
  · intro τ hτ
    exact Finset.mem_filter.2 ⟨(mem_linkHypergraph.1 hτ).2, Finset.subset_union_left⟩
  · intro τ₁ hτ₁ τ₂ hτ₂ heq
    have hd₁ : Disjoint X τ₁ := Finset.disjoint_left.2 fun a haX haτ ↦
      (Finset.mem_sdiff.1 ((mem_linkHypergraph.1 hτ₁).1 haτ)).2 haX
    have hd₂ : Disjoint X τ₂ := Finset.disjoint_left.2 fun a haX haτ ↦
      (Finset.mem_sdiff.1 ((mem_linkHypergraph.1 hτ₂).1 haτ)).2 haX
    have hsdiff := congrArg (fun s : Finset α ↦ s \ X) heq
    simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using hsdiff
  · intro e he
    obtain ⟨heE, hXe⟩ := Finset.mem_filter.1 he
    have heV : e ⊆ V := (Finset.mem_powersetCard.1 (hE heE)).1
    refine ⟨e \ X, mem_linkHypergraph.2 ⟨Finset.sdiff_subset_sdiff heV Finset.Subset.rfl, ?_⟩,
      Finset.union_sdiff_of_subset hXe⟩
    rwa [Finset.union_sdiff_of_subset hXe]

/-- Compatibility between `linkHypergraph` and `linkGraph`: the simple graph of pairs determined by
`linkHypergraph V E {x}` coincides with `linkGraph V E {x}`. -/
theorem graphOfPairs_linkHypergraph_singleton_eq_linkGraph {α : Type*} [DecidableEq α]
    (V : Finset α) (E : Finset (Finset α)) (x : α) :
    graphOfPairs (V \ {x}) (linkHypergraph V E {x}) = linkGraph V E {x} := by
  ext y z
  rw [graphOfPairs_adj, linkGraph_adj, mem_linkHypergraph]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨x', hx', he⟩ ↦ ?_⟩
  · exact ⟨x, Finset.mem_singleton_self x, Finset.singleton_union x {(y : α), (z : α)} ▸ h.2⟩
  · rw [Finset.mem_singleton] at hx'
    subst hx'
    refine ⟨Finset.insert_subset_iff.2 ⟨y.2, Finset.singleton_subset_iff.2 z.2⟩, ?_⟩
    rwa [Finset.singleton_union]

/-- Link inheritance for blocking sets: if `E` is a `d`-blocking set on `V` and `X ⊆ V` satisfies
`X.card < d`, then `linkHypergraph V E X` is a `(d - X.card)`-blocking set on `V \ X`. -/
theorem IsBlockingSet.linkHypergraph {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {E : Finset (Finset α)} (hB : IsBlockingSet d V E) {X : Finset α} (hXV : X ⊆ V)
    (hXd : X.card < d) :
    IsBlockingSet (d - X.card) (V \ X) (linkHypergraph V E X) := by
  refine isBlockingSet_def.2 ⟨linkHypergraph_subset_powersetCard hB.subset_powersetCard, ?_⟩
  intro Y hY
  let embX : Fin X.card ≃ ↥X := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
  let Z : Fin d → Finset α := fun i ↦
    if hi : i.val < X.card then {(embX ⟨i.val, hi⟩ : α)}
    else Y ⟨i.val - X.card, by omega⟩
  have hZ : IsDPartition d V Z := by
    refine isDPartition_def.2 ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only [Z]
      split_ifs with hi
      · exact Finset.singleton_nonempty _
      · exact hY.nonempty _
    · intro i j hij
      by_cases hi : i.val < X.card <;> by_cases hj : j.val < X.card <;>
        simp only [Z, hi, hj, ↓reduceDIte]
      · refine Finset.disjoint_singleton.2 fun heq ↦ hij ?_
        have hsub : embX ⟨i.val, hi⟩ = embX ⟨j.val, hj⟩ := Subtype.ext heq
        have hfin : (⟨i.val, hi⟩ : Fin X.card) = ⟨j.val, hj⟩ := embX.injective hsub
        have hval : i.val = j.val := congrArg (Fin.val : Fin X.card → ℕ) hfin
        exact Fin.ext hval
      · refine Finset.disjoint_singleton_left.2 fun hmem ↦ ?_
        exact (Finset.mem_sdiff.1 (hY.subset _ hmem)).2 (embX ⟨i.val, hi⟩).2
      · refine Finset.disjoint_singleton_right.2 fun hmem ↦ ?_
        exact (Finset.mem_sdiff.1 (hY.subset _ hmem)).2 (embX ⟨j.val, hj⟩).2
      · refine hY.disjoint fun heq ↦ hij ?_
        have hval : i.val - X.card = j.val - X.card := congrArg Fin.val heq
        exact Fin.ext (by omega)
    · intro v
      constructor
      · intro hv
        by_cases hvX : v ∈ X
        · let idx : Fin X.card := embX.symm ⟨v, hvX⟩
          refine ⟨⟨idx.val, lt_trans idx.isLt hXd⟩, ?_⟩
          have hlt : idx.val < X.card := idx.isLt
          simp [Z, hlt, idx]
        · obtain ⟨j, hvj⟩ := hY.mem_iff.1 (Finset.mem_sdiff.2 ⟨hv, hvX⟩)
          refine ⟨⟨X.card + j.val, by omega⟩, ?_⟩
          have hnot : ¬ (X.card + j.val < X.card) := by omega
          simpa [Z, hnot] using hvj
      · rintro ⟨i, hvi⟩
        dsimp only [Z] at hvi
        split_ifs at hvi with hi
        · rw [Finset.mem_singleton] at hvi
          exact hXV (hvi ▸ (embX ⟨i.val, hi⟩).2)
        · exact (Finset.mem_sdiff.1 (hY.subset _ hvi)).1
  obtain ⟨e, heE, hall⟩ := blocksPartition_def.1 (hB.blocksPartition hZ)
  have hXe : X ⊆ e := by
    intro x hx
    let idx : Fin X.card := embX.symm ⟨x, hx⟩
    obtain ⟨w, hwe, hwZ⟩ := hall ⟨idx.val, lt_trans idx.isLt hXd⟩
    have hlt : idx.val < X.card := idx.isLt
    have hwx : w = x := by simpa [Z, hlt, idx] using hwZ
    exact hwx ▸ hwe
  refine blocksPartition_def.2 ⟨e \ X, ?_, ?_⟩
  · refine mem_linkHypergraph.2
      ⟨Finset.sdiff_subset_sdiff (hB.subset_ground heE) Finset.Subset.rfl, ?_⟩
    rwa [Finset.union_sdiff_of_subset hXe]
  · intro j
    obtain ⟨y, hye, hyZ⟩ := hall ⟨X.card + j.val, by omega⟩
    have hnot : ¬ (X.card + j.val < X.card) := by omega
    have hyY : y ∈ Y j := by simpa [Z, hnot] using hyZ
    have hy_notX : y ∉ X := (Finset.mem_sdiff.1 (hY.subset j hyY)).2
    exact ⟨y, Finset.mem_sdiff.2 ⟨hye, hy_notX⟩, hyY⟩

/-- Every `(d - 2)`-element subset `C` of `V` (`3 ≤ d ≤ V.card`) is contained in at least
`V.card - d + 1` hyperedges of any `d`-blocking set `E` on `V`. -/
theorem sub_add_one_le_card_filter_subset_of_isBlockingSet {α : Type*} [DecidableEq α] {d : ℕ}
    {V : Finset α} {E : Finset (Finset α)} (hd : 3 ≤ d) (hV : d ≤ V.card)
    (hB : IsBlockingSet d V E) {C : Finset α} (hC : C ∈ V.powersetCard (d - 2)) :
    V.card - d + 1 ≤ (E.filter (C ⊆ ·)).card := by
  obtain ⟨hCV, hCcard⟩ := Finset.mem_powersetCard.1 hC
  have hB_link : IsBlockingSet 2 (V \ C) (linkHypergraph V E C) := by
    have h := hB.linkHypergraph hCV (by omega)
    rwa [show d - C.card = 2 by omega] at h
  have hle := minBlockingSize_le_card hB_link
  have hcard_VC : (V \ C).card = V.card - (d - 2) := by
    rw [Finset.card_sdiff_of_subset hCV, hCcard]
  rw [hcard_VC, minBlockingSize_two (by omega), card_linkHypergraph hB.subset_powersetCard] at hle
  omega

/-- Double-counting inequality on `(d - 2)`-element subsets for any `d`-blocking set `E` on `V`
when `3 ≤ d` and `d ≤ V.card`. -/
theorem choose_mul_le_card_mul_choose_of_isBlockingSet {α : Type*} {d : ℕ} {V : Finset α}
    {E : Finset (Finset α)} (hd : 3 ≤ d) (hV : d ≤ V.card) (hB : IsBlockingSet d V E) :
    V.card.choose (d - 2) * (V.card - d + 1) ≤ E.card * d.choose (d - 2) := by
  classical
  let F : Finset (Finset α) := V.powersetCard (d - 2)
  have hsum_F :
      V.card.choose (d - 2) * (V.card - d + 1) ≤
        ∑ C ∈ F, ∑ e ∈ E, (if C ⊆ e then 1 else 0) := by
    calc
      V.card.choose (d - 2) * (V.card - d + 1)
        = ∑ _C ∈ F, (V.card - d + 1) := by
          simp [F]
      _ ≤ ∑ C ∈ F, (E.filter (C ⊆ ·)).card :=
        Finset.sum_le_sum fun C hC ↦
          sub_add_one_le_card_filter_subset_of_isBlockingSet hd hV hB hC
      _ = ∑ C ∈ F, ∑ e ∈ E, (if C ⊆ e then 1 else 0) := by
        simp_rw [Finset.card_filter]
  have hsum_E :
      (∑ e ∈ E, ∑ C ∈ F, (if C ⊆ e then 1 else 0)) = E.card * d.choose (d - 2) := by
    have hinner : ∀ e ∈ E, (∑ C ∈ F, (if C ⊆ e then 1 else 0)) = d.choose (d - 2) := by
      intro e heE
      rw [← Finset.card_filter]
      have hfilt : F.filter (· ⊆ e) = e.powersetCard (d - 2) := by
        ext C
        simp only [F, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨_, hcard⟩, hCe⟩ ↦ ⟨hCe, hcard⟩,
          fun ⟨hCe, hcard⟩ ↦ ⟨⟨hCe.trans (hB.subset_ground heE), hcard⟩, hCe⟩⟩
      rw [hfilt, Finset.card_powersetCard, hB.card_eq heE]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_comm, hsum_E] at hsum_F
  exact hsum_F

/-- Exact natural-number binomial lower bound on `minBlockingSize d n` for `3 ≤ d` and `d ≤ n`. -/
theorem choose_mul_le_minBlockingSize_mul_choose {d n : ℕ} (hd : 3 ≤ d) (hn : d ≤ n) :
    n.choose (d - 2) * (n - d + 1) ≤ minBlockingSize d n * d.choose (d - 2) := by
  obtain ⟨E, hB, hcard⟩ :=
    exists_isBlockingSet_card_eq_minBlockingSize (V := (Finset.univ : Finset (Fin n))) d
  have hle := choose_mul_le_card_mul_choose_of_isBlockingSet hd (by simpa using hn) hB
  simpa [hcard] using hle

private lemma lower_bound_minBlockingSize_field {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {d n : ℕ} (hd : 3 ≤ d) (hn : d ≤ n) :
    (2 : R) * (∏ i ∈ Finset.range (d - 2), ((n : R) - (i : R))) *
        ((n : R) - ((d - 1 : ℕ) : R)) / (d.factorial : R) ≤
      (minBlockingSize d n : R) := by
  have hnat := Nat.mul_le_mul_left (2 * (d - 2).factorial)
    (choose_mul_le_minBlockingSize_mul_choose hd hn)
  have hrhs :
      2 * (d - 2).factorial * (minBlockingSize d n * d.choose (d - 2)) =
        minBlockingSize d n * d.factorial := by
    calc
      2 * (d - 2).factorial * (minBlockingSize d n * d.choose (d - 2))
        = minBlockingSize d n * (2 * ((d - 2).factorial * d.choose (d - 2))) := by ring
      _ = minBlockingSize d n * d.factorial := by
        rw [two_mul_factorial_mul_choose_sub_two (by omega)]
  rw [hrhs] at hnat
  have hcast :
      ((2 * (d - 2).factorial * (n.choose (d - 2) * (n - d + 1)) : ℕ) : R) ≤
        ((minBlockingSize d n * d.factorial : ℕ) : R) := by
    exact_mod_cast hnat
  have hsub : ((n - d + 1 : ℕ) : R) = (n : R) - ((d - 1 : ℕ) : R) := by
    have heq : n - d + 1 = n - (d - 1) := by omega
    rw [heq, Nat.cast_sub (by omega)]
  have hlhs :
      ((2 * (d - 2).factorial * (n.choose (d - 2) * (n - d + 1)) : ℕ) : R) =
        (2 : R) * (∏ i ∈ Finset.range (d - 2), ((n : R) - (i : R))) *
          ((n : R) - ((d - 1 : ℕ) : R)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hsub]
    calc
      (2 : R) * ((d - 2).factorial : R) *
          ((n.choose (d - 2) : R) * ((n : R) - ((d - 1 : ℕ) : R)))
        = 2 * ((n.choose (d - 2) : R) * ((d - 2).factorial : R)) *
            ((n : R) - ((d - 1 : ℕ) : R)) := by ring
      _ = 2 * (∏ i ∈ Finset.range (d - 2), ((n : R) - (i : R))) *
            ((n : R) - ((d - 1 : ℕ) : R)) := by
        rw [cast_choose_mul_factorial_eq_prod_sub]
  rw [hlhs, Nat.cast_mul] at hcast
  have hfac_pos : (0 : R) < (d.factorial : R) := by exact_mod_cast Nat.factorial_pos d
  exact (div_le_iff₀ hfac_pos).2 hcast

/-- Exact rational lower bound on `minBlockingSize d n` for `3 ≤ d` and `d ≤ n`:
`2 * n * (n - 1) * ⋯ * (n - (d - 3)) * (n - (d - 1)) / d! ≤ φ_d(n)`. -/
theorem lower_bound_minBlockingSize_rat {d n : ℕ} (hd : 3 ≤ d) (hn : d ≤ n) :
    (2 : ℚ) * (∏ i ∈ Finset.range (d - 2), ((n : ℚ) - (i : ℚ))) *
        ((n : ℚ) - ((d - 1 : ℕ) : ℚ)) / (d.factorial : ℚ) ≤
      (minBlockingSize d n : ℚ) :=
  lower_bound_minBlockingSize_field hd hn

/-- Exact real lower bound on `minBlockingSize d n` for `3 ≤ d` and `d ≤ n`:
`2 * n * (n - 1) * ⋯ * (n - (d - 3)) * (n - (d - 1)) / d! ≤ φ_d(n)`. -/
theorem lower_bound_minBlockingSize {d n : ℕ} (hd : 3 ≤ d) (hn : d ≤ n) :
    (2 : ℝ) * (∏ i ∈ Finset.range (d - 2), ((n : ℝ) - (i : ℝ))) *
        ((n : ℝ) - ((d - 1 : ℕ) : ℝ)) / (d.factorial : ℝ) ≤
      (minBlockingSize d n : ℝ) :=
  lower_bound_minBlockingSize_field hd hn

/-- Asymptotic lower bound on `minBlockingSize d n` for fixed `d ≥ 3`:
`φ_d(n) ≥ 2 * n ^ (d - 1) / d! - o(n ^ (d - 1))` as `n → ∞`. -/
theorem asymptotic_lower_bound_minBlockingSize {d : ℕ} (hd : 3 ≤ d) :
    ∃ f : ℕ → ℝ,
      f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 1)) ∧
        ∀ n : ℕ, (2 : ℝ) * (n : ℝ) ^ (d - 1) / (d.factorial : ℝ) - f n ≤
          (minBlockingSize d n : ℝ) := by
  let a : ℕ → ℝ := fun i ↦ if i < d - 2 then (i : ℝ) else ((d - 1 : ℕ) : ℝ)
  let P : ℕ → ℝ := fun n ↦
    (∏ i ∈ Finset.range (d - 2), ((n : ℝ) - (i : ℝ))) * ((n : ℝ) - ((d - 1 : ℕ) : ℝ))
  let f : ℕ → ℝ := fun n ↦
    (2 : ℝ) * (n : ℝ) ^ (d - 1) / (d.factorial : ℝ) -
      (if d ≤ n then (2 : ℝ) * P n / (d.factorial : ℝ) else 0)
  have hPa : ∀ n : ℕ, P n = ∏ i ∈ Finset.range (d - 1), ((n : ℝ) - a i) := by
    intro n
    have hsplit : d - 1 = (d - 2) + 1 := by omega
    rw [hsplit, Finset.prod_range_succ (fun i ↦ (n : ℝ) - a i) (d - 2)]
    dsimp only [P]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [a, Finset.mem_range.1 hi]
    · simp [a]
  obtain ⟨C, _, hC_bound⟩ := abs_pow_sub_prod_le (m := d - 1) (by omega) a
  refine ⟨f, ?_, ?_⟩
  · refine isLittleO_of_eventually_abs_le_pow (k := d - 2) (m := d - 1) (by omega)
      (C := (2 : ℝ) * C / (d.factorial : ℝ)) (N₀ := d) ?_
    intro n hnd
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hfn : f n = (2 : ℝ) * ((n : ℝ) ^ (d - 1) - P n) / (d.factorial : ℝ) := by
      simp only [f, hnd, ↓reduceIte]
      ring
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    rw [hfn, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos hfac_pos, hPa n]
    have hstep := hC_bound (n : ℝ) hn1
    rw [show d - 1 - 1 = d - 2 by omega] at hstep
    calc
      (2 : ℝ) * |(n : ℝ) ^ (d - 1) - ∏ i ∈ Finset.range (d - 1), ((n : ℝ) - a i)| /
          (d.factorial : ℝ)
        ≤ (2 : ℝ) * (C * (n : ℝ) ^ (d - 2)) / (d.factorial : ℝ) := by gcongr
      _ = ((2 : ℝ) * C / (d.factorial : ℝ)) * (n : ℝ) ^ (d - 2) := by ring
  · intro n
    dsimp only [f]
    rw [sub_sub_cancel]
    split_ifs with hnd
    · simpa [P, mul_assoc] using lower_bound_minBlockingSize hd hnd
    · positivity

end LinkHypergraph

/-! ### Trivial star upper bound -/

section StarUpperBound

/-- For a ground set `V`, uniformity `d`, and chosen vertex `x`, the star family
`starBlockingSet d V x` consists of all `d`-element subsets of `V` containing `x`. -/
def starBlockingSet {α : Type*} [DecidableEq α] (d : ℕ) (V : Finset α) (x : α) :
    Finset (Finset α) :=
  (V.powersetCard d).filter (x ∈ ·)

/-- Unfolding characterization of `starBlockingSet`. -/
theorem starBlockingSet_def {α : Type*} [DecidableEq α] (d : ℕ) (V : Finset α) (x : α) :
    starBlockingSet d V x = (V.powersetCard d).filter (x ∈ ·) := by
  rfl

@[simp, grind =]
theorem mem_starBlockingSet {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α} {x : α}
    {e : Finset α} :
    e ∈ starBlockingSet d V x ↔ e ∈ V.powersetCard d ∧ x ∈ e := by
  simp [starBlockingSet]

/-- Every hyperedge in `starBlockingSet d V x` belongs to `V.powersetCard d`. -/
theorem starBlockingSet_subset_powersetCard {α : Type*} [DecidableEq α] (d : ℕ) (V : Finset α)
    (x : α) :
    starBlockingSet d V x ⊆ V.powersetCard d :=
  Finset.filter_subset _ _

/-- For every `x ∈ V`, the star family `starBlockingSet d V x` is a `d`-blocking set on `V`. -/
theorem isBlockingSet_starBlockingSet {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α} {x : α}
    (hx : x ∈ V) :
    IsBlockingSet d V (starBlockingSet d V x) := by
  refine isBlockingSet_def.2 ⟨starBlockingSet_subset_powersetCard d V x, fun X hX ↦ ?_⟩
  classical
  obtain ⟨i₀, hx₀⟩ := hX.mem_iff.1 hx
  let f : Fin d → α := fun i ↦ if i = i₀ then x else (hX.nonempty i).choose
  have hfX : ∀ i, f i ∈ X i := by
    intro i
    dsimp only [f]
    split_ifs with hi
    · exact hi ▸ hx₀
    · exact (hX.nonempty i).choose_spec
  have hinj : Function.Injective f := fun i j hij ↦ hX.eq_of_mem (hfX i) (hij ▸ hfX j)
  refine blocksPartition_def.2 ⟨Finset.univ.image f, mem_starBlockingSet.2 ⟨?_, ?_⟩, fun i ↦ ?_⟩
  · refine Finset.mem_powersetCard.2 ⟨fun y hy ↦ ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact hX.subset i (hfX i)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · refine Finset.mem_image.2 ⟨i₀, Finset.mem_univ i₀, ?_⟩
    simp [f]
  · exact ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i), hfX i⟩

/-- For `1 ≤ d` and `x ∈ V`, `starBlockingSet d V x` has cardinality
`(V.card - 1).choose (d - 1)`. -/
theorem card_starBlockingSet {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α} {x : α}
    (hd : 1 ≤ d) (hx : x ∈ V) :
    (starBlockingSet d V x).card = (V.card - 1).choose (d - 1) := by
  have hbij :
      ((V.erase x).powersetCard (d - 1)).card = (starBlockingSet d V x).card := by
    refine Finset.card_bij (fun s _ ↦ insert x s) ?_ ?_ ?_
    · intro s hs
      obtain ⟨hsV, hscard⟩ := Finset.mem_powersetCard.1 hs
      have hx_not : x ∉ s := fun hxs ↦ (Finset.mem_erase.1 (hsV hxs)).1 rfl
      refine mem_starBlockingSet.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, Finset.mem_insert_self x s⟩
      · exact Finset.insert_subset_iff.2 ⟨hx, hsV.trans (Finset.erase_subset x V)⟩
      · rw [Finset.card_insert_of_notMem hx_not, hscard]
        omega
    · intro s₁ hs₁ s₂ hs₂ heq
      have hx₁ : x ∉ s₁ := fun h ↦
        (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hs₁).1 h)).1 rfl
      have hx₂ : x ∉ s₂ := fun h ↦
        (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hs₂).1 h)).1 rfl
      have herase := congrArg (fun t : Finset α ↦ t.erase x) heq
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using herase
    · intro e he
      obtain ⟨heV_card, hxe⟩ := mem_starBlockingSet.1 he
      obtain ⟨heV, hecard⟩ := Finset.mem_powersetCard.1 heV_card
      refine ⟨e.erase x, Finset.mem_powersetCard.2 ⟨Finset.erase_subset_erase x heV, ?_⟩,
        Finset.insert_erase hxe⟩
      rw [Finset.card_erase_of_mem hxe, hecard]
  rw [← hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]

/-- Trivial star upper bound: for `1 ≤ d` and `1 ≤ n`, `φ_d(n) ≤ (n - 1).choose (d - 1)`. -/
theorem minBlockingSize_le_pred_choose {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    minBlockingSize d n ≤ (n - 1).choose (d - 1) := by
  let V : Finset (Fin n) := Finset.univ
  let x : Fin n := ⟨0, hn⟩
  have hx : x ∈ V := Finset.mem_univ x
  have hle := minBlockingSize_le_card (isBlockingSet_starBlockingSet (d := d) hx)
  rw [card_starBlockingSet hd hx] at hle
  simpa [V] using hle

/-- Asymptotic form of the trivial star upper bound for fixed `d ≥ 1`:
`φ_d(n) ≤ n ^ (d - 1) / (d - 1)! - o(n ^ (d - 1))` for all `n ≥ 1` as `n → ∞`. -/
theorem asymptotic_upper_bound_minBlockingSize_trivial {d : ℕ} (hd : 1 ≤ d) :
    ∃ f : ℕ → ℝ,
      f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 1)) ∧
        ∀ n : ℕ, 1 ≤ n →
          (minBlockingSize d n : ℝ) ≤
            (n : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) - f n := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨fun _ ↦ 0, ?_, fun n hn ↦ ?_⟩
    · refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ Filter.Eventually.of_forall fun n ↦ ?_
      simp only [norm_zero]
      positivity
    · have hle := minBlockingSize_le_pred_choose (le_refl 1) hn
      simp only [Nat.sub_self, Nat.choose_zero_right] at hle
      have hreal : (minBlockingSize 1 n : ℝ) ≤ 1 := by exact_mod_cast hle
      simpa using hreal
  · let a : ℕ → ℝ := fun i ↦ ((i + 1 : ℕ) : ℝ)
    let f : ℕ → ℝ := fun n ↦
      (n : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) - (((n - 1).choose (d - 1) : ℕ) : ℝ)
    obtain ⟨C, _, hC_bound⟩ := abs_pow_sub_prod_le (m := d - 1) (by omega) a
    refine ⟨f, ?_, ?_⟩
    · refine isLittleO_of_eventually_abs_le_pow (k := d - 2) (m := d - 1) (by omega)
        (C := C / ((d - 1).factorial : ℝ)) (N₀ := 1) ?_
      intro n hn1
      have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (d - 1)
      have hchoose_prod :
          (((n - 1).choose (d - 1) : ℕ) : ℝ) * ((d - 1).factorial : ℝ) =
            ∏ i ∈ Finset.range (d - 1), ((n : ℝ) - a i) := by
        rw [cast_choose_mul_factorial_eq_prod_sub]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_sub hn1]
        simp [a]
        ring
      have hfn :
          f n = ((n : ℝ) ^ (d - 1) - ∏ i ∈ Finset.range (d - 1), ((n : ℝ) - a i)) /
              ((d - 1).factorial : ℝ) := by
        dsimp only [f]
        rw [← hchoose_prod]
        field_simp [hfac_pos.ne']
      have hx1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hstep := hC_bound (n : ℝ) hx1
      rw [show d - 1 - 1 = d - 2 by omega] at hstep
      rw [hfn, abs_div, abs_of_pos hfac_pos]
      calc
        |(n : ℝ) ^ (d - 1) - ∏ i ∈ Finset.range (d - 1), ((n : ℝ) - a i)| /
            ((d - 1).factorial : ℝ)
          ≤ (C * (n : ℝ) ^ (d - 2)) / ((d - 1).factorial : ℝ) := by gcongr
        _ = (C / ((d - 1).factorial : ℝ)) * (n : ℝ) ^ (d - 2) := by ring
    · intro n hn1
      dsimp only [f]
      rw [sub_sub_cancel]
      exact_mod_cast minBlockingSize_le_pred_choose hd hn1

end StarUpperBound

/-! ### Halving and single-point deletion recurrences -/

section Recurrences

/-- Given a ground subset `A` and a family `T : Fin d → Finset (Finset α)` of `(d - i)`-uniform
families on a disjoint subset `B`, `halvingBlockingSet A T` forms all unions `s ∪ t` with
`s ∈ A.powersetCard i` and `t ∈ T i` across `i : Fin d`. -/
def halvingBlockingSet {α : Type*} [DecidableEq α] {d : ℕ} (A : Finset α)
    (T : Fin d → Finset (Finset α)) : Finset (Finset α) :=
  Finset.univ.biUnion (fun i : Fin d ↦
    (A.powersetCard i.val).biUnion (fun s ↦ (T i).image (fun t ↦ s ∪ t)))

/-- Unfolding characterization of `halvingBlockingSet`. -/
theorem halvingBlockingSet_def {α : Type*} [DecidableEq α] {d : ℕ} (A : Finset α)
    (T : Fin d → Finset (Finset α)) :
    halvingBlockingSet A T =
      Finset.univ.biUnion (fun i : Fin d ↦
        (A.powersetCard i.val).biUnion (fun s ↦ (T i).image (fun t ↦ s ∪ t))) := by
  rfl

@[simp, grind =]
theorem mem_halvingBlockingSet {α : Type*} [DecidableEq α] {d : ℕ} {A : Finset α}
    {T : Fin d → Finset (Finset α)} {e : Finset α} :
    e ∈ halvingBlockingSet A T ↔
      ∃ i : Fin d, ∃ s ∈ A.powersetCard i.val, ∃ t ∈ T i, s ∪ t = e := by
  simp [halvingBlockingSet]

/-- Uniformity of `halvingBlockingSet`: if `A` and `B` are disjoint and each `T i` consists of
`(d - i)`-element subsets of `B`, then `halvingBlockingSet A T ⊆ (A ∪ B).powersetCard d`. -/
theorem halvingBlockingSet_subset_powersetCard {α : Type*} [DecidableEq α] {d : ℕ}
    {A B : Finset α} {T : Fin d → Finset (Finset α)} (hAB : Disjoint A B)
    (hT : ∀ i : Fin d, T i ⊆ B.powersetCard (d - i.val)) :
    halvingBlockingSet A T ⊆ (A ∪ B).powersetCard d := by
  intro e he
  obtain ⟨i, s, hs, t, ht, rfl⟩ := mem_halvingBlockingSet.1 he
  obtain ⟨hsA, hscard⟩ := Finset.mem_powersetCard.1 hs
  obtain ⟨htB, htcard⟩ := Finset.mem_powersetCard.1 (hT i ht)
  have hst : Disjoint s t := Disjoint.mono hsA htB hAB
  refine Finset.mem_powersetCard.2 ⟨Finset.union_subset_union hsA htB, ?_⟩
  rw [Finset.card_union_of_disjoint hst, hscard, htcard]
  omega

/-- General cardinality upper bound for `halvingBlockingSet A T`. -/
theorem card_halvingBlockingSet_le {α : Type*} [DecidableEq α] {d : ℕ} (A : Finset α)
    (T : Fin d → Finset (Finset α)) :
    (halvingBlockingSet A T).card ≤ ∑ i : Fin d, A.card.choose i.val * (T i).card := by
  calc
    (halvingBlockingSet A T).card
      ≤ ∑ i : Fin d, ((A.powersetCard i.val).biUnion (fun s ↦ (T i).image (fun t ↦ s ∪ t))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ i : Fin d, ∑ s ∈ A.powersetCard i.val, ((T i).image (fun t ↦ s ∪ t)).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ i : Fin d, ∑ _s ∈ A.powersetCard i.val, (T i).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = ∑ i : Fin d, A.card.choose i.val * (T i).card := by
        simp [Finset.card_powersetCard]

private lemma union_inter_left_of_disjoint {α : Type*} [DecidableEq α] {A B s t : Finset α}
    (hAB : Disjoint A B) (hsA : s ⊆ A) (htB : t ⊆ B) :
    (s ∪ t) ∩ A = s := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  refine ⟨fun ⟨hxt, hxA⟩ ↦ hxt.elim id fun hxtB ↦ ?_, fun hxs ↦ ⟨Or.inl hxs, hsA hxs⟩⟩
  exact absurd (htB hxtB) (Finset.disjoint_left.1 hAB hxA)

private lemma union_inter_right_of_disjoint {α : Type*} [DecidableEq α] {A B s t : Finset α}
    (hAB : Disjoint A B) (hsA : s ⊆ A) (htB : t ⊆ B) :
    (s ∪ t) ∩ B = t := by
  rw [Finset.union_comm]
  exact union_inter_left_of_disjoint hAB.symm htB hsA

/-- Exact cardinality of `halvingBlockingSet A T` when `A` and `B` are disjoint and each `T i`
consists of subsets of `B`. -/
theorem card_halvingBlockingSet {α : Type*} [DecidableEq α] {d : ℕ} {A B : Finset α}
    {T : Fin d → Finset (Finset α)} (hAB : Disjoint A B)
    (hT : ∀ i : Fin d, ∀ t ∈ T i, t ⊆ B) :
    (halvingBlockingSet A T).card = ∑ i : Fin d, A.card.choose i.val * (T i).card := by
  rw [halvingBlockingSet_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_biUnion]
    · have hinner : ∀ s ∈ A.powersetCard i.val,
          ((T i).image (fun t ↦ s ∪ t)).card = (T i).card := by
        intro s hs
        have hsA : s ⊆ A := (Finset.mem_powersetCard.1 hs).1
        refine Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ heq ↦ ?_
        have h := congrArg (fun u : Finset α ↦ u ∩ B) heq
        simpa [union_inter_right_of_disjoint hAB hsA (hT i t₁ ht₁),
          union_inter_right_of_disjoint hAB hsA (hT i t₂ ht₂)] using h
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    · intro s₁ hs₁ s₂ hs₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.1 he₁
      obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.1 he₂
      have hs₁A : s₁ ⊆ A := (Finset.mem_powersetCard.1 hs₁).1
      have hs₂A : s₂ ⊆ A := (Finset.mem_powersetCard.1 hs₂).1
      have h := congrArg (fun u : Finset α ↦ u ∩ A) heq
      rw [union_inter_left_of_disjoint hAB hs₁A (hT i t₁ ht₁),
        union_inter_left_of_disjoint hAB hs₂A (hT i t₂ ht₂)] at h
      exact hne h.symm
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨s₁, hs₁, he₁'⟩ := Finset.mem_biUnion.1 he₁
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.1 he₁'
    obtain ⟨s₂, hs₂, he₂'⟩ := Finset.mem_biUnion.1 he₂
    obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.1 he₂'
    obtain ⟨hs₁A, hs₁c⟩ := Finset.mem_powersetCard.1 hs₁
    obtain ⟨hs₂A, hs₂c⟩ := Finset.mem_powersetCard.1 hs₂
    have h := congrArg (fun u : Finset α ↦ (u ∩ A).card) heq
    rw [union_inter_left_of_disjoint hAB hs₁A (hT i₁ t₁ ht₁),
      union_inter_left_of_disjoint hAB hs₂A (hT i₂ t₂ ht₂), hs₁c, hs₂c] at h
    exact hne (Fin.ext h.symm)

/-- Blocking property of `halvingBlockingSet`: if `A` and `B` are disjoint, `B` is nonempty, and
each `T i` is a `(d - i)`-blocking set on `B`, then `halvingBlockingSet A T` is a `d`-blocking set
on `A ∪ B`. -/
theorem isBlockingSet_halvingBlockingSet {α : Type*} [DecidableEq α] {d : ℕ} {A B : Finset α}
    {T : Fin d → Finset (Finset α)} (hAB : Disjoint A B) (hB : B.Nonempty)
    (hT : ∀ i : Fin d, IsBlockingSet (d - i.val) B (T i)) :
    IsBlockingSet d (A ∪ B) (halvingBlockingSet A T) := by
  refine isBlockingSet_def.2
    ⟨halvingBlockingSet_subset_powersetCard hAB (fun i ↦ (hT i).subset_powersetCard), ?_⟩
  intro X hX
  classical
  let S : Finset (Fin d) := Finset.univ.filter (fun j : Fin d ↦ X j ⊆ A)
  obtain ⟨b₀, hb₀B⟩ := hB
  obtain ⟨j₀, hj₀⟩ := hX.mem_iff.1 (Finset.mem_union_right A hb₀B)
  have hj₀_notS : j₀ ∉ S := by
    rw [Finset.mem_filter]
    rintro ⟨-, hj₀A⟩
    exact Finset.disjoint_left.1 hAB (hj₀A hj₀) hb₀B
  have hS_lt : S.card < d := by
    have hssub : S ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ S,
        fun heq ↦ hj₀_notS (heq ▸ Finset.mem_univ j₀)⟩
    simpa using Finset.card_lt_card hssub
  let i : Fin d := ⟨S.card, hS_lt⟩
  let f : Fin d → α := fun j ↦ (hX.nonempty j).choose
  have hfX : ∀ j, f j ∈ X j := fun j ↦ (hX.nonempty j).choose_spec
  have hfinj : Function.Injective f := fun j₁ j₂ heq ↦ hX.eq_of_mem (hfX j₁) (heq ▸ hfX j₂)
  let s : Finset α := S.image f
  have hs_mem : s ∈ A.powersetCard i.val := by
    refine Finset.mem_powersetCard.2 ⟨fun a ha ↦ ?_, ?_⟩
    · obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.1 ha
      exact (Finset.mem_filter.1 hjS).2 (hfX j)
    · exact Finset.card_image_of_injective S hfinj
  have hcard_compl : (Finset.univ \ S).card = d - i.val := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  let embC : Fin (d - i.val) ≃ ↥(Finset.univ \ S) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (Finset.univ \ S)).trans hcard_compl)).symm
  let Y : Fin (d - i.val) → Finset α := fun r ↦ X (embC r).1 ∩ B
  have hY : IsDPartition (d - i.val) B Y := by
    refine isDPartition_def.2 ⟨?_, ?_, ?_⟩
    · intro r
      have hr_notS : (embC r).1 ∉ S := (Finset.mem_sdiff.1 (embC r).2).2
      have hnot_sub : ¬ (X (embC r).1 ⊆ A) := fun hsub ↦
        hr_notS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub⟩)
      obtain ⟨y, hyX, hy_notA⟩ := Finset.not_subset.1 hnot_sub
      have hyAB : y ∈ A ∪ B := hX.subset _ hyX
      have hyB : y ∈ B := (Finset.mem_union.1 hyAB).resolve_left hy_notA
      exact ⟨y, Finset.mem_inter.2 ⟨hyX, hyB⟩⟩
    · intro r₁ r₂ hne
      have hjne : (embC r₁).1 ≠ (embC r₂).1 := Subtype.val_injective.ne (embC.injective.ne hne)
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hX.disjoint hjne)
    · intro v
      constructor
      · intro hvB
        obtain ⟨j, hvj⟩ := hX.mem_iff.1 (Finset.mem_union_right A hvB)
        have hj_notS : j ∉ S := by
          rw [Finset.mem_filter]
          rintro ⟨-, hjA⟩
          exact Finset.disjoint_left.1 hAB (hjA hvj) hvB
        have hj_sdiff : j ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj_notS⟩
        refine ⟨embC.symm ⟨j, hj_sdiff⟩, ?_⟩
        simp [Y, hvj, hvB]
      · rintro ⟨r, hvr⟩
        exact (Finset.mem_inter.1 hvr).2
  obtain ⟨t, htT, hall_t⟩ := blocksPartition_def.1 ((hT i).blocksPartition hY)
  refine blocksPartition_def.2 ⟨s ∪ t, mem_halvingBlockingSet.2 ⟨i, s, hs_mem, t, htT, rfl⟩, ?_⟩
  intro j
  by_cases hjS : j ∈ S
  · exact ⟨f j, Finset.mem_union_left t (Finset.mem_image_of_mem f hjS), hfX j⟩
  · have hj_sdiff : j ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjS⟩
    obtain ⟨y, hyt, hyY⟩ := hall_t (embC.symm ⟨j, hj_sdiff⟩)
    have hyXj : y ∈ X j := by
      have hyinter : y ∈ X j ∩ B := by simpa [Y] using hyY
      exact (Finset.mem_inter.1 hyinter).1
    exact ⟨y, Finset.mem_union_right s hyt, hyXj⟩

/-- Equal-halves blocking property of `halvingBlockingSet` (valid for all `k = A.card = B.card`,
including `k = 0` when `1 ≤ d`). -/
theorem isBlockingSet_halvingBlockingSet_of_card_eq {α : Type*} [DecidableEq α] {d : ℕ}
    {A B : Finset α} {T : Fin d → Finset (Finset α)} (hd : 1 ≤ d) (hAB : Disjoint A B)
    (hcard : A.card = B.card) (hT : ∀ i : Fin d, IsBlockingSet (d - i.val) B (T i)) :
    IsBlockingSet d (A ∪ B) (halvingBlockingSet A T) := by
  by_cases hB : B.Nonempty
  · exact isBlockingSet_halvingBlockingSet hAB hB hT
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    subst hB
    have hA : A = ∅ := Finset.card_eq_zero.1 (by simpa using hcard)
    subst hA
    exact (isBlockingSet_empty_of_card_lt (by simp; omega)).mono (Finset.empty_subset _)
      (halvingBlockingSet_subset_powersetCard hAB (fun i ↦ (hT i).subset_powersetCard))

/-- Halving recurrence on `minBlockingSize`: for every `1 ≤ d` and `k : ℕ`,
`φ_d(2k) ≤ φ_d(k) + ∑ i ∈ Ico 1 d, k.choose i * φ_{d - i}(k)`. -/
theorem minBlockingSize_two_mul {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    minBlockingSize d (2 * k) ≤
      minBlockingSize d k + ∑ i ∈ Finset.Ico 1 d, k.choose i * minBlockingSize (d - i) k := by
  let A : Finset (Fin (2 * k)) := Finset.univ.filter (fun x : Fin (2 * k) ↦ x.val < k)
  let B : Finset (Fin (2 * k)) := Finset.univ.filter (fun x : Fin (2 * k) ↦ k ≤ x.val)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 := (Finset.mem_filter.1 hxA).2
    have h2 := (Finset.mem_filter.1 hxB).2
    omega
  have hAB_union : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ lt_or_ge x.val k⟩
  have hA_card : A.card = k := by
    have hbij : A.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij
        (fun (x : Fin (2 * k)) (hx : x ∈ A) ↦ (⟨x.val, (Finset.mem_filter.1 hx).2⟩ : Fin k))
        ?_ ?_ ?_
      · exact fun _ _ ↦ Finset.mem_univ _
      · exact fun x₁ _ x₂ _ heq ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)
      · intro y _
        exact ⟨⟨y.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩
    simpa using hbij
  have hB_card : B.card = k := by
    have huniv : (A ∪ B).card = 2 * k := by
      rw [hAB_union, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hAB, hA_card] at huniv
    omega
  choose T hT_block hT_card using fun i : Fin d ↦
    exists_isBlockingSet_card_eq_minBlockingSize (V := B) (d - i.val)
  have hW_block : IsBlockingSet d (A ∪ B) (halvingBlockingSet A T) :=
    isBlockingSet_halvingBlockingSet_of_card_eq hd hAB (hA_card.trans hB_card.symm) hT_block
  have hle := minBlockingSize_le_card hW_block
  have hcard_W :
      (halvingBlockingSet A T).card ≤
        minBlockingSize d k + ∑ i ∈ Finset.Ico 1 d, k.choose i * minBlockingSize (d - i) k := by
    calc
      (halvingBlockingSet A T).card
        ≤ ∑ i : Fin d, A.card.choose i.val * (T i).card := card_halvingBlockingSet_le A T
      _ = ∑ i : Fin d, k.choose i.val * minBlockingSize (d - i.val) k := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hA_card, hT_card i, hB_card]
      _ = ∑ i ∈ Finset.range d, k.choose i * minBlockingSize (d - i) k :=
        Fin.sum_univ_eq_sum_range (fun i ↦ k.choose i * minBlockingSize (d - i) k) d
      _ = minBlockingSize d k + ∑ i ∈ Finset.Ico 1 d, k.choose i * minBlockingSize (d - i) k := by
        rw [Finset.sum_range_eq_add_Ico _ hd]
        simp
  have huniv_card : (A ∪ B).card = 2 * k := by
    rw [hAB_union, Finset.card_univ, Fintype.card_fin]
  rw [huniv_card] at hle
  exact hle.trans hcard_W

/-- Single-vertex deletion blocking construction: given a vertex `x`, a `(d - 1)`-uniform family `A`
on `V.erase x`, and a `d`-uniform family `B` on `V.erase x`, `deletionBlockingSet x A B` adds `x`
to each hyperedge of `A` and takes the union with `B`. -/
def deletionBlockingSet {α : Type*} [DecidableEq α] (x : α) (A B : Finset (Finset α)) :
    Finset (Finset α) :=
  A.image (insert x) ∪ B

/-- Unfolding characterization of `deletionBlockingSet`. -/
theorem deletionBlockingSet_def {α : Type*} [DecidableEq α] (x : α) (A B : Finset (Finset α)) :
    deletionBlockingSet x A B = A.image (insert x) ∪ B := by
  rfl

@[simp, grind =]
theorem mem_deletionBlockingSet {α : Type*} [DecidableEq α] {x : α} {A B : Finset (Finset α)}
    {e : Finset α} :
    e ∈ deletionBlockingSet x A B ↔ (∃ a ∈ A, insert x a = e) ∨ e ∈ B := by
  simp [deletionBlockingSet]

/-- General cardinality upper bound `(deletionBlockingSet x A B).card ≤ A.card + B.card`. -/
theorem card_deletionBlockingSet_le {α : Type*} [DecidableEq α] (x : α) (A B : Finset (Finset α)) :
    (deletionBlockingSet x A B).card ≤ A.card + B.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)

/-- Exact cardinality `(deletionBlockingSet x A B).card = A.card + B.card` when no hyperedge of `A`
or `B` contains `x`. -/
theorem card_deletionBlockingSet {α : Type*} [DecidableEq α] {x : α} {A B : Finset (Finset α)}
    (hA : ∀ a ∈ A, x ∉ a) (hB : ∀ b ∈ B, x ∉ b) :
    (deletionBlockingSet x A B).card = A.card + B.card := by
  rw [deletionBlockingSet_def, Finset.card_union_of_disjoint]
  · congr 1
    refine Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ heq ↦ ?_
    have h := congrArg (fun s : Finset α ↦ s.erase x) heq
    simpa [Finset.erase_insert (hA a₁ ha₁), Finset.erase_insert (hA a₂ ha₂)] using h
  · rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 heA
    exact hB _ heB (Finset.mem_insert_self x a)

/-- Uniformity of `deletionBlockingSet`: when `1 ≤ d`, `x ∈ V`, `A ⊆ (V.erase x).powersetCard
(d - 1)`, and `B ⊆ (V.erase x).powersetCard d`, `deletionBlockingSet x A B ⊆ V.powersetCard d`. -/
theorem deletionBlockingSet_subset_powersetCard {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {x : α} {A B : Finset (Finset α)} (hd : 1 ≤ d) (hx : x ∈ V)
    (hA : A ⊆ (V.erase x).powersetCard (d - 1)) (hB : B ⊆ (V.erase x).powersetCard d) :
    deletionBlockingSet x A B ⊆ V.powersetCard d := by
  intro e he
  rcases mem_deletionBlockingSet.1 he with ⟨a, haA, rfl⟩ | heB
  · obtain ⟨haV, hacard⟩ := Finset.mem_powersetCard.1 (hA haA)
    have hx_not : x ∉ a := fun hxa ↦ (Finset.mem_erase.1 (haV hxa)).1 rfl
    refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
    · exact Finset.insert_subset_iff.2 ⟨hx, haV.trans (Finset.erase_subset x V)⟩
    · rw [Finset.card_insert_of_notMem hx_not, hacard]
      omega
  · obtain ⟨hbV, hbcard⟩ := Finset.mem_powersetCard.1 (hB heB)
    exact Finset.mem_powersetCard.2 ⟨hbV.trans (Finset.erase_subset x V), hbcard⟩

/-- Blocking property of `deletionBlockingSet`: for `1 ≤ d` and `x ∈ V`, if `A` is a
`(d - 1)`-blocking set on `V.erase x` and `B` is a `d`-blocking set on `V.erase x`, then
`deletionBlockingSet x A B` is a `d`-blocking set on `V`. -/
theorem isBlockingSet_deletionBlockingSet {α : Type*} [DecidableEq α] {d : ℕ} {V : Finset α}
    {x : α} {A B : Finset (Finset α)} (hd : 1 ≤ d) (hx : x ∈ V)
    (hA : IsBlockingSet (d - 1) (V.erase x) A) (hB : IsBlockingSet d (V.erase x) B) :
    IsBlockingSet d V (deletionBlockingSet x A B) := by
  refine isBlockingSet_def.2 ⟨deletionBlockingSet_subset_powersetCard hd hx hA.subset_powersetCard
    hB.subset_powersetCard, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  intro X hX
  obtain ⟨j₀, hxj₀⟩ := hX.mem_iff.1 hx
  by_cases hne : ((X j₀).erase x).Nonempty
  · let Y : Fin (m + 1) → Finset α := fun j ↦ (X j).erase x
    have hY : IsDPartition (m + 1) (V.erase x) Y := by
      refine isDPartition_def.2 ⟨?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = j₀
        · exact hj ▸ hne
        · have hx_not : x ∉ X j := Finset.disjoint_right.1 (hX.disjoint hj) hxj₀
          simpa [Y, Finset.erase_eq_of_notMem hx_not] using hX.nonempty j
      · intro i j hij
        exact Disjoint.mono (Finset.erase_subset x (X i)) (Finset.erase_subset x (X j))
          (hX.disjoint hij)
      · intro v
        simp only [Y, Finset.mem_erase, hX.mem_iff]
        exact ⟨fun ⟨hvx, j, hvj⟩ ↦ ⟨j, hvx, hvj⟩, fun ⟨j, hvx, hvj⟩ ↦ ⟨hvx, j, hvj⟩⟩
    obtain ⟨b, hbB, hall⟩ := blocksPartition_def.1 (hB.blocksPartition hY)
    refine blocksPartition_def.2 ⟨b, mem_deletionBlockingSet.2 (Or.inr hbB), fun j ↦ ?_⟩
    obtain ⟨y, hyb, hyY⟩ := hall j
    exact ⟨y, hyb, Finset.mem_of_mem_erase hyY⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    let Y : Fin m → Finset α := fun r ↦ X (j₀.succAbove r)
    have hY : IsDPartition m (V.erase x) Y := by
      refine isDPartition_def.2 ⟨fun r ↦ hX.nonempty _, ?_, ?_⟩
      · intro r₁ r₂ hr
        exact hX.disjoint (Fin.succAbove_right_injective.ne hr)
      · intro v
        rw [Finset.mem_erase]
        constructor
        · rintro ⟨hvx, hvV⟩
          obtain ⟨j, hvj⟩ := hX.mem_iff.1 hvV
          have hjj₀ : j ≠ j₀ := by
            intro hj_eq
            have hmem : v ∈ (X j₀).erase x := Finset.mem_erase.2 ⟨hvx, hj_eq ▸ hvj⟩
            rw [hne] at hmem
            exact Finset.notMem_empty v hmem
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjj₀
          exact ⟨r, hvj⟩
        · rintro ⟨r, hvr⟩
          have hne_j₀ : j₀.succAbove r ≠ j₀ := Fin.succAbove_ne j₀ r
          have hvx : v ≠ x := fun heq ↦
            Finset.disjoint_left.1 (hX.disjoint hne_j₀) (heq ▸ hvr) hxj₀
          exact ⟨hvx, hX.subset _ hvr⟩
    have hA' : IsBlockingSet m (V.erase x) A := by simpa using hA
    obtain ⟨a, haA, hall⟩ := blocksPartition_def.1 (hA'.blocksPartition hY)
    refine blocksPartition_def.2
      ⟨insert x a, mem_deletionBlockingSet.2 (Or.inl ⟨a, haA, rfl⟩), fun j ↦ ?_⟩
    by_cases hjj₀ : j = j₀
    · exact ⟨x, Finset.mem_insert_self x a, hjj₀ ▸ hxj₀⟩
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjj₀
      obtain ⟨y, hya, hyY⟩ := hall r
      exact ⟨y, Finset.mem_insert_of_mem hya, hyY⟩

/-- Unrestricted single-vertex deletion recurrence: for all `1 ≤ d` and `n : ℕ`,
`φ_d(n) ≤ φ_{d - 1}(n - 1) + φ_d(n - 1)`. -/
theorem minBlockingSize_le_add_pred {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    minBlockingSize d n ≤ minBlockingSize (d - 1) (n - 1) + minBlockingSize d (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [minBlockingSize_eq_zero_of_lt hd]
  · let V : Finset (Fin n) := Finset.univ
    let x : Fin n := ⟨0, hn⟩
    have hx : x ∈ V := Finset.mem_univ x
    have hcard_erase : (V.erase x).card = n - 1 := by
      rw [Finset.card_erase_of_mem hx, Finset.card_univ, Fintype.card_fin]
    obtain ⟨A, hA, hA_card⟩ :=
      exists_isBlockingSet_card_eq_minBlockingSize (V := V.erase x) (d - 1)
    obtain ⟨B, hB, hB_card⟩ :=
      exists_isBlockingSet_card_eq_minBlockingSize (V := V.erase x) d
    have hblock := isBlockingSet_deletionBlockingSet hd hx hA hB
    have hle := minBlockingSize_le_card hblock
    have hV_card : V.card = n := by simp [V]
    rw [hV_card] at hle
    calc
      minBlockingSize d n ≤ (deletionBlockingSet x A B).card := hle
      _ ≤ A.card + B.card := card_deletionBlockingSet_le x A B
      _ = minBlockingSize (d - 1) (n - 1) + minBlockingSize d (n - 1) := by
        rw [hA_card, hB_card, hcard_erase]

/-- Single-vertex deletion recurrence for all `d, n : ℕ` with `d < n`:
`φ_d(n) ≤ φ_{d - 1}(n - 1) + φ_d(n - 1)`. -/
theorem minBlockingSize_le_add_pred_of_lt {d n : ℕ} (hn : d < n) :
    minBlockingSize d n ≤ minBlockingSize (d - 1) (n - 1) + minBlockingSize d (n - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hempty : IsBlockingSet 0 (Finset.univ : Finset (Fin n)) ∅ := by
      refine isBlockingSet_def.2 ⟨Finset.empty_subset _, fun X hX ↦ ?_⟩
      have huniv_empty : (Finset.univ : Finset (Fin n)) = ∅ := isDPartition_zero_iff.1 hX
      exact absurd (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (huniv_empty ▸ Finset.notMem_empty _)
    have hle := minBlockingSize_le_card hempty
    have hzero : minBlockingSize 0 n = 0 := by simpa using hle
    simp [hzero]
  · exact minBlockingSize_le_add_pred hd n

/-- Parity-reduction bound combining even identity and odd single-vertex deletion: for all `1 ≤ d`
and `n : ℕ`, `φ_d(n) ≤ φ_d(2 * (n / 2)) + φ_{d - 1}(n - 1)`. -/
theorem minBlockingSize_le_two_mul_div_two_add {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    minBlockingSize d n ≤ minBlockingSize d (2 * (n / 2)) + minBlockingSize (d - 1) (n - 1) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hdiv : 2 * (2 * k / 2) = 2 * k := by omega
    rw [hdiv]
    exact Nat.le_add_right _ _
  · have hdiv : 2 * ((2 * k + 1) / 2) = 2 * k := by omega
    rw [hdiv, Nat.add_sub_cancel]
    have hstep := minBlockingSize_le_add_pred hd (2 * k + 1)
    rw [Nat.add_sub_cancel] at hstep
    exact hstep.trans_eq (add_comm _ _)

end Recurrences

/-! ### Recursive leading-term constants `γ_d` and upper bound `< 0.86 / (d - 1)!` -/

section GammaConst

/-- Recursive leading-term constant `γ_d` for higher-dimensional blocking sets: `γ_0 = 0`,
`γ_1 = 1`, `γ_2 = 1`, `γ_3 = 1 / 3`, and for `d ≥ 4`,
`γ_d = (1 / (2 ^ (d - 1) - 1)) * ∑ i ∈ Ico 1 d, γ_{d - i} / i!`. -/
noncomputable def gammaConst : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1 / 3
  | d + 4 =>
    (1 / ((2 : ℝ) ^ (d + 3) - 1)) *
      ∑ i ∈ (Finset.Ico 1 (d + 4)).attach,
        gammaConst (d + 4 - i.1) / (i.1.factorial : ℝ)
termination_by d => d
decreasing_by
  have hi := (Finset.mem_Ico.1 i.2).1
  omega

@[simp, grind =]
theorem gammaConst_zero : gammaConst 0 = 0 := by
  simp [gammaConst]

@[simp, grind =]
theorem gammaConst_one : gammaConst 1 = 1 := by
  simp [gammaConst]

@[simp, grind =]
theorem gammaConst_two : gammaConst 2 = 1 := by
  simp [gammaConst]

@[simp, grind =]
theorem gammaConst_three : gammaConst 3 = 1 / 3 := by
  simp [gammaConst]

/-- Defining recurrence for `gammaConst d` when `4 ≤ d`. -/
theorem gammaConst_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    gammaConst d =
      (1 / ((2 : ℝ) ^ (d - 1) - 1)) *
        ∑ i ∈ Finset.Ico 1 d, gammaConst (d - i) / (i.factorial : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 4 := ⟨d - 4, (Nat.sub_add_cancel hd).symm⟩
  rw [gammaConst, Finset.sum_attach (Finset.Ico 1 (k + 4))
    (fun i ↦ gammaConst (k + 4 - i) / (i.factorial : ℝ))]
  rfl

/-- Rearranged recurrence `(2 ^ (d - 1) - 1) * γ_d = ∑ i ∈ Ico 1 d, γ_{d - i} / i!` for `4 ≤ d`. -/
theorem two_pow_sub_one_mul_gammaConst {d : ℕ} (hd : 4 ≤ d) :
    ((2 : ℝ) ^ (d - 1) - 1) * gammaConst d =
      ∑ i ∈ Finset.Ico 1 d, gammaConst (d - i) / (i.factorial : ℝ) := by
  have hpow : (1 : ℝ) < (2 : ℝ) ^ (d - 1) :=
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hne : (2 : ℝ) ^ (d - 1) - 1 ≠ 0 := sub_ne_zero.2 hpow.ne'
  rw [gammaConst_of_four_le hd, ← mul_assoc, mul_one_div_cancel hne, one_mul]

/-- `gammaConst d` is nonnegative for every `d : ℕ`. -/
theorem gammaConst_nonneg (d : ℕ) : 0 ≤ gammaConst d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases lt_or_ge d 4 with hd4 | hd4
    · rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;> norm_num
    · rw [gammaConst_of_four_le hd4]
      have hpow : (1 : ℝ) < (2 : ℝ) ^ (d - 1) :=
        one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      refine mul_nonneg (by linarith [one_div_pos.2 (sub_pos.2 hpow)]) ?_
      refine Finset.sum_nonneg fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
      have hfac : (0 : ℝ) ≤ (i.factorial : ℝ) := by positivity
      exact div_nonneg (ih (d - i) (by omega)) hfac

/-- `gammaConst d` is strictly positive for every `1 ≤ d`. -/
theorem gammaConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < gammaConst d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases lt_or_ge d 4 with hd4 | hd4
    · rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl <;> norm_num
    · rw [gammaConst_of_four_le hd4]
      have hpow : (1 : ℝ) < (2 : ℝ) ^ (d - 1) :=
        one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      refine mul_pos (one_div_pos.2 (sub_pos.2 hpow)) ?_
      have hmem1 : 1 ∈ Finset.Ico 1 d := Finset.mem_Ico.2 ⟨le_refl 1, by omega⟩
      have hterm1 : 0 < gammaConst (d - 1) / ((1 : ℕ).factorial : ℝ) := by
        simpa using ih (d - 1) (by omega) (by omega)
      exact Finset.sum_pos' (fun i _ ↦ div_nonneg (gammaConst_nonneg _) (by positivity))
        ⟨1, hmem1, hterm1⟩

private lemma sum_Ico_inv_factorial_mul_factorial {d : ℕ} (hd : 1 ≤ d) :
    (∑ i ∈ Finset.Ico 1 d, (1 : ℝ) / ((i.factorial : ℝ) * ((d - 1 - i).factorial : ℝ))) =
      ((2 : ℝ) ^ (d - 1) - 1) / ((d - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  simp only [Nat.add_sub_cancel]
  have hterm :
      ∀ i ∈ Finset.Ico 1 (m + 1),
        (1 : ℝ) / ((i.factorial : ℝ) * ((m - i).factorial : ℝ)) =
          (m.choose i : ℝ) * ((m.factorial : ℝ))⁻¹ := by
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hi).2
    have hchoose := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial him)
    push_cast at hchoose
    have hi_ne : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hmi_ne : ((m - i).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m - i)
    have hm_ne : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    rw [← div_eq_mul_inv, div_eq_div_iff (mul_ne_zero hi_ne hmi_ne) hm_ne]
    linarith
  have hsum_choose : (∑ i ∈ Finset.Ico 1 (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m - 1 := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (Nat.sum_range_choose m)
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)] at hnat
    push_cast at hnat
    simp only [Nat.choose_zero_right, Nat.cast_one] at hnat
    linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_choose, div_eq_mul_inv]

/-- Comparison with the trivial star constant: for every `1 ≤ d`, `γ_d ≤ 1 / (d - 1)!`. -/
theorem gammaConst_le_inv_factorial {d : ℕ} (hd : 1 ≤ d) :
    gammaConst d ≤ 1 / ((d - 1).factorial : ℝ) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases lt_or_ge d 4 with hd4 | hd4
    · rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl <;> norm_num
    · have hpow : (1 : ℝ) < (2 : ℝ) ^ (d - 1) :=
        one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) - 1 := sub_pos.2 hpow
      have hsum_le :
          (∑ i ∈ Finset.Ico 1 d, gammaConst (d - i) / (i.factorial : ℝ)) ≤
            ((2 : ℝ) ^ (d - 1) - 1) / ((d - 1).factorial : ℝ) := by
        rw [← sum_Ico_inv_factorial_mul_factorial hd]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_lt : i < d := (Finset.mem_Ico.1 hi).2
        have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
        have hstep := ih (d - i) (by omega) (by omega)
        rw [show d - i - 1 = d - 1 - i by omega] at hstep
        calc
          gammaConst (d - i) / (i.factorial : ℝ)
            ≤ (1 / ((d - 1 - i).factorial : ℝ)) / (i.factorial : ℝ) := by gcongr
          _ = 1 / ((i.factorial : ℝ) * ((d - 1 - i).factorial : ℝ)) := by ring
      rw [gammaConst_of_four_le hd4]
      calc
        (1 / ((2 : ℝ) ^ (d - 1) - 1)) *
            (∑ i ∈ Finset.Ico 1 d, gammaConst (d - i) / (i.factorial : ℝ))
          ≤ (1 / ((2 : ℝ) ^ (d - 1) - 1)) *
              (((2 : ℝ) ^ (d - 1) - 1) / ((d - 1).factorial : ℝ)) := by gcongr
        _ = 1 / ((d - 1).factorial : ℝ) := by
          field_simp [hpos.ne']

/-- Improved leading-term constant bound: for every `d ≥ 3`, `γ_d < 0.86 / (d - 1)!`. -/
theorem gammaConst_lt_point86_div_factorial {d : ℕ} (hd : 3 ≤ d) :
    gammaConst d < (0.86 : ℝ) / ((d - 1).factorial : ℝ) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases lt_or_ge d 4 with hd4 | hd4
    · obtain rfl : d = 3 := by omega
      norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, d = m + 4 := ⟨d - 4, (Nat.sub_add_cancel hd4).symm⟩
      let g : ℕ → ℝ := fun i ↦
        (0.86 : ℝ) / ((i.factorial : ℝ) * ((m + 3 - i).factorial : ℝ))
      have hsum_g :
          (∑ i ∈ Finset.Ico 1 (m + 4), g i) =
            ((2 : ℝ) ^ (m + 3) - 1) * (0.86 : ℝ) / ((m + 3).factorial : ℝ) := by
        have h1 := sum_Ico_inv_factorial_mul_factorial (d := m + 4) (by omega)
        rw [show m + 4 - 1 = m + 3 by rfl] at h1
        have hmul :
            (∑ i ∈ Finset.Ico 1 (m + 4), g i) =
              (0.86 : ℝ) *
                ∑ i ∈ Finset.Ico 1 (m + 4),
                  (1 : ℝ) / ((i.factorial : ℝ) * ((m + 3 - i).factorial : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [g]
          ring
        rw [hmul, h1]
        ring
      have hhead_le :
          (∑ i ∈ Finset.Ico 1 (m + 1),
              gammaConst (m + 4 - i) / (i.factorial : ℝ)) ≤
            ∑ i ∈ Finset.Ico 1 (m + 1), g i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
        have him : i < m + 1 := (Finset.mem_Ico.1 hi).2
        have hlt := (ih (m + 4 - i) (by omega) (by omega)).le
        rw [show m + 4 - i - 1 = m + 3 - i by omega] at hlt
        calc
          gammaConst (m + 4 - i) / (i.factorial : ℝ)
            ≤ ((0.86 : ℝ) / ((m + 3 - i).factorial : ℝ)) / (i.factorial : ℝ) := by gcongr
          _ = g i := by dsimp only [g]; ring
      have hsplit_actual :
          (∑ i ∈ Finset.Ico 1 (m + 4), gammaConst (m + 4 - i) / (i.factorial : ℝ)) =
            (∑ i ∈ Finset.Ico 1 (m + 1), gammaConst (m + 4 - i) / (i.factorial : ℝ)) +
              (gammaConst 3 / ((m + 1).factorial : ℝ) +
                gammaConst 2 / ((m + 2).factorial : ℝ) +
                gammaConst 1 / ((m + 3).factorial : ℝ)) := by
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 3),
          Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 2),
          Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
        have h1 : m + 4 - (m + 1) = 3 := by omega
        have h2 : m + 4 - (m + 2) = 2 := by omega
        have h3 : m + 4 - (m + 3) = 1 := by omega
        rw [h1, h2, h3]
        ring
      have hsplit_g :
          (∑ i ∈ Finset.Ico 1 (m + 4), g i) =
            (∑ i ∈ Finset.Ico 1 (m + 1), g i) +
              (g (m + 1) + g (m + 2) + g (m + 3)) := by
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 3),
          Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 2),
          Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
        ring
      have htail_diff :
          (gammaConst 3 / ((m + 1).factorial : ℝ) +
              gammaConst 2 / ((m + 2).factorial : ℝ) +
              gammaConst 1 / ((m + 3).factorial : ℝ)) -
            (g (m + 1) + g (m + 2) + g (m + 3)) =
            (-29 * (((m + 4 : ℕ) : ℝ) ^ 2) + 129 * ((m + 4 : ℕ) : ℝ) - 58) /
              (300 * ((m + 3).factorial : ℝ)) := by
        have hs1 : m + 3 - (m + 1) = 2 := by omega
        have hs2 : m + 3 - (m + 2) = 1 := by omega
        have hs3 : m + 3 - (m + 3) = 0 := by omega
        have hf2 : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ (m + 1)]
          push_cast
          ring
        have hf3 :
            ((m + 3).factorial : ℝ) =
              ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ (m + 2), Nat.cast_mul, hf2]
          push_cast
          ring
        have hf1_ne : ((m + 1).factorial : ℝ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (m + 1)
        have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
        have hm3_ne : (m : ℝ) + 3 ≠ 0 := by positivity
        dsimp only [g]
        rw [gammaConst_three, gammaConst_two, gammaConst_one, hs1, hs2, hs3]
        simp only [Nat.factorial_two, Nat.factorial_one, Nat.factorial_zero, Nat.cast_ofNat,
          Nat.cast_one]
        rw [hf3, hf2]
        field_simp [hf1_ne, hm2_ne, hm3_ne]
        push_cast
        ring
      have hquad_neg :
          (-29 * (((m + 4 : ℕ) : ℝ) ^ 2) + 129 * ((m + 4 : ℕ) : ℝ) - 58) /
              (300 * ((m + 3).factorial : ℝ)) < 0 := by
        have hnum : -29 * (((m + 4 : ℕ) : ℝ) ^ 2) + 129 * ((m + 4 : ℕ) : ℝ) - 58 < 0 := by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hexp :
              -29 * (((m + 4 : ℕ) : ℝ) ^ 2) + 129 * ((m + 4 : ℕ) : ℝ) - 58 =
                -29 * (m : ℝ) ^ 2 - 103 * (m : ℝ) - 6 := by
            push_cast
            ring
          rw [hexp]
          nlinarith [sq_nonneg (m : ℝ)]
        have hden : (0 : ℝ) < 300 * ((m + 3).factorial : ℝ) := by
          have : (0 : ℝ) < ((m + 3).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos (m + 3)
          positivity
        exact div_neg_of_neg_of_pos hnum hden
      have hsum_lt :
          (∑ i ∈ Finset.Ico 1 (m + 4), gammaConst (m + 4 - i) / (i.factorial : ℝ)) <
            ((2 : ℝ) ^ (m + 3) - 1) * (0.86 : ℝ) / ((m + 3).factorial : ℝ) := by
        rw [← hsum_g, hsplit_actual, hsplit_g]
        linarith
      have hpow : (1 : ℝ) < (2 : ℝ) ^ (m + 3) :=
        one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 3) - 1 := sub_pos.2 hpow
      have hrec := two_pow_sub_one_mul_gammaConst (d := m + 4) (by omega)
      rw [show m + 4 - 1 = m + 3 by rfl] at hrec ⊢
      rw [← hrec, mul_div_assoc] at hsum_lt
      exact lt_of_mul_lt_mul_left hsum_lt hpos.le

end GammaConst

end Papers.arxiv_2505_15362
