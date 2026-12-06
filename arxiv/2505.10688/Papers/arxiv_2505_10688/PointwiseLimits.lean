module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan-Cristian Anghelina, Radu Miculescu,
   Alexandru Mihail, "The canonical projection associated with a mixed possibly infinite
   iterated function system", arXiv:2505.10688, https://arxiv.org/abs/2505.10688. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10688.MixedSystem
public import Papers.arxiv_2505_10688.Preliminaries
public import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteProjection
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
import PaperLib.Dynamics.IteratedFunctionSystem.MixedInfinite
import PaperLib.Topology.MetricSpace.LipschitzSeminorm

/-!
# Pointwise Limit Maps and Symbolic Properties for Mixed IIFS

This module formalizes the first half of Section 3 (`Code_space_of_mIIFS.tex`, lines 700–1139) of
Bogdan-Cristian Anghelina, Radu Miculescu, and Alexandru Mihail, *"The canonical projection
associated with a mixed possibly infinite iterated function system"* (`arXiv:2505.10688`):

1. **Prefix splitting and left-index bounds**: suffix shifting `codeDrop`, the last left-letter
   cutoff `lastILen` ($n^*$), and divergence of prefix left-symbol counts on $\Sigma_1(I, J)$.
2. **Uniform Cauchy bounds and pointwise convergence**: `dist_self_wordMap_le_pointRadius`,
   exponential Cauchy bounds `dist_wordMap_codePrefix_le` and
   `dist_wordMap_codePrefix_le_of_notMem_Sigma1`, `cauchySeq_wordMap_codePrefix`, and `prop_3_1`.
3. **The pointwise limit map $a_\alpha$ and uniform convergence**: `limitMap`,
   `tendsto_wordMap_codePrefix_limitMap`, `eq_limitMap_of_tendsto`, quantitative tail bounds,
   uniform convergence on bounded sets `tendstoUniformlyOn_wordMap_codePrefix_limitMap`, and
   `cor_3_2`.
4. **Structural properties of $a_\alpha$**: attractor membership `limitMap_mem_pointAttractor`,
   `limitMap_mem_setAttractor`, `prop_3_3`, nonexpansiveness `lipschitzWith_limitMap` and
   `prop_3_4_a`, constancy on $\Sigma_1(I, J)$ (`prop_3_4_b`), shift-prepend equivariance
   `limitMap_tau` / `prop_3_5` / `limitMap_codeConcat`, and Hausdorff approximation on bounded sets
   `prop_3_6`.
5. **Attractor unions, nested cell intersections, and branch inclusion**: `remark_3_7`, `prop_3_8`,
   nested closed-cell convergence and intersections `prop_3_9_a` and `prop_3_9_b`, and
   `lemma_3_10` ($A_{a_\alpha(x)} \subseteq A_x$).

## Main declarations

- `Papers.arxiv_2505_10688.codeDrop`, `Papers.arxiv_2505_10688.codeConcat_codePrefix_codeDrop`,
  `Papers.arxiv_2505_10688.codePrefix_add`, `Papers.arxiv_2505_10688.lastILen`,
  `Papers.arxiv_2505_10688.not_isLeft_of_lastILen_le`,
  `Papers.arxiv_2505_10688.tendsto_finiteCountI_codePrefix`
- `Papers.arxiv_2505_10688.dist_self_wordMap_le_pointRadius`,
  `Papers.arxiv_2505_10688.dist_wordMap_codePrefix_le`,
  `Papers.arxiv_2505_10688.dist_wordMap_codePrefix_le_of_notMem_Sigma1`,
  `Papers.arxiv_2505_10688.cauchySeq_wordMap_codePrefix`,
  `Papers.arxiv_2505_10688.prop_3_1`
- `Papers.arxiv_2505_10688.limitMap`,
  `Papers.arxiv_2505_10688.tendsto_wordMap_codePrefix_limitMap`,
  `Papers.arxiv_2505_10688.eq_limitMap_of_tendsto`,
  `Papers.arxiv_2505_10688.dist_wordMap_codePrefix_limitMap_le`,
  `Papers.arxiv_2505_10688.dist_wordMap_codePrefix_limitMap_le_of_notMem_Sigma1`,
  `Papers.arxiv_2505_10688.tendstoUniformlyOn_wordMap_codePrefix_limitMap`,
  `Papers.arxiv_2505_10688.cor_3_2`
- `Papers.arxiv_2505_10688.limitMap_mem_pointAttractor`,
  `Papers.arxiv_2505_10688.limitMap_mem_setAttractor`,
  `Papers.arxiv_2505_10688.prop_3_3`,
  `Papers.arxiv_2505_10688.lipschitzWith_limitMap`,
  `Papers.arxiv_2505_10688.prop_3_4_a`,
  `Papers.arxiv_2505_10688.prop_3_4_b`,
  `Papers.arxiv_2505_10688.subsingleton_range_limitMap_of_mem_Sigma1`,
  `Papers.arxiv_2505_10688.limitMap_tau`,
  `Papers.arxiv_2505_10688.prop_3_5`,
  `Papers.arxiv_2505_10688.limitMap_codeConcat`,
  `Papers.arxiv_2505_10688.prop_3_6`
- `Papers.arxiv_2505_10688.remark_3_7`,
  `Papers.arxiv_2505_10688.prop_3_8`,
  `Papers.arxiv_2505_10688.isClosedBounded_closure_wordMap_image`,
  `Papers.arxiv_2505_10688.isClosedBounded_closure_limitMap_image`,
  `Papers.arxiv_2505_10688.prop_3_9_a`,
  `Papers.arxiv_2505_10688.prop_3_9_b`,
  `Papers.arxiv_2505_10688.pointAttractor_wordMap_subset`,
  `Papers.arxiv_2505_10688.lemma_3_10`

## Source correspondence

- Proposition 3.1 (`Code_space_of_mIIFS.tex`, lines 700–795):
  `dist_self_wordMap_le_pointRadius`, `dist_wordMap_codePrefix_le`,
  `dist_wordMap_codePrefix_le_of_notMem_Sigma1`, `cauchySeq_wordMap_codePrefix`, `prop_3_1`.
- Limit map $a_\alpha$ and Corollary 3.2 (lines 798–824): `limitMap`,
  `tendsto_wordMap_codePrefix_limitMap`, `eq_limitMap_of_tendsto`,
  `tendstoUniformlyOn_wordMap_codePrefix_limitMap`, `cor_3_2`.
- Proposition 3.3 (lines 828–855): `limitMap_mem_pointAttractor`, `limitMap_mem_setAttractor`,
  `prop_3_3`.
- Proposition 3.4 (lines 859–890): `lipschitzWith_limitMap`, `prop_3_4_a`, `prop_3_4_b`,
  `subsingleton_range_limitMap_of_mem_Sigma1`.
- Proposition 3.5 (lines 894–913): `limitMap_tau`, `prop_3_5`, `limitMap_codeConcat`.
- Proposition 3.6 (lines 917–952): `prop_3_6`.
- Remark 3.7 (lines 956–963): `remark_3_7`.
- Proposition 3.8 (lines 967–995): `prop_3_8`.
- Proposition 3.9 (lines 999–1107): `lastILen`, `codeDrop`, `prop_3_9_a`, `prop_3_9_b`.
- Lemma 3.10 (lines 1111–1138): `lemma_3_10`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_10688

open Set Filter
open scoped NNReal Topology

/-! ### 1. Suffix Shifts, Left-Letter Cutoffs, and Prefix Count Divergence -/

section SymbolicHelpers

/-- Dropping the first `n` symbols of an infinite code `α : CodeSpace Θ`. -/
@[expose] def codeDrop {Θ : Type*} (α : CodeSpace Θ) (n : ℕ) : CodeSpace Θ :=
  CodeSpace.ofSeq (Dynamics.seqShift^[n] α.toSeq)

/-- Definitional unfolding of `codeDrop`. -/
lemma codeDrop_def {Θ : Type*} (α : CodeSpace Θ) (n : ℕ) :
    codeDrop α n = CodeSpace.ofSeq (Dynamics.seqShift^[n] α.toSeq) := rfl

/-- Coordinates of `codeDrop α n` equal shifted coordinates of `α`. -/
@[simp, grind =]
lemma codeDrop_toSeq {Θ : Type*} (α : CodeSpace Θ) (n k : ℕ) :
    (codeDrop α n).toSeq k = α.toSeq (k + n) := by
  rw [codeDrop_def, CodeSpace.toSeq_ofSeq, Dynamics.seqShift_iterate]

/-- Dropping zero symbols leaves `α` unchanged. -/
@[simp, grind =]
lemma codeDrop_zero {Θ : Type*} (α : CodeSpace Θ) : codeDrop α 0 = α := by
  apply CodeSpace.toSeq_injective
  ext k
  simp

/-- Reconstructing `α` by concatenating its length-`n` prefix and its `n`-shifted tail. -/
lemma codeConcat_codePrefix_codeDrop {Θ : Type*} (α : CodeSpace Θ) (n : ℕ) :
    codeConcat (codePrefix α n) (codeDrop α n) = α := by
  apply CodeSpace.toSeq_injective
  change Dynamics.seqAppendWord (Dynamics.seqRestrict α.toSeq n)
    (Dynamics.seqShift^[n] α.toSeq) = α.toSeq
  exact Dynamics.seqAppendWord_seqRestrict_seqShift α.toSeq n

/-- Prefix decomposition `codePrefix α (n + k) = codePrefix α n ++ codePrefix (codeDrop α n) k`. -/
lemma codePrefix_add {Θ : Type*} (α : CodeSpace Θ) (n k : ℕ) :
    codePrefix α (n + k) = codePrefix α n ++ codePrefix (codeDrop α n) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, codePrefix_succ_append, ih, codePrefix_succ_append, List.append_assoc]
    congr 2
    have h1 : (codeDrop α n).toSeq k = α.toSeq (n + k) := by rw [codeDrop_toSeq, add_comm]
    exact congrArg List.singleton h1.symm

/-- Number of initial symbols up to and including the last left letter `.inl i` of
`α : CodeSpace (I ⊕ J)`: `0` if `α` has no left letters (or infinitely many), and
`1 + max {n | (α.toSeq n).isLeft}` when `α` has finitely many (at least one) left letters. -/
@[expose] noncomputable def lastILen {I J : Type*} (α : CodeSpace (I ⊕ J)) : ℕ :=
  @dite ℕ
    (Set.Finite {n : ℕ | (α.toSeq n).isLeft} ∧ {n : ℕ | (α.toSeq n).isLeft}.Nonempty)
    (Classical.propDecidable _)
    (fun h ↦ h.1.toFinset.max' (h.1.toFinset_nonempty.mpr h.2) + 1)
    (fun _ ↦ 0)

/-- Definitional unfolding of `lastILen`. -/
lemma lastILen_def {I J : Type*} (α : CodeSpace (I ⊕ J)) :
    lastILen α =
      @dite ℕ
        (Set.Finite {n : ℕ | (α.toSeq n).isLeft} ∧ {n : ℕ | (α.toSeq n).isLeft}.Nonempty)
        (Classical.propDecidable _)
        (fun h ↦ h.1.toFinset.max' (h.1.toFinset_nonempty.mpr h.2) + 1)
        (fun _ ↦ 0) := rfl

/-- When no entry of `α` lies in `I`, `lastILen α = 0`. -/
lemma lastILen_eq_zero_of_forall_not_isLeft {I J : Type*} {α : CodeSpace (I ⊕ J)}
    (h : ∀ n : ℕ, ¬ (α.toSeq n).isLeft) : lastILen α = 0 := by
  rw [lastILen_def]
  split_ifs with hcond
  · rcases hcond.2 with ⟨n, hn⟩
    exact False.elim (h n hn)
  · rfl

/-- For any code `α ∉ Sigma1 I J`, no symbol at index `k ≥ lastILen α` lies in `I`. -/
lemma not_isLeft_of_lastILen_le {I J : Type*} {α : CodeSpace (I ⊕ J)}
    (hα : α ∉ Sigma1 I J) {k : ℕ} (hk : lastILen α ≤ k) : ¬ (α.toSeq k).isLeft := by
  have hfin : Set.Finite {n : ℕ | (α.toSeq n).isLeft} := by
    by_contra hinf
    exact hα (mem_Sigma1_iff.mpr ((countI_eq_top_iff_infinite α).mpr hinf))
  by_cases hne : {n : ℕ | (α.toSeq n).isLeft}.Nonempty
  · have hlast : lastILen α =
        hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) + 1 := by
      rw [lastILen_def]
      split_ifs with hcond
      · rfl
      · exact False.elim (hcond ⟨hfin, hne⟩)
    intro hk_left
    have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr hk_left
    have hle := Finset.le_max' hfin.toFinset k hmem
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    intro hk_left
    have : k ∈ ({n : ℕ | (α.toSeq n).isLeft} : Set ℕ) := hk_left
    rw [hne] at this
    exact this

/-- When `0 < lastILen α`, the symbol at index `lastILen α - 1` lies in `I`. -/
lemma isLeft_lastILen_sub_one {I J : Type*} {α : CodeSpace (I ⊕ J)}
    (hpos : 0 < lastILen α) : (α.toSeq (lastILen α - 1)).isLeft := by
  rw [lastILen_def] at hpos ⊢
  split_ifs at hpos ⊢ with h
  · rw [Nat.add_sub_cancel]
    exact h.1.mem_toFinset.mp (Finset.max'_mem _ _)
  · omega

private lemma finiteCountI_codePrefix_eq_card {I J : Type*} (α : CodeSpace (I ⊕ J)) (n : ℕ) :
    finiteCountI (codePrefix α n) =
      ((Finset.range n).filter fun k : ℕ ↦ (α.toSeq k).isLeft).card := by
  induction n with
  | zero => simp [finiteCountI_def]
  | succ n ih =>
    rw [finiteCountI_codePrefix_succ, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl

/-- On `Sigma1 I J`, the prefix left-symbol count `finiteCountI (codePrefix α n)` diverges to
`atTop`. -/
lemma tendsto_finiteCountI_codePrefix {I J : Type*} {α : CodeSpace (I ⊕ J)}
    (hα : α ∈ Sigma1 I J) :
    Tendsto (fun n : ℕ ↦ finiteCountI (codePrefix α n)) atTop atTop := by
  have hinf : {n : ℕ | (α.toSeq n).isLeft}.Infinite :=
    (countI_eq_top_iff_infinite α).mp (mem_Sigma1_iff.mp hα)
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq M
  refine ⟨s.sup (· + 1), fun n hn ↦ ?_⟩
  rw [finiteCountI_codePrefix_eq_card, ← hs_card]
  refine Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
  · exact lt_of_lt_of_le (Finset.le_sup (f := (· + 1)) hk) hn
  · exact hs_sub hk

end SymbolicHelpers

/-! ### 2. Uniform Cauchy Estimates and Pointwise Convergence -/

section UniformCauchy

/-- Distance from a seed point `x` to any finite word image `wordMap f u x` is bounded above by
`pointRadius f x`. -/
theorem dist_self_wordMap_le_pointRadius {I J X : Type*} [MetricSpace X] {r : ℝ≥0}
    {f : I ⊕ J → X → X} (hr : IsMIIFSWith r f) (u : FiniteWord (I ⊕ J)) (x : X) :
    dist x (wordMap f u x) ≤ pointRadius f x := by
  have hr' : Dynamics.IsMixedIIFSWith r f := (isMIIFSWith_def r f).mp hr
  rw [pointRadius_def]
  by_cases hu : ∃ i : I, Sum.inl i ∈ u
  · have hx : x ∈ Dynamics.ifsPointOrbit (Dynamics.mixedSandwichMap f) x := by
      simpa using Dynamics.wordMap_mem_ifsPointOrbit (Dynamics.mixedSandwichMap f) x []
    have hux : wordMap f u x ∈ Dynamics.ifsPointOrbit (Dynamics.mixedSandwichMap f) x :=
      Dynamics.wordMap_mem_ifsPointOrbit_mixedSandwichMap_of_exists_inl f x hu
    exact (Metric.dist_le_diam_of_mem (Dynamics.isBounded_ifsPointOrbit_mixedSandwichMap hr' x)
      hx hux).trans (Dynamics.diam_ifsPointOrbit_mixedSandwichMap_le_mixedPointRadius f x)
  · push Not at hu
    obtain ⟨θ, rfl⟩ := Dynamics.exists_word_map_inr_of_forall_not_inl hu
    have hx : x ∈ Dynamics.ifsPointOrbit (f ∘ Sum.inr) x := by
      simpa using Dynamics.wordMap_mem_ifsPointOrbit (f ∘ Sum.inr) x []
    have hux : wordMap f (θ.map Sum.inr) x ∈ Dynamics.ifsPointOrbit (f ∘ Sum.inr) x := by
      change Dynamics.wordMap f (θ.map Sum.inr) x ∈ _
      rw [Dynamics.wordMap_map_inr]
      exact Dynamics.wordMap_mem_ifsPointOrbit (f ∘ Sum.inr) x θ
    exact (Metric.dist_le_diam_of_mem
      ((Dynamics.isOrbitalIIFSWith_right hr').isBounded_ifsPointOrbit x) hx hux).trans
      (Dynamics.diam_ifsPointOrbit_right_le_mixedPointRadius f x)

/-- Uniform Cauchy estimate for prefix word compositions in terms of `finiteCountI` and
`pointRadius`. -/
theorem dist_wordMap_codePrefix_le {I J X : Type*} [MetricSpace X] {r : ℝ≥0} {f : I ⊕ J → X → X}
    (hr : IsMIIFSWith r f) (α : CodeSpace (I ⊕ J)) (x : X) {n m : ℕ} (hnm : n ≤ m) :
    dist (wordMap f (codePrefix α n) x) (wordMap f (codePrefix α m) x) ≤
      (r : ℝ) ^ (finiteCountI (codePrefix α n)) * pointRadius f x := by
  have hr' : Dynamics.IsMixedIIFSWith r f := (isMIIFSWith_def r f).mp hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [codePrefix_add α n k]
  change dist (Dynamics.wordMap f (codePrefix α n) x)
      (Dynamics.wordMap f (codePrefix α n ++ codePrefix (codeDrop α n) k) x) ≤ _
  rw [Dynamics.wordMap_append, Function.comp_apply]
  have hlip : dist (Dynamics.wordMap f (codePrefix α n) x)
        (Dynamics.wordMap f (codePrefix α n) (Dynamics.wordMap f (codePrefix (codeDrop α n) k) x)) ≤
      (r : ℝ) ^ (finiteCountI (codePrefix α n)) *
        dist x (wordMap f (codePrefix (codeDrop α n) k) x) := by
    rw [finiteCountI_def]
    simpa [NNReal.coe_pow] using
      (Dynamics.lipschitzWith_wordMap_countP_left hr' (codePrefix α n)).dist_le_mul x
        (Dynamics.wordMap f (codePrefix (codeDrop α n) k) x)
  exact hlip.trans (mul_le_mul_of_nonneg_left
    (dist_self_wordMap_le_pointRadius hr (codePrefix (codeDrop α n) k) x)
    (pow_nonneg r.coe_nonneg _))

private lemma rightCode_of_not_isLeft {I J : Type*} (β : CodeSpace (I ⊕ J))
    (hβ : ∀ k : ℕ, ¬ (β.toSeq k).isLeft) :
    ∃ γ : CodeSpace J, ∀ p : ℕ, codePrefix β p = (codePrefix γ p).map Sum.inr := by
  have hright : ∀ k : ℕ, ∃ j : J, β.toSeq k = .inr j := fun k ↦ by
    cases h : β.toSeq k with
    | inl i => exact False.elim (hβ k (by simp [h]))
    | inr j => exact ⟨j, rfl⟩
  let γ : CodeSpace J := CodeSpace.ofSeq fun k ↦ (hright k).choose
  refine ⟨γ, fun p ↦ ?_⟩
  induction p with
  | zero => simp
  | succ p ih =>
    rw [codePrefix_succ_append, codePrefix_succ_append, List.map_append, ih]
    congr 1
    have h1 : β.toSeq p = .inr (γ.toSeq p) := (hright p).choose_spec
    change [β.toSeq p] = [(Sum.inr : J → I ⊕ J) (γ.toSeq p)]
    simp [h1]

/-- Uniform Cauchy estimate for `α ∉ Sigma1 I J` beyond the last left-letter cutoff
`lastILen α`. -/
theorem dist_wordMap_codePrefix_le_of_notMem_Sigma1 {I J X : Type*} [MetricSpace X] {r : ℝ≥0}
    {f : I ⊕ J → X → X} (hr : IsMIIFSWith r f) {α : CodeSpace (I ⊕ J)} (hα : α ∉ Sigma1 I J)
    (x : X) {n m : ℕ} (hn : lastILen α ≤ n) (hnm : n ≤ m) :
    dist (wordMap f (codePrefix α n) x) (wordMap f (codePrefix α m) x) ≤
      (r : ℝ) ^ (n - lastILen α) * pointRadius f x := by
  have hr' : Dynamics.IsMixedIIFSWith r f := (isMIIFSWith_def r f).mp hr
  set nstar := lastILen α
  set β := codeDrop α nstar
  have hβ : ∀ k : ℕ, ¬ (β.toSeq k).isLeft := fun k ↦ by
    rw [codeDrop_toSeq]
    exact not_isLeft_of_lastILen_le hα (by omega)
  obtain ⟨γ, hγ⟩ := rightCode_of_not_isLeft β hβ
  obtain ⟨p, hnp⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hp : n - nstar = p := by omega
  rw [hp, hnp, codePrefix_add α nstar p, add_assoc, codePrefix_add α nstar (p + q)]
  change dist (Dynamics.wordMap f (codePrefix α nstar ++ codePrefix β p) x)
      (Dynamics.wordMap f (codePrefix α nstar ++ codePrefix β (p + q)) x) ≤ _
  rw [Dynamics.wordMap_append, Dynamics.wordMap_append, Function.comp_apply, Function.comp_apply]
  have hpre_lip : LipschitzWith 1 (Dynamics.wordMap f (codePrefix α nstar)) :=
    (Dynamics.lipschitzWith_wordMap_countP_left hr' (codePrefix α nstar)).weaken
      (pow_le_one₀ r.coe_nonneg (NNReal.coe_lt_one.mpr hr'.lt_one).le)
  have h1 : dist (Dynamics.wordMap f (codePrefix α nstar) (Dynamics.wordMap f (codePrefix β p) x))
        (Dynamics.wordMap f (codePrefix α nstar)
          (Dynamics.wordMap f (codePrefix β (p + q)) x)) ≤
      dist (Dynamics.wordMap f (codePrefix β p) x)
        (Dynamics.wordMap f (codePrefix β (p + q)) x) := by
    simpa using hpre_lip.dist_le_mul _ _
  have hsplit : codePrefix β (p + q) = codePrefix β p ++ codePrefix (codeDrop β p) q :=
    codePrefix_add β p q
  have hu : ∃ θ : Dynamics.Word J, codePrefix (codeDrop β p) q = θ.map Sum.inr := by
    refine Dynamics.exists_word_map_inr_of_forall_not_inl fun i hi ↦ ?_
    have hsub : ∀ k : ℕ, ¬ ((codeDrop β p).toSeq k).isLeft := fun k ↦ by
      rw [codeDrop_toSeq]
      exact hβ (k + p)
    obtain ⟨γ', hγ'⟩ := rightCode_of_not_isLeft (codeDrop β p) hsub
    rw [hγ'] at hi
    rcases List.mem_map.mp hi with ⟨j, _, hj⟩
    cases hj
  obtain ⟨θ, hθ⟩ := hu
  refine h1.trans ?_
  rw [hsplit, Dynamics.wordMap_append, Function.comp_apply, hγ p, hθ]
  change dist (Dynamics.wordMap f ((codePrefix γ p).map Sum.inr) x)
      (Dynamics.wordMap f ((codePrefix γ p).map Sum.inr)
        (Dynamics.wordMap f (θ.map Sum.inr) x)) ≤ _
  rw [Dynamics.wordMap_map_inr, Dynamics.wordMap_map_inr]
  have horb' : LipschitzOnWith (r ^ (codePrefix γ p).length)
      (Dynamics.wordMap (f ∘ Sum.inr) (codePrefix γ p))
      (closure (Dynamics.ifsPointOrbit (f ∘ Sum.inr) x)) :=
    (Dynamics.isOrbitalIIFSWith_right hr').wordMap_lipschitzOnWith_closure_ifsPointOrbit
      x (codePrefix γ p)
  have hx_mem : x ∈ closure (Dynamics.ifsPointOrbit (f ∘ Sum.inr) x) :=
    subset_closure (by simpa using Dynamics.wordMap_mem_ifsPointOrbit (f ∘ Sum.inr) x [])
  have hθ_mem : Dynamics.wordMap (f ∘ Sum.inr) θ x ∈
      closure (Dynamics.ifsPointOrbit (f ∘ Sum.inr) x) :=
    subset_closure (Dynamics.wordMap_mem_ifsPointOrbit (f ∘ Sum.inr) x θ)
  have hdist2 : dist (Dynamics.wordMap (f ∘ Sum.inr) (codePrefix γ p) x)
        (Dynamics.wordMap (f ∘ Sum.inr) (codePrefix γ p)
          (Dynamics.wordMap (f ∘ Sum.inr) θ x)) ≤
      (r : ℝ) ^ p * dist x (Dynamics.wordMap (f ∘ Sum.inr) θ x) := by
    have hle := horb'.dist_le_mul x hx_mem _ hθ_mem
    rwa [length_codePrefix, NNReal.coe_pow] at hle
  have hdist3 : dist x (Dynamics.wordMap (f ∘ Sum.inr) θ x) ≤ pointRadius f x := by
    rw [← Dynamics.wordMap_map_inr f θ]
    exact dist_self_wordMap_le_pointRadius hr (θ.map Sum.inr) x
  exact hdist2.trans (mul_le_mul_of_nonneg_left hdist3 (pow_nonneg r.coe_nonneg p))

/-- For any mIIFS `f`, code `α`, and seed `x : X`, `(fun n ↦ wordMap f (codePrefix α n) x)` is a
Cauchy sequence in `X`. -/
theorem cauchySeq_wordMap_codePrefix {I J X : Type*} [MetricSpace X] {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J)) (x : X) :
    CauchySeq (fun n : ℕ ↦ wordMap f (codePrefix α n) x) := by
  obtain ⟨r, hr⟩ := isMIIFS_iff.mp hf
  have hr1 : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr ((isMIIFSWith_iff.mp hr).2.1)
  have htend : Tendsto (fun k : ℕ ↦ (r : ℝ) ^ k * pointRadius f x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg hr1).mul_const
      (pointRadius f x)
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  by_cases hα : α ∈ Sigma1 I J
  · obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_finiteCountI_codePrefix hα)) K
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm]
    have hbound := dist_wordMap_codePrefix_le hr α x hn
    have hpow : (r : ℝ) ^ (finiteCountI (codePrefix α N)) ≤ (r : ℝ) ^ K :=
      pow_le_pow_of_le_one r.coe_nonneg hr1.le (hN N le_rfl)
    exact hbound.trans_lt
      ((mul_le_mul_of_nonneg_right hpow (pointRadius_nonneg f x)).trans_lt hK)
  · refine ⟨lastILen α + K, fun n hn ↦ ?_⟩
    rw [dist_comm]
    have hbound := dist_wordMap_codePrefix_le_of_notMem_Sigma1 hr hα x (by omega) hn
    exact hbound.trans_lt (by simpa [Nat.add_sub_cancel_left] using hK)

/-- Convergence of the symbolic sequence `(wordMap f (codePrefix α n) x)_{n ∈ ℕ}` for every mIIFS
`f`, code `α`, and point `x : X`. -/
theorem prop_3_1 {I J X : Type*} [MetricSpace X] [CompleteSpace X] {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J)) (x : X) :
    ∃ y : X, Tendsto (fun n : ℕ ↦ wordMap f (codePrefix α n) x) atTop (𝓝 y) :=
  cauchySeq_tendsto_of_complete (cauchySeq_wordMap_codePrefix hf α x)

end UniformCauchy

/-! ### 3. The Limit Map $a_\alpha$ and Uniform Convergence on Bounded Sets -/

section LimitMapAndUniformConvergence

/-- The canonical pointwise limit map $a_\alpha : X \to X$ associated with a mixed IIFS `f` and an
infinite code `α : CodeSpace (I ⊕ J)`. -/
@[expose] noncomputable def limitMap {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J)) (x : X) : X :=
  (prop_3_1 hf α x).choose

/-- Definitional unfolding of `limitMap`. -/
lemma limitMap_def {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J)) (x : X) :
    limitMap hf α x = (prop_3_1 hf α x).choose := rfl

/-- Pointwise convergence of `wordMap f (codePrefix α n) x` to `limitMap hf α x`. -/
theorem tendsto_wordMap_codePrefix_limitMap {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J)) (x : X) :
    Tendsto (fun n : ℕ ↦ wordMap f (codePrefix α n) x) atTop (𝓝 (limitMap hf α x)) :=
  (prop_3_1 hf α x).choose_spec

/-- Uniqueness characterization of `limitMap` from convergence of `wordMap f (codePrefix α n) x`.
-/
theorem eq_limitMap_of_tendsto {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) {α : CodeSpace (I ⊕ J)} {x y : X}
    (hy : Tendsto (fun n : ℕ ↦ wordMap f (codePrefix α n) x) atTop (𝓝 y)) :
    y = limitMap hf α x :=
  tendsto_nhds_unique hy (tendsto_wordMap_codePrefix_limitMap hf α x)

/-- Quantitative tail distance bound from `wordMap f (codePrefix α n) x` to `limitMap hf α x`. -/
theorem dist_wordMap_codePrefix_limitMap_le {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {r : ℝ≥0} {f : I ⊕ J → X → X} (hf : IsMIIFS f) (hr : IsMIIFSWith r f)
    (α : CodeSpace (I ⊕ J)) (x : X) (n : ℕ) :
    dist (wordMap f (codePrefix α n) x) (limitMap hf α x) ≤
      (r : ℝ) ^ (finiteCountI (codePrefix α n)) * pointRadius f x := by
  have htend : Tendsto (fun m : ℕ ↦ dist (wordMap f (codePrefix α n) x)
      (wordMap f (codePrefix α (m + n)) x)) atTop
      (𝓝 (dist (wordMap f (codePrefix α n) x) (limitMap hf α x))) :=
    tendsto_const_nhds.dist
      ((tendsto_wordMap_codePrefix_limitMap hf α x).comp (tendsto_add_atTop_nat n))
  exact le_of_tendsto htend (Eventually.of_forall fun m ↦
    dist_wordMap_codePrefix_le hr α x (Nat.le_add_left n m))

/-- Quantitative tail distance bound to `limitMap hf α x` when `α ∉ Sigma1 I J` and
`lastILen α ≤ n`. -/
theorem dist_wordMap_codePrefix_limitMap_le_of_notMem_Sigma1 {I J X : Type*} [MetricSpace X]
    [CompleteSpace X] {r : ℝ≥0} {f : I ⊕ J → X → X} (hf : IsMIIFS f) (hr : IsMIIFSWith r f)
    {α : CodeSpace (I ⊕ J)} (hα : α ∉ Sigma1 I J) (x : X) {n : ℕ} (hn : lastILen α ≤ n) :
    dist (wordMap f (codePrefix α n) x) (limitMap hf α x) ≤
      (r : ℝ) ^ (n - lastILen α) * pointRadius f x := by
  have htend : Tendsto (fun m : ℕ ↦ dist (wordMap f (codePrefix α n) x)
      (wordMap f (codePrefix α (m + n)) x)) atTop
      (𝓝 (dist (wordMap f (codePrefix α n) x) (limitMap hf α x))) :=
    tendsto_const_nhds.dist
      ((tendsto_wordMap_codePrefix_limitMap hf α x).comp (tendsto_add_atTop_nat n))
  exact le_of_tendsto htend (Eventually.of_forall fun m ↦
    dist_wordMap_codePrefix_le_of_notMem_Sigma1 hr hα x hn (Nat.le_add_left n m))

private lemma exists_uniform_bound_on_bounded {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J))
    {B : Set X} (hB : Bornology.IsBounded B) :
    ∃ err : ℕ → ℝ, (∀ n, 0 ≤ err n) ∧ Tendsto err atTop (𝓝 0) ∧
      ∀ n : ℕ, ∀ x ∈ B, dist (wordMap f (codePrefix α n) x) (limitMap hf α x) ≤ err n := by
  obtain ⟨r, hr⟩ := isMIIFS_iff.mp hf
  have hr1 : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr ((isMIIFSWith_iff.mp hr).2.1)
  by_cases hα : α ∈ Sigma1 I J
  · refine ⟨fun n ↦ (r : ℝ) ^ (finiteCountI (codePrefix α n)) * radiusNB f B,
      fun n ↦ mul_nonneg (pow_nonneg r.coe_nonneg _) (radiusNB_nonneg f B), ?_, fun n x hx ↦ ?_⟩
    · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg hr1).comp
        (tendsto_finiteCountI_codePrefix hα)
      simpa using ht.mul_const (radiusNB f B)
    · exact (dist_wordMap_codePrefix_limitMap_le hf hr α x n).trans
        (mul_le_mul_of_nonneg_left (pointRadius_le_radiusNB hf hB hx)
          (pow_nonneg r.coe_nonneg _))
  · let err : ℕ → ℝ := fun n ↦
      if n < lastILen α then
        (r : ℝ) ^ (finiteCountI (codePrefix α n)) * radiusNB f B
      else
        (r : ℝ) ^ (n - lastILen α) * radiusNB f B
    refine ⟨err, fun n ↦ ?_, ?_, fun n x hx ↦ ?_⟩
    · dsimp [err]
      split_ifs <;> exact mul_nonneg (pow_nonneg r.coe_nonneg _) (radiusNB_nonneg f B)
    · have ht : Tendsto (fun n : ℕ ↦ (r : ℝ) ^ (n - lastILen α) * radiusNB f B) atTop (𝓝 0) := by
        have hsub : Tendsto (fun n : ℕ ↦ n - lastILen α) atTop atTop :=
          tendsto_atTop_atTop.mpr fun K ↦ ⟨K + lastILen α, fun n hn ↦ by omega⟩
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg hr1).comp hsub).mul_const
          (radiusNB f B)
      refine ht.congr' (eventually_atTop.mpr ⟨lastILen α, fun n hn ↦ ?_⟩)
      dsimp [err]
      rw [ite_eq_right (not_lt.mpr hn)]
    · dsimp [err]
      split_ifs with hlt
      · exact (dist_wordMap_codePrefix_limitMap_le hf hr α x n).trans
          (mul_le_mul_of_nonneg_left (pointRadius_le_radiusNB hf hB hx)
            (pow_nonneg r.coe_nonneg _))
      · exact (dist_wordMap_codePrefix_limitMap_le_of_notMem_Sigma1 hf hr hα x
          (not_lt.mp hlt)).trans
          (mul_le_mul_of_nonneg_left (pointRadius_le_radiusNB hf hB hx)
            (pow_nonneg r.coe_nonneg _))

/-- Uniform convergence of `wordMap f (codePrefix α n)` to `limitMap hf α` on every bounded
subset `B ⊆ X`. -/
theorem tendstoUniformlyOn_wordMap_codePrefix_limitMap {I J X : Type*} [MetricSpace X]
    [CompleteSpace X] {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J))
    {B : Set X} (hB : Bornology.IsBounded B) :
    TendstoUniformlyOn (fun (n : ℕ) (x : X) ↦ wordMap f (codePrefix α n) x)
      (limitMap hf α) atTop B := by
  obtain ⟨err, _, herr_tend, hbound⟩ := exists_uniform_bound_on_bounded hf α hB
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (herr_tend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
  rw [dist_comm]
  exact (hbound n x hx).trans_lt (hN n hn)

/-- Supremum convergence on any bounded subset `B ⊆ X`:
`⨆ x ∈ B, dist (wordMap f (codePrefix α n) x) (limitMap hf α x) → 0`. -/
theorem cor_3_2 {I J X : Type*} [MetricSpace X] [CompleteSpace X] {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J)) {B : Set X} (hB : Bornology.IsBounded B) :
    Tendsto (fun n : ℕ ↦ ⨆ x ∈ B, dist (wordMap f (codePrefix α n) x) (limitMap hf α x))
      atTop (𝓝 0) := by
  obtain ⟨err, herr0, herr_tend, hbound⟩ := exists_uniform_bound_on_bounded hf α hB
  refine squeeze_zero (fun n ↦ Real.iSup_nonneg fun x ↦ by
      by_cases hx : x ∈ B <;> simp [hx, dist_nonneg])
    (fun n ↦ Real.iSup_le (fun x ↦ by
      by_cases hx : x ∈ B
      · simp only [ciSup_pos hx]
        exact hbound n x hx
      · simp only [ciSup_neg hx, Real.sSup_empty]
        exact herr0 n) (herr0 n))
    herr_tend

end LimitMapAndUniformConvergence

/-! ### 4. Attractor Containment, Nonexpansiveness, Equivariance, and Hausdorff Limits -/

section LimitMapProperties

/-- For every closed-bounded set `B` and `x ∈ B`, `limitMap hf α x` lies in `setAttractor hf B`.
-/
theorem limitMap_mem_setAttractor {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty (I ⊕ J)] {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J))
    {B : Metric.ClosedBoundeds X} {x : X} (hx : x ∈ B) :
    limitMap hf α x ∈ (setAttractor hf B : Set X) := by
  have hfun : fractalOp f hf.isBoundedIFS =
      Dynamics.closedBoundedHutchinsonOp f hf.isBoundedIFS :=
    funext (fractalOp_def f hf.isBoundedIFS)
  refine (prop_2_4_limit_mem (tendsto_iterate_setAttractor hf B) (limitMap hf α x)).mpr ?_
  refine ⟨id, fun n ↦ wordMap f (codePrefix α n) x, strictMono_id, fun n ↦ ?_,
    tendsto_wordMap_codePrefix_limitMap hf α x⟩
  rw [hfun]
  exact Dynamics.wordMap_mem_iterate_closedBoundedHutchinsonOp hf.isBoundedIFS
    (length_codePrefix α n) hx

/-- For every `x : X` and `α : CodeSpace (I ⊕ J)`, `limitMap hf α x` lies in
`pointAttractor hf x`. -/
theorem limitMap_mem_pointAttractor {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty (I ⊕ J)] {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J)) (x : X) :
    limitMap hf α x ∈ (pointAttractor hf x : Set X) := by
  rw [← setAttractor_singleton hf x]
  exact limitMap_mem_setAttractor hf α (by simp [Metric.ClosedBoundeds.singleton_eq])

/-- For every closed-bounded set `B` and code `α`, `closure (limitMap hf α '' B)` is contained in
`setAttractor hf B`. -/
theorem prop_3_3 {I J X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty (I ⊕ J)]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J))
    (B : Metric.ClosedBoundeds X) :
    closure (limitMap hf α '' (B : Set X)) ⊆ (setAttractor hf B : Set X) :=
  closure_minimal (image_subset_iff.mpr fun _ hx ↦ limitMap_mem_setAttractor hf α hx)
    (setAttractor hf B).isClosed

/-- Nonexpansiveness (`LipschitzWith 1`) of `limitMap hf α : X → X`. -/
theorem lipschitzWith_limitMap {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J)) :
    LipschitzWith 1 (limitMap hf α) := by
  obtain ⟨r, hr⟩ := isMIIFS_iff.mp hf
  have hr' : Dynamics.IsMixedIIFSWith r f := (isMIIFSWith_def r f).mp hr
  have hr1 : (r : ℝ) ≤ 1 := (NNReal.coe_lt_one.mpr hr'.lt_one).le
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  have hstep : ∀ n : ℕ,
      dist (wordMap f (codePrefix α n) x) (wordMap f (codePrefix α n) y) ≤ dist x y := fun n ↦ by
    have hlip := (Dynamics.lipschitzWith_wordMap_countP_left hr' (codePrefix α n)).dist_le_mul x y
    rw [NNReal.coe_pow] at hlip
    exact hlip.trans (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ r.coe_nonneg hr1))
  exact le_of_tendsto ((tendsto_wordMap_codePrefix_limitMap hf α x).dist
    (tendsto_wordMap_codePrefix_limitMap hf α y)) (Eventually.of_forall hstep)

/-- Optimal Lipschitz-seminorm bound `Metric.IsLipschitz (limitMap hf α)` and
`Metric.lipschitzSeminorm (limitMap hf α) ≤ 1`. -/
theorem prop_3_4_a {I J X : Type*} [MetricSpace X] [CompleteSpace X] {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J)) :
    Metric.IsLipschitz (limitMap hf α) ∧ Metric.lipschitzSeminorm (limitMap hf α) ≤ 1 :=
  ⟨(lipschitzWith_limitMap hf α).isLipschitz,
    Metric.lipschitzSeminorm_le_coe (lipschitzWith_limitMap hf α)⟩

/-- Constancy of `limitMap hf α` whenever `α ∈ Sigma1 I J`. -/
theorem prop_3_4_b {I J X : Type*} [MetricSpace X] [CompleteSpace X] {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) {α : CodeSpace (I ⊕ J)} (hα : α ∈ Sigma1 I J) (x y : X) :
    limitMap hf α x = limitMap hf α y := by
  obtain ⟨r, hr⟩ := isMIIFS_iff.mp hf
  have hr' : Dynamics.IsMixedIIFSWith r f := (isMIIFSWith_def r f).mp hr
  have hr1 : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr hr'.lt_one
  have htend_seq : Tendsto (fun n : ℕ ↦
      dist (wordMap f (codePrefix α n) x) (wordMap f (codePrefix α n) y)) atTop
      (𝓝 (dist (limitMap hf α x) (limitMap hf α y))) :=
    (tendsto_wordMap_codePrefix_limitMap hf α x).dist
      (tendsto_wordMap_codePrefix_limitMap hf α y)
  have htend_zero : Tendsto
      (fun n : ℕ ↦ (r : ℝ) ^ (finiteCountI (codePrefix α n)) * dist x y) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg hr1).comp
      (tendsto_finiteCountI_codePrefix hα)).mul_const (dist x y)
  have hle : dist (limitMap hf α x) (limitMap hf α y) ≤ 0 :=
    le_of_tendsto_of_tendsto htend_seq htend_zero (Eventually.of_forall fun n ↦ by
      dsimp only
      rw [finiteCountI_def]
      simpa [NNReal.coe_pow] using
        (Dynamics.lipschitzWith_wordMap_countP_left hr' (codePrefix α n)).dist_le_mul x y)
  exact dist_le_zero.mp hle

/-- Range subsingleton form of constancy on `Sigma1 I J`. -/
theorem subsingleton_range_limitMap_of_mem_Sigma1 {I J X : Type*} [MetricSpace X]
    [CompleteSpace X] {f : I ⊕ J → X → X} (hf : IsMIIFS f) {α : CodeSpace (I ⊕ J)}
    (hα : α ∈ Sigma1 I J) : Set.Subsingleton (Set.range (limitMap hf α)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact prop_3_4_b hf hα x y

/-- Pointwise shift-prepend equivariance `limitMap hf (tau k α) x = f k (limitMap hf α x)`. -/
@[simp, grind =]
theorem limitMap_tau {I J X : Type*} [MetricSpace X] [CompleteSpace X] {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) (k : I ⊕ J) (α : CodeSpace (I ⊕ J)) (x : X) :
    limitMap hf (tau k α) x = f k (limitMap hf α x) := by
  have hstep : ∀ n : ℕ, wordMap f (codePrefix (tau k α) (n + 1)) x =
      f k (wordMap f (codePrefix α n) x) := fun n ↦ by
    rw [codePrefix_tau_succ]
    change Dynamics.wordMap f (k :: codePrefix α n) x = _
    rw [Dynamics.wordMap_cons, Function.comp_apply]
  have ht1 : Tendsto (fun n : ℕ ↦ wordMap f (codePrefix (tau k α) (n + 1)) x) atTop
      (𝓝 (limitMap hf (tau k α) x)) :=
    (tendsto_wordMap_codePrefix_limitMap hf (tau k α) x).comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun n : ℕ ↦ f k (wordMap f (codePrefix α n) x)) atTop
      (𝓝 (f k (limitMap hf α x))) :=
    (hf.isBoundedIFS.continuous k).continuousAt.tendsto.comp
      (tendsto_wordMap_codePrefix_limitMap hf α x)
  exact tendsto_nhds_unique ht1 (ht2.congr fun n ↦ (hstep n).symm)

/-- Functional shift-prepend equivariance `limitMap hf (tau k α) = f k ∘ limitMap hf α`. -/
theorem prop_3_5 {I J X : Type*} [MetricSpace X] [CompleteSpace X] {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) (k : I ⊕ J) (α : CodeSpace (I ⊕ J)) :
    limitMap hf (tau k α) = f k ∘ limitMap hf α :=
  funext fun x ↦ limitMap_tau hf k α x

/-- Finite-word concatenation equivariance for `limitMap`. -/
@[simp, grind =]
theorem limitMap_codeConcat {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (w : FiniteWord (I ⊕ J)) (α : CodeSpace (I ⊕ J))
    (x : X) :
    limitMap hf (codeConcat w α) x = wordMap f w (limitMap hf α x) := by
  induction w with
  | nil => simp
  | cons k u ih =>
    rw [codeConcat_cons, ← tau_def, limitMap_tau, ih]
    rfl

/-- Hausdorff convergence of `wordMap f (codePrefix α n) '' B` to `limitMap hf α '' B` for every
bounded subset `B ⊆ X`. -/
theorem prop_3_6 {I J X : Type*} [MetricSpace X] [CompleteSpace X] {f : I ⊕ J → X → X}
    (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J)) {B : Set X} (hB : Bornology.IsBounded B) :
    Tendsto (fun n : ℕ ↦
      Metric.hausdorffDist (wordMap f (codePrefix α n) '' B) (limitMap hf α '' B))
      atTop (𝓝 0) := by
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp
  obtain ⟨r, hr⟩ := isMIIFS_iff.mp hf
  have hr' : Dynamics.IsMixedIIFSWith r f := (isMIIFSWith_def r f).mp hr
  have hr1 : (r : ℝ) ≤ 1 := (NNReal.coe_lt_one.mpr hr'.lt_one).le
  obtain ⟨err, _, herr_tend, hbound⟩ := exists_uniform_bound_on_bounded hf α hB
  refine squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) (fun n ↦ ?_) herr_tend
  have himg_eq1 : wordMap f (codePrefix α n) '' B =
      ⋃ x : B, ({wordMap f (codePrefix α n) x.1} : Set X) := by
    ext y; simp
  have himg_eq2 : limitMap hf α '' B = ⋃ x : B, ({limitMap hf α x.1} : Set X) := by
    ext y; simp
  have hLip_n : LipschitzWith 1 (wordMap f (codePrefix α n)) :=
    (Dynamics.lipschitzWith_wordMap_countP_left hr' (codePrefix α n)).weaken
      (pow_le_one₀ r.coe_nonneg hr1)
  have hb1 : Bornology.IsBounded (⋃ x : B, ({wordMap f (codePrefix α n) x.1} : Set X)) := by
    rw [← himg_eq1]
    exact hLip_n.isBounded_image hB
  have hb2 : Bornology.IsBounded (⋃ x : B, ({limitMap hf α x.1} : Set X)) := by
    rw [← himg_eq2]
    exact (lipschitzWith_limitMap hf α).isBounded_image hB
  rw [himg_eq1, himg_eq2]
  have hle := prop_2_2_iii (fun x : B ↦ singleton_nonempty _)
    (fun x : B ↦ singleton_nonempty _) hb1 hb2
  have : Nonempty B := hBne.to_subtype
  refine hle.trans (ciSup_le fun x ↦ ?_)
  rw [prop_2_2_i]
  exact hbound n x.1 x.2

end LimitMapProperties

/-! ### 5. Uniform Attractor Convergence, Nested Cells, and Point-Attractor Inclusion -/

section AttractorsAndNestedCells

/-- Uniform convergence of `(fractalOp f _)^[n] {x}` to `pointAttractor hf x` over any
closed-bounded set `B`. -/
theorem remark_3_7 {I J X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty (I ⊕ J)]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (B : Metric.ClosedBoundeds X) :
    Tendsto (fun n : ℕ ↦ ⨆ x ∈ (B : Set X),
      dist ((fractalOp f hf.isBoundedIFS)^[n] ({x} : Metric.ClosedBoundeds X))
        (pointAttractor hf x))
      atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := isMIIFS_iff.mp hf
  have hr' : Dynamics.IsMixedIIFSWith r f := (isMIIFSWith_def r f).mp hr
  have hfun : fractalOp f hf.isBoundedIFS =
      Dynamics.closedBoundedHutchinsonOp f hf.isBoundedIFS :=
    funext (fractalOp_def f hf.isBoundedIFS)
  have hpt : ∀ x : X, pointAttractor hf x = Dynamics.mixedPointAttractor hr' x :=
    pointAttractor_eq_mixedPointAttractor hf hr'
  simpa only [hfun, hpt] using
    Dynamics.tendsto_iSup_dist_iterate_singleton_mixedPointAttractor hr' B.isBounded

/-- Set-attractor representation as the closure of the union of pointwise attractors over `B`. -/
theorem prop_3_8 {I J X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty (I ⊕ J)]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (B : Metric.ClosedBoundeds X) :
    (setAttractor hf B : Set X) =
      closure (⋃ x ∈ (B : Set X), (pointAttractor hf x : Set X)) :=
  setAttractor_eq_closure_iUnion hf B

/-- Every closure `closure (wordMap f w '' B)` of a finite word image of `B : ClosedBoundeds X` is
closed-bounded. -/
lemma isClosedBounded_closure_wordMap_image {I J X : Type*} [MetricSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (w : FiniteWord (I ⊕ J))
    (B : Metric.ClosedBoundeds X) :
    Metric.IsClosedBounded (closure (wordMap f w '' (B : Set X))) := by
  obtain ⟨r, hr⟩ := isMIIFS_iff.mp hf
  have hr' : Dynamics.IsMixedIIFSWith r f := (isMIIFSWith_def r f).mp hr
  have hLip : LipschitzWith 1 (wordMap f w) :=
    (Dynamics.lipschitzWith_wordMap_countP_left hr' w).weaken
      (pow_le_one₀ r.coe_nonneg (NNReal.coe_lt_one.mpr hr'.lt_one).le)
  exact Metric.isClosedBounded_iff.mpr
    ⟨(B.nonempty.image _).closure, isClosed_closure, (hLip.isBounded_image B.isBounded).closure⟩

/-- Every closure `closure (limitMap hf α '' B)` of a limit-map image of `B : ClosedBoundeds X`
is closed-bounded. -/
lemma isClosedBounded_closure_limitMap_image {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J))
    (B : Metric.ClosedBoundeds X) :
    Metric.IsClosedBounded (closure (limitMap hf α '' (B : Set X))) :=
  Metric.isClosedBounded_iff.mpr ⟨(B.nonempty.image _).closure, isClosed_closure,
    ((lipschitzWith_limitMap hf α).isBounded_image B.isBounded).closure⟩

private lemma antitone_closure_wordMap_codePrefix {I J X : Type*} [MetricSpace X]
    [Nonempty (I ⊕ J)] {f : I ⊕ J → X → X} (hf : IsMIIFS f) {B : Metric.ClosedBoundeds X}
    (hB : fractalOp f hf.isBoundedIFS B ≤ B) (α : CodeSpace (I ⊕ J)) :
    Antitone (fun n : ℕ ↦ closure (wordMap f (codePrefix α n) '' (B : Set X))) := by
  refine antitone_nat_of_succ_le fun n ↦ closure_mono ?_
  rw [codePrefix_succ_append]
  change Dynamics.wordMap f (codePrefix α n ++ [α.toSeq n]) '' (B : Set X) ⊆ _
  rw [Dynamics.wordMap_append, image_comp, Dynamics.wordMap_singleton]
  exact image_mono ((image_subset_fractalOp f hf.isBoundedIFS B (α.toSeq n)).trans hB)

/-- Nested closed-cell intersection and Hausdorff convergence for `α ∈ Sigma1 I J` on a
forward-invariant closed-bounded set `B`. -/
theorem prop_3_9_a {I J X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty (I ⊕ J)]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) {B : Metric.ClosedBoundeds X}
    (hB : fractalOp f hf.isBoundedIFS B ≤ B) {α : CodeSpace (I ⊕ J)} (hα : α ∈ Sigma1 I J) :
    (⋂ n : ℕ, closure (wordMap f (codePrefix α n) '' (B : Set X))) = Set.range (limitMap hf α) ∧
      Tendsto (fun n : ℕ ↦
        Metric.hausdorffDist (closure (wordMap f (codePrefix α n) '' (B : Set X)))
          (Set.range (limitMap hf α)))
        atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := isMIIFS_iff.mp hf
  have hr' : Dynamics.IsMixedIIFSWith r f := (isMIIFSWith_def r f).mp hr
  have hr1 : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr hr'.lt_one
  let K : ℕ → Metric.ClosedBoundeds X := fun n ↦
    ⟨closure (wordMap f (codePrefix α n) '' (B : Set X)),
      isClosedBounded_closure_wordMap_image hf (codePrefix α n) B⟩
  have hanti : Antitone K := fun m n hmn ↦
    antitone_closure_wordMap_codePrefix hf hB α hmn
  have hdiam_le : ∀ n : ℕ, Metric.diam (K n : Set X) ≤
      (r : ℝ) ^ (finiteCountI (codePrefix α n)) * Metric.diam (B : Set X) := fun n ↦ by
    change Metric.diam (closure (wordMap f (codePrefix α n) '' (B : Set X))) ≤ _
    rw [Metric.diam_closure, finiteCountI_def]
    simpa [NNReal.coe_pow] using
      (Dynamics.lipschitzWith_wordMap_countP_left hr' (codePrefix α n)).diam_image_le
        (B : Set X) B.isBounded
  have hdiam : Tendsto (fun n : ℕ ↦ Metric.diam (K n : Set X)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Metric.diam_nonneg) hdiam_le ?_
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg hr1).comp
      (tendsto_finiteCountI_codePrefix hα)).mul_const (Metric.diam (B : Set X))
  obtain ⟨x₀, hx₀⟩ := B.nonempty
  have hmem_range : limitMap hf α x₀ ∈ ⋂ n : ℕ, (K n : Set X) := by
    refine mem_iInter.mpr fun n ↦ ?_
    have hev : ∀ᶠ m in atTop, wordMap f (codePrefix α m) x₀ ∈ (K n : Set X) :=
      eventually_atTop.mpr ⟨n, fun m hm ↦
        hanti hm (subset_closure ⟨x₀, hx₀, rfl⟩)⟩
    exact (K n).isClosed.mem_of_tendsto (tendsto_wordMap_codePrefix_limitMap hf α x₀) hev
  have hinter_eq : (⋂ n : ℕ, (K n : Set X)) = Set.range (limitMap hf α) := by
    ext y
    constructor
    · intro hy
      have hy_eq : y = limitMap hf α x₀ :=
        dist_le_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hdiam
          (Eventually.of_forall fun n ↦ Metric.dist_le_diam_of_mem (K n).isBounded
            (mem_iInter.mp hy n) (mem_iInter.mp hmem_range n)))
      exact ⟨x₀, hy_eq.symm⟩
    · rintro ⟨x, rfl⟩
      rw [prop_3_4_b hf hα x x₀]
      exact hmem_range
  have hconv := prop_2_5_repaired_diam hanti hdiam
  change (⋂ n : ℕ, (K n : Set X)) = Set.range (limitMap hf α) ∧ _
  refine ⟨hinter_eq, ?_⟩
  rw [← hinter_eq]
  exact hconv

private lemma iInter_eq_of_antitone_tendsto {X : Type*} [MetricSpace X]
    {A : ℕ → Metric.ClosedBoundeds X} {L : Metric.ClosedBoundeds X}
    (hanti : Antitone A) (htend : Tendsto A atTop (𝓝 L)) :
    (L : Set X) = ⋂ p : ℕ, (A p : Set X) := by
  ext y
  rw [Metric.ClosedBoundeds.mem_coe, prop_2_4_limit_mem htend y, mem_iInter]
  constructor
  · rintro ⟨n, u, hn, hu_mem, hu_tend⟩ p
    have hev : ∀ᶠ k in atTop, u k ∈ (A p : Set X) := by
      refine eventually_atTop.mpr ⟨p, fun k hk ↦ ?_⟩
      exact hanti (le_trans hk (hn.id_le k)) (hu_mem k)
    exact (A p).isClosed.mem_of_tendsto hu_tend hev
  · intro hy
    exact ⟨id, fun _ ↦ y, strictMono_id, hy, tendsto_const_nhds⟩

/-- Image factorization, pure-right tail property, nested closed-cell intersection, and Hausdorff
convergence for `α ∉ Sigma1 I J` on a forward-invariant closed-bounded set `B`. -/
theorem prop_3_9_b {I J X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty (I ⊕ J)]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) {B : Metric.ClosedBoundeds X}
    (hB : fractalOp f hf.isBoundedIFS B ≤ B) {α : CodeSpace (I ⊕ J)} (hα : α ∉ Sigma1 I J) :
    (∀ k : ℕ, ∃ j : J, (codeDrop α (lastILen α)).toSeq k = .inr j) ∧
      limitMap hf α '' (B : Set X) =
        wordMap f (codePrefix α (lastILen α)) ''
          (limitMap hf (codeDrop α (lastILen α)) '' (B : Set X)) ∧
      closure (limitMap hf (codeDrop α (lastILen α)) '' (B : Set X)) =
        ⋂ p : ℕ, closure (wordMap f (codePrefix (codeDrop α (lastILen α)) p) '' (B : Set X)) ∧
      Tendsto (fun p : ℕ ↦
        (⟨closure (wordMap f (codePrefix (codeDrop α (lastILen α)) p) '' (B : Set X)),
          isClosedBounded_closure_wordMap_image hf _ B⟩ : Metric.ClosedBoundeds X))
        atTop
        (𝓝 ⟨closure (limitMap hf (codeDrop α (lastILen α)) '' (B : Set X)),
          isClosedBounded_closure_limitMap_image hf _ B⟩) ∧
      Tendsto (fun p : ℕ ↦
        Metric.hausdorffDist
          (closure (wordMap f (codePrefix (codeDrop α (lastILen α)) p) '' (B : Set X)))
          (closure (limitMap hf (codeDrop α (lastILen α)) '' (B : Set X))))
        atTop (𝓝 0) := by
  set nstar := lastILen α
  set tailCode := codeDrop α nstar
  have htail_inr : ∀ k : ℕ, ∃ j : J, tailCode.toSeq k = .inr j := fun k ↦ by
    have hnot : ¬ (tailCode.toSeq k).isLeft := by
      rw [codeDrop_toSeq]
      exact not_isLeft_of_lastILen_le hα (by omega)
    cases h : tailCode.toSeq k with
    | inl i => exact False.elim (hnot (by simp [h]))
    | inr j => exact ⟨j, rfl⟩
  have hcomp : limitMap hf α '' (B : Set X) =
      wordMap f (codePrefix α nstar) '' (limitMap hf tailCode '' (B : Set X)) := by
    rw [← image_comp]
    congr 1
    funext x
    have heq := limitMap_codeConcat hf (codePrefix α nstar) tailCode x
    rwa [codeConcat_codePrefix_codeDrop] at heq
  let A : ℕ → Metric.ClosedBoundeds X := fun p ↦
    ⟨closure (wordMap f (codePrefix tailCode p) '' (B : Set X)),
      isClosedBounded_closure_wordMap_image hf (codePrefix tailCode p) B⟩
  let L : Metric.ClosedBoundeds X :=
    ⟨closure (limitMap hf tailCode '' (B : Set X)),
      isClosedBounded_closure_limitMap_image hf tailCode B⟩
  have hanti : Antitone A := fun m n hmn ↦
    antitone_closure_wordMap_codePrefix hf hB tailCode hmn
  have hdist_tend : Tendsto (fun p : ℕ ↦
      Metric.hausdorffDist (A p : Set X) (L : Set X)) atTop (𝓝 0) := by
    have hp := prop_3_6 hf tailCode B.isBounded
    refine hp.congr fun p ↦ ?_
    change Metric.hausdorffDist (wordMap f (codePrefix tailCode p) '' (B : Set X))
        (limitMap hf tailCode '' (B : Set X)) =
      Metric.hausdorffDist (closure (wordMap f (codePrefix tailCode p) '' (B : Set X)))
        (closure (limitMap hf tailCode '' (B : Set X)))
    exact prop_2_2_ii _ _
  have htend : Tendsto A atTop (𝓝 L) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact hdist_tend
  have hinter : (L : Set X) = ⋂ p : ℕ, (A p : Set X) :=
    iInter_eq_of_antitone_tendsto hanti htend
  exact ⟨htail_inr, hcomp, hinter, htend, hdist_tend⟩

/-- Point-attractor monotonicity along finite words: `pointAttractor hf (wordMap f w x) ⊆
pointAttractor hf x`. -/
theorem pointAttractor_wordMap_subset {I J X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty (I ⊕ J)] {f : I ⊕ J → X → X} (hf : IsMIIFS f) (w : FiniteWord (I ⊕ J)) (x : X) :
    (pointAttractor hf (wordMap f w x) : Set X) ⊆ (pointAttractor hf x : Set X) := by
  induction w with
  | nil => simp
  | cons k u ih =>
    change (pointAttractor hf (Dynamics.wordMap f (k :: u) x) : Set X) ⊆ _
    rw [Dynamics.wordMap_cons, Function.comp_apply]
    exact (lemma_2_14 hf (wordMap f u x) k).trans ih

/-- Point-attractor inclusion along limit maps: `pointAttractor hf (limitMap hf α x) ⊆
pointAttractor hf x`. -/
theorem lemma_3_10 {I J X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty (I ⊕ J)]
    {f : I ⊕ J → X → X} (hf : IsMIIFS f) (α : CodeSpace (I ⊕ J)) (x : X) :
    (pointAttractor hf (limitMap hf α x) : Set X) ⊆ (pointAttractor hf x : Set X) := by
  intro y hy
  have htend_g : Tendsto (fun n : ℕ ↦ gPointAttractor hf (wordMap f (codePrefix α n) x)) atTop
      (𝓝 (gPointAttractor hf (limitMap hf α x))) :=
    (lipschitzWith_gPointAttractor hf).continuous.continuousAt.tendsto.comp
      (tendsto_wordMap_codePrefix_limitMap hf α x)
  have htend_A : Tendsto (fun n : ℕ ↦ pointAttractor hf (wordMap f (codePrefix α n) x)) atTop
      (𝓝 (pointAttractor hf (limitMap hf α x))) := by
    simpa [gPointAttractor_eq] using htend_g
  obtain ⟨m, u, _, hu_mem, hu_tend⟩ := (prop_2_4_limit_mem htend_A y).mp hy
  refine (pointAttractor hf x).isClosed.mem_of_tendsto hu_tend (Eventually.of_forall fun k ↦ ?_)
  exact pointAttractor_wordMap_subset hf (codePrefix α (m k)) x (hu_mem k)

end AttractorsAndNestedCells

end Papers.arxiv_2505_10688
