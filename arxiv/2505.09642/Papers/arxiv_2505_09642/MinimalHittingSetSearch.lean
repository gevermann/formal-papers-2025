module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Mezzini, Fernando Cuartero Gomez,
   Jose Javier Paulet Gonzalez, Hernan Indibil de la Cruz Calvo, Vicente Pascual, Fernando L.
   Pelayo, "Experimental algorithms for the dualization problem", arXiv:2505.09642,
   https://arxiv.org/abs/2505.09642. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09642.HittingSetCounting

import Mathlib.Tactic.Linarith

/-!
# Section 3.2: Minimal Hitting-Set Search Algorithm, Section 4 Generator, and Joint Witnesses

This module formalizes Section 3.2 (Algorithm 4, `alg:minimal_hitting_sets`), the Section 4
experimental hypergraph generator invariant, and unconditional non-degenerate joint-hypothesis
witnesses for *Experimental algorithms for the dualization problem* (`arXiv:2505.09642`,
`main.tex:293-320`) under standard Lean axioms:

- **Algorithm 4 (`alg:minimal_hitting_sets`, `main.tex:297-314`)**:
  - `algSearchMinimalHittingSet` scans Hamming weights `i = 1, …, ⌊n/2⌋` in increasing order for
    a Boolean vector `x` with `f(x) = false` and `f(x̄) = false`, returning `some x` on the first
    match or `none` (`True`, certifying self-duality).
  - `algSearchMinimalHittingSet_sound`: every returned `some x` satisfies `f(x) = false`,
    `f(x̄) = false`, `1 ≤ w(x) ≤ n / 2`, and `Finset.IsDualityWitness F F (supportEquiv x)`.
  - `algSearchMinimalHittingSet_eq_none_iff_isSelfDual`: for every nonempty PIDNF `F` satisfying
    `eq:intersect` (in particular whenever `1 ≤ n` and `V(F) = univ`),
    `algSearchMinimalHittingSet F = none` iff `evalPosDNF F` is self-dual.
  - `algSearchMinimalHittingSet_min_weight` & `algSearchMinimalHittingSet_isMinimalTransversal`:
    because weights are scanned in strictly increasing order, any returned `x` minimizes Hamming
    weight among duality witnesses, and its support `supportEquiv x` is an **inclusion-minimal
    hitting set** of `F` missing from `F` (`supportEquiv x ∈ F.transversalDual \ F`), justifying
    the algorithm's title.
  - `algSearchMinimalHittingSet_empty_edge_case`: records that when `F = ∅`, the loop over
    `1 ≤ i ≤ ⌊n/2⌋` misses `w(0) = 0` and returns `none` even though `evalPosDNF ∅` is not
    self-dual (explaining why `F.Nonempty`, automatic from `1 ≤ n` and `V(F) = univ`, is required).
- **Section 4 Generator Invariant (`main.tex:318`)**: `generatorStep_preserves_pidnf_and_intersect`.
- **Unconditional Non-Degenerate Joint-Hypothesis Witnesses**: `joint_witness_selfDual_fin_five`
  and `joint_witness_nonSelfDual_fin_five` (exhibiting both the self-dual and non-self-dual
  branches of Algorithm 4, Algorithm 1, and Algorithm 3 on genuine `Fin 5` PIDNFs).
-/

public section

namespace Papers.arxiv_2505_09642

open Cslib Finset

section AlgorithmFour

/-- Canonical enumeration of all `2^n` Boolean vectors in `BitString n`. -/
def allBitStrings (n : ℕ) : List (BitString n) :=
  (List.finRange (2 ^ n)).map (BitString.equivFin n).symm

/-- Every `x : BitString n` occurs in `allBitStrings n`. -/
theorem mem_allBitStrings {n : ℕ} (x : BitString n) : x ∈ allBitStrings n := by
  rw [allBitStrings, List.mem_map]
  exact ⟨BitString.equivFin n x, List.mem_finRange _, Equiv.symm_apply_apply _ x⟩

/-- Inner loop of Algorithm 4 (`main.tex:306-310`): search all `x ∈ {0, 1}^n` with Hamming weight
`w(x) = i` for a witness `f(x) = 0 ∧ f(x̄) = 0`. -/
def searchAtWeight {n : ℕ} (F : Finset (Finset (Fin n))) (i : ℕ) : Option (BitString n) :=
  (allBitStrings n).find? fun x ↦
    BitString.weight x == i && !evalPosDNF F x && !evalPosDNF F (complVec x)

/-- Outer loop helper iterating over a list of Hamming weights in order. -/
def searchWeights {n : ℕ} (F : Finset (Finset (Fin n))) : List ℕ → Option (BitString n)
  | [] => none
  | i :: rest =>
    match searchAtWeight F i with
    | some x => some x
    | none => searchWeights F rest

/-- **Algorithm 4 (`alg:minimal_hitting_sets`, `main.tex:297-314`)**: searches Hamming weights
`i = 1, …, ⌊n/2⌋` in increasing order for `x ∈ {0, 1}^n` with `f(x) = 0` and `f(x̄) = 0`.
Returns `some x` if found, or `none` (corresponding to `True`: `f` is self-dual). -/
def algSearchMinimalHittingSet {n : ℕ} (F : Finset (Finset (Fin n))) : Option (BitString n) :=
  searchWeights F ((List.range (n / 2)).map (· + 1))

private lemma searchAtWeight_eq_some_spec {n : ℕ} {F : Finset (Finset (Fin n))} {i : ℕ}
    {x : BitString n} (h : searchAtWeight F i = some x) :
    BitString.weight x = i ∧ evalPosDNF F x = false ∧ evalPosDNF F (complVec x) = false := by
  rw [searchAtWeight] at h
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hpred
  exact ⟨hpred.1.1, hpred.1.2, hpred.2⟩

private lemma searchAtWeight_eq_none_iff {n : ℕ} {F : Finset (Finset (Fin n))} {i : ℕ} :
    searchAtWeight F i = none ↔
      ∀ x : BitString n, BitString.weight x = i →
        ¬ (evalPosDNF F x = false ∧ evalPosDNF F (complVec x) = false) := by
  rw [searchAtWeight, List.find?_eq_none]
  constructor
  · intro hall x hwi ⟨hfx, hfcx⟩
    have h := hall x (mem_allBitStrings x)
    simp [hwi, hfx, hfcx] at h
  · intro hall x _
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and]
    rintro ⟨hwi, hfx⟩ hfcx
    exact hall x hwi ⟨hfx, hfcx⟩

private lemma searchWeights_eq_none_iff {n : ℕ} {F : Finset (Finset (Fin n))} :
    ∀ L : List ℕ, searchWeights F L = none ↔ ∀ i ∈ L, searchAtWeight F i = none
  | [] => by simp [searchWeights]
  | i :: rest => by
    simp only [searchWeights, List.mem_cons, forall_eq_or_imp]
    cases h : searchAtWeight F i with
    | some x => simp
    | none =>
      simp only [true_and]
      exact searchWeights_eq_none_iff rest

private lemma searchWeights_eq_some_min {n : ℕ} {F : Finset (Finset (Fin n))} :
    ∀ (L : List ℕ) {x : BitString n}, L.Pairwise (· < ·) → searchWeights F L = some x →
      BitString.weight x ∈ L ∧
        evalPosDNF F x = false ∧ evalPosDNF F (complVec x) = false ∧
        ∀ j ∈ L, j < BitString.weight x → searchAtWeight F j = none
  | [], _, _, h => by simp [searchWeights] at h
  | i :: rest, x, hpw, h => by
    simp only [searchWeights] at h
    obtain ⟨hlt_rest, hpw_rest⟩ := List.pairwise_cons.mp hpw
    cases hi : searchAtWeight F i with
    | some y =>
      rw [hi] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hw, hfx, hfcx⟩ := searchAtWeight_eq_some_spec hi
      refine ⟨hw ▸ List.mem_cons_self, hfx, hfcx, fun j hj hji ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjr
      · omega
      · have := hlt_rest j hjr
        omega
    | none =>
      rw [hi] at h
      obtain ⟨hmem, hfx, hfcx, hmin⟩ := searchWeights_eq_some_min rest hpw_rest h
      refine ⟨List.mem_cons_of_mem i hmem, hfx, hfcx, fun j hj hjl ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hjr
      · exact hi
      · exact hmin j hjr hjl

private lemma pairwise_lt_range_succ (m : ℕ) :
    ((List.range m).map (· + 1)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h ↦ by omega

/-- **Soundness of Algorithm 4 (`alg:minimal_hitting_sets`, `main.tex:297-314`)**: whenever
Algorithm 4 returns `some x`, we have `f(x) = false`, `f(x̄) = false`, `1 ≤ w(x) ≤ ⌊n/2⌋`, and
`supportEquiv x` is a duality witness `Finset.IsDualityWitness F F (supportEquiv x)`. -/
theorem algSearchMinimalHittingSet_sound {n : ℕ} {F : Finset (Finset (Fin n))}
    {x : BitString n} (h : algSearchMinimalHittingSet F = some x) :
    evalPosDNF F x = false ∧ evalPosDNF F (complVec x) = false ∧
      1 ≤ BitString.weight x ∧ BitString.weight x ≤ n / 2 ∧
      Finset.IsDualityWitness F F (BitString.supportEquiv x) := by
  obtain ⟨hmem, hfx, hfcx, _⟩ :=
    searchWeights_eq_some_min _ (pairwise_lt_range_succ (n / 2)) h
  rw [List.mem_map] at hmem
  obtain ⟨k, hk, hwk⟩ := hmem
  rw [List.mem_range] at hk
  refine ⟨hfx, hfcx, by omega, by omega, ?_⟩
  rw [Finset.isDualityWitness_iff]
  exact ⟨(evalPosDNF_complVec_eq_false_iff_isTransversal F x).mp hfcx,
    (evalPosDNF_eq_false_iff_isIndepFamily F x).mp hfx⟩

/-- Every nonempty `F` evaluates to `true` on the all-ones vector, so no weight-0 vector `x`
can satisfy `f(x̄) = false`. -/
private lemma evalPosDNF_allTrue_of_nonempty {n : ℕ} {F : Finset (Finset (Fin n))}
    (hne : F.Nonempty) :
    evalPosDNF F (fun _ ↦ true) = true := by
  rw [evalPosDNF_eq_true_iff]
  obtain ⟨e, heF⟩ := hne
  exact ⟨e, heF, fun _ _ ↦ rfl⟩

/-- If `F` is nonempty and `evalPosDNF F (complVec x) = false`, then `1 ≤ BitString.weight x`. -/
private lemma one_le_weight_of_eval_complVec_false {n : ℕ} {F : Finset (Finset (Fin n))}
    (hne : F.Nonempty) {x : BitString n} (hfcx : evalPosDNF F (complVec x) = false) :
    1 ≤ BitString.weight x := by
  by_contra h0
  have hw0 : BitString.weight x = 0 := by omega
  have hxfalse : x = fun _ ↦ false := by
    funext i
    rw [BitString.weight_eq_sum_toNat] at hw0
    have hi : (x i).toNat = 0 :=
      (Finset.sum_eq_zero_iff.mp hw0) i (Finset.mem_univ i)
    cases hxi : x i
    · rfl
    · simp [hxi] at hi
  have hcxtrue : complVec x = fun _ ↦ true := by
    funext i
    simp [hxfalse, complVec_apply]
  rw [hcxtrue, evalPosDNF_allTrue_of_nonempty hne] at hfcx
  simp at hfcx

/-- **Completeness and decision correctness of Algorithm 4 (`alg:minimal_hitting_sets`,
`main.tex:297-314`)**: for any nonempty positive DNF `F` satisfying pairwise intersection
(`eq:intersect`), Algorithm 4 returns `none` (`True`) if and only if `evalPosDNF F` is self-dual. -/
theorem algSearchMinimalHittingSet_eq_none_iff_isSelfDual {n : ℕ} {F : Finset (Finset (Fin n))}
    (hne : F.Nonempty) (hinter : Finset.AreMutuallyIntersecting F F) :
    algSearchMinimalHittingSet F = none ↔ IsSelfDual (evalPosDNF F) := by
  constructor
  · intro hnone
    rw [isSelfDual_iff]
    intro x
    by_contra hneq
    have hle := lemma_less_than_2 hinter x
    have hboth : evalPosDNF F x = false ∧ evalPosDNF F (complVec x) = false := by
      cases h1 : evalPosDNF F x <;> cases h2 : evalPosDNF F (complVec x) <;> simp_all
    have hsumw : BitString.weight (complVec x) + BitString.weight x = n := by
      have hfun : complVec x = fun i ↦ !x i := funext (complVec_apply x)
      rw [hfun]
      simpa [Fintype.card_fin] using BitString.weight_not_add x
    have hcases : BitString.weight x ≤ n / 2 ∨ BitString.weight (complVec x) ≤ n / 2 := by omega
    have hhall := (searchWeights_eq_none_iff _).mp hnone
    rcases hcases with hwx | hwcx
    · have hw1 : 1 ≤ BitString.weight x := one_le_weight_of_eval_complVec_false hne hboth.2
      have hmem : BitString.weight x ∈ (List.range (n / 2)).map (· + 1) := by
        rw [List.mem_map]
        exact ⟨BitString.weight x - 1, List.mem_range.mpr (by omega), by omega⟩
      exact (searchAtWeight_eq_none_iff.mp (hhall _ hmem)) x rfl hboth
    · have hboth' : evalPosDNF F (complVec x) = false ∧
          evalPosDNF F (complVec (complVec x)) = false := by
        simpa using And.intro hboth.2 hboth.1
      have hw1 : 1 ≤ BitString.weight (complVec x) :=
        one_le_weight_of_eval_complVec_false hne hboth'.2
      have hmem : BitString.weight (complVec x) ∈ (List.range (n / 2)).map (· + 1) := by
        rw [List.mem_map]
        exact ⟨BitString.weight (complVec x) - 1, List.mem_range.mpr (by omega), by omega⟩
      exact (searchAtWeight_eq_none_iff.mp (hhall _ hmem)) (complVec x) rfl hboth'
  · intro hself
    rw [algSearchMinimalHittingSet, searchWeights_eq_none_iff]
    intro i _
    rw [searchAtWeight_eq_none_iff]
    intro x _ ⟨hfx, hfcx⟩
    have hx := hself.apply x
    rw [hfx, hfcx] at hx
    simp at hx

/-- Corollary for active hypergraphs on `n ≥ 1` variables (`V(F) = univ` implies `F.Nonempty`). -/
theorem algSearchMinimalHittingSet_eq_none_iff_isSelfDual_of_vertexSet {n : ℕ}
    {F : Finset (Finset (Fin n))} (hn : 1 ≤ n) (hV : vertexSet F = Finset.univ)
    (hinter : Finset.AreMutuallyIntersecting F F) :
    algSearchMinimalHittingSet F = none ↔ IsSelfDual (evalPosDNF F) := by
  have hne : F.Nonempty := by
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ vertexSet F := hV ▸ Finset.mem_univ _
    obtain ⟨e, heF, _⟩ := mem_vertexSet_iff.mp h0
    exact ⟨e, heF⟩
  exact algSearchMinimalHittingSet_eq_none_iff_isSelfDual hne hinter

/-- **Minimum-weight optimality of Algorithm 4 (`main.tex:305-311`)**: whenever `F` is nonempty and
Algorithm 4 returns `some x`, `x` attains the minimum Hamming weight among all `y` with
`f(y) = false ∧ f(ȳ) = false`. -/
theorem algSearchMinimalHittingSet_min_weight {n : ℕ} {F : Finset (Finset (Fin n))}
    (hne : F.Nonempty) {x : BitString n} (h : algSearchMinimalHittingSet F = some x)
    {y : BitString n} (hfy : evalPosDNF F y = false) (hfcy : evalPosDNF F (complVec y) = false) :
    BitString.weight x ≤ BitString.weight y := by
  obtain ⟨hmem, _, _, hmin⟩ :=
    searchWeights_eq_some_min _ (pairwise_lt_range_succ (n / 2)) h
  have hwx_le : BitString.weight x ≤ n / 2 := (algSearchMinimalHittingSet_sound h).2.2.2.1
  by_contra hlt
  push Not at hlt
  have hwy1 : 1 ≤ BitString.weight y := one_le_weight_of_eval_complVec_false hne hfcy
  have hmemy : BitString.weight y ∈ (List.range (n / 2)).map (· + 1) := by
    rw [List.mem_map]
    exact ⟨BitString.weight y - 1, List.mem_range.mpr (by omega), by omega⟩
  have hnone := hmin (BitString.weight y) hmemy hlt
  exact (searchAtWeight_eq_none_iff.mp hnone) y rfl ⟨hfy, hfcy⟩

/-- **Inclusion-minimal hitting-set extraction theorem for Algorithm 4 (`main.tex:293-314`)**:
whenever `F` is nonempty and Algorithm 4 returns `some x`, `supportEquiv x` is an
inclusion-minimal hitting set of `F` that is not already in `F`
(`supportEquiv x ∈ F.transversalDual \ F`), rigorously explaining the algorithm's title
*"Search minimal hitting set"*. -/
theorem algSearchMinimalHittingSet_isMinimalTransversal {n : ℕ} {F : Finset (Finset (Fin n))}
    (hne : F.Nonempty) {x : BitString n} (h : algSearchMinimalHittingSet F = some x) :
    F.IsMinimalTransversal (BitString.supportEquiv x) ∧
      BitString.supportEquiv x ∈ F.transversalDual \ F := by
  obtain ⟨hfx, hfcx, _, _, hwit⟩ := algSearchMinimalHittingSet_sound h
  have htr : F.IsTransversal (BitString.supportEquiv x) := hwit.1
  have hind : F.IsIndepFamily (BitString.supportEquiv x) := hwit.2
  have hmin : F.IsMinimalTransversal (BitString.supportEquiv x) := by
    refine ⟨htr, fun T' hssub hT'tr ↦ ?_⟩
    let y : BitString n := BitString.supportEquiv.symm T'
    have hsuppy : BitString.supportEquiv y = T' := Equiv.apply_symm_apply _ T'
    have hfy : evalPosDNF F y = false := by
      rw [evalPosDNF_eq_false_iff_isIndepFamily, hsuppy]
      exact hind.anti hssub.subset
    have hfcy : evalPosDNF F (complVec y) = false := by
      rw [evalPosDNF_complVec_eq_false_iff_isTransversal, hsuppy]
      exact hT'tr
    have hle := algSearchMinimalHittingSet_min_weight hne h hfy hfcy
    have hcard_eq : ∀ z : BitString n, BitString.weight z = (BitString.supportEquiv z).card := by
      intro z
      rw [BitString.weight_eq_sum_toNat, BitString.supportEquiv_apply, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases z i <;> simp
    rw [hcard_eq x, hcard_eq y, hsuppy] at hle
    exact Nat.not_lt_of_ge hle (Finset.card_lt_card hssub)
  have hnotmem : BitString.supportEquiv x ∉ F := fun hmem ↦
    (Finset.isIndepFamily_iff.mp hind) _ hmem Subset.rfl
  exact ⟨hmin, Finset.mem_sdiff.mpr ⟨Finset.mem_transversalDual_iff.mpr hmin, hnotmem⟩⟩

/-- **Boundary note for Algorithm 4 (`main.tex:305`)**: when `F = ∅`, `algSearchMinimalHittingSet ∅`
returns `none` (`True`) even though `evalPosDNF ∅` (identically `false`) is not self-dual,
confirming why `F.Nonempty` (automatic when `1 ≤ n` and `V(F) = univ`) is necessary. -/
theorem algSearchMinimalHittingSet_empty_edge_case :
    algSearchMinimalHittingSet (∅ : Finset (Finset (Fin 1))) = none ∧
      ¬ IsSelfDual (evalPosDNF (∅ : Finset (Finset (Fin 1)))) := by
  refine ⟨by decide, ?_⟩
  intro hself
  have h := hself.apply (fun _ ↦ false)
  simp [evalPosDNF_empty] at h

end AlgorithmFour

section SectionFourGenerator

variable {V : Type*} [DecidableEq V]

/-- **Section 4 random-hypergraph generator invariant (`main.tex:318`)**: adding a nonempty subset
`t` to `H` provided no hyperedge of `H` is contained in `t`, `t` is not contained in any hyperedge
of `H`, and `t` intersects every hyperedge of `H` preserves both irredundancy (PIDNF) and pairwise
intersection (`eq:intersect`). -/
theorem generatorStep_preserves_pidnf_and_intersect {H : Finset (Finset V)} {t : Finset V}
    (hirr : IsIrredundantPosDNF H) (hinter : Finset.AreMutuallyIntersecting H H)
    (htne : t.Nonempty) (hnosub : ∀ e ∈ H, ¬ e ⊆ t) (hnosup : ∀ e ∈ H, ¬ t ⊆ e)
    (htinter : ∀ e ∈ H, (t ∩ e).Nonempty) :
    IsIrredundantPosDNF (insert t H) ∧
      Finset.AreMutuallyIntersecting (insert t H) (insert t H) := by
  have hanti := (isIrredundantPosDNF_iff_isAntichain H).mp hirr
  refine ⟨(isIrredundantPosDNF_iff_isAntichain _).mpr ?_, ?_⟩
  · intro a ha b hb hne hsub
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | haH <;> rcases hb with rfl | hbH
    · exact hne rfl
    · exact hnosup b hbH hsub
    · exact hnosub a haH hsub
    · exact hanti haH hbH hne hsub
  · rw [Finset.areMutuallyIntersecting_iff]
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | haH <;>
    rcases Finset.mem_insert.mp hb with rfl | hbH
    · simpa using htne
    · exact htinter b hbH
    · rw [Finset.inter_comm]
      exact htinter a haH
    · exact (Finset.areMutuallyIntersecting_iff.mp hinter) a haH b hbH

end SectionFourGenerator

section JointNonVacuityWitnesses

/-- A non-self-dual pairwise-intersecting PIDNF on `Fin 5` obtained by deleting `{2, 3, 4}` from
`exampleHypergraph`, with all 5 variables active. -/
def nonSelfDualExample : Finset (Finset (Fin 5)) :=
  {{0, 3}, {0, 4}, {1, 3, 4}, {0, 1, 2}}

/-- **Unconditional non-degenerate joint-hypothesis witness (self-dual case, `Fin 5`)**:
`exampleHypergraph` simultaneously satisfies all hypotheses of Proposition 1, Lemma 2, Lemma 3,
Lemma 4, Algorithm 1 (`algorithmDual = true`), Lemma 9, Lemma 11, Lemma 13
(`algCountHittingSets = 16`), and Algorithm 4 (`algSearchMinimalHittingSet = none`). -/
theorem joint_witness_selfDual_fin_five :
    let F := exampleHypergraph
    F.Nonempty ∧ vertexSet F = Finset.univ ∧ IsPIDNF F (evalPosDNF F) ∧
      Finset.AreMutuallyIntersecting F F ∧ IsSelfDual (evalPosDNF F) ∧
      algorithmDual F = true ∧ algCountHittingSets F = 16 ∧
      algSearchMinimalHittingSet F = none := by
  obtain ⟨hV, hirr, hinter⟩ := exampleHypergraph_props
  obtain ⟨_, _, _, halg3, hsd⟩ := example_three_self_dual
  have hne : exampleHypergraph.Nonempty := ⟨{0, 3}, by decide⟩
  have hpid : IsPIDNF exampleHypergraph (evalPosDNF exampleHypergraph) :=
    (isPIDNF_iff _ _).mpr ⟨rfl, hirr⟩
  have halg1 : algorithmDual exampleHypergraph = true :=
    (algorithmDual_eq_true_iff_isSelfDual (by omega) hpid hinter).mpr hsd
  have halg4 : algSearchMinimalHittingSet exampleHypergraph = none :=
    (algSearchMinimalHittingSet_eq_none_iff_isSelfDual hne hinter).mpr hsd
  exact ⟨hne, hV, hpid, hinter, hsd, halg1, halg3, halg4⟩

/-- **Unconditional non-degenerate joint-hypothesis witness (non-self-dual case, `Fin 5`)**:
`nonSelfDualExample` has `V(F) = univ`, is a PIDNF satisfying `eq:intersect`, is NOT self-dual
(`algorithmDual = false`, `|hit_F| > 16`), and Algorithm 4 returns an explicit witness `x` whose
support is an inclusion-minimal hitting set in `F.transversalDual \ F`. -/
theorem joint_witness_nonSelfDual_fin_five :
    let F := nonSelfDualExample
    F.Nonempty ∧ vertexSet F = Finset.univ ∧ IsPIDNF F (evalPosDNF F) ∧
      Finset.AreMutuallyIntersecting F F ∧ ¬ IsSelfDual (evalPosDNF F) ∧
      algorithmDual F = false ∧ 16 < algCountHittingSets F ∧
      ∃ x : BitString 5, algSearchMinimalHittingSet F = some x ∧
        F.IsMinimalTransversal (BitString.supportEquiv x) ∧
        BitString.supportEquiv x ∈ F.transversalDual \ F := by
  have hsub : nonSelfDualExample ⊆ exampleHypergraph := by decide
  obtain ⟨_, hirr_ex, hinter_ex⟩ := exampleHypergraph_props
  have hanti_ex := (isIrredundantPosDNF_iff_isAntichain _).mp hirr_ex
  have hirr : IsIrredundantPosDNF nonSelfDualExample :=
    (isIrredundantPosDNF_iff_isAntichain _).mpr (hanti_ex.subset (Finset.coe_subset.mpr hsub))
  have hpid : IsPIDNF nonSelfDualExample (evalPosDNF nonSelfDualExample) :=
    (isPIDNF_iff _ _).mpr ⟨rfl, hirr⟩
  have hinter : Finset.AreMutuallyIntersecting nonSelfDualExample nonSelfDualExample := by
    rw [Finset.areMutuallyIntersecting_iff]
    intro a ha b hb
    exact (Finset.areMutuallyIntersecting_iff.mp hinter_ex) a (hsub ha) b (hsub hb)
  have hne : nonSelfDualExample.Nonempty := ⟨{0, 3}, by decide⟩
  have hV : vertexSet nonSelfDualExample = Finset.univ := by decide
  have hnot_sd : ¬ IsSelfDual (evalPosDNF nonSelfDualExample) := by
    intro hsd
    let x : BitString 5 := fun i ↦ decide (i ∈ ({0, 1} : Finset (Fin 5)))
    have hx := hsd.apply x
    have h1 : evalPosDNF nonSelfDualExample x = false := by decide
    have h2 : evalPosDNF nonSelfDualExample (complVec x) = false := by decide
    rw [h1, h2] at hx
    simp at hx
  have halg1 : algorithmDual nonSelfDualExample = false := by
    rw [Bool.eq_false_iff, ne_eq, algorithmDual_eq_true_iff_isSelfDual (by omega) hpid hinter]
    exact hnot_sd
  have hgt16 : 16 < algCountHittingSets nonSelfDualExample := by
    rw [lemma_algCountHittingSets_correct]
    have hiff := (not_isSelfDual_iff_card_hittingSets_gt (n := 5) (by omega)
      hpid hV hinter).1
    simpa using hiff.mp hnot_sd
  have hsome : (algSearchMinimalHittingSet nonSelfDualExample).isSome := by
    cases h : algSearchMinimalHittingSet nonSelfDualExample with
    | none =>
      exact absurd ((algSearchMinimalHittingSet_eq_none_iff_isSelfDual hne hinter).mp h) hnot_sd
    | some _ => rfl
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hmin, hmem⟩ := algSearchMinimalHittingSet_isMinimalTransversal hne hx
  exact ⟨hne, hV, hpid, hinter, hnot_sd, halg1, hgt16, ⟨x, hx, hmin, hmem⟩⟩

end JointNonVacuityWitnesses

end Papers.arxiv_2505_09642
