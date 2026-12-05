module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Averkov, Gregory Emdin, Viktoriia
   Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov, Alexander Smal, Vsevolod Vaskin,
   "Simplifier: A New Tool for Boolean Circuit Simplification", arXiv:2503.19103,
   https://arxiv.org/abs/2503.19103. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19103.PrincipalSubcircuits

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Three-Principal Subcircuits and Linear Bound (`arXiv:2503.19103`, §3.3)

This module proves the sharp repair of Theorem 2 (`thm:3-principal`), the linear `2n` bound on
principal subcircuits (`main.tex:646`), and the structural decomposition of maximal pairs from
Section 3.3 (`sec:principal-subcircuits`) of Averkov et al.,
*Simplifier: A New Tool for Boolean Circuit Simplification* (`arXiv:2503.19103`,
`main.tex`).

## Main results

* `card_maximal_generatorsOfSizeLe_three_le_two`: for every wire `v`, `S_{\le 3}(v)` has at most
  two maximal elements under `g`-inclusion.
* `exists_two_maximal_generators_le_three` and `exists_le_two_or_two_maximal_generators_three`
  (sharp repair of Theorem 2, `thm:3-principal`, `main.tex:641-643`): every wire `v` has at most
  two generators `X, Y ∈ S_{\le 3}(v)` covering all of `S_{\le 3}(v)`; equivalently, when
  `S_3(v) ≠ ∅`, either a single `≤ 2`-element generator dominates all of `S_3(v)` or two elements
  of `S_3(v)` do.
* `card_all_principal_le_three_le` and `card_internal_principal_le_three_le` (Corollary,
  `main.tex:646`): the total number of maximal `≤ 3`-principal generators is at most `2 * (n + g)`
  across all wires and at most `2 * g` across internal gates.
* `maximal_le_three_pair_structure`: structural decomposition of any two distinct maximal elements
  of `S_{\le 3}(v)` around the unique maximal `2`-generator at the topologically highest
  `1`-dominator of `v` (used by `PrincipalThreeLemma.lean` to prove the sharp repair of Lemma 5).
-/

public section

namespace Papers.arxiv_2503_19103

open Cslib.Circuits

section TheoremTwo

variable {σ : Signature} {n g : ℕ}

/-- Under `S_1(v) = {{v}}`, any wire set `F` with `v ∈ g(F)` and `v ∉ F` has cardinality at
least `2`. -/
private theorem two_le_card_of_no_strict_one_dom {p : Program σ n g}
    {v : Wire n g} (hS1 : ∀ e, v ∈ generatedSet p {e} → e = v)
    {F : Finset (Wire n g)} (hvF : v ∈ generatedSet p F) (hvnF : v ∉ F) :
    2 ≤ F.card := by
  by_contra hlt
  have hle1 : F.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, generatedSet_empty] at hvF
    exact Finset.notMem_empty v hvF
  · obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp h1
    have hev : e = v := hS1 e (he_eq ▸ hvF)
    exact hvnF (he_eq ▸ hev ▸ Finset.mem_singleton_self v)

/-- **Dichotomy for maximal `S_3(v)` vs `M = max S_2(v)`**: Assuming `S_1(v) = {{v}}` and `M` is
the maximum element of `S_2(v)`, every maximal element `X` of `S_3(v)` satisfies either
`g(X) ⊆ g(M)` or `g(M) ⊆ g(X)`. -/
private theorem dichotomy_maximal_three_vs_max_two {p : Program σ n g} (hp : HasPositiveArity p)
    {v : Wire n g} (hS1 : ∀ e, v ∈ generatedSet p {e} → e = v)
    {M : Finset (Wire n g)} (hM : M ∈ generatorsOfSize p 2 v)
    (hMmax : ∀ M' ∈ generatorsOfSize p 2 v, generatedSet p M' ⊆ generatedSet p M)
    {X : Finset (Wire n g)} (hX : X ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v)) :
    generatedSet p X ⊆ generatedSet p M ∨ generatedSet p M ⊆ generatedSet p X := by
  obtain ⟨hX3, hXmax⟩ := mem_maximalByGeneratedSet.mp hX
  obtain ⟨hXcard, hXmin⟩ := mem_generatorsOfSize.mp hX3
  obtain ⟨hMcard, hMmin⟩ := mem_generatorsOfSize.mp hM
  set A := generatedSet p X
  set G := generatedSet p M
  set D := frontier p (A ∩ G)
  set E := frontier p (generatedSet p (A ∪ G))
  have hfA : frontier p A = X := frontier_generatedSet_of_minimal hp hXmin
  have hfG : frontier p G = M := frontier_generatedSet_of_minimal hp hMmin
  have hcl_inter : IsGenClosed p (A ∩ G) :=
    (isGenClosed_generatedSet p X).inter (isGenClosed_generatedSet p M)
  have hcl_join : IsGenClosed p (generatedSet p (A ∪ G)) :=
    isGenClosed_generatedSet p (A ∪ G)
  have hvD : v ∈ generatedSet p D := by
    rw [generatedSet_frontier hp hcl_inter]
    exact Finset.mem_inter.mpr ⟨hXmin.mem, hMmin.mem⟩
  have hvE : v ∈ generatedSet p E := by
    rw [generatedSet_frontier hp hcl_join]
    exact subset_generatedSet p _ (Finset.mem_union_left _ hXmin.mem)
  have hnX : v ∉ X := notMem_of_isMinimalGeneratorFor hXmin (by omega)
  have hnM : v ∉ M := notMem_of_isMinimalGeneratorFor hMmin (by omega)
  have hvnDE := notMem_frontier_inter_and_join hp hXmin.mem hMmin.mem hnX hnM
  have hDge2 : 2 ≤ D.card := two_le_card_of_no_strict_one_dom hS1 hvD hvnDE.1
  have hEge2 : 2 ≤ E.card := two_le_card_of_no_strict_one_dom hS1 hvE hvnDE.2
  have hsubm : D.card + E.card ≤ 5 := by
    have h := frontier_inter_card_add_frontier_join_card_le hp A G
    rw [hfA, hfG, hXcard, hMcard] at h
    exact h
  by_cases hE2 : E.card = 2
  · left
    have hEmin : IsMinimalGeneratorFor p v E := by
      refine ⟨hvE, fun W hW hvW => ?_⟩
      have hWge2 : 2 ≤ W.card :=
        two_le_card_of_no_strict_one_dom hS1 hvW (fun hvW' => hvnDE.2 (hW.subset hvW'))
      have hWlt : W.card < 2 := hE2 ▸ Finset.card_lt_card hW
      omega
    have hEsub : generatedSet p E ⊆ G := hMmax E (mem_generatorsOfSize.mpr ⟨hE2, hEmin⟩)
    rw [generatedSet_frontier hp hcl_join] at hEsub
    exact (Finset.subset_union_left.trans (subset_generatedSet p (A ∪ G))).trans hEsub
  · have hE3 : E.card = 3 := by omega
    have hD2 : D.card = 2 := by omega
    by_cases hAsub : X ⊆ G
    · exact Or.inl (generatedSet_subset_of_subset p hAsub)
    by_cases hMsub : M ⊆ A
    · exact Or.inr (generatedSet_subset_of_subset p hMsub)
    exfalso
    set A₁ := X \ G
    set A₂ := X ∩ M
    set A₃ := X ∩ (G \ M)
    set B₁ := M \ A
    set B₃ := M ∩ (A \ X)
    have hB₁_pos : 1 ≤ B₁.card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hMsub)
    have hDsub : D ⊆ (A₂ ∪ A₃) ∪ B₃ := by
      simpa only [D, A₂, A₃, B₃, hfA, hfG] using frontier_inter_subset p A G
    have hEsub : E ⊆ (A₁ ∪ B₁) ∪ A₂ := by
      simpa only [E, A₁, B₁, A₂, hfA, hfG] using frontier_join_subset hp A G
    have hB₃_pos : 1 ≤ B₃.card := by
      by_contra h0
      have hB3e : B₃ = ∅ := Finset.card_eq_zero.mp (by omega)
      have hDX : D ⊆ X := by
        intro w hw
        have hw' := hDsub hw
        rw [hB3e, Finset.union_empty] at hw'
        rcases Finset.mem_union.mp hw' with h2 | h3
        · exact (Finset.mem_inter.mp h2).1
        · exact (Finset.mem_inter.mp h3).1
      have hss : D ⊂ X := Finset.ssubset_iff_subset_ne.mpr
        ⟨hDX, fun heq => by rw [heq, hXcard] at hD2; omega⟩
      exact hXmin.minimal D hss hvD
    have hMpart : B₁.card + A₂.card + B₃.card = 2 := by
      have hdisj1 : Disjoint B₁ A₂ := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact (Finset.mem_sdiff.mp hw1).2 (subset_generatedSet p X (Finset.mem_inter.mp hw2).1)
      have hdisj2 : Disjoint (B₁ ∪ A₂) B₃ := by
        rw [Finset.disjoint_left]
        intro w hw12 hw3
        have hw3' := Finset.mem_sdiff.mp (Finset.mem_inter.mp hw3).2
        rcases Finset.mem_union.mp hw12 with hw1 | hw2
        · exact (Finset.mem_sdiff.mp hw1).2 hw3'.1
        · exact hw3'.2 (Finset.mem_inter.mp hw2).1
      have hunion : M = (B₁ ∪ A₂) ∪ B₃ := by
        ext w
        simp only [B₁, A₂, B₃, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · intro hw
          by_cases hwA : w ∈ A
          · by_cases hwX : w ∈ X
            · exact Or.inl (Or.inr ⟨hwX, hw⟩)
            · exact Or.inr ⟨hw, hwA, hwX⟩
          · exact Or.inl (Or.inl ⟨hw, hwA⟩)
        · rintro ((⟨hw, _⟩ | ⟨_, hw⟩) | ⟨hw, _⟩) <;> exact hw
      rw [← hMcard, hunion, Finset.card_union_of_disjoint hdisj2,
        Finset.card_union_of_disjoint hdisj1]
    have hB₁_eq1 : B₁.card = 1 := by omega
    have hA₂_eq0 : A₂.card = 0 := by omega
    have hA₂e : A₂ = ∅ := Finset.card_eq_zero.mp hA₂_eq0
    have hEG_sub : E ∩ G ⊆ B₁ := by
      intro w hw
      obtain ⟨hwE, hwG⟩ := Finset.mem_inter.mp hw
      have hw' := hEsub hwE
      rw [hA₂e, Finset.union_empty] at hw'
      rcases Finset.mem_union.mp hw' with hwA1 | hwB1
      · exact absurd hwG (Finset.mem_sdiff.mp hwA1).2
      · exact hwB1
    have hEmin : IsMinimalGeneratorFor p v E := by
      refine ⟨hvE, fun W hW hvW => ?_⟩
      have hWge2 : 2 ≤ W.card :=
        two_le_card_of_no_strict_one_dom hS1 hvW (fun hvW' => hvnDE.2 (hW.subset hvW'))
      have hWlt : W.card < 3 := hE3 ▸ Finset.card_lt_card hW
      have hWcard : W.card = 2 := by omega
      have hWmin : IsMinimalGeneratorFor p v W := by
        refine ⟨hvW, fun U hU hvU => ?_⟩
        have hUge2 : 2 ≤ U.card :=
          two_le_card_of_no_strict_one_dom hS1 hvU
            (fun hvU' => hvnDE.2 (hW.subset (hU.subset hvU')))
        have hUlt : U.card < 2 := hWcard ▸ Finset.card_lt_card hU
        omega
      have hWsubG : W ⊆ G :=
        (subset_generatedSet p W).trans (hMmax W (mem_generatorsOfSize.mpr ⟨hWcard, hWmin⟩))
      have hWsubB1 : W ⊆ B₁ := (Finset.subset_inter hW.subset hWsubG).trans hEG_sub
      have hle1 : W.card ≤ 1 := (Finset.card_le_card hWsubB1).trans hB₁_eq1.le
      omega
    have hE3mem : E ∈ generatorsOfSize p 3 v := mem_generatorsOfSize.mpr ⟨hE3, hEmin⟩
    have hAE : A ⊆ generatedSet p E := by
      rw [generatedSet_frontier hp hcl_join]
      exact Finset.subset_union_left.trans (subset_generatedSet p (A ∪ G))
    have hEA : generatedSet p E ⊆ A := hXmax E hE3mem hAE
    have hGE : G ⊆ generatedSet p E := by
      rw [generatedSet_frontier hp hcl_join]
      exact Finset.subset_union_right.trans (subset_generatedSet p (A ∪ G))
    exact hMsub ((subset_generatedSet p M).trans (hGE.trans hEA))

/-- Helper: if `u ∈ X ∩ g({a, b})` is a strict ancestor of `a` with `u ≠ b`, then `u` is redundant
in `X` when `{a, b} ⊆ g(X)`. -/
private theorem redundant_of_mem_inter_transGen {p : Program σ n g} (hp : HasPositiveArity p)
    {v a b u : Wire n g} {X : Finset (Wire n g)}
    (hXmin : IsMinimalGeneratorFor p v X) (huX : u ∈ X) (hu_ab : u ∈ generatedSet p {a, b})
    (hb_gen : b ∈ generatedSet p X) (hne_a : u ≠ a) (hne_b : u ≠ b)
    (hanc : Relation.TransGen p.dag.Adj u a) : False := by
  have hu_b : u ∈ generatedSet p {b} := by
    refine (mem_generatedSet_iff_forall_ascendingPath hp {b} u).mpr fun i π => ?_
    obtain ⟨z, hz, hzπ⟩ := (mem_generatedSet_iff_forall_ascendingPath hp {a, b} u).mp hu_ab i π
    rcases Finset.mem_insert.mp hz with rfl | hz2
    · exfalso
      cases Relation.reflTransGen_iff_eq_or_transGen.mp (π.reflTransGen_of_mem hzπ).1 with
      | inl heq => exact hne_a heq
      | inr htr => exact AscendingPath.not_transGen_self p u (hanc.trans htr)
    · exact ⟨z, hz2, hzπ⟩
  have hb_tr : Relation.TransGen p.dag.Adj b u :=
    transGen_of_mem_generatedSet_singleton_ne hp hu_b (Ne.symm hne_b)
  have hb_erase : b ∈ generatedSet p (X.erase u) := by
    refine (mem_generatedSet_iff_forall_ascendingPath hp (X.erase u) b).mpr fun i π => ?_
    obtain ⟨z, hzX, hzπ⟩ := (mem_generatedSet_iff_forall_ascendingPath hp X b).mp hb_gen i π
    have hzu : z ≠ u := by
      intro hzu
      subst hzu
      cases Relation.reflTransGen_iff_eq_or_transGen.mp (π.reflTransGen_of_mem hzπ).1 with
      | inl heq => exact hne_b heq.symm
      | inr htr => exact AscendingPath.not_transGen_self p z (htr.trans hb_tr)
    exact ⟨z, Finset.mem_erase.mpr ⟨hzu, hzX⟩, hzπ⟩
  have hu_erase : u ∈ generatedSet p (X.erase u) :=
    generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr hb_erase) hu_b
  have hX_sub : X ⊆ generatedSet p (X.erase u) := by
    intro w hw
    by_cases hwu : w = u
    · exact hwu ▸ hu_erase
    · exact subset_generatedSet p _ (Finset.mem_erase.mpr ⟨hwu, hw⟩)
  exact hXmin.minimal (X.erase u) (Finset.erase_ssubset huX)
    (generatedSet_subset_of_subset p hX_sub hXmin.mem)

/-- For any `X ∈ S_3(v)` and any `D ∈ S_2(v)` with `g(D) ⊆ g(X)`, we have `X ∩ g(D) ⊆ D` and
`|X ∩ D| ≤ 1`. -/
private theorem inter_generatedSet_subset_of_subset {p : Program σ n g} (hp : HasPositiveArity p)
    {v : Wire n g} {X D : Finset (Wire n g)}
    (hX : X ∈ generatorsOfSize p 3 v) (hD : D ∈ generatorsOfSize p 2 v)
    (hDX : generatedSet p D ⊆ generatedSet p X) :
    X ∩ generatedSet p D ⊆ D ∧ (X ∩ D).card ≤ 1 := by
  obtain ⟨hXcard, hXmin⟩ := mem_generatorsOfSize.mp hX
  obtain ⟨hDcard, hDmin⟩ := mem_generatorsOfSize.mp hD
  obtain ⟨d₁, d₂, hne, rfl⟩ := Finset.card_eq_two.mp hDcard
  have hd1X : d₁ ∈ generatedSet p X :=
    hDX (subset_generatedSet p _ (Finset.mem_insert_self d₁ {d₂}))
  have hd2X : d₂ ∈ generatedSet p X :=
    hDX (subset_generatedSet p _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self d₂)))
  constructor
  · intro u hu
    obtain ⟨huX, huD⟩ := Finset.mem_inter.mp hu
    by_contra hu_notD
    have hne1 : u ≠ d₁ := fun h => hu_notD (by rw [h]; exact Finset.mem_insert_self d₁ {d₂})
    have hne2 : u ≠ d₂ := fun h =>
      hu_notD (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d₂))
    by_cases hanc1 : Relation.TransGen p.dag.Adj u d₁
    · exact redundant_of_mem_inter_transGen hp hXmin huX huD hd2X hne1 hne2 hanc1
    · by_cases hanc2 : Relation.TransGen p.dag.Adj u d₂
      · exact redundant_of_mem_inter_transGen hp hXmin huX
          (Finset.pair_comm d₁ d₂ ▸ huD) hd1X hne2 hne1 hanc2
      · have hnot_anc_erase : ∀ d : Wire n g, d ∈ generatedSet p X → u ≠ d →
            ¬ Relation.TransGen p.dag.Adj u d → d ∈ generatedSet p (X.erase u) := by
          intro d hdX hne_d hnot_tr
          refine (mem_generatedSet_iff_forall_ascendingPath hp (X.erase u) d).mpr fun i π => ?_
          obtain ⟨z, hzX, hzπ⟩ := (mem_generatedSet_iff_forall_ascendingPath hp X d).mp hdX i π
          have hzu : z ≠ u := by
            intro hzu; subst hzu
            cases Relation.reflTransGen_iff_eq_or_transGen.mp (π.reflTransGen_of_mem hzπ).1 with
            | inl heq => exact hne_d heq.symm
            | inr htr => exact hnot_tr htr
          exact ⟨z, Finset.mem_erase.mpr ⟨hzu, hzX⟩, hzπ⟩
        have hDsub : ({d₁, d₂} : Finset (Wire n g)) ⊆ generatedSet p (X.erase u) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with hwd1 | hw2
          · rw [hwd1]; exact hnot_anc_erase d₁ hd1X hne1 hanc1
          · rw [Finset.mem_singleton.mp hw2]; exact hnot_anc_erase d₂ hd2X hne2 hanc2
        exact hXmin.minimal (X.erase u) (Finset.erase_ssubset huX)
          (generatedSet_subset_of_subset p hDsub hDmin.mem)
  · by_contra hgt
    have heq : X ∩ {d₁, d₂} = {d₁, d₂} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [Finset.card_pair hne]; omega)
    have hDsubX : ({d₁, d₂} : Finset (Wire n g)) ⊆ X := heq ▸ Finset.inter_subset_left
    have hss : ({d₁, d₂} : Finset (Wire n g)) ⊂ X := Finset.ssubset_iff_subset_ne.mpr
      ⟨hDsubX, fun h => by rw [h, hXcard] at hDcard; omega⟩
    exact hXmin.minimal {d₁, d₂} hss hDmin.mem

/-- For any two distinct maximal elements `X, Y` of `S_3(v)` (under `S_1(v) = {{v}}`), the frontier
of their join `g(g(X) ∪ g(Y))` can never have cardinality `3`. -/
private theorem frontier_join_card_ne_three_of_maximal {p : Program σ n g} (hp : HasPositiveArity p)
    {v : Wire n g} (hS1 : ∀ e, v ∈ generatedSet p {e} → e = v)
    {X Y : Finset (Wire n g)}
    (hX : X ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v))
    (hY : Y ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v))
    (hne : X ≠ Y) :
    (frontier p (generatedSet p (generatedSet p X ∪ generatedSet p Y))).card ≠ 3 := by
  intro hE3
  obtain ⟨hX3, hXmax⟩ := mem_maximalByGeneratedSet.mp hX
  obtain ⟨hY3, hYmax⟩ := mem_maximalByGeneratedSet.mp hY
  obtain ⟨hXcard, hXmin⟩ := mem_generatorsOfSize.mp hX3
  obtain ⟨hYcard, hYmin⟩ := mem_generatorsOfSize.mp hY3
  set A := generatedSet p X
  set B := generatedSet p Y
  set E := frontier p (generatedSet p (A ∪ B))
  have hfA : frontier p A = X := frontier_generatedSet_of_minimal hp hXmin
  have hfB : frontier p B = Y := frontier_generatedSet_of_minimal hp hYmin
  have hcl_join : IsGenClosed p (generatedSet p (A ∪ B)) := isGenClosed_generatedSet p (A ∪ B)
  have hvE : v ∈ generatedSet p E := by
    rw [generatedSet_frontier hp hcl_join]
    exact subset_generatedSet p _ (Finset.mem_union_left _ hXmin.mem)
  have hnX : v ∉ X := notMem_of_isMinimalGeneratorFor hXmin (by omega)
  have hnY : v ∉ Y := notMem_of_isMinimalGeneratorFor hYmin (by omega)
  have hvnE : v ∉ E := (notMem_frontier_inter_and_join hp hXmin.mem hYmin.mem hnX hnY).2
  have hnotmin : ¬ IsMinimalGeneratorFor p v E := by
    intro hEmin
    have hE3mem : E ∈ generatorsOfSize p 3 v := mem_generatorsOfSize.mpr ⟨hE3, hEmin⟩
    have hAE : A ⊆ generatedSet p E := by
      rw [generatedSet_frontier hp hcl_join]
      exact Finset.subset_union_left.trans (subset_generatedSet p (A ∪ B))
    have hBE : B ⊆ generatedSet p E := by
      rw [generatedSet_frontier hp hcl_join]
      exact Finset.subset_union_right.trans (subset_generatedSet p (A ∪ B))
    have hABeq : A = B :=
      Finset.Subset.antisymm (hAE.trans (hYmax E hE3mem hBE)) (hBE.trans (hXmax E hE3mem hAE))
    exact hne (eq_of_generatedSet_eq_of_minimal hp hXmin hYmin hABeq)
  have hexW : ∃ W ⊂ E, v ∈ generatedSet p W := by
    by_contra hnone
    push Not at hnone
    exact hnotmin ⟨hvE, hnone⟩
  obtain ⟨W, hWE, hvW⟩ := hexW
  have hWge2 : 2 ≤ W.card :=
    two_le_card_of_no_strict_one_dom hS1 hvW (fun hvW' => hvnE (hWE.subset hvW'))
  have hWlt : W.card < 3 := hE3 ▸ Finset.card_lt_card hWE
  have hWcard : W.card = 2 := by omega
  have hWmin : IsMinimalGeneratorFor p v W := by
    refine ⟨hvW, fun U hU hvU => ?_⟩
    have hUge2 : 2 ≤ U.card :=
      two_le_card_of_no_strict_one_dom hS1 hvU (fun hvU' => hvnE (hWE.subset (hU.subset hvU')))
    have hUlt : U.card < 2 := hWcard ▸ Finset.card_lt_card hU
    omega
  have hEsub : E ⊆ (X \ B) ∪ (Y \ A) ∪ (X ∩ Y) := by
    simpa only [E, hfA, hfB] using frontier_join_subset hp A B
  have hEsubXY : E ⊆ X ∪ Y := by
    intro w hw
    rcases Finset.mem_union.mp (hEsub hw) with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp h3).1
  obtain ⟨u₁, u₂, hu12, hW_eq⟩ := Finset.card_eq_two.mp hWcard
  have hnot_inter : ∀ u ∈ W, u ∉ X ∩ Y := by
    intro u huW huXY
    obtain ⟨huX, huY⟩ := Finset.mem_inter.mp huXY
    have hother : ∃ w ∈ W, w ≠ u := by
      rw [hW_eq] at huW ⊢
      rcases Finset.mem_insert.mp huW with rfl | hu2
      · exact ⟨u₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂), hu12.symm⟩
      · rw [Finset.mem_singleton.mp hu2]
        exact ⟨u₁, Finset.mem_insert_self u₁ {u₂}, hu12⟩
    obtain ⟨w, hwW, hwu⟩ := hother
    have hwXY : w ∈ X ∪ Y := hEsubXY (hWE.subset hwW)
    have hWpair : W = {u, w} := by
      rw [hW_eq] at huW hwW ⊢
      rcases Finset.mem_insert.mp huW with rfl | hu2
      · rcases Finset.mem_insert.mp hwW with rfl | hw2
        · exact absurd rfl hwu
        · rw [Finset.mem_singleton.mp hw2]
      · rw [Finset.mem_singleton.mp hu2] at hwu ⊢
        rcases Finset.mem_insert.mp hwW with hwu1 | hw2
        · rw [hwu1]; exact Finset.pair_comm u₁ u₂
        · exact absurd (Finset.mem_singleton.mp hw2) hwu
    rcases Finset.mem_union.mp hwXY with hwX | hwY
    · have hWX : W ⊆ X := by
        rw [hWpair]
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht2
        · exact huX
        · rw [Finset.mem_singleton.mp ht2]; exact hwX
      exact hXmin.minimal W (Finset.ssubset_iff_subset_ne.mpr
        ⟨hWX, fun heq => by rw [heq, hXcard] at hWcard; omega⟩) hvW
    · have hWY : W ⊆ Y := by
        rw [hWpair]
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht2
        · exact huY
        · rw [Finset.mem_singleton.mp ht2]; exact hwY
      exact hYmin.minimal W (Finset.ssubset_iff_subset_ne.mpr
        ⟨hWY, fun heq => by rw [heq, hYcard] at hWcard; omega⟩) hvW
  have hmem_sdiff : ∀ u ∈ W, u ∈ X \ B ∨ u ∈ Y \ A := by
    intro u huW
    rcases Finset.mem_union.mp (hEsub (hWE.subset huW)) with h12 | h3
    · exact Finset.mem_union.mp h12
    · exact absurd h3 (hnot_inter u huW)
  obtain ⟨z, hzE, hzW⟩ := Finset.exists_of_ssubset hWE
  have hE_eq_ins : E = insert z W := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset hzE hWE.subset) ?_).symm
    rw [Finset.card_insert_of_notMem hzW, hWcard, hE3]
  have hkill : ∀ (S : Finset (Wire n g)), IsMinimalGeneratorFor p v S → S.card = 3 →
      z ∈ S → generatedSet p S ⊆ generatedSet p E →
      (∀ u ∈ W, u ∈ S ∨ u ∉ generatedSet p S) → False := by
    intro S hSmin hScard hzS hGS_sub hWsplit
    set GS := generatedSet p S
    set GW := generatedSet p W
    have hEsub_join : E ⊆ generatedSet p (GS ∪ GW) := by
      rw [hE_eq_ins]
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwW
      · exact subset_generatedSet p _ (Finset.mem_union_left _ (subset_generatedSet p S hzS))
      · exact subset_generatedSet p _ (Finset.mem_union_right _ (subset_generatedSet p W hwW))
    have hGW_sub : GW ⊆ generatedSet p E := generatedSet_mono p hWE.subset
    have hjoin_eq : generatedSet p (GS ∪ GW) = generatedSet p E :=
      Finset.Subset.antisymm
        (generatedSet_subset_of_subset p (Finset.union_subset hGS_sub hGW_sub))
        (generatedSet_subset_of_subset p hEsub_join)
    have hfE : frontier p (generatedSet p E) = E := by
      rw [generatedSet_frontier hp hcl_join]
    have hsubm := frontier_inter_card_add_frontier_join_card_le hp GS GW
    rw [frontier_generatedSet_of_minimal hp hSmin, frontier_generatedSet_of_minimal hp hWmin,
      hScard, hWcard, hjoin_eq, hfE, hE3] at hsubm
    have hDle2 : (frontier p (GS ∩ GW)).card ≤ 2 := by omega
    have hDsubS : frontier p (GS ∩ GW) ⊆ S := by
      intro w hw
      have h3 := frontier_inter_subset p GS GW hw
      rw [frontier_generatedSet_of_minimal hp hSmin,
        frontier_generatedSet_of_minimal hp hWmin] at h3
      rcases Finset.mem_union.mp h3 with h12 | h3'
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Finset.mem_inter.mp h1).1
        · exact (Finset.mem_inter.mp h2).1
      · obtain ⟨hwW, hwGS⟩ := Finset.mem_inter.mp h3'
        rcases hWsplit w hwW with hwS | hw_notGS
        · exact hwS
        · exact absurd (Finset.mem_sdiff.mp hwGS).1 hw_notGS
    have hvD : v ∈ generatedSet p (frontier p (GS ∩ GW)) := by
      rw [generatedSet_frontier hp ((isGenClosed_generatedSet p S).inter
        (isGenClosed_generatedSet p W))]
      exact Finset.mem_inter.mpr ⟨hSmin.mem, hvW⟩
    have hss : frontier p (GS ∩ GW) ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨hDsubS, fun heq => by rw [heq, hScard] at hDle2; omega⟩
    exact hSmin.minimal _ hss hvD
  have hAE : A ⊆ generatedSet p E := by
    rw [generatedSet_frontier hp hcl_join]
    exact Finset.subset_union_left.trans (subset_generatedSet p (A ∪ B))
  have hBE : B ⊆ generatedSet p E := by
    rw [generatedSet_frontier hp hcl_join]
    exact Finset.subset_union_right.trans (subset_generatedSet p (A ∪ B))
  rcases Finset.mem_union.mp (hEsubXY hzE) with hzX | hzY
  · exact hkill X hXmin hXcard hzX hAE fun u huW => by
      rcases hmem_sdiff u huW with huXB | huYA
      · exact Or.inl (Finset.mem_sdiff.mp huXB).1
      · exact Or.inr (Finset.mem_sdiff.mp huYA).2
  · exact hkill Y hYmin hYcard hzY hBE fun u huW => by
      rcases hmem_sdiff u huW with huXB | huYA
      · exact Or.inr (Finset.mem_sdiff.mp huXB).2
      · exact Or.inl (Finset.mem_sdiff.mp huYA).1

/-- For two distinct maximal Type-1 elements `X, Y ∈ S_3(v)` (meaning `g(M) ⊆ g(X)` and
`g(M) ⊆ g(Y)` where `M = max S_2(v)` and `S_1(v) = {{v}}`), we have `g(X) ∩ g(Y) = g(M)` and
`M ⊆ X ∪ Y`. -/
private theorem typeOne_pair_structure {p : Program σ n g} (hp : HasPositiveArity p)
    {v : Wire n g} (hS1 : ∀ e, v ∈ generatedSet p {e} → e = v)
    {M : Finset (Wire n g)} (hM : M ∈ generatorsOfSize p 2 v)
    (hMmax : ∀ M' ∈ generatorsOfSize p 2 v, generatedSet p M' ⊆ generatedSet p M)
    {X Y : Finset (Wire n g)}
    (hX : X ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v))
    (hY : Y ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v))
    (hMX : generatedSet p M ⊆ generatedSet p X)
    (hMY : generatedSet p M ⊆ generatedSet p Y)
    (hne : X ≠ Y) :
    generatedSet p X ∩ generatedSet p Y = generatedSet p M ∧ M ⊆ X ∪ Y := by
  obtain ⟨hX3, -⟩ := mem_maximalByGeneratedSet.mp hX
  obtain ⟨hY3, -⟩ := mem_maximalByGeneratedSet.mp hY
  obtain ⟨hXcard, hXmin⟩ := mem_generatorsOfSize.mp hX3
  obtain ⟨hYcard, hYmin⟩ := mem_generatorsOfSize.mp hY3
  obtain ⟨hMcard, hMmin⟩ := mem_generatorsOfSize.mp hM
  set A := generatedSet p X
  set B := generatedSet p Y
  set D := frontier p (A ∩ B)
  set E := frontier p (generatedSet p (A ∪ B))
  have hfA : frontier p A = X := frontier_generatedSet_of_minimal hp hXmin
  have hfB : frontier p B = Y := frontier_generatedSet_of_minimal hp hYmin
  have hcl_inter : IsGenClosed p (A ∩ B) :=
    (isGenClosed_generatedSet p X).inter (isGenClosed_generatedSet p Y)
  have hcl_join : IsGenClosed p (generatedSet p (A ∪ B)) := isGenClosed_generatedSet p (A ∪ B)
  have hnX : v ∉ X := notMem_of_isMinimalGeneratorFor hXmin (by omega)
  have hnY : v ∉ Y := notMem_of_isMinimalGeneratorFor hYmin (by omega)
  have hvnDE := notMem_frontier_inter_and_join hp hXmin.mem hYmin.mem hnX hnY
  have hvD : v ∈ generatedSet p D := by
    rw [generatedSet_frontier hp hcl_inter]
    exact Finset.mem_inter.mpr ⟨hXmin.mem, hYmin.mem⟩
  have hvE : v ∈ generatedSet p E := by
    rw [generatedSet_frontier hp hcl_join]
    exact subset_generatedSet p _ (Finset.mem_union_left _ hXmin.mem)
  have hDge2 : 2 ≤ D.card := two_le_card_of_no_strict_one_dom hS1 hvD hvnDE.1
  have hEge2 : 2 ≤ E.card := two_le_card_of_no_strict_one_dom hS1 hvE hvnDE.2
  have hEne2 : E.card ≠ 2 := by
    intro hE2
    have hEmin : IsMinimalGeneratorFor p v E := by
      refine ⟨hvE, fun W hW hvW => ?_⟩
      have hWge2 : 2 ≤ W.card :=
        two_le_card_of_no_strict_one_dom hS1 hvW (fun hvW' => hvnDE.2 (hW.subset hvW'))
      have hWlt : W.card < 2 := hE2 ▸ Finset.card_lt_card hW
      omega
    have hEsubM : generatedSet p E ⊆ generatedSet p M :=
      hMmax E (mem_generatorsOfSize.mpr ⟨hE2, hEmin⟩)
    rw [generatedSet_frontier hp hcl_join] at hEsubM
    have hAM : A ⊆ generatedSet p M :=
      (Finset.subset_union_left.trans (subset_generatedSet p (A ∪ B))).trans hEsubM
    have hXeqM : X = M :=
      eq_of_generatedSet_eq_of_minimal hp hXmin hMmin (Finset.Subset.antisymm hAM hMX)
    rw [hXeqM, hMcard] at hXcard
    omega
  have hEne3 : E.card ≠ 3 := frontier_join_card_ne_three_of_maximal hp hS1 hX hY hne
  have hsubm : D.card + E.card ≤ 6 := by
    have h := frontier_inter_card_add_frontier_join_card_le hp A B
    rw [hfA, hfB, hXcard, hYcard] at h
    exact h
  have hD2 : D.card = 2 := by omega
  have hDmin : IsMinimalGeneratorFor p v D := by
    refine ⟨hvD, fun W hW hvW => ?_⟩
    have hWge2 : 2 ≤ W.card :=
      two_le_card_of_no_strict_one_dom hS1 hvW (fun hvW' => hvnDE.1 (hW.subset hvW'))
    have hWlt : W.card < 2 := hD2 ▸ Finset.card_lt_card hW
    omega
  have hDsubM : generatedSet p D ⊆ generatedSet p M :=
    hMmax D (mem_generatorsOfSize.mpr ⟨hD2, hDmin⟩)
  rw [generatedSet_frontier hp hcl_inter] at hDsubM
  have hABeqM : A ∩ B = generatedSet p M :=
    Finset.Subset.antisymm hDsubM (Finset.subset_inter hMX hMY)
  refine ⟨hABeqM, ?_⟩
  have hMeqD : M = D := by
    rw [← frontier_generatedSet_of_minimal hp hMmin, ← hABeqM]
  rw [hMeqD]
  intro w hw
  have h3 := frontier_inter_subset p A B hw
  rw [hfA, hfB] at h3
  rcases Finset.mem_union.mp h3 with h12 | h3'
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp h1).1
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp h2).1
  · exact Finset.mem_union_right _ (Finset.mem_inter.mp h3').1

/-- When `S_1(v) = {{v}}`, `S_{\le 3}(v)` has at most two maximal elements under `g`-inclusion. -/
private theorem card_maximal_le_three_of_no_strict_one_dom {p : Program σ n g}
    (hp : HasPositiveArity p) {v : Wire n g}
    (hS1 : ∀ e, v ∈ generatedSet p {e} → e = v) :
    (maximalByGeneratedSet p (generatorsOfSizeLe p 3 v)).card ≤ 2 := by
  set F := generatorsOfSizeLe p 3 v
  set MaxF := maximalByGeneratedSet p F
  by_cases hS2 : (generatorsOfSize p 2 v).Nonempty
  · obtain ⟨M, hM, hMmax⟩ := exists_maximal_generator_two hp hS2
    obtain ⟨hMcard, hMmin⟩ := mem_generatorsOfSize.mp hM
    by_cases hall : ∀ Z ∈ generatorsOfSize p 3 v, generatedSet p Z ⊆ generatedSet p M
    · have hM_memF : M ∈ F := generatorsOfSize_subset_le p (by omega) v hM
      have hsub : MaxF ⊆ {M} := by
        intro X hX
        obtain ⟨hXF, hXmax⟩ := mem_maximalByGeneratedSet.mp hX
        obtain ⟨hXle, hXmin⟩ := mem_generatorsOfSizeLe.mp hXF
        have hXM : generatedSet p X ⊆ generatedSet p M := by
          have hXpos := card_pos_of_isMinimalGeneratorFor hXmin
          have hcases : X.card = 1 ∨ X.card = 2 ∨ X.card = 3 := by omega
          rcases hcases with h1 | h2 | h3
          · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
            have hev : e = v := hS1 e hXmin.mem
            subst hev
            exact generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr hMmin.mem)
          · exact hMmax X (mem_generatorsOfSize.mpr ⟨h2, hXmin⟩)
          · exact hall X (mem_generatorsOfSize.mpr ⟨h3, hXmin⟩)
        have hMX : generatedSet p M ⊆ generatedSet p X := hXmax M hM_memF hXM
        exact Finset.mem_singleton.mpr
          (eq_of_generatedSet_eq_of_minimal hp hXmin hMmin (Finset.Subset.antisymm hXM hMX))
      exact (Finset.card_le_card hsub).trans (by simp)
    · push Not at hall
      obtain ⟨Z₀, hZ₀3, hZ₀notM⟩ := hall
      obtain ⟨X₀, hX₀max3, hZ₀X₀⟩ := exists_maximalByGeneratedSet_dominating p hZ₀3
      have hMX₀ : generatedSet p M ⊆ generatedSet p X₀ := by
        rcases dichotomy_maximal_three_vs_max_two hp hS1 hM hMmax hX₀max3 with hle | hge
        · exact absurd (hZ₀X₀.trans hle) hZ₀notM
        · exact hge
      have hX₀_memF : X₀ ∈ F :=
        generatorsOfSize_subset_le p (by omega) v (mem_maximalByGeneratedSet.mp hX₀max3).1
      have hX₀card3 : X₀.card = 3 :=
        (mem_generatorsOfSize.mp (mem_maximalByGeneratedSet.mp hX₀max3).1).1
      have hX₀min : IsMinimalGeneratorFor p v X₀ :=
        (mem_generatorsOfSize.mp (mem_maximalByGeneratedSet.mp hX₀max3).1).2
      have hM_ne_X₀ : generatedSet p M ≠ generatedSet p X₀ := by
        intro heq
        have hXM : M = X₀ := eq_of_generatedSet_eq_of_minimal hp hMmin hX₀min heq
        rw [hXM, hX₀card3] at hMcard
        omega
      have hMaxF_type1 : ∀ X ∈ MaxF,
          X ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v) ∧
            generatedSet p M ⊆ generatedSet p X := by
        intro X hX
        obtain ⟨hXF, hXmaxF⟩ := mem_maximalByGeneratedSet.mp hX
        obtain ⟨hXle, hXmin⟩ := mem_generatorsOfSizeLe.mp hXF
        have hXnotM : ¬ generatedSet p X ⊆ generatedSet p M := by
          intro hXM
          have hX₀X : generatedSet p X₀ ⊆ generatedSet p X :=
            hXmaxF X₀ hX₀_memF (hXM.trans hMX₀)
          exact hM_ne_X₀ (Finset.Subset.antisymm hMX₀ (hX₀X.trans hXM))
        have hXpos := card_pos_of_isMinimalGeneratorFor hXmin
        have hX3card : X.card = 3 := by
          have hcases : X.card = 1 ∨ X.card = 2 ∨ X.card = 3 := by omega
          rcases hcases with h1 | h2 | h3
          · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
            have hev : e = v := hS1 e hXmin.mem
            subst hev
            exact absurd
              (generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr hMmin.mem)) hXnotM
          · exact absurd (hMmax X (mem_generatorsOfSize.mpr ⟨h2, hXmin⟩)) hXnotM
          · exact h3
        have hXmax3 : X ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v) :=
          mem_maximalByGeneratedSet.mpr ⟨mem_generatorsOfSize.mpr ⟨hX3card, hXmin⟩,
            fun Y hY3 hXY => hXmaxF Y (generatorsOfSize_subset_le p (by omega) v hY3) hXY⟩
        exact ⟨hXmax3,
          (dichotomy_maximal_three_vs_max_two hp hS1 hM hMmax hXmax3).resolve_left hXnotM⟩
      by_contra hgt
      obtain ⟨X₁, X₂, X₃, hX₁, hX₂, hX₃, h12, h13, h23⟩ :=
        Finset.two_lt_card_iff.mp (by omega : 2 < MaxF.card)
      obtain ⟨hX₁max3, hMX₁⟩ := hMaxF_type1 X₁ hX₁
      obtain ⟨hX₂max3, hMX₂⟩ := hMaxF_type1 X₂ hX₂
      obtain ⟨hX₃max3, hMX₃⟩ := hMaxF_type1 X₃ hX₃
      have hM12 : M ⊆ X₁ ∪ X₂ :=
        (typeOne_pair_structure hp hS1 hM hMmax hX₁max3 hX₂max3 hMX₁ hMX₂ h12).2
      have hM13 : M ⊆ X₁ ∪ X₃ :=
        (typeOne_pair_structure hp hS1 hM hMmax hX₁max3 hX₃max3 hMX₁ hMX₃ h13).2
      have hM23 : M ⊆ X₂ ∪ X₃ :=
        (typeOne_pair_structure hp hS1 hM hMmax hX₂max3 hX₃max3 hMX₂ hMX₃ h23).2
      have hle1 : (X₁ ∩ M).card ≤ 1 :=
        (inter_generatedSet_subset_of_subset hp (mem_maximalByGeneratedSet.mp hX₁max3).1 hM hMX₁).2
      have hle2 : (X₂ ∩ M).card ≤ 1 :=
        (inter_generatedSet_subset_of_subset hp (mem_maximalByGeneratedSet.mp hX₂max3).1 hM hMX₂).2
      have hle3 : (X₃ ∩ M).card ≤ 1 :=
        (inter_generatedSet_subset_of_subset hp (mem_maximalByGeneratedSet.mp hX₃max3).1 hM hMX₃).2
      obtain ⟨m₁, m₂, hm12, hM_eq⟩ := Finset.card_eq_two.mp hMcard
      have hm1_in : m₁ ∈ M := hM_eq ▸ Finset.mem_insert_self m₁ {m₂}
      have hm2_in : m₂ ∈ M := hM_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂)
      have hnotboth : ∀ X : Finset (Wire n g), (X ∩ M).card ≤ 1 → ¬ (m₁ ∈ X ∧ m₂ ∈ X) := by
        rintro X hle ⟨h1, h2⟩
        have hsub : ({m₁, m₂} : Finset (Wire n g)) ⊆ X ∩ M := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw2
          · exact Finset.mem_inter.mpr ⟨h1, hm1_in⟩
          · rw [Finset.mem_singleton.mp hw2]
            exact Finset.mem_inter.mpr ⟨h2, hm2_in⟩
        have h2le : 2 ≤ (X ∩ M).card := by
          rw [← Finset.card_pair hm12]
          exact Finset.card_le_card hsub
        omega
      have hnb1 := hnotboth X₁ hle1
      have hnb2 := hnotboth X₂ hle2
      have hnb3 := hnotboth X₃ hle3
      have h12_1 : m₁ ∈ X₁ ∨ m₁ ∈ X₂ := Finset.mem_union.mp (hM12 hm1_in)
      have h12_2 : m₂ ∈ X₁ ∨ m₂ ∈ X₂ := Finset.mem_union.mp (hM12 hm2_in)
      have h13_1 : m₁ ∈ X₁ ∨ m₁ ∈ X₃ := Finset.mem_union.mp (hM13 hm1_in)
      have h13_2 : m₂ ∈ X₁ ∨ m₂ ∈ X₃ := Finset.mem_union.mp (hM13 hm2_in)
      have h23_1 : m₁ ∈ X₂ ∨ m₁ ∈ X₃ := Finset.mem_union.mp (hM23 hm1_in)
      have h23_2 : m₂ ∈ X₂ ∨ m₂ ∈ X₃ := Finset.mem_union.mp (hM23 hm2_in)
      rcases h12_1 with hm1_1 | hm1_2
      · have hm2_n1 : m₂ ∉ X₁ := fun h => hnb1 ⟨hm1_1, h⟩
        have hm2_2 : m₂ ∈ X₂ := h12_2.resolve_left hm2_n1
        have hm2_3 : m₂ ∈ X₃ := h13_2.resolve_left hm2_n1
        rcases h23_1 with hm1_2 | hm1_3
        · exact hnb2 ⟨hm1_2, hm2_2⟩
        · exact hnb3 ⟨hm1_3, hm2_3⟩
      · have hm2_n2 : m₂ ∉ X₂ := fun h => hnb2 ⟨hm1_2, h⟩
        have hm2_1 : m₂ ∈ X₁ := h12_2.resolve_right hm2_n2
        have hm2_3 : m₂ ∈ X₃ := h23_2.resolve_left hm2_n2
        rcases h13_1 with hm1_1 | hm1_3
        · exact hnb1 ⟨hm1_1, hm2_1⟩
        · exact hnb3 ⟨hm1_3, hm2_3⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS2
    have hno2 : ∀ W : Finset (Wire n g), W.card = 2 → ¬ IsMinimalGeneratorFor p v W := by
      intro W hW2 hWmin
      have hmem : W ∈ generatorsOfSize p 2 v := mem_generatorsOfSize.mpr ⟨hW2, hWmin⟩
      rw [hS2] at hmem
      exact Finset.notMem_empty W hmem
    have huniq : ∀ X ∈ MaxF, ∀ Y ∈ MaxF, X = Y := by
      intro X hX Y hY
      by_contra hne
      obtain ⟨hXF, hXmax⟩ := mem_maximalByGeneratedSet.mp hX
      obtain ⟨hYF, hYmax⟩ := mem_maximalByGeneratedSet.mp hY
      obtain ⟨hXle, hXmin⟩ := mem_generatorsOfSizeLe.mp hXF
      obtain ⟨hYle, hYmin⟩ := mem_generatorsOfSizeLe.mp hYF
      have hX3 : X.card = 3 := by
        have hpos := card_pos_of_isMinimalGeneratorFor hXmin
        have hcases : X.card = 1 ∨ X.card = 2 ∨ X.card = 3 := by omega
        rcases hcases with h1 | h2 | h3
        · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
          have hev : e = v := hS1 e hXmin.mem
          subst hev
          have hsub : generatedSet p {e} ⊆ generatedSet p Y :=
            generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr hYmin.mem)
          exact absurd (eq_of_generatedSet_eq_of_minimal hp hXmin hYmin
            (Finset.Subset.antisymm hsub (hXmax Y hYF hsub))) hne
        · exact absurd hXmin (hno2 X h2)
        · exact h3
      have hY3 : Y.card = 3 := by
        have hpos := card_pos_of_isMinimalGeneratorFor hYmin
        have hcases : Y.card = 1 ∨ Y.card = 2 ∨ Y.card = 3 := by omega
        rcases hcases with h1 | h2 | h3
        · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
          have hev : e = v := hS1 e hYmin.mem
          subst hev
          have hsub : generatedSet p {e} ⊆ generatedSet p X :=
            generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr hXmin.mem)
          exact absurd (eq_of_generatedSet_eq_of_minimal hp hXmin hYmin
            (Finset.Subset.antisymm (hYmax X hXF hsub) hsub)) hne
        · exact absurd hYmin (hno2 Y h2)
        · exact h3
      set A := generatedSet p X
      set B := generatedSet p Y
      set D := frontier p (A ∩ B)
      set E := frontier p (generatedSet p (A ∪ B))
      have hcl_inter := (isGenClosed_generatedSet p X).inter (isGenClosed_generatedSet p Y)
      have hcl_join := isGenClosed_generatedSet p (A ∪ B)
      have hvD : v ∈ generatedSet p D := by
        rw [generatedSet_frontier hp hcl_inter]
        exact Finset.mem_inter.mpr ⟨hXmin.mem, hYmin.mem⟩
      have hvE : v ∈ generatedSet p E := by
        rw [generatedSet_frontier hp hcl_join]
        exact subset_generatedSet p _ (Finset.mem_union_left _ hXmin.mem)
      have hvnDE := notMem_frontier_inter_and_join hp hXmin.mem hYmin.mem
        (notMem_of_isMinimalGeneratorFor hXmin (by omega))
        (notMem_of_isMinimalGeneratorFor hYmin (by omega))
      have hDge2 : 2 ≤ D.card := two_le_card_of_no_strict_one_dom hS1 hvD hvnDE.1
      have hEge2 : 2 ≤ E.card := two_le_card_of_no_strict_one_dom hS1 hvE hvnDE.2
      have hDne2 : D.card ≠ 2 := fun hD2 => hno2 D hD2 ⟨hvD, fun W hW hvW => by
        have := two_le_card_of_no_strict_one_dom hS1 hvW (fun hvW' => hvnDE.1 (hW.subset hvW'))
        have := Finset.card_lt_card hW; omega⟩
      have hEne2 : E.card ≠ 2 := fun hE2 => hno2 E hE2 ⟨hvE, fun W hW hvW => by
        have := two_le_card_of_no_strict_one_dom hS1 hvW (fun hvW' => hvnDE.2 (hW.subset hvW'))
        have := Finset.card_lt_card hW; omega⟩
      have hsubm : D.card + E.card ≤ 6 := by
        have h := frontier_inter_card_add_frontier_join_card_le hp A B
        rw [frontier_generatedSet_of_minimal hp hXmin, frontier_generatedSet_of_minimal hp hYmin,
          hX3, hY3] at h
        exact h
      have hE3 : E.card = 3 := by omega
      have hXmax3 : X ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v) :=
        mem_maximalByGeneratedSet.mpr ⟨mem_generatorsOfSize.mpr ⟨hX3, hXmin⟩,
          fun Z hZ3 hXZ => hXmax Z (generatorsOfSize_subset_le p (by omega) v hZ3) hXZ⟩
      have hYmax3 : Y ∈ maximalByGeneratedSet p (generatorsOfSize p 3 v) :=
        mem_maximalByGeneratedSet.mpr ⟨mem_generatorsOfSize.mpr ⟨hY3, hYmin⟩,
          fun Z hZ3 hYZ => hYmax Z (generatorsOfSize_subset_le p (by omega) v hZ3) hYZ⟩
      exact frontier_join_card_ne_three_of_maximal hp hS1 hXmax3 hYmax3 hne hE3
    exact (Finset.card_le_one.mpr huniq).trans (by omega)

/-- **Cardinality bound on maximal `≤ 3`-generators**: For every wire `v` in a positive-arity
program (even of arbitrary fan-in), `S_{\le 3}(v)` has at most `2` maximal elements under
`g`-inclusion. -/
theorem card_maximal_generatorsOfSizeLe_three_le_two {p : Program σ n g}
    (hp : HasPositiveArity p) (v : Wire n g) :
    (maximalByGeneratedSet p (generatorsOfSizeLe p 3 v)).card ≤ 2 := by
  induction v using p.wellFounded_dag.transGen.induction with
  | h v ih =>
    obtain ⟨d, hvd, hdmax⟩ := exists_maximal_generator_one hp v
    by_cases hdv : d = v
    · subst hdv
      refine card_maximal_le_three_of_no_strict_one_dom hp fun e hve => ?_
      have hsub : generatedSet p {e} ⊆ generatedSet p {d} := hdmax e hve
      have hrev : generatedSet p {d} ⊆ generatedSet p {e} :=
        generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr hve)
      have heq : ({e} : Finset (Wire n g)) = {d} :=
        eq_of_generatedSet_eq_of_minimal hp (isMinimalGeneratorFor_singleton_iff.mpr hve)
          (isMinimalGeneratorFor_singleton p d) (Finset.Subset.antisymm hsub hrev)
      exact Finset.singleton_injective heq
    · have htr : Relation.TransGen p.dag.Adj d v :=
        transGen_of_mem_generatedSet_singleton_ne hp hvd hdv
      have hsub : maximalByGeneratedSet p (generatorsOfSizeLe p 3 v) ⊆
          maximalByGeneratedSet p (generatorsOfSizeLe p 3 d) := by
        intro X hX
        obtain ⟨hXv, hXmaxv⟩ := mem_maximalByGeneratedSet.mp hX
        obtain ⟨hXle, hXminv⟩ := mem_generatorsOfSizeLe.mp hXv
        have hd_mem_Fv : {d} ∈ generatorsOfSizeLe p 3 v :=
          mem_generatorsOfSizeLe.mpr ⟨by simp, isMinimalGeneratorFor_singleton_iff.mpr hvd⟩
        have hXmind : IsMinimalGeneratorFor p d X := by
          rcases dichotomy_of_mem_generatedSet_singleton hp hvd hXminv with ⟨_, hmind⟩ | hsubd
          · exact hmind
          · have hrev : generatedSet p {d} ⊆ generatedSet p X := hXmaxv {d} hd_mem_Fv hsubd
            have heq : X = {d} := eq_of_generatedSet_eq_of_minimal hp hXminv
              (isMinimalGeneratorFor_singleton_iff.mpr hvd) (Finset.Subset.antisymm hsubd hrev)
            subst heq
            exact isMinimalGeneratorFor_singleton p d
        refine mem_maximalByGeneratedSet.mpr ⟨mem_generatorsOfSizeLe.mpr ⟨hXle, hXmind⟩,
          fun Y hYd hXY => ?_⟩
        obtain ⟨hYle, hYmind⟩ := mem_generatorsOfSizeLe.mp hYd
        exact hXmaxv Y (mem_generatorsOfSizeLe.mpr
          ⟨hYle, hYmind.of_mem_generatedSet_singleton hp hvd⟩) hXY
      exact (Finset.card_le_card hsub).trans (ih d htr)

/-- **Sharp Repair of Theorem 2 (`thm:3-principal`, `main.tex:641-643`)**: For every wire `v` in a
positive-arity program, there exist `X, Y ∈ S_{\le 3}(v)` such that for every `Z ∈ S_{\le 3}(v)`,
`g(Z) ⊆ g(X) ∨ g(Z) ⊆ g(Y)`. -/
theorem exists_two_maximal_generators_le_three {p : Program σ n g} (hp : HasPositiveArity p)
    (v : Wire n g) :
    ∃ X ∈ generatorsOfSizeLe p 3 v, ∃ Y ∈ generatorsOfSizeLe p 3 v,
      ∀ Z ∈ generatorsOfSizeLe p 3 v,
        generatedSet p Z ⊆ generatedSet p X ∨ generatedSet p Z ⊆ generatedSet p Y := by
  set MaxF := maximalByGeneratedSet p (generatorsOfSizeLe p 3 v)
  have hle2 : MaxF.card ≤ 2 := card_maximal_generatorsOfSizeLe_three_le_two hp v
  have hv_mem : {v} ∈ generatorsOfSizeLe p 3 v :=
    mem_generatorsOfSizeLe.mpr ⟨by simp, isMinimalGeneratorFor_singleton p v⟩
  obtain ⟨M₀, hM₀, -⟩ := exists_maximalByGeneratedSet_dominating p hv_mem
  have hpos : 1 ≤ MaxF.card := Finset.card_pos.mpr ⟨M₀, hM₀⟩
  have hcases : MaxF.card = 1 ∨ MaxF.card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨X, hX_eq⟩ := Finset.card_eq_one.mp h1
    have hX_mem : X ∈ MaxF := hX_eq ▸ Finset.mem_singleton_self X
    refine ⟨X, (mem_maximalByGeneratedSet.mp hX_mem).1, X, (mem_maximalByGeneratedSet.mp hX_mem).1,
      fun Z hZ => ?_⟩
    obtain ⟨M, hM, hZM⟩ := exists_maximalByGeneratedSet_dominating p hZ
    change M ∈ MaxF at hM
    rw [hX_eq, Finset.mem_singleton] at hM
    exact Or.inl (hM ▸ hZM)
  · obtain ⟨X, Y, -, hXY_eq⟩ := Finset.card_eq_two.mp h2
    have hX_mem : X ∈ MaxF := hXY_eq ▸ Finset.mem_insert_self X {Y}
    have hY_mem : Y ∈ MaxF := hXY_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Y)
    refine ⟨X, (mem_maximalByGeneratedSet.mp hX_mem).1, Y, (mem_maximalByGeneratedSet.mp hY_mem).1,
      fun Z hZ => ?_⟩
    obtain ⟨M, hM, hZM⟩ := exists_maximalByGeneratedSet_dominating p hZ
    change M ∈ MaxF at hM
    rw [hXY_eq] at hM
    rcases Finset.mem_insert.mp hM with rfl | hMY
    · exact Or.inl hZM
    · rw [Finset.mem_singleton.mp hMY] at hZM; exact Or.inr hZM

/-- Structural characterization of any two distinct maximal elements of `S_{\le 3}(v)`: both must
have size `3`, and at the topologically highest `1`-dominator `d` of `v` there exists `M = {m₁, m₂}`
maximizing `S_2(d)` such that `g(X) ∩ g(Y) = g(M)`, `X ∩ g(M) = {m₁}`, `Y ∩ g(M) = {m₂}`, and
neither `m₁` nor `m₂` admits a strict `1`-dominator. -/
theorem maximal_le_three_pair_structure {p : Program σ n g} (hp : HasPositiveArity p)
    {v : Wire n g} {X Y : Finset (Wire n g)}
    (hX : X ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 v))
    (hY : Y ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 v))
    (hne : X ≠ Y) :
    X.card = 3 ∧ Y.card = 3 ∧
      ∃ (d m₁ m₂ : Wire n g),
        v ∈ generatedSet p {d} ∧
        (∀ e, d ∈ generatedSet p {e} → e = d) ∧
        m₁ ≠ m₂ ∧
        IsMinimalGeneratorFor p d X ∧ IsMinimalGeneratorFor p d Y ∧
        IsMinimalGeneratorFor p d {m₁, m₂} ∧
        (∀ M' ∈ generatorsOfSize p 2 d, generatedSet p M' ⊆ generatedSet p {m₁, m₂}) ∧
        generatedSet p X ∩ generatedSet p Y = generatedSet p {m₁, m₂} ∧
        m₁ ∈ X ∧ m₁ ∉ Y ∧ m₂ ∈ Y ∧ m₂ ∉ X ∧
        X ∩ generatedSet p {m₁, m₂} = {m₁} ∧
        Y ∩ generatedSet p {m₁, m₂} = {m₂} ∧
        (∀ e, m₁ ∈ generatedSet p {e} → e = m₁) ∧
        (∀ e, m₂ ∈ generatedSet p {e} → e = m₂) := by
  obtain ⟨d, hvd, hdmax⟩ := exists_maximal_generator_one hp v
  have hS1d : ∀ e, d ∈ generatedSet p {e} → e = d := by
    intro e hde
    have hve : v ∈ generatedSet p {e} :=
      generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr hde) hvd
    have heq : ({e} : Finset (Wire n g)) = {d} :=
      eq_of_generatedSet_eq_of_minimal hp (isMinimalGeneratorFor_singleton_iff.mpr hve)
        (isMinimalGeneratorFor_singleton_iff.mpr hvd)
        (Finset.Subset.antisymm (hdmax e hve)
          (generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr hde)))
    exact Finset.singleton_injective heq
  have hlift : ∀ W ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 v),
      W ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 d) := by
    intro W hW
    obtain ⟨hWF, hWmax⟩ := mem_maximalByGeneratedSet.mp hW
    obtain ⟨hWle, hWmin⟩ := mem_generatorsOfSizeLe.mp hWF
    have hd_F : {d} ∈ generatorsOfSizeLe p 3 v :=
      mem_generatorsOfSizeLe.mpr ⟨by simp, isMinimalGeneratorFor_singleton_iff.mpr hvd⟩
    have hWmind : IsMinimalGeneratorFor p d W := by
      rcases dichotomy_of_mem_generatedSet_singleton hp hvd hWmin with ⟨_, hmd⟩ | hsubd
      · exact hmd
      · have hrev := hWmax {d} hd_F hsubd
        have heq : W = {d} := eq_of_generatedSet_eq_of_minimal hp hWmin
          (isMinimalGeneratorFor_singleton_iff.mpr hvd) (Finset.Subset.antisymm hsubd hrev)
        subst heq
        exact isMinimalGeneratorFor_singleton p d
    exact mem_maximalByGeneratedSet.mpr ⟨mem_generatorsOfSizeLe.mpr ⟨hWle, hWmind⟩,
      fun Q hQd hWQ => hWmax Q (mem_generatorsOfSizeLe.mpr
        ⟨(mem_generatorsOfSizeLe.mp hQd).1,
         (mem_generatorsOfSizeLe.mp hQd).2.of_mem_generatedSet_singleton hp hvd⟩) hWQ⟩
  have hXd := hlift X hX
  have hYd := hlift Y hY
  obtain ⟨hXdF, hXdmax⟩ := mem_maximalByGeneratedSet.mp hXd
  obtain ⟨hYdF, hYdmax⟩ := mem_maximalByGeneratedSet.mp hYd
  obtain ⟨hXle, hXmind⟩ := mem_generatorsOfSizeLe.mp hXdF
  obtain ⟨hYle, hYmind⟩ := mem_generatorsOfSizeLe.mp hYdF
  have hnot1 : ∀ W ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 d),
      ∀ U ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 d), W ≠ U → W.card ≠ 1 := by
    intro W hW U hU hWU hW1
    obtain ⟨hWF, hWmax⟩ := mem_maximalByGeneratedSet.mp hW
    obtain ⟨_, hWmin⟩ := mem_generatorsOfSizeLe.mp hWF
    obtain ⟨hUF, _⟩ := mem_maximalByGeneratedSet.mp hU
    obtain ⟨_, hUmin⟩ := mem_generatorsOfSizeLe.mp hUF
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hW1
    have hed : e = d := hS1d e hWmin.mem
    subst hed
    have hsub := generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr hUmin.mem)
    exact hWU (eq_of_generatedSet_eq_of_minimal hp hWmin hUmin
      (Finset.Subset.antisymm hsub (hWmax U hUF hsub)))
  have hS2d : (generatorsOfSize p 2 d).Nonempty := by
    by_contra hS2e
    rw [Finset.not_nonempty_iff_eq_empty] at hS2e
    have hno2 : ∀ W : Finset (Wire n g), W.card = 2 → ¬ IsMinimalGeneratorFor p d W := by
      intro W hW2 hWmin
      have hmem : W ∈ generatorsOfSize p 2 d := mem_generatorsOfSize.mpr ⟨hW2, hWmin⟩
      rw [hS2e] at hmem
      exact Finset.notMem_empty W hmem
    have hX3 : X.card = 3 := by
      have hpos := card_pos_of_isMinimalGeneratorFor hXmind
      have h1 := hnot1 X hXd Y hYd hne
      have h2 : X.card ≠ 2 := fun h => hno2 X h hXmind
      omega
    have hY3 : Y.card = 3 := by
      have hpos := card_pos_of_isMinimalGeneratorFor hYmind
      have h1 := hnot1 Y hYd X hXd hne.symm
      have h2 : Y.card ≠ 2 := fun h => hno2 Y h hYmind
      omega
    set A := generatedSet p X
    set B := generatedSet p Y
    set D := frontier p (A ∩ B)
    set E := frontier p (generatedSet p (A ∪ B))
    have hcl_inter := (isGenClosed_generatedSet p X).inter (isGenClosed_generatedSet p Y)
    have hcl_join := isGenClosed_generatedSet p (A ∪ B)
    have hvD : d ∈ generatedSet p D := by
      rw [generatedSet_frontier hp hcl_inter]; exact Finset.mem_inter.mpr ⟨hXmind.mem, hYmind.mem⟩
    have hvE : d ∈ generatedSet p E := by
      rw [generatedSet_frontier hp hcl_join]
      exact subset_generatedSet p _ (Finset.mem_union_left _ hXmind.mem)
    have hvnDE := notMem_frontier_inter_and_join hp hXmind.mem hYmind.mem
      (notMem_of_isMinimalGeneratorFor hXmind (by omega))
      (notMem_of_isMinimalGeneratorFor hYmind (by omega))
    have hDge2 := two_le_card_of_no_strict_one_dom hS1d hvD hvnDE.1
    have hEge2 := two_le_card_of_no_strict_one_dom hS1d hvE hvnDE.2
    have hDne2 : D.card ≠ 2 := fun hD2 => hno2 D hD2 ⟨hvD, fun W hW hvW => by
      have := two_le_card_of_no_strict_one_dom hS1d hvW (fun hvW' => hvnDE.1 (hW.subset hvW'))
      have := Finset.card_lt_card hW; omega⟩
    have hEne2 : E.card ≠ 2 := fun hE2 => hno2 E hE2 ⟨hvE, fun W hW hvW => by
      have := two_le_card_of_no_strict_one_dom hS1d hvW (fun hvW' => hvnDE.2 (hW.subset hvW'))
      have := Finset.card_lt_card hW; omega⟩
    have hsubm : D.card + E.card ≤ 6 := by
      have h := frontier_inter_card_add_frontier_join_card_le hp A B
      rw [frontier_generatedSet_of_minimal hp hXmind, frontier_generatedSet_of_minimal hp hYmind,
        hX3, hY3] at h
      exact h
    have hE3 : E.card = 3 := by omega
    have hXmax3 : X ∈ maximalByGeneratedSet p (generatorsOfSize p 3 d) :=
      mem_maximalByGeneratedSet.mpr ⟨mem_generatorsOfSize.mpr ⟨hX3, hXmind⟩,
        fun Z hZ3 hXZ => hXdmax Z (generatorsOfSize_subset_le p (by omega) d hZ3) hXZ⟩
    have hYmax3 : Y ∈ maximalByGeneratedSet p (generatorsOfSize p 3 d) :=
      mem_maximalByGeneratedSet.mpr ⟨mem_generatorsOfSize.mpr ⟨hY3, hYmind⟩,
        fun Z hZ3 hYZ => hYdmax Z (generatorsOfSize_subset_le p (by omega) d hZ3) hYZ⟩
    exact frontier_join_card_ne_three_of_maximal hp hS1d hXmax3 hYmax3 hne hE3
  obtain ⟨M, hM, hMmax⟩ := exists_maximal_generator_two hp hS2d
  obtain ⟨hMcard, hMmin⟩ := mem_generatorsOfSize.mp hM
  have hMF : M ∈ generatorsOfSizeLe p 3 d := generatorsOfSize_subset_le p (by omega) d hM
  have hnot_subM : ∀ W ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 d),
      ∀ U ∈ maximalByGeneratedSet p (generatorsOfSizeLe p 3 d), W ≠ U →
      ¬ generatedSet p W ⊆ generatedSet p M := by
    intro W hW U hU hWU hWM
    obtain ⟨hWF, hWmax⟩ := mem_maximalByGeneratedSet.mp hW
    obtain ⟨_, hWmin⟩ := mem_generatorsOfSizeLe.mp hWF
    obtain ⟨hUF, hUmax⟩ := mem_maximalByGeneratedSet.mp hU
    obtain ⟨hUle, hUmin⟩ := mem_generatorsOfSizeLe.mp hUF
    have hMW : generatedSet p M ⊆ generatedSet p W := hWmax M hMF hWM
    have hWeqM : W = M :=
      eq_of_generatedSet_eq_of_minimal hp hWmin hMmin (Finset.Subset.antisymm hWM hMW)
    subst hWeqM
    have hUpos := card_pos_of_isMinimalGeneratorFor hUmin
    have hU1 := hnot1 U hU W hW hWU.symm
    by_cases hU2 : U.card = 2
    · have hsub := hMmax U (mem_generatorsOfSize.mpr ⟨hU2, hUmin⟩)
      exact hWU.symm (eq_of_generatedSet_eq_of_minimal hp hUmin hWmin
        (Finset.Subset.antisymm hsub (hUmax W hWF hsub)))
    · have hU3 : U.card = 3 := by omega
      have hUmax3 : U ∈ maximalByGeneratedSet p (generatorsOfSize p 3 d) :=
        mem_maximalByGeneratedSet.mpr ⟨mem_generatorsOfSize.mpr ⟨hU3, hUmin⟩,
          fun Q hQ3 hUQ => hUmax Q (generatorsOfSize_subset_le p (by omega) d hQ3) hUQ⟩
      rcases dichotomy_maximal_three_vs_max_two hp hS1d hM hMmax hUmax3 with hle | hge
      · exact hWU.symm (eq_of_generatedSet_eq_of_minimal hp hUmin hWmin
          (Finset.Subset.antisymm hle (hUmax W hWF hle)))
      · exact hWU (eq_of_generatedSet_eq_of_minimal hp hWmin hUmin
          (Finset.Subset.antisymm hge (hWmax U hUF hge)))
  have hXnotM := hnot_subM X hXd Y hYd hne
  have hYnotM := hnot_subM Y hYd X hXd hne.symm
  have hX3 : X.card = 3 := by
    have hpos := card_pos_of_isMinimalGeneratorFor hXmind
    have h1 := hnot1 X hXd Y hYd hne
    have h2 : X.card ≠ 2 := fun h => hXnotM (hMmax X (mem_generatorsOfSize.mpr ⟨h, hXmind⟩))
    omega
  have hY3 : Y.card = 3 := by
    have hpos := card_pos_of_isMinimalGeneratorFor hYmind
    have h1 := hnot1 Y hYd X hXd hne.symm
    have h2 : Y.card ≠ 2 := fun h => hYnotM (hMmax Y (mem_generatorsOfSize.mpr ⟨h, hYmind⟩))
    omega
  have hXmax3 : X ∈ maximalByGeneratedSet p (generatorsOfSize p 3 d) :=
    mem_maximalByGeneratedSet.mpr ⟨mem_generatorsOfSize.mpr ⟨hX3, hXmind⟩,
      fun Q hQ3 hXQ => hXdmax Q (generatorsOfSize_subset_le p (by omega) d hQ3) hXQ⟩
  have hYmax3 : Y ∈ maximalByGeneratedSet p (generatorsOfSize p 3 d) :=
    mem_maximalByGeneratedSet.mpr ⟨mem_generatorsOfSize.mpr ⟨hY3, hYmind⟩,
      fun Q hQ3 hYQ => hYdmax Q (generatorsOfSize_subset_le p (by omega) d hQ3) hYQ⟩
  have hMX : generatedSet p M ⊆ generatedSet p X :=
    (dichotomy_maximal_three_vs_max_two hp hS1d hM hMmax hXmax3).resolve_left hXnotM
  have hMY : generatedSet p M ⊆ generatedSet p Y :=
    (dichotomy_maximal_three_vs_max_two hp hS1d hM hMmax hYmax3).resolve_left hYnotM
  obtain ⟨hinter_eq, hMsubXY⟩ := typeOne_pair_structure hp hS1d hM hMmax hXmax3 hYmax3 hMX hMY hne
  obtain ⟨hXinter_sub, hXinter_le⟩ :=
    inter_generatedSet_subset_of_subset hp (mem_maximalByGeneratedSet.mp hXmax3).1 hM hMX
  obtain ⟨hYinter_sub, hYinter_le⟩ :=
    inter_generatedSet_subset_of_subset hp (mem_maximalByGeneratedSet.mp hYmax3).1 hM hMY
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hMcard
  have ha_in : a ∈ ({a, b} : Finset (Wire n g)) := Finset.mem_insert_self a {b}
  have hb_in : b ∈ ({a, b} : Finset (Wire n g)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hnotboth : ∀ W : Finset (Wire n g), (W ∩ {a, b}).card ≤ 1 → ¬ (a ∈ W ∧ b ∈ W) := by
    rintro W hle ⟨haW, hbW⟩
    have hsub : ({a, b} : Finset (Wire n g)) ⊆ W ∩ {a, b} := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwb
      · exact Finset.mem_inter.mpr ⟨haW, ha_in⟩
      · rw [Finset.mem_singleton.mp hwb]; exact Finset.mem_inter.mpr ⟨hbW, hb_in⟩
    have h2 : 2 ≤ (W ∩ {a, b}).card := by
      rw [← Finset.card_pair hab]; exact Finset.card_le_card hsub
    omega
  have hnbX := hnotboth X hXinter_le
  have hnbY := hnotboth Y hYinter_le
  have haXY : a ∈ X ∨ a ∈ Y := Finset.mem_union.mp (hMsubXY ha_in)
  have hbXY : b ∈ X ∨ b ∈ Y := Finset.mem_union.mp (hMsubXY hb_in)
  have hno_strict_dom_M : ∀ m₁ m₂ : Wire n g, m₁ ≠ m₂ → ({m₁, m₂} : Finset (Wire n g)) = {a, b} →
      ∀ e, m₁ ∈ generatedSet p {e} → e = m₁ := by
    intro m₁ m₂ hm12 hMeq e hm1e
    by_contra hem1
    have hd_e_m2 : d ∈ generatedSet p {e, m₂} := by
      refine generatedSet_subset_of_subset p ?_ (hMeq ▸ hMmin.mem)
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw2
      · exact generatedSet_mono p
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self e {m₂})) hm1e
      · rw [Finset.mem_singleton.mp hw2]
        exact subset_generatedSet p _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂))
    have htr : Relation.TransGen p.dag.Adj e m₁ :=
      transGen_of_mem_generatedSet_singleton_ne hp hm1e hem1
    have hem2 : e ≠ m₂ := by
      intro heq
      subst heq
      have hdm2 : d ∈ generatedSet p {e} := by
        simpa [Finset.pair_eq_singleton] using hd_e_m2
      have hss : ({e} : Finset (Wire n g)) ⊂ {m₁, e} :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self e)),
           fun h => hm12 (Finset.mem_singleton.mp (h ▸ Finset.mem_insert_self m₁ {e}))⟩
      exact hMmin.minimal {e} (hMeq ▸ hss) hdm2
    have hcard_em2 : ({e, m₂} : Finset (Wire n g)).card = 2 := Finset.card_pair hem2
    have hmin_em2 : IsMinimalGeneratorFor p d {e, m₂} := by
      refine ⟨hd_e_m2, fun W hW hdW => ?_⟩
      have hWlt : W.card < 2 := hcard_em2 ▸ Finset.card_lt_card hW
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hWlt) with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, generatedSet_empty] at hdW
        exact Finset.notMem_empty d hdW
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
        have hud : u = d := hS1d u hdW
        subst hud
        have hd_in_em2 : u ∈ ({e, m₂} : Finset (Wire n g)) :=
          hW.subset (Finset.mem_singleton_self u)
        rcases Finset.mem_insert.mp hd_in_em2 with rfl | hdm2
        · have hm1d : Relation.TransGen p.dag.Adj m₁ u :=
            transGen_of_mem_minimalGenerator hp hMmin (by rw [Finset.card_pair hab])
              (hMeq ▸ Finset.mem_insert_self m₁ {m₂})
          exact AscendingPath.not_transGen_self p u (htr.trans hm1d)
        · rw [Finset.mem_singleton] at hdm2
          have hm2not : u ∉ ({a, b} : Finset (Wire n g)) :=
            notMem_of_isMinimalGeneratorFor hMmin (by rw [Finset.card_pair hab])
          exact hm2not (by
            rw [← hMeq, hdm2]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂))
    have hsubM : generatedSet p {e, m₂} ⊆ generatedSet p {a, b} :=
      hMmax {e, m₂} (mem_generatorsOfSize.mpr ⟨hcard_em2, hmin_em2⟩)
    have heM : e ∈ generatedSet p {m₁, m₂} :=
      hMeq ▸ hsubM (subset_generatedSet p _ (Finset.mem_insert_self e {m₂}))
    have he_m2 : e ∈ generatedSet p {m₂} := by
      refine (mem_generatedSet_iff_forall_ascendingPath hp {m₂} e).mpr fun i π => ?_
      obtain ⟨z, hz, hzπ⟩ :=
        (mem_generatedSet_iff_forall_ascendingPath hp {m₁, m₂} e).mp heM i π
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exfalso
        cases Relation.reflTransGen_iff_eq_or_transGen.mp (π.reflTransGen_of_mem hzπ).1 with
        | inl heq => exact hem1 heq
        | inr htr2 => exact AscendingPath.not_transGen_self p e (htr.trans htr2)
      · exact ⟨z, hz2, hzπ⟩
    have hm1_m2 : m₁ ∈ generatedSet p {m₂} :=
      generatedSet_subset_of_subset p (Finset.singleton_subset_iff.mpr he_m2) hm1e
    have hdm2 : d ∈ generatedSet p {m₂} := by
      refine generatedSet_subset_of_subset p ?_ (hMeq ▸ hMmin.mem)
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw2
      · exact hm1_m2
      · rw [Finset.mem_singleton.mp hw2]
        exact subset_generatedSet p _ (Finset.mem_singleton_self m₂)
    have hss : ({m₂} : Finset (Wire n g)) ⊂ {m₁, m₂} :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self m₂)),
         fun h => hm12 (Finset.mem_singleton.mp (h ▸ Finset.mem_insert_self m₁ {m₂}))⟩
    exact hMmin.minimal {m₂} (hMeq ▸ hss) hdm2
  have horient : (a ∈ X ∧ a ∉ Y ∧ b ∈ Y ∧ b ∉ X) ∨ (b ∈ X ∧ b ∉ Y ∧ a ∈ Y ∧ a ∉ X) := by
    tauto
  rcases horient with ⟨haX, haY, hbY, hbX⟩ | ⟨hbX, hbY, haY, haX⟩
  · refine ⟨hX3, hY3, d, a, b, hvd, hS1d, hab, hXmind, hYmind, hMmin, hMmax, hinter_eq,
      haX, haY, hbY, hbX, ?_, ?_,
      hno_strict_dom_M a b hab rfl, hno_strict_dom_M b a hab.symm (Finset.pair_comm b a)⟩
    · ext w
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · intro hw
        rcases Finset.mem_insert.mp (hXinter_sub (Finset.mem_inter.mpr hw)) with rfl | hwb
        · rfl
        · exact absurd (Finset.mem_singleton.mp hwb ▸ hw.1) hbX
      · rintro rfl
        exact ⟨haX, subset_generatedSet p _ ha_in⟩
    · ext w
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · intro hw
        rcases Finset.mem_insert.mp (hYinter_sub (Finset.mem_inter.mpr hw)) with rfl | hwb
        · exact absurd hw.1 haY
        · exact Finset.mem_singleton.mp hwb
      · rintro rfl
        exact ⟨hbY, subset_generatedSet p _ hb_in⟩
  · have hcomm : ({b, a} : Finset (Wire n g)) = {a, b} := Finset.pair_comm b a
    refine ⟨hX3, hY3, d, b, a, hvd, hS1d, hab.symm, hXmind, hYmind, hcomm ▸ hMmin,
      fun M' hM' => hcomm ▸ hMmax M' hM', hcomm ▸ hinter_eq,
      hbX, hbY, haY, haX, ?_, ?_,
      hno_strict_dom_M b a hab.symm hcomm, hno_strict_dom_M a b hab rfl⟩
    · ext w
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · intro hw
        rcases Finset.mem_insert.mp (hXinter_sub (Finset.mem_inter.mpr ⟨hw.1, hcomm ▸ hw.2⟩)) with
          rfl | hwb
        · exact absurd hw.1 haX
        · exact Finset.mem_singleton.mp hwb
      · intro hwb
        rw [hwb]
        exact ⟨hbX, subset_generatedSet p _ (Finset.mem_insert_self b {a})⟩
    · ext w
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · intro hw
        rcases Finset.mem_insert.mp (hYinter_sub (Finset.mem_inter.mpr ⟨hw.1, hcomm ▸ hw.2⟩)) with
          rfl | hwb
        · rfl
        · exact absurd (Finset.mem_singleton.mp hwb ▸ hw.1) hbY
      · intro hwa
        rw [hwa]
        exact ⟨haY,
          subset_generatedSet p _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))⟩

/-- **Exact `S_3(v)` Dichotomy (Sharp Repair of Theorem 2, `thm:3-principal`, `main.tex:641-643`)**:
For every wire `v` with `S_3(v) ≠ ∅`, either a single `≤ 2`-element generator `M ∈ S_{\le 2}(v)`
dominates every `Z ∈ S_3(v)`, or there exist `X, Y ∈ S_3(v)` such that every `Z ∈ S_3(v)`
satisfies `g(Z) ⊆ g(X) ∨ g(Z) ⊆ g(Y)`. -/
theorem exists_le_two_or_two_maximal_generators_three {p : Program σ n g}
    (hp : HasPositiveArity p) {v : Wire n g} (hne : (generatorsOfSize p 3 v).Nonempty) :
    (∃ M ∈ generatorsOfSizeLe p 2 v, ∀ Z ∈ generatorsOfSize p 3 v,
        generatedSet p Z ⊆ generatedSet p M) ∨
      (∃ X ∈ generatorsOfSize p 3 v, ∃ Y ∈ generatorsOfSize p 3 v,
        ∀ Z ∈ generatorsOfSize p 3 v,
          generatedSet p Z ⊆ generatedSet p X ∨ generatedSet p Z ⊆ generatedSet p Y) := by
  set MaxF := maximalByGeneratedSet p (generatorsOfSizeLe p 3 v)
  have hle2 : MaxF.card ≤ 2 := card_maximal_generatorsOfSizeLe_three_le_two hp v
  obtain ⟨Z₀, hZ₀⟩ := hne
  obtain ⟨M₀, hM₀, -⟩ :=
    exists_maximalByGeneratedSet_dominating p
      (generatorsOfSize_subset_le p (show 3 ≤ 3 from le_rfl) v hZ₀)
  have hpos : 1 ≤ MaxF.card := Finset.card_pos.mpr ⟨M₀, hM₀⟩
  have hcases : MaxF.card = 1 ∨ MaxF.card = 2 := by omega
  rcases hcases with h1 | h2
  · obtain ⟨A, hA_eq⟩ := Finset.card_eq_one.mp h1
    have hA_mem : A ∈ MaxF := hA_eq ▸ Finset.mem_singleton_self A
    obtain ⟨hAle, hAmin⟩ := mem_generatorsOfSizeLe.mp (mem_maximalByGeneratedSet.mp hA_mem).1
    by_cases hA3 : A.card = 3
    · right
      refine ⟨A, mem_generatorsOfSize.mpr ⟨hA3, hAmin⟩,
        A, mem_generatorsOfSize.mpr ⟨hA3, hAmin⟩, fun Z hZ => ?_⟩
      obtain ⟨M, hM, hZM⟩ := exists_maximalByGeneratedSet_dominating p
        (generatorsOfSize_subset_le p (show 3 ≤ 3 from le_rfl) v hZ)
      change M ∈ MaxF at hM
      rw [hA_eq, Finset.mem_singleton] at hM
      exact Or.inl (hM ▸ hZM)
    · left
      refine ⟨A, mem_generatorsOfSizeLe.mpr ⟨by omega, hAmin⟩, fun Z hZ => ?_⟩
      obtain ⟨M, hM, hZM⟩ := exists_maximalByGeneratedSet_dominating p
        (generatorsOfSize_subset_le p (show 3 ≤ 3 from le_rfl) v hZ)
      change M ∈ MaxF at hM
      rw [hA_eq, Finset.mem_singleton] at hM
      exact hM ▸ hZM
  · obtain ⟨A, B, hABne, hAB_eq⟩ := Finset.card_eq_two.mp h2
    have hA_mem : A ∈ MaxF := hAB_eq ▸ Finset.mem_insert_self A {B}
    have hB_mem : B ∈ MaxF := hAB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
    obtain ⟨hA3, hB3, -⟩ := maximal_le_three_pair_structure hp hA_mem hB_mem hABne
    right
    refine ⟨A, mem_generatorsOfSize.mpr ⟨hA3,
        (mem_generatorsOfSizeLe.mp (mem_maximalByGeneratedSet.mp hA_mem).1).2⟩,
      B, mem_generatorsOfSize.mpr ⟨hB3,
        (mem_generatorsOfSizeLe.mp (mem_maximalByGeneratedSet.mp hB_mem).1).2⟩,
      fun Z hZ => ?_⟩
    obtain ⟨M, hM, hZM⟩ := exists_maximalByGeneratedSet_dominating p
      (generatorsOfSize_subset_le p (show 3 ≤ 3 from le_rfl) v hZ)
    change M ∈ MaxF at hM
    rw [hAB_eq] at hM
    rcases Finset.mem_insert.mp hM with rfl | hMB
    · exact Or.inl hZM
    · rw [Finset.mem_singleton.mp hMB] at hZM; exact Or.inr hZM

/-- **Linear `2n` Bound Corollary (`main.tex:646`)**: In any positive-arity program with `n` inputs
and `g` internal gates, the total number of maximal `≤ 3`-principal generators across all wires is
at most `2 * (n + g)`. -/
theorem card_all_principal_le_three_le {p : Program σ n g} (hp : HasPositiveArity p) :
    (Finset.univ.biUnion fun v : Wire n g =>
      maximalByGeneratedSet p (generatorsOfSizeLe p 3 v)).card ≤ 2 * (n + g) := by
  calc (Finset.univ.biUnion fun v : Wire n g =>
          maximalByGeneratedSet p (generatorsOfSizeLe p 3 v)).card
      ≤ ∑ v : Wire n g, (maximalByGeneratedSet p (generatorsOfSizeLe p 3 v)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _v : Wire n g, 2 := Finset.sum_le_sum fun v _ =>
        card_maximal_generatorsOfSizeLe_three_le_two hp v
    _ = 2 * (n + g) := by
        simp [Finset.sum_const, Wire.card, Nat.mul_comm]

/-- Across internal gates only, there are at most `2 * g` maximal `≤ 3`-principal generators. -/
theorem card_internal_principal_le_three_le {p : Program σ n g} (hp : HasPositiveArity p) :
    (Finset.univ.biUnion fun j : Fin g =>
      maximalByGeneratedSet p (generatorsOfSizeLe p 3 (.gate j))).card ≤ 2 * g := by
  calc (Finset.univ.biUnion fun j : Fin g =>
          maximalByGeneratedSet p (generatorsOfSizeLe p 3 (.gate j))).card
      ≤ ∑ j : Fin g, (maximalByGeneratedSet p (generatorsOfSizeLe p 3 (.gate j))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin g, 2 := Finset.sum_le_sum fun j _ =>
        card_maximal_generatorsOfSizeLe_three_le_two hp (.gate j)
    _ = 2 * g := by
        simp [Finset.sum_const, Nat.mul_comm]

end TheoremTwo

end Papers.arxiv_2503_19103
