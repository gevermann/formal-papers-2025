module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20240.ChaosTransfer
public import Papers.arxiv_2510_20240.EndographCounterexamples
public import Papers.arxiv_2510_20240.PairAmplification

/-!
# Main Theorems and Counterexamples of *Li-Yorke Chaos on Fuzzy Dynamical Systems*

This module integrates the Section 3.1 pair-amplification and chaos-transfer theorems
(`Papers.arxiv_2510_20240.ChaosTransfer` and `Papers.arxiv_2510_20240.PairAmplification`) with
the three concrete counterexample systems of Subsection 3.2
(`Papers.arxiv_2510_20240.CounterexampleOne` and
`Papers.arxiv_2510_20240.EndographCounterexamples`) of *Li-Yorke chaos on fuzzy dynamical
systems* by Illych Álvarez and Antoni López-Martínez (`arXiv:2510.20240v2`), providing complete,
unified statements for Examples 3.5, 3.6, and 3.7 and a positive answer to Question 1.2:

1. **Positive answer to Question 1.2 and Example 3.5**: on `(ExaOnePoint, exaOneMap)`, every
`LY` or `D3` scrambled set in
   the base system has at most `2` points and every `LY` or `D3` scrambled set in
   `(NonemptyCompacts ExaOnePoint, hyperMap exaOneMap)` is finite (bounded by `3 ^ ℓ`), while
   `zadehSup exaOneMap` is `U-DC1` and `U-MLYC`, and `zadehSkorokhod exaOneMap`,
   `zadehSendograph exaOneMap`, and `zadehEndograph exaOneMap` are `DC1` and `MLYC`.
2. **Example 3.6**: on `(ExaTwoPoint, exaTwoMap)`, the base system and
   its induced systems `hyperMap`, `zadehSup`, `zadehSkorokhod`, and `zadehSendograph` are all
   `U-MLYC`, whereas `zadehEndograph exaTwoMap` admits no mean Li-Yorke pair.
3. **Example 3.7**: on `(ExaThreePoint, exaThreeMap)`, the base system and
   its induced systems `hyperMap`, `zadehSup`, `zadehSkorokhod`, and `zadehSendograph` are all
   `U-DC3`, whereas `zadehEndograph exaThreeMap` is an `Isometry` and admits no `D3` pair.

## Main declarations

- `example_one_fuzzy_chaos`
- `example_one_main`
- `question_liYorke_transfer_positive`
- `example_two_induced_uMLYC`
- `example_two_main`
- `example_three_induced_uDC3`
- `example_three_main`

## Source correspondence

Corresponds to `arXiv:2510.20240v2`
(`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`):
- Section 1 (`\label{Ques:Li-Yorke.transfer}`, lines 220–222):
  `question_liYorke_transfer_positive`.
- Section 3.2, Example 3.5 (`\label{Exa_1:main}`, lines 773–853) and lines 855–860:
  `example_one_fuzzy_chaos`, `example_one_main`.
- Section 3.2, Example 3.6 (`\label{Exa_2:E_MLYC}`, lines 862–991):
  `example_two_induced_uMLYC`, `example_two_main`.
- Section 3.2, Example 3.7 (`\label{Exa_3:E_DC3}`, lines 995–1071):
  `example_three_induced_uDC3`, `example_three_main`.

## Formalization Notes

None (individual subsection errata are recorded in `ChaosHierarchy.lean`, `Hyperspace.lean`,
`CounterexampleOne.lean`, and `EndographCounterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2510_20240

open TopologicalSpace

section ExampleOneIntegration

/-- `zadehSup exaOneMap` is `U-DC1` and `U-MLYC`, while `zadehSkorokhod exaOneMap`,
`zadehSendograph exaOneMap`, and `zadehEndograph exaOneMap` are `DC1` and `MLYC`. -/
theorem example_one_fuzzy_chaos :
    (IsUniformDC1Chaotic (zadehSup exaOneMap) ∧
      IsUniformMeanLiYorkeChaotic (zadehSup exaOneMap)) ∧
    ((IsDC1Chaotic (zadehSkorokhod exaOneMap) ∧
        IsDC1Chaotic (zadehSendograph exaOneMap) ∧
        IsDC1Chaotic (zadehEndograph exaOneMap)) ∧
      (IsMeanLiYorkeChaotic (zadehSkorokhod exaOneMap) ∧
        IsMeanLiYorkeChaotic (zadehSendograph exaOneMap) ∧
        IsMeanLiYorkeChaotic (zadehEndograph exaOneMap))) := by
  let K : NonemptyCompacts ExaOnePoint := singletonCompact ⟨0, 0⟩
  let L : NonemptyCompacts ExaOnePoint :=
    singletonCompact ⟨0, 0⟩ ⊔ singletonCompact ⟨0, 1⟩
  have hsub : (K : Set ExaOnePoint) ⊆ L := Set.subset_union_left
  have hdist : ∀ j : ℕ,
      dist ((⇑(hyperMap exaOneMap))^[j] K) ((⇑(hyperMap exaOneMap))^[j] L) =
        dist ((⇑exaOneMap)^[j] ⟨0, 0⟩) ((⇑exaOneMap)^[j] ⟨0, 1⟩) :=
    dist_iterate_hyperMap_singletonCompact_sup exaOneMap ⟨0, 0⟩ ⟨0, 1⟩
  have hDC1 : IsDC1Pair (hyperMap exaOneMap) K L :=
    (pair_transfer_singletonCompact_sup exaOneMap ⟨0, 0⟩ ⟨0, 1⟩).2.2.2.1
      isDC1Pair_exaOneMap_zero_one
  have hmly_base : IsMeanLiYorkePair exaOneMap ⟨0, 0⟩ ⟨0, 1⟩ :=
    isMeanLiYorkePair_iff_exists_modulus.mpr
      ⟨1 / 2, isMeanLiYorkeModulusPair_exaOneMap_zero_one (by norm_num) (by norm_num)⟩
  have hMLY : IsMeanLiYorkePair (hyperMap exaOneMap) K L :=
    (pair_transfer_singletonCompact_sup exaOneMap ⟨0, 0⟩ ⟨0, 1⟩).2.2.1 hmly_base
  have hbnd : ∀ j ≥ 1, dist ((⇑(hyperMap exaOneMap))^[j] K) ((⇑(hyperMap exaOneMap))^[j] L) ≤
      1 := fun j _ ↦ by
    rw [hdist j]
    exact dist_iterate_exaOneMap_zero_one_le_one j
  have hSupDC1 : IsUniformDC1Chaotic (zadehSup exaOneMap) :=
    isUniformDC1Chaotic_zadehSup_of_pair exaOneMap hsub hDC1
  have hSupMLY : IsUniformMeanLiYorkeChaotic (zadehSup exaOneMap) :=
    isUniformMeanLiYorkeChaotic_zadehSup_of_pair exaOneMap hsub hMLY
  have hSkoSenEndoDC1 := isDC1Chaotic_zadeh_sko_send_endo_of_pair exaOneMap hsub hDC1
  have hSkoSenEndoMLY :=
    isMeanLiYorkeChaotic_zadeh_sko_send_endo_of_pair exaOneMap hsub hMLY ⟨1, zero_lt_one, hbnd⟩
  exact ⟨⟨hSupDC1, hSupMLY⟩, hSkoSenEndoDC1, hSkoSenEndoMLY⟩

/-- `(ExaOnePoint, exaOneMap)` exhibits finite scrambled sets of size at most `2` on the base space
and finite scrambled sets on `NonemptyCompacts ExaOnePoint`, while its Zadeh extensions are
`U-DC1`/`U-MLYC` (for `d_∞`) and `DC1`/`MLYC` (for `d_0`, `d_S`, and `d_E`). -/
theorem example_one_main :
    (∀ S : Set ExaOnePoint,
      IsLiYorkeScrambledSet exaOneMap S ∨ IsDC3ScrambledSet exaOneMap S →
        S.Finite ∧ S.ncard ≤ 2) ∧
    (∀ S : Set (NonemptyCompacts ExaOnePoint),
      IsLiYorkeScrambledSet (⇑(hyperMap exaOneMap)) S ∨
        IsDC3ScrambledSet (⇑(hyperMap exaOneMap)) S → S.Finite) ∧
    (IsUniformDC1Chaotic (zadehSup exaOneMap) ∧
      IsUniformMeanLiYorkeChaotic (zadehSup exaOneMap)) ∧
    ((IsDC1Chaotic (zadehSkorokhod exaOneMap) ∧
        IsDC1Chaotic (zadehSendograph exaOneMap) ∧
        IsDC1Chaotic (zadehEndograph exaOneMap)) ∧
      (IsMeanLiYorkeChaotic (zadehSkorokhod exaOneMap) ∧
        IsMeanLiYorkeChaotic (zadehSendograph exaOneMap) ∧
        IsMeanLiYorkeChaotic (zadehEndograph exaOneMap))) :=
  ⟨fun _ hS ↦ exaOne_scrambled_finite_and_ncard_le_two hS,
   fun _ hS ↦ exaOne_hyperScrambled_finite hS,
   example_one_fuzzy_chaos⟩

/-- Existence of a continuous self-map `f : C(X, X)` on a metric space `X` such that both
`(FuzzySup X, zadehSup f)` and `(FuzzySkorokhod X, zadehSkorokhod f)` are Li-Yorke chaotic and
distributionally chaotic of type 1 (with `(FuzzySup X, zadehSup f)` uniformly so), whereas neither
`(NonemptyCompacts X, hyperMap f)` nor `(X, f)` is Li-Yorke chaotic or uniformly distributionally
chaotic. -/
theorem question_liYorke_transfer_positive :
    ∃ (X : Type) (_ : MetricSpace X) (f : C(X, X)),
      IsUniformDC1Chaotic (zadehSup f) ∧ IsUniformLiYorkeChaotic (zadehSup f) ∧
      IsDC1Chaotic (zadehSkorokhod f) ∧ IsLiYorkeChaotic (zadehSkorokhod f) ∧
      ¬ IsLiYorkeChaotic (hyperMap f) ∧ ¬ IsUniformDC1Chaotic (hyperMap f) ∧
      ¬ IsLiYorkeChaotic f ∧ ¬ IsUniformDC1Chaotic f := by
  refine ⟨ExaOnePoint, inferInstance, exaOneMap, ?_⟩
  have hfuz := example_one_fuzzy_chaos
  have hSupUDC1 : IsUniformDC1Chaotic (zadehSup exaOneMap) := hfuz.1.1
  have hSupULYC : IsUniformLiYorkeChaotic (zadehSup exaOneMap) :=
    hSupUDC1.isUniformDC1HalfChaotic.isUniformDC2Chaotic.isUniformDC2HalfChaotic
      |>.isUniformLiYorkeChaotic
  have hSkoDC1 : IsDC1Chaotic (zadehSkorokhod exaOneMap) := hfuz.2.1.1
  have hSkoLYC : IsLiYorkeChaotic (zadehSkorokhod exaOneMap) :=
    hSkoDC1.isDC1HalfChaotic.isDC2Chaotic.isDC2HalfChaotic.isLiYorkeChaotic
  have hNotHypLYC : ¬ IsLiYorkeChaotic (hyperMap exaOneMap) := fun ⟨S, hcnt, hscr⟩ ↦
    hcnt (exaOne_hyperScrambled_finite (Or.inl hscr)).countable
  have hNotHypUDC1 : ¬ IsUniformDC1Chaotic (hyperMap exaOneMap) := fun h ↦
    hNotHypLYC h.isDC1Chaotic.isDC1HalfChaotic.isDC2Chaotic.isDC2HalfChaotic.isLiYorkeChaotic
  have hNotBaseLYC : ¬ IsLiYorkeChaotic exaOneMap := fun ⟨S, hcnt, hscr⟩ ↦
    hcnt (exaOne_scrambled_finite_and_ncard_le_two (Or.inl hscr)).1.countable
  have hNotBaseUDC1 : ¬ IsUniformDC1Chaotic exaOneMap := fun h ↦
    hNotBaseLYC h.isDC1Chaotic.isDC1HalfChaotic.isDC2Chaotic.isDC2HalfChaotic.isLiYorkeChaotic
  exact ⟨hSupUDC1, hSupULYC, hSkoDC1, hSkoLYC,
    hNotHypLYC, hNotHypUDC1, hNotBaseLYC, hNotBaseUDC1⟩

end ExampleOneIntegration

section ExampleTwoIntegration

/-- `(ExaTwoPoint, exaTwoMap)` and its induced extensions `hyperMap`, `zadehSup`, `zadehSkorokhod`,
and `zadehSendograph` are all uniformly mean Li-Yorke chaotic. -/
theorem example_two_induced_uMLYC :
    IsUniformMeanLiYorkeChaotic exaTwoMap ∧
      IsUniformMeanLiYorkeChaotic (hyperMap exaTwoMap) ∧
      IsUniformMeanLiYorkeChaotic (zadehSup exaTwoMap) ∧
      IsUniformMeanLiYorkeChaotic (zadehSkorokhod exaTwoMap) ∧
      IsUniformMeanLiYorkeChaotic (zadehSendograph exaTwoMap) := by
  have hbase := isUniformMeanLiYorkeChaotic_exaTwoMap
  have hhyp := (chaotic_transfer_hyperMap exaTwoMap).2.2.2.1 hbase
  obtain ⟨hsup, hsko, hsen⟩ :=
    (chaotic_transfer_zadeh_sup_skorokhod_sendograph exaTwoMap).2.2.2.1 hhyp
  exact ⟨hbase, hhyp, hsup, hsko, hsen⟩

/-- `(ExaTwoPoint, exaTwoMap)` and its induced systems on `NonemptyCompacts`, `FuzzySup`,
`FuzzySkorokhod`, and `FuzzySendograph` are `U-MLYC`, while `zadehEndograph exaTwoMap` admits no
mean Li-Yorke pair. -/
theorem example_two_main :
    (IsUniformMeanLiYorkeChaotic exaTwoMap ∧
      IsUniformMeanLiYorkeChaotic (hyperMap exaTwoMap) ∧
      IsUniformMeanLiYorkeChaotic (zadehSup exaTwoMap) ∧
      IsUniformMeanLiYorkeChaotic (zadehSkorokhod exaTwoMap) ∧
      IsUniformMeanLiYorkeChaotic (zadehSendograph exaTwoMap)) ∧
    (∀ u v : FuzzyEndograph ExaTwoPoint,
      ¬ IsMeanLiYorkePair (zadehEndograph exaTwoMap) u v) :=
  ⟨example_two_induced_uMLYC, not_isMeanLiYorkePair_zadehEndograph_exaTwoMap⟩

end ExampleTwoIntegration

section ExampleThreeIntegration

/-- `(ExaThreePoint, exaThreeMap)` and its induced extensions `hyperMap`, `zadehSup`,
`zadehSkorokhod`, and `zadehSendograph` are all uniformly type-3 distributionally chaotic. -/
theorem example_three_induced_uDC3 :
    IsUniformDC3Chaotic exaThreeMap ∧
      IsUniformDC3Chaotic (hyperMap exaThreeMap) ∧
      IsUniformDC3Chaotic (zadehSup exaThreeMap) ∧
      IsUniformDC3Chaotic (zadehSkorokhod exaThreeMap) ∧
      IsUniformDC3Chaotic (zadehSendograph exaThreeMap) := by
  have hbase := isUniformDC3Chaotic_exaThreeMap
  have hhyp := (chaotic_transfer_hyperMap exaThreeMap).2.2.2.2.2.2.2.2.2.2.2.2.2 hbase
  obtain ⟨hsup, hsko, hsen⟩ :=
    (chaotic_transfer_zadeh_sup_skorokhod_sendograph exaThreeMap).2.2.2.2.2.2.2.2.2.2.2.2.2 hhyp
  exact ⟨hbase, hhyp, hsup, hsko, hsen⟩

/-- `(ExaThreePoint, exaThreeMap)` and its induced systems on `NonemptyCompacts`, `FuzzySup`,
`FuzzySkorokhod`, and `FuzzySendograph` are `U-DC3`, while `zadehEndograph exaThreeMap` is an
isometry and admits no `D3` pair. -/
theorem example_three_main :
    (IsUniformDC3Chaotic exaThreeMap ∧
      IsUniformDC3Chaotic (hyperMap exaThreeMap) ∧
      IsUniformDC3Chaotic (zadehSup exaThreeMap) ∧
      IsUniformDC3Chaotic (zadehSkorokhod exaThreeMap) ∧
      IsUniformDC3Chaotic (zadehSendograph exaThreeMap)) ∧
    Isometry (zadehEndograph exaThreeMap) ∧
    (∀ u v : FuzzyEndograph ExaThreePoint, ¬ IsDC3Pair (zadehEndograph exaThreeMap) u v) :=
  ⟨example_three_induced_uDC3, isometry_zadehEndograph_exaThreeMap,
    not_isDC3Pair_zadehEndograph_exaThreeMap⟩

end ExampleThreeIntegration

end Papers.arxiv_2510_20240
