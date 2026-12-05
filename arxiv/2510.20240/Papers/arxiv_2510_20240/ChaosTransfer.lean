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

public import Papers.arxiv_2510_20240.ChaosHierarchy
public import Papers.arxiv_2510_20240.ZadehMetrics

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Scrambled-Set and Chaoticity Transfer Across Base, Compact, and Fuzzy Systems

This module formalizes the Section 1 Proposition
(`\cite[Proposition 3]{MartinezPeRo2021_MAT_chaos}`) and Theorem 3.1 of
*Li-Yorke chaos on fuzzy dynamical systems* by
Illych Álvarez and Antoni López-Martínez (`arXiv:2510.20240v2`): isometric and
$\min(\cdot, 1)$-truncated transfers of all fourteen scrambled-set and chaotic notions across
`(X, f)`, `(NonemptyCompacts X, hyperMap f)`, `(FuzzySup X, zadehSup f)`,
`(FuzzySkorokhod X, zadehSkorokhod f)`, `(FuzzySendograph X, zadehSendograph f)`, and
`(FuzzyEndograph X, zadehEndograph f)`, including bounded mean Li-Yorke and unit-diameter `DC3`
transfers to `FuzzyEndograph X`.

## Main declarations

- `scrambledSet_image_singletonCompact_transfer`, `exists_scrambledSet_transfer_hyperMap`,
  `scrambledSet_transfer_zadeh_sup_skorokhod_sendograph`,
  `exists_isLiYorkeScrambledSet_zadehSup_skorokhod_of_base`,
  `exists_isUniformDC1ScrambledSet_zadehSup_skorokhod_of_base`,
  `scrambledSet_transfer_zadehEndograph`, `exists_isMeanLiYorkeScrambledSet_zadehEndograph`,
  `exists_isUniformMeanLiYorkeScrambledSet_zadehEndograph`,
  `exists_isDC3ScrambledSet_zadehEndograph`, `exists_isUniformDC3ScrambledSet_zadehEndograph`
- `chaotic_transfer_hyperMap`, `chaotic_transfer_zadeh_sup_skorokhod_sendograph`,
  `isLiYorkeChaotic_zadehSup_skorokhod_of_base`, `isUniformDC1Chaotic_zadehSup_skorokhod_of_base`,
  `chaotic_transfer_zadehEndograph`, `isBounded_univ_nonemptyCompacts_iff`,
  `isMeanLiYorkeChaotic_zadehEndograph_of_isBounded`,
  `isUniformMeanLiYorkeChaotic_zadehEndograph_of_isBounded`,
  `ediam_univ_nonemptyCompacts_le_one_iff`, `isDC3Chaotic_zadehEndograph_of_ediam_le_one`,
  `isUniformDC3Chaotic_zadehEndograph_of_ediam_le_one`

## Source correspondence

Corresponds to `arXiv:2510.20240v2`
(`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`):
- Section 1 (`\cite[Proposition 3]{MartinezPeRo2021_MAT_chaos}`, lines 205–216).
- Section 3.1, Theorem 3.1 (`\label{The:scrambled}`, lines 499–542): parts (a)–(j).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_20240

open Set Filter TopologicalSpace
open scoped Cardinal unitInterval

section GenericTransferHelpers

private lemma not_countable_of_card_eq.{u} {α β : Type u} {S : Set α} {S' : Set β}
    (hcard : #S' = #S) (hS : ¬ S.Countable) : ¬ S'.Countable := fun hcnt ↦ hS (by
  rwa [← Cardinal.le_aleph0_iff_set_countable, ← hcard, Cardinal.le_aleph0_iff_set_countable])

private lemma uncountable_image_of_inj {X Y : Type*} {ι : X → Y} {S : Set X}
    (hinj : Function.Injective ι) (hS : ¬ S.Countable) : ¬ (ι '' S).Countable :=
  fun himg ↦ hS ((himg.preimage hinj).mono (Set.subset_preimage_image ι S))

section ExactDist
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {f : C(X, X)} {g : C(Y, Y)} {ι : X → Y} (hinj : Function.Injective ι)
  (hdist : ∀ x y : X, ∀ n : ℕ,
    dist ((⇑g)^[n] (ι x)) ((⇑g)^[n] (ι y)) = dist ((⇑f)^[n] x) ((⇑f)^[n] y))

include hinj hdist

private lemma img_LY {S : Set X} (h : IsLiYorkeScrambledSet f S) :
    IsLiYorkeScrambledSet g (ι '' S) :=
  (image_pairwise_and_uncountable_of_inj hinj fun x _ y _ _ hp ↦
    (isPair_iff_of_dist_eq (hdist x y)).2.1.mpr hp).1 h
private lemma img_ULY {ε : ℝ} {S : Set X} (h : IsUniformLiYorkeScrambledSet f ε S) :
    IsUniformLiYorkeScrambledSet g ε (ι '' S) :=
  ⟨h.1, (image_pairwise_and_uncountable_of_inj hinj fun x _ y _ _ hp ↦
    ((isPair_iff_of_dist_eq (hdist x y)).1 ε).mpr hp).1 h.2⟩
private lemma img_MLY {S : Set X} (h : IsMeanLiYorkeScrambledSet f S) :
    IsMeanLiYorkeScrambledSet g (ι '' S) :=
  (image_pairwise_and_uncountable_of_inj hinj fun x _ y _ _ hp ↦
    (isPair_iff_of_dist_eq (hdist x y)).2.2.2.1.mpr hp).1 h
private lemma img_UMLY {ε : ℝ} {S : Set X} (h : IsUniformMeanLiYorkeScrambledSet f ε S) :
    IsUniformMeanLiYorkeScrambledSet g ε (ι '' S) :=
  ⟨h.1, (image_pairwise_and_uncountable_of_inj hinj fun x _ y _ _ hp ↦
    ((isPair_iff_of_dist_eq (hdist x y)).2.2.1 ε).mpr hp).1 h.2⟩
private lemma img_DC1 {S : Set X} (h : IsDC1ScrambledSet f S) : IsDC1ScrambledSet g (ι '' S) :=
  (image_pairwise_and_uncountable_of_inj hinj fun x _ y _ _ hp ↦
    (isPair_iff_of_dist_eq (hdist x y)).2.2.2.2.2.1.mpr hp).1 h
private lemma img_UDC1 {ε : ℝ} {S : Set X} (h : IsUniformDC1ScrambledSet f ε S) :
    IsUniformDC1ScrambledSet g ε (ι '' S) :=
  ⟨h.1, (image_pairwise_and_uncountable_of_inj hinj fun x _ y _ _ hp ↦
    ((isPair_iff_of_dist_eq (hdist x y)).2.2.2.2.1 ε).mpr hp).1 h.2⟩
private lemma img_DC1Half {S : Set X} (h : IsDC1HalfScrambledSet f S) :
    IsDC1HalfScrambledSet g (ι '' S) :=
  (image_pairwise_and_uncountable_of_inj hinj fun x _ y _ _ hp ↦
    (isPair_iff_of_dist_eq (hdist x y)).2.2.2.2.2.2.1.mpr hp).1 h
private lemma img_UDC1Half {S : Set X} (h : IsUniformDC1HalfScrambledSet f S) :
    IsUniformDC1HalfScrambledSet g (ι '' S) := by
  refine ⟨img_DC1Half hinj hdist h.1, fun η hη ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hunif⟩ := h.2 η hη
  refine ⟨δ₀, hδ₀, fun δ hδ0 hδlt _ ⟨x, hx, hx_eq⟩ _ ⟨y, hy, hy_eq⟩ hne ↦ ?_⟩
  subst hx_eq hy_eq; rw [(functionals_congr_of_dist_eq (hdist x y)).2.2.2.2.1 δ]
  exact hunif δ hδ0 hδlt hx hy (fun heq ↦ hne (congrArg ι heq))
private lemma img_DC2 {S : Set X} (h : IsDC2ScrambledSet f S) : IsDC2ScrambledSet g (ι '' S) :=
  (image_pairwise_and_uncountable_of_inj hinj fun x _ y _ _ hp ↦
    (isPair_iff_of_dist_eq (hdist x y)).2.2.2.2.2.2.2.2.1.mpr hp).1 h
private lemma img_UDC2 {ε : ℝ} {S : Set X} (h : IsUniformDC2ScrambledSet f ε S) :
    IsUniformDC2ScrambledSet g ε (ι '' S) :=
  ⟨h.1, h.2.1, (image_pairwise_and_uncountable_of_inj hinj fun x _ y _ _ hp ↦
    ((isPair_iff_of_dist_eq (hdist x y)).2.2.2.2.2.2.2.1 ε).mpr hp).1 h.2.2⟩
private lemma img_DC2Half {S : Set X} (h : IsDC2HalfScrambledSet f S) :
    IsDC2HalfScrambledSet g (ι '' S) :=
  (image_pairwise_and_uncountable_of_inj hinj fun x _ y _ _ hp ↦
    (isPair_iff_of_dist_eq (hdist x y)).2.2.2.2.2.2.2.2.2.2.1.mpr hp).1 h
private lemma img_UDC2Half {ε c : ℝ} {S : Set X} (h : IsUniformDC2HalfScrambledSet f ε c S) :
    IsUniformDC2HalfScrambledSet g ε c (ι '' S) :=
  ⟨h.1, h.2.1, (image_pairwise_and_uncountable_of_inj hinj fun x _ y _ _ hp ↦
    ((isPair_iff_of_dist_eq (hdist x y)).2.2.2.2.2.2.2.2.2.1 ε c).mpr hp).1 h.2.2⟩
private lemma img_DC3 {S : Set X} (h : IsDC3ScrambledSet f S) : IsDC3ScrambledSet g (ι '' S) :=
  (image_pairwise_and_uncountable_of_inj hinj fun x _ y _ _ hp ↦
    (isPair_iff_of_dist_eq (hdist x y)).2.2.2.2.2.2.2.2.2.2.2.2.mpr hp).1 h
private lemma img_UDC3 {a b : ℝ} {S : Set X} (h : IsUniformDC3ScrambledSet f a b S) :
    IsUniformDC3ScrambledSet g a b (ι '' S) :=
  ⟨h.1, h.2.1, (image_pairwise_and_uncountable_of_inj hinj fun x _ y _ _ hp ↦
    ((isPair_iff_of_dist_eq (hdist x y)).2.2.2.2.2.2.2.2.2.2.2.1 a b).mpr hp).1 h.2.2⟩

end ExactDist

private lemma exact_scrambled_of_dist.{u} {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    {f : C(X, X)} {g : C(Y, Y)} {ι : X → Y} (hinj : Function.Injective ι)
    (hdist : ∀ x y : X, ∀ n : ℕ,
      dist ((⇑g)^[n] (ι x)) ((⇑g)^[n] (ι y)) = dist ((⇑f)^[n] x) ((⇑f)^[n] y)) (S : Set X) :
    (IsLiYorkeScrambledSet f S → ∃ S' : Set Y, #S' = #S ∧ IsLiYorkeScrambledSet g S') ∧
    (∀ ε, IsUniformLiYorkeScrambledSet f ε S →
      ∃ S' : Set Y, #S' = #S ∧ IsUniformLiYorkeScrambledSet g ε S') ∧
    (IsMeanLiYorkeScrambledSet f S → ∃ S' : Set Y, #S' = #S ∧ IsMeanLiYorkeScrambledSet g S') ∧
    (∀ ε, IsUniformMeanLiYorkeScrambledSet f ε S →
      ∃ S' : Set Y, #S' = #S ∧ IsUniformMeanLiYorkeScrambledSet g ε S') ∧
    (IsDC1ScrambledSet f S → ∃ S' : Set Y, #S' = #S ∧ IsDC1ScrambledSet g S') ∧
    (∀ ε, IsUniformDC1ScrambledSet f ε S →
      ∃ S' : Set Y, #S' = #S ∧ IsUniformDC1ScrambledSet g ε S') ∧
    (IsDC1HalfScrambledSet f S → ∃ S' : Set Y, #S' = #S ∧ IsDC1HalfScrambledSet g S') ∧
    (IsUniformDC1HalfScrambledSet f S →
      ∃ S' : Set Y, #S' = #S ∧ IsUniformDC1HalfScrambledSet g S') ∧
    (IsDC2ScrambledSet f S → ∃ S' : Set Y, #S' = #S ∧ IsDC2ScrambledSet g S') ∧
    (∀ ε, IsUniformDC2ScrambledSet f ε S →
      ∃ S' : Set Y, #S' = #S ∧ IsUniformDC2ScrambledSet g ε S') ∧
    (IsDC2HalfScrambledSet f S → ∃ S' : Set Y, #S' = #S ∧ IsDC2HalfScrambledSet g S') ∧
    (∀ ε c, IsUniformDC2HalfScrambledSet f ε c S →
      ∃ S' : Set Y, #S' = #S ∧ IsUniformDC2HalfScrambledSet g ε c S') ∧
    (IsDC3ScrambledSet f S → ∃ S' : Set Y, #S' = #S ∧ IsDC3ScrambledSet g S') ∧
    (∀ a b, IsUniformDC3ScrambledSet f a b S →
      ∃ S' : Set Y, #S' = #S ∧ IsUniformDC3ScrambledSet g a b S') :=
  ⟨fun h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_LY hinj hdist h⟩,
   fun _ h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_ULY hinj hdist h⟩,
   fun h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_MLY hinj hdist h⟩,
   fun _ h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_UMLY hinj hdist h⟩,
   fun h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_DC1 hinj hdist h⟩,
   fun _ h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_UDC1 hinj hdist h⟩,
   fun h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_DC1Half hinj hdist h⟩,
   fun h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_UDC1Half hinj hdist h⟩,
   fun h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_DC2 hinj hdist h⟩,
   fun _ h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_UDC2 hinj hdist h⟩,
   fun h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_DC2Half hinj hdist h⟩,
   fun _ _ h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_UDC2Half hinj hdist h⟩,
   fun h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_DC3 hinj hdist h⟩,
   fun _ _ h ↦ ⟨_, Cardinal.mk_image_eq hinj, img_UDC3 hinj hdist h⟩⟩

private lemma exact_chaotic_of_dist.{u} {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    {f : C(X, X)} {g : C(Y, Y)} {ι : X → Y} (hinj : Function.Injective ι)
    (hdist : ∀ x y : X, ∀ n : ℕ,
      dist ((⇑g)^[n] (ι x)) ((⇑g)^[n] (ι y)) = dist ((⇑f)^[n] x) ((⇑f)^[n] y)) :
    (IsLiYorkeChaotic f → IsLiYorkeChaotic g) ∧
    (IsUniformLiYorkeChaotic f → IsUniformLiYorkeChaotic g) ∧
    (IsMeanLiYorkeChaotic f → IsMeanLiYorkeChaotic g) ∧
    (IsUniformMeanLiYorkeChaotic f → IsUniformMeanLiYorkeChaotic g) ∧
    (IsDC1Chaotic f → IsDC1Chaotic g) ∧ (IsUniformDC1Chaotic f → IsUniformDC1Chaotic g) ∧
    (IsDC1HalfChaotic f → IsDC1HalfChaotic g) ∧
    (IsUniformDC1HalfChaotic f → IsUniformDC1HalfChaotic g) ∧
    (IsDC2Chaotic f → IsDC2Chaotic g) ∧ (IsUniformDC2Chaotic f → IsUniformDC2Chaotic g) ∧
    (IsDC2HalfChaotic f → IsDC2HalfChaotic g) ∧
    (IsUniformDC2HalfChaotic f → IsUniformDC2HalfChaotic g) ∧
    (IsDC3Chaotic f → IsDC3Chaotic g) ∧ (IsUniformDC3Chaotic f → IsUniformDC3Chaotic g) :=
  ⟨fun ⟨_, hc, hs⟩ ↦ ⟨_, uncountable_image_of_inj hinj hc, img_LY hinj hdist hs⟩,
   fun ⟨ε, _, hc, hs⟩ ↦ ⟨ε, _, uncountable_image_of_inj hinj hc, img_ULY hinj hdist hs⟩,
   fun ⟨_, hc, hs⟩ ↦ ⟨_, uncountable_image_of_inj hinj hc, img_MLY hinj hdist hs⟩,
   fun ⟨ε, _, hc, hs⟩ ↦ ⟨ε, _, uncountable_image_of_inj hinj hc, img_UMLY hinj hdist hs⟩,
   fun ⟨_, hc, hs⟩ ↦ ⟨_, uncountable_image_of_inj hinj hc, img_DC1 hinj hdist hs⟩,
   fun ⟨ε, _, hc, hs⟩ ↦ ⟨ε, _, uncountable_image_of_inj hinj hc, img_UDC1 hinj hdist hs⟩,
   fun ⟨_, hc, hs⟩ ↦ ⟨_, uncountable_image_of_inj hinj hc, img_DC1Half hinj hdist hs⟩,
   fun ⟨_, hc, hs⟩ ↦ ⟨_, uncountable_image_of_inj hinj hc, img_UDC1Half hinj hdist hs⟩,
   fun ⟨_, hc, hs⟩ ↦ ⟨_, uncountable_image_of_inj hinj hc, img_DC2 hinj hdist hs⟩,
   fun ⟨ε, _, hc, hs⟩ ↦ ⟨ε, _, uncountable_image_of_inj hinj hc, img_UDC2 hinj hdist hs⟩,
   fun ⟨_, hc, hs⟩ ↦ ⟨_, uncountable_image_of_inj hinj hc, img_DC2Half hinj hdist hs⟩,
   fun ⟨ε, c, _, hc, hs⟩ ↦ ⟨ε, c, _, uncountable_image_of_inj hinj hc, img_UDC2Half hinj hdist hs⟩,
   fun ⟨_, hc, hs⟩ ↦ ⟨_, uncountable_image_of_inj hinj hc, img_DC3 hinj hdist hs⟩,
   fun ⟨a, b, _, hc, hs⟩ ↦ ⟨a, b, _, uncountable_image_of_inj hinj hc, img_UDC3 hinj hdist hs⟩⟩

section EmbeddingDistIdentities
variable {X : Type*} [MetricSpace X]

private lemma dist_iterate_hyperMap_singletonCompact (f : C(X, X)) (x y : X) (n : ℕ) :
    dist ((⇑(hyperMap f))^[n] (singletonCompact x)) ((⇑(hyperMap f))^[n] (singletonCompact y)) =
      dist ((⇑f)^[n] x) ((⇑f)^[n] y) := by simp

private noncomputable def supCrisp (K : NonemptyCompacts X) : FuzzySup X := .ofFuzzy (charFuzzy K)
private noncomputable def skoCrisp (K : NonemptyCompacts X) : FuzzySkorokhod X :=
  .ofFuzzy (charFuzzy K)
private noncomputable def sendCrisp (K : NonemptyCompacts X) : FuzzySendograph X :=
  .ofFuzzy (charFuzzy K)
private noncomputable def endoCrisp (K : NonemptyCompacts X) : FuzzyEndograph X :=
  .ofFuzzy (charFuzzy K)
private lemma supCrisp_inj : Function.Injective (supCrisp (X := X)) :=
  FuzzySup.ofFuzzy_injective.comp charFuzzy_injective
private lemma skoCrisp_inj : Function.Injective (skoCrisp (X := X)) :=
  FuzzySkorokhod.ofFuzzy_injective.comp charFuzzy_injective
private lemma sendCrisp_inj : Function.Injective (sendCrisp (X := X)) :=
  FuzzySendograph.ofFuzzy_injective.comp charFuzzy_injective
private lemma endoCrisp_inj : Function.Injective (endoCrisp (X := X)) :=
  FuzzyEndograph.ofFuzzy_injective.comp charFuzzy_injective

private lemma dist_iterate_zadehSup_crisp (f : C(X, X)) (K L : NonemptyCompacts X) (n : ℕ) :
    dist ((⇑(zadehSup f))^[n] (supCrisp K)) ((⇑(zadehSup f))^[n] (supCrisp L)) =
      dist ((⇑(hyperMap f))^[n] K) ((⇑(hyperMap f))^[n] L) := by
  simp only [supCrisp, iterate_zadehSup_ofFuzzy, iterate_zadehMap_charFuzzy, FuzzySup.dist_ofFuzzy,
    distSup_charFuzzy]
private lemma dist_iterate_zadehSkorokhod_crisp (f : C(X, X)) (K L : NonemptyCompacts X) (n : ℕ) :
    dist ((⇑(zadehSkorokhod f))^[n] (skoCrisp K)) ((⇑(zadehSkorokhod f))^[n] (skoCrisp L)) =
      dist ((⇑(hyperMap f))^[n] K) ((⇑(hyperMap f))^[n] L) := by
  simp only [skoCrisp, iterate_zadehSkorokhod_ofFuzzy, iterate_zadehMap_charFuzzy,
    FuzzySkorokhod.dist_ofFuzzy, distSkorokhod_charFuzzy]
private lemma dist_iterate_zadehSendograph_crisp (f : C(X, X)) (K L : NonemptyCompacts X) (n : ℕ) :
    dist ((⇑(zadehSendograph f))^[n] (sendCrisp K)) ((⇑(zadehSendograph f))^[n] (sendCrisp L)) =
      dist ((⇑(hyperMap f))^[n] K) ((⇑(hyperMap f))^[n] L) := by
  simp only [sendCrisp, iterate_zadehSendograph_ofFuzzy, iterate_zadehMap_charFuzzy,
    FuzzySendograph.dist_ofFuzzy, distSendograph_charFuzzy]
private lemma dist_iterate_zadehEndograph_crisp (f : C(X, X)) (K L : NonemptyCompacts X) (n : ℕ) :
    dist ((⇑(zadehEndograph f))^[n] (endoCrisp K)) ((⇑(zadehEndograph f))^[n] (endoCrisp L)) =
      min (dist ((⇑(hyperMap f))^[n] K) ((⇑(hyperMap f))^[n] L)) 1 := by
  simp only [endoCrisp, iterate_zadehEndograph_ofFuzzy, iterate_zadehMap_charFuzzy,
    FuzzyEndograph.dist_ofFuzzy, distEndograph_charFuzzy]

private lemma endo_exists_pairwise {S : Set (NonemptyCompacts X)}
    {P : NonemptyCompacts X → NonemptyCompacts X → Prop}
    {Q : FuzzyEndograph X → FuzzyEndograph X → Prop}
    (hS : S.Pairwise P) (hp : ∀ ⦃K L⦄, P K L → Q (endoCrisp K) (endoCrisp L)) :
    ∃ S' : Set (FuzzyEndograph X), #S' = #S ∧ S'.Pairwise Q :=
  ⟨_, Cardinal.mk_image_eq endoCrisp_inj,
    (image_pairwise_and_uncountable_of_inj endoCrisp_inj fun _ _ _ _ _ h ↦ hp h).1 hS⟩

end EmbeddingDistIdentities

end GenericTransferHelpers

section Theorem31
variable {X : Type*} [MetricSpace X]

/-! ### Theorem 3.1(a): Scrambled sets from `X` to `NonemptyCompacts X` -/

/-- Transfer of all 14 scrambled-set notions from `f` to `hyperMap f` on
`singletonCompact '' S`. -/
theorem scrambledSet_image_singletonCompact_transfer (f : C(X, X)) (S : Set X) :
    (IsLiYorkeScrambledSet f S → IsLiYorkeScrambledSet (hyperMap f) (singletonCompact '' S)) ∧
    (∀ ε, IsUniformLiYorkeScrambledSet f ε S →
      IsUniformLiYorkeScrambledSet (hyperMap f) ε (singletonCompact '' S)) ∧
    (IsMeanLiYorkeScrambledSet f S →
      IsMeanLiYorkeScrambledSet (hyperMap f) (singletonCompact '' S)) ∧
    (∀ ε, IsUniformMeanLiYorkeScrambledSet f ε S →
      IsUniformMeanLiYorkeScrambledSet (hyperMap f) ε (singletonCompact '' S)) ∧
    (IsDC1ScrambledSet f S → IsDC1ScrambledSet (hyperMap f) (singletonCompact '' S)) ∧
    (∀ ε, IsUniformDC1ScrambledSet f ε S →
      IsUniformDC1ScrambledSet (hyperMap f) ε (singletonCompact '' S)) ∧
    (IsDC1HalfScrambledSet f S → IsDC1HalfScrambledSet (hyperMap f) (singletonCompact '' S)) ∧
    (IsUniformDC1HalfScrambledSet f S →
      IsUniformDC1HalfScrambledSet (hyperMap f) (singletonCompact '' S)) ∧
    (IsDC2ScrambledSet f S → IsDC2ScrambledSet (hyperMap f) (singletonCompact '' S)) ∧
    (∀ ε, IsUniformDC2ScrambledSet f ε S →
      IsUniformDC2ScrambledSet (hyperMap f) ε (singletonCompact '' S)) ∧
    (IsDC2HalfScrambledSet f S → IsDC2HalfScrambledSet (hyperMap f) (singletonCompact '' S)) ∧
    (∀ ε c, IsUniformDC2HalfScrambledSet f ε c S →
      IsUniformDC2HalfScrambledSet (hyperMap f) ε c (singletonCompact '' S)) ∧
    (IsDC3ScrambledSet f S → IsDC3ScrambledSet (hyperMap f) (singletonCompact '' S)) ∧
    (∀ a b, IsUniformDC3ScrambledSet f a b S →
      IsUniformDC3ScrambledSet (hyperMap f) a b (singletonCompact '' S)) :=
  let d := dist_iterate_hyperMap_singletonCompact f; let i := singletonCompact_injective
  ⟨img_LY i d, fun _ ↦ img_ULY i d, img_MLY i d, fun _ ↦ img_UMLY i d, img_DC1 i d,
   fun _ ↦ img_UDC1 i d, img_DC1Half i d, img_UDC1Half i d, img_DC2 i d, fun _ ↦ img_UDC2 i d,
   img_DC2Half i d, fun _ _ ↦ img_UDC2Half i d, img_DC3 i d, fun _ _ ↦ img_UDC3 i d⟩

/-- Existential cardinality-preserving transfer of all 14 scrambled-set notions from `(X, f)` to
`(NonemptyCompacts X, hyperMap f)`. -/
theorem exists_scrambledSet_transfer_hyperMap (f : C(X, X)) (S : Set X) :
    (IsLiYorkeScrambledSet f S →
      ∃ S' : Set (NonemptyCompacts X), #S' = #S ∧ IsLiYorkeScrambledSet (hyperMap f) S') ∧
    (∀ ε, IsUniformLiYorkeScrambledSet f ε S →
      ∃ S' : Set (NonemptyCompacts X), #S' = #S ∧ IsUniformLiYorkeScrambledSet (hyperMap f) ε S') ∧
    (IsMeanLiYorkeScrambledSet f S →
      ∃ S' : Set (NonemptyCompacts X), #S' = #S ∧ IsMeanLiYorkeScrambledSet (hyperMap f) S') ∧
    (∀ ε, IsUniformMeanLiYorkeScrambledSet f ε S →
      ∃ S' : Set (NonemptyCompacts X),
        #S' = #S ∧ IsUniformMeanLiYorkeScrambledSet (hyperMap f) ε S') ∧
    (IsDC1ScrambledSet f S →
      ∃ S' : Set (NonemptyCompacts X), #S' = #S ∧ IsDC1ScrambledSet (hyperMap f) S') ∧
    (∀ ε, IsUniformDC1ScrambledSet f ε S →
      ∃ S' : Set (NonemptyCompacts X), #S' = #S ∧ IsUniformDC1ScrambledSet (hyperMap f) ε S') ∧
    (IsDC1HalfScrambledSet f S →
      ∃ S' : Set (NonemptyCompacts X), #S' = #S ∧ IsDC1HalfScrambledSet (hyperMap f) S') ∧
    (IsUniformDC1HalfScrambledSet f S →
      ∃ S' : Set (NonemptyCompacts X), #S' = #S ∧ IsUniformDC1HalfScrambledSet (hyperMap f) S') ∧
    (IsDC2ScrambledSet f S →
      ∃ S' : Set (NonemptyCompacts X), #S' = #S ∧ IsDC2ScrambledSet (hyperMap f) S') ∧
    (∀ ε, IsUniformDC2ScrambledSet f ε S →
      ∃ S' : Set (NonemptyCompacts X), #S' = #S ∧ IsUniformDC2ScrambledSet (hyperMap f) ε S') ∧
    (IsDC2HalfScrambledSet f S →
      ∃ S' : Set (NonemptyCompacts X), #S' = #S ∧ IsDC2HalfScrambledSet (hyperMap f) S') ∧
    (∀ ε c, IsUniformDC2HalfScrambledSet f ε c S →
      ∃ S' : Set (NonemptyCompacts X),
        #S' = #S ∧ IsUniformDC2HalfScrambledSet (hyperMap f) ε c S') ∧
    (IsDC3ScrambledSet f S →
      ∃ S' : Set (NonemptyCompacts X), #S' = #S ∧ IsDC3ScrambledSet (hyperMap f) S') ∧
    (∀ a b, IsUniformDC3ScrambledSet f a b S → ∃ S' : Set (NonemptyCompacts X),
      #S' = #S ∧ IsUniformDC3ScrambledSet (hyperMap f) a b S') :=
  exact_scrambled_of_dist singletonCompact_injective (dist_iterate_hyperMap_singletonCompact f) S

/-! ### Theorem 3.1(b): Scrambled sets from `NonemptyCompacts X` to `FuzzySup`, `FuzzySkorokhod`,
and `FuzzySendograph` -/

/-- Transfer of all 14 scrambled-set notions from `(NonemptyCompacts X, hyperMap f)` to
`(FuzzySup X, zadehSup f)`, `(FuzzySkorokhod X, zadehSkorokhod f)`, and
`(FuzzySendograph X, zadehSendograph f)` preserving cardinality. -/
theorem scrambledSet_transfer_zadeh_sup_skorokhod_sendograph (f : C(X, X))
    (S : Set (NonemptyCompacts X)) :
    (IsLiYorkeScrambledSet (hyperMap f) S →
      (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsLiYorkeScrambledSet (zadehSup f) S') ∧
      (∃ S' : Set (FuzzySkorokhod X), #S' = #S ∧ IsLiYorkeScrambledSet (zadehSkorokhod f) S') ∧
      (∃ S' : Set (FuzzySendograph X),
        #S' = #S ∧ IsLiYorkeScrambledSet (zadehSendograph f) S')) ∧
    (∀ ε, IsUniformLiYorkeScrambledSet (hyperMap f) ε S →
      (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsUniformLiYorkeScrambledSet (zadehSup f) ε S') ∧
      (∃ S' : Set (FuzzySkorokhod X),
        #S' = #S ∧ IsUniformLiYorkeScrambledSet (zadehSkorokhod f) ε S') ∧
      (∃ S' : Set (FuzzySendograph X),
        #S' = #S ∧ IsUniformLiYorkeScrambledSet (zadehSendograph f) ε S')) ∧
    (IsMeanLiYorkeScrambledSet (hyperMap f) S →
      (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsMeanLiYorkeScrambledSet (zadehSup f) S') ∧
      (∃ S' : Set (FuzzySkorokhod X),
        #S' = #S ∧ IsMeanLiYorkeScrambledSet (zadehSkorokhod f) S') ∧
      (∃ S' : Set (FuzzySendograph X),
        #S' = #S ∧ IsMeanLiYorkeScrambledSet (zadehSendograph f) S')) ∧
    (∀ ε, IsUniformMeanLiYorkeScrambledSet (hyperMap f) ε S →
      (∃ S' : Set (FuzzySup X),
        #S' = #S ∧ IsUniformMeanLiYorkeScrambledSet (zadehSup f) ε S') ∧
      (∃ S' : Set (FuzzySkorokhod X),
        #S' = #S ∧ IsUniformMeanLiYorkeScrambledSet (zadehSkorokhod f) ε S') ∧
      (∃ S' : Set (FuzzySendograph X),
        #S' = #S ∧ IsUniformMeanLiYorkeScrambledSet (zadehSendograph f) ε S')) ∧
    (IsDC1ScrambledSet (hyperMap f) S →
      (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsDC1ScrambledSet (zadehSup f) S') ∧
      (∃ S' : Set (FuzzySkorokhod X), #S' = #S ∧ IsDC1ScrambledSet (zadehSkorokhod f) S') ∧
      (∃ S' : Set (FuzzySendograph X), #S' = #S ∧ IsDC1ScrambledSet (zadehSendograph f) S')) ∧
    (∀ ε, IsUniformDC1ScrambledSet (hyperMap f) ε S →
      (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsUniformDC1ScrambledSet (zadehSup f) ε S') ∧
      (∃ S' : Set (FuzzySkorokhod X),
        #S' = #S ∧ IsUniformDC1ScrambledSet (zadehSkorokhod f) ε S') ∧
      (∃ S' : Set (FuzzySendograph X),
        #S' = #S ∧ IsUniformDC1ScrambledSet (zadehSendograph f) ε S')) ∧
    (IsDC1HalfScrambledSet (hyperMap f) S →
      (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsDC1HalfScrambledSet (zadehSup f) S') ∧
      (∃ S' : Set (FuzzySkorokhod X), #S' = #S ∧ IsDC1HalfScrambledSet (zadehSkorokhod f) S') ∧
      (∃ S' : Set (FuzzySendograph X),
        #S' = #S ∧ IsDC1HalfScrambledSet (zadehSendograph f) S')) ∧
    (IsUniformDC1HalfScrambledSet (hyperMap f) S →
      (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsUniformDC1HalfScrambledSet (zadehSup f) S') ∧
      (∃ S' : Set (FuzzySkorokhod X),
        #S' = #S ∧ IsUniformDC1HalfScrambledSet (zadehSkorokhod f) S') ∧
      (∃ S' : Set (FuzzySendograph X),
        #S' = #S ∧ IsUniformDC1HalfScrambledSet (zadehSendograph f) S')) ∧
    (IsDC2ScrambledSet (hyperMap f) S →
      (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsDC2ScrambledSet (zadehSup f) S') ∧
      (∃ S' : Set (FuzzySkorokhod X), #S' = #S ∧ IsDC2ScrambledSet (zadehSkorokhod f) S') ∧
      (∃ S' : Set (FuzzySendograph X), #S' = #S ∧ IsDC2ScrambledSet (zadehSendograph f) S')) ∧
    (∀ ε, IsUniformDC2ScrambledSet (hyperMap f) ε S →
      (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsUniformDC2ScrambledSet (zadehSup f) ε S') ∧
      (∃ S' : Set (FuzzySkorokhod X),
        #S' = #S ∧ IsUniformDC2ScrambledSet (zadehSkorokhod f) ε S') ∧
      (∃ S' : Set (FuzzySendograph X),
        #S' = #S ∧ IsUniformDC2ScrambledSet (zadehSendograph f) ε S')) ∧
    (IsDC2HalfScrambledSet (hyperMap f) S →
      (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsDC2HalfScrambledSet (zadehSup f) S') ∧
      (∃ S' : Set (FuzzySkorokhod X), #S' = #S ∧ IsDC2HalfScrambledSet (zadehSkorokhod f) S') ∧
      (∃ S' : Set (FuzzySendograph X),
        #S' = #S ∧ IsDC2HalfScrambledSet (zadehSendograph f) S')) ∧
    (∀ ε c, IsUniformDC2HalfScrambledSet (hyperMap f) ε c S →
      (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsUniformDC2HalfScrambledSet (zadehSup f) ε c S') ∧
      (∃ S' : Set (FuzzySkorokhod X),
        #S' = #S ∧ IsUniformDC2HalfScrambledSet (zadehSkorokhod f) ε c S') ∧
      (∃ S' : Set (FuzzySendograph X),
        #S' = #S ∧ IsUniformDC2HalfScrambledSet (zadehSendograph f) ε c S')) ∧
    (IsDC3ScrambledSet (hyperMap f) S →
      (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsDC3ScrambledSet (zadehSup f) S') ∧
      (∃ S' : Set (FuzzySkorokhod X), #S' = #S ∧ IsDC3ScrambledSet (zadehSkorokhod f) S') ∧
      (∃ S' : Set (FuzzySendograph X), #S' = #S ∧ IsDC3ScrambledSet (zadehSendograph f) S')) ∧
    (∀ a b, IsUniformDC3ScrambledSet (hyperMap f) a b S →
      (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsUniformDC3ScrambledSet (zadehSup f) a b S') ∧
      (∃ S' : Set (FuzzySkorokhod X),
        #S' = #S ∧ IsUniformDC3ScrambledSet (zadehSkorokhod f) a b S') ∧
      (∃ S' : Set (FuzzySendograph X),
        #S' = #S ∧ IsUniformDC3ScrambledSet (zadehSendograph f) a b S')) :=
  let t₁ := exact_scrambled_of_dist supCrisp_inj (dist_iterate_zadehSup_crisp f) S
  let t₂ := exact_scrambled_of_dist skoCrisp_inj (dist_iterate_zadehSkorokhod_crisp f) S
  let t₃ := exact_scrambled_of_dist sendCrisp_inj (dist_iterate_zadehSendograph_crisp f) S
  ⟨fun h ↦ ⟨t₁.1 h, t₂.1 h, t₃.1 h⟩, fun ε h ↦ ⟨t₁.2.1 ε h, t₂.2.1 ε h, t₃.2.1 ε h⟩,
   fun h ↦ ⟨t₁.2.2.1 h, t₂.2.2.1 h, t₃.2.2.1 h⟩,
   fun ε h ↦ ⟨t₁.2.2.2.1 ε h, t₂.2.2.2.1 ε h, t₃.2.2.2.1 ε h⟩,
   fun h ↦ ⟨t₁.2.2.2.2.1 h, t₂.2.2.2.2.1 h, t₃.2.2.2.2.1 h⟩,
   fun ε h ↦ ⟨t₁.2.2.2.2.2.1 ε h, t₂.2.2.2.2.2.1 ε h, t₃.2.2.2.2.2.1 ε h⟩,
   fun h ↦ ⟨t₁.2.2.2.2.2.2.1 h, t₂.2.2.2.2.2.2.1 h, t₃.2.2.2.2.2.2.1 h⟩,
   fun h ↦ ⟨t₁.2.2.2.2.2.2.2.1 h, t₂.2.2.2.2.2.2.2.1 h, t₃.2.2.2.2.2.2.2.1 h⟩,
   fun h ↦ ⟨t₁.2.2.2.2.2.2.2.2.1 h, t₂.2.2.2.2.2.2.2.2.1 h, t₃.2.2.2.2.2.2.2.2.1 h⟩,
   fun ε h ↦ ⟨t₁.2.2.2.2.2.2.2.2.2.1 ε h, t₂.2.2.2.2.2.2.2.2.2.1 ε h, t₃.2.2.2.2.2.2.2.2.2.1 ε h⟩,
   fun h ↦ ⟨t₁.2.2.2.2.2.2.2.2.2.2.1 h, t₂.2.2.2.2.2.2.2.2.2.2.1 h, t₃.2.2.2.2.2.2.2.2.2.2.1 h⟩,
   fun ε c h ↦ ⟨t₁.2.2.2.2.2.2.2.2.2.2.2.1 ε c h, t₂.2.2.2.2.2.2.2.2.2.2.2.1 ε c h,
     t₃.2.2.2.2.2.2.2.2.2.2.2.1 ε c h⟩,
   fun h ↦ ⟨t₁.2.2.2.2.2.2.2.2.2.2.2.2.1 h, t₂.2.2.2.2.2.2.2.2.2.2.2.2.1 h,
     t₃.2.2.2.2.2.2.2.2.2.2.2.2.1 h⟩,
   fun a b h ↦ ⟨t₁.2.2.2.2.2.2.2.2.2.2.2.2.2 a b h, t₂.2.2.2.2.2.2.2.2.2.2.2.2.2 a b h,
     t₃.2.2.2.2.2.2.2.2.2.2.2.2.2 a b h⟩⟩

/-! ### Section 1 Proposition (`\cite[Proposition 3]{MartinezPeRo2021_MAT_chaos}`): direct `X` to
`FuzzySup X` and `FuzzySkorokhod X` corollaries -/

/-- Direct transfer of Li-Yorke scrambled sets from `f` to `zadehSup f` and `zadehSkorokhod f`. -/
theorem exists_isLiYorkeScrambledSet_zadehSup_skorokhod_of_base (f : C(X, X)) {S : Set X}
    (hS : IsLiYorkeScrambledSet f S) :
    (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsLiYorkeScrambledSet (zadehSup f) S') ∧
    (∃ S' : Set (FuzzySkorokhod X), #S' = #S ∧ IsLiYorkeScrambledSet (zadehSkorokhod f) S') :=
  let ⟨S₁, hc₁, hs₁⟩ := (exists_scrambledSet_transfer_hyperMap f S).1 hS
  let ⟨⟨S₂, hc₂, hs₂⟩, ⟨S₃, hc₃, hs₃⟩, _⟩ :=
    (scrambledSet_transfer_zadeh_sup_skorokhod_sendograph f S₁).1 hs₁
  ⟨⟨S₂, hc₂.trans hc₁, hs₂⟩, ⟨S₃, hc₃.trans hc₁, hs₃⟩⟩

/-- Direct transfer of uniform DC1 `ε`-scrambled sets from `f` to `zadehSup f` and
`zadehSkorokhod f`. -/
theorem exists_isUniformDC1ScrambledSet_zadehSup_skorokhod_of_base (f : C(X, X)) {ε : ℝ}
    {S : Set X} (hS : IsUniformDC1ScrambledSet f ε S) :
    (∃ S' : Set (FuzzySup X), #S' = #S ∧ IsUniformDC1ScrambledSet (zadehSup f) ε S') ∧
    (∃ S' : Set (FuzzySkorokhod X),
      #S' = #S ∧ IsUniformDC1ScrambledSet (zadehSkorokhod f) ε S') :=
  let ⟨S₁, hc₁, hs₁⟩ := (exists_scrambledSet_transfer_hyperMap f S).2.2.2.2.2.1 ε hS
  let ⟨⟨S₂, hc₂, hs₂⟩, ⟨S₃, hc₃, hs₃⟩, _⟩ :=
    (scrambledSet_transfer_zadeh_sup_skorokhod_sendograph f S₁).2.2.2.2.2.1 ε hs₁
  ⟨⟨S₂, hc₂.trans hc₁, hs₂⟩, ⟨S₃, hc₃.trans hc₁, hs₃⟩⟩

/-! ### Theorem 3.1(c), (d), (e): Scrambled sets from `NonemptyCompacts X` to `FuzzyEndograph X` -/

/-- Transfer of `LY`, `D1`, `D1½`, `D2`, and `D2½` scrambled sets (and uniform variants with
`ε' = min ε 1`) from `hyperMap f` to `zadehEndograph f` preserving cardinality. -/
theorem scrambledSet_transfer_zadehEndograph (f : C(X, X)) (S : Set (NonemptyCompacts X)) :
    (IsLiYorkeScrambledSet (hyperMap f) S →
      ∃ S' : Set (FuzzyEndograph X), #S' = #S ∧ IsLiYorkeScrambledSet (zadehEndograph f) S') ∧
    (∀ ε, IsUniformLiYorkeScrambledSet (hyperMap f) ε S → ∃ S' : Set (FuzzyEndograph X),
      #S' = #S ∧ IsUniformLiYorkeScrambledSet (zadehEndograph f) (min ε 1) S') ∧
    (IsDC1ScrambledSet (hyperMap f) S →
      ∃ S' : Set (FuzzyEndograph X), #S' = #S ∧ IsDC1ScrambledSet (zadehEndograph f) S') ∧
    (∀ ε, IsUniformDC1ScrambledSet (hyperMap f) ε S → ∃ S' : Set (FuzzyEndograph X),
      #S' = #S ∧ IsUniformDC1ScrambledSet (zadehEndograph f) (min ε 1) S') ∧
    (IsDC1HalfScrambledSet (hyperMap f) S →
      ∃ S' : Set (FuzzyEndograph X), #S' = #S ∧ IsDC1HalfScrambledSet (zadehEndograph f) S') ∧
    (IsUniformDC1HalfScrambledSet (hyperMap f) S → ∃ S' : Set (FuzzyEndograph X),
      #S' = #S ∧ IsUniformDC1HalfScrambledSet (zadehEndograph f) S') ∧
    (IsDC2ScrambledSet (hyperMap f) S →
      ∃ S' : Set (FuzzyEndograph X), #S' = #S ∧ IsDC2ScrambledSet (zadehEndograph f) S') ∧
    (∀ ε, IsUniformDC2ScrambledSet (hyperMap f) ε S → ∃ S' : Set (FuzzyEndograph X),
      #S' = #S ∧ IsUniformDC2ScrambledSet (zadehEndograph f) (min ε 1) S') ∧
    (IsDC2HalfScrambledSet (hyperMap f) S →
      ∃ S' : Set (FuzzyEndograph X), #S' = #S ∧ IsDC2HalfScrambledSet (zadehEndograph f) S') ∧
    (∀ ε c, IsUniformDC2HalfScrambledSet (hyperMap f) ε c S → ∃ S' : Set (FuzzyEndograph X),
      #S' = #S ∧ IsUniformDC2HalfScrambledSet (zadehEndograph f) (min ε 1) c S') :=
  ⟨fun hS ↦ endo_exists_pairwise hS fun K L hp ↦
      let ⟨ε, hm⟩ := isLiYorkePair_iff_exists_modulus.mp hp
      isLiYorkePair_iff_exists_modulus.mpr ⟨min ε 1, isLiYorkeModulusPair_of_dist_eq_min zero_lt_one
        (dist_iterate_zadehEndograph_crisp f K L) hm⟩,
   fun _ hS ↦ let ⟨S', hc, hs⟩ := endo_exists_pairwise hS.2 fun K L hp ↦
      isLiYorkeModulusPair_of_dist_eq_min zero_lt_one (dist_iterate_zadehEndograph_crisp f K L) hp
    ⟨S', hc, lt_min hS.1 zero_lt_one, hs⟩,
   fun hS ↦ endo_exists_pairwise hS fun K L ⟨ε, hm⟩ ↦ ⟨min ε 1,
      isDC1ModulusPair_of_dist_eq_min zero_lt_one (dist_iterate_zadehEndograph_crisp f K L) hm⟩,
   fun _ hS ↦ let ⟨S', hc, hs⟩ := endo_exists_pairwise hS.2 fun K L hp ↦
      isDC1ModulusPair_of_dist_eq_min zero_lt_one (dist_iterate_zadehEndograph_crisp f K L) hp
    ⟨S', hc, lt_min hS.1 zero_lt_one, hs⟩,
   fun hS ↦ endo_exists_pairwise hS fun K L hp ↦
      isDC1HalfPair_of_dist_eq_min zero_lt_one (dist_iterate_zadehEndograph_crisp f K L) hp,
   fun hS ↦ ⟨_, Cardinal.mk_image_eq endoCrisp_inj,
      isUniformDC1HalfScrambledSet_image_of_dist_eq_min zero_lt_one endoCrisp_inj
        (fun K _ L _ _ n ↦ dist_iterate_zadehEndograph_crisp f K L n) hS⟩,
   fun hS ↦ endo_exists_pairwise hS fun K L ⟨ε, hm⟩ ↦ ⟨min ε 1,
      isDC2ModulusPair_of_dist_eq_min zero_lt_one (dist_iterate_zadehEndograph_crisp f K L) hm⟩,
   fun _ hS ↦ let ⟨S', hc, hs⟩ := endo_exists_pairwise hS.2.2 fun K L hp ↦
      isDC2ModulusPair_of_dist_eq_min zero_lt_one (dist_iterate_zadehEndograph_crisp f K L) hp
    ⟨S', hc, lt_min hS.1 zero_lt_one, min_le_right _ _, hs⟩,
   fun hS ↦ endo_exists_pairwise hS fun K L ⟨ε, c, hm⟩ ↦ ⟨min ε 1, c,
      isDC2HalfModulusPair_of_dist_eq_min zero_lt_one (dist_iterate_zadehEndograph_crisp f K L) hm⟩,
   fun _ _ hS ↦ let ⟨S', hc, hs⟩ := endo_exists_pairwise hS.2.2 fun K L hp ↦
      isDC2HalfModulusPair_of_dist_eq_min zero_lt_one (dist_iterate_zadehEndograph_crisp f K L) hp
    ⟨S', hc, lt_min hS.1 zero_lt_one, hS.2.1, hs⟩⟩

private lemma endo_UMLY_pair_of_hyperMap (f : C(X, X)) {ε r : ℝ} {K L : NonemptyCompacts X}
    (hr_pos : 0 < r) (hr : ∀ j ≥ 1, dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L) ≤ r)
    (hKL : IsMeanLiYorkeModulusPair (hyperMap f) ε K L) :
    IsMeanLiYorkeModulusPair (zadehEndograph f) ((ε / (r + 1)) ^ 2) (endoCrisp K)
      (endoCrisp L) := by
  have hDC2 := hKL.isDC2ModulusPair (hyperMap f) hr_pos hr
  have hDC2_endo := isDC2ModulusPair_of_dist_eq_min zero_lt_one
    (dist_iterate_zadehEndograph_crisp f K L) hDC2
  rw [min_eq_left hDC2.2.1] at hDC2_endo
  exact hDC2_endo.isMeanLiYorkeModulusPair (zadehEndograph f) zero_lt_one
    (fun _ _ ↦ distEndograph_le_one _ _)

/-- Transfer of mean Li-Yorke scrambled sets from `hyperMap f` to `zadehEndograph f` under
pairwise bounded iterate distances. -/
theorem exists_isMeanLiYorkeScrambledSet_zadehEndograph (f : C(X, X))
    {S : Set (NonemptyCompacts X)} (hS : IsMeanLiYorkeScrambledSet (hyperMap f) S)
    (hbdd : ∀ K ∈ S, ∀ L ∈ S,
      BddAbove (Set.range fun j : ℕ ↦ dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L))) :
    ∃ S' : Set (FuzzyEndograph X), #S' = #S ∧ IsMeanLiYorkeScrambledSet (zadehEndograph f) S' := by
  refine ⟨endoCrisp '' S, Cardinal.mk_image_eq endoCrisp_inj,
    (image_pairwise_and_uncountable_of_inj endoCrisp_inj fun K hK L hL _ hp ↦ ?_).1 hS⟩
  obtain ⟨ε, hmod⟩ := isMeanLiYorkePair_iff_exists_modulus.mp hp
  obtain ⟨r₀, hr₀⟩ := hbdd K hK L hL
  exact isMeanLiYorkePair_iff_exists_modulus.mpr ⟨(ε / (max r₀ 1 + 1)) ^ 2,
    endo_UMLY_pair_of_hyperMap f (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (fun j _ ↦ (hr₀ ⟨j, rfl⟩).trans (le_max_left _ _)) hmod⟩

/-- Transfer of uniform mean Li-Yorke `ε`-scrambled sets from `hyperMap f` to `zadehEndograph f`
with modulus `(ε / (r + 1)) ^ 2` under uniform iterate bound `r > 0`. -/
theorem exists_isUniformMeanLiYorkeScrambledSet_zadehEndograph (f : C(X, X)) {ε r : ℝ}
    {S : Set (NonemptyCompacts X)} (hr_pos : 0 < r)
    (hS : IsUniformMeanLiYorkeScrambledSet (hyperMap f) ε S)
    (hr : ∀ K ∈ S, ∀ L ∈ S, ∀ j ≥ 1,
      dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L) ≤ r) :
    ∃ S' : Set (FuzzyEndograph X), #S' = #S ∧
      IsUniformMeanLiYorkeScrambledSet (zadehEndograph f) ((ε / (r + 1)) ^ 2) S' :=
  ⟨endoCrisp '' S, Cardinal.mk_image_eq endoCrisp_inj, sq_pos_of_pos (div_pos hS.1 (by linarith)),
    (image_pairwise_and_uncountable_of_inj endoCrisp_inj fun K hK L hL _ hp ↦
      endo_UMLY_pair_of_hyperMap f hr_pos (hr K hK L hL) hp).1 hS.2⟩

/-- Transfer of DC3 scrambled sets from `hyperMap f` to `zadehEndograph f` when each distinct pair
has lower modulus `a < 1`. -/
theorem exists_isDC3ScrambledSet_zadehEndograph (f : C(X, X)) {S : Set (NonemptyCompacts X)}
    (ha : ∀ K ∈ S, ∀ L ∈ S, K ≠ L → ∃ a b, a < 1 ∧ IsDC3ModulusPair (hyperMap f) a b K L) :
    ∃ S' : Set (FuzzyEndograph X), #S' = #S ∧ IsDC3ScrambledSet (zadehEndograph f) S' := by
  refine ⟨endoCrisp '' S, Cardinal.mk_image_eq endoCrisp_inj, ?_⟩
  rintro _ ⟨K, hK, rfl⟩ _ ⟨L, hL, rfl⟩ hne
  obtain ⟨a, b, ha1, hmod⟩ := ha K hK L hL (fun heq ↦ hne (congrArg endoCrisp heq))
  exact ⟨a, min b 1, isDC3ModulusPair_of_dist_eq_min ha1
    (dist_iterate_zadehEndograph_crisp f K L) hmod⟩

/-- Transfer of uniform DC3 `(a, b)`-scrambled sets with `a < 1` from `hyperMap f` to
`zadehEndograph f` with modulus `(a, min b 1)`. -/
theorem exists_isUniformDC3ScrambledSet_zadehEndograph (f : C(X, X)) {a b : ℝ}
    {S : Set (NonemptyCompacts X)} (ha1 : a < 1)
    (hS : IsUniformDC3ScrambledSet (hyperMap f) a b S) :
    ∃ S' : Set (FuzzyEndograph X),
      #S' = #S ∧ IsUniformDC3ScrambledSet (zadehEndograph f) a (min b 1) S' :=
  ⟨endoCrisp '' S, Cardinal.mk_image_eq endoCrisp_inj, hS.1, lt_min hS.2.1 ha1,
    (image_pairwise_and_uncountable_of_inj endoCrisp_inj fun K _ L _ _ hp ↦
      isDC3ModulusPair_of_dist_eq_min ha1
        (dist_iterate_zadehEndograph_crisp f K L) hp).1 hS.2.2⟩

/-! ### Theorem 3.1(f), (g), (h), (i), (j) & Section 1 Proposition: Chaoticity transfers -/

/-- Transfer of all 14 chaoticity notions from `(X, f)` to `(NonemptyCompacts X, hyperMap f)`. -/
theorem chaotic_transfer_hyperMap (f : C(X, X)) :
    (IsLiYorkeChaotic f → IsLiYorkeChaotic (hyperMap f)) ∧
    (IsUniformLiYorkeChaotic f → IsUniformLiYorkeChaotic (hyperMap f)) ∧
    (IsMeanLiYorkeChaotic f → IsMeanLiYorkeChaotic (hyperMap f)) ∧
    (IsUniformMeanLiYorkeChaotic f → IsUniformMeanLiYorkeChaotic (hyperMap f)) ∧
    (IsDC1Chaotic f → IsDC1Chaotic (hyperMap f)) ∧
    (IsUniformDC1Chaotic f → IsUniformDC1Chaotic (hyperMap f)) ∧
    (IsDC1HalfChaotic f → IsDC1HalfChaotic (hyperMap f)) ∧
    (IsUniformDC1HalfChaotic f → IsUniformDC1HalfChaotic (hyperMap f)) ∧
    (IsDC2Chaotic f → IsDC2Chaotic (hyperMap f)) ∧
    (IsUniformDC2Chaotic f → IsUniformDC2Chaotic (hyperMap f)) ∧
    (IsDC2HalfChaotic f → IsDC2HalfChaotic (hyperMap f)) ∧
    (IsUniformDC2HalfChaotic f → IsUniformDC2HalfChaotic (hyperMap f)) ∧
    (IsDC3Chaotic f → IsDC3Chaotic (hyperMap f)) ∧
    (IsUniformDC3Chaotic f → IsUniformDC3Chaotic (hyperMap f)) :=
  exact_chaotic_of_dist singletonCompact_injective (dist_iterate_hyperMap_singletonCompact f)

/-- Transfer of all 14 chaoticity notions from `(NonemptyCompacts X, hyperMap f)` to
`(FuzzySup X, zadehSup f)`, `(FuzzySkorokhod X, zadehSkorokhod f)`, and
`(FuzzySendograph X, zadehSendograph f)`. -/
theorem chaotic_transfer_zadeh_sup_skorokhod_sendograph (f : C(X, X)) :
    (IsLiYorkeChaotic (hyperMap f) → IsLiYorkeChaotic (zadehSup f) ∧
      IsLiYorkeChaotic (zadehSkorokhod f) ∧ IsLiYorkeChaotic (zadehSendograph f)) ∧
    (IsUniformLiYorkeChaotic (hyperMap f) → IsUniformLiYorkeChaotic (zadehSup f) ∧
      IsUniformLiYorkeChaotic (zadehSkorokhod f) ∧ IsUniformLiYorkeChaotic (zadehSendograph f)) ∧
    (IsMeanLiYorkeChaotic (hyperMap f) → IsMeanLiYorkeChaotic (zadehSup f) ∧
      IsMeanLiYorkeChaotic (zadehSkorokhod f) ∧ IsMeanLiYorkeChaotic (zadehSendograph f)) ∧
    (IsUniformMeanLiYorkeChaotic (hyperMap f) → IsUniformMeanLiYorkeChaotic (zadehSup f) ∧
      IsUniformMeanLiYorkeChaotic (zadehSkorokhod f) ∧
      IsUniformMeanLiYorkeChaotic (zadehSendograph f)) ∧
    (IsDC1Chaotic (hyperMap f) → IsDC1Chaotic (zadehSup f) ∧
      IsDC1Chaotic (zadehSkorokhod f) ∧ IsDC1Chaotic (zadehSendograph f)) ∧
    (IsUniformDC1Chaotic (hyperMap f) → IsUniformDC1Chaotic (zadehSup f) ∧
      IsUniformDC1Chaotic (zadehSkorokhod f) ∧ IsUniformDC1Chaotic (zadehSendograph f)) ∧
    (IsDC1HalfChaotic (hyperMap f) → IsDC1HalfChaotic (zadehSup f) ∧
      IsDC1HalfChaotic (zadehSkorokhod f) ∧ IsDC1HalfChaotic (zadehSendograph f)) ∧
    (IsUniformDC1HalfChaotic (hyperMap f) → IsUniformDC1HalfChaotic (zadehSup f) ∧
      IsUniformDC1HalfChaotic (zadehSkorokhod f) ∧ IsUniformDC1HalfChaotic (zadehSendograph f)) ∧
    (IsDC2Chaotic (hyperMap f) → IsDC2Chaotic (zadehSup f) ∧
      IsDC2Chaotic (zadehSkorokhod f) ∧ IsDC2Chaotic (zadehSendograph f)) ∧
    (IsUniformDC2Chaotic (hyperMap f) → IsUniformDC2Chaotic (zadehSup f) ∧
      IsUniformDC2Chaotic (zadehSkorokhod f) ∧ IsUniformDC2Chaotic (zadehSendograph f)) ∧
    (IsDC2HalfChaotic (hyperMap f) → IsDC2HalfChaotic (zadehSup f) ∧
      IsDC2HalfChaotic (zadehSkorokhod f) ∧ IsDC2HalfChaotic (zadehSendograph f)) ∧
    (IsUniformDC2HalfChaotic (hyperMap f) → IsUniformDC2HalfChaotic (zadehSup f) ∧
      IsUniformDC2HalfChaotic (zadehSkorokhod f) ∧ IsUniformDC2HalfChaotic (zadehSendograph f)) ∧
    (IsDC3Chaotic (hyperMap f) → IsDC3Chaotic (zadehSup f) ∧
      IsDC3Chaotic (zadehSkorokhod f) ∧ IsDC3Chaotic (zadehSendograph f)) ∧
    (IsUniformDC3Chaotic (hyperMap f) → IsUniformDC3Chaotic (zadehSup f) ∧
      IsUniformDC3Chaotic (zadehSkorokhod f) ∧ IsUniformDC3Chaotic (zadehSendograph f)) :=
  let c₁ := exact_chaotic_of_dist supCrisp_inj (dist_iterate_zadehSup_crisp f)
  let c₂ := exact_chaotic_of_dist skoCrisp_inj (dist_iterate_zadehSkorokhod_crisp f)
  let c₃ := exact_chaotic_of_dist sendCrisp_inj (dist_iterate_zadehSendograph_crisp f)
  ⟨fun h ↦ ⟨c₁.1 h, c₂.1 h, c₃.1 h⟩, fun h ↦ ⟨c₁.2.1 h, c₂.2.1 h, c₃.2.1 h⟩,
   fun h ↦ ⟨c₁.2.2.1 h, c₂.2.2.1 h, c₃.2.2.1 h⟩, fun h ↦ ⟨c₁.2.2.2.1 h, c₂.2.2.2.1 h, c₃.2.2.2.1 h⟩,
   fun h ↦ ⟨c₁.2.2.2.2.1 h, c₂.2.2.2.2.1 h, c₃.2.2.2.2.1 h⟩,
   fun h ↦ ⟨c₁.2.2.2.2.2.1 h, c₂.2.2.2.2.2.1 h, c₃.2.2.2.2.2.1 h⟩,
   fun h ↦ ⟨c₁.2.2.2.2.2.2.1 h, c₂.2.2.2.2.2.2.1 h, c₃.2.2.2.2.2.2.1 h⟩,
   fun h ↦ ⟨c₁.2.2.2.2.2.2.2.1 h, c₂.2.2.2.2.2.2.2.1 h, c₃.2.2.2.2.2.2.2.1 h⟩,
   fun h ↦ ⟨c₁.2.2.2.2.2.2.2.2.1 h, c₂.2.2.2.2.2.2.2.2.1 h, c₃.2.2.2.2.2.2.2.2.1 h⟩,
   fun h ↦ ⟨c₁.2.2.2.2.2.2.2.2.2.1 h, c₂.2.2.2.2.2.2.2.2.2.1 h, c₃.2.2.2.2.2.2.2.2.2.1 h⟩,
   fun h ↦ ⟨c₁.2.2.2.2.2.2.2.2.2.2.1 h, c₂.2.2.2.2.2.2.2.2.2.2.1 h, c₃.2.2.2.2.2.2.2.2.2.2.1 h⟩,
   fun h ↦ ⟨c₁.2.2.2.2.2.2.2.2.2.2.2.1 h, c₂.2.2.2.2.2.2.2.2.2.2.2.1 h,
     c₃.2.2.2.2.2.2.2.2.2.2.2.1 h⟩,
   fun h ↦ ⟨c₁.2.2.2.2.2.2.2.2.2.2.2.2.1 h, c₂.2.2.2.2.2.2.2.2.2.2.2.2.1 h,
     c₃.2.2.2.2.2.2.2.2.2.2.2.2.1 h⟩,
   fun h ↦ ⟨c₁.2.2.2.2.2.2.2.2.2.2.2.2.2 h, c₂.2.2.2.2.2.2.2.2.2.2.2.2.2 h,
     c₃.2.2.2.2.2.2.2.2.2.2.2.2.2 h⟩⟩

/-- Direct transfer of `IsLiYorkeChaotic` from `f` to `zadehSup f` and `zadehSkorokhod f`. -/
theorem isLiYorkeChaotic_zadehSup_skorokhod_of_base (f : C(X, X)) (h : IsLiYorkeChaotic f) :
    IsLiYorkeChaotic (zadehSup f) ∧ IsLiYorkeChaotic (zadehSkorokhod f) :=
  let h' :=
    (chaotic_transfer_zadeh_sup_skorokhod_sendograph f).1 ((chaotic_transfer_hyperMap f).1 h)
  ⟨h'.1, h'.2.1⟩

/-- Direct transfer of `IsUniformDC1Chaotic` from `f` to `zadehSup f` and `zadehSkorokhod f`. -/
theorem isUniformDC1Chaotic_zadehSup_skorokhod_of_base (f : C(X, X)) (h : IsUniformDC1Chaotic f) :
    IsUniformDC1Chaotic (zadehSup f) ∧ IsUniformDC1Chaotic (zadehSkorokhod f) :=
  let h' := (chaotic_transfer_zadeh_sup_skorokhod_sendograph f).2.2.2.2.2.1
    ((chaotic_transfer_hyperMap f).2.2.2.2.2.1 h)
  ⟨h'.1, h'.2.1⟩

/-- Transfer of `LY`, `DC1`, `DC1½`, `DC2`, and `DC2½` chaoticity (and uniform variants) from
`hyperMap f` to `zadehEndograph f`. -/
theorem chaotic_transfer_zadehEndograph (f : C(X, X)) :
    (IsLiYorkeChaotic (hyperMap f) → IsLiYorkeChaotic (zadehEndograph f)) ∧
    (IsUniformLiYorkeChaotic (hyperMap f) → IsUniformLiYorkeChaotic (zadehEndograph f)) ∧
    (IsDC1Chaotic (hyperMap f) → IsDC1Chaotic (zadehEndograph f)) ∧
    (IsUniformDC1Chaotic (hyperMap f) → IsUniformDC1Chaotic (zadehEndograph f)) ∧
    (IsDC1HalfChaotic (hyperMap f) → IsDC1HalfChaotic (zadehEndograph f)) ∧
    (IsUniformDC1HalfChaotic (hyperMap f) → IsUniformDC1HalfChaotic (zadehEndograph f)) ∧
    (IsDC2Chaotic (hyperMap f) → IsDC2Chaotic (zadehEndograph f)) ∧
    (IsUniformDC2Chaotic (hyperMap f) → IsUniformDC2Chaotic (zadehEndograph f)) ∧
    (IsDC2HalfChaotic (hyperMap f) → IsDC2HalfChaotic (zadehEndograph f)) ∧
    (IsUniformDC2HalfChaotic (hyperMap f) → IsUniformDC2HalfChaotic (zadehEndograph f)) :=
  ⟨fun ⟨S, hc, hs⟩ ↦ let ⟨S', c, s⟩ := (scrambledSet_transfer_zadehEndograph f S).1 hs
      ⟨S', not_countable_of_card_eq c hc, s⟩,
   fun ⟨ε, S, hc, hs⟩ ↦ let ⟨S', c, s⟩ := (scrambledSet_transfer_zadehEndograph f S).2.1 ε hs
      ⟨min ε 1, S', not_countable_of_card_eq c hc, s⟩,
   fun ⟨S, hc, hs⟩ ↦ let ⟨S', c, s⟩ := (scrambledSet_transfer_zadehEndograph f S).2.2.1 hs
      ⟨S', not_countable_of_card_eq c hc, s⟩,
   fun ⟨ε, S, hc, hs⟩ ↦ let ⟨S', c, s⟩ := (scrambledSet_transfer_zadehEndograph f S).2.2.2.1 ε hs
      ⟨min ε 1, S', not_countable_of_card_eq c hc, s⟩,
   fun ⟨S, hc, hs⟩ ↦ let ⟨S', c, s⟩ := (scrambledSet_transfer_zadehEndograph f S).2.2.2.2.1 hs
      ⟨S', not_countable_of_card_eq c hc, s⟩,
   fun ⟨S, hc, hs⟩ ↦ let ⟨S', c, s⟩ := (scrambledSet_transfer_zadehEndograph f S).2.2.2.2.2.1 hs
      ⟨S', not_countable_of_card_eq c hc, s⟩,
   fun ⟨S, hc, hs⟩ ↦ let ⟨S', c, s⟩ := (scrambledSet_transfer_zadehEndograph f S).2.2.2.2.2.2.1 hs
      ⟨S', not_countable_of_card_eq c hc, s⟩,
   fun ⟨ε, S, hc, hs⟩ ↦
      let ⟨S', c, s⟩ := (scrambledSet_transfer_zadehEndograph f S).2.2.2.2.2.2.2.1 ε hs
      ⟨min ε 1, S', not_countable_of_card_eq c hc, s⟩,
   fun ⟨S, hc, hs⟩ ↦
      let ⟨S', c, s⟩ := (scrambledSet_transfer_zadehEndograph f S).2.2.2.2.2.2.2.2.1 hs
      ⟨S', not_countable_of_card_eq c hc, s⟩,
   fun ⟨ε, c, S, hc, hs⟩ ↦
      let ⟨S', k, s⟩ := (scrambledSet_transfer_zadehEndograph f S).2.2.2.2.2.2.2.2.2 ε c hs
      ⟨min ε 1, c, S', not_countable_of_card_eq k hc, s⟩⟩

/-- Equivalence of global boundedness between `NonemptyCompacts X` and `X`. -/
theorem isBounded_univ_nonemptyCompacts_iff :
    Bornology.IsBounded (Set.univ : Set (NonemptyCompacts X)) ↔
      Bornology.IsBounded (Set.univ : Set X) := by
  rw [Metric.isBounded_iff, Metric.isBounded_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun x _ y _ ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ⟨max C 0, fun K _ L _ ↦ ?_⟩⟩
  · exact dist_singletonCompact x y ▸ hC (Set.mem_univ (singletonCompact x))
      (Set.mem_univ (singletonCompact y))
  · refine (dist_nonemptyCompacts_le_iff K L (le_max_right C 0)).mpr ⟨fun x _ ↦ ?_, fun y _ ↦ ?_⟩
    · rcases L.nonempty with ⟨y, hy⟩
      exact ⟨y, hy, (hC (Set.mem_univ x) (Set.mem_univ y)).trans (le_max_left _ _)⟩
    · rcases K.nonempty with ⟨x, hx⟩
      exact ⟨x, hx, (hC (Set.mem_univ y) (Set.mem_univ x)).trans (le_max_left _ _)⟩

/-- Transfer of `IsMeanLiYorkeChaotic` from `hyperMap f` to `zadehEndograph f` when `X` is
bounded. -/
theorem isMeanLiYorkeChaotic_zadehEndograph_of_isBounded (f : C(X, X))
    (hbdd : Bornology.IsBounded (Set.univ : Set X)) (h : IsMeanLiYorkeChaotic (hyperMap f)) :
    IsMeanLiYorkeChaotic (zadehEndograph f) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isBounded_univ_nonemptyCompacts_iff.mpr hbdd)
  obtain ⟨S, hc, hs⟩ := h
  obtain ⟨S', hcard, hs'⟩ := exists_isMeanLiYorkeScrambledSet_zadehEndograph f hs
    (fun K _ L _ ↦ ⟨C, by rintro _ ⟨j, rfl⟩; exact hC (Set.mem_univ _) (Set.mem_univ _)⟩)
  exact ⟨S', not_countable_of_card_eq hcard hc, hs'⟩

/-- Transfer of `IsUniformMeanLiYorkeChaotic` from `hyperMap f` to `zadehEndograph f` when `X`
is bounded. -/
theorem isUniformMeanLiYorkeChaotic_zadehEndograph_of_isBounded (f : C(X, X))
    (hbdd : Bornology.IsBounded (Set.univ : Set X))
    (h : IsUniformMeanLiYorkeChaotic (hyperMap f)) :
    IsUniformMeanLiYorkeChaotic (zadehEndograph f) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isBounded_univ_nonemptyCompacts_iff.mpr hbdd)
  obtain ⟨ε, S, hc, hs⟩ := h
  obtain ⟨S', hcard, hs'⟩ := exists_isUniformMeanLiYorkeScrambledSet_zadehEndograph f
    (lt_of_lt_of_le zero_lt_one (le_max_right C 1)) hs
    (fun K _ L _ j _ ↦ (hC (Set.mem_univ _) (Set.mem_univ _)).trans (le_max_left _ _))
  exact ⟨(ε / (max C 1 + 1)) ^ 2, S', not_countable_of_card_eq hcard hc, hs'⟩

/-- Equivalence of extended diameter `≤ 1` between `NonemptyCompacts X` and `X`. -/
theorem ediam_univ_nonemptyCompacts_le_one_iff :
    Metric.ediam (Set.univ : Set (NonemptyCompacts X)) ≤ 1 ↔
      Metric.ediam (Set.univ : Set X) ≤ 1 := by
  rw [Metric.ediam_le_iff, Metric.ediam_le_iff]
  refine ⟨fun h x _ y _ ↦ ?_, fun h K _ L _ ↦ ?_⟩
  · simpa only [isometry_singletonCompact.edist_eq] using
      h (singletonCompact x) (Set.mem_univ _) (singletonCompact y) (Set.mem_univ _)
  · rw [edist_dist, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((dist_nonemptyCompacts_le_iff K L zero_le_one).mpr
      ⟨fun x _ ↦ ?_, fun y _ ↦ ?_⟩)
    · rcases L.nonempty with ⟨y, hy⟩
      refine ⟨y, hy, (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ?_⟩
      simpa [edist_dist, ENNReal.ofReal_one] using h x (Set.mem_univ x) y (Set.mem_univ y)
    · rcases K.nonempty with ⟨x, hx⟩
      refine ⟨x, hx, (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ?_⟩
      simpa [edist_dist, ENNReal.ofReal_one] using h y (Set.mem_univ y) x (Set.mem_univ x)

private lemma dc3_lt_one_of_ediam_le_one (f : C(X, X))
    (hed : Metric.ediam (Set.univ : Set X) ≤ 1) {K L : NonemptyCompacts X} {a b : ℝ}
    (h : IsDC3ModulusPair (hyperMap f) a b K L) : a < 1 := by
  have hedK := Metric.ediam_le_iff.mp (ediam_univ_nonemptyCompacts_le_one_iff.mpr hed)
  by_contra! ha1
  let δ : ℝ := (a + b) / 2
  have haδ : a < δ := by dsimp [δ]; linarith [h.2.1]
  have hδb : δ < b := by dsimp [δ]; linarith [h.2.1]
  have hset : ∀ j : ℕ, dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L) < δ := fun j ↦ by
    have hle : edist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L) ≤ 1 :=
      hedK _ (Set.mem_univ _) _ (Set.mem_univ _)
    rw [edist_dist, ← ENNReal.ofReal_one] at hle
    exact ((ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle).trans_lt (ha1.trans_lt haδ)
  have hlow : lowerDistFun (hyperMap f) K L δ = 1 := by
    rw [lowerDistFun_def, show {j : ℕ | 1 ≤ j ∧ dist ((⇑(hyperMap f))^[j] K)
        ((⇑(hyperMap f))^[j] L) < δ} = Set.Ici 1 from by ext j; simp [hset j],
      lowerNaturalDensity_Ici_one]
  have hupp : upperDistFun (hyperMap f) K L δ = 1 := by
    rw [upperDistFun_def, show {j : ℕ | 1 ≤ j ∧ dist ((⇑(hyperMap f))^[j] K)
        ((⇑(hyperMap f))^[j] L) < δ} = Set.Ici 1 from by ext j; simp [hset j],
      upperNaturalDensity_Ici_one]
  linarith [h.2.2 δ haδ hδb]

/-- Transfer of `IsDC3Chaotic` from `hyperMap f` to `zadehEndograph f` when
`Metric.ediam Set.univ ≤ 1`. -/
theorem isDC3Chaotic_zadehEndograph_of_ediam_le_one (f : C(X, X))
    (hed : Metric.ediam (Set.univ : Set X) ≤ 1) (h : IsDC3Chaotic (hyperMap f)) :
    IsDC3Chaotic (zadehEndograph f) := by
  obtain ⟨S, hc, hs⟩ := h
  obtain ⟨S', hcard, hs'⟩ := exists_isDC3ScrambledSet_zadehEndograph f fun K hK L hL hne ↦
    let ⟨a, b, hmod⟩ := hs hK hL hne; ⟨a, b, dc3_lt_one_of_ediam_le_one f hed hmod, hmod⟩
  exact ⟨S', not_countable_of_card_eq hcard hc, hs'⟩

/-- Transfer of `IsUniformDC3Chaotic` from `hyperMap f` to `zadehEndograph f` when
`Metric.ediam Set.univ ≤ 1`. -/
theorem isUniformDC3Chaotic_zadehEndograph_of_ediam_le_one (f : C(X, X))
    (hed : Metric.ediam (Set.univ : Set X) ≤ 1) (h : IsUniformDC3Chaotic (hyperMap f)) :
    IsUniformDC3Chaotic (zadehEndograph f) := by
  obtain ⟨a, b, S, hc, hs⟩ := h
  have hneS : S.Nontrivial := by
    by_contra hsub; rw [Set.not_nontrivial_iff] at hsub; exact hc hsub.countable
  obtain ⟨K, hK, L, hL, hKL⟩ := hneS
  obtain ⟨S', hcard, hs'⟩ := exists_isUniformDC3ScrambledSet_zadehEndograph f
    (dc3_lt_one_of_ediam_le_one f hed (hs.2.2 hK hL hKL)) hs
  exact ⟨a, min b 1, S', not_countable_of_card_eq hcard hc, hs'⟩

end Theorem31

end Papers.arxiv_2510_20240
