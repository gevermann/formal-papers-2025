module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaresh Mahato, Sampad Das, and Manasi
   Mandal, "A Study of S-primary Ideals in Commutative Semirings", arXiv:2512.24800,
   https://arxiv.org/abs/2512.24800v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24800.Defs
public import TauCeti.RingTheory.GrothendieckRing
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.Ideal

/-!
# `S`-Noetherian Semirings, Grothendieck Ring Bridge, and `S`-`k`-Primary Decomposition

Characterizations of `S`-Noetherian semirings via `S`-stationary ascending chains and
`S`-maximal elements (`isSNoetherian_tfae`, `IsSNoetherian.forall_isSMaximalIn`,
`isSNoetherian_iff_forall_isSMaximalIn_of_comm`), the Grothendieck ring bridge for additively
cancellative yoked commutative semirings (`GrothendieckRing`), the `S`-`k`-primary property of
`S`-`k`-irreducible ideals (`IsSKIrreducible.isSKPrimary`), existence of `S`-`k`-irreducible and
`S`-`k`-primary decompositions (`exists_finset_isSKIrreducible_inf_eq`,
`exists_finset_isSKPrimary_inf_eq`), and radical decomposition into `S`-(`k`-)prime ideals
(`exists_finset_isSKPrime_inf_eq_radical`, `exists_finset_isSPrime_inf_eq_radical`).

The first three decomposition results (`IsSKIrreducible.isSKPrimary`,
`exists_finset_isSKPrimary_inf_eq`, and `exists_finset_isSKPrime_inf_eq_radical`) hold for all
additively cancellative, yoked, commutative `S`-Noetherian semirings, generalizing the paper's
`IsZerosumfree` setting (`[IsZerosumfree R]` is unused and omitted via `omit [IsZerosumfree R] in`,
while the `ℕ` witnesses satisfy all paper hypotheses including `IsZerosumfree ℕ`). Moreover,
`exists_finset_isSPrime_inf_eq_radical` (`Corollary`, `main.tex:265–267`) holds unconditionally for
every commutative `S`-Noetherian semiring without `[IsCancelAdd R]`, `[IsZerosumfree R]`, or
`[IsYoked R]`. Counterexamples for Lemma 1, the line 218 proof gap, and the non-cancellative
Existence Theorem live in `Counterexamples.lean`.

## Main declarations

* `IsSNoetherian.forall_isSStationary`, `isSNoetherian_of_forall_isSMaximalIn`,
  `IsSNoetherian.forall_isSMaximalIn`, `isSNoetherian_iff_forall_isSMaximalIn_of_comm`,
  `isSNoetherian_tfae`, `isSNoetherian_iff_forall_isSStationary`,
  `isSNoetherian_iff_forall_isSMaximalIn`.
* `GrothendieckRing`, `GrothendieckRing.of`, `GrothendieckRing.of_injective`,
  `GrothendieckRing.mem_range_or_neg_mem_range`, `GrothendieckRing.subtractiveIdealOrderIso`,
  `GrothendieckRing.isSNoetherian_map`, `GrothendieckRing.isSKIrreducible_iff_map`,
  `GrothendieckRing.isSKPrimary_iff_map`.
* `IsSKIrreducible.isSKPrimary`, `isSKIrreducible_isSKPrimary_witness_nat`.
* `exists_finset_isSKIrreducible_inf_eq`, `exists_finset_isSKPrimary_inf_eq`,
  `exists_finset_isSKPrimary_witness_nat`, `exists_finset_isSKPrime_inf_eq_radical`,
  `exists_finset_isSPrime_inf_eq_radical`.

## Source correspondence

* `arXiv:2512.24800` (`main.tex`):
  - Lemma 1 (`\label{1}`, lines 159–170): `IsSNoetherian.forall_isSStationary`,
    `isSNoetherian_of_forall_isSMaximalIn`, `IsSNoetherian.forall_isSMaximalIn`,
    `isSNoetherian_iff_forall_isSMaximalIn_of_comm`, `isSNoetherian_tfae`,
    `isSNoetherian_iff_forall_isSStationary`, `isSNoetherian_iff_forall_isSMaximalIn`.
  - Theorem 2 (`\label{2}`, lines 198–200): `IsSKIrreducible.isSKPrimary`,
    `isSKIrreducible_isSKPrimary_witness_nat`.
  - Theorem (Existence of `S`-`k`-primary decomposition, lines 242–259):
    `exists_finset_isSKIrreducible_inf_eq`, `exists_finset_isSKPrimary_inf_eq`,
    `exists_finset_isSKPrimary_witness_nat`.
  - Corollary (lines 265–267): `exists_finset_isSKPrime_inf_eq_radical`,
    `exists_finset_isSPrime_inf_eq_radical`.
  - Counterexamples (`Papers/arxiv_2512_24800/Counterexamples.lean`):
    `exists_forall_isSStationary_not_isSNoetherian`,
    `exists_not_subtractiveClosure_inf_eq_of_isYoked`,
    `not_exists_finset_isSKPrimary_inf_eq_of_not_isCancelAdd`.

## Formalization notes

* Lemma 1 (lines 159–170): `(1) → (2)` and `(3) → (1)` hold for every semiring `R` and
  submonoid `S`, and for every commutative semiring `R`, `(1) → (3)` and `(1) ↔ (3)` hold
  unconditionally without countability (`IsSNoetherian.forall_isSMaximalIn`,
  `isSNoetherian_iff_forall_isSMaximalIn_of_comm`) via localization at `S`. For general
  semirings, `(2) → (3)` uses an enumeration of `ℕ × ℕ × S` (`[Countable S]`) because the
  single-step uniform selection in `main.tex:185` fails in general
  (`not_exists_uniform_ideal_of_not_isSMaximalIn_mvPolynomial` in `Defs.lean`), and for
  uncountable `S` the `(2) → (1)` and `(2) → (3)` implications fail even over commutative rings
  (`exists_forall_isSStationary_not_isSNoetherian` in `Counterexamples.lean`).
* Theorem 2 proof (line 218): `k`-closure does not distribute over intersections in general
  additively cancellative, zerosumfree, yoked commutative semirings
  (`exists_not_subtractiveClosure_inf_eq_of_isYoked` in `Counterexamples.lean`), and
  `s * (I ⊓ J) ⊆ A` need not imply `s * (I.subtractiveClosure ⊓ J.subtractiveClosure) ⊆ A`;
  Theorem 2 and the existence decompositions are proved instead via the Grothendieck ring bridge
  (`GrothendieckRing`), maximum colon ideals, and localization.
* `IsZerosumfree` generalization and necessity of standing hypotheses (lines 198–200, 242–267):
  `IsSKIrreducible.isSKPrimary`, `exists_finset_isSKPrimary_inf_eq`, and
  `exists_finset_isSKPrime_inf_eq_radical` hold for all additively cancellative, yoked, commutative
  `S`-Noetherian semirings, generalizing the paper's `IsZerosumfree` setting (`[IsZerosumfree R]`
  is unused and omitted via `omit [IsZerosumfree R] in`, while the `ℕ` witnesses
  `isSKIrreducible_isSKPrimary_witness_nat` and `exists_finset_isSKPrimary_witness_nat` satisfy
  all paper hypotheses including `IsZerosumfree ℕ`). Conversely, the Existence Theorem
  (`main.tex:242–244`) fails without additive cancellation and yokedness even for a finite
  zerosumfree commutative semiring (`not_exists_finset_isSKPrimary_inf_eq_of_not_isCancelAdd` in
  `Counterexamples.lean`), whereas `exists_finset_isSPrime_inf_eq_radical` (`Corollary`,
  `main.tex:265–267`) holds unconditionally for every commutative `S`-Noetherian semiring without
  `[IsCancelAdd R]`, `[IsZerosumfree R]`, or `[IsYoked R]`.
-/

@[expose] public section

namespace Papers.arxiv_2512_24800

open _root_.Ideal

private lemma isNoetherianRing_localization_of_isSNoetherian {R' : Type*} [CommSemiring R']
    {S' : Submonoid R'} [IsSNoetherian R' S'] :
    IsNoetherianRing (Localization S') := by
  refine ⟨fun J ↦ ?_⟩
  let φ : R' →+* Localization S' := algebraMap R' (Localization S')
  obtain ⟨s, hs, I₀, hI₀fg, hI₀, hmul⟩ :=
    @IsSNoetherian.sFinite R' _ S' _ (Ideal.comap φ J)
  rcases hI₀fg with ⟨t, rfl⟩
  classical
  refine ⟨t.image φ, le_antisymm (span_le.mpr ?_) fun y hy ↦ ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨g, hg, rfl⟩
    exact hI₀ (subset_span hg)
  · obtain ⟨⟨x, u⟩, hy_eq⟩ := IsLocalization.mk'_surjective S' y
    have hxu : φ x ∈ J := by
      have hmul_u : φ u.1 * y = φ x := by
        rw [← hy_eq]
        exact IsLocalization.mk'_spec' (Localization S') x u
      rw [← hmul_u]
      exact J.smul_mem (φ u.1) hy
    have hsx : s * x ∈ span (t : Set R') := hmul x hxu
    have hmap_mem : φ (s * x) ∈ span ((t.image φ : Finset (Localization S')) : Set _) := by
      rw [Finset.coe_image, ← map_span]
      exact mem_map_of_mem φ hsx
    obtain ⟨us, hus⟩ := IsLocalization.map_units (Localization S') ⟨s, hs⟩
    obtain ⟨uu, huu⟩ := IsLocalization.map_units (Localization S') u
    have hus' : (us : Localization S') = φ s := hus
    have huu' : (uu : Localization S') = φ u.1 := huu
    have hy_repr : y = (↑us⁻¹ * ↑uu⁻¹ : Localization S') * φ (s * x) := by
      have h1 : (↑us⁻¹ : Localization S') * ↑us = 1 := us.inv_mul
      have h2 : ↑uu * IsLocalization.mk' (Localization S') (1 : R') u = 1 := by
        rw [huu']
        exact (IsLocalization.mk'_spec' (Localization S') (1 : R') u).trans (map_one _)
      calc y
          = IsLocalization.mk' (Localization S') x u := hy_eq.symm
        _ = φ x * IsLocalization.mk' (Localization S') 1 u :=
              IsLocalization.mk'_eq_mul_mk'_one x u
        _ = (↑us⁻¹ * ↑us) * φ x * (IsLocalization.mk' (Localization S') 1 u * (↑uu * ↑uu⁻¹)) := by
              rw [h1, one_mul, uu.mul_inv, mul_one]
        _ = (↑us⁻¹ * ↑uu⁻¹) * (↑us * φ x) *
              (↑uu * IsLocalization.mk' (Localization S') 1 u) := by ring
        _ = (↑us⁻¹ * ↑uu⁻¹) * (↑us * φ x) := by rw [h2, mul_one]
        _ = (↑us⁻¹ * ↑uu⁻¹) * φ (s * x) := by rw [map_mul, hus']
    rw [hy_repr]
    exact Ideal.mul_mem_left _ _ hmap_mem

/-! ### Lemma 1: Characterizations of `S`-Noetherian semirings -/

section Lemma1

variable {R : Type*} [Semiring R]

/-- **(1) → (2) of Lemma 1**: In an `S`-Noetherian semiring, every ascending chain of ideals is
`S`-stationary. -/
theorem IsSNoetherian.forall_isSStationary {S : Submonoid R} [IsSNoetherian R S]
    (f : ℕ →o Ideal R) : IsSStationary S f := by
  classical
  obtain ⟨s, hs, J, ⟨t, rfl⟩, hJle, hmul⟩ :=
    @IsSNoetherian.sFinite R _ S _ (⨆ n, f n)
  have hmem : ∀ x : t, ∃ n : ℕ, (x : R) ∈ f n := fun x ↦
    (Submodule.mem_iSup_of_directed f f.monotone.directed_le).mp (hJle (subset_span x.2))
  choose idx hidx using hmem
  let N : ℕ := t.attach.sup idx
  refine ⟨N, s, hs, fun k hk x hx ↦ ?_⟩
  have hspan : span (t : Set R) ≤ f N := span_le.mpr fun y hy ↦
    f.monotone (Finset.le_sup (Finset.mem_attach t ⟨y, hy⟩)) (hidx ⟨y, hy⟩)
  exact hspan (hmul x (Submodule.mem_iSup_of_directed f f.monotone.directed_le |>.mpr ⟨k, hx⟩))

/-- **(3) → (1) of Lemma 1**: If every nonempty collection of ideals has an `S`-maximal element,
then `R` is `S`-Noetherian. -/
theorem isSNoetherian_of_forall_isSMaximalIn (S : Submonoid R)
    (hmax : ∀ F : Set (Ideal R), F.Nonempty → ∃ M ∈ F, IsSMaximalIn M S F) :
    IsSNoetherian R S := by
  refine ⟨fun I ↦ ?_⟩
  let G : Set (Ideal R) := {J : Ideal R | J.FG ∧ J ≤ I}
  have hGne : G.Nonempty := ⟨⊥, Submodule.fg_bot, bot_le⟩
  obtain ⟨J, hJG, -, s, hs, hJmax⟩ := hmax G hGne
  rw [Set.mem_ofPred_eq] at hJG
  rcases hJG with ⟨⟨t₁, rfl⟩, hJI⟩
  refine ⟨s, hs, span (t₁ : Set R), ⟨t₁, rfl⟩, hJI, fun x hxI ↦ ?_⟩
  by_contra hnot
  classical
  let J' : Ideal R := span (t₁ : Set R) ⊔ span {x}
  have hJ'FG : J'.FG := ⟨insert x t₁, by rw [Finset.coe_insert, span_insert, sup_comm]⟩
  have hJ'G : J' ∈ G := ⟨hJ'FG, sup_le hJI ((span_singleton_le_iff_mem I).mpr hxI)⟩
  exact hnot (hJmax J' hJ'G le_sup_left x
    (Submodule.mem_sup_right (mem_span_singleton_self x)))

private lemma forall_isSMaximalIn_of_forall_isSStationary {S : Submonoid R} [Countable S]
    (hstat : ∀ f : ℕ →o Ideal R, IsSStationary S f)
    (F : Set (Ideal R)) (hFne : F.Nonempty) : ∃ M ∈ F, IsSMaximalIn M S F := by
  by_contra hno
  push Not at hno
  have hstep : ∀ M ∈ F, ∀ s ∈ S, ∃ I ∈ F, M ≤ I ∧ ¬ ∀ x ∈ I, s * x ∈ M := by
    intro M hM s hs
    have hM' := hno M hM
    simp only [isSMaximalIn_iff, hM, true_and, not_exists, not_and, not_forall] at hM'
    obtain ⟨I, hIF, hMI, x, hxI, hsx⟩ := hM' s hs
    exact ⟨I, hIF, hMI, fun hall ↦ hsx (hall x hxI)⟩
  let enc : Encodable (ℕ × ℕ × S) := Encodable.ofCountable (ℕ × ℕ × S)
  let next : {M : Ideal R // M ∈ F} → ℕ → {M : Ideal R // M ∈ F} := fun M n ↦
    match enc.decode n with
    | some (_, _, s) =>
      let h := hstep M.1 M.2 s.1 s.2
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    | none => M
  obtain ⟨I₀, hI₀⟩ := hFne
  let seq : ℕ → {M : Ideal R // M ∈ F} := Nat.rec ⟨I₀, hI₀⟩ fun n acc ↦ next acc n
  have hmono_succ : ∀ n : ℕ, (seq n).1 ≤ (seq (n + 1)).1 := by
    intro n
    change (seq n).1 ≤ (next (seq n) n).1
    dsimp only [next]
    cases enc.decode n with
    | none => exact le_rfl
    | some p => exact (Classical.choose_spec (hstep (seq n).1 (seq n).2 p.2.2.1 p.2.2.2)).2.1
  let f : ℕ →o Ideal R := ⟨fun n ↦ (seq n).1, monotone_nat_of_le_succ hmono_succ⟩
  obtain ⟨k, s, hs, hfk⟩ := hstat f
  let inj : Fin (k + 2) → Fin (k + 1) := fun j ↦
    ⟨enc.encode (k, j.1, ⟨s, hs⟩), by
      by_contra hge
      have hk_le : k ≤ enc.encode (k, j.1, ⟨s, hs⟩) := by omega
      let n := enc.encode (k, j.1, ⟨s, hs⟩)
      have hdec : enc.decode n = some (k, j.1, ⟨s, hs⟩) := enc.encodek _
      have hspec := Classical.choose_spec (hstep (seq n).1 (seq n).2 s hs)
      have hnext : (seq (n + 1)).1 = Classical.choose (hstep (seq n).1 (seq n).2 s hs) := by
        change (next (seq n) n).1 = _
        simp only [next, hdec]
      exact hspec.2.2 fun x hx ↦
        f.monotone hk_le (hfk (n + 1) (by omega) x (by
          change x ∈ (seq (n + 1)).1
          rw [hnext]
          exact hx))⟩
  obtain ⟨j₁, j₂, hjne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt inj (by simp)
  have henc := enc.encode_injective (Fin.ext_iff.mp heq)
  exact hjne (Fin.ext (Prod.mk.inj (Prod.mk.inj henc).2).1)

end Lemma1

section Lemma1TFAE

variable {R : Type*} [Semiring R]

/-- **Lemma 1**: For a semiring `R` and countable submonoid `S`, `S`-Noetherianity,
`S`-stationarity of all ascending chains of ideals, and existence of `S`-maximal elements in every
nonempty family of ideals are equivalent. -/
theorem isSNoetherian_tfae (S : Submonoid R) [Countable S] :
    List.TFAE [IsSNoetherian R S,
      ∀ f : ℕ →o Ideal R, IsSStationary S f,
      ∀ F : Set (Ideal R), F.Nonempty → ∃ M ∈ F, IsSMaximalIn M S F] := by
  tfae_have 1 → 2 := fun h f ↦ @IsSNoetherian.forall_isSStationary R _ S h f
  tfae_have 2 → 3 := fun h F hF ↦ forall_isSMaximalIn_of_forall_isSStationary h F hF
  tfae_have 3 → 1 := fun h ↦ isSNoetherian_of_forall_isSMaximalIn S h
  tfae_finish

/-- Equivalence between `S`-Noetherianity and `S`-stationarity of all ascending chains. -/
theorem isSNoetherian_iff_forall_isSStationary (S : Submonoid R) [Countable S] :
    IsSNoetherian R S ↔ ∀ f : ℕ →o Ideal R, IsSStationary S f :=
  (isSNoetherian_tfae S).out 1 2

/-- Equivalence between `S`-Noetherianity and existence of `S`-maximal ideals in nonempty
collections. -/
theorem isSNoetherian_iff_forall_isSMaximalIn (S : Submonoid R) [Countable S] :
    IsSNoetherian R S ↔ ∀ F : Set (Ideal R), F.Nonempty → ∃ M ∈ F, IsSMaximalIn M S F :=
  (isSNoetherian_tfae S).out 1 3

end Lemma1TFAE

section Lemma1Comm

/-- **Unconditional (1) → (3) of Lemma 1 for commutative semirings**: In any
`S`-Noetherian commutative semiring (without countability of `S`), every nonempty family of ideals
contains an `S`-maximal element. -/
theorem IsSNoetherian.forall_isSMaximalIn {R : Type*} [CommSemiring R] {S : Submonoid R}
    [IsSNoetherian R S] (F : Set (Ideal R)) (hFne : F.Nonempty) :
    ∃ M ∈ F, IsSMaximalIn M S F := by
  classical
  let φ : R →+* Localization S := algebraMap R (Localization S)
  have : IsNoetherianRing (Localization S) := isNoetherianRing_localization_of_isSNoetherian
  let G : Set (Ideal (Localization S)) := {J : Ideal (Localization S) | ∃ I ∈ F, I.map φ = J}
  obtain ⟨I₀, hI₀⟩ := hFne
  have hGne : G.Nonempty := ⟨I₀.map φ, I₀, hI₀, rfl⟩
  obtain ⟨Jmax, hJmaxG, hJmax⟩ := WellFounded.has_min wellFounded_gt G hGne
  obtain ⟨M, hMF, hMmap⟩ := hJmaxG
  let C : Ideal R := Jmax.comap φ
  obtain ⟨s, hs, K, ⟨u, rfl⟩, hKC, hmul⟩ := @IsSNoetherian.sFinite R _ S _ C
  have hg_mem : ∀ g : u, ∃ sg : S, sg.1 * g.1 ∈ M := by
    intro g
    have hgJ : φ g.1 ∈ M.map φ := hMmap.symm ▸ hKC (subset_span g.2)
    rw [IsLocalization.mem_map_algebraMap_iff S (Localization S)] at hgJ
    obtain ⟨⟨x, v⟩, hxv⟩ := hgJ
    have h1 : φ (g.1 * v.1) = φ x.1 := by
      rw [map_mul]
      exact hxv
    obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists S (Localization S)).mp h1
    refine ⟨w * v, ?_⟩
    have heq : (w * v).1 * g.1 = w.1 * x.1 := by
      calc (w * v).1 * g.1 = w.1 * (g.1 * v.1) := by simp [Submonoid.coe_mul]; ring
        _ = w.1 * x.1 := hw
    rw [heq]
    exact M.mul_mem_left w.1 x.2
  choose sg hsg using hg_mem
  let prod_sg : S := u.attach.prod sg
  have hspan_M : ∀ y ∈ span (u : Set R), prod_sg.1 * y ∈ M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem sg (Finset.mem_attach u ⟨g, hg⟩)
      have hc' : prod_sg.1 = (sg ⟨g, hg⟩).1 * c.1 := by
        simpa only [Submonoid.coe_mul] using congrArg Subtype.val hc
      have heq : prod_sg.1 * g = c.1 * ((sg ⟨g, hg⟩).1 * g) := by
        rw [hc']
        ring
      rw [heq]
      exact M.mul_mem_left c.1 (hsg ⟨g, hg⟩)
    | zero =>
      rw [mul_zero]
      exact M.zero_mem
    | add a b _ _ iha ihb =>
      rw [mul_add]
      exact M.add_mem iha ihb
    | smul r a _ iha =>
      rw [smul_eq_mul, mul_left_comm]
      exact M.mul_mem_left r iha
  refine ⟨M, hMF, hMF, s * prod_sg.1, S.mul_mem hs prod_sg.2, fun I hIF hMI x hxI ↦ ?_⟩
  have hle_map : Jmax ≤ I.map φ := hMmap ▸ map_mono hMI
  have heq_map : I.map φ = Jmax :=
    ((eq_or_lt_of_le hle_map).resolve_right (hJmax (I.map φ) ⟨I, hIF, rfl⟩)).symm
  have hxC : x ∈ C := by
    change φ x ∈ Jmax
    rw [← heq_map]
    exact mem_map_of_mem φ hxI
  have heq_mul : (s * prod_sg.1) * x = prod_sg.1 * (s * x) := by ring
  rw [heq_mul]
  exact hspan_M (s * x) (hmul x hxC)

/-- **Unconditional (1) ↔ (3) of Lemma 1 for commutative semirings**: A commutative
semiring `R` is `S`-Noetherian (for any submonoid `S`, without countability) if and only if every
nonempty collection of ideals of `R` has an `S`-maximal element. -/
theorem isSNoetherian_iff_forall_isSMaximalIn_of_comm (R : Type*) [CommSemiring R]
    (S : Submonoid R) :
    IsSNoetherian R S ↔ ∀ F : Set (Ideal R), F.Nonempty → ∃ M ∈ F, IsSMaximalIn M S F :=
  ⟨fun h F hFne ↦ @IsSNoetherian.forall_isSMaximalIn R _ S h F hFne,
    isSNoetherian_of_forall_isSMaximalIn S⟩

end Lemma1Comm

/-! ### Grothendieck ring bridge for additively cancellative yoked commutative semirings -/

section GrothendieckRingBridge

/-- The Grothendieck ring of a commutative semiring `R`, constructed on the underlying
Grothendieck additive group `Algebra.GrothendieckAddGroup R`. -/
abbrev GrothendieckRing (R : Type*) [CommSemiring R] : Type _ :=
  Algebra.GrothendieckAddGroup R

namespace GrothendieckRing

section CommSemiringInst

variable {R : Type*} [CommSemiring R]

/-- Canonical semiring homomorphism from `R` into `GrothendieckRing R`. -/
noncomputable abbrev of : R →+* GrothendieckRing R :=
  Algebra.GrothendieckAddGroup.ofRingHom

/-- Definitional characterization of `GrothendieckRing.of` on elements. -/
theorem of_def (x : R) : of x = Algebra.GrothendieckAddGroup.of x :=
  Algebra.GrothendieckAddGroup.ofRingHom_apply x

/-- Simplification characterization of `GrothendieckRing.of` on elements. -/
@[simp, grind =]
theorem of_apply (x : R) : of x = Algebra.GrothendieckAddGroup.of x :=
  Algebra.GrothendieckAddGroup.ofRingHom_apply x

/-- When `R` is additively cancellative, `GrothendieckRing.of` is injective. -/
theorem of_injective [IsCancelAdd R] : Function.Injective (of : R →+* GrothendieckRing R) := by
  rw [Algebra.GrothendieckAddGroup.coe_ofRingHom]
  exact Algebra.GrothendieckAddGroup.of_injective

end CommSemiringInst

section YokedBridge

variable {R : Type*} [CommSemiring R] [IsCancelAdd R] [IsYoked R]

omit [IsCancelAdd R] in
/-- In an additively cancellative yoked commutative semiring `R`, every element `z` of
`GrothendieckRing R` is either of the form `of c` or `-of c` for some `c : R`. -/
theorem mem_range_or_neg_mem_range (z : GrothendieckRing R) :
    z ∈ Set.range (of : R →+* GrothendieckRing R) ∨
      -z ∈ Set.range (of : R →+* GrothendieckRing R) := by
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of z
  rcases IsYoked.add_yoked a b with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine Or.inr ⟨c, ?_⟩
    have hof : (of : R →+* GrothendieckRing R) a + of c = of b := by rw [← map_add, hc]
    rw [← of_apply a, ← of_apply b, neg_sub, eq_sub_iff_add_eq, add_comm]
    exact hof
  · refine Or.inl ⟨c, ?_⟩
    have hof : (of : R →+* GrothendieckRing R) b + of c = of a := by rw [← map_add, hc]
    rw [← of_apply a, ← of_apply b, eq_sub_iff_add_eq, add_comm]
    exact hof

private def mapDiffIdeal (I : Ideal R) : Ideal (GrothendieckRing R) where
  carrier := {z : GrothendieckRing R | ∃ x ∈ I, ∃ y ∈ I, z = of x - of y}
  zero_mem' := ⟨0, I.zero_mem, 0, I.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
    refine ⟨x₁ + x₂, I.add_mem hx₁ hx₂, y₁ + y₂, I.add_mem hy₁ hy₂, ?_⟩
    simp only [map_add]
    abel
  smul_mem' := by
    rintro z _ ⟨x, hx, y, hy, rfl⟩
    rcases mem_range_or_neg_mem_range z with ⟨r, rfl⟩ | ⟨r, hr⟩
    · refine ⟨r * x, I.mul_mem_left r hx, r * y, I.mul_mem_left r hy, ?_⟩
      change of r * (of x - of y) = of (r * x) - of (r * y)
      rw [mul_sub, ← map_mul, ← map_mul]
    · have hz : z = -of r := by rw [← neg_neg z, ← hr]
      refine ⟨r * y, I.mul_mem_left r hy, r * x, I.mul_mem_left r hx, ?_⟩
      change z * (of x - of y) = of (r * y) - of (r * x)
      rw [hz, neg_mul, mul_sub, ← map_mul, ← map_mul, neg_sub]

omit [IsCancelAdd R] in
/-- Over an additively cancellative yoked commutative semiring `R`, every element of
`I.map GrothendieckRing.of` has the form `of x - of y` with `x, y ∈ I`. -/
theorem mem_map_iff_exists_sub {I : Ideal R} {z : GrothendieckRing R} :
    z ∈ I.map (of : R →+* GrothendieckRing R) ↔ ∃ x ∈ I, ∃ y ∈ I, z = of x - of y := by
  have heq : I.map (of : R →+* GrothendieckRing R) = mapDiffIdeal I := by
    refine le_antisymm (map_le_iff_le_comap.mpr fun x hx ↦ ?_) ?_
    · exact ⟨x, hx, 0, I.zero_mem, by simp⟩
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Submodule.sub_mem _ (mem_map_of_mem of hx) (mem_map_of_mem of hy)
  exact SetLike.ext_iff.mp heq z

/-- Contraction after extension along `GrothendieckRing.of` recovers any subtractive ideal
`I` of `R`. -/
theorem comap_map_of_isSubtractive {I : Ideal R} (hI : I.IsSubtractive) :
    (I.map (of : R →+* GrothendieckRing R)).comap of = I := by
  refine le_antisymm (fun a ha ↦ ?_) le_comap_map
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_map_iff_exists_sub.mp ha
  have hsum : (of : R →+* GrothendieckRing R) (a + y) = of x := by
    rw [map_add, hxy, sub_add_cancel]
  exact hI.mem_of_add_mem (of_injective hsum ▸ hx) hy

omit [IsCancelAdd R] in
/-- Extension after contraction along `GrothendieckRing.of` recovers every ideal `J` of
`GrothendieckRing R`. -/
theorem map_comap_eq (J : Ideal (GrothendieckRing R)) :
    (J.comap (of : R →+* GrothendieckRing R)).map of = J := by
  refine le_antisymm map_comap_le fun z hz ↦ ?_
  rcases mem_range_or_neg_mem_range z with ⟨r, rfl⟩ | ⟨r, hr⟩
  · exact mem_map_of_mem of hz
  · have hz' : z = -of r := by rw [← neg_neg z, ← hr]
    have hrJ : r ∈ J.comap (of : R →+* GrothendieckRing R) := by
      change of r ∈ J
      simpa [hz'] using J.neg_mem hz
    rw [hz']
    exact ((J.comap (of : R →+* GrothendieckRing R)).map of).neg_mem
      (mem_map_of_mem (of : R →+* GrothendieckRing R) hrJ)

/-- Order isomorphism between subtractive ideals (`k`-ideals) of `R` and ideals of
`GrothendieckRing R`. -/
noncomputable def subtractiveIdealOrderIso :
    {I : Ideal R // I.IsSubtractive} ≃o Ideal (GrothendieckRing R) where
  toFun I := I.1.map of
  invFun J := ⟨J.comap of, inferInstance⟩
  left_inv I := Subtype.ext (comap_map_of_isSubtractive I.2)
  right_inv J := map_comap_eq J
  map_rel_iff' {I₁ I₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ map_mono h⟩
    have h' : (I₁.1.map (of : R →+* GrothendieckRing R)).comap of ≤
        (I₂.1.map of).comap of := comap_mono h
    rwa [comap_map_of_isSubtractive I₁.2, comap_map_of_isSubtractive I₂.2] at h'

/-- Extension to `GrothendieckRing R` preserves binary intersections of subtractive ideals. -/
theorem map_inf_of_isSubtractive {I₁ I₂ : Ideal R} (h₁ : I₁.IsSubtractive)
    (h₂ : I₂.IsSubtractive) :
    (I₁ ⊓ I₂).map (of : R →+* GrothendieckRing R) = I₁.map of ⊓ I₂.map of := by
  have h12 : (I₁ ⊓ I₂).IsSubtractive := @instIsSubtractiveInf R _ I₁ I₂ h₁ h₂
  rw [← map_comap_eq (I₁.map of ⊓ I₂.map of), comap_inf,
    comap_map_of_isSubtractive h₁, comap_map_of_isSubtractive h₂]

/-- Extension to `GrothendieckRing R` preserves arbitrary intersections of subtractive ideals. -/
theorem map_sInf_of_isSubtractive {K : Set (Ideal R)} (hK : ∀ I ∈ K, I.IsSubtractive) :
    (sInf K).map (of : R →+* GrothendieckRing R) = sInf ((fun I : Ideal R ↦ I.map of) '' K) := by
  have hsInf : (sInf K).IsSubtractive := isSubtractive_sInf hK
  have hcomap : (sInf ((fun I : Ideal R ↦ I.map (of : R →+* GrothendieckRing R)) '' K)).comap of =
      sInf K := by
    rw [comap_sInf, iInf_image]
    refine le_antisymm (le_sInf fun I hI ↦ ?_) (le_iInf fun I ↦ le_iInf fun hI ↦ ?_)
    · rw [← comap_map_of_isSubtractive (hK I hI)]
      exact biInf_le _ hI
    · rw [comap_map_of_isSubtractive (hK I hI)]
      exact sInf_le hI
  rw [← map_comap_eq (sInf ((fun I : Ideal R ↦ I.map of) '' K)), hcomap]

/-- Disjointness of a subtractive ideal `I` from `S` is equivalent to disjointness of
`I.map GrothendieckRing.of` from `S.map GrothendieckRing.of`. -/
theorem disjoint_map_iff {I : Ideal R} (hI : I.IsSubtractive) (S : Submonoid R) :
    Disjoint (I.map (of : R →+* GrothendieckRing R) : Set (GrothendieckRing R)) (S.map of) ↔
      Disjoint (I : Set R) S := by
  refine ⟨fun h ↦ Set.disjoint_left.mpr fun x hxI hxS ↦ ?_,
    fun h ↦ Set.disjoint_left.mpr fun z hzI hzS ↦ ?_⟩
  · exact Set.disjoint_left.mp h (mem_map_of_mem of hxI) ⟨x, hxS, rfl⟩
  · obtain ⟨s, hsS, rfl⟩ := hzS
    have hsI : s ∈ (I.map (of : R →+* GrothendieckRing R)).comap of := hzI
    rw [comap_map_of_isSubtractive hI] at hsI
    exact Set.disjoint_left.mp h hsI hsS

/-- Extension to `GrothendieckRing R` preserves `S`-finiteness. -/
theorem isSFinite_map {I : Ideal R} {S : Submonoid R} (hI : IsSFinite I S) :
    IsSFinite (I.map (of : R →+* GrothendieckRing R)) (S.map of) := by
  classical
  obtain ⟨s, hs, J, ⟨t, rfl⟩, hJI, hmul⟩ := hI
  refine ⟨of s, ⟨s, hs, rfl⟩, span (t.image of : Set (GrothendieckRing R)),
    ⟨t.image of, rfl⟩, ?_, fun z hz ↦ ?_⟩
  · rw [Finset.coe_image, ← map_span]
    exact map_mono hJI
  · obtain ⟨x, hxI, y, hyI, rfl⟩ := mem_map_iff_exists_sub.mp hz
    have hsub : of s * (of x - of y) = of (s * x) - of (s * y) := by
      rw [mul_sub, ← map_mul, ← map_mul]
    rw [hsub, Finset.coe_image, ← map_span]
    exact Submodule.sub_mem _ (mem_map_of_mem of (hmul x hxI))
      (mem_map_of_mem of (hmul y hyI))

/-- If `R` is `S`-Noetherian, then `GrothendieckRing R` is `(S.map of)`-Noetherian. -/
theorem isSNoetherian_map (S : Submonoid R) [IsSNoetherian R S] :
    IsSNoetherian (GrothendieckRing R) (S.map of) where
  sFinite J := by
    rw [← map_comap_eq J]
    exact isSFinite_map (@IsSNoetherian.sFinite R _ S _ (J.comap of))

/-- For a subtractive ideal `I` of `R`, `(I.map of).radical = I.radical.map of`. -/
theorem radical_map_of_isSubtractive {I : Ideal R} (hI : I.IsSubtractive) :
    (I.map (of : R →+* GrothendieckRing R)).radical = I.radical.map of := by
  have hrad : I.radical.IsSubtractive := isSubtractive_radical hI
  have hcomap : (I.map (of : R →+* GrothendieckRing R)).radical.comap of = I.radical := by
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_radical_iff, ← map_pow]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
    · have hmem : x ^ n ∈ (I.map (of : R →+* GrothendieckRing R)).comap of := hn
      rwa [comap_map_of_isSubtractive hI] at hmem
    · rw [← comap_map_of_isSubtractive hI] at hn
      exact hn
  rw [← map_comap_eq (I.map (of : R →+* GrothendieckRing R)).radical, hcomap]

/-- A subtractive ideal `A` of `R` is `S`-`k`-irreducible if and only if `A.map of` is
`(S.map of)`-`k`-irreducible in `GrothendieckRing R`. -/
theorem isSKIrreducible_iff_map {A : Ideal R} (hA : A.IsSubtractive) (S : Submonoid R) :
    IsSKIrreducible A S ↔
      IsSKIrreducible (A.map (of : R →+* GrothendieckRing R)) (S.map of) := by
  refine ⟨fun ⟨_, hdisj, hirr⟩ ↦ ⟨inferInstance, (disjoint_map_iff hA S).mpr hdisj, ?_⟩,
    fun ⟨_, hdisj, hirr⟩ ↦ ⟨hA, (disjoint_map_iff hA S).mp hdisj, ?_⟩⟩
  · intro I' J' _ _ s' hs' hmul hAle
    obtain ⟨s, hs, rfl⟩ := hs'
    have hmul' : ∀ x ∈ I'.comap of ⊓ J'.comap of, s * x ∈ A := by
      intro x hx
      have hmem : of (s * x) ∈ A.map (of : R →+* GrothendieckRing R) := by
        rw [map_mul]
        exact hmul (of x) ⟨hx.1, hx.2⟩
      have hcomap : s * x ∈ (A.map (of : R →+* GrothendieckRing R)).comap of := hmem
      rwa [comap_map_of_isSubtractive hA] at hcomap
    have hAle' : A ≤ I'.comap of ⊓ J'.comap of := by
      rw [← comap_inf, ← comap_map_of_isSubtractive hA]
      exact comap_mono hAle
    obtain ⟨t, ht, hcases⟩ := hirr inferInstance inferInstance hs hmul' hAle'
    refine ⟨of t, ⟨t, ht, rfl⟩, ?_⟩
    have hstep (K' : Ideal (GrothendieckRing R))
        (hK : ∀ x ∈ K'.comap (of : R →+* GrothendieckRing R), (s * t) * x ∈ A) :
        ∀ z ∈ K', (of s * of t) * z ∈ A.map (of : R →+* GrothendieckRing R) := by
      intro z hz
      rcases mem_range_or_neg_mem_range z with ⟨r, rfl⟩ | ⟨r, hr⟩
      · rw [← map_mul, ← map_mul]
        exact mem_map_of_mem of (hK r hz)
      · have hz' : z = -of r := by rw [← neg_neg z, ← hr]
        have hrK : r ∈ K'.comap (of : R →+* GrothendieckRing R) := by
          change of r ∈ K'
          simpa [hz'] using K'.neg_mem hz
        rw [hz', mul_neg, ← map_mul, ← map_mul]
        exact (A.map (of : R →+* GrothendieckRing R)).neg_mem (mem_map_of_mem of (hK r hrK))
    exact hcases.imp (hstep I') (hstep J')
  · intro I J hI hJ s hs hmul hAle
    have hmul' : ∀ z ∈ I.map (of : R →+* GrothendieckRing R) ⊓ J.map of,
        of s * z ∈ A.map of := by
      intro z hz
      rw [← map_inf_of_isSubtractive hI hJ] at hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_map_iff_exists_sub.mp hz
      rw [mul_sub, ← map_mul, ← map_mul]
      exact Submodule.sub_mem _ (mem_map_of_mem of (hmul x hx))
        (mem_map_of_mem of (hmul y hy))
    have hAle' : A.map (of : R →+* GrothendieckRing R) ≤ I.map of ⊓ J.map of := by
      rw [← map_inf_of_isSubtractive hI hJ]
      exact map_mono hAle
    obtain ⟨t', ht', hcases⟩ := hirr inferInstance inferInstance ⟨s, hs, rfl⟩ hmul' hAle'
    obtain ⟨t, ht, rfl⟩ := ht'
    refine ⟨t, ht, ?_⟩
    have hstep (K : Ideal R)
        (hK : ∀ z ∈ K.map (of : R →+* GrothendieckRing R),
          (of s * of t) * z ∈ A.map (of : R →+* GrothendieckRing R)) :
        ∀ x ∈ K, (s * t) * x ∈ A := by
      intro x hx
      have hmem : (of s * of t) * of x ∈ A.map (of : R →+* GrothendieckRing R) :=
        hK (of x) (mem_map_of_mem of hx)
      rw [← map_mul, ← map_mul] at hmem
      have hcomap : (s * t) * x ∈ (A.map (of : R →+* GrothendieckRing R)).comap of := hmem
      rwa [comap_map_of_isSubtractive hA] at hcomap
    exact hcases.imp (hstep I) (hstep J)

/-- A subtractive ideal `A` of `R` is `S`-`k`-primary if and only if `A.map of` is
`(S.map of)`-primary in `GrothendieckRing R`. -/
theorem isSKPrimary_iff_map {A : Ideal R} (hA : A.IsSubtractive) (S : Submonoid R) :
    IsSKPrimary A S ↔ IsSPrimary (A.map (of : R →+* GrothendieckRing R)) (S.map of) := by
  refine ⟨fun ⟨_, hdisj, s, hs, hmul⟩ ↦ ⟨(disjoint_map_iff hA S).mpr hdisj,
      of s, ⟨s, hs, rfl⟩, fun z₁ z₂ hz ↦ ?_⟩,
    fun ⟨hdisj, s', hs', hmul⟩ ↦ ⟨hA, (disjoint_map_iff hA S).mp hdisj, ?_⟩⟩
  · have hmem (a b : R) (hab : of (a * b) ∈ A.map (of : R →+* GrothendieckRing R)) :
        a * b ∈ A := by
      have hcomap : a * b ∈ (A.map (of : R →+* GrothendieckRing R)).comap of := hab
      rwa [comap_map_of_isSubtractive hA] at hcomap
    have hpos_a {a : R} (hsa : s * a ∈ A) :
        of s * of a ∈ A.map (of : R →+* GrothendieckRing R) := by
      rw [← map_mul]; exact mem_map_of_mem of hsa
    have hpos_b {b : R} (hsb : s * b ∈ A.radical) :
        of s * of b ∈ (A.map (of : R →+* GrothendieckRing R)).radical := by
      rw [← map_mul, radical_map_of_isSubtractive hA]; exact mem_map_of_mem of hsb
    rcases mem_range_or_neg_mem_range z₁ with ⟨a, rfl⟩ | ⟨a, ha⟩ <;>
      rcases mem_range_or_neg_mem_range z₂ with ⟨b, rfl⟩ | ⟨b, hb⟩
    · rw [← map_mul] at hz
      exact (hmul (hmem a b hz)).imp hpos_a hpos_b
    · obtain rfl : z₂ = -of b := by rw [← neg_neg z₂, ← hb]
      rw [mul_neg, ← map_mul] at hz
      have hz' : of (a * b) ∈ A.map (of : R →+* GrothendieckRing R) := by
        simpa using (A.map (of : R →+* GrothendieckRing R)).neg_mem hz
      exact (hmul (hmem a b hz')).imp hpos_a fun hsb ↦ by
        rw [mul_neg]; exact (A.map (of : R →+* GrothendieckRing R)).radical.neg_mem (hpos_b hsb)
    · obtain rfl : z₁ = -of a := by rw [← neg_neg z₁, ← ha]
      rw [neg_mul, ← map_mul] at hz
      have hz' : of (a * b) ∈ A.map (of : R →+* GrothendieckRing R) := by
        simpa using (A.map (of : R →+* GrothendieckRing R)).neg_mem hz
      exact (hmul (hmem a b hz')).imp
        (fun hsa ↦ by
          rw [mul_neg]
          exact (A.map (of : R →+* GrothendieckRing R)).neg_mem (hpos_a hsa))
        hpos_b
    · obtain rfl : z₁ = -of a := by rw [← neg_neg z₁, ← ha]
      obtain rfl : z₂ = -of b := by rw [← neg_neg z₂, ← hb]
      rw [neg_mul_neg, ← map_mul] at hz
      exact (hmul (hmem a b hz)).imp
        (fun hsa ↦ by
          rw [mul_neg]
          exact (A.map (of : R →+* GrothendieckRing R)).neg_mem (hpos_a hsa))
        (fun hsb ↦ by
          rw [mul_neg]
          exact (A.map (of : R →+* GrothendieckRing R)).radical.neg_mem (hpos_b hsb))
  · obtain ⟨s, hs, rfl⟩ := hs'
    refine ⟨s, hs, fun a b hab ↦ ?_⟩
    have hab' : of a * of b ∈ A.map (of : R →+* GrothendieckRing R) := by
      rw [← map_mul]; exact mem_map_of_mem of hab
    rcases hmul hab' with hsa | hsb
    · rw [← map_mul] at hsa
      have hcomap : s * a ∈ (A.map (of : R →+* GrothendieckRing R)).comap of := hsa
      rw [comap_map_of_isSubtractive hA] at hcomap
      exact Or.inl hcomap
    · rw [← map_mul, radical_map_of_isSubtractive hA] at hsb
      have hcomap : s * b ∈ (A.radical.map (of : R →+* GrothendieckRing R)).comap of := hsb
      rw [comap_map_of_isSubtractive (isSubtractive_radical hA)] at hcomap
      exact Or.inr hcomap

end YokedBridge

end GrothendieckRing

end GrothendieckRingBridge

/-! ### Theorem 2, existence of `S`-`k`-primary decomposition, and radical corollary -/

section SemiringColonHelpers

variable {R' : Type*} [CommSemiring R'] {S' : Submonoid R'} [IsSNoetherian R' S']

private lemma mem_ideal_colon_singleton_iff {A' : Ideal R'} {x y : R'} :
    x ∈ A'.colon {y} ↔ y * x ∈ A' := by
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]

private lemma exists_max_colon_submonoid (A' : Ideal R') :
    ∃ s ∈ S', ∀ u ∈ S', A'.colon {u} ≤ A'.colon {s} := by
  classical
  let U : Ideal R' := ⨆ u : S', A'.colon {(u : R')}
  obtain ⟨s₀, hs₀, J, ⟨t, rfl⟩, hJU, hmul⟩ :=
    @IsSNoetherian.sFinite R' _ S' _ U
  have hdir : Directed (· ≤ ·) fun u : S' ↦ A'.colon {(u : R')} := fun u₁ u₂ ↦ by
    refine ⟨u₁ * u₂, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [mem_ideal_colon_singleton_iff] at hx ⊢
      simpa only [Submonoid.coe_mul, mul_left_comm, ← mul_assoc] using A'.mul_mem_left u₂.1 hx
    · rw [mem_ideal_colon_singleton_iff] at hx ⊢
      simpa only [Submonoid.coe_mul, mul_assoc] using A'.mul_mem_left u₁.1 hx
  have hmem : ∀ g : t, ∃ u : S', (g : R') ∈ A'.colon {(u : R')} := fun g ↦
    (Submodule.mem_iSup_of_directed _ hdir).mp (hJU (subset_span g.2))
  choose idx hidx using hmem
  let u₀ : S' := t.attach.prod idx
  have hspan : span (t : Set R') ≤ A'.colon {(u₀ : R')} := by
    refine span_le.mpr fun g hg ↦ ?_
    change g ∈ A'.colon {(u₀ : R')}
    have hg0 := mem_ideal_colon_singleton_iff.mp (hidx ⟨g, hg⟩)
    rw [mem_ideal_colon_singleton_iff]
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem idx (Finset.mem_attach t ⟨g, hg⟩)
    have hc' : (u₀ : R') = (idx ⟨g, hg⟩).1 * c.1 := by
      simpa only [Submonoid.coe_mul] using congrArg Subtype.val hc
    rw [hc', mul_right_comm]
    exact A'.mul_mem_right c.1 hg0
  refine ⟨s₀ * u₀.1, S'.mul_mem hs₀ u₀.2, fun u hu x hx ↦ ?_⟩
  have hxU : x ∈ U := (Submodule.mem_iSup_of_directed _ hdir).mpr ⟨⟨u, hu⟩, hx⟩
  have hsx := mem_ideal_colon_singleton_iff.mp (hspan (hmul x hxU))
  rw [mem_ideal_colon_singleton_iff]
  simpa only [mul_assoc, mul_left_comm] using hsx

end SemiringColonHelpers

section RingDecompositionHelpers

variable {R' : Type*} [CommRing R'] {S' : Submonoid R'} [IsSNoetherian R' S']

private lemma isSPrimary_of_isSKIrreducible_ring {A' : Ideal R'}
    (hA : IsSKIrreducible A' S') : IsSPrimary A' S' := by
  obtain ⟨_, hdisj, hirr⟩ := hA
  obtain ⟨sStar, hsStar, hmax⟩ := exists_max_colon_submonoid (S' := S') A'
  refine ⟨hdisj, sStar, hsStar, fun a b hab ↦ ?_⟩
  by_cases hsa : sStar * a ∈ A'
  · exact Or.inl hsa
  · refine Or.inr ?_
    let B : ℕ →o Ideal R' :=
      ⟨fun n ↦ A'.colon {b ^ n}, fun m n hmn x hx ↦ by
        rw [mem_ideal_colon_singleton_iff] at hx ⊢
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
        rw [pow_add, mul_right_comm]
        exact A'.mul_mem_right (b ^ d) hx⟩
    obtain ⟨k, s, hs, hstat⟩ := @IsSNoetherian.forall_isSStationary R' _ S' _ B
    let I' : Ideal R' := A' ⊔ span {b ^ k}
    let J' : Ideal R' := A' ⊔ span {a}
    have hmulIJ : ∀ y ∈ I' ⊓ J', s * y ∈ A' := by
      intro y hy
      obtain ⟨hyI, hyJ⟩ := hy
      change y ∈ I' at hyI
      change y ∈ J' at hyJ
      rw [Submodule.mem_sup] at hyI hyJ
      obtain ⟨b₀, hb₀, u, hu, rfl⟩ := hyI
      obtain ⟨a₀, ha₀, v, hv, hyJ_eq⟩ := hyJ
      rw [mem_span_singleton] at hu hv
      obtain ⟨z, rfl⟩ := hu
      obtain ⟨w, rfl⟩ := hv
      have hby : b * (b₀ + b ^ k * z) ∈ A' := by
        rw [← hyJ_eq]
        simp only [mul_add]
        refine A'.add_mem (A'.mul_mem_left b ha₀) ?_
        have hba : b * a ∈ A' := mul_comm a b ▸ hab
        simpa only [mul_assoc, mul_left_comm] using A'.mul_mem_right w hba
      rw [mul_add, ← mul_assoc, ← pow_succ'] at hby
      have hzk1 : z ∈ B (k + 1) := by
        change z ∈ A'.colon {b ^ (k + 1)}
        rw [mem_ideal_colon_singleton_iff]
        exact (A'.add_mem_iff_right (A'.mul_mem_left b hb₀)).mp hby
      have hzk := mem_ideal_colon_singleton_iff.mp (hstat (k + 1) (Nat.le_succ k) z hzk1)
      rw [mul_add]
      refine A'.add_mem (A'.mul_mem_left s hb₀) ?_
      simpa only [mul_left_comm] using hzk
    have hAle : A' ≤ I' ⊓ J' := le_inf le_sup_left le_sup_left
    obtain ⟨s', hs', hcases⟩ := hirr inferInstance inferInstance hs hmulIJ hAle
    rcases hcases with hI | hJ
    · have hmem : (s * s') * b ^ k ∈ A' :=
        hI (b ^ k) (Submodule.mem_sup_right (mem_span_singleton_self (b ^ k)))
      have hcol := mem_ideal_colon_singleton_iff.mp
        (hmax (s * s') (S'.mul_mem hs hs') (mem_ideal_colon_singleton_iff.mpr hmem))
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [pow_zero, mul_one] at hcol
        exact False.elim (Set.disjoint_left.mp hdisj hcol hsStar)
      · exact Ideal.mem_radical_iff.mpr ⟨k, by
          have hpow : (sStar * b) ^ k = sStar ^ (k - 1) * (sStar * b ^ k) := by
            rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hkpos]
          rw [hpow]
          exact A'.mul_mem_left _ hcol⟩
    · have hmem : (s * s') * a ∈ A' :=
        hJ a (Submodule.mem_sup_right (mem_span_singleton_self a))
      have hcol := mem_ideal_colon_singleton_iff.mp
        (hmax (s * s') (S'.mul_mem hs hs') (mem_ideal_colon_singleton_iff.mpr hmem))
      exact False.elim (hsa hcol)

omit [IsSNoetherian R' S'] in
private lemma isSKIrreducible_comap_inf_of_infIrred {𝔔 : Ideal (Localization S')}
    (h𝔔 : InfIrred 𝔔) {K : Ideal R'} {sK : R'} (hsK_S : sK ∈ S') (hsK_K : sK ∈ K) :
    IsSKIrreducible (𝔔.comap (algebraMap R' (Localization S')) ⊓ K) S' := by
  let φ : R' →+* Localization S' := algebraMap R' (Localization S')
  let Q : Ideal R' := 𝔔.comap φ
  refine ⟨inferInstance, Set.disjoint_left.mpr fun u huQ huS ↦ ?_, fun A B _ _ s hs hmul hle ↦ ?_⟩
  · exact h𝔔.ne_top (Ideal.eq_top_of_isUnit_mem 𝔔 huQ.1
      (IsLocalization.map_units (Localization S') ⟨u, huS⟩))
  · have hmap_eq : A.map φ ⊓ B.map φ = 𝔔 := by
      refine le_antisymm ?_ ?_
      · rintro y ⟨hyA, hyB⟩
        rw [SetLike.mem_coe,
          IsLocalization.mem_map_algebraMap_iff S' (Localization S')] at hyA hyB
        obtain ⟨⟨⟨a, haA⟩, u⟩, hyA⟩ := hyA
        obtain ⟨⟨⟨b, hbB⟩, v⟩, hyB⟩ := hyB
        have h1 : φ (v.1 * a) = φ (u.1 * b) := by
          rw [map_mul, map_mul, ← hyA, ← hyB]
          ring
        obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists S' (Localization S')).mp h1
        have hzA : w.1 * (v.1 * a) ∈ A := by
          rw [← mul_assoc]
          exact A.mul_mem_left _ haA
        have hzB : w.1 * (v.1 * a) ∈ B := by
          rw [hw, ← mul_assoc]
          exact B.mul_mem_left _ hbB
        have hsz : φ (s * (w.1 * (v.1 * a))) ∈ 𝔔 := (hmul _ ⟨hzA, hzB⟩).1
        have hunit : IsUnit (φ s * φ w.1 * φ v.1 * φ u.1) :=
          (((IsLocalization.map_units (Localization S') ⟨s, hs⟩).mul
            (IsLocalization.map_units (Localization S') w)).mul
            (IsLocalization.map_units (Localization S') v)).mul
            (IsLocalization.map_units (Localization S') u)
        refine (Ideal.unit_mul_mem_iff_mem 𝔔 hunit).mp ?_
        have hprod : (φ s * φ w.1 * φ v.1 * φ u.1) * y = φ (s * (w.1 * (v.1 * a))) := by
          calc (φ s * φ w.1 * φ v.1 * φ u.1) * y
              = φ s * φ w.1 * φ v.1 * (y * φ u.1) := by ring
            _ = φ s * φ w.1 * φ v.1 * φ a := by rw [hyA]
            _ = φ (s * (w.1 * (v.1 * a))) := by simp only [map_mul, mul_assoc]
        rwa [hprod]
      · have hQK : 𝔔 ≤ (Q ⊓ K).map φ := fun y hy ↦ by
          obtain ⟨⟨x, u⟩, hy_eq⟩ := IsLocalization.mk'_surjective S' y
          have hxQ : x ∈ Q := by
            change φ x ∈ 𝔔
            dsimp only at hy_eq
            rw [← IsLocalization.mk'_spec' (Localization S') x u, hy_eq]
            exact 𝔔.mul_mem_left (φ u.1) hy
          have hsKx : sK * x ∈ Q ⊓ K := ⟨Q.mul_mem_left sK hxQ, K.mul_mem_right x hsK_K⟩
          have hunit : IsUnit (φ sK * φ u.1) :=
            (IsLocalization.map_units (Localization S') ⟨sK, hsK_S⟩).mul
              (IsLocalization.map_units (Localization S') u)
          refine (Ideal.unit_mul_mem_iff_mem ((Q ⊓ K).map φ) hunit).mp ?_
          have hprod : (φ sK * φ u.1) * y = φ (sK * x) := by
            rw [mul_assoc, ← hy_eq, IsLocalization.mk'_spec' (Localization S') x u, ← map_mul]
          rw [hprod]
          exact mem_map_of_mem φ hsKx
        exact hQK.trans ((map_mono hle).trans (Ideal.map_inf_le φ))
    refine ⟨sK, hsK_S, ?_⟩
    have hstep (C : Ideal R') (hC : C.map φ = 𝔔) : ∀ x ∈ C, (s * sK) * x ∈ Q ⊓ K := by
      intro x hx
      have hxQ : x ∈ Q := by
        change φ x ∈ 𝔔
        rw [← hC]
        exact mem_map_of_mem φ hx
      refine ⟨Q.mul_mem_left (s * sK) hxQ, ?_⟩
      have heq : (s * sK) * x = (s * x) * sK := by ring
      rw [heq]
      exact K.mul_mem_left (s * x) hsK_K
    exact (h𝔔.2 hmap_eq).imp (hstep A) (hstep B)

private lemma exists_finset_isSKIrreducible_inf_eq_ring {I' : Ideal R'}
    (hdisj : Disjoint (I' : Set R') S') :
    ∃ t : Finset (Ideal R'), t.Nonempty ∧ t.inf id = I' ∧ ∀ Q ∈ t, IsSKIrreducible Q S' := by
  classical
  let φ : R' →+* Localization S' := algebraMap R' (Localization S')
  have : IsNoetherianRing (Localization S') := isNoetherianRing_localization_of_isSNoetherian
  obtain ⟨T, hT_inf, hT_irr⟩ := exists_infIrred_decomposition (I'.map φ)
  have hT_ne : T.Nonempty := by
    by_contra hT_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hT_empty
    have htop : (1 : Localization S') ∈ I'.map φ := by
      rw [← hT_inf, hT_empty, Finset.inf_empty]
      exact Submodule.mem_top
    rw [IsLocalization.mem_map_algebraMap_iff S' (Localization S')] at htop
    obtain ⟨⟨⟨x, hx⟩, u⟩, hu⟩ := htop
    have h1 : φ u.1 = φ x := by simpa only [one_mul] using hu
    obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists S' (Localization S')).mp h1
    exact Set.disjoint_left.mp hdisj (hv ▸ I'.mul_mem_left v.1 hx) (S'.mul_mem v.2 u.2)
  obtain ⟨sStar, hsStar, hmax⟩ := exists_max_colon_submonoid (S' := S') I'
  have hcomap_eq : (I'.map φ).comap φ = I'.colon {sStar} := by
    refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [mem_comap, IsLocalization.mem_map_algebraMap_iff S' (Localization S')] at hx
      obtain ⟨⟨⟨y, hy⟩, u⟩, hyu⟩ := hx
      have h1 : φ (u.1 * x) = φ y := by rw [map_mul, ← hyu, mul_comm]
      obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists S' (Localization S')).mp h1
      have hmem : (v.1 * u.1) * x ∈ I' := by
        rw [mul_assoc, hv]
        exact I'.mul_mem_left v.1 hy
      exact hmax (v.1 * u.1) (S'.mul_mem v.2 u.2) (mem_ideal_colon_singleton_iff.mpr hmem)
    · rw [mem_ideal_colon_singleton_iff] at hx
      change φ x ∈ I'.map φ
      refine (Ideal.unit_mul_mem_iff_mem (I'.map φ)
        (IsLocalization.map_units (Localization S') ⟨sStar, hsStar⟩)).mp ?_
      rw [← map_mul]
      exact mem_map_of_mem φ hx
  let K : Ideal R' := I' ⊔ span {sStar}
  have hinf_K : I'.colon {sStar} ⊓ K = I' := by
    refine le_antisymm (fun x ⟨hx_col, hx_K⟩ ↦ ?_) (le_inf le_colon le_sup_left)
    change x ∈ K at hx_K
    rw [Submodule.mem_sup] at hx_K
    obtain ⟨a, ha, u, hu, rfl⟩ := hx_K
    rw [mem_span_singleton] at hu
    obtain ⟨r, rfl⟩ := hu
    have hx_col' : a + sStar * r ∈ I'.colon {sStar} := hx_col
    rw [mem_ideal_colon_singleton_iff, mul_add] at hx_col'
    have hrs2 : sStar ^ 2 * r ∈ I' := by
      have h1 := (I'.add_mem_iff_right (I'.mul_mem_left sStar ha)).mp hx_col'
      have heq : sStar ^ 2 * r = sStar * (sStar * r) := by ring
      rw [heq]
      exact h1
    have hrs := mem_ideal_colon_singleton_iff.mp
      (hmax (sStar ^ 2) (S'.pow_mem hsStar 2) (mem_ideal_colon_singleton_iff.mpr hrs2))
    exact I'.add_mem ha hrs
  let 𝔔₁ : Ideal (Localization S') := hT_ne.choose
  have h𝔔₁ : 𝔔₁ ∈ T := hT_ne.choose_spec
  let T' : Finset (Ideal (Localization S')) := T.erase 𝔔₁
  refine ⟨insert (𝔔₁.comap φ ⊓ K) (T'.image (Ideal.comap φ)),
    Finset.insert_nonempty _ _, ?_, fun Q' hQ' ↦ ?_⟩
  · have hcomap_inf : ∀ U : Finset (Ideal (Localization S')),
        (U.image (Ideal.comap φ)).inf id = (U.inf id).comap φ := fun U ↦ by
      induction U using Finset.induction_on with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.image_insert, Finset.inf_insert, Finset.inf_insert, ih, comap_inf]
        rfl
    rw [Finset.inf_insert, hcomap_inf]
    change (𝔔₁.comap φ ⊓ K) ⊓ (T'.inf id).comap φ = I'
    have hT_eq : 𝔔₁ ⊓ T'.inf id = T.inf id := by
      calc 𝔔₁ ⊓ T'.inf id = id 𝔔₁ ⊓ T'.inf id := rfl
        _ = (insert 𝔔₁ T').inf id := (Finset.inf_insert).symm
        _ = T.inf id := by rw [Finset.insert_erase h𝔔₁]
    calc (𝔔₁.comap φ ⊓ K) ⊓ (T'.inf id).comap φ
        = K ⊓ (𝔔₁.comap φ ⊓ (T'.inf id).comap φ) := by ac_rfl
      _ = K ⊓ (𝔔₁ ⊓ T'.inf id).comap φ := by rw [← comap_inf]
      _ = K ⊓ (T.inf id).comap φ := by rw [hT_eq]
      _ = K ⊓ (I'.map φ).comap φ := by rw [hT_inf]
      _ = I'.colon {sStar} ⊓ K := by rw [hcomap_eq, inf_comm]
      _ = I' := hinf_K
  · rcases Finset.mem_insert.mp hQ' with rfl | hmem
    · exact isSKIrreducible_comap_inf_of_infIrred (hT_irr h𝔔₁) hsStar
        (Submodule.mem_sup_right (mem_span_singleton_self sStar))
    · obtain ⟨𝔔, h𝔔T', rfl⟩ := Finset.mem_image.mp hmem
      have hirr_top := isSKIrreducible_comap_inf_of_infIrred
        (hT_irr (Finset.mem_of_mem_erase h𝔔T')) S'.one_mem (Submodule.mem_top : (1 : R') ∈ ⊤)
      simpa only [inf_top_eq] using hirr_top

private lemma exists_finset_isSKIrreducible_inf_eq_aux {R : Type*} [CommSemiring R]
    [IsCancelAdd R] [IsYoked R] {S : Submonoid R} [IsSNoetherian R S] {I : Ideal R}
    (hI : I.IsSubtractive) (hdisj : Disjoint (I : Set R) S) :
    ∃ t : Finset (Ideal R), t.Nonempty ∧ t.inf id = I ∧ ∀ Q ∈ t, IsSKIrreducible Q S := by
  classical
  let φ : R →+* GrothendieckRing R := GrothendieckRing.of
  have : IsSNoetherian (GrothendieckRing R) (S.map φ) :=
    GrothendieckRing.isSNoetherian_map S
  obtain ⟨t', ht'_ne, ht'_inf, ht'_irr⟩ :=
    exists_finset_isSKIrreducible_inf_eq_ring ((GrothendieckRing.disjoint_map_iff hI S).mpr hdisj)
  refine ⟨t'.image (Ideal.comap φ), ⟨_, Finset.mem_image_of_mem _ ht'_ne.choose_spec⟩, ?_, ?_⟩
  · have hcomap_inf : (t'.image (Ideal.comap φ)).inf id = (t'.inf id).comap φ := by
      clear ht'_ne ht'_inf ht'_irr
      induction t' using Finset.induction_on with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.image_insert, Finset.inf_insert, Finset.inf_insert, ih, comap_inf]
        rfl
    rw [hcomap_inf, ht'_inf, GrothendieckRing.comap_map_of_isSubtractive hI]
  · intro Q hQ
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
    have hmapQ : (Q'.comap φ).map φ = Q' := GrothendieckRing.map_comap_eq Q'
    refine (GrothendieckRing.isSKIrreducible_iff_map inferInstance S).mpr ?_
    rw [hmapQ]
    exact ht'_irr Q' hQ'

end RingDecompositionHelpers

section SKIrreducibleDecomp

/-- **Intermediate decomposition theorem (`main.tex:258`)**: In an additively cancellative,
zerosumfree, yoked, commutative `S`-Noetherian semiring, every `k`-ideal `I` disjoint from `S` is a
nonempty finite intersection of `S`-`k`-irreducible ideals. -/
theorem exists_finset_isSKIrreducible_inf_eq {R : Type*} [CommSemiring R] [IsCancelAdd R]
    [IsYoked R] {S : Submonoid R} [IsSNoetherian R S] {I : Ideal R}
    (hI : I.IsSubtractive) (hdisj : Disjoint (I : Set R) S) :
    ∃ t : Finset (Ideal R), t.Nonempty ∧ t.inf id = I ∧ ∀ Q ∈ t, IsSKIrreducible Q S :=
  exists_finset_isSKIrreducible_inf_eq_aux hI hdisj

end SKIrreducibleDecomp

section MainDecompTheorems

variable {R : Type*} [CommSemiring R] [IsCancelAdd R] [IsZerosumfree R] [IsYoked R]

omit [IsZerosumfree R] in
/-- **Theorem 2**: In all additively cancellative, yoked, commutative
`S`-Noetherian semirings, every `S`-`k`-irreducible ideal is `S`-`k`-primary. This generalizes
the paper's `IsZerosumfree` setting (`[IsZerosumfree R]` is unused and omitted via
`omit [IsZerosumfree R] in`), while `isSKIrreducible_isSKPrimary_witness_nat` witnesses all paper
hypotheses including `IsZerosumfree ℕ`. -/
theorem IsSKIrreducible.isSKPrimary {S : Submonoid R} [IsSNoetherian R S] {A : Ideal R}
    (hA : IsSKIrreducible A S) : IsSKPrimary A S := by
  have : IsSNoetherian (GrothendieckRing R) (S.map GrothendieckRing.of) :=
    GrothendieckRing.isSNoetherian_map S
  exact (GrothendieckRing.isSKPrimary_iff_map hA.isSubtractive S).mpr
    (isSPrimary_of_isSKIrreducible_ring
      ((GrothendieckRing.isSKIrreducible_iff_map hA.isSubtractive S).mp hA))

omit [IsZerosumfree R] in
/-- **Existence of `S`-`k`-primary decomposition**: In all additively cancellative, yoked,
commutative `S`-Noetherian semirings, every `k`-ideal `I` disjoint from `S` is a nonempty finite
intersection of `S`-`k`-primary ideals. This generalizes the paper's `IsZerosumfree` setting
(`[IsZerosumfree R]` is unused and omitted via `omit [IsZerosumfree R] in`), while
`exists_finset_isSKPrimary_witness_nat` witnesses all paper hypotheses including
`IsZerosumfree ℕ`. -/
theorem exists_finset_isSKPrimary_inf_eq {S : Submonoid R} [IsSNoetherian R S] {I : Ideal R}
    (hI : I.IsSubtractive) (hdisj : Disjoint (I : Set R) S) :
    ∃ t : Finset (Ideal R), t.Nonempty ∧ t.inf id = I ∧ ∀ Q ∈ t, IsSKPrimary Q S := by
  obtain ⟨t, ht_ne, ht_inf, ht_irr⟩ := exists_finset_isSKIrreducible_inf_eq_aux hI hdisj
  exact ⟨t, ht_ne, ht_inf, fun Q hQ ↦ (ht_irr Q hQ).isSKPrimary⟩

omit [IsZerosumfree R] in
/-- **Corollary (lines 265–267, `S`-`k`-prime form)**: In all additively cancellative, yoked,
commutative `S`-Noetherian semirings, for every `k`-ideal `I` disjoint from `S`, `I.radical` is
a nonempty finite intersection of `S`-`k`-prime ideals, generalizing the paper's `IsZerosumfree`
setting (`[IsZerosumfree R]` is unused and omitted via `omit [IsZerosumfree R] in`, while `ℕ`
witnesses satisfy all paper hypotheses including `IsZerosumfree ℕ`). -/
theorem exists_finset_isSKPrime_inf_eq_radical {S : Submonoid R} [IsSNoetherian R S] {I : Ideal R}
    (hI : I.IsSubtractive) (hdisj : Disjoint (I : Set R) S) :
    ∃ t : Finset (Ideal R), t.Nonempty ∧ t.inf id = I.radical ∧ ∀ P ∈ t, IsSKPrime P S := by
  classical
  obtain ⟨t, ht_ne, ht_inf, ht_prim⟩ := exists_finset_isSKPrimary_inf_eq hI hdisj
  refine ⟨t.image Ideal.radical, ht_ne.image Ideal.radical, ?_, ?_⟩
  · rw [Finset.inf_image]
    have hrad : t.inf (id ∘ Ideal.radical) = (t.inf id).radical := by
      clear ht_inf ht_prim
      induction t using Finset.induction_on with
      | empty => simp at ht_ne
      | insert a s _ ih =>
        rcases s.eq_empty_or_nonempty with rfl | hs
        · simp
        · rw [Finset.inf_insert, Finset.inf_insert, radical_inf, ih hs]
          rfl
    rw [hrad, ht_inf]
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    exact (ht_prim Q hQ).isSKPrime_radical

end MainDecompTheorems

section SPrimeRadicalDecomp

/-- **Corollary (lines 265–267)**: In any commutative `S`-Noetherian semiring `R` (without
assuming `[IsCancelAdd R]`, `[IsZerosumfree R]`, or `[IsYoked R]`), for every `k`-ideal `I`
disjoint from `S`, `I.radical` is a nonempty finite intersection of `S`-prime ideals. -/
theorem exists_finset_isSPrime_inf_eq_radical {R : Type*} [CommSemiring R] {S : Submonoid R}
    [IsSNoetherian R S] {I : Ideal R} (hI : I.IsSubtractive) (hdisj : Disjoint (I : Set R) S) :
    ∃ t : Finset (Ideal R), t.Nonempty ∧ t.inf id = I.radical ∧ ∀ P ∈ t, IsSPrime P S := by
  classical
  let I' : Ideal R := I.radical
  have hI' : I'.IsSubtractive := isSubtractive_radical hI
  have hdisj' : Disjoint (I' : Set R) S := Set.disjoint_left.mpr fun s hsI' hsS ↦ by
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hsI'
    exact Set.disjoint_left.mp hdisj hn (S.pow_mem hsS n)
  let φ : R →+* Localization S := algebraMap R (Localization S)
  have : IsNoetherianRing (Localization S) := isNoetherianRing_localization_of_isSNoetherian
  obtain ⟨sStar, hsStar, hmax⟩ := exists_max_colon_submonoid (S' := S) I'
  have hcomap_eq : (I'.map φ).comap φ = I'.colon {sStar} := by
    refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [mem_comap, IsLocalization.mem_map_algebraMap_iff S (Localization S)] at hx
      obtain ⟨⟨⟨y, hy⟩, u⟩, hyu⟩ := hx
      have h1 : φ (u.1 * x) = φ y := by rw [map_mul, ← hyu, mul_comm]
      obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists S (Localization S)).mp h1
      have hmem : (v.1 * u.1) * x ∈ I' := by
        rw [mul_assoc, hv]
        exact I'.mul_mem_left v.1 hy
      exact hmax (v.1 * u.1) (S.mul_mem v.2 u.2) (mem_ideal_colon_singleton_iff.mpr hmem)
    · rw [mem_ideal_colon_singleton_iff] at hx
      change φ x ∈ I'.map φ
      refine (Ideal.unit_mul_mem_iff_mem (I'.map φ)
        (IsLocalization.map_units (Localization S) ⟨sStar, hsStar⟩)).mp ?_
      rw [← map_mul]
      exact mem_map_of_mem φ hx
  let K : Ideal R := I' ⊔ span {sStar}
  have hinf_K : I'.colon {sStar} ⊓ K = I' := by
    refine le_antisymm (fun x ⟨hx_col, hx_K⟩ ↦ ?_) (le_inf le_colon le_sup_left)
    change x ∈ K at hx_K
    rw [Submodule.mem_sup] at hx_K
    obtain ⟨a, ha, u, hu, rfl⟩ := hx_K
    rw [mem_span_singleton] at hu
    obtain ⟨r, rfl⟩ := hu
    have hx_col' : a + sStar * r ∈ I'.colon {sStar} := hx_col
    rw [mem_ideal_colon_singleton_iff, mul_add] at hx_col'
    have hsStar_a : sStar * a ∈ I' := I'.mul_mem_left sStar ha
    have hrs2 : sStar ^ 2 * r ∈ I' := by
      have hrs' : sStar * (sStar * r) ∈ I' :=
        hI'.mem_of_add_mem (by rw [add_comm]; exact hx_col') hsStar_a
      have heq : sStar ^ 2 * r = sStar * (sStar * r) := by ring
      rw [heq]
      exact hrs'
    have hrs := mem_ideal_colon_singleton_iff.mp
      (hmax (sStar ^ 2) (S.pow_mem hsStar 2) (mem_ideal_colon_singleton_iff.mpr hrs2))
    exact I'.add_mem ha hrs
  have hT_fin : (I'.map φ).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (Localization S) (I'.map φ)
  let T : Finset (Ideal (Localization S)) := hT_fin.toFinset
  have hT_inf : T.inf id = (I'.map φ).radical := by
    rw [Finset.inf_id_eq_sInf, hT_fin.coe_toFinset, Ideal.sInf_minimalPrimes]
  have hT_prime : ∀ 𝔓 ∈ T, 𝔓.IsPrime := fun 𝔓 h𝔓 ↦
    (hT_fin.mem_toFinset.mp h𝔓).isPrime
  have hT_ne : T.Nonempty := by
    by_contra hT_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hT_empty
    have htop_rad : (1 : Localization S) ∈ (I'.map φ).radical := by
      rw [← hT_inf, hT_empty, Finset.inf_empty]
      exact Submodule.mem_top
    have h1_rad : (1 : R) ∈ ((I'.map φ).radical).comap φ := by
      change φ 1 ∈ (I'.map φ).radical
      rwa [map_one]
    rw [Ideal.comap_radical, hcomap_eq] at h1_rad
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h1_rad
    rw [one_pow] at hn
    have hsStarI' : sStar ∈ I' := by
      simpa only [mul_one] using mem_ideal_colon_singleton_iff.mp hn
    exact Set.disjoint_left.mp hdisj' hsStarI' hsStar
  have hrad_comap : ((I'.map φ).radical).comap φ = I'.colon {sStar} := by
    have hI'_rad : I'.radical = I' := Ideal.radical_idem I
    rw [Ideal.comap_radical, hcomap_eq]
    refine le_antisymm (fun x hx ↦ ?_) Ideal.le_radical
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
    have hcol : sStar * x ^ n ∈ I' := mem_ideal_colon_singleton_iff.mp hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hsStarI' : sStar ∈ I' := by simpa only [pow_zero, mul_one] using hcol
      exact False.elim (Set.disjoint_left.mp hdisj' hsStarI' hsStar)
    · have hpow : (sStar * x) ^ n ∈ I' := by
        rw [mul_pow]
        have hs_pow : sStar ^ n = sStar ^ (n - 1) * sStar := by
          rw [← pow_succ, Nat.sub_add_cancel hn_pos]
        rw [hs_pow, mul_assoc]
        exact I'.mul_mem_left _ hcol
      have hsx : sStar * x ∈ I' := by
        rw [← hI'_rad]
        exact Ideal.mem_radical_iff.mpr ⟨n, hpow⟩
      exact mem_ideal_colon_singleton_iff.mpr hsx
  let 𝔓₁ : Ideal (Localization S) := hT_ne.choose
  have h𝔓₁ : 𝔓₁ ∈ T := hT_ne.choose_spec
  let T' : Finset (Ideal (Localization S)) := T.erase 𝔓₁
  refine ⟨insert (𝔓₁.comap φ ⊓ K) (T'.image (Ideal.comap φ)),
    Finset.insert_nonempty _ _, ?_, fun P hP ↦ ?_⟩
  · have hcomap_inf : ∀ U : Finset (Ideal (Localization S)),
        (U.image (Ideal.comap φ)).inf id = (U.inf id).comap φ := fun U ↦ by
      induction U using Finset.induction_on with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.image_insert, Finset.inf_insert, Finset.inf_insert, ih, comap_inf]
        rfl
    rw [Finset.inf_insert, hcomap_inf]
    change (𝔓₁.comap φ ⊓ K) ⊓ (T'.inf id).comap φ = I'
    have hT_eq : 𝔓₁ ⊓ T'.inf id = T.inf id := by
      calc 𝔓₁ ⊓ T'.inf id = id 𝔓₁ ⊓ T'.inf id := rfl
        _ = (insert 𝔓₁ T').inf id := (Finset.inf_insert).symm
        _ = T.inf id := by rw [Finset.insert_erase h𝔓₁]
    calc (𝔓₁.comap φ ⊓ K) ⊓ (T'.inf id).comap φ
        = K ⊓ (𝔓₁.comap φ ⊓ (T'.inf id).comap φ) := by ac_rfl
      _ = K ⊓ (𝔓₁ ⊓ T'.inf id).comap φ := by rw [← comap_inf]
      _ = K ⊓ (T.inf id).comap φ := by rw [hT_eq]
      _ = K ⊓ ((I'.map φ).radical).comap φ := by rw [hT_inf]
      _ = I'.colon {sStar} ⊓ K := by rw [hrad_comap, inf_comm]
      _ = I' := hinf_K
  · have hcomap_disj : ∀ 𝔓 : Ideal (Localization S), 𝔓.IsPrime →
        Disjoint (𝔓.comap φ : Set R) S := fun 𝔓 h𝔓 ↦
      Set.disjoint_left.mpr fun s hsP hsS ↦
        h𝔓.ne_top (Ideal.eq_top_of_isUnit_mem 𝔓 hsP
          (IsLocalization.map_units (Localization S) ⟨s, hsS⟩))
    rcases Finset.mem_insert.mp hP with rfl | hmem
    · refine ⟨Set.disjoint_left.mpr fun s hs hsS ↦
          Set.disjoint_left.mp (hcomap_disj 𝔓₁ (hT_prime 𝔓₁ h𝔓₁)) hs.1 hsS,
        sStar, hsStar, fun {a b} hab ↦ ?_⟩
      have h𝔓₁_prime : (𝔓₁.comap φ).IsPrime := (hT_prime 𝔓₁ h𝔓₁).comap φ
      have hsK : sStar ∈ K := Submodule.mem_sup_right (mem_span_singleton_self sStar)
      rcases h𝔓₁_prime.mem_or_mem hab.1 with ha | hb
      · exact Or.inl ⟨(𝔓₁.comap φ).mul_mem_left sStar ha, K.mul_mem_right a hsK⟩
      · exact Or.inr ⟨(𝔓₁.comap φ).mul_mem_left sStar hb, K.mul_mem_right b hsK⟩
    · obtain ⟨𝔓, h𝔓T', rfl⟩ := Finset.mem_image.mp hmem
      have h𝔓_prime : 𝔓.IsPrime := hT_prime 𝔓 (Finset.mem_of_mem_erase h𝔓T')
      exact IsPrime.isSPrime (h𝔓_prime.comap φ) (hcomap_disj 𝔓 h𝔓_prime)

end SPrimeRadicalDecomp

section DecompositionWitnesses

variable {R : Type*} [CommSemiring R] [IsCancelAdd R] [IsZerosumfree R] [IsYoked R]

private lemma isNoetherianRing_nat : IsNoetherianRing ℕ := by
  refine ⟨fun I ↦ ?_⟩
  classical
  by_cases hbot : I = ⊥
  · subst hbot
    exact Submodule.fg_bot
  · have hne : ∃ n : ℕ, n ∈ I ∧ 0 < n := by
      obtain ⟨n, hnI, hnbot⟩ := IsConcreteLE.not_le_iff_exists.mp fun h ↦ hbot (le_bot_iff.mp h)
      rw [Submodule.mem_bot] at hnbot
      exact ⟨n, hnI, Nat.pos_of_ne_zero hnbot⟩
    let d := Nat.find hne
    have hdI : d ∈ I := (Nat.find_spec hne).1
    have hdpos : 0 < d := (Nat.find_spec hne).2
    let g : Fin d → ℕ := fun r ↦
      if h : ∃ n ∈ I, n % d = r.1 then Nat.find h else 0
    have hgI : ∀ r : Fin d, g r ∈ I := fun r ↦ by
      dsimp only [g]
      split_ifs with h
      · exact (Nat.find_spec h).1
      · exact I.zero_mem
    let t : Finset ℕ := insert d ((Finset.univ : Finset (Fin d)).image g)
    refine ⟨t, le_antisymm (span_le.mpr ?_) fun n hn ↦ ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_img
      · exact hdI
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx_img
        exact hgI r
    · let r : Fin d := ⟨n % d, Nat.mod_lt n hdpos⟩
      have hr : ∃ m ∈ I, m % d = r.1 := ⟨n, hn, rfl⟩
      have hgr_eq : g r = Nat.find hr := by simp only [g, hr, ↓reduceDIte]
      have hgr_le : g r ≤ n := by rw [hgr_eq]; exact Nat.find_min' hr ⟨hn, rfl⟩
      have hgr_mod : g r % d = n % d := by rw [hgr_eq]; exact (Nat.find_spec hr).2
      have h1 := Nat.div_add_mod n d
      have h2 := Nat.div_add_mod (g r) d
      have hdiv_le : g r / d ≤ n / d := Nat.le_of_mul_le_mul_left (by omega) hdpos
      have hn_eq : n = 1 * g r + (n / d - g r / d) * d := by
        rw [one_mul, Nat.sub_mul, mul_comm (n / d) d, mul_comm (g r / d) d]
        have hmul_le : d * (g r / d) ≤ d * (n / d) := Nat.mul_le_mul_left d hdiv_le
        omega
      rw [hn_eq]
      exact (span (t : Set ℕ)).add_mem
        ((span (t : Set ℕ)).mul_mem_left 1 (subset_span (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem g (Finset.mem_univ r)))))
        ((span (t : Set ℕ)).mul_mem_left (n / d - g r / d)
          (subset_span (Finset.mem_insert_self d _)))

private lemma isSNoetherian_nat (S : Submonoid ℕ) : IsSNoetherian ℕ S :=
  @IsNoetherianRing.to_isSNoetherian ℕ _ isNoetherianRing_nat S

/-- Non-degenerate witness on `ℕ` for Theorem 2: `Ideal.span {12}` is
`(Submonoid.powers 2)`-`k`-irreducible and hence `(Submonoid.powers 2)`-`k`-primary. -/
theorem isSKIrreducible_isSKPrimary_witness_nat :
    IsSKIrreducible (span {(12 : ℕ)}) (Submonoid.powers 2) ∧
      IsSKPrimary (span {(12 : ℕ)}) (Submonoid.powers 2) := by
  have : IsSNoetherian ℕ (Submonoid.powers 2) := isSNoetherian_nat (Submonoid.powers 2)
  exact ⟨isSKIrreducible_powers_two_span_twelve_nat,
    isSKIrreducible_powers_two_span_twelve_nat.isSKPrimary⟩

/-- Non-degenerate witness on `ℕ` for the `S`-`k`-primary decomposition existence theorem:
`Ideal.span {60}` is a subtractive ideal disjoint from `Submonoid.powers 2` admitting a nonempty
finite intersection of `(Submonoid.powers 2)`-`k`-primary ideals. -/
theorem exists_finset_isSKPrimary_witness_nat :
    (span {(60 : ℕ)}).IsSubtractive ∧
      Disjoint (span {(60 : ℕ)} : Set ℕ) (Submonoid.powers 2) ∧
      ∃ t : Finset (Ideal ℕ),
        t.Nonempty ∧ t.inf id = span {(60 : ℕ)} ∧
          ∀ Q ∈ t, IsSKPrimary Q (Submonoid.powers 2) := by
  have : IsSNoetherian ℕ (Submonoid.powers 2) := isSNoetherian_nat (Submonoid.powers 2)
  have hsub : (span {(60 : ℕ)}).IsSubtractive := isSubtractive_span_singleton_of_isYoked 60
  have hdisj : Disjoint (span {(60 : ℕ)} : Set ℕ) (Submonoid.powers 2) := by
    refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
    rw [SetLike.mem_coe, mem_span_singleton] at hx
    rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hxS
    obtain ⟨n, rfl⟩ := hxS
    have := (by decide : Nat.Prime 3).dvd_of_dvd_pow (dvd_trans ⟨20, by norm_num⟩ hx)
    omega
  exact ⟨hsub, hdisj, exists_finset_isSKPrimary_inf_eq hsub hdisj⟩

end DecompositionWitnesses

end Papers.arxiv_2512_24800
