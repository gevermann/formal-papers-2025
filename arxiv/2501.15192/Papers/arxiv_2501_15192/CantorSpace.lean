module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A polynomial-time
   algorithm for the automatic Baire property", arXiv:2501.15192,
   https://arxiv.org/abs/2501.15192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.OmegaLanguage
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Cantor Space and the Baire Property

Topological preliminaries on the Cantor space `Cslib.ωSequence X` of infinite words over an
alphabet `X`, following Section 1.1–1.2 and Section 2.3 of Ludwig Staiger, *A Polynomial-Time
Algorithm for the Automatic Baire Property* (`arXiv:2501.15192`).

## Main definitions

* `Papers.arxiv_2501_15192.pref`: the language of finite prefixes of an `ω`-language.
* `Papers.arxiv_2501_15192.IsPrefixFree`: prefix-free finite-word languages.
* `Papers.arxiv_2501_15192.IsSigma2`: `Σ₂` (`F_σ`) sets (countable unions of closed sets).
* `Papers.arxiv_2501_15192.IsPi2`: `Π₂` (`G_δ`) sets (complements of `Σ₂`-sets).
* `Papers.arxiv_2501_15192.HasBaireProperty`: Definition 1 (`def.Baire`), symmetric difference
  with an open set is meagre.

## Main results

* `Papers.arxiv_2501_15192.mem_closure_iff_pref`: closure characterization via prefixes.
* `Papers.arxiv_2501_15192.isOpen_iff_exists_hmul_top`: open sets are `W * ⊤`.
* `Papers.arxiv_2501_15192.dense_iff_pref_eq_univ`: density iff `pref F = Set.univ`.
* `Papers.arxiv_2501_15192.isNowhereDense_iff_pref`: nowhere density via non-extendable prefixes.
* `Papers.arxiv_2501_15192.isNowhereDense_prepend`: prepending a finite word preserves nowhere
  density.
* `Papers.arxiv_2501_15192.baireSpace_omegaSequence`: `ωSequence X` is a Baire space.
* `Papers.arxiv_2501_15192.isNowhereDense_of_isPi2_isMeagre`: meagre `Π₂`-sets are nowhere dense.
* `Papers.arxiv_2501_15192.hasBaireProperty_iff_baireMeasurableSet`: equivalence of Definition 1
  with Mathlib's `BaireMeasurableSet`.
* `Papers.arxiv_2501_15192.borel_hasBaireProperty`: every Borel set of Cantor space has the
  Baire property.
-/

public section

namespace Papers.arxiv_2501_15192

open Cslib Cslib.ωSequence Cslib.ωLanguage Set Filter Topology

variable {X : Type*}

/-! ### Prefixes and prefix-free languages -/

/-- Element access into `ξ.take n`. -/
private theorem getElem_take_eq {ξ : ωSequence X} {n k : ℕ} (hk : k < (ξ.take n).length) :
    (ξ.take n)[k] = ξ k := by
  have hkn : k < n := by simpa [length_take] using hk
  have h := getElem?_take (s := ξ) hkn
  rw [List.getElem?_eq_getElem hk] at h
  exact Option.some.inj h

/-- Taking `w.length` elements from `w ++ω η` recovers `w`. -/
theorem take_length_append (w : List X) (η : ωSequence X) :
    (w ++ω η).take w.length = w := by
  have h := append_take (x := w) (a := η) (n := 0)
  simpa using h.symm

/-- Taking `n ≤ w.length` elements from `w ++ω η` agrees with `w.take n`. -/
theorem take_append_le {w : List X} {η : ωSequence X} {n : ℕ} (hn : n ≤ w.length) :
    (w ++ω η).take n = w.take n := by
  have h : ((w ++ω η).take w.length).take n = (w ++ω η).take n := by
    rw [take_take, Nat.min_eq_right hn]
  rw [← h, take_length_append]

/-- Dropping `w.length` elements from `w ++ω η` recovers `η`. -/
private theorem drop_length_append (w : List X) (η : ωSequence X) :
    (w ++ω η).drop w.length = η := by
  simpa using drop_append_of_ge_length (xl := w) (xs := η) le_rfl

/-- The language of all finite prefixes of infinite words in an `ω`-language `F`. -/
def pref (F : ωLanguage X) : Language X :=
  { w : List X | ∃ ξ ∈ F, ∃ n : ℕ, ξ.take n = w }

theorem mem_pref_iff {F : ωLanguage X} {w : List X} :
    w ∈ pref F ↔ ∃ ξ ∈ F, ξ.take w.length = w := by
  constructor
  · rintro ⟨ξ, hξ, n, rfl⟩
    exact ⟨ξ, hξ, by rw [length_take]⟩
  · rintro ⟨ξ, hξ, hw⟩
    exact ⟨ξ, hξ, w.length, hw⟩

theorem mem_pref_iff_exists_append {F : ωLanguage X} {w : List X} :
    w ∈ pref F ↔ ∃ η : ωSequence X, w ++ω η ∈ F := by
  rw [mem_pref_iff]
  constructor
  · rintro ⟨ξ, hξ, hw⟩
    refine ⟨ξ.drop w.length, ?_⟩
    have happ := append_take_drop w.length ξ
    rw [hw] at happ
    rwa [happ]
  · rintro ⟨η, hη⟩
    exact ⟨w ++ω η, hη, take_length_append w η⟩

theorem pref_mono {F G : ωLanguage X} (h : F ≤ G) : pref F ≤ pref G := by
  intro w hw
  obtain ⟨ξ, hξ, n, rfl⟩ := hw
  exact ⟨ξ, h hξ, n, rfl⟩

/-- A language of finite words is *prefix-free* if no word in it is a proper prefix of another. -/
def IsPrefixFree (W : Language X) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, u <+: v → u = v

theorem isPrefixFree_iff {W : Language X} :
    IsPrefixFree W ↔ ∀ u ∈ W, ∀ v ∈ W, u <+: v → u = v :=
  Iff.rfl

/-! ### Topological characterizations in Cantor space -/

/-- The closure of `F ⊆ X^ω` consists of all `ξ` whose finite prefixes lie in `pref F`. -/
theorem mem_closure_iff_pref {F : ωLanguage X} {ξ : ωSequence X} :
    ξ ∈ F.closure ↔ ∀ n : ℕ, ξ.take n ∈ pref F := by
  change ξ ∈ _root_.closure F.toSet ↔ _
  rw [mem_closure_iff_nhds_basis (isTopologicalBasis_cylinders.nhds_hasBasis)]
  constructor
  · intro h n
    have hmem : ξ ∈ ξ.cylinder n := by simp [cylinder_def]
    obtain ⟨η, hηF, hηc⟩ := h (ξ.cylinder n) ⟨⟨ξ, n, rfl⟩, hmem⟩
    rw [mem_pref_iff]
    refine ⟨η, hηF, ?_⟩
    rw [length_take]
    rw [cylinder_def] at hηc
    apply List.ext_getElem
    · simp
    · intro k hk _
      rw [getElem_take_eq hk, getElem_take_eq]
      exact hηc k (by simpa [length_take] using hk)
  · rintro h _ ⟨⟨ys, n, rfl⟩, hξc⟩
    obtain ⟨η, hηF, hηw⟩ := (mem_pref_iff).mp (h n)
    refine ⟨η, hηF, ?_⟩
    rw [cylinder_def] at hξc ⊢
    intro k hk
    rw [length_take] at hηw
    have hget : (η.take n)[k]'(by simp [hk]) = (ξ.take n)[k]'(by simp [hk]) := by
      simp [hηw]
    rw [getElem_take_eq, getElem_take_eq] at hget
    exact hget.trans (hξc k hk)

/-- The open sets in Cantor space are precisely the `ω`-languages of the form `W * ⊤`. -/
theorem isOpen_iff_exists_hmul_top (E : ωLanguage X) :
    IsOpen E.toSet ↔ ∃ W : Language X, E = W * (⊤ : ωLanguage X) := by
  constructor
  · intro hE
    let W : Language X := { w : List X | ∀ η : ωSequence X, w ++ω η ∈ E }
    refine ⟨W, ?_⟩
    apply ωLanguage.mem_ext
    intro ξ
    rw [mem_hmul]
    constructor
    · intro hξ
      obtain ⟨n, hn⟩ := (ωSequence.isOpen_iff E.toSet).mp hE ξ hξ
      exact ⟨ξ.take n, hn, ξ.drop n, mem_top _, append_take_drop n ξ⟩
    · rintro ⟨w, hw, η, -, rfl⟩
      exact hw η
  · rintro ⟨W, rfl⟩
    rw [ωSequence.isOpen_iff]
    intro ξ hξ
    rw [← mem_def, mem_hmul] at hξ
    obtain ⟨w, hw, η, -, rfl⟩ := hξ
    refine ⟨w.length, fun ys => ?_⟩
    rw [take_length_append]
    exact append_mem_hmul hw (mem_top ys)

theorem isOpen_hmul_top (W : Language X) : IsOpen (W * (⊤ : ωLanguage X)).toSet :=
  (isOpen_iff_exists_hmul_top (W * (⊤ : ωLanguage X))).mpr ⟨W, rfl⟩

/-- An `ω`-language `F` is dense in `X^ω` iff `pref F = Set.univ` (for nonempty `X`). -/
theorem dense_iff_pref_eq_univ [Nonempty X] (F : ωLanguage X) :
    Dense F.toSet ↔ (pref F : Set (List X)) = Set.univ := by
  rw [ωSequence.dense_iff]
  constructor
  · intro hd
    refine Set.eq_univ_iff_forall.mpr fun w => ?_
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨η, hη⟩ := hd (w ++ω const x₀) w.length
    rw [take_length_append] at hη
    exact mem_pref_iff_exists_append.mpr ⟨η, hη⟩
  · intro hp xs n
    have hmem : xs.take n ∈ pref F := by
      rw [show (pref F : Set (List X)) = Set.univ from hp]
      trivial
    exact mem_pref_iff_exists_append.mp hmem

/-- An `ω`-language `F` is nowhere dense iff every prefix in `pref F` can be extended to a word
outside `pref F` (for nonempty `X`). -/
theorem isNowhereDense_iff_pref [Nonempty X] (F : ωLanguage X) :
    IsNowhereDense F.toSet ↔ ∀ w ∈ pref F, ∃ v : List X, w ++ v ∉ pref F := by
  rw [IsNowhereDense]
  constructor
  · intro hnd w hw
    by_contra hall
    push Not at hall
    obtain ⟨x₀⟩ := ‹Nonempty X›
    let ξ₀ : ωSequence X := w ++ω const x₀
    have hsub : ξ₀.cylinder w.length ⊆ _root_.closure F.toSet := by
      intro η hη
      rw [cylinder_eq_prepend_range] at hη
      obtain ⟨ζ, rfl⟩ := hη
      have htake : ξ₀.take w.length = w := take_length_append w (const x₀)
      rw [htake]
      change w ++ω ζ ∈ F.closure
      rw [mem_closure_iff_pref]
      intro n
      by_cases hn : n ≤ w.length
      · rw [take_append_le hn]
        obtain ⟨α, hα⟩ := mem_pref_iff_exists_append.mp hw
        refine mem_pref_iff_exists_append.mpr ⟨w.drop n ++ω α, ?_⟩
        rwa [← append_append_ωSequence, List.take_append_drop]
      · push Not at hn
        have hlen : n = w.length + (n - w.length) := by omega
        rw [hlen, ← append_take]
        exact hall (ζ.take (n - w.length))
    have hne : (interior (_root_.closure F.toSet)).Nonempty :=
      ⟨ξ₀, mem_interior.mpr ⟨ξ₀.cylinder w.length, hsub, isOpen_cylinder ξ₀ w.length,
        by simp [cylinder_def]⟩⟩
    exact hne.ne_empty hnd
  · intro h
    rw [Set.eq_empty_iff_forall_notMem]
    intro ξ hξ
    obtain ⟨U, hUsub, hUopen, hξU⟩ := mem_interior.mp hξ
    obtain ⟨ys, n, hξc, hcU⟩ := nhds_cylinders hξU hUopen
    have htake_eq : ξ.take n = ys.take n := by
      rw [cylinder_def] at hξc
      apply List.ext_getElem
      · simp
      · intro k hk _
        rw [getElem_take_eq hk, getElem_take_eq]
        exact hξc k (by simpa [length_take] using hk)
    have hξcl : ξ ∈ F.closure := hUsub hξU
    have hw : ξ.take n ∈ pref F := (mem_closure_iff_pref.mp hξcl) n
    obtain ⟨v, hv⟩ := h (ξ.take n) hw
    obtain ⟨x₀⟩ := ‹Nonempty X›
    let η : ωSequence X := (ξ.take n ++ v) ++ω const x₀
    have hηc : η ∈ ys.cylinder n := by
      rw [cylinder_eq_prepend_range]
      refine ⟨v ++ω const x₀, ?_⟩
      change ys.take n ++ω (v ++ω const x₀) = (ξ.take n ++ v) ++ω const x₀
      rw [← htake_eq, append_append_ωSequence]
    have hηcl : η ∈ F.closure := hUsub (hcU hηc)
    have hηpref : η.take (ξ.take n ++ v).length ∈ pref F :=
      (mem_closure_iff_pref.mp hηcl) (ξ.take n ++ v).length
    have hηtake : η.take (ξ.take n ++ v).length = ξ.take n ++ v :=
      take_length_append (ξ.take n ++ v) (const x₀)
    rw [hηtake] at hηpref
    exact hv hηpref

/-- Prepending a fixed finite word `w` is an open embedding of Cantor space into itself. -/
theorem isOpenEmbedding_append (w : List X) :
    Topology.IsOpenEmbedding (fun η : ωSequence X => w ++ω η) := by
  have hinj : Function.Injective (fun η : ωSequence X => w ++ω η) := by
    intro η₁ η₂ h
    have hd := congrArg (ωSequence.drop w.length) h
    rwa [drop_length_append, drop_length_append] at hd
  have hcont : Continuous (fun η : ωSequence X => w ++ω η) := by
    rw [continuous_def]
    intro s hs
    rw [ωSequence.isOpen_iff] at hs ⊢
    intro η hη
    obtain ⟨n, hn⟩ := hs (w ++ω η) hη
    refine ⟨n, fun ζ => ?_⟩
    have htake : (w ++ω (η.take n ++ω ζ)).take n = (w ++ω η).take n := by
      apply List.ext_getElem
      · simp
      · intro k hk _
        have hkn : k < n := by simpa [length_take] using hk
        rw [getElem_take_eq hk, getElem_take_eq]
        by_cases hkw : k < w.length
        · rw [get_append_left k w _ hkw, get_append_left k w _ hkw]
        · have hge : w.length ≤ k := Nat.le_of_not_lt hkw
          have hk_eq : k = w.length + (k - w.length) := by omega
          rw [hk_eq, get_append_right, get_append_right]
          have hsub : k - w.length < (η.take n).length := by
            rw [length_take]; omega
          rw [get_append_left (k - w.length) (η.take n) ζ hsub, getElem_take_eq hsub]
    have heq : (w ++ω η).take n ++ω (w ++ω (η.take n ++ω ζ)).drop n =
        w ++ω (η.take n ++ω ζ) := by
      rw [← htake, append_take_drop]
    rw [Set.mem_preimage, ← heq]
    exact hn _
  have hopen : IsOpenMap (fun η : ωSequence X => w ++ω η) := by
    intro U hU
    rw [ωSequence.isOpen_iff] at hU ⊢
    rintro _ ⟨η, hη, rfl⟩
    obtain ⟨m, hm⟩ := hU η hη
    refine ⟨w.length + m, fun ys => ?_⟩
    rw [← append_take, append_append_ωSequence]
    exact ⟨η.take m ++ω ys, hm ys, rfl⟩
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen

/-- If `F ⊆ X^ω` is nowhere dense, then `{w} * F` is also nowhere dense. -/
theorem isNowhereDense_prepend (w : List X) {F : ωLanguage X} (hF : IsNowhereDense F.toSet) :
    IsNowhereDense (({w} : Language X) * F).toSet := by
  have heq : (({w} : Language X) * F).toSet = (fun η : ωSequence X => w ++ω η) '' F.toSet := by
    ext ξ
    rw [← mem_def, mem_hmul]
    constructor
    · rintro ⟨u, hu, η, hη, rfl⟩
      have hwu : u = w := hu
      exact ⟨η, hη, by rw [hwu]⟩
    · rintro ⟨η, hη, rfl⟩
      exact ⟨w, rfl, η, hη, rfl⟩
  rw [heq]
  exact (isOpenEmbedding_append w).isInducing.isNowhereDense_image hF

/-! ### `Σ₂`, `Π₂`, Baire space, and the Baire property -/

/-- A `Σ₂`-set (`F_σ`-set): a countable union of closed sets. -/
def IsSigma2 (s : Set (ωSequence X)) : Prop :=
  ∃ f : ℕ → Set (ωSequence X), (∀ n, IsClosed (f n)) ∧ s = ⋃ n, f n

/-- A `Π₂`-set (`G_δ`-set): the complement of a `Σ₂`-set. -/
def IsPi2 (s : Set (ωSequence X)) : Prop :=
  IsSigma2 sᶜ

theorem isSigma2_compl_iff (s : Set (ωSequence X)) : IsSigma2 sᶜ ↔ IsPi2 s :=
  Iff.rfl

theorem isPi2_compl_iff (s : Set (ωSequence X)) : IsPi2 sᶜ ↔ IsSigma2 s := by
  simp [IsPi2]

/-- A set is `Π₂` if and only if it is `G_δ`. -/
theorem isPi2_iff_isGδ (s : Set (ωSequence X)) : IsPi2 s ↔ IsGδ s := by
  rw [IsPi2, IsSigma2, isGδ_iff_eq_iInter_nat]
  constructor
  · rintro ⟨f, hcl, hcompl⟩
    refine ⟨fun n => (f n)ᶜ, fun n => (hcl n).isOpen_compl, ?_⟩
    rw [← compl_compl s, hcompl, Set.compl_iUnion]
  · rintro ⟨g, hop, rfl⟩
    refine ⟨fun n => (g n)ᶜ, fun n => (hop n).isClosed_compl, ?_⟩
    rw [Set.compl_iInter]

theorem isSigma2_iff_isGδ_compl (s : Set (ωSequence X)) : IsSigma2 s ↔ IsGδ sᶜ := by
  rw [← isPi2_iff_isGδ, isPi2_compl_iff]

/-- Cantor space `ωSequence X` is a Baire space for every alphabet `X`. -/
theorem baireSpace_omegaSequence (X : Type*) : BaireSpace (ωSequence X) := by
  let _ : MetricSpace (ℕ → WithDiscreteTopology X) := PiNat.metricSpace
  have _ : CompleteSpace (ℕ → WithDiscreteTopology X) := PiNat.completeSpace
  exact Homeomorph.baireSpace Cslib.ωSequence.homeomorph.symm

/-- Every meagre `Π₂`-set in Cantor space is nowhere dense (Section 1.2, citing Kuratowski). -/
theorem isNowhereDense_of_isPi2_isMeagre {s : Set (ωSequence X)}
    (hpi : IsPi2 s) (hm : IsMeagre s) : IsNowhereDense s := by
  have _ : BaireSpace (ωSequence X) := baireSpace_omegaSequence X
  rw [IsNowhereDense]
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let U : Set (ωSequence X) := interior (_root_.closure s)
  have hUopen : IsOpen U := isOpen_interior
  have _ : Nonempty U := ⟨⟨x, hx⟩⟩
  have _ : BaireSpace U := hUopen.baireSpace
  have hGδ : IsGδ ((Subtype.val : U → ωSequence X) ⁻¹' s) :=
    ((isPi2_iff_isGδ s).mp hpi).preimage continuous_subtype_val
  have hmU : IsMeagre ((Subtype.val : U → ωSequence X) ⁻¹' s) :=
    hm.preimage_of_isOpenMap continuous_subtype_val hUopen.isOpenMap_subtype_val
  have hdense : Dense ((Subtype.val : U → ωSequence X) ⁻¹' s) := by
    rw [dense_iff_inter_open]
    rintro V hVopen ⟨⟨y, hyU⟩, hyV⟩
    obtain ⟨W, hWopen, rfl⟩ := isOpen_induced_iff.mp hVopen
    have hyW : y ∈ W ∩ U := ⟨hyV, hyU⟩
    have hycl : y ∈ _root_.closure s := interior_subset hyU
    obtain ⟨z, hzW, hzs⟩ := mem_closure_iff.mp hycl (W ∩ U) (hWopen.inter hUopen) hyW
    exact ⟨⟨z, hzW.2⟩, hzW.1, hzs⟩
  exact not_isMeagre_of_isGδ_of_dense hGδ hdense hmU

/-- **Definition 1 (`def.Baire`)**: A subset `F ⊆ X^ω` has the *Baire property* if there is an
open set `E ⊆ X^ω` such that `F Δ E` is of first Baire category (meagre). -/
def HasBaireProperty (F : ωLanguage X) : Prop :=
  ∃ E : ωLanguage X, IsOpen E.toSet ∧ IsMeagre (symmDiff F.toSet E.toSet)

theorem hasBaireProperty_iff {F : ωLanguage X} :
    HasBaireProperty F ↔
      ∃ E : ωLanguage X, IsOpen E.toSet ∧ IsMeagre (symmDiff F.toSet E.toSet) := by
  rfl

/-- Definition 1 (`HasBaireProperty`) is equivalent to Mathlib's `BaireMeasurableSet`. -/
theorem hasBaireProperty_iff_baireMeasurableSet (F : ωLanguage X) :
    HasBaireProperty F ↔ BaireMeasurableSet F.toSet := by
  rw [HasBaireProperty, BaireMeasurableSet.iff_residualEq_isOpen]
  constructor
  · rintro ⟨E, hEopen, hEm⟩
    refine ⟨E.toSet, hEopen, ?_⟩
    rw [Filter.eventuallyEqSet_iff]
    change (symmDiff F.toSet E.toSet)ᶜ ∈ residual (ωSequence X) at hEm
    filter_upwards [hEm] with ξ hξ
    simp only [Set.mem_compl_iff, Set.mem_symmDiff, not_or, not_and, not_not] at hξ
    exact ⟨hξ.1, hξ.2⟩
  · rintro ⟨U, hUopen, hUeq⟩
    refine ⟨ωLanguage.ofSet U, hUopen, ?_⟩
    change (symmDiff F.toSet U)ᶜ ∈ residual (ωSequence X)
    rw [Filter.eventuallyEqSet_iff] at hUeq
    filter_upwards [hUeq] with ξ hξ
    simp only [Set.mem_compl_iff, Set.mem_symmDiff, not_or, not_and]
    exact ⟨fun hF hU => hU (hξ.mp hF), fun hU hF => hF (hξ.mpr hU)⟩

/-- **Unnumbered Theorem (Section 2.3, lines 328–330)**: Every Borel set of the Cantor space has
the Baire property. -/
theorem borel_hasBaireProperty {F : ωLanguage X}
    (hF : @MeasurableSet (ωSequence X) (borel (ωSequence X)) F.toSet) :
    HasBaireProperty F := by
  rw [hasBaireProperty_iff_baireMeasurableSet]
  let _ : MeasurableSpace (ωSequence X) := borel (ωSequence X)
  have _ : BorelSpace (ωSequence X) := ⟨rfl⟩
  exact hF.baireMeasurableSet

end Papers.arxiv_2501_15192
