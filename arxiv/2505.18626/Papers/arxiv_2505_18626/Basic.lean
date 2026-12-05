module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A note on Automatic Baire
   property", arXiv:2505.18626, https://arxiv.org/abs/2505.18626. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Perfect

import Cslib.Computability.Automata.DA.Basic
import Cslib.Computability.Automata.NA.Pair
import Cslib.Computability.Languages.Language
import Cslib.Computability.Languages.RegularLanguage
import Cslib.Foundations.Data.OmegaSequence.Flatten
import Cslib.Foundations.Data.OmegaSequence.Init
import Cslib.Foundations.Data.OmegaSequence.Topology
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Preliminaries on Regular ω-Languages and the Cantor Space

This module formalizes Section 1 (`Preliminaries`, `sec.intro`) of Ludwig Staiger,
*A note on Automatic Baire property* (`arXiv:2505.18626`), built on `Cslib.ωSequence`,
`Cslib.ωLanguage`, `Cslib.ωLanguage.IsRegular`, and Mathlib's `IsNowhereDense` / `IsMeagre`.

## Main definitions

* `Papers.arxiv_2505_18626.wordCylinder`: the basic clopen ball `w · X^ω`.
* `Papers.arxiv_2505_18626.pref`: the set of finite prefixes `pref(F)` of an ω-language `F`.
* `Papers.arxiv_2505_18626.periodicWord`, `IsUltimatelyPeriodic`, `ultimatelyPeriodic`:
  periodic ω-words `v^ω`, ultimately periodic ω-words `w · v^ω`, and the ω-language `Ult`.
* `Papers.arxiv_2505_18626.infixLang` and `IsDisjunctive`: the ω-language `X* · w · X^ω` and
  disjunctive (rich) ω-words.

## Main results

* `Papers.arxiv_2505_18626.isRegular_compl` and `regularOmegaLanguageBooleanAlgebra`:
  Boolean-algebra closure of regular ω-languages (`th.regBool`, Part 1).
* `Papers.arxiv_2505_18626.exists_isUltimatelyPeriodic_of_isRegular_nonempty`: every nonempty
  regular ω-language contains an ultimately periodic ω-word (`th.regBool`, Part 2).
* `Papers.arxiv_2505_18626.mem_closure_iff_pref_subset`,
  `isOpen_iff_exists_language_hmul_top`, `dense_iff_pref_eq_top`,
  `isNowhereDense_iff_forall_pref`: Cantor-space characterizations (`sec.cantor`).
* `Papers.arxiv_2505_18626.exists_disjoint_infix_of_isRegular_isNowhereDense`: Staiger's (1976)
  infix-avoidance theorem for regular nowhere dense ω-languages.
* `Papers.arxiv_2505_18626.isRegular_closure`: the closure of a regular ω-language is regular.
* `Papers.arxiv_2505_18626.eq_empty_of_isMeagre_symmDiff_isOpen`: Property 2 (`pty.open`).
-/

public section

namespace Papers.arxiv_2505_18626

open Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Filter Set

variable {X : Type*}

/-! ### Word cylinders and prefixes -/

/-- The cylinder (basic clopen ball) `w · X^ω` of ω-words having `w` as a prefix. -/
def wordCylinder (w : List X) : Set (ωSequence X) :=
  (({w} : Language X) * (⊤ : ωLanguage X)).toSet

/-- Membership in `wordCylinder w` in terms of `++ω`. -/
theorem mem_wordCylinder_iff {w : List X} {ξ : ωSequence X} :
    ξ ∈ wordCylinder w ↔ ∃ η : ωSequence X, w ++ω η = ξ := by
  simp only [wordCylinder, ← ωLanguage.mem_def, ωLanguage.mem_hmul, Language.mem_singleton,
    ωLanguage.mem_top, true_and, exists_eq_left]

/-- Membership in `wordCylinder w` in terms of `take`. -/
theorem mem_wordCylinder_iff_take {w : List X} {ξ : ωSequence X} :
    ξ ∈ wordCylinder w ↔ ξ.take w.length = w := by
  rw [mem_wordCylinder_iff]
  constructor
  · rintro ⟨η, rfl⟩
    simpa using ωSequence.take_append_of_le_length w.length w η le_rfl
  · intro h
    refine ⟨ξ.drop w.length, ?_⟩
    conv_lhs => rw [← h]
    simp [ωSequence.length_take]

/-- Membership in `wordCylinder w` pointwise on indices `< w.length`. -/
theorem mem_wordCylinder_iff_forall {w : List X} {ξ : ωSequence X} :
    ξ ∈ wordCylinder w ↔ ∀ i (hi : i < w.length), ξ i = w[i] := by
  rw [mem_wordCylinder_iff_take]
  constructor
  · intro h i hi
    have := congrArg (fun l : List X ↦ l[i]?) h
    simpa [hi] using this
  · intro h
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simpa using h i hi2

/-- Prepending `w` lands in `wordCylinder w`. -/
theorem append_mem_wordCylinder (w : List X) (η : ωSequence X) :
    w ++ω η ∈ wordCylinder w :=
  mem_wordCylinder_iff.mpr ⟨η, rfl⟩

/-- The empty word cylinder is the whole space. -/
@[simp]
theorem wordCylinder_nil : wordCylinder ([] : List X) = Set.univ := by
  ext ξ
  simp [mem_wordCylinder_iff]

/-- Every word cylinder is nonempty whenever `X` is nonempty. -/
theorem wordCylinder_nonempty [Nonempty X] (w : List X) : (wordCylinder w).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨w ++ω ωSequence.const x, append_mem_wordCylinder w _⟩

/-- Every word cylinder is open in the Cantor topology on `ωSequence X`. -/
theorem isOpen_wordCylinder (w : List X) : IsOpen (wordCylinder w) := by
  rw [ωSequence.isOpen_iff]
  intro ξ hξ
  refine ⟨w.length, fun η ↦ ?_⟩
  rw [mem_wordCylinder_iff_take] at hξ ⊢
  rw [hξ]
  simpa using ωSequence.take_append_of_le_length w.length w η le_rfl

/-- Every word cylinder is closed in the Cantor topology on `ωSequence X`. -/
theorem isClosed_wordCylinder (w : List X) : IsClosed (wordCylinder w) := by
  rw [← isOpen_compl_iff, ωSequence.isOpen_iff]
  intro ξ hξ
  refine ⟨w.length, fun η hmem ↦ hξ ?_⟩
  rw [mem_wordCylinder_iff_take] at hmem ⊢
  have htake : (ξ.take w.length ++ω η).take w.length = ξ.take w.length := by
    have hle : w.length ≤ (ξ.take w.length).length := by simp
    simpa using ωSequence.take_append_of_le_length w.length (ξ.take w.length) η hle
  rwa [htake] at hmem

/-- Every word cylinder is clopen. -/
theorem isClopen_wordCylinder (w : List X) : IsClopen (wordCylinder w) :=
  ⟨isClosed_wordCylinder w, isOpen_wordCylinder w⟩

/-- A word cylinder equals a `Cslib.ωSequence.cylinder` around any of its points. -/
theorem wordCylinder_eq_cylinder {w : List X} {ξ : ωSequence X} (hξ : ξ ∈ wordCylinder w) :
    wordCylinder w = ξ.cylinder w.length := by
  rw [ωSequence.cylinder_eq_prepend_range, mem_wordCylinder_iff_take.mp hξ]
  ext ζ
  simp [mem_wordCylinder_iff]

/-- Word cylinders are antitonic under the prefix order. -/
theorem wordCylinder_subset_of_prefix {u v : List X} (h : u <+: v) :
    wordCylinder v ⊆ wordCylinder u := by
  obtain ⟨t, rfl⟩ := h
  intro ξ hξ
  obtain ⟨η, rfl⟩ := mem_wordCylinder_iff.mp hξ
  rw [ωSequence.append_append_ωSequence]
  exact append_mem_wordCylinder u _

/-- Two word cylinders overlap iff one word is a prefix of the other. -/
theorem prefix_or_prefix_of_mem_wordCylinder {u v : List X} {ξ : ωSequence X}
    (hu : ξ ∈ wordCylinder u) (hv : ξ ∈ wordCylinder v) : u <+: v ∨ v <+: u := by
  rw [mem_wordCylinder_iff_forall] at hu hv
  rcases le_total u.length v.length with hlen | hlen
  · left
    refine ⟨v.drop u.length, ?_⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      by_cases hi : i < u.length
      · rw [List.getElem_append_left hi, ← hu i hi, hv i (lt_of_lt_of_le hi hlen)]
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_drop]
        congr 1
        omega
  · right
    refine ⟨u.drop v.length, ?_⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      by_cases hi : i < v.length
      · rw [List.getElem_append_left hi, ← hv i hi, hu i (lt_of_lt_of_le hi hlen)]
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_drop]
        congr 1
        omega

/-- Extending a word cylinder by all single letters partitions the cylinder. -/
theorem wordCylinder_eq_iUnion_append_singleton (w : List X) :
    wordCylinder w = ⋃ x : X, wordCylinder (w ++ [x]) := by
  ext ξ
  simp only [mem_iUnion, mem_wordCylinder_iff_take]
  constructor
  · intro h
    refine ⟨ξ w.length, ?_⟩
    rw [List.length_append, List.length_singleton, ωSequence.take_succ', h]
  · rintro ⟨x, hx⟩
    rw [List.length_append, List.length_singleton, ωSequence.take_succ'] at hx
    exact List.append_inj_left' hx rfl

/-- Distinct single-letter extensions of a word give disjoint cylinders. -/
theorem pairwiseDisjoint_wordCylinder_append_singleton (w : List X) :
    Pairwise (fun x y : X ↦ Disjoint (wordCylinder (w ++ [x])) (wordCylinder (w ++ [y]))) := by
  intro x y hxy
  rw [Set.disjoint_left]
  intro ξ hx hy
  rw [mem_wordCylinder_iff_forall] at hx hy
  have h1 := hx w.length (by simp)
  have h2 := hy w.length (by simp)
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at h1 h2
  exact hxy (h1.symm.trans h2)

/-- Prepending a fixed word `w` is an open embedding `ωSequence X → ωSequence X`. -/
theorem isOpenEmbedding_append (w : List X) :
    Topology.IsOpenEmbedding (fun η : ωSequence X ↦ w ++ω η) := by
  have hcont : Continuous (fun η : ωSequence X ↦ w ++ω η) := by
    rw [continuous_def]
    intro s hs
    rw [ωSequence.isOpen_iff] at hs ⊢
    intro η hη
    obtain ⟨n, hn⟩ := hs (w ++ω η) hη
    refine ⟨n, fun ζ ↦ ?_⟩
    have hsub : (w ++ω η).take n <+: (w ++ω η).take (w.length + n) :=
      ωSequence.take_prefix_take_left n (w.length + n) (w ++ω η) (Nat.le_add_left n w.length)
    obtain ⟨t, ht⟩ := hsub
    have heq : w ++ω (η.take n ++ω ζ) = (w ++ω η).take n ++ω (t ++ω ζ) := by
      rw [← ωSequence.append_append_ωSequence, ωSequence.append_take, ← ht,
        ωSequence.append_append_ωSequence]
    change w ++ω (η.take n ++ω ζ) ∈ s
    rw [heq]
    exact hn (t ++ω ζ)
  have hinj : Function.Injective (fun η : ωSequence X ↦ w ++ω η) := by
    intro η₁ η₂ h
    exact ωSequence.append_right_injective w η₁ η₂ h
  have hopen : IsOpenMap (fun η : ωSequence X ↦ w ++ω η) := by
    intro s hs
    rw [ωSequence.isOpen_iff] at hs ⊢
    intro ξ hξ
    rcases hξ with ⟨η, hη, rfl⟩
    obtain ⟨n, hn⟩ := hs η hη
    refine ⟨w.length + n, fun ζ ↦ ?_⟩
    rw [← ωSequence.append_take, ωSequence.append_append_ωSequence]
    exact ⟨η.take n ++ω ζ, hn ζ, rfl⟩
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen

/-- The prefix language `pref(F)` of an ω-language `F ⊆ X^ω`. -/
def pref (F : ωLanguage X) : Language X :=
  { w : List X | ∃ η : ωSequence X, w ++ω η ∈ F }

/-- Membership in `pref F`. -/
theorem mem_pref_iff {F : ωLanguage X} {w : List X} :
    w ∈ pref F ↔ ∃ η : ωSequence X, w ++ω η ∈ F :=
  Iff.rfl

/-- `w ∈ pref F` iff the cylinder `w · X^ω` intersects `F`. -/
theorem mem_pref_iff_exists_mem_wordCylinder {F : ωLanguage X} {w : List X} :
    w ∈ pref F ↔ (F.toSet ∩ wordCylinder w).Nonempty := by
  constructor
  · rintro ⟨η, hη⟩
    exact ⟨w ++ω η, hη, append_mem_wordCylinder w η⟩
  · rintro ⟨ξ, hξF, hξw⟩
    obtain ⟨η, rfl⟩ := mem_wordCylinder_iff.mp hξw
    exact ⟨η, hξF⟩

/-- `pref F` is prefix-closed. -/
theorem pref_prefix_closed {F : ωLanguage X} {u v : List X} (huv : u <+: v) (hv : v ∈ pref F) :
    u ∈ pref F := by
  obtain ⟨t, rfl⟩ := huv
  obtain ⟨η, hη⟩ := hv
  exact ⟨t ++ω η, by rwa [← ωSequence.append_append_ωSequence]⟩

/-! ### Infix languages, ultimately periodic and disjunctive ω-words -/

/-- The ω-language `X* · w · X^ω` of ω-words containing `w` as an infix. -/
def infixLang (w : List X) : ωLanguage X :=
  ((⊤ : Language X) * ({w} : Language X)) * (⊤ : ωLanguage X)

/-- Membership in `infixLang w` means `w` occurs as an infix of `ξ`. -/
theorem mem_infixLang_iff {w : List X} {ξ : ωSequence X} :
    ξ ∈ infixLang w ↔ ∃ u : List X, ∃ η : ωSequence X, (u ++ w) ++ω η = ξ := by
  rw [infixLang, ωLanguage.mem_hmul]
  constructor
  · rintro ⟨x, hx, η, -, rfl⟩
    rw [Language.mem_mul] at hx
    obtain ⟨u, -, v, hv, rfl⟩ := hx
    rw [Language.mem_singleton] at hv
    subst hv
    exact ⟨u, η, rfl⟩
  · rintro ⟨u, η, rfl⟩
    refine ⟨u ++ w, ?_, η, ωLanguage.mem_top _, rfl⟩
    rw [Language.mem_mul]
    exact ⟨u, Set.mem_univ u, w, rfl, rfl⟩

/-- `infixLang w` is open in the Cantor space. -/
theorem isOpen_infixLang (w : List X) : IsOpen (infixLang w).toSet := by
  have heq : (infixLang w).toSet = ⋃ u : List X, wordCylinder (u ++ w) := by
    ext ξ
    simp [← ωLanguage.mem_def, mem_infixLang_iff, mem_wordCylinder_iff]
  rw [heq]
  exact isOpen_iUnion (fun u ↦ isOpen_wordCylinder (u ++ w))

/-- `infixLang w` is dense in the Cantor space (assuming `X` is nonempty). -/
theorem dense_infixLang [Nonempty X] (w : List X) : Dense (infixLang w).toSet := by
  rw [ωSequence.dense_iff]
  intro ξ n
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨w ++ω ωSequence.const x, ?_⟩
  rw [← ωLanguage.mem_def, mem_infixLang_iff]
  exact ⟨ξ.take n, ωSequence.const x, ωSequence.append_append_ωSequence _ _ _⟩

/-- `X^ω \ (X* · w · X^ω)` is closed and nowhere dense. -/
theorem isNowhereDense_compl_infixLang [Nonempty X] (w : List X) :
    IsNowhereDense (infixLang w)ᶜ.toSet := by
  rw [ωLanguage.compl_def, ωLanguage.toSet_ofSet]
  have hcl : IsClosed (infixLang w).toSetᶜ := (isOpen_infixLang w).isClosed_compl
  rw [hcl.isNowhereDense_iff, interior_compl, (dense_infixLang w).closure_eq, compl_univ]

/-- Every singleton language `{w}` is regular. -/
theorem isRegular_singleton_language (w : List X) : ({w} : Language X).IsRegular := by
  induction w with
  | nil => exact Language.IsRegular.one
  | cons a l ih =>
    have heq : ({a :: l} : Language X) = ({[a]} : Language X) * ({l} : Language X) := by
      ext u
      simp [Language.mem_mul, eq_comm]
    rw [heq]
    exact Language.IsRegular.mul (Language.IsRegular.char a) ih

/-- `infixLang w` is a regular ω-language. -/
theorem isRegular_infixLang (w : List X) : (infixLang w).IsRegular :=
  ωLanguage.IsRegular.hmul
    (Language.IsRegular.mul Language.IsRegular.top (isRegular_singleton_language w))
    ωLanguage.IsRegular.top

/-- The purely periodic ω-word `v^ω` for a nonempty finite word `v`. -/
def periodicWord (v : List X) (hv : v ≠ []) : ωSequence X :=
  ωSequence.mk fun n ↦ v[n % v.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hv))

/-- Coordinate formula for `periodicWord v hv`. -/
@[simp]
theorem periodicWord_apply (v : List X) (hv : v ≠ []) (n : ℕ) :
    periodicWord v hv n = v[n % v.length]'(Nat.mod_lt n (List.length_pos_iff.mpr hv)) := by
  simp only [periodicWord, ωSequence.get_fun]

/-- `periodicWord v hv` belongs to `{v}^ω`. -/
theorem periodicWord_mem_omegaPow [Inhabited X] (v : List X) (hv : v ≠ []) :
    periodicWord v hv ∈ ({v} : Language X)^ω := by
  rw [ωLanguage.mem_omegaPow]
  refine ⟨ωSequence.const v, ?_, fun k ↦ by simp [Language.mem_sub_one, hv]⟩
  have hpos : ∀ k, 0 < (ωSequence.const v k).length := fun _ ↦ List.length_pos_iff.mpr hv
  have hcum : ∀ k, (ωSequence.const v).cumLen k = k * v.length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ωSequence.cumLen_succ, ih, ωSequence.get_const]
      ring
  ext n
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  have hdiv : n = (n / v.length) * v.length + n % v.length := by
    rw [mul_comm]
    exact (Nat.div_add_mod n v.length).symm
  have hmod : n % v.length < (ωSequence.const v (n / v.length)).length := by
    simpa using Nat.mod_lt n hvpos
  have hget := ωSequence.flatten_get_add (ωSequence.const v) hmod hpos
  rw [hcum, ← hdiv] at hget
  simpa [periodicWord_apply] using hget

/-- An ω-word `ξ ∈ X^ω` is *ultimately periodic* if `ξ = w · v^ω` for some `w, v ∈ X*` with
`v ≠ []`. -/
def IsUltimatelyPeriodic (ξ : ωSequence X) : Prop :=
  ∃ (w v : List X) (hv : v ≠ []), w ++ω periodicWord v hv = ξ

/-- The ω-language `Ult` of all ultimately periodic ω-words over `X`. -/
def ultimatelyPeriodic (X : Type*) : ωLanguage X :=
  ωLanguage.ofSet { ξ : ωSequence X | IsUltimatelyPeriodic ξ }

/-- Membership in `ultimatelyPeriodic X`. -/
theorem mem_ultimatelyPeriodic_iff {ξ : ωSequence X} :
    ξ ∈ ultimatelyPeriodic X ↔ IsUltimatelyPeriodic ξ :=
  Iff.rfl

/-- An ω-word `ζ ∈ X^ω` is *disjunctive* (or *rich*) if every finite word `w ∈ X*` occurs as an
infix of `ζ`, i.e., `ζ ∈ ⋂_{w ∈ X*} X* · w · X^ω`. -/
def IsDisjunctive (ζ : ωSequence X) : Prop :=
  ∀ w : List X, ζ ∈ infixLang w

/-- Characterization of `IsDisjunctive`. -/
theorem isDisjunctive_iff {ζ : ωSequence X} :
    IsDisjunctive ζ ↔ ∀ w : List X, ζ ∈ infixLang w :=
  Iff.rfl

/-- No ultimately periodic ω-word over a nontrivial alphabet is disjunctive. -/
theorem IsUltimatelyPeriodic.not_isDisjunctive [Nontrivial X] {ξ : ωSequence X}
    (hξ : IsUltimatelyPeriodic ξ) : ¬ IsDisjunctive ξ := by
  intro hdisj
  rcases hξ with ⟨w, v, hv, rfl⟩
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  let b : X := v[0]'hvpos
  obtain ⟨a, hab⟩ := exists_ne b
  have hmem := hdisj (List.replicate (w.length + v.length) a)
  rw [mem_infixLang_iff] at hmem
  obtain ⟨u, η, heq⟩ := hmem
  let d : ℕ := (v.length - u.length % v.length) % v.length
  have hd_lt : d < v.length := Nat.mod_lt _ hvpos
  have hlhs : ((u ++ List.replicate (w.length + v.length) a) ++ω η) (u.length + (w.length + d)) =
      a := by
    have hlt :
        u.length + (w.length + d) < (u ++ List.replicate (w.length + v.length) a).length := by
      rw [List.length_append, List.length_replicate]
      omega
    rw [ωSequence.get_append_left _ _ _ hlt,
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp [List.getElem_replicate]
  have hrhs : (w ++ω periodicWord v hv) (u.length + (w.length + d)) = b := by
    have hge : w.length ≤ u.length + (w.length + d) := by omega
    rw [ωSequence.get_append_right' hge, periodicWord_apply]
    have hsub : u.length + (w.length + d) - w.length = u.length + d := by omega
    have hmod : (u.length + d) % v.length = 0 := by
      have h1 : (u.length + d) % v.length =
          (u.length % v.length + (v.length - u.length % v.length)) % v.length := by
        simp [d, Nat.add_mod]
      have h2 : u.length % v.length + (v.length - u.length % v.length) = v.length :=
        Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ hvpos))
      rw [h1, h2, Nat.mod_self]
    simp [b, hsub, hmod]
  rw [heq] at hlhs
  exact hab (hlhs.symm.trans hrhs)

/-! ### Cantor-space topological properties of `ωSequence X` -/

/-- `ωSequence X` is compact when `X` is finite. -/
theorem compactSpace_omegaSequence [Finite X] : CompactSpace (ωSequence X) := by
  have : Finite (WithDiscreteTopology X) :=
    Finite.of_equiv X (WithTopology.equiv X (⊥ : TopologicalSpace X)).symm
  have : CompactSpace (WithDiscreteTopology X) := Finite.compactSpace
  exact ωSequence.homeomorph.symm.compactSpace

/-- `ωSequence X` is Hausdorff (`T2Space`). -/
theorem t2Space_omegaSequence : T2Space (ωSequence X) :=
  ωSequence.homeomorph.symm.t2Space

/-- `ωSequence X` is second countable when `X` is countable. -/
theorem secondCountableTopology_omegaSequence [Countable X] :
    SecondCountableTopology (ωSequence X) := by
  have : Countable (WithDiscreteTopology X) :=
    (WithTopology.equiv X (⊥ : TopologicalSpace X)).symm.surjective.countable
  have : SecondCountableTopology (WithDiscreteTopology X) := inferInstance
  exact ωSequence.homeomorph.isInducing.secondCountableTopology

/-- `ωSequence X` is a Baire space when `X` is finite. -/
theorem baireSpace_omegaSequence [Finite X] : BaireSpace (ωSequence X) := by
  have : CompactSpace (ωSequence X) := compactSpace_omegaSequence
  have : T2Space (ωSequence X) := t2Space_omegaSequence
  exact BaireSpace.of_t2Space_locallyCompactSpace

/-- `ωSequence X` is a perfect space when `X` is nontrivial. -/
theorem perfectSpace_omegaSequence [Nontrivial X] : PerfectSpace (ωSequence X) := by
  refine ⟨fun ξ _ ↦ ?_⟩
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨V, hVsub, hVopen, hξV⟩ := mem_nhds_iff.mp hU
  obtain ⟨ys, n, hξc, hysub⟩ := ωSequence.nhds_cylinders hξV hVopen
  obtain ⟨a, ha⟩ := exists_ne (ξ n)
  let ζ : ωSequence X := ξ.take n ++ω ωSequence.const a
  refine ⟨ζ, ⟨hVsub (hysub ?_), Set.mem_univ _⟩, ?_⟩
  · rw [ωSequence.cylinder_def] at hξc ⊢
    intro k hk
    have h1 : ζ k = ξ k := by
      have hlt : k < (ξ.take n).length := by simpa using hk
      rw [ωSequence.get_append_left _ _ _ hlt, ωSequence.take_get]
    rw [h1, hξc k hk]
  · intro hEq
    have h1 : ζ n = a := by
      have hge : (ξ.take n).length ≤ n := by simp
      rw [ωSequence.get_append_right' hge, ωSequence.get_const]
    rw [hEq] at h1
    exact ha h1.symm

/-- Every countable subset of Cantor space `X^ω` (with `|X| ≥ 2`) is meagre. -/
theorem isMeagre_of_countable [Nontrivial X] {s : Set (ωSequence X)} (hs : s.Countable) :
    IsMeagre s := by
  have hsingle : ∀ ξ : ωSequence X, IsNowhereDense ({ξ} : Set (ωSequence X)) := by
    intro ξ
    have : T1Space (ωSequence X) := by
      have : T2Space (ωSequence X) := t2Space_omegaSequence
      infer_instance
    rw [isClosed_singleton.isNowhereDense_iff]
    ext ζ
    simp only [mem_interior_iff_mem_nhds, mem_empty_iff_false, iff_false]
    intro hnhds
    obtain ⟨U, hUsub, hUopen, hζU⟩ := mem_nhds_iff.mp hnhds
    have hζeq : ζ = ξ := by simpa using hUsub hζU
    subst hζeq
    obtain ⟨ys, n, hζc, hysub⟩ := ωSequence.nhds_cylinders hζU hUopen
    obtain ⟨a, ha⟩ := exists_ne (ζ n)
    let η : ωSequence X := ζ.take n ++ω ωSequence.const a
    have hη_in : η ∈ ({ζ} : Set (ωSequence X)) := by
      apply hUsub
      apply hysub
      rw [ωSequence.cylinder_def] at hζc ⊢
      intro k hk
      have hlt : k < (ζ.take n).length := by simpa using hk
      rw [ωSequence.get_append_left _ _ _ hlt, ωSequence.take_get]
      exact hζc k hk
    have hηeq : η = ζ := by simpa using hη_in
    have h1 : η n = a := by
      have hge : (ζ.take n).length ≤ n := by simp
      rw [ωSequence.get_append_right' hge, ωSequence.get_const]
    rw [hηeq] at h1
    exact ha h1.symm
  have hbi : s = ⋃ ξ ∈ s, ({ξ} : Set (ωSequence X)) := by
    ext ξ
    simp
  rw [hbi]
  exact isMeagre_biUnion hs (fun ξ _ ↦ (hsingle ξ).isMeagre)

/-- **Property 2 (`pty.open`)**: In Cantor space `X^ω`, if `F` is meagre and `E` is open with
`F Δ E` meagre, then `E = ∅`. -/
theorem eq_empty_of_isMeagre_symmDiff_isOpen [Finite X] {F E : ωLanguage X}
    (hF : IsMeagre F.toSet) (hE : IsOpen E.toSet)
    (hdiff : IsMeagre (symmDiff F.toSet E.toSet)) : E = ⊥ := by
  have : BaireSpace (ωSequence X) := baireSpace_omegaSequence
  have hsub : E.toSet ⊆ symmDiff F.toSet E.toSet ∪ F.toSet := by
    intro ξ hξE
    by_cases hξF : ξ ∈ F.toSet
    · exact Or.inr hξF
    · exact Or.inl (Or.inr ⟨hξE, hξF⟩)
  have hEmeagre : IsMeagre E.toSet := (hdiff.union hF).mono hsub
  by_contra hne
  have hnonempty : E.toSet.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    exact hne (ωLanguage.ext hemp)
  exact not_isMeagre_of_isOpen hE hnonempty hEmeagre

/-! ### Cantor-space characterizations (`sec.cantor`) -/

/-- `ξ ∈ closure F` iff every finite prefix of `ξ` lies in `pref F` (`main.tex:129`). -/
theorem mem_closure_iff_pref_subset {F : ωLanguage X} {ξ : ωSequence X} :
    ξ ∈ F.closure ↔ ∀ n : ℕ, ξ.take n ∈ pref F := by
  rw [ωLanguage.mem_def, ωLanguage.closure, ωLanguage.toSet_ofSet, mem_closure_iff]
  constructor
  · intro h n
    obtain ⟨ζ, hζc, hζF⟩ := h (ξ.cylinder n) (ωSequence.isOpen_cylinder ξ n)
      (by simp [ωSequence.cylinder_def])
    rw [ωSequence.cylinder_eq_prepend_range, mem_range] at hζc
    obtain ⟨η, rfl⟩ := hζc
    exact ⟨η, hζF⟩
  · intro h U hUopen hξU
    obtain ⟨ys, n, hξc, hysub⟩ := ωSequence.nhds_cylinders hξU hUopen
    obtain ⟨η, hη⟩ := h n
    refine ⟨ξ.take n ++ω η, hysub ?_, hη⟩
    rw [ωSequence.cylinder_def] at hξc ⊢
    intro k hk
    have hlt : k < (ξ.take n).length := by simpa using hk
    rw [ωSequence.get_append_left _ _ _ hlt, ωSequence.take_get]
    exact hξc k hk

/-- Open sets in Cantor space are precisely the ω-languages of the form `W · X^ω`
(`main.tex:130-131`). -/
theorem isOpen_iff_exists_language_hmul_top {E : ωLanguage X} :
    IsOpen E.toSet ↔ ∃ W : Language X, E = W * (⊤ : ωLanguage X) := by
  constructor
  · intro hE
    let W : Language X := { w : List X | wordCylinder w ⊆ E.toSet }
    refine ⟨W, ?_⟩
    apply ωLanguage.mem_ext
    intro ξ
    rw [ωLanguage.mem_hmul]
    constructor
    · intro hξ
      rw [ωSequence.isOpen_iff] at hE
      obtain ⟨n, hn⟩ := hE ξ hξ
      refine ⟨ξ.take n, ?_, ξ.drop n, ωLanguage.mem_top _, ωSequence.append_take_drop n ξ⟩
      intro ζ hζ
      obtain ⟨η, rfl⟩ := mem_wordCylinder_iff.mp hζ
      exact hn η
    · rintro ⟨w, hw, η, -, rfl⟩
      exact hw (append_mem_wordCylinder w η)
  · rintro ⟨W, rfl⟩
    have heq : (W * (⊤ : ωLanguage X)).toSet = ⋃ w ∈ W, wordCylinder w := by
      ext ξ
      simp [← ωLanguage.mem_def, ωLanguage.mem_hmul, mem_wordCylinder_iff]
    rw [heq]
    exact isOpen_biUnion (fun w _ ↦ isOpen_wordCylinder w)

/-- `F` is dense in `X^ω` iff `pref F = X*` (`main.tex:138`). -/
theorem dense_iff_pref_eq_top [Nonempty X] {F : ωLanguage X} :
    Dense F.toSet ↔ pref F = (⊤ : Language X) := by
  rw [ωSequence.dense_iff]
  constructor
  · intro h
    ext w
    simp only [mem_pref_iff]
    constructor
    · intro _
      exact Set.mem_univ w
    · intro _
      obtain ⟨x⟩ := ‹Nonempty X›
      have htake : (w ++ω ωSequence.const x).take w.length = w := by
        simpa using ωSequence.take_append_of_le_length w.length w (ωSequence.const x) le_rfl
      obtain ⟨η, hη⟩ := h (w ++ω ωSequence.const x) w.length
      rw [htake] at hη
      exact ⟨η, hη⟩
  · intro h ξ n
    have hmem : ξ.take n ∈ pref F := by
      rw [h]
      exact Set.mem_univ _
    exact hmem

/-- `F` is nowhere dense in `X^ω` iff every `v ∈ pref F` has an extension `v ++ w ∉ pref F`
(`main.tex:141-142`). -/
theorem isNowhereDense_iff_forall_pref [Nonempty X] {F : ωLanguage X} :
    IsNowhereDense F.toSet ↔ ∀ v ∈ pref F, ∃ w : List X, v ++ w ∉ pref F := by
  rw [IsNowhereDense]
  constructor
  · intro h v _
    by_contra hall
    push Not at hall
    have hsub : wordCylinder v ⊆ closure F.toSet := by
      intro ξ hξ
      have hmem : ξ ∈ F.closure := by
        rw [mem_closure_iff_pref_subset]
        intro n
        rcases le_total n v.length with hle | hle
        · have hv : v ∈ pref F := by simpa using hall []
          have hpref : ξ.take n <+: v := by
            rw [← mem_wordCylinder_iff_take.mp hξ]
            exact ωSequence.take_prefix_take_left n v.length ξ hle
          exact pref_prefix_closed hpref hv
        · have heq : ξ.take n = v ++ (ξ.drop v.length).take (n - v.length) := by
            have hn : n = v.length + (n - v.length) := (Nat.add_sub_of_le hle).symm
            conv_lhs => rw [hn]
            rw [ωSequence.take_add, mem_wordCylinder_iff_take.mp hξ]
          rw [heq]
          exact hall ((ξ.drop v.length).take (n - v.length))
      exact hmem
    have hopen : wordCylinder v ⊆ interior (closure F.toSet) :=
      interior_maximal hsub (isOpen_wordCylinder v)
    rw [h] at hopen
    obtain ⟨ξ, hξ⟩ := wordCylinder_nonempty (X := X) v
    exact hopen hξ
  · intro h
    ext ξ
    simp only [mem_interior_iff_mem_nhds, mem_empty_iff_false, iff_false]
    intro hnhds
    obtain ⟨U, hUsub, hUopen, hξU⟩ := mem_nhds_iff.mp hnhds
    obtain ⟨ys, n, hξc, hysub⟩ := ωSequence.nhds_cylinders hξU hUopen
    let v : List X := ys.take n
    have hvc : wordCylinder v ⊆ closure F.toSet := by
      intro ζ hζ
      apply hUsub
      apply hysub
      rw [ωSequence.cylinder_eq_prepend_range]
      exact mem_wordCylinder_iff.mp hζ
    have hvpref : v ∈ pref F := by
      have hξv : ξ ∈ wordCylinder v := by
        rw [wordCylinder_eq_cylinder (append_mem_wordCylinder v (ys.drop n))]
        simpa [v, ωSequence.append_take_drop] using hξc
      have hcl : ξ ∈ F.closure := hvc hξv
      have := (mem_closure_iff_pref_subset.mp hcl) v.length
      rwa [mem_wordCylinder_iff_take.mp hξv] at this
    obtain ⟨w, hw⟩ := h v hvpref
    obtain ⟨η, hη⟩ := wordCylinder_nonempty (X := X) (v ++ w)
    have hηcl : η ∈ F.closure := hvc (wordCylinder_subset_of_prefix ⟨w, rfl⟩ hη)
    have htake := mem_closure_iff_pref_subset.mp hηcl (v ++ w).length
    rw [mem_wordCylinder_iff_take.mp hη] at htake
    exact hw htake

/-! ### Regular ω-languages: Boolean algebra, ultimately periodic words, and closure -/

/-- Transporting regularity along a bijection of alphabets. -/
private theorem isRegular_map_equiv {Y : Type*} (e : X ≃ Y) {p : ωLanguage X}
    (hp : p.IsRegular) : (p.map e).IsRegular := by
  obtain ⟨State, hfin, na, rfl⟩ := hp
  let na' : NA.Buchi State Y := {
    Tr s y t := na.Tr s (e.symm y) t
    start := na.start
    accept := na.accept
  }
  refine ⟨State, hfin, na', ?_⟩
  apply ωLanguage.mem_ext
  intro ys
  simp only [ωLanguage.map_def, ωLanguage.mem_def, mem_image]
  constructor
  · rintro ⟨ss, ⟨hstart, hexec⟩, hacc⟩
    refine ⟨ys.map e.symm, ⟨ss, ⟨hstart, ?_⟩, hacc⟩, ?_⟩
    · intro n
      simpa [na'] using hexec n
    · ext n
      simp
  · rintro ⟨xs, ⟨ss, ⟨hstart, hexec⟩, hacc⟩, rfl⟩
    refine ⟨ss, ⟨hstart, ?_⟩, hacc⟩
    intro n
    simpa [na'] using hexec n

/-- Universe-polymorphic complementation of regular ω-languages over any finite alphabet
(`th.regBool`, Part 1). -/
theorem isRegular_compl [Finite X] {p : ωLanguage X} (hp : p.IsRegular) : (pᶜ).IsRegular := by
  by_cases hne : Nonempty X
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
    have hn : 0 < n := by
      have : Nonempty (Fin n) := ⟨e (Classical.arbitrary X)⟩
      exact Fin.pos_iff_nonempty.mpr this
    have : Inhabited (Fin n) := ⟨⟨0, hn⟩⟩
    have hmap : (p.map e).IsRegular := isRegular_map_equiv e hp
    have hcompl : ((p.map e)ᶜ).IsRegular := ωLanguage.IsRegular.compl hmap
    have hback : (((p.map e)ᶜ).map e.symm).IsRegular := isRegular_map_equiv e.symm hcompl
    have heq : ((p.map e)ᶜ).map e.symm = pᶜ := by
      apply ωLanguage.mem_ext
      intro xs
      simp only [ωLanguage.map_def, ωLanguage.compl_def, ωLanguage.mem_def,
        mem_image, mem_compl_iff]
      constructor
      · rintro ⟨ys, hys, rfl⟩ hmem
        apply hys
        refine ⟨ys.map e.symm, hmem, ?_⟩
        ext k
        simp
      · intro hnot
        refine ⟨xs.map e, ?_, ?_⟩
        · rintro ⟨xs', hxs', hEq⟩
          have hxx : xs' = xs := by
            ext k
            have := congrArg (fun s : ωSequence (Fin n) ↦ s k) hEq
            simp only [ωSequence.get_map] at this
            exact e.injective this
          exact hnot (hxx ▸ hxs')
        · ext k
          simp
    rwa [heq] at hback
  · have : IsEmpty X := not_nonempty_iff.mp hne
    have hbot : pᶜ = ⊥ := ωLanguage.eq_bot_ofIsEmpty pᶜ
    rw [hbot]
    exact ωLanguage.IsRegular.bot

/-- **Theorem 1 (`th.regBool`, Part 1)**: The regular ω-languages over a finite alphabet form a
Boolean algebra. -/
@[instance_reducible]
noncomputable def regularOmegaLanguageBooleanAlgebra (X : Type*) [Finite X] :
    BooleanAlgebra { F : ωLanguage X // F.IsRegular } where
  sup F G := ⟨F.1 ⊔ G.1, ωLanguage.IsRegular.sup F.2 G.2⟩
  le F G := F.1 ≤ G.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf F G := ⟨F.1 ⊓ G.1, ωLanguage.IsRegular.inf F.2 G.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  le_sup_inf F G H := le_sup_inf (x := F.1) (y := G.1) (z := H.1)
  top := ⟨⊤, ωLanguage.IsRegular.top⟩
  le_top _ := le_top
  bot := ⟨⊥, ωLanguage.IsRegular.bot⟩
  bot_le _ := bot_le
  compl F := ⟨F.1ᶜ, isRegular_compl F.2⟩
  sdiff F G := ⟨F.1 ⊓ G.1ᶜ, ωLanguage.IsRegular.inf F.2 (isRegular_compl G.2)⟩
  sdiff_eq _ _ := Subtype.ext sdiff_eq
  himp F G := ⟨G.1 ⊔ F.1ᶜ, ωLanguage.IsRegular.sup G.2 (isRegular_compl F.2)⟩
  inf_compl_le_bot F := (inf_compl_eq_bot (a := F.1)).le
  top_le_sup_compl F := (sup_compl_eq_top (x := F.1)).ge
  himp_eq F G := Subtype.ext rfl

/-- **Theorem 1 (`th.regBool`, Part 2)**: Every nonempty regular ω-language contains an ultimately
periodic ω-word. -/
theorem exists_isUltimatelyPeriodic_of_isRegular_nonempty {F : ωLanguage X}
    (hF : F.IsRegular) (hne : F.toSet.Nonempty) :
    ∃ ξ ∈ F, IsUltimatelyPeriodic ξ := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  have : Inhabited X := ⟨ξ₀ 0⟩
  obtain ⟨State, hfin, na, rfl⟩ := hF
  have hξ₀' : ξ₀ ∈ ωAcceptor.language na := hξ₀
  rw [NA.Buchi.language_eq_fin_iSup_hmul_omegaPow] at hξ₀' ⊢
  rw [ωLanguage.mem_iSup] at hξ₀'
  obtain ⟨s, hs⟩ := hξ₀'
  rw [ωLanguage.mem_iSup] at hs
  obtain ⟨hs_start, hs⟩ := hs
  rw [ωLanguage.mem_iSup] at hs
  obtain ⟨t, ht⟩ := hs
  rw [ωLanguage.mem_iSup] at ht
  obtain ⟨ht_acc, hwv⟩ := ht
  rw [ωLanguage.mem_hmul] at hwv
  obtain ⟨w, hw, η, hη, _⟩ := hwv
  rw [ωLanguage.mem_omegaPow] at hη
  obtain ⟨xls, _, hxls⟩ := hη
  have hv_mem : xls 0 ∈ na.pairLang t t - 1 := hxls 0
  rw [Language.mem_sub_one] at hv_mem
  obtain ⟨hv_pair, hv_ne⟩ := hv_mem
  refine ⟨w ++ω periodicWord (xls 0) hv_ne, ?_, ⟨w, xls 0, hv_ne, rfl⟩⟩
  rw [ωLanguage.mem_iSup]
  refine ⟨s, ?_⟩
  rw [ωLanguage.mem_iSup]
  refine ⟨hs_start, ?_⟩
  rw [ωLanguage.mem_iSup]
  refine ⟨t, ?_⟩
  rw [ωLanguage.mem_iSup]
  refine ⟨ht_acc, ?_⟩
  rw [ωLanguage.mem_hmul]
  refine ⟨w, hw, periodicWord (xls 0) hv_ne, ?_, rfl⟩
  have hsub : ({xls 0} : Language X) ≤ na.pairLang t t := by
    intro u hu
    have hu' : u = xls 0 := hu
    rwa [hu']
  exact ωLanguage.le_omegaPow_congr hsub (periodicWord_mem_omegaPow (xls 0) hv_ne)

/-- The prefix language `pref F` of a regular ω-language `F` is a regular language. -/
theorem isRegular_pref {F : ωLanguage X} (hF : F.IsRegular) : (pref F).IsRegular := by
  obtain ⟨State, hfin, na, rfl⟩ := hF
  let nonemptyStates : Set State :=
    { q : State | ∃ (η : ωSequence X) (ss : ωSequence State),
        ss 0 = q ∧ na.OmegaExecution ss η ∧ ∃ᶠ k in atTop, ss k ∈ na.accept }
  have heq : pref (ωAcceptor.language na) =
      ⨆ s ∈ na.start, ⨆ t ∈ nonemptyStates, na.pairLang s t := by
    ext w
    simp only [mem_pref_iff, Language.mem_biSup, LTS.mem_pairLang, ωAcceptor.mem_language]
    constructor
    · rintro ⟨η, ss, ⟨hstart, hexec⟩, hacc⟩
      refine ⟨ss 0, hstart, ss w.length, ?_, ?_⟩
      · refine ⟨η, ss.drop w.length, by simp, ?_, ?_⟩
        · intro n
          have hstep := hexec (w.length + n)
          have h1 : (w ++ω η) (w.length + n) = η n := ωSequence.get_append_right n w η
          simpa [ωSequence.get_drop, h1, Nat.add_assoc] using hstep
        · exact (ωSequence.drop_frequently_iff_frequently w.length).mpr hacc
      · have hm := LTS.OmegaExecution.extract_mTr hexec (Nat.zero_le w.length)
        have hweq : (w ++ω η).extract 0 w.length = w := by
          rw [ωSequence.extract_eq_take]
          simpa using ωSequence.take_append_of_le_length w.length w η le_rfl
        rwa [hweq] at hm
    · rintro ⟨s, hs, t, ⟨η, ss, hss0, hexec, hacc⟩, hmtr⟩
      obtain ⟨xss, hxss_exec, hxss_start, -, hxss_drop⟩ :=
        LTS.OmegaExecution.append hmtr hexec hss0
      refine ⟨η, xss, ⟨by rwa [hxss_start], hxss_exec⟩, ?_⟩
      rw [← ωSequence.drop_frequently_iff_frequently w.length, hxss_drop]
      exact hacc
  rw [heq]
  exact Language.IsRegular.iSup (fun s _ ↦
    Language.IsRegular.iSup (fun t _ ↦ LTS.pairLang_regular))

/-- The topological closure `F.closure` of a regular ω-language `F` over a finite alphabet is
regular. -/
theorem isRegular_closure [Finite X] {F : ωLanguage X} (hF : F.IsRegular) :
    F.closure.IsRegular := by
  have hcompl_eq : (F.closure)ᶜ = (pref F)ᶜ * (⊤ : ωLanguage X) := by
    apply ωLanguage.mem_ext
    intro ξ
    rw [ωLanguage.mem_compl, mem_closure_iff_pref_subset, ωLanguage.mem_hmul]
    push Not
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨ξ.take n, hn, ξ.drop n, ωLanguage.mem_top _, ωSequence.append_take_drop n ξ⟩
    · rintro ⟨w, hw, η, -, rfl⟩
      refine ⟨w.length, ?_⟩
      have htake : (w ++ω η).take w.length = w := by
        simpa using ωSequence.take_append_of_le_length w.length w η le_rfl
      rwa [htake]
  have hcompl_reg : (F.closure)ᶜ.IsRegular := by
    rw [hcompl_eq]
    exact ωLanguage.IsRegular.hmul (Language.IsRegular.compl (isRegular_pref hF))
      ωLanguage.IsRegular.top
  have := isRegular_compl hcompl_reg
  rwa [compl_compl] at this

/-- For any open set `E`, `closure E \ E` is nowhere dense. -/
theorem isNowhereDense_closure_diff_of_isOpen {E : ωLanguage X} (hE : IsOpen E.toSet) :
    IsNowhereDense (E.closure.toSet \ E.toSet) := by
  have hcl : IsClosed (E.closure.toSet \ E.toSet) := isClosed_closure.sdiff hE
  rw [hcl.isNowhereDense_iff]
  ext ξ
  simp only [mem_interior_iff_mem_nhds, mem_empty_iff_false, iff_false]
  intro hnhds
  obtain ⟨U, hUsub, hUopen, hξU⟩ := mem_nhds_iff.mp hnhds
  have hξcl : ξ ∈ closure E.toSet := (hUsub hξU).1
  obtain ⟨ζ, hζU, hζE⟩ := mem_closure_iff.mp hξcl U hUopen hξU
  exact (hUsub hζU).2 hζE

/-- For any open regular ω-language `E` over a finite alphabet, `closure E \ E` is regular and
nowhere dense (`main.tex:391`). -/
theorem isRegular_closure_diff_of_isOpen [Finite X] {E : ωLanguage X} (hEreg : E.IsRegular) :
    (E.closure ⊓ Eᶜ).IsRegular :=
  ωLanguage.IsRegular.inf (isRegular_closure hEreg) (isRegular_compl hEreg)

/-- **Staiger (1976) (`eik/St76`)**: If a regular ω-language `F` is nowhere dense, then there is a
word `w ∈ X*` that occurs as an infix in no ω-word of `F`, i.e., `F ≤ (X* · w · X^ω)ᶜ`. -/
theorem exists_disjoint_infix_of_isRegular_isNowhereDense [Nonempty X] {F : ωLanguage X}
    (hFreg : F.IsRegular) (hFnd : IsNowhereDense F.toSet) :
    ∃ w : List X, F ≤ (infixLang w)ᶜ := by
  classical
  obtain ⟨State, hfin, da, hda⟩ := Language.IsRegular.iff_dfa.mp (isRegular_pref hFreg)
  let _ : Fintype State := Fintype.ofFinite State
  have hda_iff : ∀ u : List X, da.mtr da.start u ∈ da.accept ↔ u ∈ pref F := by
    intro u
    have := congrArg (fun L : Language X ↦ u ∈ L) hda
    exact iff_of_eq this
  let reach : Finset State := Finset.univ.filter (fun q ↦ ∃ r : List X, da.mtr da.start r = q)
  have hkill_one : ∀ q ∈ reach, ∃ u : List X, da.mtr q u ∉ da.accept := by
    intro q hq
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hq).2
    by_cases hacc : q ∈ da.accept
    · have hrpref : r ∈ pref F := (hda_iff r).mp (hr.symm ▸ hacc)
      obtain ⟨u, hu⟩ := (isNowhereDense_iff_forall_pref.mp hFnd) r hrpref
      refine ⟨u, fun hcontra ↦ hu ((hda_iff (r ++ u)).mp ?_)⟩
      rwa [FLTS.mtr_append_eq, hr]
    · exact ⟨[], by simpa using hacc⟩
  have hsink : ∀ q ∈ reach, ∀ u v : List X,
      da.mtr q u ∉ da.accept → da.mtr q (u ++ v) ∉ da.accept := by
    intro q hq u v hu hcontra
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hq).2
    have hmem : r ++ u ++ v ∈ pref F := (hda_iff (r ++ u ++ v)).mp (by
      rwa [List.append_assoc, FLTS.mtr_append_eq, hr])
    have hmem' : r ++ u ∈ pref F := pref_prefix_closed ⟨v, rfl⟩ hmem
    have : da.mtr q u ∈ da.accept := by
      have := (hda_iff (r ++ u)).mpr hmem'
      rwa [FLTS.mtr_append_eq, hr] at this
    exact hu this
  have hkill_set : ∀ S : Finset State, S ⊆ reach →
      ∃ w : List X, ∀ q ∈ S, da.mtr q w ∉ da.accept := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨[], by simp⟩
    | @insert q S hqS ih =>
      intro hsub
      have hSsub : S ⊆ reach := Finset.Subset.trans (Finset.subset_insert q S) hsub
      have hqreach : q ∈ reach := hsub (Finset.mem_insert_self q S)
      obtain ⟨wS, hwS⟩ := ih hSsub
      have hq'reach : da.mtr q wS ∈ reach := by
        rw [Finset.mem_filter]
        obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hqreach).2
        exact ⟨Finset.mem_univ _, r ++ wS, by rw [FLTS.mtr_append_eq, hr]⟩
      obtain ⟨u, hu⟩ := hkill_one (da.mtr q wS) hq'reach
      refine ⟨wS ++ u, fun p hp ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · rwa [FLTS.mtr_append_eq]
      · exact hsink p (hSsub hpS) wS u (hwS p hpS)
  obtain ⟨w, hw⟩ := hkill_set reach Finset.Subset.rfl
  refine ⟨w, fun ξ hξF hξinf ↦ ?_⟩
  have hξinf' : ξ ∈ infixLang w := hξinf
  rw [mem_infixLang_iff] at hξinf'
  obtain ⟨u, η, rfl⟩ := hξinf'
  have hu_reach : da.mtr da.start u ∈ reach :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, rfl⟩
  have hpref : u ++ w ∈ pref F := ⟨η, hξF⟩
  have hacc : da.mtr (da.mtr da.start u) w ∈ da.accept := by
    have := (hda_iff (u ++ w)).mpr hpref
    rwa [FLTS.mtr_append_eq] at this
  exact hw (da.mtr da.start u) hu_reach hacc

end Papers.arxiv_2505_18626
