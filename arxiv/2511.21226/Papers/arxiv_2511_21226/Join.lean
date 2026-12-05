module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Hoyrup, "Local generation of
   languages", arXiv:2511.21226 (v1), https://arxiv.org/abs/2511.21226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Papers.arxiv_2511_21226.Defs
public import Papers.arxiv_2511_21226.Structural
public import Papers.arxiv_2511_21226.Irreducible
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Lattice.Image

/-!
# Simplicial Joins, Cones, Suspensions, and Pairwise Independence

This module formalizes Section 2.7 of `arXiv:2511.21226v1`: simplicial joins (`coneJoin`), the
cone and suspension examples, generation via `Δ_{I \ J} ⋆ K` (`prop_join`), the singleton-cone
corollary (`cor_star_singleton`), and pairwise coordinate independence (`cor_two_indep`).

## Main declarations

- `Papers.arxiv_2511_21226.coneJoin`, `Papers.arxiv_2511_21226.coneJoin_eq_map_join`:
  the join `Δ_{I \ J} ⋆ K` over `I`, equated to `TauCeti`'s `PreAbstractSimplicialComplex.join`.
- `Papers.arxiv_2511_21226.suspensionComplex`: the suspension `{{a}, {b}} ⋆ K`.
- `Papers.arxiv_2511_21226.generates_coneJoin_of_projLang`: if `K` generates `π_J(L)`, then
  `Δ_{I \ J} ⋆ K` generates `L` (`prop_join`).
- `Papers.arxiv_2511_21226.starSingleton`,
  `Papers.arxiv_2511_21226.generates_starSingleton_of_projLang`: cone on a single missing vertex
  (`cor_star_singleton`).
- `Papers.arxiv_2511_21226.AreIndependent`, `Papers.arxiv_2511_21226.twoMissingComplex`,
  `Papers.arxiv_2511_21226.areIndependent_iff_generates`: pairwise independence (`cor_two_indep`).

## Source correspondence

- `finite.tex:582-590` (Cone & suspension examples): `coneJoin_eq_map_join`, `starSingleton`,
  `suspensionComplex`.
- `finite.tex:594-603`: `generates_coneJoin_of_projLang`.
- `finite.tex:606-611`: `generates_starSingleton_of_projLang`.
- `finite.tex:614-624`: `AreIndependent`,
  `areIndependent_iff_generates`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_21226

open Finset Set

section JoinAndIndependence

/-- Join `Δ_{I \ J} ⋆ K` over `I` for a subset `J : Set I` and complex `K` over `↥J`. -/
def coneJoin {I : Type*} (J : Set I) (K : PreAbstractSimplicialComplex J) :
    PreAbstractSimplicialComplex I where
  faces := {S : Finset I | S.Nonempty ∧
    ∀ σ : Finset J, (∀ j : J, j ∈ σ ↔ j.1 ∈ S) → σ.Nonempty → σ ∈ K}
  isRelLowerSet_faces := by
    classical
    intro S ⟨hSne, hSK⟩
    refine ⟨hSne, fun {T} hTS hTne => ⟨hTne, fun τ hτ hτne => ?_⟩⟩
    let σ : Finset J := S.subtype (· ∈ J)
    have hσK : σ ∈ K := hSK σ (fun _ => Finset.mem_subtype) (by
      rcases hτne with ⟨j, hj⟩
      exact ⟨j, Finset.mem_subtype.mpr (hTS ((hτ j).mp hj))⟩)
    have hτσ : τ ⊆ σ := fun j hj => Finset.mem_subtype.mpr (hTS ((hτ j).mp hj))
    exact (K.isRelLowerSet_faces hσK).2 hτσ hτne

@[simp]
theorem mem_coneJoin_iff {I : Type*} (J : Set I) (K : PreAbstractSimplicialComplex J)
    (S : Finset I) :
    S ∈ coneJoin J K ↔
      S.Nonempty ∧ ∀ σ : Finset J, (∀ j : J, j ∈ σ ↔ j.1 ∈ S) → σ.Nonempty → σ ∈ K :=
  Iff.rfl

private theorem mem_preTop_join_iff {ι : Type*} {σ : Finset ι} :
    σ ∈ (⊤ : PreAbstractSimplicialComplex ι) ↔ σ.Nonempty := by
  rw [← AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_top_iff]

theorem coneJoin_eq_map_join {I : Type*} [DecidableEq I] (J : Set I)
    (K : PreAbstractSimplicialComplex J) :
    coneJoin J K = ((⊤ : PreAbstractSimplicialComplex (Jᶜ : Set I)).join K).map
      (Sum.elim Subtype.val Subtype.val) := by
  classical
  let f : (Jᶜ : Set I) ⊕ J → I := Sum.elim Subtype.val Subtype.val
  refine SetLike.ext fun S => ?_
  rw [mem_coneJoin_iff, PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨hSne, hSK⟩
    let sL : Finset (Jᶜ : Set I) := S.subtype (· ∈ Jᶜ)
    let sR : Finset J := S.subtype (· ∈ J)
    let σ : Finset ((Jᶜ : Set I) ⊕ J) := sL.disjSum sR
    refine ⟨σ, ?_, ?_⟩
    · rw [PreAbstractSimplicialComplex.disjSum_mem_join_iff]
      refine ⟨?_, ?_, ?_⟩
      · rcases hSne with ⟨i, hi⟩
        by_cases hiJ : i ∈ J
        · exact Or.inr ⟨⟨i, hiJ⟩, Finset.mem_subtype.mpr hi⟩
        · exact Or.inl ⟨⟨i, hiJ⟩, Finset.mem_subtype.mpr hi⟩
      · by_cases hsL : sL = ∅
        · exact Or.inl hsL
        · refine Or.inr ?_
          rw [mem_preTop_join_iff]
          exact Finset.nonempty_iff_ne_empty.mpr hsL
      · by_cases hsR : sR = ∅
        · exact Or.inl hsR
        · exact Or.inr (hSK sR (fun _ => Finset.mem_subtype)
            (Finset.nonempty_iff_ne_empty.mpr hsR))
    · ext i
      simp only [σ, sL, sR, Finset.mem_image, Finset.mem_disjSum, Finset.mem_subtype]
      constructor
      · rintro ⟨(a | b), hmem, rfl⟩
        · rcases hmem with ⟨a', ha', heq⟩ | ⟨b', _, heq⟩
          · cases heq; exact ha'
          · cases heq
        · rcases hmem with ⟨a', _, heq⟩ | ⟨b', hb', heq⟩
          · cases heq
          · cases heq; exact hb'
      · intro hi
        by_cases hiJ : i ∈ J
        · exact ⟨Sum.inr ⟨i, hiJ⟩, Or.inr ⟨⟨i, hiJ⟩, hi, rfl⟩, rfl⟩
        · exact ⟨Sum.inl ⟨i, hiJ⟩, Or.inl ⟨⟨i, hiJ⟩, hi, rfl⟩, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    rw [PreAbstractSimplicialComplex.mem_join_iff] at hσ
    rcases hσ with ⟨hσne, _, hR⟩
    refine ⟨hσne.image _, fun τ hτ hτne => ?_⟩
    have hτ_eq : τ = σ.toRight := by
      ext j
      rw [hτ j, Finset.mem_image]
      constructor
      · rintro ⟨x, hxσ, hxj⟩
        rcases x with a | b
        · exfalso
          change a.1 = j.1 at hxj
          exact a.2 (hxj.symm ▸ j.2)
        · have hbj : b = j := Subtype.ext (by simpa [f] using hxj)
          simpa [hbj] using Finset.mem_toRight.mpr hxσ
      · intro hj
        exact ⟨Sum.inr j, Finset.mem_toRight.mp hj, rfl⟩
    subst hτ_eq
    rcases hR with hem | hmem
    · exact absurd hem (Finset.nonempty_iff_ne_empty.mp hτne)
    · exact hmem

/-- Suspension complex `{{a}, {b}} ⋆ K` over `Bool ⊕ I` (`finite.tex:588-590`). -/
def suspensionComplex {I : Type*} (K : PreAbstractSimplicialComplex I) :
    PreAbstractSimplicialComplex (Bool ⊕ I) :=
  (⊥ : AbstractSimplicialComplex Bool).toPreAbstractSimplicialComplex.join K

theorem mem_suspensionComplex_iff {I : Type*} (K : PreAbstractSimplicialComplex I)
    (σ : Finset (Bool ⊕ I)) :
    σ ∈ suspensionComplex K ↔
      σ.Nonempty ∧
        (σ.toLeft = ∅ ∨ ∃ b : Bool, σ.toLeft = {b}) ∧
        (σ.toRight = ∅ ∨ σ.toRight ∈ K) := by
  rw [suspensionComplex, PreAbstractSimplicialComplex.mem_join_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_bot]

/-- Proposition (`finite.tex:594-596`, ): if `K` generates `π_J(L)`, then
`Δ_{I \ J} ⋆ K` generates `L`. -/
theorem generates_coneJoin_of_projLang {I A : Type*} [Finite I] [Finite A]
    {L : Set (I → A)} {J : Set I} {K : PreAbstractSimplicialComplex J}
    (hgen : Generates K (projLang J L)) :
    Generates (coneJoin J K) L := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have : Fintype A := Fintype.ofFinite A
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · refine Generates.of_finite (B := Empty) (J := Fin 1)
      (fun x => Empty.elim (x 0)) ?_ ?_
    · rw [generatesFun_iff]
      ext y
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro x
      exact Empty.elim (x 0)
    · intro _ S hS
      exfalso
      rcases (mem_commComplex_iff _ S).mp hS with ⟨⟨i, hi⟩, j, hj⟩
      rcases (mem_inputWindow_iff_exists_diff _ i j).mp
        ((mem_jointInputWindow_iff _ S j).mp hj i hi) with ⟨x, _, _⟩
      exact Empty.elim (x j)
  · have : Fintype L := Fintype.ofFinite L
    have hJLne : (projLang J L).Nonempty := by
      rcases hLne with ⟨y, hy⟩
      exact ⟨y ∘ Subtype.val, (mem_projLang_iff J L _).mpr ⟨y, hy, rfl⟩⟩
    rcases exists_gen_fin_of_nonempty hgen hJLne (Fintype.card L) with ⟨c, H, _, f', hf', hKf'⟩
    let N : ℕ := max (Fintype.card L) c + 1
    have hext : ∀ y : J → A, y ∈ projLang J L →
        ∃ pick : Fin N → L, (∀ k, (pick k).1 ∘ Subtype.val = y) ∧
          ∀ w : L, w.1 ∘ Subtype.val = y → ∃ k, pick k = w := by
      intro y hy
      let Ext := {w : L // w.1 ∘ Subtype.val = y}
      have : Fintype Ext := inferInstance
      have hneExt : Nonempty Ext := by
        rw [mem_projLang_iff] at hy
        rcases hy with ⟨w, hwL, hw⟩
        exact ⟨⟨⟨w, hwL⟩, hw⟩⟩
      rcases hneExt with ⟨w₀⟩
      have hcard : Fintype.card Ext ≤ N := by
        have h1 : Fintype.card Ext ≤ Fintype.card L := Fintype.card_subtype_le _
        omega
      let eE := (Fintype.equivFin Ext).symm
      refine ⟨fun m => if hm : m.val < Fintype.card Ext then (eE ⟨m.val, hm⟩).1 else w₀.1,
        fun m => ?_, fun w hw => ?_⟩
      · dsimp only
        split_ifs with hm
        · exact (eE ⟨m.val, hm⟩).2
        · exact w₀.2
      · let m : Fin N := ⟨(eE.symm ⟨w, hw⟩).val, lt_of_lt_of_le (eE.symm ⟨w, hw⟩).isLt hcard⟩
        refine ⟨m, ?_⟩
        have hm : m.val < Fintype.card Ext := (eE.symm ⟨w, hw⟩).isLt
        simp [m, hm]
    have hpick_all : ∀ x : H → Fin N, ∃ pick : Fin N → L,
        (∀ k, (pick k).1 ∘ Subtype.val = f' x) ∧
          ∀ w : L, w.1 ∘ Subtype.val = f' x → ∃ k, pick k = w :=
      fun x => hext (f' x) (hf' ▸ Set.mem_range_self x)
    choose pick hpick_ext hpick_surj using hpick_all
    let g : (Option H → Fin N) → (I → A) := fun z =>
      (pick (z ∘ Option.some) (z none)).1
    refine Generates.of_finite g ?_ ?_
    · rw [generatesFun_iff]
      ext w
      constructor
      · rintro ⟨z, rfl⟩
        exact (pick (z ∘ Option.some) (z none)).2
      · intro hwL
        have hwJ : w ∘ Subtype.val ∈ Set.range f' := by
          rw [hf', mem_projLang_iff]
          exact ⟨w, hwL, rfl⟩
        rcases hwJ with ⟨x, hx⟩
        rcases hpick_surj x ⟨w, hwL⟩ hx.symm with ⟨k, hk⟩
        refine ⟨fun o => Option.elim o k x, ?_⟩
        have hsome : (fun o => Option.elim o k x) ∘ Option.some = x := rfl
        dsimp [g]
        rw [hsome]
        exact congrArg Subtype.val hk
    · intro _ S hS
      change S ∈ coneJoin J K
      rcases (mem_commComplex_iff g S).mp hS with ⟨hSne, h, hj⟩
      rw [mem_coneJoin_iff]
      refine ⟨hSne, fun σ hσ hσne => ?_⟩
      have hj_some : ∃ h₀ : H, h = some h₀ := by
        rcases hσne with ⟨j, hjσ⟩
        have hjS : j.1 ∈ S := (hσ j).mp hjσ
        rcases (mem_inputWindow_iff_exists_diff g j.1 h).mp
          ((mem_jointInputWindow_iff g S h).mp hj j.1 hjS) with ⟨z₁, z₂, hz, hne⟩
        cases h with
        | none =>
          exfalso
          apply hne
          have h1 : g z₁ j.1 = f' (z₁ ∘ Option.some) j := congrFun (hpick_ext _ (z₁ none)) j
          have h2 : g z₂ j.1 = f' (z₂ ∘ Option.some) j := congrFun (hpick_ext _ (z₂ none)) j
          have hsome : z₁ ∘ Option.some = z₂ ∘ Option.some := funext fun k => hz (some k) (by simp)
          rw [h1, h2, hsome]
        | some h₀ => exact ⟨h₀, rfl⟩
      rcases hj_some with ⟨h₀, rfl⟩
      apply hKf'
      change σ ∈ commComplex f'
      rw [mem_commComplex_iff]
      refine ⟨hσne, h₀, (mem_jointInputWindow_iff f' σ h₀).mpr fun j hjσ => ?_⟩
      have hjS : j.1 ∈ S := (hσ j).mp hjσ
      rcases (mem_inputWindow_iff_exists_diff g j.1 (some h₀)).mp
        ((mem_jointInputWindow_iff g S (some h₀)).mp hj j.1 hjS) with ⟨z₁, z₂, hz, hne⟩
      rw [mem_inputWindow_iff_exists_diff]
      refine ⟨z₁ ∘ Option.some, z₂ ∘ Option.some, fun k hk => hz (some k) (by simp [hk]), ?_⟩
      have h1 : g z₁ j.1 = f' (z₁ ∘ Option.some) j := congrFun (hpick_ext _ (z₁ none)) j
      have h2 : g z₂ j.1 = f' (z₂ ∘ Option.some) j := congrFun (hpick_ext _ (z₂ none)) j
      rwa [← h1, ← h2]

/-- Cone `{i} ⋆ K` over `I` obtained from a complex `K` on `I \ {i}`. -/
def starSingleton {I : Type*} (i : I) (K : PreAbstractSimplicialComplex ({i}ᶜ : Set I)) :
    PreAbstractSimplicialComplex I :=
  coneJoin ({i}ᶜ : Set I) K

/-- Corollary (`finite.tex:606-608`, ): if `K` generates
`π_{I \ {i}}(L)`, then `{i} ⋆ K` generates `L`. -/
theorem generates_starSingleton_of_projLang {I A : Type*} [Finite I] [Finite A]
    {L : Set (I → A)} (i : I) {K : PreAbstractSimplicialComplex ({i}ᶜ : Set I)}
    (hgen : Generates K (projLang ({i}ᶜ : Set I) L)) :
    Generates (starSingleton i K) L :=
  generates_coneJoin_of_projLang hgen

/-- Two cells `i, j ∈ I` are independent w.r.t. `L` (`finite.tex:614`) if
`π_{{i,j}}(L) = π_{{i}}(L) × π_{{j}}(L)`. -/
def AreIndependent {I A : Type*} (L : Set (I → A)) (i j : I) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ∃ z ∈ L, z i = x i ∧ z j = y j

/-- The complex `{I \ {i}, I \ {j}}` over `I` consisting of all nonempty simplices not
containing both `i` and `j`. -/
def twoMissingComplex {I : Type*} (i j : I) : PreAbstractSimplicialComplex I :=
  coneJoin ({i, j} : Set I)
    (⊥ : AbstractSimplicialComplex ({i, j} : Set I)).toPreAbstractSimplicialComplex

theorem mem_twoMissingComplex_iff {I : Type*} {i j : I} (hij : i ≠ j) (S : Finset I) :
    S ∈ twoMissingComplex i j ↔ S.Nonempty ∧ ¬(i ∈ S ∧ j ∈ S) := by
  classical
  rw [twoMissingComplex, mem_coneJoin_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h ⟨hiS, hjS⟩
    let σ : Finset ({i, j} : Set I) := {⟨i, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩}
    have hσK := h σ (fun u => by
      simp only [σ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
      rcases u.2 with hu | hu
      · simp [hu, hiS]
      · rw [Set.mem_singleton_iff] at hu
        simp [hu, hjS]) ⟨⟨i, Or.inl rfl⟩, by simp [σ]⟩
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_bot] at hσK
    rcases hσK with ⟨v, hv⟩
    have h1 : ⟨i, Or.inl rfl⟩ ∈ ({v} : Finset ({i, j} : Set I)) := hv ▸ by simp [σ]
    have h2 : ⟨j, Or.inr rfl⟩ ∈ ({v} : Finset ({i, j} : Set I)) := hv ▸ by simp [σ]
    rw [Finset.mem_singleton] at h1 h2
    exact hij (congrArg Subtype.val (h1.trans h2.symm))
  · intro hnot σ hσ hσne
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_bot]
    rcases hσne with ⟨v, hv⟩
    refine ⟨v, Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun u hu => ?_⟩⟩
    have hvS : v.1 ∈ S := (hσ v).mp hv
    have huS : u.1 ∈ S := (hσ u).mp hu
    rcases v.2 with hv_eq | hv_eq <;> rcases u.2 with hu_eq | hu_eq
    · exact Subtype.ext (hu_eq.trans hv_eq.symm)
    · exact absurd ⟨hv_eq ▸ hvS, hu_eq ▸ huS⟩ hnot
    · exact absurd ⟨hu_eq ▸ huS, hv_eq ▸ hvS⟩ hnot
    · exact Subtype.ext (hu_eq.trans hv_eq.symm)

/-- Corollary (`finite.tex:616-618`, ): for distinct `i, j ∈ I`,
`i` and `j` are independent w.r.t. `L` iff `{I \ {i}, I \ {j}}` generates `L`. -/
theorem areIndependent_iff_generates {I A : Type*} [Finite I] [Finite A]
    {L : Set (I → A)} {i j : I} (hij : i ≠ j) :
    AreIndependent L i j ↔ Generates (twoMissingComplex i j) L := by
  classical
  let J : Set I := {i, j}
  let J₀ : Set J := {⟨i, Or.inl rfl⟩}
  let J₁ : Set J := {⟨j, Or.inr rfl⟩}
  have hpart : IsPartition J₀ J₁ := by
    rw [isPartition_iff]
    refine ⟨?_, ?_, ⟨⟨i, Or.inl rfl⟩, rfl⟩, ⟨⟨j, Or.inr rfl⟩, rfl⟩⟩
    · rw [Set.disjoint_left]
      intro u hu0 hu1
      simp only [J₀, J₁, Set.mem_singleton_iff] at hu0 hu1
      exact hij (congrArg Subtype.val (hu0.symm.trans hu1))
    · ext u
      simp only [J₀, J₁, Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases u with ⟨x, hx | hx⟩
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inr (Subtype.ext hx)
  constructor
  · intro hind
    have hprod : ∀ y₀ ∈ projLang J₀ (projLang J L), ∀ y₁ ∈ projLang J₁ (projLang J L),
        ∃ y ∈ projLang J L, y ∘ Subtype.val = y₀ ∧ y ∘ Subtype.val = y₁ := by
      intro y₀ hy₀ y₁ hy₁
      rw [mem_projLang_iff] at hy₀ hy₁
      rcases hy₀ with ⟨w₀, hw₀, rfl⟩
      rcases hy₁ with ⟨w₁, hw₁, rfl⟩
      rw [mem_projLang_iff] at hw₀ hw₁
      rcases hw₀ with ⟨x, hxL, rfl⟩
      rcases hw₁ with ⟨y, hyL, rfl⟩
      rcases hind x hxL y hyL with ⟨z, hzL, hzi, hzj⟩
      refine ⟨z ∘ Subtype.val, (mem_projLang_iff J L _).mpr ⟨z, hzL, rfl⟩, ?_, ?_⟩
      · funext ⟨u, hu⟩
        have hui : u = ⟨i, Or.inl rfl⟩ := hu
        subst hui
        exact hzi
      · funext ⟨u, hu⟩
        have huj : u = ⟨j, Or.inr rfl⟩ := hu
        subst huj
        exact hzj
    have hpartgen := generates_binarySumComplex_of_product hpart hprod
      (generates_top (projLang J₀ (projLang J L)))
      (generates_top (projLang J₁ (projLang J L)))
    have hbot_eq : binarySumComplex J₀ J₁
        (⊤ : PreAbstractSimplicialComplex J₀) (⊤ : PreAbstractSimplicialComplex J₁) ≤
        (⊥ : AbstractSimplicialComplex J).toPreAbstractSimplicialComplex := by
      intro S hS
      change S ∈ binarySumComplex J₀ J₁ _ _ at hS
      change S ∈ (⊥ : AbstractSimplicialComplex J).toPreAbstractSimplicialComplex
      rw [mem_binarySumComplex_iff] at hS
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.AbstractSimplicialComplex.mem_bot]
      rcases hS with ⟨_, ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩⟩
      · refine ⟨⟨i, Or.inl rfl⟩, ?_⟩
        ext u
        simp only [Finset.mem_map, Finset.mem_singleton, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨v, _, rfl⟩; exact v.2
        · intro hu
          rw [mem_preTop_join_iff] at hσ
          rcases hσ with ⟨v, hv⟩
          have hv0 : v.1 = ⟨i, Or.inl rfl⟩ := v.2
          exact ⟨v, hv, hu.symm ▸ hv0⟩
      · refine ⟨⟨j, Or.inr rfl⟩, ?_⟩
        ext u
        simp only [Finset.mem_map, Finset.mem_singleton, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨v, _, rfl⟩; exact v.2
        · intro hu
          rw [mem_preTop_join_iff] at hσ
          rcases hσ with ⟨v, hv⟩
          have hv1 : v.1 = ⟨j, Or.inr rfl⟩ := v.2
          exact ⟨v, hv, hu.symm ▸ hv1⟩
    exact generates_coneJoin_of_projLang (hpartgen.mono hbot_eq)
  · intro hgen x hxL y hyL
    have hproj : Generates (restrictComplex (twoMissingComplex i j) J) (projLang J L) :=
      hgen.projLang J
    have hnotconn : ¬IsConnectedComplex (restrictComplex (twoMissingComplex i j) J) := by
      intro hconn
      rw [isConnectedComplex_iff] at hconn
      apply hconn
      refine ⟨J₀, J₁, hpart, fun S hS => ?_⟩
      rw [mem_restrictComplex_iff, mem_twoMissingComplex_iff hij] at hS
      rcases hS with ⟨_, hnot⟩
      by_cases hiS : (⟨i, Or.inl rfl⟩ : J) ∈ S
      · refine Or.inl fun u hu => ?_
        have hu1 : u.1 ∈ S.map (Function.Embedding.subtype (· ∈ J)) :=
          Finset.mem_map.mpr ⟨u, hu, rfl⟩
        have hi1 : i ∈ S.map (Function.Embedding.subtype (· ∈ J)) :=
          Finset.mem_map.mpr ⟨⟨i, Or.inl rfl⟩, hiS, rfl⟩
        rcases u.2 with hu_eq | hu_eq
        · exact Subtype.ext hu_eq
        · rw [Set.mem_singleton_iff] at hu_eq
          exact absurd ⟨hi1, hu_eq ▸ hu1⟩ hnot
      · refine Or.inr fun u hu => ?_
        rcases u.2 with hu_eq | hu_eq
        · exact absurd ((Subtype.ext hu_eq : u = ⟨i, Or.inl rfl⟩) ▸ hu) hiS
        · rw [Set.mem_singleton_iff] at hu_eq
          exact Subtype.ext hu_eq
    have hred : ¬IsIrreducibleLang (projLang J L) := by
      rw [isIrreducibleLang_iff_forall_generates_isConnected]
      intro hall
      exact hnotconn (hall _ hproj)
    rw [isIrreducibleLang_iff] at hred
    push Not at hred
    rcases hred with ⟨K₀, K₁, hpartK, hprodK⟩
    have hKpart : (K₀ = J₀ ∧ K₁ = J₁) ∨ (K₀ = J₁ ∧ K₁ = J₀) := by
      rw [isPartition_iff] at hpartK
      rcases hpartK with ⟨hKd, _, ⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩
      rcases u₀.2 with hu0 | hu0 <;> rcases u₁.2 with hu1 | hu1
      · exfalso
        have heq : u₀ = u₁ := Subtype.ext (hu0.trans hu1.symm)
        exact hKd.le_bot ⟨hu₀, heq ▸ hu₁⟩
      · refine Or.inl ⟨?_, ?_⟩
        · ext v
          simp only [J₀, Set.mem_singleton_iff]
          constructor
          · intro hv
            rcases v.2 with hv' | hv'
            · exact Subtype.ext hv'
            · exfalso
              have heqv : v = u₁ := Subtype.ext (hv'.trans hu1.symm)
              exact hKd.le_bot ⟨hv, heqv ▸ hu₁⟩
          · rintro rfl
            have hu0eq : u₀ = ⟨i, Or.inl rfl⟩ := Subtype.ext hu0
            exact hu0eq ▸ hu₀
        · ext v
          simp only [J₁, Set.mem_singleton_iff]
          constructor
          · intro hv
            rcases v.2 with hv' | hv'
            · exfalso
              have heqv : v = u₀ := Subtype.ext (hv'.trans hu0.symm)
              exact hKd.le_bot ⟨heqv ▸ hu₀, hv⟩
            · exact Subtype.ext hv'
          · rintro rfl
            have hu1eq : u₁ = ⟨j, Or.inr rfl⟩ := Subtype.ext hu1
            exact hu1eq ▸ hu₁
      · refine Or.inr ⟨?_, ?_⟩
        · ext v
          simp only [J₁, Set.mem_singleton_iff]
          constructor
          · intro hv
            rcases v.2 with hv' | hv'
            · exfalso
              have heqv : v = u₁ := Subtype.ext (hv'.trans hu1.symm)
              exact hKd.le_bot ⟨hv, heqv ▸ hu₁⟩
            · exact Subtype.ext hv'
          · rintro rfl
            have hu0eq : u₀ = ⟨j, Or.inr rfl⟩ := Subtype.ext hu0
            exact hu0eq ▸ hu₀
        · ext v
          simp only [J₀, Set.mem_singleton_iff]
          constructor
          · intro hv
            rcases v.2 with hv' | hv'
            · exact Subtype.ext hv'
            · exfalso
              have heqv : v = u₀ := Subtype.ext (hv'.trans hu0.symm)
              exact hKd.le_bot ⟨heqv ▸ hu₀, hv⟩
          · rintro rfl
            have hu1eq : u₁ = ⟨i, Or.inl rfl⟩ := Subtype.ext hu1
            exact hu1eq ▸ hu₁
      · exfalso
        have heq : u₀ = u₁ := Subtype.ext (hu0.trans hu1.symm)
        exact hKd.le_bot ⟨hu₀, heq ▸ hu₁⟩
    rcases hKpart with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hprodK (fun u => (x ∘ Subtype.val) u.1) (by
          rw [mem_projLang_iff]
          exact ⟨x ∘ Subtype.val, (mem_projLang_iff J L _).mpr ⟨x, hxL, rfl⟩, rfl⟩)
        (fun u => (y ∘ Subtype.val) u.1) (by
          rw [mem_projLang_iff]
          exact ⟨y ∘ Subtype.val, (mem_projLang_iff J L _).mpr ⟨y, hyL, rfl⟩, rfl⟩) with
        ⟨w, hw, hz0, hz1⟩
      rw [mem_projLang_iff] at hw
      rcases hw with ⟨z, hzL, rfl⟩
      exact ⟨z, hzL, congrFun hz0 ⟨⟨i, Or.inl rfl⟩, rfl⟩, congrFun hz1 ⟨⟨j, Or.inr rfl⟩, rfl⟩⟩
    · rcases hprodK (fun u => (y ∘ Subtype.val) u.1) (by
          rw [mem_projLang_iff]
          exact ⟨y ∘ Subtype.val, (mem_projLang_iff J L _).mpr ⟨y, hyL, rfl⟩, rfl⟩)
        (fun u => (x ∘ Subtype.val) u.1) (by
          rw [mem_projLang_iff]
          exact ⟨x ∘ Subtype.val, (mem_projLang_iff J L _).mpr ⟨x, hxL, rfl⟩, rfl⟩) with
        ⟨w, hw, hz1, hz0⟩
      rw [mem_projLang_iff] at hw
      rcases hw with ⟨z, hzL, rfl⟩
      exact ⟨z, hzL, congrFun hz0 ⟨⟨i, Or.inl rfl⟩, rfl⟩, congrFun hz1 ⟨⟨j, Or.inr rfl⟩, rfl⟩⟩

end JoinAndIndependence

end Papers.arxiv_2511_21226
end
