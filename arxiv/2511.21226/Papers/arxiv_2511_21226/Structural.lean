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

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.FinCases

/-!
# Visibility Examples, Corner Cases, and Composition

This module formalizes Sections 2.1–2.3 of `arXiv:2511.21226v1`: the visibility diagram
example (`fig_vis_diag`), trivial and varying-alphabet generation procedures, corner-case
languages (`ex_constant`), composition and projection (`prop_image`), and the canonical generation
procedure (`prop_canonical`).

## Main declarations

- `Papers.arxiv_2511_21226.exampleVisFun`: visibility diagram example (`fig_vis_diag`).
- `Papers.arxiv_2511_21226.generates_top`: trivial generation by the full complex.
- `Papers.arxiv_2511_21226.generates_of_depFun`: varying input alphabets.
- `Papers.arxiv_2511_21226.generates_singleton`,
  `Papers.arxiv_2511_21226.generates_univ_iff`,
  `Papers.arxiv_2511_21226.generates_constSeqLang_iff`: corner-case languages (`ex_constant`).
- `Papers.arxiv_2511_21226.commComplex_comp_le`,
  `Papers.arxiv_2511_21226.Generates.comp_image`,
  `Papers.arxiv_2511_21226.Generates.projLang`: composition and projection (`prop_image`).
- `Papers.arxiv_2511_21226.IsMaximalFace`,
  `Papers.arxiv_2511_21226.exists_canonical_generator`: canonical generation procedure
  (`prop_canonical`).

## Source correspondence

- `finite.tex:224-260`: `exampleVisFun` and window calculations.
- `finite.tex:300-346`: `generates_top`, `generates_of_depFun`,
  `generates_singleton`, `generates_univ_iff`, `generates_constSeqLang_iff`.
- `finite.tex:384-416` (, Projection corollary):
  `commComplex_comp_le`, `Generates.comp_image`, `Generates.projLang`.
- `finite.tex:425-447`: `exists_canonical_generator`.

## Formalization Notes

None (tacit `L.Nonempty` is made explicit in `exists_canonical_generator`).
-/

public section

namespace Papers.arxiv_2511_21226

open Finset Set

private theorem mem_preTop_iff {ι : Type*} {σ : Finset ι} :
    σ ∈ (⊤ : PreAbstractSimplicialComplex ι) ↔ σ.Nonempty := by
  rw [← AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_top_iff]

private theorem mem_preBot_iff {ι : Type*} {σ : Finset ι} :
    σ ∈ (⊥ : PreAbstractSimplicialComplex ι) ↔ False :=
  Iff.rfl

section ExamplesAndCornerCases

/-- Visibility-diagram example (`finite.tex:224-260`): `f(a,b,c,d) = (a*b, b*c, c*d)`. -/
def exampleVisFun (x : Fin 4 → Bool) : Fin 3 → Bool
  | 0 => x 0 && x 1
  | 1 => x 1 && x 2
  | 2 => x 2 && x 3

theorem inputWindow_exampleVisFun_zero : inputWindow exampleVisFun 0 = {0, 1} := by
  ext j
  rw [mem_inputWindow_iff_exists_diff]
  fin_cases j
  · simp only [Fin.zero_eta, Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
    refine ⟨fun _ => true, fun k => if k = 0 then false else true, ?_, ?_⟩
    · intro k hk; fin_cases k <;> simp_all
    · decide
  · simp only [Fin.mk_one, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_true, iff_true]
    refine ⟨fun _ => true, fun k => if k = 1 then false else true, ?_, ?_⟩
    · intro k hk; fin_cases k <;> simp_all
    · decide
  · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      iff_false, not_exists, not_and]
    intro x y hxy
    simp [exampleVisFun, hxy 0 (by decide), hxy 1 (by decide)]
  · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      iff_false, not_exists, not_and]
    intro x y hxy
    simp [exampleVisFun, hxy 0 (by decide), hxy 1 (by decide)]

theorem inputWindow_exampleVisFun_one : inputWindow exampleVisFun 1 = {1, 2} := by
  ext j
  rw [mem_inputWindow_iff_exists_diff]
  fin_cases j
  · simp only [Fin.zero_eta, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      iff_false, not_exists, not_and]
    intro x y hxy
    simp [exampleVisFun, hxy 1 (by decide), hxy 2 (by decide)]
  · simp only [Fin.mk_one, Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
    refine ⟨fun _ => true, fun k => if k = 1 then false else true, ?_, ?_⟩
    · intro k hk; fin_cases k <;> simp_all
    · decide
  · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_true,
      iff_true]
    refine ⟨fun _ => true, fun k => if k = 2 then false else true, ?_, ?_⟩
    · intro k hk; fin_cases k <;> simp_all
    · decide
  · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      iff_false, not_exists, not_and]
    intro x y hxy
    simp [exampleVisFun, hxy 1 (by decide), hxy 2 (by decide)]

theorem inputWindow_exampleVisFun_two : inputWindow exampleVisFun 2 = {2, 3} := by
  ext j
  rw [mem_inputWindow_iff_exists_diff]
  fin_cases j
  · simp only [Fin.zero_eta, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      iff_false, not_exists, not_and]
    intro x y hxy
    simp [exampleVisFun, hxy 2 (by decide), hxy 3 (by decide)]
  · simp only [Fin.mk_one, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      iff_false, not_exists, not_and]
    intro x y hxy
    simp [exampleVisFun, hxy 2 (by decide), hxy 3 (by decide)]
  · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
    refine ⟨fun _ => true, fun k => if k = 2 then false else true, ?_, ?_⟩
    · intro k hk; fin_cases k <;> simp_all
    · decide
  · simp only [Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_true,
      iff_true]
    refine ⟨fun _ => true, fun k => if k = 3 then false else true, ?_, ?_⟩
    · intro k hk; fin_cases k <;> simp_all
    · decide

theorem dualWindow_exampleVisFun (j : Fin 4) :
    dualWindow exampleVisFun j = match j with
      | 0 => {0}
      | 1 => {0, 1}
      | 2 => {1, 2}
      | 3 => {2} := by
  ext i
  rw [mem_dualWindow_iff]
  fin_cases i
  · change j ∈ inputWindow exampleVisFun 0 ↔ (0 : Fin 3) ∈ _
    rw [inputWindow_exampleVisFun_zero]; fin_cases j <;> decide
  · change j ∈ inputWindow exampleVisFun 1 ↔ (1 : Fin 3) ∈ _
    rw [inputWindow_exampleVisFun_one]; fin_cases j <;> decide
  · change j ∈ inputWindow exampleVisFun 2 ↔ (2 : Fin 3) ∈ _
    rw [inputWindow_exampleVisFun_two]; fin_cases j <;> decide

/-- Remark (`finite.tex:300-302`): the full complex `⊤` generates every language `L ⊆ A^I`
(for finite `I` and `A`). -/
theorem generates_top {I A : Type*} [Finite I] [Finite A] (L : Set (I → A)) :
    Generates (⊤ : PreAbstractSimplicialComplex I) L := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have : Fintype A := Fintype.ofFinite A
  have : Fintype L := Fintype.ofFinite L
  let n := Fintype.card L
  let e : Fin n ≃ L := (Fintype.equivFin L).symm
  refine Generates.of_finite (B := Fin n) (J := Fin 1) (fun x => (e (x 0)).1) ?_ ?_
  · rw [generatesFun_iff]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (e (x 0)).2
    · intro hy
      refine ⟨fun _ => e.symm ⟨y, hy⟩, ?_⟩
      simp
  · intro _ S hS
    change S ∈ (⊤ : PreAbstractSimplicialComplex I)
    rw [mem_preTop_iff]
    exact (mem_commComplex_iff _ _).mp hS |>.1

/-- Remark (`finite.tex:327-329`): a function with varying finite input alphabets `B : J → Type*`
can be converted into a uniform-alphabet generation procedure with the same communication
complex. -/
theorem generates_of_depFun {I A J : Type*} [Finite J] {B : J → Type*}
    [∀ j, Finite (B j)] (f : (∀ j, B j) → (I → A)) {L : Set (I → A)}
    (hf : Set.range f = L) {K : PreAbstractSimplicialComplex I}
    (hK : ∀ S : Finset I, S.Nonempty →
      (∃ j : J, ∀ i ∈ S, ∃ x y : ∀ k, B k, (∀ k ≠ j, x k = y k) ∧ f x i ≠ f y i) →
      S ∈ K) :
    Generates K L := by
  classical
  have : Fintype J := Fintype.ofFinite J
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
        ((mem_jointInputWindow_iff _ _ _).mp hj i hi) with ⟨x, _, _⟩
      exact Empty.elim (x j)
  · have hneB : ∀ j : J, Nonempty (B j) := by
      rcases hLne with ⟨y, hy⟩
      rw [← hf] at hy
      rcases hy with ⟨x, _⟩
      exact fun j => ⟨x j⟩
    have : ∀ j : J, Fintype (B j) := fun j => Fintype.ofFinite (B j)
    let N : ℕ := 1 + Finset.univ.sup (fun j => Fintype.card (B j))
    have hsurj : ∀ j : J, ∃ h : Fin N → B j, Function.Surjective h := by
      intro j
      have hle : Fintype.card (B j) ≤ N := by
        have h1 : Fintype.card (B j) ≤ Finset.univ.sup (fun k => Fintype.card (B k)) :=
          Finset.le_sup (f := fun k => Fintype.card (B k)) (Finset.mem_univ j)
        omega
      let e := (Fintype.equivFin (B j)).symm
      refine ⟨fun m => if hm : m.val < Fintype.card (B j) then e ⟨m.val, hm⟩ else
        Classical.arbitrary (B j), ?_⟩
      intro b
      let m : Fin N := ⟨(e.symm b).val, lt_of_lt_of_le (e.symm b).isLt hle⟩
      refine ⟨m, ?_⟩
      have hm : m.val < Fintype.card (B j) := (e.symm b).isLt
      simp [m, hm]
    choose h hsurjh using hsurj
    let g : (J → Fin N) → (I → A) := fun x => f (fun j => h j (x j))
    refine Generates.of_finite g ?_ ?_
    · rw [generatesFun_iff, ← hf]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨z, rfl⟩
        choose inv hinv using fun j => hsurjh j (z j)
        refine ⟨inv, ?_⟩
        simp [g, funext hinv]
    · intro _ S hS
      rcases (mem_commComplex_iff g S).mp hS with ⟨hSne, j, hj⟩
      refine hK S hSne ⟨j, fun i hi => ?_⟩
      rcases (mem_inputWindow_iff_exists_diff g i j).mp
        ((mem_jointInputWindow_iff g S j).mp hj i hi) with ⟨x, y, hxy, hne⟩
      refine ⟨fun k => h k (x k), fun k => h k (y k), ?_, hne⟩
      intro k hk
      dsimp only
      rw [hxy k hk]

theorem commComplex_const {I J A B : Type*} [Fintype J] (c : I → A) :
    commComplex (fun _ : J → B => c) = ⊥ := by
  refine SetLike.ext fun S => ?_
  rw [mem_commComplex_iff, mem_preBot_iff]
  simp only [iff_false, not_and]
  intro hSne ⟨j, hj⟩
  rcases hSne with ⟨i, hi⟩
  rcases (mem_inputWindow_iff_exists_diff _ i j).mp
    ((mem_jointInputWindow_iff _ _ _).mp hj i hi) with ⟨_, _, _, hne⟩
  exact hne rfl

/-- Example (`finite.tex:333-337`): any singleton language `{c}` is generated by the empty
complex `⊥`. -/
theorem generates_singleton {I A : Type*} (c : I → A) :
    Generates (⊥ : PreAbstractSimplicialComplex I) ({c} : Set (I → A)) := by
  refine Generates.of_finite (B := Fin 1) (J := Fin 0) (fun _ => c) ?_ ?_
  · rw [generatesFun_iff]
    ext y
    simp [eq_comm]
  · intro _
    rw [commComplex_const]

theorem inputWindow_id {I A : Type*} [Fintype I] [Nontrivial A] (i : I) :
    inputWindow (id : (I → A) → (I → A)) i = {i} := by
  classical
  ext j
  rw [mem_inputWindow_iff_exists_diff, Finset.mem_singleton]
  constructor
  · rintro ⟨x, y, hxy, hne⟩
    by_contra hji
    exact hne (hxy i (Ne.symm hji))
  · rintro rfl
    rcases exists_pair_ne A with ⟨a, b, hab⟩
    refine ⟨fun _ => a, Function.update (fun _ => a) j b, ?_, ?_⟩
    · intro k hkj
      rw [Function.update_of_ne hkj]
    · simpa using hab

theorem commComplex_id {I A : Type*} [Fintype I] [Nontrivial A] :
    commComplex (id : (I → A) → (I → A)) =
      (⊥ : AbstractSimplicialComplex I).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun S => ?_
  rw [mem_commComplex_iff, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_bot]
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hj' : j = i := by
      simpa [inputWindow_id] using (mem_jointInputWindow_iff _ S j).mp hj i hi
    subst hj'
    refine ⟨j, Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun k hk => ?_⟩⟩
    have hmem := (mem_jointInputWindow_iff _ S j).mp hj k hk
    rw [inputWindow_id, Finset.mem_singleton] at hmem
    exact hmem.symm
  · rintro ⟨v, rfl⟩
    refine ⟨Finset.singleton_nonempty v, v, ?_⟩
    simp [inputWindow_id]

/-- Example (`finite.tex:338-342`): assuming `2 ≤ |A|`, a complex `K` generates the full
language `A^I` iff `K` contains every singleton `{i}`. -/
theorem generates_univ_iff {I A : Type*} [Finite I] [Finite A] [Nontrivial A]
    (K : PreAbstractSimplicialComplex I) :
    Generates K (Set.univ : Set (I → A)) ↔
      (⊥ : AbstractSimplicialComplex I).toPreAbstractSimplicialComplex ≤ K := by
  have : Fintype I := Fintype.ofFinite I
  constructor
  · intro hgen S hS
    change S ∈ (⊥ : AbstractSimplicialComplex I).toPreAbstractSimplicialComplex at hS
    change S ∈ K
    rw [generates_iff] at hgen
    rcases hgen with ⟨B, J, _, _, f, hgen, hK⟩
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_bot] at hS
    rcases hS with ⟨i, rfl⟩
    have hwin : (inputWindow f i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      rw [inputWindow_eq_empty_iff] at hem
      rcases exists_pair_ne A with ⟨a, b, hab⟩
      rw [generatesFun_iff] at hgen
      have ha : (fun _ : I => a) ∈ Set.range f := hgen.symm ▸ Set.mem_univ _
      have hb : (fun _ : I => b) ∈ Set.range f := hgen.symm ▸ Set.mem_univ _
      rcases ha with ⟨xa, hxa⟩
      rcases hb with ⟨xb, hxb⟩
      have h1 : f xa i = f xb i := hem xa xb
      rw [hxa, hxb] at h1
      exact hab h1
    apply hK
    change ({i} : Finset I) ∈ commComplex f
    rw [mem_commComplex_iff]
    exact ⟨Finset.singleton_nonempty i, by simpa using hwin⟩
  · intro hle
    have : Fintype A := Fintype.ofFinite A
    refine Generates.of_finite (id : (I → A) → (I → A)) ?_ ?_
    · rw [generatesFun_iff, Set.range_id]
    · intro _
      rw [commComplex_id]
      exact hle

/-- The language of constant sequences `I → A`. -/
def constSeqLang (I A : Type*) : Set (I → A) :=
  Set.range (Function.const I)

@[simp]
theorem mem_constSeqLang_iff {I A : Type*} {x : I → A} :
    x ∈ constSeqLang I A ↔ ∃ a : A, ∀ i, x i = a := by
  simp [constSeqLang, funext_iff, eq_comm]

/-- Example (`finite.tex:344-346`, ): when `2 ≤ |A|`, the only complex
generating the language of constant sequences is the full complex `⊤`. -/
theorem generates_constSeqLang_iff {I A : Type*} [Finite I] [Finite A] [Nontrivial A]
    (K : PreAbstractSimplicialComplex I) :
    Generates K (constSeqLang I A) ↔ K = ⊤ := by
  constructor
  · intro hgen
    rw [generates_iff] at hgen
    rcases hgen with ⟨B, J, _, _, f, hgen, hK⟩
    apply eq_top_iff.mpr
    intro S hS
    change S ∈ (⊤ : PreAbstractSimplicialComplex I) at hS
    change S ∈ K
    rw [mem_preTop_iff] at hS
    rcases hS with ⟨i₀, hi₀⟩
    have hconst : ∀ i j : I, ∀ x : J → B, f x i = f x j := by
      intro i j x
      have hx : f x ∈ constSeqLang I A := by
        rw [generatesFun_iff] at hgen
        exact hgen ▸ Set.mem_range_self x
      rcases mem_constSeqLang_iff.mp hx with ⟨a, ha⟩
      rw [ha i, ha j]
    have hwin_eq : ∀ i : I, inputWindow f i = inputWindow f i₀ := by
      intro i
      ext j
      simp only [mem_inputWindow_iff_exists_diff, hconst i i₀]
    have hwin_ne : (inputWindow f i₀).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      rw [inputWindow_eq_empty_iff] at hem
      rcases exists_pair_ne A with ⟨a, b, hab⟩
      rw [generatesFun_iff] at hgen
      have ha : Function.const I a ∈ Set.range f := hgen.symm ▸ ⟨a, rfl⟩
      have hb : Function.const I b ∈ Set.range f := hgen.symm ▸ ⟨b, rfl⟩
      rcases ha with ⟨xa, hxa⟩
      rcases hb with ⟨xb, hxb⟩
      have h1 : f xa i₀ = f xb i₀ := hem xa xb
      rw [hxa, hxb] at h1
      exact hab h1
    apply hK
    change S ∈ commComplex f
    rw [mem_commComplex_iff]
    refine ⟨⟨i₀, hi₀⟩, ?_⟩
    rcases hwin_ne with ⟨j, hj⟩
    refine ⟨j, (mem_jointInputWindow_iff f S j).mpr fun i _ => ?_⟩
    rwa [hwin_eq i]
  · rintro rfl
    exact generates_top _

end ExamplesAndCornerCases

section CompositionAndCanonical

/-- Helper: reindex a generating procedure onto a uniform alphabet `Fin (max N B_card + 1)`
when `L` is nonempty. -/
theorem exists_gen_fin_of_nonempty {I A : Type*} {K : PreAbstractSimplicialComplex I}
    {L : Set (I → A)} (hgen : Generates K L) (hL : L.Nonempty) (N : ℕ) :
    ∃ (B_card : ℕ) (J : Type) (_ : Fintype J) (f : (J → Fin (max N B_card + 1)) → (I → A)),
      Set.range f = L ∧ commComplex f ≤ K := by
  classical
  rw [generates_iff] at hgen
  rcases hgen with ⟨B, J, _, _, g, hg, hK⟩
  rw [generatesFun_iff] at hg
  let M := max N (Fintype.card B) + 1
  by_cases hB : Nonempty B
  · rcases hB with ⟨b₀⟩
    let eB := (Fintype.equivFin B).symm
    have hle : Fintype.card B ≤ M := by omega
    let p : Fin M → B := fun m =>
      if hm : m.val < Fintype.card B then eB ⟨m.val, hm⟩ else b₀
    have hp : Function.Surjective p := by
      intro b
      refine ⟨⟨(eB.symm b).val, lt_of_lt_of_le (eB.symm b).isLt hle⟩, ?_⟩
      simp [p, (eB.symm b).isLt]
    refine ⟨Fintype.card B, J, inferInstance, fun x => g (p ∘ x), ?_, ?_⟩
    · rw [← hg]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact Set.mem_range_self _
      · rintro ⟨z, rfl⟩
        choose inv hinv using fun j => hp (z j)
        exact ⟨inv, congrArg g (funext hinv)⟩
    · intro S hS
      apply hK
      rcases (mem_commComplex_iff _ S).mp hS with ⟨hSne, j, hj⟩
      refine (mem_commComplex_iff g S).mpr ⟨hSne, j, (mem_jointInputWindow_iff g S j).mpr ?_⟩
      intro i hi
      rcases (mem_inputWindow_iff_exists_diff _ i j).mp
        ((mem_jointInputWindow_iff _ S j).mp hj i hi) with ⟨x, y, hxy, hne⟩
      rw [mem_inputWindow_iff_exists_diff]
      exact ⟨p ∘ x, p ∘ y, fun k hk => congrArg p (hxy k hk), hne⟩
  · have hemJ : IsEmpty J := by
      by_contra hneJ
      rw [not_isEmpty_iff] at hneJ
      rcases hL with ⟨y, hy⟩
      rw [← hg] at hy
      rcases hy with ⟨x, _⟩
      exact hB ⟨x (Classical.arbitrary J)⟩
    rcases hL with ⟨c, hc⟩
    rw [← hg] at hc
    rcases hc with ⟨x₀, rfl⟩
    have hconst : L = {g x₀} := by
      rw [← hg]
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl⟩
        congr 1
        ext j
        exact isEmptyElim j
      · rintro rfl
        exact ⟨x₀, rfl⟩
    refine ⟨Fintype.card B, Empty, inferInstance, fun _ => g x₀, ?_, ?_⟩
    · rw [hconst]
      exact Set.range_const
    · rw [commComplex_const]
      exact bot_le

/-- Proposition (`finite.tex:384-391`, ): `K_{f ∘ g} ≤ f_*(K_g)`. -/
theorem commComplex_comp_le {I J H A B C : Type*} [DecidableEq I] [Fintype I] [Fintype J]
    [Fintype H] (f : (J → B) → (I → A)) (g : (H → C) → (J → B)) :
    commComplex (f ∘ g) ≤ mapComplex f (commComplex g) := by
  intro S hS
  change S ∈ commComplex (f ∘ g) at hS
  change S ∈ mapComplex f (commComplex g)
  rcases (mem_commComplex_iff_dualWindow (f ∘ g) S).mp hS with ⟨hSne, h, hsub⟩
  rw [mem_mapComplex_iff]
  refine ⟨hSne, ?_⟩
  by_cases hwg : (dualWindow g h).Nonempty
  · refine ⟨dualWindow g h, dualWindow_mem_commComplex g hwg, ?_⟩
    intro i hi
    have hi' : i ∈ dualWindow (f ∘ g) h := hsub hi
    rw [mem_dualWindow_iff, mem_inputWindow_iff_exists_diff] at hi'
    rcases hi' with ⟨x, y, hxy, hne⟩
    have hdiff : ∃ j : J, j ∈ inputWindow f i ∧ g x j ≠ g y j := by
      by_contra hno
      push Not at hno
      exact hne ((determines_iff f i _).mp (determines_inputWindow f i) (g x) (g y) hno)
    rcases hdiff with ⟨j, hjf, hjg⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, ?_, (mem_dualWindow_iff f j i).mpr hjf⟩
    rw [mem_dualWindow_iff, mem_inputWindow_iff_exists_diff]
    exact ⟨x, y, hxy, hjg⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hwg
    exfalso
    rcases hSne with ⟨i, hi⟩
    have hi' : i ∈ dualWindow (f ∘ g) h := hsub hi
    rw [mem_dualWindow_iff, mem_inputWindow_iff_exists_diff] at hi'
    rcases hi' with ⟨x, y, hxy, hne⟩
    have hge : g x = g y := by
      ext j
      by_contra hjne
      have hj : j ∈ dualWindow g h := by
        rw [mem_dualWindow_iff, mem_inputWindow_iff_exists_diff]
        exact ⟨x, y, hxy, hjne⟩
      simp [hwg] at hj
    exact hne (congrArg (fun z => f z i) hge)

/-- Proposition (`finite.tex:384-391`, ): if `K` generates `M`, then
`f_*(K)` generates `f(M)`. -/
theorem Generates.comp_image {I J A B : Type*} [DecidableEq I] [Fintype I] [Fintype J]
    (f : (J → B) → (I → A)) {K : PreAbstractSimplicialComplex J} {M : Set (J → B)}
    (hgen : Generates K M) :
    Generates (mapComplex f K) (f '' M) := by
  rw [generates_iff] at hgen
  rcases hgen with ⟨C, H, hC, hH, g, hg, hK⟩
  rw [generatesFun_iff] at hg
  refine Generates.of_finite (f ∘ g) ?_ ?_
  · rw [generatesFun_iff, Set.range_comp, hg]
  · intro instH
    obtain rfl := Subsingleton.elim instH hH
    exact (commComplex_comp_le f g).trans (mapComplex_mono f hK)

theorem mapComplex_proj_eq_restrictComplex {I A : Type*} [Fintype I] (J : Set I)
    [DecidableEq J] [Fintype J] [Nontrivial A] (K : PreAbstractSimplicialComplex I) :
    mapComplex (fun x : I → A => x ∘ Subtype.val) K = restrictComplex K J := by
  classical
  let p : (I → A) → (J → A) := fun x => x ∘ Subtype.val
  have hdual : ∀ i : I, dualWindow p i =
      if hi : i ∈ J then ({⟨i, hi⟩} : Finset J) else ∅ := by
    intro i
    ext j
    rw [mem_dualWindow_iff, mem_inputWindow_iff_exists_diff]
    split_ifs with hi
    · rw [Finset.mem_singleton]
      constructor
      · rintro ⟨x, y, hxy, hne⟩
        by_contra hji
        have : j.1 ≠ i := fun h => hji (Subtype.ext h)
        exact hne (hxy j.1 this)
      · rintro rfl
        rcases exists_pair_ne A with ⟨a, b, hab⟩
        refine ⟨fun _ => a, Function.update (fun _ => a) i b, ?_, ?_⟩
        · intro k hki
          rw [Function.update_of_ne hki]
        · simp [p, hab]
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨x, y, hxy, hne⟩
      exact hne (hxy j.1 (fun h => hi (h ▸ j.2)))
  refine SetLike.ext fun σ => ?_
  rw [mem_mapComplex_iff, mem_restrictComplex_iff]
  constructor
  · rintro ⟨hσne, S, hSK, hsub⟩
    have hmap : σ.map (Function.Embedding.subtype (· ∈ J)) ⊆ S := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
      have hj' := hsub hj
      rw [Finset.mem_biUnion] at hj'
      rcases hj' with ⟨i', hi'S, hmem⟩
      rw [hdual i'] at hmem
      split_ifs at hmem with hi'J
      · rw [Finset.mem_singleton] at hmem
        have heq : i' = j.1 := congrArg Subtype.val hmem.symm
        dsimp only [Function.Embedding.coe_subtype]
        rw [← heq]
        exact hi'S
      · exact absurd hmem (Finset.notMem_empty _)
    exact (K.isRelLowerSet_faces hSK).2 hmap hσne.map
  · intro hσK
    refine ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces hσK).1,
      σ.map (Function.Embedding.subtype (· ∈ J)), hσK, ?_⟩
    intro j hj
    rw [Finset.mem_biUnion]
    refine ⟨j.1, Finset.mem_map.mpr ⟨j, hj, rfl⟩, ?_⟩
    rw [hdual j.1]
    split_ifs with hj'
    · exact Finset.mem_singleton_self j
    · exact absurd j.2 hj'

/-- Corollary (`finite.tex:404-406`, Projection): if `K` generates `L`, then `K|_J` generates
`π_J(L)`. -/
theorem Generates.projLang {I A : Type*} {K : PreAbstractSimplicialComplex I}
    {L : Set (I → A)} (J : Set I) (hgen : Generates K L) :
    Generates (restrictComplex K J) (projLang J L) := by
  rw [generates_iff] at hgen
  rcases hgen with ⟨B, H, _, hH, g, hg, hK⟩
  rw [generatesFun_iff] at hg
  let p : (I → A) → (J → A) := fun x => x ∘ Subtype.val
  refine Generates.of_finite (p ∘ g) ?_ ?_
  · rw [generatesFun_iff, Set.range_comp, hg]
    ext y
    simp [p, mem_projLang_iff]
  · intro instH σ hσ
    obtain rfl := Subsingleton.elim instH hH
    change σ ∈ restrictComplex K J
    rw [mem_restrictComplex_iff]
    rcases (mem_commComplex_iff (p ∘ g) σ).mp hσ with ⟨hσne, h, hj⟩
    apply hK
    change _ ∈ commComplex g
    rw [mem_commComplex_iff]
    refine ⟨hσne.map, h, (mem_jointInputWindow_iff g _ h).mpr fun i hi => ?_⟩
    rcases Finset.mem_map.mp hi with ⟨j, hjσ, rfl⟩
    have hsub : inputWindow (p ∘ g) j ⊆ inputWindow g j.1 := by
      refine inputWindow_subset_of_determines ?_
      rw [determines_iff]
      intro x y hxy
      exact (determines_iff g j.1 _).mp (determines_inputWindow g j.1) x y hxy
    have hjh := (mem_jointInputWindow_iff (p ∘ g) σ h).mp hj j hjσ
    exact hsub hjh

/-- Predicate for `S` being a maximal simplex of `K`. -/
def IsMaximalFace {I : Type*} (K : PreAbstractSimplicialComplex I) (S : Finset I) : Prop :=
  S ∈ K ∧ ∀ T ∈ K, S ⊆ T → S = T

theorem exists_maximalFace_superset {I : Type*} [Finite I]
    {K : PreAbstractSimplicialComplex I} {S : Finset I} (hS : S ∈ K) :
    ∃ T : Finset I, IsMaximalFace K T ∧ S ⊆ T := by
  classical
  have : Fintype I := Fintype.ofFinite I
  let candidates : Finset (Finset I) := Finset.univ.filter fun T => T ∈ K ∧ S ⊆ T
  have hne : candidates.Nonempty := ⟨S, by simp [candidates, hS]⟩
  rcases Finset.exists_max_image candidates Finset.card hne with ⟨T, hTc, hTmax⟩
  simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and] at hTc
  refine ⟨T, ⟨hTc.1, fun U hUK hTU => ?_⟩, hTc.2⟩
  have hUc : U ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hUK, hTc.2.trans hTU⟩
  exact Finset.eq_of_subset_of_card_le hTU (hTmax U hUc)

/-- Proposition (`finite.tex:425-447`, ): canonical generation procedure
indexed by the maximal simplices of `K` with alphabet `L`. -/
theorem exists_canonical_generator {I A : Type*} [Finite I]
    {L : Set (I → A)} (hL : L.Nonempty) {K : PreAbstractSimplicialComplex I}
    (hgen : Generates K L) :
    ∃ f : ({S : Finset I // IsMaximalFace K S} → L) → (I → A),
      GeneratesFun f L ∧
      (∀ [Fintype {S : Finset I // IsMaximalFace K S}], commComplex f ≤ K) ∧
      ∀ x : L, f (fun _ => x) = x.1 := by
  classical
  have : Fintype I := Fintype.ofFinite I
  rw [generates_iff] at hgen
  rcases hgen with ⟨C, H, _, _, g, hgen_g, hKg⟩
  rw [generatesFun_iff] at hgen_g
  have hpre : ∀ x : L, ∃ z : H → C, g z = x.1 := by
    intro x
    have hx : x.1 ∈ Set.range g := hgen_g ▸ x.2
    exact hx
  choose z hz using hpre
  rcases hL with ⟨x₀val, hx₀mem⟩
  let x₀ : L := ⟨x₀val, hx₀mem⟩
  have hmax_ex : ∀ h : H, (dualWindow g h).Nonempty →
      ∃ M : {S : Finset I // IsMaximalFace K S}, dualWindow g h ⊆ M.1 := by
    intro h hh
    have hKmem : dualWindow g h ∈ K := hKg (dualWindow_mem_commComplex g hh)
    rcases exists_maximalFace_superset hKmem with ⟨T, hTmax, hsub⟩
    exact ⟨⟨T, hTmax⟩, hsub⟩
  let pickMax : ∀ h : H, (dualWindow g h).Nonempty → {S : Finset I // IsMaximalFace K S} :=
    fun h hh => Classical.choose (hmax_ex h hh)
  have hpickMax : ∀ h (hh : (dualWindow g h).Nonempty), dualWindow g h ⊆ (pickMax h hh).1 :=
    fun h hh => Classical.choose_spec (hmax_ex h hh)
  let φ : ({S : Finset I // IsMaximalFace K S} → L) → (H → C) :=
    fun y h => if hh : (dualWindow g h).Nonempty then z (y (pickMax h hh)) h else z x₀ h
  refine ⟨g ∘ φ, ?_, ?_, ?_⟩
  · rw [generatesFun_iff]
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      exact hgen_g ▸ Set.mem_range_self (φ y)
    · intro hw
      let x : L := ⟨w, hw⟩
      refine ⟨fun _ => x, ?_⟩
      funext i
      refine ((determines_iff g i _).mp (determines_inputWindow g i)
        (φ (fun _ => x)) (z x) fun h hh => ?_).trans (congrArg (fun u => u i) (hz x))
      have hdw : (dualWindow g h).Nonempty := ⟨i, (mem_dualWindow_iff g h i).mpr hh⟩
      simp [φ, hdw]
  · intro _
    rw [commComplex_le_iff]
    intro j hjne
    have hsub : dualWindow (g ∘ φ) j ⊆ j.1 := by
      intro i hi
      rw [mem_dualWindow_iff, mem_inputWindow_iff_exists_diff] at hi
      rcases hi with ⟨y₁, y₂, hy, hne⟩
      have hdiff : ∃ h ∈ inputWindow g i, φ y₁ h ≠ φ y₂ h := by
        by_contra hno
        push Not at hno
        exact hne ((determines_iff g i _).mp (determines_inputWindow g i) (φ y₁) (φ y₂) hno)
      rcases hdiff with ⟨h, hhi, hφne⟩
      have hdw : (dualWindow g h).Nonempty := ⟨i, (mem_dualWindow_iff g h i).mpr hhi⟩
      have hjeq : pickMax h hdw = j := by
        by_contra hne_j
        apply hφne
        simp only [φ, hdw, ↓reduceDIte]
        rw [hy (pickMax h hdw) hne_j]
      exact hjeq ▸ hpickMax h hdw ((mem_dualWindow_iff g h i).mpr hhi)
    exact (K.isRelLowerSet_faces j.2.1).2 hsub hjne
  · intro x
    funext i
    refine ((determines_iff g i _).mp (determines_inputWindow g i) (φ (fun _ => x)) (z x)
      fun h hh => ?_).trans (congrArg (fun u => u i) (hz x))
    have hdw : (dualWindow g h).Nonempty := ⟨i, (mem_dualWindow_iff g h i).mpr hh⟩
    simp [φ, hdw]

end CompositionAndCanonical

end Papers.arxiv_2511_21226
end
