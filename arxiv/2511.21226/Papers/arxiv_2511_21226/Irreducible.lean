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
public import Mathlib.GroupTheory.GroupAction.Defs
public import Papers.arxiv_2511_21226.Defs
public import Papers.arxiv_2511_21226.Structural

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Lattice.Image

/-!
# Irreducible Components, Symmetries, and Realizing Complexes

This module formalizes Sections 2.4–2.6 of `arXiv:2511.21226v1`: irreducible languages vs.
connected complexes (`prop_irreducible`), product decomposition of minimal generating complexes,
symmetry equivariance (`prop_symmetries`), and realizing arbitrary finite simplicial complexes.

## Main declarations

- `Papers.arxiv_2511_21226.IsPartition`, `Papers.arxiv_2511_21226.IsIrreducibleLang`,
  `Papers.arxiv_2511_21226.IsConnectedComplex`: binary partitions, language irreducibility, and
  complex connectedness.
- `Papers.arxiv_2511_21226.isIrreducibleLang_iff_forall_generates_isConnected`:
  `L` is irreducible iff every generating complex is connected (`prop_irreducible`).
- `Papers.arxiv_2511_21226.MinimalGen`, `Papers.arxiv_2511_21226.prodLang`,
  `Papers.arxiv_2511_21226.disjointUnionComplex`,
  `Papers.arxiv_2511_21226.minimalGen_prodLang_iff`: minimal complex characterization for
  product languages.
- `Papers.arxiv_2511_21226.actSeq`, `Papers.arxiv_2511_21226.IsGroupInvariant`,
  `Papers.arxiv_2511_21226.smulComplex`,
  `Papers.arxiv_2511_21226.Generates.smul_of_invariant`: symmetry equivariance
  (`prop_symmetries`).
- `Papers.arxiv_2511_21226.exists_realizing_lang`: realizing an arbitrary finite complex.

## Source correspondence

- `finite.tex:460-487` (, Product corollary):
  `isIrreducibleLang_iff_forall_generates_isConnected`, `minimalGen_prodLang_iff`.
- `finite.tex:517-525`: `Generates.smul_of_invariant`.
- `finite.tex:559-575`: `exists_realizing_lang`.

## Formalization Notes

None (tacit `L_j.Nonempty` is made explicit in `minimalGen_prodLang_iff`).
-/

public section

namespace Papers.arxiv_2511_21226

open Finset Set

section IrreducibleAndProduct

/-- A nontrivial binary partition `I = I₀ ⊔ I₁`. -/
def IsPartition {I : Type*} (I₀ I₁ : Set I) : Prop :=
  Disjoint I₀ I₁ ∧ I₀ ∪ I₁ = Set.univ ∧ I₀.Nonempty ∧ I₁.Nonempty

theorem isPartition_iff {I : Type*} (I₀ I₁ : Set I) :
    IsPartition I₀ I₁ ↔ Disjoint I₀ I₁ ∧ I₀ ∪ I₁ = Set.univ ∧ I₀.Nonempty ∧ I₁.Nonempty :=
  Iff.rfl

/-- A language `L ⊆ A^I` is irreducible (`finite.tex:460-462`) if no nontrivial partition
`I = I₀ ⊔ I₁` decomposes `L` as `π_{I₀}(L) × π_{I₁}(L)`. -/
def IsIrreducibleLang {I A : Type*} (L : Set (I → A)) : Prop :=
  ¬∃ I₀ I₁ : Set I, IsPartition I₀ I₁ ∧
    ∀ y₀ ∈ projLang I₀ L, ∀ y₁ ∈ projLang I₁ L,
      ∃ x ∈ L, x ∘ Subtype.val = y₀ ∧ x ∘ Subtype.val = y₁

theorem isIrreducibleLang_iff {I A : Type*} (L : Set (I → A)) :
    IsIrreducibleLang L ↔ ¬∃ I₀ I₁ : Set I, IsPartition I₀ I₁ ∧
      ∀ y₀ ∈ projLang I₀ L, ∀ y₁ ∈ projLang I₁ L,
        ∃ x ∈ L, x ∘ Subtype.val = y₀ ∧ x ∘ Subtype.val = y₁ :=
  Iff.rfl

/-- A simplicial complex `K` over `I` is connected (`finite.tex:465`) if there is no nontrivial
partition `I = I₀ ⊔ I₁` such that every simplex of `K` lies in `I₀` or in `I₁`. -/
def IsConnectedComplex {I : Type*} (K : PreAbstractSimplicialComplex I) : Prop :=
  ¬∃ I₀ I₁ : Set I, IsPartition I₀ I₁ ∧
    ∀ S ∈ K, (S : Set I) ⊆ I₀ ∨ (S : Set I) ⊆ I₁

theorem isConnectedComplex_iff {I : Type*} (K : PreAbstractSimplicialComplex I) :
    IsConnectedComplex K ↔ ¬∃ I₀ I₁ : Set I, IsPartition I₀ I₁ ∧
      ∀ S ∈ K, (S : Set I) ⊆ I₀ ∨ (S : Set I) ⊆ I₁ :=
  Iff.rfl

private theorem subtype_filter_map_eq {I : Type*} (P : Set I) {S T : Finset I}
    (hTS : T ⊆ S) {σ : Finset P}
    (hmap : σ.map (Function.Embedding.subtype (· ∈ P)) = S)
    [DecidablePred fun u : P => u.1 ∈ T] :
    (σ.filter fun u => u.1 ∈ T).map (Function.Embedding.subtype (· ∈ P)) = T := by
  ext t
  simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨u, ⟨_, hut⟩, rfl⟩
    exact hut
  · intro ht
    have htS : t ∈ σ.map (Function.Embedding.subtype (· ∈ P)) := hmap ▸ hTS ht
    rcases Finset.mem_map.mp htS with ⟨u, huσ, rfl⟩
    exact ⟨u, ⟨huσ, ht⟩, rfl⟩

/-- Disjoint union of two complexes on `I₀` and `I₁`. -/
def binarySumComplex {I : Type*} (I₀ I₁ : Set I)
    (K₀ : PreAbstractSimplicialComplex I₀) (K₁ : PreAbstractSimplicialComplex I₁) :
    PreAbstractSimplicialComplex I where
  faces := {S : Finset I | S.Nonempty ∧
    ((∃ σ ∈ K₀, σ.map (Function.Embedding.subtype (· ∈ I₀)) = S) ∨
     (∃ σ ∈ K₁, σ.map (Function.Embedding.subtype (· ∈ I₁)) = S))}
  isRelLowerSet_faces := by
    classical
    intro S ⟨hSne, hS⟩
    refine ⟨hSne, fun {T} hTS hTne => ⟨hTne, ?_⟩⟩
    rcases hS with ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
    · refine Or.inl ⟨σ.filter (fun u => u.1 ∈ T), ?_, subtype_filter_map_eq I₀ hTS rfl⟩
      refine (K₀.isRelLowerSet_faces hσ).2 (Finset.filter_subset _ _) ?_
      rcases hTne with ⟨t, ht⟩
      rcases Finset.mem_map.mp (hTS ht) with ⟨u, huσ, hut⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨huσ, by simpa [← hut] using ht⟩⟩
    · refine Or.inr ⟨σ.filter (fun u => u.1 ∈ T), ?_, subtype_filter_map_eq I₁ hTS rfl⟩
      refine (K₁.isRelLowerSet_faces hσ).2 (Finset.filter_subset _ _) ?_
      rcases hTne with ⟨t, ht⟩
      rcases Finset.mem_map.mp (hTS ht) with ⟨u, huσ, hut⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨huσ, by simpa [← hut] using ht⟩⟩

@[simp]
theorem mem_binarySumComplex_iff {I : Type*} (I₀ I₁ : Set I)
    (K₀ : PreAbstractSimplicialComplex I₀) (K₁ : PreAbstractSimplicialComplex I₁)
    (S : Finset I) :
    S ∈ binarySumComplex I₀ I₁ K₀ K₁ ↔ S.Nonempty ∧
      ((∃ σ ∈ K₀, σ.map (Function.Embedding.subtype (· ∈ I₀)) = S) ∨
       (∃ σ ∈ K₁, σ.map (Function.Embedding.subtype (· ∈ I₁)) = S)) :=
  Iff.rfl

private theorem lift_fin_surj {M N : ℕ} (hMN : N + 1 ≤ M) {J : Type} [Fintype J] {X Y : Type*}
    {K : PreAbstractSimplicialComplex X} {Mset : Set (X → Y)}
    {g : (J → Fin (N + 1)) → (X → Y)} (hg : Set.range g = Mset) (hKg : commComplex g ≤ K) :
    ∃ f : (J → Fin M) → (X → Y), Set.range f = Mset ∧ commComplex f ≤ K := by
  let p : Fin M → Fin (N + 1) := fun m =>
    if hm : m.val < N + 1 then ⟨m.val, hm⟩ else 0
  have hp : Function.Surjective p := by
    intro b
    refine ⟨⟨b.val, lt_of_lt_of_le b.isLt hMN⟩, ?_⟩
    simp [p, b.isLt]
  refine ⟨fun x => g (p ∘ x), ?_, ?_⟩
  · rw [← hg]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact Set.mem_range_self _
    · rintro ⟨z, rfl⟩
      choose inv hinv using fun j => hp (z j)
      exact ⟨inv, congrArg g (funext hinv)⟩
  · intro S hS
    apply hKg
    change S ∈ commComplex (fun x => g (p ∘ x)) at hS
    change S ∈ commComplex g
    rcases (mem_commComplex_iff _ S).mp hS with ⟨hSne, j, hj⟩
    refine (mem_commComplex_iff g S).mpr ⟨hSne, j, (mem_jointInputWindow_iff g S j).mpr ?_⟩
    intro i hi
    rcases (mem_inputWindow_iff_exists_diff _ i j).mp
      ((mem_jointInputWindow_iff _ S j).mp hj i hi) with ⟨x, y, hxy, hne⟩
    rw [mem_inputWindow_iff_exists_diff]
    exact ⟨p ∘ x, p ∘ y, fun k hk => congrArg p (hxy k hk), hne⟩

theorem generates_binarySumComplex_of_product {I A : Type*} {L : Set (I → A)}
    {I₀ I₁ : Set I} (hpart : IsPartition I₀ I₁)
    (hprod : ∀ y₀ ∈ projLang I₀ L, ∀ y₁ ∈ projLang I₁ L,
      ∃ x ∈ L, x ∘ Subtype.val = y₀ ∧ x ∘ Subtype.val = y₁)
    {K₀ : PreAbstractSimplicialComplex I₀} {K₁ : PreAbstractSimplicialComplex I₁}
    (h0 : Generates K₀ (projLang I₀ L)) (h1 : Generates K₁ (projLang I₁ L)) :
    Generates (binarySumComplex I₀ I₁ K₀ K₁) L := by
  classical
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
  · have hL0ne : (projLang I₀ L).Nonempty := by
      rcases hLne with ⟨x, hx⟩
      exact ⟨x ∘ Subtype.val, (mem_projLang_iff I₀ L _).mpr ⟨x, hx, rfl⟩⟩
    have hL1ne : (projLang I₁ L).Nonempty := by
      rcases hLne with ⟨x, hx⟩
      exact ⟨x ∘ Subtype.val, (mem_projLang_iff I₁ L _).mpr ⟨x, hx, rfl⟩⟩
    rcases exists_gen_fin_of_nonempty h0 hL0ne 0 with ⟨c₀, J₀, _, g₀, hg₀, hKg₀⟩
    rcases exists_gen_fin_of_nonempty h1 hL1ne 0 with ⟨c₁, J₁, _, g₁, hg₁, hKg₁⟩
    let M := max (max 0 c₀ + 1) (max 0 c₁ + 1)
    rcases lift_fin_surj (M := M) (by omega) hg₀ hKg₀ with ⟨f₀, hf₀, hKf₀⟩
    rcases lift_fin_surj (M := M) (by omega) hg₁ hKg₁ with ⟨f₁, hf₁, hKf₁⟩
    have hdisj : Disjoint I₀ I₁ := hpart.1
    have huniv : I₀ ∪ I₁ = Set.univ := hpart.2.1
    let f : (J₀ ⊕ J₁ → Fin M) → (I → A) := fun x i =>
      if hi0 : i ∈ I₀ then f₀ (fun j => x (Sum.inl j)) ⟨i, hi0⟩
      else f₁ (fun j => x (Sum.inr j))
        ⟨i, (Set.eq_univ_iff_forall.mp huniv i).resolve_left hi0⟩
    refine Generates.of_finite f ?_ ?_
    · rw [generatesFun_iff]
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        have h0mem : f₀ (fun j => x (Sum.inl j)) ∈ projLang I₀ L := hf₀ ▸ Set.mem_range_self _
        have h1mem : f₁ (fun j => x (Sum.inr j)) ∈ projLang I₁ L := hf₁ ▸ Set.mem_range_self _
        rcases hprod _ h0mem _ h1mem with ⟨u, huL, hu0, hu1⟩
        have heq : f x = u := by
          funext i
          by_cases hi0 : i ∈ I₀
          · dsimp only [f]
            split_ifs
            exact (congrFun hu0 ⟨i, hi0⟩).symm
          · have hi1 : i ∈ I₁ := (Set.eq_univ_iff_forall.mp huniv i).resolve_left hi0
            dsimp only [f]
            split_ifs
            exact (congrFun hu1 ⟨i, hi1⟩).symm
        rwa [heq]
      · intro hwL
        have hw0 : w ∘ Subtype.val ∈ Set.range f₀ :=
          hf₀.symm ▸ (mem_projLang_iff I₀ L _).mpr ⟨w, hwL, rfl⟩
        have hw1 : w ∘ Subtype.val ∈ Set.range f₁ :=
          hf₁.symm ▸ (mem_projLang_iff I₁ L _).mpr ⟨w, hwL, rfl⟩
        rcases hw0 with ⟨x₀, hx₀⟩
        rcases hw1 with ⟨x₁, hx₁⟩
        refine ⟨Sum.elim x₀ x₁, ?_⟩
        funext i
        by_cases hi0 : i ∈ I₀
        · simp [f, hi0, congrFun hx₀ ⟨i, hi0⟩]
        · simp [f, hi0, congrFun hx₁
            ⟨i, (Set.eq_univ_iff_forall.mp huniv i).resolve_left hi0⟩]
    · intro _ S hS
      change S ∈ binarySumComplex I₀ I₁ K₀ K₁
      rw [mem_binarySumComplex_iff]
      rcases (mem_commComplex_iff f S).mp hS with ⟨hSne, j, hj⟩
      refine ⟨hSne, ?_⟩
      rcases j with j₀ | j₁
      · have hSI0 : (S : Set I) ⊆ I₀ := by
          intro i hi
          rcases (mem_inputWindow_iff_exists_diff f i (Sum.inl j₀)).mp
            ((mem_jointInputWindow_iff f S _).mp hj i hi) with ⟨x, y, hxy, hne⟩
          by_contra hi0
          apply hne
          dsimp only [f]
          split_ifs
          congr 1
          funext k
          exact hxy (Sum.inr k) (by simp)
        let σ : Finset I₀ := S.subtype (· ∈ I₀)
        have hσmap : σ.map (Function.Embedding.subtype (· ∈ I₀)) = S := by
          ext i
          simp only [σ, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
          exact ⟨fun ⟨_, hu, heq⟩ => heq ▸ hu, fun hi => ⟨⟨i, hSI0 hi⟩, hi, rfl⟩⟩
        refine Or.inl ⟨σ, hKf₀ ?_, hσmap⟩
        change σ ∈ commComplex f₀
        rw [mem_commComplex_iff]
        refine ⟨?_, j₀, (mem_jointInputWindow_iff f₀ σ j₀).mpr fun u hu => ?_⟩
        · rcases hSne with ⟨i, hi⟩
          exact ⟨⟨i, hSI0 hi⟩, Finset.mem_subtype.mpr hi⟩
        · have huS : u.1 ∈ S := Finset.mem_subtype.mp hu
          rcases (mem_inputWindow_iff_exists_diff f u.1 (Sum.inl j₀)).mp
            ((mem_jointInputWindow_iff f S _).mp hj u.1 huS) with ⟨x, y, hxy, hne⟩
          rw [mem_inputWindow_iff_exists_diff]
          refine ⟨fun k => x (Sum.inl k), fun k => y (Sum.inl k),
            fun k hk => hxy (Sum.inl k) (by simp [hk]), ?_⟩
          simpa [f, u.2] using hne
      · have hSI1 : (S : Set I) ⊆ I₁ := by
          intro i hi
          rcases (mem_inputWindow_iff_exists_diff f i (Sum.inr j₁)).mp
            ((mem_jointInputWindow_iff f S _).mp hj i hi) with ⟨x, y, hxy, hne⟩
          by_contra hi1
          have hi0 : i ∈ I₀ := (Set.eq_univ_iff_forall.mp huniv i).resolve_right hi1
          apply hne
          dsimp only [f]
          split_ifs
          congr 1
          funext k
          exact hxy (Sum.inl k) (by simp)
        let σ : Finset I₁ := S.subtype (· ∈ I₁)
        have hσmap : σ.map (Function.Embedding.subtype (· ∈ I₁)) = S := by
          ext i
          simp only [σ, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
          exact ⟨fun ⟨_, hu, heq⟩ => heq ▸ hu, fun hi => ⟨⟨i, hSI1 hi⟩, hi, rfl⟩⟩
        refine Or.inr ⟨σ, hKf₁ ?_, hσmap⟩
        change σ ∈ commComplex f₁
        rw [mem_commComplex_iff]
        refine ⟨?_, j₁, (mem_jointInputWindow_iff f₁ σ j₁).mpr fun u hu => ?_⟩
        · rcases hSne with ⟨i, hi⟩
          exact ⟨⟨i, hSI1 hi⟩, Finset.mem_subtype.mpr hi⟩
        · have huS : u.1 ∈ S := Finset.mem_subtype.mp hu
          rcases (mem_inputWindow_iff_exists_diff f u.1 (Sum.inr j₁)).mp
            ((mem_jointInputWindow_iff f S _).mp hj u.1 huS) with ⟨x, y, hxy, hne⟩
          rw [mem_inputWindow_iff_exists_diff]
          refine ⟨fun k => x (Sum.inr k), fun k => y (Sum.inr k),
            fun k hk => hxy (Sum.inr k) (by simp [hk]), ?_⟩
          have hi0 : u.1 ∉ I₀ := fun h => hpart.1.le_bot ⟨h, u.2⟩
          simpa [f, hi0] using hne

/-- Proposition (`finite.tex:467-469`, ): a language `L` is
irreducible iff every complex generating `L` is connected. -/
theorem isIrreducibleLang_iff_forall_generates_isConnected {I A : Type*} [Finite I] [Finite A]
    (L : Set (I → A)) :
    IsIrreducibleLang L ↔
      ∀ K : PreAbstractSimplicialComplex I, Generates K L → IsConnectedComplex K := by
  classical
  constructor
  · intro hirred K hgen ⟨I₀, I₁, hpart, hdisc⟩
    apply hirred
    refine ⟨I₀, I₁, hpart, fun y₀ hy₀ y₁ hy₁ => ?_⟩
    rw [generates_iff] at hgen
    rcases hgen with ⟨B, J, _, _, f, hf, hK⟩
    rw [generatesFun_iff] at hf
    rw [mem_projLang_iff] at hy₀ hy₁
    rcases hy₀ with ⟨w₀, hw₀L, hw₀⟩
    rcases hy₁ with ⟨w₁, hw₁L, hw₁⟩
    rw [← hf] at hw₀L hw₁L
    rcases hw₀L with ⟨x₀, rfl⟩
    rcases hw₁L with ⟨x₁, rfl⟩
    have hdisjW : ∀ i₀ ∈ I₀, ∀ i₁ ∈ I₁,
        Disjoint (inputWindow f i₀) (inputWindow f i₁) := by
      intro i₀ hi₀ i₁ hi₁
      rw [Finset.disjoint_left]
      intro j hj₀ hj₁
      have hmem : ({i₀, i₁} : Finset I) ∈ commComplex f := by
        rw [mem_commComplex_iff]
        refine ⟨⟨i₀, by simp⟩, j, (mem_jointInputWindow_iff _ _ _).mpr ?_⟩
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
      rcases hdisc _ (hK hmem) with hsub0 | hsub1
      · exact hpart.1.le_bot ⟨hsub0 (by simp), hi₁⟩
      · exact hpart.1.le_bot ⟨hi₀, hsub1 (by simp)⟩
    let U₀ : Set J := {j : J | ∃ i ∈ I₀, j ∈ inputWindow f i}
    let x : J → B := fun j => if j ∈ U₀ then x₀ j else x₁ j
    refine ⟨f x, hf ▸ Set.mem_range_self x, ?_, ?_⟩
    · rw [← hw₀]
      funext ⟨i₀, hi₀⟩
      refine (determines_iff f i₀ _).mp (determines_inputWindow f i₀) x x₀ fun j hj => ?_
      have hjU : j ∈ U₀ := ⟨i₀, hi₀, hj⟩
      simp [x, hjU]
    · rw [← hw₁]
      funext ⟨i₁, hi₁⟩
      refine (determines_iff f i₁ _).mp (determines_inputWindow f i₁) x x₁ fun j hj => ?_
      have hjU : j ∉ U₀ := by
        rintro ⟨i₀, hi₀, hj₀⟩
        exact (Finset.disjoint_left.mp (hdisjW i₀ hi₀ i₁ hi₁) hj₀) hj
      simp [x, hjU]
  · intro hconn ⟨I₀, I₁, hpart, hprod⟩
    have h0 := generates_top (projLang I₀ L)
    have h1 := generates_top (projLang I₁ L)
    have hgen := generates_binarySumComplex_of_product hpart hprod h0 h1
    apply hconn _ hgen
    refine ⟨I₀, I₁, hpart, fun S hS => ?_⟩
    rw [mem_binarySumComplex_iff] at hS
    rcases hS with ⟨_, ⟨σ, _, rfl⟩ | ⟨σ, _, rfl⟩⟩
    · refine Or.inl fun i hi => ?_
      rcases Finset.mem_map.mp hi with ⟨u, _, rfl⟩
      exact u.2
    · refine Or.inr fun i hi => ?_
      rcases Finset.mem_map.mp hi with ⟨u, _, rfl⟩
      exact u.2

/-- A complex `K` is minimal generating `L` if `Generates K L` and no strictly smaller complex
generates `L`. -/
def MinimalGen {I A : Type*} (K : PreAbstractSimplicialComplex I) (L : Set (I → A)) : Prop :=
  Generates K L ∧ ∀ K', Generates K' L → K' ≤ K → K' = K

theorem minimalGen_iff {I A : Type*} (K : PreAbstractSimplicialComplex I) (L : Set (I → A)) :
    MinimalGen K L ↔ Generates K L ∧ ∀ K', Generates K' L → K' ≤ K → K' = K :=
  Iff.rfl

/-- Language product along a partition `part : ι → Set I`. -/
def prodLang {I A ι : Type*} (part : ι → Set I) (L_ : ∀ j : ι, Set (part j → A)) :
    Set (I → A) :=
  {x : I → A | ∀ j : ι, (fun u : part j => x u.1) ∈ L_ j}

@[simp]
theorem mem_prodLang_iff {I A ι : Type*} (part : ι → Set I)
    (L_ : ∀ j : ι, Set (part j → A)) (x : I → A) :
    x ∈ prodLang part L_ ↔ ∀ j : ι, (fun u : part j => x u.1) ∈ L_ j :=
  Iff.rfl

/-- Disjoint union complex `⨆ j, K_j` over a partition `part : ι → Set I`. -/
def disjointUnionComplex {I ι : Type*} (part : ι → Set I)
    (K_ : ∀ j : ι, PreAbstractSimplicialComplex (part j)) : PreAbstractSimplicialComplex I where
  faces := {S : Finset I | S.Nonempty ∧
    ∃ (j : ι) (σ : Finset (part j)), σ ∈ K_ j ∧
      σ.map (Function.Embedding.subtype (· ∈ part j)) = S}
  isRelLowerSet_faces := by
    classical
    intro S ⟨hSne, j, σ, hσ, hmap⟩
    refine ⟨hSne, fun {T} hTS hTne => ⟨hTne, j, σ.filter (fun u => u.1 ∈ T), ?_,
      subtype_filter_map_eq (part j) hTS hmap⟩⟩
    refine (K_ j).isRelLowerSet_faces hσ |>.2 (Finset.filter_subset _ _) ?_
    rcases hTne with ⟨t, ht⟩
    have htS : t ∈ σ.map (Function.Embedding.subtype (· ∈ part j)) := hmap ▸ hTS ht
    rcases Finset.mem_map.mp htS with ⟨u, huσ, hut⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨huσ, by simpa [← hut] using ht⟩⟩

@[simp]
theorem mem_disjointUnionComplex_iff {I ι : Type*} (part : ι → Set I)
    (K_ : ∀ j : ι, PreAbstractSimplicialComplex (part j)) (S : Finset I) :
    S ∈ disjointUnionComplex part K_ ↔ S.Nonempty ∧
      ∃ (j : ι) (σ : Finset (part j)), σ ∈ K_ j ∧
        σ.map (Function.Embedding.subtype (· ∈ part j)) = S :=
  Iff.rfl

/-- Product Corollary (`finite.tex:478-480`): minimal complexes generating a finite product of
nonempty languages `∏ j, L_j` are precisely the disjoint unions `⨆ j, K_j` of minimal complexes
generating `L_j`. -/
theorem minimalGen_prodLang_iff {I A ι : Type*} [Finite ι]
    (part : ι → Set I) (hdisj : Pairwise fun a b => Disjoint (part a) (part b))
    (huniv : ⋃ j, part j = Set.univ)
    (L_ : ∀ j : ι, Set (part j → A)) (hLne : ∀ j, (L_ j).Nonempty)
    (K : PreAbstractSimplicialComplex I) :
    MinimalGen K (prodLang part L_) ↔
      ∃ K_ : ∀ j, PreAbstractSimplicialComplex (part j),
        (∀ j, MinimalGen (K_ j) (L_ j)) ∧ K = disjointUnionComplex part K_ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hproj_eq : ∀ j : ι, projLang (part j) (prodLang part L_) = L_ j := by
    intro j
    ext y
    rw [mem_projLang_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx j
    · intro hy
      choose pick hpick using hLne
      have hidx : ∀ i : I, ∃ m : ι, i ∈ part m := fun i =>
        Set.mem_iUnion.mp (huniv ▸ Set.mem_univ i)
      let idx : I → ι := fun i => Classical.choose (hidx i)
      have hmem_idx : ∀ i : I, i ∈ part (idx i) := fun i => Classical.choose_spec (hidx i)
      let x : I → A := fun i => if hi : i ∈ part j then y ⟨i, hi⟩ else
        pick (idx i) ⟨i, hmem_idx i⟩
      refine ⟨x, fun m => ?_, ?_⟩
      · by_cases hmj : m = j
        · subst hmj
          have heq : (fun u : part m => x u.1) = y := by
            funext ⟨i, hi⟩
            simp [x, hi]
          rwa [heq]
        · have heq : (fun u : part m => x u.1) = pick m := by
            funext ⟨i, hi⟩
            have hi_not_j : i ∉ part j := fun hij =>
              (hdisj (Ne.symm hmj)).le_bot ⟨hij, hi⟩
            have hidx_eq : idx i = m := by
              by_contra hne
              exact (hdisj hne).le_bot ⟨hmem_idx i, hi⟩
            dsimp only [x]
            rw [dite_eq_right_iff.mpr (fun h => absurd h hi_not_j)]
            have hcast : ∀ (q : ι) (hq : i ∈ part q), q = m → pick q ⟨i, hq⟩ = pick m ⟨i, hi⟩ := by
              rintro q hq rfl
              rfl
            exact hcast (idx i) (hmem_idx i) hidx_eq
          rw [heq]
          exact hpick m
      · funext ⟨i, hi⟩
        simp [x, hi]
  have hgen_disjoint : ∀ K_ : ∀ j, PreAbstractSimplicialComplex (part j),
      (∀ j, Generates (K_ j) (L_ j)) →
      Generates (disjointUnionComplex part K_) (prodLang part L_) := by
    intro K_ hgenK
    have hall : ∀ j : ι, ∃ (c : ℕ) (J : Type) (_ : Fintype J)
        (g : (J → Fin (max 0 c + 1)) → (part j → A)),
        Set.range g = L_ j ∧ commComplex g ≤ K_ j :=
      fun j => exists_gen_fin_of_nonempty (hgenK j) (hLne j) 0
    choose c_ J_ hJ_ g_ hg_ hKg_ using hall
    let M : ℕ := 1 + Finset.univ.sup (fun j => max 0 (c_ j) + 1)
    have hflift : ∀ j : ι, ∃ g : (J_ j → Fin M) → (part j → A),
        Set.range g = L_ j ∧ commComplex g ≤ K_ j := by
      intro j
      have hle : max 0 (c_ j) + 1 ≤ M := by
        have h1 : max 0 (c_ j) + 1 ≤ Finset.univ.sup (fun m => max 0 (c_ m) + 1) :=
          Finset.le_sup (f := fun m => max 0 (c_ m) + 1) (Finset.mem_univ j)
        omega
      exact lift_fin_surj hle (hg_ j) (hKg_ j)
    choose f_ hf_ hKf_ using hflift
    have hidx : ∀ i : I, ∃ m : ι, i ∈ part m := fun i =>
      Set.mem_iUnion.mp (huniv ▸ Set.mem_univ i)
    let idx : I → ι := fun i => Classical.choose (hidx i)
    have hmem_idx : ∀ i : I, i ∈ part (idx i) := fun i => Classical.choose_spec (hidx i)
    let f : ((Σ j : ι, J_ j) → Fin M) → (I → A) := fun x i =>
      f_ (idx i) (fun k => x ⟨idx i, k⟩) ⟨i, hmem_idx i⟩
    refine Generates.of_finite f ?_ ?_
    · rw [generatesFun_iff]
      ext w
      constructor
      · rintro ⟨x, rfl⟩ j
        have heq : (fun u : part j => f x u.1) = f_ j (fun k => x ⟨j, k⟩) := by
          funext ⟨i, hi⟩
          have hidx_eq : idx i = j := by
            by_contra hne
            exact (hdisj hne).le_bot ⟨hmem_idx i, hi⟩
          dsimp [f]
          have hcast : ∀ (q : ι) (hq : i ∈ part q), q = j →
              f_ q (fun k => x ⟨q, k⟩) ⟨i, hq⟩ = f_ j (fun k => x ⟨j, k⟩) ⟨i, hi⟩ := by
            rintro q hq rfl
            rfl
          exact hcast (idx i) (hmem_idx i) hidx_eq
        rw [heq, ← hf_ j]
        exact Set.mem_range_self _
      · intro hw
        have hmem_g : ∀ j : ι, (fun u : part j => w u.1) ∈ Set.range (f_ j) :=
          fun j => (hf_ j).symm ▸ hw j
        choose x_ hx_ using hmem_g
        refine ⟨fun p => x_ p.1 p.2, ?_⟩
        funext i
        dsimp [f]
        exact congrFun (hx_ (idx i)) ⟨i, hmem_idx i⟩
    · intro _ S hS
      change S ∈ disjointUnionComplex part K_
      rw [mem_disjointUnionComplex_iff]
      rcases (mem_commComplex_iff f S).mp hS with ⟨hSne, ⟨j, k⟩, hjk⟩
      have hSsub : (S : Set I) ⊆ part j := by
        intro i hi
        rcases (mem_inputWindow_iff_exists_diff f i ⟨j, k⟩).mp
          ((mem_jointInputWindow_iff f S ⟨j, k⟩).mp hjk i hi) with ⟨x, y, hxy, hne⟩
        by_contra hij
        have hij_ne : idx i ≠ j := fun h => hij (h ▸ hmem_idx i)
        apply hne
        dsimp [f]
        congr 1
        funext k'
        exact hxy ⟨idx i, k'⟩ (by simp [hij_ne])
      let σ : Finset (part j) := S.subtype (· ∈ part j)
      have hσmap : σ.map (Function.Embedding.subtype (· ∈ part j)) = S := by
        ext i
        simp only [σ, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
        exact ⟨fun ⟨_, hu, heq⟩ => heq ▸ hu, fun hi => ⟨⟨i, hSsub hi⟩, hi, rfl⟩⟩
      refine ⟨hSne, j, σ, hKf_ j ?_, hσmap⟩
      change σ ∈ commComplex (f_ j)
      rw [mem_commComplex_iff]
      refine ⟨?_, k, (mem_jointInputWindow_iff (f_ j) σ k).mpr fun u hu => ?_⟩
      · rcases hSne with ⟨i, hi⟩
        exact ⟨⟨i, hSsub hi⟩, Finset.mem_subtype.mpr hi⟩
      · have huS : u.1 ∈ S := Finset.mem_subtype.mp hu
        rcases (mem_inputWindow_iff_exists_diff f u.1 ⟨j, k⟩).mp
          ((mem_jointInputWindow_iff f S ⟨j, k⟩).mp hjk u.1 huS) with ⟨x, y, hxy, hne⟩
        rw [mem_inputWindow_iff_exists_diff]
        have hidx_u : idx u.1 = j := by
          by_contra hne_u
          exact (hdisj hne_u).le_bot ⟨hmem_idx u.1, u.2⟩
        refine ⟨fun m => x ⟨j, m⟩, fun m => y ⟨j, m⟩,
          fun m hm => hxy ⟨j, m⟩ (by simp [hm]), ?_⟩
        intro heq
        apply hne
        dsimp [f]
        have hsub : ∀ z : (Σ p : ι, J_ p) → Fin M,
            f_ (idx u.1) (fun k' => z ⟨idx u.1, k'⟩) ⟨u.1, hmem_idx u.1⟩ =
              f_ j (fun k' => z ⟨j, k'⟩) u := by
          intro z
          have hcast : ∀ (q : ι) (hq : u.1 ∈ part q), q = j →
              f_ q (fun k' => z ⟨q, k'⟩) ⟨u.1, hq⟩ = f_ j (fun k' => z ⟨j, k'⟩) u := by
            rintro q hq rfl
            rfl
          exact hcast (idx u.1) (hmem_idx u.1) hidx_u
        rwa [hsub x, hsub y]
  have huniq_part : ∀ {j m : ι} {σ : Finset (part j)} {τ : Finset (part m)},
      σ.Nonempty →
      τ.map (Function.Embedding.subtype (· ∈ part m)) =
        σ.map (Function.Embedding.subtype (· ∈ part j)) →
      j = m := by
    intro j m σ τ ⟨u, hu⟩ hmap
    have hu1 : u.1 ∈ τ.map (Function.Embedding.subtype (· ∈ part m)) := by
      rw [hmap, Finset.mem_map]
      exact ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hu1 with ⟨v, _, huv⟩
    by_contra hne
    exact (hdisj hne).le_bot ⟨u.2, huv ▸ v.2⟩
  have hmap_inj : ∀ {j : ι} {σ τ : Finset (part j)},
      τ.map (Function.Embedding.subtype (· ∈ part j)) =
        σ.map (Function.Embedding.subtype (· ∈ part j)) →
      τ = σ := by
    intro j σ τ hmap
    ext u
    have hmem : u ∈ τ ↔ u.1 ∈ τ.map (Function.Embedding.subtype (· ∈ part j)) :=
      (Finset.mem_map' _).symm
    rw [hmem, hmap]
    exact Finset.mem_map' _
  constructor
  · rintro ⟨hgenK, hminK⟩
    let K_ : ∀ j, PreAbstractSimplicialComplex (part j) := fun j => restrictComplex K (part j)
    have hgen_comp : ∀ j, Generates (K_ j) (L_ j) := fun j =>
      hproj_eq j ▸ hgenK.projLang (part j)
    have hDle : disjointUnionComplex part K_ ≤ K := by
      intro S hS
      change S ∈ disjointUnionComplex part K_ at hS
      rcases (mem_disjointUnionComplex_iff part K_ S).mp hS with ⟨_, j, σ, hσ, rfl⟩
      exact (mem_restrictComplex_iff K (part j) σ).mp hσ
    have hDeq : disjointUnionComplex part K_ = K :=
      hminK _ (hgen_disjoint K_ hgen_comp) hDle
    refine ⟨K_, fun j => ⟨hgen_comp j, fun K' hgenK' hleK' => ?_⟩, hDeq.symm⟩
    let K'_ : ∀ m, PreAbstractSimplicialComplex (part m) := fun m =>
      if hm : m = j then hm ▸ K' else K_ m
    have hK'_gen : ∀ m, Generates (K'_ m) (L_ m) := by
      intro m
      by_cases hm : m = j
      · subst hm; simpa [K'_] using hgenK'
      · simp [K'_, hm, hgen_comp m]
    have hle_disj : disjointUnionComplex part K'_ ≤ disjointUnionComplex part K_ := by
      intro S hS
      change S ∈ disjointUnionComplex part K'_ at hS
      change S ∈ disjointUnionComplex part K_
      rcases (mem_disjointUnionComplex_iff part K'_ S).mp hS with ⟨hSne, m, σ, hσ, rfl⟩
      refine ⟨hSne, m, σ, ?_, rfl⟩
      by_cases hm : m = j
      · subst hm
        change σ ∈ K'_ m at hσ
        have hσ' : σ ∈ K' := by simpa [K'_] using hσ
        exact hleK' hσ'
      · simpa [K'_, hm] using hσ
    have heq_disj := hminK _ (hgen_disjoint K'_ hK'_gen) (hle_disj.trans hDle)
    refine le_antisymm hleK' ?_
    intro σ hσ
    change σ ∈ K_ j at hσ
    change σ ∈ K'
    have hσne : σ.Nonempty := ((K_ j).isRelLowerSet_faces hσ).1
    have hmemD : σ.map (Function.Embedding.subtype (· ∈ part j)) ∈
        disjointUnionComplex part K_ := ⟨hσne.map, j, σ, hσ, rfl⟩
    have hmemD' : σ.map (Function.Embedding.subtype (· ∈ part j)) ∈
        disjointUnionComplex part K'_ := by
      rwa [heq_disj, ← hDeq]
    rcases (mem_disjointUnionComplex_iff part K'_ _).mp hmemD' with ⟨_, m, τ, hτ, hmap⟩
    have hjm : j = m := huniq_part hσne hmap
    subst hjm
    obtain rfl := hmap_inj hmap
    change τ ∈ K'_ j at hτ
    simpa [K'_] using hτ
  · rintro ⟨K_, hminK_, rfl⟩
    refine ⟨hgen_disjoint K_ (fun j => (hminK_ j).1), fun K' hgenK' hleK' => ?_⟩
    have hK'sub : ∀ j, restrictComplex K' (part j) ≤ K_ j := by
      intro j σ hσ
      change σ ∈ restrictComplex K' (part j) at hσ
      have hσne : σ.Nonempty := by
        rw [mem_restrictComplex_iff] at hσ
        exact Finset.map_nonempty.mp (K'.isRelLowerSet_faces hσ).1
      rw [mem_restrictComplex_iff] at hσ
      have hmem := hleK' hσ
      change _ ∈ disjointUnionComplex part K_ at hmem
      rcases (mem_disjointUnionComplex_iff part K_ _).mp hmem with ⟨_, m, τ, hτ, hmap⟩
      have hjm : j = m := huniq_part hσne hmap
      subst hjm
      obtain rfl := hmap_inj hmap
      exact hτ
    have hK'eq : ∀ j, restrictComplex K' (part j) = K_ j := fun j =>
      (hminK_ j).2 _ (hproj_eq j ▸ hgenK'.projLang (part j)) (hK'sub j)
    refine le_antisymm hleK' ?_
    intro S hS
    change S ∈ disjointUnionComplex part K_ at hS
    rcases (mem_disjointUnionComplex_iff part K_ S).mp hS with ⟨_, j, σ, hσ, rfl⟩
    have hσ' : σ ∈ restrictComplex K' (part j) := by rwa [hK'eq j]
    exact (mem_restrictComplex_iff K' (part j) σ).mp hσ'

end IrreducibleAndProduct

section SymmetriesAndRealization

/-- Action of a group `G` on `I → A` induced by an action on `I`: `(g • x) i = x (g⁻¹ • i)`. -/
def actSeq {G I A : Type*} [Group G] [MulAction G I] (g : G) (x : I → A) : I → A :=
  fun i => x (g⁻¹ • i)

/-- A language `L ⊆ A^I` is `G`-invariant when `g • x ∈ L` for all `g ∈ G` and `x ∈ L`. -/
def IsGroupInvariant {G I A : Type*} [Group G] [MulAction G I] (L : Set (I → A)) : Prop :=
  ∀ g : G, ∀ x ∈ L, actSeq g x ∈ L

theorem isGroupInvariant_iff {G I A : Type*} [Group G] [MulAction G I] (L : Set (I → A)) :
    IsGroupInvariant (G := G) L ↔ ∀ g : G, ∀ x ∈ L, actSeq g x ∈ L :=
  Iff.rfl

/-- Image of a complex `K` under `g ∈ G` acting on `I`. -/
def smulComplex {G I : Type*} [Group G] [MulAction G I] (g : G)
    (K : PreAbstractSimplicialComplex I) : PreAbstractSimplicialComplex I where
  faces := {S : Finset I | S.map (MulAction.toPerm g⁻¹).toEmbedding ∈ K}
  isRelLowerSet_faces := by
    intro S hS
    refine ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces hS).1, fun {T} hTS hTne => ?_⟩
    exact (K.isRelLowerSet_faces hS).2 (Finset.map_subset_map.mpr hTS) hTne.map

@[simp]
theorem mem_smulComplex_iff {G I : Type*} [Group G] [MulAction G I] (g : G)
    (K : PreAbstractSimplicialComplex I) (S : Finset I) :
    S ∈ smulComplex g K ↔ S.map (MulAction.toPerm g⁻¹).toEmbedding ∈ K :=
  Iff.rfl

theorem smulComplex_eq_map {G I : Type*} [Group G] [MulAction G I] [DecidableEq I]
    (g : G) (K : PreAbstractSimplicialComplex I) :
    smulComplex g K = K.map (fun i : I => g • i) := by
  refine SetLike.ext fun S => ?_
  rw [mem_smulComplex_iff, PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · intro hS
    refine ⟨S.map (MulAction.toPerm g⁻¹).toEmbedding, hS, ?_⟩
    ext i
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding,
      MulAction.toPerm_apply]
    constructor
    · rintro ⟨j, ⟨k, hk, rfl⟩, rfl⟩
      simpa using hk
    · intro hi
      exact ⟨g⁻¹ • i, ⟨i, hi, rfl⟩, by simp⟩
  · rintro ⟨σ, hσ, rfl⟩
    have heq : (σ.image fun i => g • i).map (MulAction.toPerm g⁻¹).toEmbedding = σ := by
      ext i
      simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding,
        MulAction.toPerm_apply]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        simpa using hj
      · intro hi
        exact ⟨g • i, ⟨i, hi, rfl⟩, by simp⟩
    rwa [heq]

/-- Proposition (`finite.tex:517-525`, ): if `L` is `G`-invariant and
`K` generates `L`, then `g • K` generates `L`. -/
theorem Generates.smul_of_invariant {G I A : Type*} [Group G] [MulAction G I]
    {L : Set (I → A)} (g : G) (hinv : IsGroupInvariant (G := G) L)
    {K : PreAbstractSimplicialComplex I} (hgen : Generates K L) :
    Generates (smulComplex g K) L := by
  rw [generates_iff] at hgen
  rcases hgen with ⟨B, J, _, hJ, f, hf, hK⟩
  rw [generatesFun_iff] at hf
  refine Generates.of_finite (fun x => actSeq g (f x)) ?_ ?_
  · rw [generatesFun_iff]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact hinv g (f x) (hf ▸ Set.mem_range_self x)
    · intro hy
      have hy' : actSeq g⁻¹ y ∈ L := hinv g⁻¹ y hy
      rw [← hf] at hy'
      rcases hy' with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      funext i
      have h := congrFun hx (g⁻¹ • i)
      simpa [actSeq] using h
  · intro instJ S hS
    obtain rfl := Subsingleton.elim instJ hJ
    change S ∈ smulComplex g K
    rw [mem_smulComplex_iff]
    apply hK
    change _ ∈ commComplex f
    rcases (mem_commComplex_iff (fun x => actSeq g (f x)) S).mp hS with ⟨hSne, j, hj⟩
    refine (mem_commComplex_iff f _).mpr ⟨hSne.map, j, (mem_jointInputWindow_iff f _ j).mpr ?_⟩
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨k, hkS, rfl⟩
    rcases (mem_inputWindow_iff_exists_diff _ k j).mp
      ((mem_jointInputWindow_iff _ S j).mp hj k hkS) with ⟨x, y, hxy, hne⟩
    rw [mem_inputWindow_iff_exists_diff]
    exact ⟨x, y, hxy, hne⟩

/-- Proposition (`finite.tex:559-575`): for any finite simplicial complex `K` over `I`, there
exists a finite alphabet `A` and a language `L ⊆ A^I` whose generating complexes are exactly the
complexes containing `K`. -/
theorem exists_realizing_lang {I : Type*} [Finite I]
    (K : PreAbstractSimplicialComplex I) :
    ∃ (A : Type) (_ : Fintype A) (L : Set (I → A)),
      ∀ K' : PreAbstractSimplicialComplex I, Generates K' L ↔ K ≤ K' := by
  classical
  have : Fintype I := Fintype.ofFinite I
  let FaceIdx := {S : Finset I // S ∈ K}
  let n := Fintype.card FaceIdx
  let e : Fin n ≃ FaceIdx := (Fintype.equivFin FaceIdx).symm
  let A : Type := Fin n → Bool
  let restrictFace : I → A → A := fun i h k => if i ∈ (e k).1 then h k else false
  let f : (Fin n → Bool) → (I → A) := fun h i => restrictFace i h
  let L : Set (I → A) := Set.range f
  refine ⟨A, inferInstance, L, fun K' => ?_⟩
  constructor
  · intro hgen S hSK
    let k : Fin n := e.symm ⟨S, hSK⟩
    let g : (I → A) → (I → Bool) := fun x i => x i k
    have hg_gen : Generates K' (g '' L) := by
      rw [generates_iff] at hgen
      rcases hgen with ⟨B, J, _, hJ, p, hp, hKp⟩
      rw [generatesFun_iff] at hp
      refine Generates.of_finite (g ∘ p) ?_ ?_
      · rw [generatesFun_iff, Set.range_comp, hp]
      · intro instJ T hT
        obtain rfl := Subsingleton.elim instJ hJ
        apply hKp
        change T ∈ commComplex p
        rcases (mem_commComplex_iff (g ∘ p) T).mp hT with ⟨hTne, j, hj⟩
        refine (mem_commComplex_iff p T).mpr ⟨hTne, j, (mem_jointInputWindow_iff p T j).mpr ?_⟩
        intro i hi
        rcases (mem_inputWindow_iff_exists_diff (g ∘ p) i j).mp
          ((mem_jointInputWindow_iff (g ∘ p) T j).mp hj i hi) with ⟨x, y, hxy, hne⟩
        by_contra hnot
        have heq : p x i = p y i :=
          (determines_iff p i _).mp (determines_inputWindow p i) x y
            fun m hm => hxy m (fun hm' => hnot (hm' ▸ hm))
        exact hne (congrFun heq k)
    have hconst_proj : ∀ b : Bool, (fun i => if i ∈ S then b else false) ∈ g '' L := by
      intro b
      refine ⟨f (fun _ => b), Set.mem_range_self _, ?_⟩
      funext i
      have hek : (e k).1 = S := by simp [k]
      simp [g, f, restrictFace, hek]
    rcases (K.isRelLowerSet_faces hSK).1 with ⟨i₀, hi₀⟩
    rw [generates_iff] at hg_gen
    rcases hg_gen with ⟨B, J, _, _, q, hq, hKq⟩
    rw [generatesFun_iff] at hq
    have hconst_S : ∀ i ∈ S, ∀ x : J → B, q x i = q x i₀ := by
      intro i hi x
      have hx : q x ∈ g '' L := hq ▸ Set.mem_range_self x
      rcases hx with ⟨y, ⟨h, rfl⟩, hyq⟩
      rw [← hyq]
      have hek : (e k).1 = S := by simp [k]
      simp [g, f, restrictFace, hek, hi, hi₀]
    have hwin_eq : ∀ i ∈ S, inputWindow q i = inputWindow q i₀ := by
      intro i hi
      ext j
      simp only [mem_inputWindow_iff_exists_diff, hconst_S i hi]
    have hwin_ne : (inputWindow q i₀).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      rw [inputWindow_eq_empty_iff] at hem
      have ht : (fun i => if i ∈ S then true else false) ∈ Set.range q :=
        hq.symm ▸ hconst_proj true
      have hf' : (fun i => if i ∈ S then false else false) ∈ Set.range q :=
        hq.symm ▸ hconst_proj false
      rcases ht with ⟨xt, hxt⟩
      rcases hf' with ⟨xf, hxf⟩
      have heq := hem xt xf
      rw [hxt, hxf] at heq
      dsimp only at heq
      simp only [hi₀, ↓reduceIte] at heq
      exact Bool.noConfusion heq
    apply hKq
    change S ∈ commComplex q
    rw [mem_commComplex_iff]
    refine ⟨⟨i₀, hi₀⟩, ?_⟩
    rcases hwin_ne with ⟨j, hj⟩
    refine ⟨j, (mem_jointInputWindow_iff q S j).mpr fun i hi => ?_⟩
    rwa [hwin_eq i hi]
  · intro hle
    refine Generates.of_finite f ?_ ?_
    · rw [generatesFun_iff]
    · intro _ S hS
      apply hle
      change S ∈ K
      rcases (mem_commComplex_iff f S).mp hS with ⟨hSne, k, hk⟩
      have hsub : S ⊆ (e k).1 := by
        intro i hi
        rcases (mem_inputWindow_iff_exists_diff f i k).mp
          ((mem_jointInputWindow_iff f S k).mp hk i hi) with ⟨x, y, hxy, hne⟩
        by_contra hiEk
        apply hne
        funext m
        by_cases hmk : m = k
        · subst hmk
          simp [f, restrictFace, hiEk]
        · simp [f, restrictFace, hxy m hmk]
      exact (K.isRelLowerSet_faces (e k).2).2 hsub hSne

end SymmetriesAndRealization

end Papers.arxiv_2511_21226
end
