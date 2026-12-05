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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2511_21226.ConsecutiveTrees
public import Papers.arxiv_2511_21226.Defs
public import Papers.arxiv_2511_21226.SimpleLanguages
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Identical Consecutive Letters: Paths Must Connect Consecutive Positions

Formalization of Section 4.2.5 of `arXiv:2511.21226v1`: valid partial sequences, `v`-good
complexes, the Helly-type triple-intersection lemma, branch pruning for non-consecutive
components, leaf transfer along degree-`1` vertices, and the theorem that any path generating
`Eq_n(A)` over an alphabet of size at least `7` must contain an edge between two consecutive
positions.

## Main declarations

- `Papers.arxiv_2511_21226.ValidSubseq`, `Papers.arxiv_2511_21226.validSubseq_iff`,
  `Papers.arxiv_2511_21226.validSubseq_univ_iff`: valid `V`-sequences.
- `Papers.arxiv_2511_21226.IsVGood`, `Papers.arxiv_2511_21226.isVGood_iff`,
  `Papers.arxiv_2511_21226.IsVGood.of_finite`,
  `Papers.arxiv_2511_21226.isVGood_iff_exists_fun`,
  `Papers.arxiv_2511_21226.restrictComplex_graphComplex`,
  `Papers.arxiv_2511_21226.isVGood_of_generates_eqLang`: `v`-good complexes.
- `Papers.arxiv_2511_21226.exists_consec_mem_of_isVGood`: a `v`-good complex over `V` must
  contain a position consecutive with `v`.
- `Papers.arxiv_2511_21226.exists_mem_iInter_of_triple`: Helly-type intersection lemma for
  families of sets of cardinality at most `2`.
- `Papers.arxiv_2511_21226.componentVerts`,
  `Papers.arxiv_2511_21226.eraseComponentVerts`,
  `Papers.arxiv_2511_21226.eraseComponentGraph`,
  `Papers.arxiv_2511_21226.isVGood_erase_component`: branch-pruning lemma.
- `Papers.arxiv_2511_21226.isVGood_adj_of_degree_one`: leaf transfer lemma.
- `Papers.arxiv_2511_21226.pathTailVerts`, `Papers.arxiv_2511_21226.pathTailGraph`,
  `Papers.arxiv_2511_21226.path_isVGood_tail`,
  `Papers.arxiv_2511_21226.path_generates_eqLang_exists_consec_edge`: tail induction and main
  theorem for paths generating `Eq_n(A)`.

## Source correspondence

- `consecutive.tex:194-208`: `ValidSubseq`, `IsVGood`, `isVGood_of_generates_eqLang`,
  `exists_consec_mem_of_isVGood`.
- `consecutive.tex:220-225`: `exists_mem_iInter_of_triple`.
- `consecutive.tex:210-245`: `componentVerts`, `eraseComponentVerts`,
  `eraseComponentGraph`, `isVGood_erase_component`.
- `consecutive.tex:247-256`: `isVGood_adj_of_degree_one`.
- `consecutive.tex:182-184, 258-279`: `pathTailVerts`, `pathTailGraph`, `path_isVGood_tail`,
  `path_generates_eqLang_exists_consec_edge`.

## Formalization Notes

None (the tacit condition `2 ≤ n` is made explicit in the main path theorem, as `Eq_0(A)` and
`Eq_1(A)` are empty).
-/

public section

namespace Papers.arxiv_2511_21226

open Finset Set SimpleGraph

section ValidSubseqAndVGood

/-- A `V`-sequence `w : V → A` (for `V ⊆ Fin n`) is valid if some two consecutive positions in `V`
receive the same letter. -/
def ValidSubseq {n : ℕ} {A : Type*} (V : Set (Fin n)) (w : V → A) : Prop :=
  ∃ i j : V, i.1.1 + 1 = j.1.1 ∧ w i = w j

@[simp]
theorem validSubseq_iff {n : ℕ} {A : Type*} (V : Set (Fin n)) (w : V → A) :
    ValidSubseq V w ↔ ∃ i j : V, i.1.1 + 1 = j.1.1 ∧ w i = w j :=
  Iff.rfl

/-- A `Set.univ`-sequence is valid iff the corresponding word in `Fin n → A` belongs to
`eqLang n A`. -/
theorem validSubseq_univ_iff {n : ℕ} {A : Type*} (w : ↥(Set.univ : Set (Fin n)) → A) :
    ValidSubseq (Set.univ : Set (Fin n)) w ↔ (fun i => w ⟨i, Set.mem_univ i⟩) ∈ eqLang n A := by
  rw [validSubseq_iff, mem_eqLang_iff]
  constructor
  · rintro ⟨i, j, hij, hw⟩
    refine ⟨i.1, by omega, ?_⟩
    have hj : (⟨i.1.1 + 1, by omega⟩ : Fin n) = j.1 := Fin.ext hij
    simpa [hj] using hw
  · rintro ⟨i, hi, hw⟩
    exact ⟨⟨i, Set.mem_univ i⟩, ⟨⟨i.1 + 1, hi⟩, Set.mem_univ _⟩, rfl, hw⟩

/-- A complex `K` over `V ⊆ Fin n` is `v`-good for alphabet `A` if it generates a language `L`
consisting only of valid `V`-sequences such that every `(V \ {v})`-sequence extends to a word in
`L`. -/
def IsVGood {n : ℕ} (A : Type*) {V : Set (Fin n)}
    (K : PreAbstractSimplicialComplex V) (v : V) : Prop :=
  ∃ L : Set (V → A),
    (∀ w ∈ L, ValidSubseq V w) ∧
    (∀ y : {u : V // u ≠ v} → A, ∃ w ∈ L, ∀ u : {u : V // u ≠ v}, w u.1 = y u) ∧
    Generates K L

theorem isVGood_iff {n : ℕ} (A : Type*) {V : Set (Fin n)}
    (K : PreAbstractSimplicialComplex V) (v : V) :
    IsVGood A K v ↔
      ∃ L : Set (V → A),
        (∀ w ∈ L, ValidSubseq V w) ∧
        (∀ y : {u : V // u ≠ v} → A, ∃ w ∈ L, ∀ u : {u : V // u ≠ v}, w u.1 = y u) ∧
        Generates K L :=
  Iff.rfl

/-- Construct `IsVGood A K v` directly from a generating function over arbitrary-universe finite
input types `B` and `J`. -/
theorem IsVGood.of_finite {n : ℕ} {A B J : Type*} [Finite B] [Finite J] {V : Set (Fin n)}
    {K : PreAbstractSimplicialComplex V} {v : V} (f : (J → B) → (V → A))
    (hvalid : ∀ x, ValidSubseq V (f x))
    (hext : ∀ y : {u : V // u ≠ v} → A, ∃ x, ∀ u : {u : V // u ≠ v}, f x u.1 = y u)
    (hK : ∀ [Fintype J], commComplex f ≤ K) :
    IsVGood A K v := by
  refine ⟨Set.range f, ?_, ?_,
    Generates.of_finite f ((generatesFun_iff f _).mpr rfl) fun {instJ} => @hK instJ⟩
  · rintro _ ⟨x, rfl⟩
    exact hvalid x
  · intro y
    rcases hext y with ⟨x, hx⟩
    exact ⟨f x, ⟨x, rfl⟩, hx⟩

/-- Function-level characterization of `IsVGood`. -/
theorem isVGood_iff_exists_fun {n : ℕ} (A : Type*) {V : Set (Fin n)}
    (K : PreAbstractSimplicialComplex V) (v : V) :
    IsVGood A K v ↔
      ∃ (B J : Type) (_ : Fintype B) (_ : Fintype J) (f : (J → B) → (V → A)),
        (∀ x, ValidSubseq V (f x)) ∧
        (∀ y : {u : V // u ≠ v} → A, ∃ x, ∀ u : {u : V // u ≠ v}, f x u.1 = y u) ∧
        commComplex f ≤ K := by
  constructor
  · rintro ⟨L, hvalid, hext, hgen⟩
    rcases (generates_iff K L).mp hgen with ⟨B, J, hB, hJ, f, hf, hK⟩
    rw [generatesFun_iff] at hf
    refine ⟨B, J, hB, hJ, f, fun x => hvalid _ (hf ▸ Set.mem_range_self x), fun y => ?_, hK⟩
    rcases hext y with ⟨w, hwL, hwy⟩
    rcases (hf.symm ▸ hwL : w ∈ Set.range f) with ⟨x, rfl⟩
    exact ⟨x, hwy⟩
  · rintro ⟨B, J, hB, hJ, f, hvalid, hext, hK⟩
    exact IsVGood.of_finite f hvalid hext fun {instJ} => by
      obtain rfl := Subsingleton.elim instJ hJ
      exact hK

/-- Restricting the graph complex of `G` to a vertex subset `S` yields the graph complex of the
induced subgraph `G.induce S`. -/
theorem restrictComplex_graphComplex {I : Type*} (G : SimpleGraph I) (S : Set I) :
    restrictComplex (graphComplex G) S = graphComplex (G.induce S) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_restrictComplex_iff, mem_graphComplex_iff, mem_graphComplex_iff]
  simp only [Finset.map_nonempty, Finset.card_map, Finset.coe_map, Function.Embedding.coe_subtype]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro hcl a ha b hb hab
    exact hcl (Set.mem_image_of_mem Subtype.val ha) (Set.mem_image_of_mem Subtype.val hb)
      (Subtype.coe_ne_coe.mpr hab)
  · rintro hcl _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hcl ha hb (fun h => hab (congrArg Subtype.val h))

/-- If `K` generates `Eq_n(A)` (`2 ≤ n`), then its restriction to `Set.univ` is `v`-good for every
`v : Fin n`. -/
theorem isVGood_of_generates_eqLang {n : ℕ} {A : Type*} (hn : 2 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hgen : Generates K (eqLang n A)) (v : Fin n) :
    IsVGood A (restrictComplex K Set.univ) ⟨v, Set.mem_univ v⟩ := by
  classical
  rcases (generates_iff K (eqLang n A)).mp hgen with ⟨B, J, hB, hJ, f, hf, hK⟩
  rw [generatesFun_iff] at hf
  let U : Set (Fin n) := Set.univ
  let f' : (J → B) → (U → A) := fun x i => f x i.1
  have hwin : ∀ i : U, inputWindow f' i = inputWindow f i.1 := fun i => by
    ext j
    simp only [mem_inputWindow_iff_exists_diff, f']
  refine IsVGood.of_finite f' (fun x => ?_) (fun y => ?_) fun {instJ} => ?_
  · rw [validSubseq_univ_iff]
    exact hf ▸ Set.mem_range_self x
  · have hex : ∃ u : Fin n, u ≠ v ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) :=
      if h : v.1 + 1 < n then
        ⟨⟨v.1 + 1, h⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega, Or.inr rfl⟩
      else
        ⟨⟨v.1 - 1, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega,
          Or.inl (by dsimp; omega)⟩
    rcases hex with ⟨u, huv, hcon⟩
    let u' : {z : U // z ≠ ⟨v, Set.mem_univ v⟩} :=
      ⟨⟨u, Set.mem_univ u⟩, fun h => huv (congrArg Subtype.val h)⟩
    let w : Fin n → A := fun i =>
      if hi : i = v then y u' else y ⟨⟨i, Set.mem_univ i⟩, fun h => hi (congrArg Subtype.val h)⟩
    have hw : w ∈ eqLang n A := by
      rw [mem_eqLang_iff]
      rcases hcon with h1 | h2
      · refine ⟨u, by omega, ?_⟩
        have hv_eq : (⟨u.1 + 1, by omega⟩ : Fin n) = v := Fin.ext h1
        rw [hv_eq]
        simp [w, huv, u']
      · refine ⟨v, by omega, ?_⟩
        have hu_eq : (⟨v.1 + 1, by omega⟩ : Fin n) = u := Fin.ext h2
        rw [hu_eq]
        simp [w, huv, u']
    rcases (hf.symm ▸ hw : w ∈ Set.range f) with ⟨x, hx⟩
    refine ⟨x, fun z => ?_⟩
    have hzv : z.1.1 ≠ v := fun h => z.2 (Subtype.ext h)
    have hfx : f' x z.1 = w z.1.1 := congrFun hx z.1.1
    rw [hfx]
    simp [w, hzv]
  · obtain rfl := Subsingleton.elim instJ hJ
    intro σ hσ
    rcases (mem_commComplex_iff f' σ).mp hσ with ⟨hσne, j, hj⟩
    change σ ∈ restrictComplex K Set.univ
    rw [mem_restrictComplex_iff]
    refine hK ((mem_commComplex_iff f _).mpr ⟨hσne.map, j, ?_⟩)
    rw [mem_jointInputWindow_iff] at hj ⊢
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨i', hi', rfl⟩
    simpa [hwin i'] using hj i' hi'

/-- Transport `IsVGood` along a graph isomorphism that preserves underlying `Fin n` positions. -/
private theorem isVGood_of_iso_val {n : ℕ} {A : Type*} {V₁ V₂ : Set (Fin n)}
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (e : T₁ ≃g T₂) (he : ∀ u : V₁, (e u).1 = u.1)
    {v : V₁} (hgood : IsVGood A (graphComplex T₁) v) :
    IsVGood A (graphComplex T₂) (e v) := by
  classical
  rcases (isVGood_iff_exists_fun A (graphComplex T₁) v).mp hgood with
    ⟨B, J, hB, hJ, f, hvalid, hext, hK⟩
  let f' : (J → B) → (V₂ → A) := fun x u => f x (e.symm u)
  have hwin : ∀ u : V₂, inputWindow f' u = inputWindow f (e.symm u) := fun u => by
    ext j
    simp only [mem_inputWindow_iff_exists_diff, f']
  refine IsVGood.of_finite f' (fun x => ?_) (fun y => ?_) fun {instJ} => ?_
  · rcases hvalid x with ⟨i, j, hij, hfx⟩
    exact ⟨e i, e j, by rw [he i, he j]; exact hij, by simp [f', hfx]⟩
  · let y' : {u : V₁ // u ≠ v} → A := fun u => y ⟨e u.1, fun h => u.2 (e.injective h)⟩
    rcases hext y' with ⟨x, hx⟩
    refine ⟨x, fun u => ?_⟩
    have hne : e.symm u.1 ≠ v := fun h =>
      u.2 ((e.apply_symm_apply u.1).symm.trans (congrArg e h))
    simpa [f', y'] using hx ⟨e.symm u.1, hne⟩
  · obtain rfl := Subsingleton.elim instJ hJ
    intro σ hσ
    rcases (mem_commComplex_iff f' σ).mp hσ with ⟨hσne, j, hj⟩
    let σ₁ : Finset V₁ := σ.map e.symm.toEquiv.toEmbedding
    have hσ₁ : σ₁ ∈ graphComplex T₁ := by
      refine hK ((mem_commComplex_iff f σ₁).mpr ⟨hσne.map, j, ?_⟩)
      rw [mem_jointInputWindow_iff] at hj ⊢
      intro u hu
      rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
      simpa [hwin u'] using hj u' hu'
    rcases (mem_graphComplex_iff T₁ σ₁).mp hσ₁ with ⟨_, hcl, hcard⟩
    refine (mem_graphComplex_iff T₂ σ).mpr ⟨hσne, ?_, by simpa [σ₁] using hcard⟩
    intro a ha b hb hab
    have hadj := hcl (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
      (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b, hb, rfl⟩)) (e.symm.injective.ne hab)
    exact (e.symm.map_rel_iff).mp hadj

/-- If a complex `K` over `V ⊆ Fin n` is `v`-good for a nontrivial alphabet `A`, then `V` contains
a position consecutive with `v` (`v - 1` or `v + 1`). -/
theorem exists_consec_mem_of_isVGood {n : ℕ} {A : Type*} [Nontrivial A] {V : Set (Fin n)}
    {K : PreAbstractSimplicialComplex V} {v : V} (hgood : IsVGood A K v) :
    ∃ u : V, u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1 := by
  classical
  rcases exists_pair_ne A with ⟨a, b, hab⟩
  rcases hgood with ⟨L, hvalid, hext, _⟩
  let y : {u : V // u ≠ v} → A := fun u => if Even u.1.1.1 then a else b
  rcases hext y with ⟨w, hwL, hwy⟩
  rcases hvalid w hwL with ⟨i, j, hij, hwij⟩
  by_cases hiv : i = v
  · subst hiv
    exact ⟨j, Or.inr hij⟩
  · by_cases hjv : j = v
    · subst hjv
      exact ⟨i, Or.inl hij⟩
    · exfalso
      have hi : w i = if Even i.1.1 then a else b := hwy ⟨i, hiv⟩
      have hj : w j = if Even j.1.1 then a else b := hwy ⟨j, hjv⟩
      rw [hi, hj] at hwij
      by_cases he : Even i.1.1
      · have hne : ¬Even j.1.1 := by rw [← hij, Nat.even_add_one]; exact not_not.mpr he
        simp only [he, hne, ↓reduceIte] at hwij
        exact hab hwij
      · have hej : Even j.1.1 := by rw [← hij]; exact Nat.even_add_one.mpr he
        simp only [he, hej, ↓reduceIte] at hwij
        exact hab hwij.symm

end ValidSubseqAndVGood

section HellyAndBranchPruning

/-- Combinatorial Helly-type lemma: if `(S x)_{x ∈ X}` is a nonempty family of finite subsets of
`A` of cardinality at most `2` such that every triple has nonempty intersection, then the entire
family has a common element. -/
theorem exists_mem_iInter_of_triple {X A : Type*} [Nonempty X] [DecidableEq A] (S : X → Finset A)
    (hcard : ∀ x, (S x).card ≤ 2)
    (htriple : ∀ x₀ x₁ x₂ : X, (S x₀ ∩ S x₁ ∩ S x₂).Nonempty) :
    ∃ a : A, ∀ x : X, a ∈ S x := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hle := hcard x₀
  rcases (by omega : (S x₀).card = 0 ∨ (S x₀).card = 1 ∨ (S x₀).card = 2) with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    rcases htriple x₀ x₀ x₀ with ⟨a, ha⟩
    simp [h0] at ha
  · rcases Finset.card_eq_one.mp h1 with ⟨s₁, hs₁⟩
    rcases hno s₁ with ⟨x₁, hx₁⟩
    rcases htriple x₀ x₁ x₁ with ⟨a, ha⟩
    simp only [Finset.mem_inter, hs₁, Finset.mem_singleton] at ha
    exact hx₁ (ha.1.1 ▸ ha.1.2)
  · rcases Finset.card_eq_two.mp h2 with ⟨s₁, s₂, _, hs₁₂⟩
    rcases hno s₁ with ⟨x₁, hx₁⟩
    rcases hno s₂ with ⟨x₂, hx₂⟩
    rcases htriple x₀ x₁ x₂ with ⟨a, ha⟩
    simp only [Finset.mem_inter, hs₁₂, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha.1.1 with rfl | rfl
    · exact hx₁ ha.1.2
    · exact hx₂ ha.2

/-- The vertex set in `V` belonging to a connected component `C` of `T \ {v}`. -/
def componentVerts {V : Type*} (T : SimpleGraph V) (v : V)
    (C : (T.induce {u : V | u ≠ v}).ConnectedComponent) : Set V :=
  {u : V | ∃ h : u ≠ v, (T.induce {u : V | u ≠ v}).connectedComponentMk ⟨u, h⟩ = C}

@[simp]
theorem mem_componentVerts_iff {V : Type*} (T : SimpleGraph V) (v : V)
    (C : (T.induce {u : V | u ≠ v}).ConnectedComponent) (u : V) :
    u ∈ componentVerts T v C ↔
      ∃ h : u ≠ v, (T.induce {u : V | u ≠ v}).connectedComponentMk ⟨u, h⟩ = C :=
  Iff.rfl

/-- The subset of `Fin n` obtained from `V` by removing the vertices in component `C` of
`T \ {v}`. -/
def eraseComponentVerts {n : ℕ} {V : Set (Fin n)} (T : SimpleGraph V) (v : V)
    (C : (T.induce {u : V | u ≠ v}).ConnectedComponent) : Set (Fin n) :=
  {x : Fin n | ∃ hx : x ∈ V, ⟨x, hx⟩ ∉ componentVerts T v C}

@[simp]
theorem mem_eraseComponentVerts_iff {n : ℕ} {V : Set (Fin n)} (T : SimpleGraph V) (v : V)
    (C : (T.induce {u : V | u ≠ v}).ConnectedComponent) (x : Fin n) :
    x ∈ eraseComponentVerts T v C ↔ ∃ hx : x ∈ V, ⟨x, hx⟩ ∉ componentVerts T v C :=
  Iff.rfl

/-- The induced graph on `V \ V_i` obtained by deleting a connected component `C` of `T \ {v}`. -/
def eraseComponentGraph {n : ℕ} {V : Set (Fin n)} (T : SimpleGraph V) (v : V)
    (C : (T.induce {u : V | u ≠ v}).ConnectedComponent) :
    SimpleGraph (eraseComponentVerts T v C) :=
  T.comap fun y => ⟨y.1, ((mem_eraseComponentVerts_iff T v C y.1).mp y.2).1⟩

@[simp]
theorem eraseComponentGraph_adj {n : ℕ} {V : Set (Fin n)} (T : SimpleGraph V) (v : V)
    (C : (T.induce {u : V | u ≠ v}).ConnectedComponent)
    (a b : eraseComponentVerts T v C) :
    (eraseComponentGraph T v C).Adj a b ↔
      T.Adj ⟨a.1, ((mem_eraseComponentVerts_iff T v C a.1).mp a.2).1⟩
        ⟨b.1, ((mem_eraseComponentVerts_iff T v C b.1).mp b.2).1⟩ :=
  Iff.rfl

private theorem disjoint_inputWindow_of_not_adj_graphComplex {ι J A B : Type*} [Fintype J]
    {G : SimpleGraph ι} {f : (J → B) → (ι → A)} (hK : commComplex f ≤ graphComplex G)
    {u v : ι} (huv : u ≠ v) (hnadj : ¬G.Adj u v) :
    Disjoint (inputWindow f u) (inputWindow f v) := by
  classical
  rw [Finset.disjoint_left]
  intro j hju hjv
  have hface : ({u, v} : Finset ι) ∈ graphComplex G :=
    hK ((mem_commComplex_iff f _).mpr ⟨Finset.insert_nonempty u {v}, j,
      (mem_jointInputWindow_iff f _ j).mpr fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption⟩)
  exact hnadj (((mem_graphComplex_iff G _).mp hface).2.1 (Finset.mem_insert_self u {v})
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv)

/-- Greedy `7`-coloring step: given three `W`-sequences with no consecutive equalities inside `W`,
and a set `V_i` disjoint from `W`, there exists an assignment on `V_i` that avoids all consecutive
equalities within `V_i` and between `V_i` and `W` for all three sequences simultaneously. -/
private theorem exists_invalid_extension_of_three {n : ℕ} {A : Type*} [Fintype A]
    (hA : 7 ≤ Fintype.card A) {V : Set (Fin n)} {V_i W : Set V} (hdisj : Disjoint V_i W)
    (w : Fin 3 → V → A) :
    ∃ u : Fin n → A,
      (∀ p q : V, p ∈ V_i → q ∈ V_i → p.1.1 + 1 = q.1.1 → u p.1 ≠ u q.1) ∧
      (∀ p q : V, p ∈ V_i → q ∈ W → (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) →
        ∀ k : Fin 3, u p.1 ≠ w k q) := by
  classical
  have hAne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a₀⟩ := hAne
  have hrec : ∀ m : ℕ, ∃ u : Fin n → A,
      (∀ p q : V, p.1.1 < m → q.1.1 < m → p ∈ V_i → q ∈ V_i → p.1.1 + 1 = q.1.1 →
        u p.1 ≠ u q.1) ∧
      (∀ p q : V, p.1.1 < m → p ∈ V_i → q ∈ W → (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) →
        ∀ k : Fin 3, u p.1 ≠ w k q) := by
    intro m
    induction m with
    | zero =>
      exact ⟨fun _ => a₀, fun p _ hp => by omega, fun p _ hp => by omega⟩
    | succ m ih =>
      rcases ih with ⟨u, hVi, hVW⟩
      by_cases hr : ∃ hm : m < n, ∃ hmV : (⟨m, hm⟩ : Fin n) ∈ V, ⟨⟨m, hm⟩, hmV⟩ ∈ V_i
      · rcases hr with ⟨hm, hmV, hrVi⟩
        let r : V := ⟨⟨m, hm⟩, hmV⟩
        let prevVi : Finset A :=
          if h : ∃ p : V, p.1.1 + 1 = m ∧ p ∈ V_i then {u (Classical.choose h).1} else ∅
        let prevW : Finset A :=
          if h : ∃ p : V, p.1.1 + 1 = m ∧ p ∈ W then
            (Finset.univ : Finset (Fin 3)).image (fun k => w k (Classical.choose h))
          else ∅
        let nextW : Finset A :=
          if h : ∃ q : V, m + 1 = q.1.1 ∧ q ∈ W then
            (Finset.univ : Finset (Fin 3)).image (fun k => w k (Classical.choose h))
          else ∅
        have hprev_card : (prevVi ∪ prevW).card ≤ 3 := by
          by_cases h1 : ∃ p : V, p.1.1 + 1 = m ∧ p ∈ V_i
          · have h2 : ¬∃ p : V, p.1.1 + 1 = m ∧ p ∈ W := by
              rintro ⟨p₂, hp₂, hp₂W⟩
              rcases h1 with ⟨p₁, hp₁, hp₁V⟩
              have heq : p₁ = p₂ := Subtype.ext (Fin.ext (by omega))
              exact hdisj.le_bot ⟨hp₁V, heq ▸ hp₂W⟩
            simp only [prevVi, prevW, h1, h2, ↓reduceDIte, Finset.union_empty,
              Finset.card_singleton]
            omega
          · simp only [prevVi, h1, ↓reduceDIte, Finset.empty_union]
            by_cases h2 : ∃ p : V, p.1.1 + 1 = m ∧ p ∈ W
            · simp only [prevW, h2, ↓reduceDIte]
              exact Finset.card_image_le.trans (by simp)
            · simp [prevW, h2]
        have hnext_card : nextW.card ≤ 3 := by
          by_cases h3 : ∃ q : V, m + 1 = q.1.1 ∧ q ∈ W
          · simp only [nextW, h3, ↓reduceDIte]
            exact Finset.card_image_le.trans (by simp)
          · simp [nextW, h3]
        let forbid : Finset A := (prevVi ∪ prevW) ∪ nextW
        have hforbid : forbid.card < Fintype.card A := by
          dsimp only [forbid]
          have := (Finset.card_union_le (prevVi ∪ prevW) nextW).trans
            (Nat.add_le_add hprev_card hnext_card)
          omega
        have hex_a : ∃ a : A, a ∉ forbid := by
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ : Finset A) ⊆ forbid := fun a _ => hall a
          have := Finset.card_le_card hsub
          simp only [Finset.card_univ] at this
          omega
        rcases hex_a with ⟨a, ha⟩
        have haPrevVi : a ∉ prevVi := fun h =>
          ha (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have haPrevW : a ∉ prevW := fun h =>
          ha (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have haNextW : a ∉ nextW := fun h => ha (Finset.mem_union_right _ h)
        refine ⟨Function.update u ⟨m, hm⟩ a, ?_, ?_⟩
        · intro p q hp hq hpVi hqVi hpq
          have hp_lt : p.1.1 < m := by omega
          have hp_ne : p.1 ≠ ⟨m, hm⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_of_ne hp_ne]
          by_cases hqm : q.1.1 < m
          · have hq_ne : q.1 ≠ ⟨m, hm⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hq_ne]
            exact hVi p q hp_lt hqm hpVi hqVi hpq
          · have hq_val : q.1.1 = m := by omega
            have hq_eq : q.1 = ⟨m, hm⟩ := Fin.ext hq_val
            rw [hq_eq, Function.update_self]
            intro heq
            apply haPrevVi
            have hexp : ∃ p' : V, p'.1.1 + 1 = m ∧ p' ∈ V_i := ⟨p, by omega, hpVi⟩
            simp only [prevVi, hexp, ↓reduceDIte, Finset.mem_singleton]
            have hpeq : Classical.choose hexp = p :=
              Subtype.ext (Fin.ext (by have := (Classical.choose_spec hexp).1; omega))
            rw [hpeq, heq]
        · intro p q hp hpVi hqW hcon k
          by_cases hpm : p.1.1 < m
          · have hp_ne : p.1 ≠ ⟨m, hm⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hp_ne]
            exact hVW p q hpm hpVi hqW hcon k
          · have hp_val : p.1.1 = m := by omega
            have hp_eq : p.1 = ⟨m, hm⟩ := Fin.ext hp_val
            rw [hp_eq, Function.update_self]
            intro heq
            rcases hcon with h1 | h2
            · apply haNextW
              have hexq : ∃ q' : V, m + 1 = q'.1.1 ∧ q' ∈ W := ⟨q, by omega, hqW⟩
              simp only [nextW, hexq, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
              have hqeq : Classical.choose hexq = q :=
                Subtype.ext (Fin.ext (by have := (Classical.choose_spec hexq).1; omega))
              exact ⟨k, by rw [hqeq, heq]⟩
            · apply haPrevW
              have hexq : ∃ q' : V, q'.1.1 + 1 = m ∧ q' ∈ W := ⟨q, by omega, hqW⟩
              simp only [prevW, hexq, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
              have hqeq : Classical.choose hexq = q :=
                Subtype.ext (Fin.ext (by have := (Classical.choose_spec hexq).1; omega))
              exact ⟨k, by rw [hqeq, heq]⟩
      · refine ⟨u, ?_, ?_⟩
        · intro p q hp hq hpVi hqVi hpq
          have hpm : p.1.1 < m := by omega
          have hqm : q.1.1 < m := by
            by_contra hge
            have hq_val : q.1.1 = m := by omega
            have hm_lt : m < n := hq_val ▸ q.1.isLt
            have hq_eq : q.1 = ⟨m, hm_lt⟩ := Fin.ext hq_val
            have hmV : (⟨m, hm_lt⟩ : Fin n) ∈ V := hq_eq ▸ q.2
            have hq_sub : q = ⟨⟨m, hm_lt⟩, hmV⟩ := Subtype.ext hq_eq
            exact hr ⟨hm_lt, hmV, hq_sub ▸ hqVi⟩
          exact hVi p q hpm hqm hpVi hqVi hpq
        · intro p q hp hpVi hqW hcon k
          have hpm : p.1.1 < m := by
            by_contra hge
            have hp_val : p.1.1 = m := by omega
            have hm_lt : m < n := hp_val ▸ p.1.isLt
            have hp_eq : p.1 = ⟨m, hm_lt⟩ := Fin.ext hp_val
            have hmV : (⟨m, hm_lt⟩ : Fin n) ∈ V := hp_eq ▸ p.2
            have hp_sub : p = ⟨⟨m, hm_lt⟩, hmV⟩ := Subtype.ext hp_eq
            exact hr ⟨hm_lt, hmV, hp_sub ▸ hpVi⟩
          exact hVW p q hpm hpVi hqW hcon k
  rcases hrec n with ⟨u, hVi, hVW⟩
  exact ⟨u, fun p q => hVi p q p.1.isLt q.1.isLt, fun p q => hVW p q p.1.isLt⟩

/-- Branch-pruning lemma: if `|A| ≥ 7`, `T` is `v`-good over `V`, and a connected component `C`
of `T \ {v}` contains neither `v - 1` nor `v + 1`, then deleting `C` yields a `v`-good graph
`T \ V_i` over `V \ V_i`. -/
theorem isVGood_erase_component {n : ℕ} {A : Type*} [Fintype A] (hA : 7 ≤ Fintype.card A)
    {V : Set (Fin n)} {T : SimpleGraph V} {v : V}
    (C : (T.induce {u : V | u ≠ v}).ConnectedComponent)
    (hgood : IsVGood A (graphComplex T) v)
    (hnonconsec : ∀ u ∈ componentVerts T v C, u.1.1 + 1 ≠ v.1.1 ∧ v.1.1 + 1 ≠ u.1.1) :
    IsVGood A (graphComplex (eraseComponentGraph T v C))
      ⟨v.1, (mem_eraseComponentVerts_iff T v C v.1).mpr ⟨v.2, fun h =>
        let ⟨hne, _⟩ := (mem_componentVerts_iff T v C v).mp h; hne rfl⟩⟩ := by
  classical
  have hAne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a₀⟩ := hAne
  rcases (isVGood_iff_exists_fun A (graphComplex T) v).mp hgood with
    ⟨B, J, hB, hJ, f, hvalid, hext, hK⟩
  let V_i : Set V := componentVerts T v C
  let W : Set V := {u : V | u ≠ v ∧ u ∉ V_i}
  let V' : Set (Fin n) := eraseComponentVerts T v C
  let emb : V' → V := fun y => ⟨y.1, ((mem_eraseComponentVerts_iff T v C y.1).mp y.2).1⟩
  let v' : V' := ⟨v.1, (mem_eraseComponentVerts_iff T v C v.1).mpr ⟨v.2, fun h =>
    let ⟨hne, _⟩ := (mem_componentVerts_iff T v C v).mp h; hne rfl⟩⟩
  have hv'_emb : emb v' = v := Subtype.ext rfl
  have hemb_not_Vi : ∀ y : V', emb y ∉ V_i := fun y =>
    ((mem_eraseComponentVerts_iff T v C y.1).mp y.2).2
  have hdisj_VW : Disjoint V_i W := Set.disjoint_left.mpr fun _ hx hW => hW.2 hx
  have hno_edge : ∀ u ∈ W, ∀ x ∈ V_i, ¬T.Adj u x := by
    intro u hu x hx hadj
    rcases (mem_componentVerts_iff T v C x).mp hx with ⟨hxv, hxC⟩
    have hcomp : (T.induce {z : V | z ≠ v}).connectedComponentMk ⟨u, hu.1⟩ =
        (T.induce {z : V | z ≠ v}).connectedComponentMk ⟨x, hxv⟩ :=
      SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj)
    exact hu.2 ((mem_componentVerts_iff T v C u).mpr ⟨hu.1, hcomp.trans hxC⟩)
  let D_W : Finset J := Finset.univ.filter fun j => ∃ u : V, u ∈ W ∧ j ∈ inputWindow f u
  let D_i : Finset J := Finset.univ.filter fun j => ∃ x : V, x ∈ V_i ∧ j ∈ inputWindow f x
  let E : Finset J := inputWindow f v \ D_i
  have hdisj_D : Disjoint D_W D_i := by
    rw [Finset.disjoint_left]
    intro j hjW hjVi
    rcases (Finset.mem_filter.mp hjW).2 with ⟨u, huW, hju⟩
    rcases (Finset.mem_filter.mp hjVi).2 with ⟨x, hxVi, hjx⟩
    have hux : u ≠ x := fun h => hdisj_VW.le_bot ⟨h ▸ hxVi, huW⟩
    exact Finset.disjoint_left.mp
      (disjoint_inputWindow_of_not_adj_graphComplex hK hux (hno_edge u huW x hxVi)) hju hjx
  have hsub_W : ∀ u ∈ W, inputWindow f u ⊆ D_W := fun u hu j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, u, hu, hj⟩
  have hsub_Vi : ∀ x ∈ V_i, inputWindow f x ⊆ D_i := fun x hx j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, x, hx, hj⟩
  rcases hext (fun _ => a₀) with ⟨x₀, _⟩
  -- Key claim: for every partial input `α : E → B`, there is `a : A` making all extensions valid.
  have hclaim : ∀ α : E → B, ∃ a : A, ∀ β : J → B, (∀ j : E, β j.1 = α j) →
      ValidSubseq V' (fun y => if emb y = v then a else f β (emb y)) := by
    intro α
    let X : Set (J → B) := {β : J → B |
      (∀ j : E, β j.1 = α j) ∧
      ∀ p q : V, p ∈ W → q ∈ W → p.1.1 + 1 = q.1.1 → f β p ≠ f β q}
    by_cases hX : X.Nonempty
    · have : Nonempty X := hX.to_subtype
      let Nv : Finset V := Finset.univ.filter fun u : V =>
        u ∈ W ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1)
      have hNv_card : Nv.card ≤ 2 := by
        have hsub : Nv.image (fun u : V => u.1.1) ⊆ {v.1.1 - 1, v.1.1 + 1} := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
          rcases (Finset.mem_filter.mp hu).2.2 with h1 | h2 <;>
            simp only [Finset.mem_insert, Finset.mem_singleton]
          · left; omega
          · right; omega
        have hinj : Function.Injective (fun u : V => u.1.1) := fun a b h =>
          Subtype.ext (Fin.ext h)
        calc Nv.card = (Nv.image (fun u : V => u.1.1)).card := (Finset.card_image_of_injective _
              hinj).symm
          _ ≤ ({v.1.1 - 1, v.1.1 + 1} : Finset ℕ).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      let S : X → Finset A := fun β => Nv.image (fun u => f β.1 u)
      have hS_card : ∀ β : X, (S β).card ≤ 2 := fun β => Finset.card_image_le.trans hNv_card
      have hS_triple : ∀ β₀ β₁ β₂ : X, (S β₀ ∩ S β₁ ∩ S β₂).Nonempty := by
        intro β₀ β₁ β₂
        let βs : Fin 3 → X := ![β₀, β₁, β₂]
        rcases exists_invalid_extension_of_three hA hdisj_VW (fun k u => f (βs k).1 u) with
          ⟨u, huVi, huVW⟩
        let y : {z : V // z ≠ v} → A := fun z =>
          if z.1 ∈ V_i then u z.1.1 else a₀
        rcases hext y with ⟨γ, hγ⟩
        let γα : J → B := fun j => if hj : j ∈ E then α ⟨j, hj⟩ else γ j
        let a : A := f γα v
        refine ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩⟩
        all_goals
          have hmemS : ∀ k : Fin 3, a ∈ S (βs k) := fun k => by
            let δ : J → B := fun j => if j ∈ D_i then γ j else (βs k).1 j
            have hδ_Vi : ∀ x ∈ V_i, f δ x = u x.1 := fun x hx => by
              have hdet := (determines_iff f x _).mp (determines_inputWindow f x) δ γ fun j hj => by
                simp [δ, hsub_Vi x hx (Finset.mem_coe.mp hj)]
              have hxv : x ≠ v := ((mem_componentVerts_iff T v C x).mp hx).1
              have hγx := hγ ⟨x, hxv⟩
              simpa [y, hx] using hdet.trans hγx
            have hδ_W : ∀ z ∈ W, f δ z = f (βs k).1 z := fun z hz =>
              (determines_iff f z _).mp (determines_inputWindow f z) δ (βs k).1 fun j hj => by
                have hjD := hsub_W z hz (Finset.mem_coe.mp hj)
                have hnot : j ∉ D_i := Finset.disjoint_left.mp hdisj_D hjD
                simp [δ, hnot]
            have hδ_v : f δ v = a :=
              (determines_iff f v _).mp (determines_inputWindow f v) δ γα fun j hj => by
                have hjv : j ∈ inputWindow f v := Finset.mem_coe.mp hj
                by_cases hjDi : j ∈ D_i
                · have hjE : j ∉ E := fun h => (Finset.mem_sdiff.mp h).2 hjDi
                  simp [δ, γα, hjDi, hjE]
                · have hjE : j ∈ E := Finset.mem_sdiff.mpr ⟨hjv, hjDi⟩
                  simp [δ, γα, hjDi, hjE, (βs k).2.1 ⟨j, hjE⟩]
            rcases hvalid δ with ⟨p, q, hpq, hfpq⟩
            have hnot_both : ¬(p ≠ v ∧ q ≠ v) := by
              rintro ⟨hpv, hqv⟩
              by_cases hpVi : p ∈ V_i <;> by_cases hqVi : q ∈ V_i
              · rw [hδ_Vi p hpVi, hδ_Vi q hqVi] at hfpq
                exact huVi p q hpVi hqVi hpq hfpq
              · have hqW : q ∈ W := ⟨hqv, hqVi⟩
                rw [hδ_Vi p hpVi, hδ_W q hqW] at hfpq
                exact huVW p q hpVi hqW (Or.inl hpq) k hfpq
              · have hpW : p ∈ W := ⟨hpv, hpVi⟩
                rw [hδ_W p hpW, hδ_Vi q hqVi] at hfpq
                exact huVW q p hqVi hpW (Or.inr hpq) k hfpq.symm
              · have hpW : p ∈ W := ⟨hpv, hpVi⟩
                have hqW : q ∈ W := ⟨hqv, hqVi⟩
                rw [hδ_W p hpW, hδ_W q hqW] at hfpq
                exact (βs k).2.2 p q hpW hqW hpq hfpq
            have hor : p = v ∨ q = v := by tauto
            rcases hor with hpv | hqv
            · subst hpv
              have hqv : q ≠ p := fun h => by subst h; omega
              have hqVi : q ∉ V_i := fun h => (hnonconsec q h).2 hpq
              have hqW : q ∈ W := ⟨hqv, hqVi⟩
              refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
                ⟨Finset.mem_univ q, hqW, Or.inr hpq⟩, ?_⟩
              rw [← hδ_W q hqW, ← hfpq, hδ_v]
            · subst hqv
              have hpv : p ≠ q := fun h => by subst h; omega
              have hpVi : p ∉ V_i := fun h => (hnonconsec p h).1 hpq
              have hpW : p ∈ W := ⟨hpv, hpVi⟩
              refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
                ⟨Finset.mem_univ p, hpW, Or.inl hpq⟩, ?_⟩
              rw [← hδ_W p hpW, hfpq, hδ_v]
        · exact hmemS 0
        · exact hmemS 1
        · exact hmemS 2
      rcases exists_mem_iInter_of_triple S hS_card hS_triple with ⟨a, ha⟩
      refine ⟨a, fun β hβα => ?_⟩
      by_cases hβX : β ∈ X
      · rcases Finset.mem_image.mp (ha ⟨β, hβX⟩) with ⟨u, huNv, hfu⟩
        rcases (Finset.mem_filter.mp huNv).2 with ⟨huW, hcon⟩
        let u' : V' := ⟨u.1, (mem_eraseComponentVerts_iff T v C u.1).mpr ⟨u.2, huW.2⟩⟩
        have hu'_emb : emb u' = u := Subtype.ext rfl
        rcases hcon with h1 | h2
        · refine ⟨u', v', h1, ?_⟩
          simp [hu'_emb, hv'_emb, huW.1, hfu]
        · refine ⟨v', u', h2, ?_⟩
          simp [hu'_emb, hv'_emb, huW.1, hfu]
      · have hexW : ∃ p q : V, p ∈ W ∧ q ∈ W ∧ p.1.1 + 1 = q.1.1 ∧ f β p = f β q := by
          by_contra hno
          push Not at hno
          exact hβX ⟨hβα, hno⟩
        rcases hexW with ⟨p, q, hpW, hqW, hpq, hfpq⟩
        let p' : V' := ⟨p.1, (mem_eraseComponentVerts_iff T v C p.1).mpr ⟨p.2, hpW.2⟩⟩
        let q' : V' := ⟨q.1, (mem_eraseComponentVerts_iff T v C q.1).mpr ⟨q.2, hqW.2⟩⟩
        refine ⟨p', q', hpq, ?_⟩
        have hp'_emb : emb p' = p := Subtype.ext rfl
        have hq'_emb : emb q' = q := Subtype.ext rfl
        simp [hp'_emb, hq'_emb, hpW.1, hqW.1, hfpq]
    · refine ⟨a₀, fun β hβα => ?_⟩
      have hexW : ∃ p q : V, p ∈ W ∧ q ∈ W ∧ p.1.1 + 1 = q.1.1 ∧ f β p = f β q := by
        by_contra hno
        push Not at hno
        exact hX ⟨β, hβα, hno⟩
      rcases hexW with ⟨p, q, hpW, hqW, hpq, hfpq⟩
      let p' : V' := ⟨p.1, (mem_eraseComponentVerts_iff T v C p.1).mpr ⟨p.2, hpW.2⟩⟩
      let q' : V' := ⟨q.1, (mem_eraseComponentVerts_iff T v C q.1).mpr ⟨q.2, hqW.2⟩⟩
      refine ⟨p', q', hpq, ?_⟩
      have hp'_emb : emb p' = p := Subtype.ext rfl
      have hq'_emb : emb q' = q := Subtype.ext rfl
      simp [hp'_emb, hq'_emb, hpW.1, hqW.1, hfpq]
  -- Assemble the new generating function on `J' := E ∪ D_W`.
  let aOf : (E → B) → A := fun α => Classical.choose (hclaim α)
  have haOf : ∀ (α : E → B) (β : J → B), (∀ j : E, β j.1 = α j) →
      ValidSubseq V' (fun y => if emb y = v then aOf α else f β (emb y)) :=
    fun α => Classical.choose_spec (hclaim α)
  let J' : Type := {j : J // j ∈ E ∪ D_W}
  let pad : (J' → B) → (J → B) := fun z j => if h : j ∈ E ∪ D_W then z ⟨j, h⟩ else x₀ j
  let f' : (J' → B) → (V' → A) := fun z y =>
    if emb y = v then aOf (fun j : E => z ⟨j.1, Finset.mem_union_left D_W j.2⟩)
    else f (pad z) (emb y)
  refine IsVGood.of_finite f' (fun z => ?_) (fun q => ?_) fun {instJ'} => ?_
  · exact haOf (fun j : E => z ⟨j.1, Finset.mem_union_left D_W j.2⟩) (pad z) fun j => by
      have hjU : j.1 ∈ E ∪ D_W := Finset.mem_union_left D_W j.2
      simp only [pad, hjU, ↓reduceDIte]
  · let qFull : {u : V // u ≠ v} → A := fun u =>
      if hu : u.1 ∈ V_i then a₀
      else q ⟨⟨u.1.1, (mem_eraseComponentVerts_iff T v C u.1.1).mpr ⟨u.1.2, hu⟩⟩,
        fun h => u.2 (Subtype.ext (congrArg (Subtype.val : V' → Fin n) h))⟩
    rcases hext qFull with ⟨x, hx⟩
    let z : J' → B := fun j => x j.1
    refine ⟨z, fun y => ?_⟩
    have hy_ne : emb y.1 ≠ v := fun h =>
      y.2 (Subtype.ext (congrArg (Subtype.val : V → Fin n) h))
    have hyW : emb y.1 ∈ W := ⟨hy_ne, hemb_not_Vi y.1⟩
    have hdet : f (pad z) (emb y.1) = f x (emb y.1) :=
      (determines_iff f (emb y.1) _).mp (determines_inputWindow f (emb y.1)) (pad z) x fun j hj =>
        by
          have hjU : j ∈ E ∪ D_W :=
            Finset.mem_union_right E (hsub_W (emb y.1) hyW (Finset.mem_coe.mp hj))
          simp only [pad, hjU, ↓reduceDIte, z]
    have hfx : f x (emb y.1) = qFull ⟨emb y.1, hy_ne⟩ := hx ⟨emb y.1, hy_ne⟩
    have hq_eq : qFull ⟨emb y.1, hy_ne⟩ = q y := by
      simp only [qFull, hemb_not_Vi y.1, ↓reduceDIte]
      congr 1
    simp only [f', hy_ne, ↓reduceIte]
    exact hdet.trans (hfx.trans hq_eq)
  · have hwin_sub : ∀ (y : V') (j : J'), j ∈ inputWindow f' y → j.1 ∈ inputWindow f (emb y) := by
      intro y j hj
      by_cases hyv : emb y = v
      · let S_E : Finset J' := Finset.univ.filter fun k : J' => k.1 ∈ E
        have hdet : Determines f' y (S_E : Set J') := by
          rw [determines_iff]
          intro z₁ z₂ hz
          simp only [f', hyv, ↓reduceIte]
          congr 1
          ext k
          exact hz ⟨k.1, Finset.mem_union_left D_W k.2⟩ (by simp [S_E, k.2])
        have hjE : j ∈ S_E := inputWindow_subset_of_determines hdet hj
        have : j.1 ∈ E := (Finset.mem_filter.mp hjE).2
        rw [hyv]
        exact (Finset.mem_sdiff.mp this).1
      · let S_y : Finset J' := Finset.univ.filter fun k : J' => k.1 ∈ inputWindow f (emb y)
        have hyW : emb y ∈ W := ⟨hyv, hemb_not_Vi y⟩
        have hdet : Determines f' y (S_y : Set J') := by
          rw [determines_iff]
          intro z₁ z₂ hz
          simp only [f', hyv, ↓reduceIte]
          refine (determines_iff f (emb y) _).mp (determines_inputWindow f (emb y))
            (pad z₁) (pad z₂) fun k hk => ?_
          have hk' : k ∈ inputWindow f (emb y) := Finset.mem_coe.mp hk
          have hkU : k ∈ E ∪ D_W := Finset.mem_union_right E (hsub_W (emb y) hyW hk')
          simp only [pad, hkU, ↓reduceDIte]
          exact hz ⟨k, hkU⟩ (by simp [S_y, hk'])
        exact (Finset.mem_filter.mp (inputWindow_subset_of_determines hdet hj)).2
    intro σ hσ
    rcases (mem_commComplex_iff f' σ).mp hσ with ⟨hσne, j, hj⟩
    let embF : V' ↪ V := ⟨emb, fun a b h => Subtype.ext (congrArg (Subtype.val : V → Fin n) h)⟩
    let σV : Finset V := σ.map embF
    have hσV : σV ∈ graphComplex T := by
      refine hK ((mem_commComplex_iff f σV).mpr ⟨hσne.map, j.1, ?_⟩)
      rw [mem_jointInputWindow_iff] at hj ⊢
      intro u hu
      rcases Finset.mem_map.mp hu with ⟨y, hy, rfl⟩
      exact hwin_sub y j (hj y hy)
    rcases (mem_graphComplex_iff T σV).mp hσV with ⟨_, hcl, hcard⟩
    refine (mem_graphComplex_iff (eraseComponentGraph T v C) σ).mpr
      ⟨hσne, ?_, by simpa [σV] using hcard⟩
    intro a ha b hb hab
    exact (eraseComponentGraph_adj T v C a b).mpr
      (hcl (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
        (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b, hb, rfl⟩))
        (embF.injective.ne hab))

end HellyAndBranchPruning

section LeafTransferAndPaths

/-- Leaf transfer lemma: if `v` has degree `1` in `T` with unique neighbor `u`, and `T` is
`v`-good for a nontrivial alphabet `A`, then `T` is also `u`-good. -/
theorem isVGood_adj_of_degree_one {n : ℕ} {A : Type*} [Nontrivial A] {V : Set (Fin n)}
    {T : SimpleGraph V} {v u : V} [Fintype (T.neighborSet v)]
    (hdeg : T.degree v = 1) (hadj : T.Adj v u)
    (hgood : IsVGood A (graphComplex T) v) :
    IsVGood A (graphComplex T) u := by
  classical
  rcases (isVGood_iff_exists_fun A (graphComplex T) v).mp hgood with
    ⟨B, J, hB, hJ, f, hvalid, hext, hK⟩
  have hunique : ∀ z : V, T.Adj v z → z = u := by
    intro z hzv
    have hcard : (T.neighborFinset v).card = 1 := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    rcases Finset.card_eq_one.mp hcard with ⟨w, hw⟩
    have hu_mem : u ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset T v u).mpr hadj
    have hz_mem : z ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset T v z).mpr hzv
    rw [hw, Finset.mem_singleton] at hu_mem hz_mem
    exact hz_mem.trans hu_mem.symm
  -- Step 1: `v` can take any letter `a : A`.
  have hval_v : ∀ a : A, ∃ x : J → B, f x v = a := by
    intro a
    rcases exists_ne a with ⟨b, hba⟩
    let y : {z : V // z ≠ v} → A := fun z =>
      if Even (z.1.1.1 + v.1.1) then b else a
    rcases hext y with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rcases hvalid x with ⟨p, q, hpq, hfpq⟩
    by_cases hpv : p = v
    · subst hpv
      have hqv : q ≠ p := fun h => by subst h; omega
      have hodd : ¬Even (q.1.1 + p.1.1) := by
        rw [← hpq, show p.1.1 + 1 + p.1.1 = (p.1.1 + p.1.1) + 1 by omega, Nat.even_add_one]
        exact not_not.mpr ⟨p.1.1, rfl⟩
      have hfq : f x q = a := by
        simpa [y, hodd] using hx ⟨q, hqv⟩
      exact hfpq.trans hfq
    · by_cases hqv : q = v
      · subst hqv
        have hodd : ¬Even (p.1.1 + q.1.1) := by
          rw [← hpq, show p.1.1 + (p.1.1 + 1) = (p.1.1 + p.1.1) + 1 by omega, Nat.even_add_one]
          exact not_not.mpr ⟨p.1.1, rfl⟩
        have hfp : f x p = a := by
          simpa [y, hodd] using hx ⟨p, hpv⟩
        exact hfpq.symm.trans hfp
      · exfalso
        have hfp : f x p = if Even (p.1.1 + v.1.1) then b else a := hx ⟨p, hpv⟩
        have hfq : f x q = if Even (q.1.1 + v.1.1) then b else a := hx ⟨q, hqv⟩
        rw [hfp, hfq] at hfpq
        have hpar : Even (q.1.1 + v.1.1) ↔ ¬Even (p.1.1 + v.1.1) := by
          rw [← hpq, show p.1.1 + 1 + v.1.1 = (p.1.1 + v.1.1) + 1 by omega, Nat.even_add_one]
        by_cases he : Even (p.1.1 + v.1.1)
        · have hne : ¬Even (q.1.1 + v.1.1) := hpar.not.mpr (not_not.mpr he)
          simp only [he, hne, ↓reduceIte] at hfpq
          exact hba hfpq
        · have heq : Even (q.1.1 + v.1.1) := hpar.mpr he
          simp only [he, heq, ↓reduceIte] at hfpq
          exact hba hfpq.symm
  -- Step 2: reuse `f` and splice on `inputWindow f v` to cover every `(V \ {u})`-sequence.
  refine IsVGood.of_finite f hvalid (fun w => ?_) fun {instJ} => ?_
  · let w' : {z : V // z ≠ v} → A := fun z =>
      if hzu : z.1 = u then w ⟨v, hadj.ne⟩ else w ⟨z.1, hzu⟩
    rcases hext w' with ⟨x, hx⟩
    rcases hval_v (w ⟨v, hadj.ne⟩) with ⟨xa, hxa⟩
    let x' : J → B := fun j => if j ∈ inputWindow f v then xa j else x j
    refine ⟨x', fun z => ?_⟩
    by_cases hzv : z.1 = v
    · have hdet : f x' v = f xa v :=
        (determines_iff f v _).mp (determines_inputWindow f v) x' xa fun j hj => by
          simp [x', Finset.mem_coe.mp hj]
      have hz_eq : z = ⟨v, hadj.ne⟩ := Subtype.ext hzv
      rw [hzv, hdet, hxa, hz_eq]
    · have hnadj : ¬T.Adj v z.1 := fun h => z.2 (hunique z.1 h)
      have hdisj := disjoint_inputWindow_of_not_adj_graphComplex hK (Ne.symm hzv) hnadj
      have hdet : f x' z.1 = f x z.1 :=
        (determines_iff f z.1 _).mp (determines_inputWindow f z.1) x' x fun j hj => by
          simp [x', Finset.disjoint_right.mp hdisj (Finset.mem_coe.mp hj)]
      have hfx := hx ⟨z.1, hzv⟩
      simpa [w', z.2] using hdet.trans hfx
  · obtain rfl := Subsingleton.elim instJ hJ
    exact hK

/-- Vertex set `{v_k, …, v_{n-1}}` of the `k`-th tail of a path isomorphism
`e : T ≃g pathGraph n`. -/
def pathTailVerts {n : ℕ} {T : SimpleGraph (Fin n)} (e : T ≃g pathGraph n) (k : ℕ) :
    Set (Fin n) :=
  {i : Fin n | k ≤ (e i).1}

@[simp]
theorem mem_pathTailVerts_iff {n : ℕ} {T : SimpleGraph (Fin n)} (e : T ≃g pathGraph n)
    (k : ℕ) (i : Fin n) :
    i ∈ pathTailVerts e k ↔ k ≤ (e i).1 :=
  Iff.rfl

/-- Induced subpath `T_k` on `pathTailVerts e k`. -/
def pathTailGraph {n : ℕ} {T : SimpleGraph (Fin n)} (e : T ≃g pathGraph n) (k : ℕ) :
    SimpleGraph (pathTailVerts e k) :=
  T.induce (pathTailVerts e k)

@[simp]
theorem pathTailGraph_adj {n : ℕ} {T : SimpleGraph (Fin n)} (e : T ≃g pathGraph n) (k : ℕ)
    (u v : pathTailVerts e k) :
    (pathTailGraph e k).Adj u v ↔ T.Adj u.1 v.1 :=
  Iff.rfl

/-- If a path `T ≃g pathGraph n` (`2 ≤ n`, `|A| ≥ 7`) generates `Eq_n(A)` without connecting any
two consecutive positions in `Fin n`, then every tail subpath `T_k` (`k < n`) is `v_k`-good. -/
theorem path_isVGood_tail {n : ℕ} {A : Type*} [Fintype A] (hn : 2 ≤ n)
    (hA : 7 ≤ Fintype.card A) {T : SimpleGraph (Fin n)} (e : T ≃g pathGraph n)
    (hgen : Generates (graphComplex T) (eqLang n A))
    (hno : ∀ i : Fin n, ∀ h : i.1 + 1 < n, ¬T.Adj i ⟨i.1 + 1, h⟩)
    (k : ℕ) (hk : k < n) :
    IsVGood A (graphComplex (pathTailGraph e k))
      ⟨e.symm ⟨k, hk⟩, (mem_pathTailVerts_iff e k _).mpr (by simp)⟩ := by
  classical
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  induction k with
  | zero =>
    have h0 := isVGood_of_generates_eqLang hn hgen (e.symm ⟨0, hk⟩)
    rw [restrictComplex_graphComplex] at h0
    let iso0 : T.induce Set.univ ≃g pathTailGraph e 0 :=
      { toFun := fun u => ⟨u.1, (mem_pathTailVerts_iff e 0 u.1).mpr (Nat.zero_le _)⟩
        invFun := fun u => ⟨u.1, Set.mem_univ u.1⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    exact isVGood_of_iso_val iso0 (fun _ => rfl) h0
  | succ k ih =>
    have hk_lt : k < n := by omega
    have hgood_k := ih hk_lt
    let vk : pathTailVerts e k := ⟨e.symm ⟨k, hk_lt⟩, (mem_pathTailVerts_iff e k _).mpr (by simp)⟩
    let vk1 : pathTailVerts e k :=
      ⟨e.symm ⟨k + 1, hk⟩, (mem_pathTailVerts_iff e k _).mpr (by simp)⟩
    have hadj_k : (pathTailGraph e k).Adj vk vk1 := by
      rw [pathTailGraph_adj, e.adj_iff_of_pathGraph]
      simp [vk, vk1]
    have huniq_k : ∀ z : pathTailVerts e k, (pathTailGraph e k).Adj vk z ↔ z = vk1 := by
      intro z
      rw [pathTailGraph_adj, e.adj_iff_of_pathGraph]
      have hzk : k ≤ (e z.1).1 := (mem_pathTailVerts_iff e k z.1).mp z.2
      simp only [vk, vk1, e.apply_symm_apply]
      constructor
      · intro h
        have hval : (e z.1).1 = k + 1 := by omega
        have heq : e z.1 = ⟨k + 1, hk⟩ := Fin.ext hval
        exact Subtype.ext (by rw [← e.symm_apply_apply z.1, heq])
      · rintro rfl
        simp
    have hdeg_k : (pathTailGraph e k).degree vk = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnf : (pathTailGraph e k).neighborFinset vk = {vk1} := by
        ext z
        rw [SimpleGraph.mem_neighborFinset, huniq_k, Finset.mem_singleton]
      rw [hnf, Finset.card_singleton]
    have hgood_k1 := isVGood_adj_of_degree_one hdeg_k hadj_k hgood_k
    let H := (pathTailGraph e k).induce {u : pathTailVerts e k | u ≠ vk1}
    have hvk_ne : vk ≠ vk1 := hadj_k.ne
    let C : H.ConnectedComponent := H.connectedComponentMk ⟨vk, hvk_ne⟩
    have hcomp_eq : ∀ u : pathTailVerts e k,
        u ∈ componentVerts (pathTailGraph e k) vk1 C ↔ u = vk := fun u => by
      constructor
      · intro hu
        rcases (mem_componentVerts_iff (pathTailGraph e k) vk1 C u).mp hu with ⟨hune, hC⟩
        rcases SimpleGraph.ConnectedComponent.eq.mp hC.symm with ⟨p⟩
        cases p with
        | nil => rfl
        | @cons _ w _ hadj_H _ =>
          have hw : w.1 = vk1 := (huniq_k w.1).mp hadj_H
          exact absurd hw w.2
      · rintro rfl
        exact (mem_componentVerts_iff (pathTailGraph e k) vk1 C vk).mpr ⟨hvk_ne, rfl⟩
    have hnonconsec : ∀ u ∈ componentVerts (pathTailGraph e k) vk1 C,
        u.1.1 + 1 ≠ vk1.1.1 ∧ vk1.1.1 + 1 ≠ u.1.1 := by
      intro u hu
      have huvk : u = vk := (hcomp_eq u).mp hu
      subst huvk
      have hTadj : T.Adj vk.1 vk1.1 := (pathTailGraph_adj e k vk vk1).mp hadj_k
      refine ⟨fun h1 => ?_, fun h2 => ?_⟩
      · have hlt : vk.1.1 + 1 < n := by omega
        have heq : (⟨vk.1.1 + 1, hlt⟩ : Fin n) = vk1.1 := Fin.ext h1
        exact hno vk.1 hlt (heq.symm ▸ hTadj)
      · have hlt : vk1.1.1 + 1 < n := by omega
        have heq : (⟨vk1.1.1 + 1, hlt⟩ : Fin n) = vk.1 := Fin.ext h2
        exact hno vk1.1 hlt (heq.symm ▸ hTadj.symm)
    have hpruned := isVGood_erase_component hA C hgood_k1 hnonconsec
    have hset_eq : eraseComponentVerts (pathTailGraph e k) vk1 C = pathTailVerts e (k + 1) := by
      ext x
      rw [mem_eraseComponentVerts_iff]
      constructor
      · rintro ⟨hx, hnot⟩
        rw [mem_pathTailVerts_iff]
        have hxk : k ≤ (e x).1 := (mem_pathTailVerts_iff e k x).mp hx
        have hxne : (e x).1 ≠ k := fun h => by
          apply hnot
          rw [hcomp_eq]
          have hx_eq : x = e.symm ⟨k, hk_lt⟩ := by
            rw [← e.symm_apply_apply x]
            exact congrArg e.symm (Fin.ext h)
          exact Subtype.ext hx_eq
        omega
      · intro hx1
        have hxk1 : k + 1 ≤ (e x).1 := (mem_pathTailVerts_iff e (k + 1) x).mp hx1
        have hx : x ∈ pathTailVerts e k := (mem_pathTailVerts_iff e k x).mpr (by omega)
        refine ⟨hx, fun h => ?_⟩
        have hxeq : (⟨x, hx⟩ : pathTailVerts e k) = vk := (hcomp_eq _).mp h
        have hval : x = e.symm ⟨k, hk_lt⟩ := congrArg Subtype.val hxeq
        have : (e x).1 = k := by simp [hval]
        omega
    let iso1 : eraseComponentGraph (pathTailGraph e k) vk1 C ≃g pathTailGraph e (k + 1) :=
      { toFun := fun u => ⟨u.1, hset_eq ▸ u.2⟩
        invFun := fun u => ⟨u.1, hset_eq.symm ▸ u.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl
        map_rel_iff' := by
          intro a b
          simp [eraseComponentGraph_adj, pathTailGraph_adj] }
    exact isVGood_of_iso_val iso1 (fun _ => rfl) hpruned

/-- Main theorem for paths: if `|A| ≥ 7` and a path on `Fin n` (`2 ≤ n`) generates `Eq_n(A)`,
then the path contains an edge between two consecutive positions `i` and `i + 1`. -/
theorem path_generates_eqLang_exists_consec_edge {n : ℕ} {A : Type*} [Fintype A]
    (hn : 2 ≤ n) (hA : 7 ≤ Fintype.card A) {T : SimpleGraph (Fin n)}
    (hpath : Nonempty (T ≃g pathGraph n))
    (hgen : Generates (graphComplex T) (eqLang n A)) :
    ∃ i : Fin n, ∃ h : i.1 + 1 < n, T.Adj i ⟨i.1 + 1, h⟩ := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases hpath with ⟨e⟩
  by_contra hno
  push Not at hno
  have hlast := path_isVGood_tail hn hA e hgen hno (n - 1) (by omega)
  rcases exists_consec_mem_of_isVGood hlast with ⟨u, hu⟩
  have hu_ge : n - 1 ≤ (e u.1).1 := (mem_pathTailVerts_iff e (n - 1) u.1).mp u.2
  have hu_lt : (e u.1).1 < n := (e u.1).isLt
  have hval : (e u.1).1 = n - 1 := by omega
  have heq : e u.1 = ⟨n - 1, by omega⟩ := Fin.ext hval
  have hu_eq : u.1 = e.symm ⟨n - 1, by omega⟩ := by
    rw [← e.symm_apply_apply u.1, heq]
  have hu_val : u.1.1 = (e.symm ⟨n - 1, by omega⟩).1 := congrArg Fin.val hu_eq
  dsimp only at hu
  rw [hu_val] at hu
  omega

end LeafTransferAndPaths

end Papers.arxiv_2511_21226
end
