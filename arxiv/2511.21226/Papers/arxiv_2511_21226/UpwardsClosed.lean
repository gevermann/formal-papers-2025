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

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2511_21226.Defs
public import Papers.arxiv_2511_21226.Irreducible
public import Papers.arxiv_2511_21226.Join
public import Papers.arxiv_2511_21226.SimpleLanguages
public import Papers.arxiv_2511_21226.Structural
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Upwards Closed, Downwards Closed, and Threshold Languages

Formalization of Sections 3.4 and 3.5 of `arXiv:2511.21226v1` under standard Lean axioms.

## Source correspondence

- `finite.tex:788-795`: `IsUpwardsClosed`, `IsDownwardsClosed`, `complLang`, `IsLConnected`.
- `finite.tex:797-801` ($k$-connected graphs example): `cardGeLang`, `isLConnected_cardGeLang_iff`,
  `isLConnected_cardGeLang_of_card_eq`.
- `finite.tex:803-807` (Remark on non-connected $L$-connected graphs): `exFin3Lang`, `exFin3Graph`,
  `exFin3_isLConnected_and_not_connected`.
- `finite.tex:810-817`: `thm_L_connected_counterexample`,
  `generates_upwards_iff`, `minimalGen_upwards_iff`, `generates_upwards_abstract_iff`,
  `minimalGen_upwards_abstract_iff`.
- `finite.tex:821-826`: `cor_downwards_counterexample`,
  `generates_downwards_iff`, `generates_downwards_abstract_iff`.
- `finite.tex:832-835`: `cor_at_least_zero_counterexample`,
  `generates_cardGeLang_iff`, `generates_cardGeLang_abstract_iff`,
  `generates_cardGeLang_of_card_eq`, `minimalGen_cardGeLang_one_iff`.
- `finite.tex:838-842`: `cardLeLang`, `generates_cardLeLang_iff`,
  `minimalGen_cardLeLang_one_iff`.
- `finite.tex:844-846`: `edgeChoiceFun`,
  `rmk_at_most1_counterexample_fin2`, `generates_cardLeLang_one_edgeChoiceFun`.
- `finite.tex:848-854` (Graph independent-set language $L_G$): `graphIndepLang`,
  `generates_graphIndepLang_iff`, `minimalGen_graphIndepLang_iff`.
- `finite.tex:888-921` (One or $n$ occurrences of $1$): `oneOrAllLang`, `zeroOneOrAllLang`,
  `minimalGen_oneOrAllLang_two_iff`, `minimalGen_oneOrAllLang_iff`,
  `minimalGen_zeroOneOrAllLang_iff`.

## Formalization Notes

- For `PreAbstractSimplicialComplex` (which need not contain all singleton vertices),
  `thm_L_connected`, `cor_downwards`, and `cor_at_least` at `k = 0` require the active-singleton
  condition (or working with `AbstractSimplicialComplex`); counterexamples and sharp repairs are
  proved below.
- In `rmk_at_most1`, the edge-choice procedure misses the all-zero word on `n = 2` vertices and
  generates `cardLeLang (Fin n) 1` precisely for `3 ≤ n`.
-/

public section

namespace Papers.arxiv_2511_21226

open Finset Set SimpleGraph

section Definitions

variable {I : Type*}

private theorem bool_le_iff_imp (a b : Bool) : a ≤ b ↔ (a = true → b = true) := by
  revert a b; decide

private theorem pi_bool_le_iff {x y : I → Bool} : x ≤ y ↔ ∀ i, x i = true → y i = true :=
  forall_congr' fun i => bool_le_iff_imp (x i) (y i)

private theorem exists_notMem_of_card_lt [Fintype I] {S : Finset I}
    (h : S.card < Fintype.card I) : ∃ i : I, i ∉ S := by
  by_contra hall; push Not at hall
  rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at h; exact lt_irrefl _ h

private theorem card_filter_true_add_false [Fintype I] (x : I → Bool) :
    (Finset.univ.filter fun i => x i = true).card +
      (Finset.univ.filter fun i => x i = false).card = Fintype.card I := by
  classical
  have hd : Disjoint (Finset.univ.filter fun i => x i = true)
      (Finset.univ.filter fun i => x i = false) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h2] at h1
  have hu : (Finset.univ.filter fun i => x i = true) ∪
      (Finset.univ.filter fun i => x i = false) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases x i <;> simp
  rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]

private theorem filter_not_true_eq_false [Fintype I] (x : I → Bool) :
    (Finset.univ.filter fun i : I => (!x i) = true) =
      (Finset.univ.filter fun i : I => x i = false) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; cases x i <;> decide

/-- A binary language `L ⊆ Bool^I` is upwards closed if changing `false` entries to `true`
preserves membership in `L`. -/
def IsUpwardsClosed (L : Set (I → Bool)) : Prop := ∀ x ∈ L, ∀ y : I → Bool, x ≤ y → y ∈ L

@[simp] theorem isUpwardsClosed_iff (L : Set (I → Bool)) :
    IsUpwardsClosed L ↔ ∀ x ∈ L, ∀ y : I → Bool, (∀ i, x i = true → y i = true) → y ∈ L := by
  simp only [IsUpwardsClosed, pi_bool_le_iff]

/-- A binary language `L ⊆ Bool^I` is downwards closed if changing `true` entries to `false`
preserves membership in `L`. -/
def IsDownwardsClosed (L : Set (I → Bool)) : Prop := ∀ x ∈ L, ∀ y : I → Bool, y ≤ x → y ∈ L

@[simp] theorem isDownwardsClosed_iff (L : Set (I → Bool)) :
    IsDownwardsClosed L ↔ ∀ x ∈ L, ∀ y : I → Bool, (∀ i, y i = true → x i = true) → y ∈ L := by
  simp only [IsDownwardsClosed, pi_bool_le_iff]

/-- Bitwise complement of a binary language `L ⊆ Bool^I`. -/
def complLang (L : Set (I → Bool)) : Set (I → Bool) := (fun x i => !(x i)) '' L

@[simp] theorem mem_complLang_iff (L : Set (I → Bool)) (x : I → Bool) :
    x ∈ complLang L ↔ (fun i => !(x i)) ∈ L :=
  ⟨by rintro ⟨y, hy, rfl⟩; simpa [Bool.not_not] using hy,
    fun hx => ⟨fun i => !(x i), hx, funext fun i => Bool.not_not (x i)⟩⟩

@[simp] theorem complLang_complLang (L : Set (I → Bool)) : complLang (complLang L) = L := by
  ext x; simp [Bool.not_not]

theorem isUpwardsClosed_complLang (L : Set (I → Bool)) :
    IsUpwardsClosed (complLang L) ↔ IsDownwardsClosed L := by
  rw [isUpwardsClosed_iff, isDownwardsClosed_iff]
  refine ⟨fun h x hx y hyx => ?_, fun h x hx y hxy => ?_⟩
  · simpa [Bool.not_not] using h (fun i => !(x i)) (by simp [hx]) (fun i => !(y i)) fun i hi => by
      cases hxi : x i <;> cases hyi : y i <;> simp_all
  · rw [mem_complLang_iff] at hx ⊢
    exact h _ hx _ fun i hi => by cases hxi : x i <;> cases hyi : y i <;> simp_all

theorem isDownwardsClosed_complLang (L : Set (I → Bool)) :
    IsDownwardsClosed (complLang L) ↔ IsUpwardsClosed L := by
  rw [← isUpwardsClosed_complLang, complLang_complLang]

private theorem generates_complLang_of (K : PreAbstractSimplicialComplex I)
    {L : Set (I → Bool)} (hgen : Generates K L) : Generates K (complLang L) := by
  rw [generates_iff] at hgen; rcases hgen with ⟨B, J, _, hJ, f, hf, hK⟩; rw [generatesFun_iff] at hf
  refine Generates.of_finite (fun x i => !(f x i)) ?_ ?_
  · rw [generatesFun_iff]; change Set.range ((fun y i => !(y i)) ∘ f) = complLang L
    rw [Set.range_comp, hf, complLang]
  · intro instJ S hS; obtain rfl := Subsingleton.elim instJ hJ; apply hK
    rcases (mem_commComplex_iff _ S).mp hS with ⟨hSne, j, hj⟩
    refine (mem_commComplex_iff f S).mpr
      ⟨hSne, j, (mem_jointInputWindow_iff f S j).mpr fun i hi => ?_⟩
    rcases (mem_inputWindow_iff_exists_diff _ i j).mp
      ((mem_jointInputWindow_iff _ S j).mp hj i hi) with ⟨x, y, hxy, hne⟩
    exact (mem_inputWindow_iff_exists_diff f i j).mpr
      ⟨x, y, hxy, fun h => hne (congrArg Bool.not h)⟩

theorem generates_complLang_iff (K : PreAbstractSimplicialComplex I) (L : Set (I → Bool)) :
    Generates K (complLang L) ↔ Generates K L :=
  ⟨fun h => by simpa [complLang_complLang] using generates_complLang_of K h,
    generates_complLang_of K⟩

/-- A graph `G` on `I` is `L`-connected if removing the `true`-support of every maximal word
outside `L` leaves a connected induced subgraph. -/
def IsLConnected (G : SimpleGraph I) (L : Set (I → Bool)) : Prop :=
  ∀ w : I → Bool, Maximal (· ∉ L) w → (G.induce {i : I | w i = false}).Connected

theorem isLConnected_iff (G : SimpleGraph I) (L : Set (I → Bool)) :
    IsLConnected G L ↔
      ∀ w : I → Bool, Maximal (· ∉ L) w → (G.induce {i : I | w i = false}).Connected := Iff.rfl

/-- Language of binary words on `I` with at least `k` occurrences of `true`. -/
def cardGeLang (I : Type*) [Fintype I] (k : ℕ) : Set (I → Bool) :=
  {x | k ≤ (Finset.univ.filter fun i => x i = true).card}

@[simp] theorem mem_cardGeLang_iff [Fintype I] (k : ℕ) (x : I → Bool) :
    x ∈ cardGeLang I k ↔ k ≤ (Finset.univ.filter fun i => x i = true).card := Iff.rfl

theorem isUpwardsClosed_cardGeLang [Fintype I] (k : ℕ) : IsUpwardsClosed (cardGeLang I k) := by
  rw [isUpwardsClosed_iff]
  exact fun x hx y hxy => le_trans hx (Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hxy i hi)

/-- Language of binary words on `I` with at most `k` occurrences of `true`. -/
def cardLeLang (I : Type*) [Fintype I] (k : ℕ) : Set (I → Bool) :=
  {x | (Finset.univ.filter fun i => x i = true).card ≤ k}

@[simp] theorem mem_cardLeLang_iff [Fintype I] (k : ℕ) (x : I → Bool) :
    x ∈ cardLeLang I k ↔ (Finset.univ.filter fun i => x i = true).card ≤ k := Iff.rfl

theorem isDownwardsClosed_cardLeLang [Fintype I] (k : ℕ) :
    IsDownwardsClosed (cardLeLang I k) := by
  rw [isDownwardsClosed_iff]
  exact fun x hx y hyx => le_trans (Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hyx i hi) hx

theorem complLang_cardLeLang [Fintype I] {k : ℕ} (hk : k ≤ Fintype.card I) :
    complLang (cardLeLang I k) = cardGeLang I (Fintype.card I - k) := by
  ext x; rw [mem_complLang_iff, mem_cardLeLang_iff, mem_cardGeLang_iff, filter_not_true_eq_false]
  have hsum := card_filter_true_add_false x; omega

/-- Language `L_G` of binary indicator functions of independent sets of a simple graph `G`. -/
def graphIndepLang (G : SimpleGraph I) : Set (I → Bool) :=
  {x | ∀ u v, G.Adj u v → ¬(x u = true ∧ x v = true)}

@[simp]
theorem mem_graphIndepLang_iff (G : SimpleGraph I) (x : I → Bool) :
    x ∈ graphIndepLang G ↔ ∀ u v, G.Adj u v → ¬(x u = true ∧ x v = true) := Iff.rfl

theorem isDownwardsClosed_graphIndepLang (G : SimpleGraph I) :
    IsDownwardsClosed (graphIndepLang G) := by
  rw [isDownwardsClosed_iff]
  exact fun x hx y hyx u v hadj ⟨hu, hv⟩ => hx u v hadj ⟨hyx u hu, hyx v hv⟩

end Definitions

section UpwardsClosedCharacterization

private theorem maximal_not_mem_cardGeLang_iff {I : Type*} [Fintype I] {k : ℕ}
    (hk : 1 ≤ k) (hcard : k ≤ Fintype.card I) (w : I → Bool) :
    Maximal (· ∉ cardGeLang I k) w ↔
      (Finset.univ.filter fun i => w i = true).card = k - 1 := by
  classical
  constructor
  · rintro ⟨hw, hmax⟩
    have hwlt : (Finset.univ.filter fun i => w i = true).card < k := by
      simpa [mem_cardGeLang_iff] using hw
    by_contra hne
    rcases exists_notMem_of_card_lt (by omega :
      (Finset.univ.filter fun i => w i = true).card < Fintype.card I) with ⟨i₀, hi₀⟩
    have hwi₀ : w i₀ = false := by cases h : w i₀ <;> simp_all
    let w' : I → Bool := Function.update w i₀ true
    have hfilter : (Finset.univ.filter fun i => w' i = true) =
        insert i₀ (Finset.univ.filter fun i => w i = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, w']
      by_cases hi : i = i₀ <;> simp [hi]
    have hw'not : w' ∉ cardGeLang I k := by
      rw [mem_cardGeLang_iff, not_le, hfilter, Finset.card_insert_of_notMem hi₀]; omega
    have hle : w ≤ w' := pi_bool_le_iff.mpr fun i hi => by
      by_cases h : i = i₀ <;> simp [w', h, hi]
    have := pi_bool_le_iff.mp (hmax hw'not hle) i₀ (by simp [w'])
    rw [hwi₀] at this; exact Bool.noConfusion this
  · intro hwc
    refine ⟨by change w ∉ cardGeLang I k; rw [mem_cardGeLang_iff]; omega, fun y hy hwy => ?_⟩
    have hylt : (Finset.univ.filter fun i => y i = true).card < k := by
      simpa [mem_cardGeLang_iff] using hy
    have hsub : (Finset.univ.filter fun i => w i = true) ⊆
        (Finset.univ.filter fun i => y i = true) := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact pi_bool_le_iff.mp hwy i hi
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact pi_bool_le_iff.mpr fun i hi => by
      have : i ∈ Finset.univ.filter fun i => w i = true := by rw [heq]; simp [hi]
      simpa using this

/-- For `k + 1 ≤ |I|`, a graph `G` on `I` is `cardGeLang I k`-connected iff `G` is `k`-vertex
connected. -/
theorem isLConnected_cardGeLang_iff {I : Type*} [Fintype I] {k : ℕ}
    (hcard : k + 1 ≤ Fintype.card I) (G : SimpleGraph I) :
    IsLConnected G (cardGeLang I k) ↔ G.IsVertexConnected k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    rw [Nat.cast_zero, SimpleGraph.isVertexConnected_zero, isLConnected_iff]
    exact ⟨fun _ => hne, fun _ w hw => absurd (by simp : w ∈ cardGeLang I 0) hw.1⟩
  · rw [SimpleGraph.isVertexConnected_iff, isLConnected_iff]
    have hcard_enat : (k : ENat) + 1 ≤ ENat.card I := by
      rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard
    constructor
    · intro hL
      refine ⟨hcard_enat, fun s hs u v => ?_⟩
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl _
      · have hs_fin : s.Finite := Set.toFinite s
        let S : Finset I := hs_fin.toFinset
        have hScard : S.card < k := by
          have h1 : (S.card : ENat) < k := by
            rw [← Set.Finite.encard_eq_coe_toFinset_card hs_fin]; exact hs
          exact_mod_cast h1
        let R : Finset I := Finset.univ \ (S ∪ {u.1, v.1})
        have hRcard : k - 1 - S.card ≤ R.card := by
          have h1 : (S ∪ {u.1, v.1}).card ≤ S.card + 2 :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
        rcases Finset.exists_subset_card_eq hRcard with ⟨T, hTR, hTcard⟩
        have hST : Disjoint S T := Finset.disjoint_left.mpr fun a haS haT =>
          (Finset.mem_sdiff.mp (hTR haT)).2 (Finset.mem_union_left _ haS)
        let S' : Finset I := S ∪ T
        have hS'card : S'.card = k - 1 := by rw [Finset.card_union_of_disjoint hST, hTcard]; omega
        let w : I → Bool := fun i => decide (i ∈ S')
        have hw_max : Maximal (· ∉ cardGeLang I k) w :=
          (maximal_not_mem_cardGeLang_iff hkpos (by omega) w).mpr
            (by have hf : (Finset.univ.filter fun i => w i = true) = S' := by ext i; simp [w]
                rw [hf, hS'card])
        have huS : u.1 ∉ S := fun h => u.2 (hs_fin.mem_toFinset.mp h)
        have hvS : v.1 ∉ S := fun h => v.2 (hs_fin.mem_toFinset.mp h)
        have huT : u.1 ∉ T := fun h =>
          (Finset.mem_sdiff.mp (hTR h)).2 (Finset.mem_union_right _ (by simp))
        have hvT : v.1 ∉ T := fun h =>
          (Finset.mem_sdiff.mp (hTR h)).2 (Finset.mem_union_right _ (by simp))
        have huS' : w u.1 = false := by simp [w, S', huS, huT]
        have hvS' : w v.1 = false := by simp [w, S', hvS, hvT]
        rcases hL w hw_max ⟨u.1, huS'⟩ ⟨v.1, hvS'⟩ with ⟨p⟩
        let emb : (G.induce {i : I | w i = false}) →g (G.induce sᶜ) :=
          { toFun := fun x => ⟨x.1, fun hxs => by
              have hxS : x.1 ∈ S := hs_fin.mem_toFinset.mpr hxs
              have hxw : w x.1 = true := by simp [w, S', hxS]
              exact Bool.noConfusion (hxw.symm.trans x.2)⟩
            map_rel' := fun hadj => hadj }
        exact ⟨p.map emb⟩
    · rintro ⟨_, hpre⟩ w hw
      have hwc := (maximal_not_mem_cardGeLang_iff hkpos (by omega) w).mp hw
      let s : Set I := {i : I | w i = true}
      have hs_encard : s.encard < k := by
        have h1 : s = ((Finset.univ.filter fun i => w i = true : Finset I) : Set I) := by
          ext i; simp [s]
        rw [h1, Set.encard_coe_eq_coe_finsetCard, hwc]; exact_mod_cast (by omega : k - 1 < k)
      have hsc_eq : sᶜ = {i : I | w i = false} := by ext i; simp [s]
      rcases exists_notMem_of_card_lt (by omega :
        (Finset.univ.filter fun i => w i = true).card < Fintype.card I) with ⟨i, hi⟩
      have hne : Nonempty {i : I | w i = false} := ⟨⟨i, by cases h : w i <;> simp_all⟩⟩
      have hpc : (G.induce {i : I | w i = false}).Preconnected := hsc_eq ▸ hpre hs_encard
      exact ⟨hpc⟩

/-- When `|I| = k`, every graph on `I` is `cardGeLang I k`-connected. -/
theorem isLConnected_cardGeLang_of_card_eq {I : Type*} [Fintype I] {k : ℕ}
    (hcard : Fintype.card I = k) (G : SimpleGraph I) :
    IsLConnected G (cardGeLang I k) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact fun w hw => absurd (by simp : w ∈ cardGeLang I 0) hw.1
  · intro w hw
    have hwc := (maximal_not_mem_cardGeLang_iff hkpos (by omega) w).mp hw
    have hsum := card_filter_true_add_false w
    rcases Finset.card_eq_one.mp (by omega : (Finset.univ.filter fun i => w i = false).card = 1)
      with ⟨i₀, hi₀⟩
    have hmem : w i₀ = false := by
      simpa using (hi₀.symm ▸ Finset.mem_singleton_self i₀ :
        i₀ ∈ Finset.univ.filter fun i => w i = false)
    have : Nonempty {i : I | w i = false} := ⟨⟨i₀, hmem⟩⟩
    have huniq : ∀ x : {i : I | w i = false}, x.1 = i₀ := fun x =>
      Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    exact ⟨fun a b => by rw [Subtype.ext ((huniq a).trans (huniq b).symm)]⟩

/-- Three-vertex upwards closed language of words taking `true` on `0` or `1`. -/
def exFin3Lang : Set (Fin 3 → Bool) := {x | x 0 = true ∨ x 1 = true}

/-- Three-vertex graph with a single edge between `0` and `1`. -/
def exFin3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact absurd h (by decide)⟩

/-- The three-vertex graph with edge `{0, 1}` is `exFin3Lang`-connected yet not connected. -/
theorem exFin3_isLConnected_and_not_connected :
    IsLConnected exFin3Graph exFin3Lang ∧ ¬exFin3Graph.Connected := by
  constructor
  · intro w hw
    have hw0 : w 0 = false := Bool.eq_false_iff.mpr fun h => hw.1 (Or.inl h)
    have hw1 : w 1 = false := Bool.eq_false_iff.mpr fun h => hw.1 (Or.inr h)
    have hw2 : w 2 = true := by
      by_contra h2; have hw2f : w 2 = false := by cases h : w 2 <;> simp_all
      let w' : Fin 3 → Bool := fun i => decide (i = 2)
      have hw'not : w' ∉ exFin3Lang := by rintro (h | h) <;> simp [w'] at h
      have hle : w ≤ w' := pi_bool_le_iff.mpr fun i hi => by fin_cases i <;> simp_all
      have h2t := pi_bool_le_iff.mp (hw.2 hw'not hle) 2 (by simp [w'])
      exact Bool.noConfusion (h2t.symm.trans hw2f)
    have : Nonempty {i : Fin 3 | w i = false} := ⟨⟨0, hw0⟩⟩
    refine ⟨fun ⟨a, ha2⟩ ⟨b, hb2⟩ => ?_⟩
    rcases (by fin_cases a <;> simp_all : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by fin_cases b <;> simp_all : b = 0 ∨ b = 1) with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, rfl⟩)
    · exact SimpleGraph.Reachable.refl _
  · intro hconn; rcases hconn 0 2 with ⟨p⟩
    have hstep : ∀ {u v : Fin 3} (q : exFin3Graph.Walk u v), u ≠ 2 → v ≠ 2 := by
      intro u v q; induction q with
      | nil => exact id
      | @cons a b _ hadj _ ih =>
        intro _; apply ih; rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    exact hstep p (by decide) rfl

private theorem singleton_mem_of_generates_ne {I A : Type*} {K : PreAbstractSimplicialComplex I}
    {L : Set (I → A)} (hgen : Generates K L) {v : I} {x y : I → A}
    (hx : x ∈ L) (hy : y ∈ L) (hne : x v ≠ y v) : ({v} : Finset I) ∈ K := by
  rw [generates_iff] at hgen; rcases hgen with ⟨B, J, _, _, f, hf, hK⟩
  rw [generatesFun_iff] at hf; rw [← hf] at hx hy
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
  have hWne : (inputWindow f v).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp =>
    hne ((inputWindow_eq_empty_iff f v).mp hemp a b)
  rcases hWne with ⟨j, hj⟩
  exact hK ((mem_commComplex_iff f {v}).mpr ⟨Finset.singleton_nonempty v, j, by simpa using hj⟩)

/-- Counterexample to the literal `PreAbstractSimplicialComplex` version of `thm_L_connected`:
the precomplex `{{0}, {1}, {0, 1}}` on `Fin 3` has `exFin3Lang`-connected `1`-skeleton yet does
not generate `exFin3Lang` because `{2}` is missing. -/
theorem thm_L_connected_counterexample :
    ∃ (K : PreAbstractSimplicialComplex (Fin 3)),
      IsUpwardsClosed exFin3Lang ∧ exFin3Lang.Nonempty ∧
      IsLConnected K.oneSkeleton exFin3Lang ∧ ¬Generates K exFin3Lang := by
  let K : PreAbstractSimplicialComplex (Fin 3) :=
    { faces := {S : Finset (Fin 3) | S.Nonempty ∧ S ⊆ {0, 1}}
      isRelLowerSet_faces := fun S ⟨hSne, hsub⟩ =>
        ⟨hSne, fun {T} hTS hTne => ⟨hTne, hTS.trans hsub⟩⟩ }
  have h1skel : K.oneSkeleton = exFin3Graph := by
    ext u v; rw [PreAbstractSimplicialComplex.oneSkeleton_adj]
    change (u ≠ v ∧ ({u, v} : Finset (Fin 3)).Nonempty ∧ ({u, v} : Finset (Fin 3)) ⊆ {0, 1}) ↔ _
    fin_cases u <;> fin_cases v <;> simp [exFin3Graph, Finset.insert_subset_iff]
  refine ⟨K, ?_, ⟨fun _ => true, Or.inl rfl⟩, h1skel ▸ exFin3_isLConnected_and_not_connected.1, ?_⟩
  · rw [isUpwardsClosed_iff]; rintro x (hx | hx) y hxy
    · exact Or.inl (hxy 0 hx)
    · exact Or.inr (hxy 1 hx)
  · intro hgen
    have h2 : ({2} : Finset (Fin 3)) ∈ K :=
      singleton_mem_of_generates_ne hgen (x := fun _ => true)
        (y := fun i => decide (i = 0)) (Or.inl rfl) (Or.inl rfl) (by decide)
    exact absurd (h2.2 (by simp) : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) (by decide)

private theorem all_true_mem_of_upwards {I : Type*} {L : Set (I → Bool)}
    (hLne : L.Nonempty) (hup : IsUpwardsClosed L) : (fun _ : I => true) ∈ L := by
  rcases hLne with ⟨x, hx⟩; exact (isUpwardsClosed_iff L).mp hup x hx (fun _ => true) fun _ _ => rfl

private theorem exists_maximal_not_mem_ge {I : Type*} [Finite I] {L : Set (I → Bool)}
    {x : I → Bool} (hx : x ∉ L) : ∃ w : I → Bool, x ≤ w ∧ Maximal (· ∉ L) w := by
  classical
  have : Fintype I := Fintype.ofFinite I
  let S : Finset (I → Bool) := Finset.univ.filter fun w => x ≤ w ∧ w ∉ L
  rcases Finset.exists_max_image S (fun w => (Finset.univ.filter fun i => w i = true).card)
    ⟨x, by simp [S, hx]⟩ with ⟨w, hwS, hwmax⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hwS
  refine ⟨w, hwS.1, hwS.2, fun y hy hwy => ?_⟩
  have hsub : (Finset.univ.filter fun i => w i = true) ⊆
      (Finset.univ.filter fun i => y i = true) := fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact pi_bool_le_iff.mp hwy i hi
  have heq := Finset.eq_of_subset_of_card_le hsub (hwmax y (by simp [S, hwS.1.trans hwy, hy]))
  exact pi_bool_le_iff.mpr fun i hi => by
    have : i ∈ Finset.univ.filter fun i => w i = true := by rw [heq]; simp [hi]
    simpa using this

/-- Sharp characterization of `PreAbstractSimplicialComplex` generation for a nonempty upwards
closed language `L`: `K` generates `L` iff `K.oneSkeleton` is `L`-connected and `K` contains `{v}`
for every vertex `v` that can take value `false` in `L`. -/
theorem generates_upwards_iff {I : Type*} [Finite I] {L : Set (I → Bool)}
    (hLne : L.Nonempty) (hup : IsUpwardsClosed L) (K : PreAbstractSimplicialComplex I) :
    Generates K L ↔
      IsLConnected K.oneSkeleton L ∧
      ∀ v : I, (∃ x ∈ L, x v = false) → ({v} : Finset I) ∈ K := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have hall_true := all_true_mem_of_upwards hLne hup
  constructor
  · intro hgen
    refine ⟨fun w hw => ?_, fun v ⟨x, hxL, hxv⟩ =>
      singleton_mem_of_generates_ne hgen hxL hall_true (by simp [hxv])⟩
    have : Nonempty {i : I | w i = false} := by
      by_contra hem
      have hw_true : w = fun _ => true := funext fun i => by
        cases h : w i with | false => exact absurd ⟨⟨i, h⟩⟩ hem | true => rfl
      exact hw.1 (hw_true ▸ hall_true)
    refine ⟨fun u v => ?_⟩
    by_contra hnr
    let G := K.oneSkeleton
    let V₀ : Set I := {z | ∃ hz : w z = false, (G.induce {i | w i = false}).Reachable u ⟨z, hz⟩}
    let V₁ : Set I := {z | w z = false} \ V₀
    have hu0 : u.1 ∈ V₀ := ⟨u.2, SimpleGraph.Reachable.refl u⟩
    have hv1 : v.1 ∈ V₁ := ⟨v.2, fun ⟨_, hr⟩ => hnr hr⟩
    have hno_edge : ∀ a ∈ V₀, ∀ b ∈ V₁, ¬G.Adj a b := fun a ⟨_, hra⟩ b ⟨hb, hb0⟩ hadj =>
      hb0 ⟨hb, hra.trans (SimpleGraph.Adj.reachable hadj)⟩
    let w₀ : I → Bool := fun i => decide (w i = true ∨ i ∈ V₀)
    let w₁ : I → Bool := fun i => decide (w i = true ∨ i ∈ V₁)
    have hw₀L : w₀ ∈ L := by
      by_contra hnot
      have hge := hw.2 hnot (pi_bool_le_iff.mpr fun i hi => by simp [w₀, hi])
      exact Bool.noConfusion ((pi_bool_le_iff.mp hge u.1 (by simp [w₀, hu0])).symm.trans u.2)
    have hw₁L : w₁ ∈ L := by
      by_contra hnot
      have hge := hw.2 hnot (pi_bool_le_iff.mpr fun i hi => by simp [w₁, hi])
      exact Bool.noConfusion ((pi_bool_le_iff.mp hge v.1 (by simp [w₁, hv1])).symm.trans v.2)
    rw [generates_iff] at hgen
    rcases hgen with ⟨B, J, _, _, f, hf, hK⟩
    rw [generatesFun_iff] at hf
    rcases (hf.symm ▸ hw₀L : w₀ ∈ Set.range f) with ⟨x₀, hx₀⟩
    rcases (hf.symm ▸ hw₁L : w₁ ∈ Set.range f) with ⟨x₁, hx₁⟩
    have hdisj_win : ∀ a ∈ V₀, ∀ b ∈ V₁, Disjoint (inputWindow f a) (inputWindow f b) := by
      intro a ha b hb; rw [Finset.disjoint_left]; intro j hja hjb
      have hab : a ≠ b := fun heq => hb.2 (heq ▸ ha)
      have hpair : ({a, b} : Finset I) ∈ K := hK ((mem_commComplex_iff f {a, b}).mpr
        ⟨Finset.insert_nonempty a {b}, j, (mem_jointInputWindow_iff f {a, b} j).mpr fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact hja
          · rw [Finset.mem_singleton.mp hi']; exact hjb⟩)
      exact hno_edge a ha b hb (PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, hpair⟩)
    let x : J → B := fun j => if ∃ a ∈ V₀, j ∈ inputWindow f a then x₁ j else x₀ j
    have hfx_le : f x ≤ w := pi_bool_le_iff.mpr fun i hfi => by
      cases hwi : w i with
      | true => rfl
      | false =>
        exfalso; by_cases hi0 : i ∈ V₀
        · have hagree : ∀ j ∈ (inputWindow f i : Set J), x j = x₁ j := fun j hj => by
            dsimp only [x]; split_ifs with h
            · rfl
            · exact absurd ⟨i, hi0, hj⟩ h
          have hfx1 := ((determines_iff _ _ _).mp (determines_inputWindow f i) x x₁ hagree).trans
            (congrFun hx₁ i)
          have : w₁ i = false := by simp [w₁, hwi, V₁, hi0]
          exact Bool.noConfusion (hfi.symm.trans (hfx1.trans this))
        · have hi1 : i ∈ V₁ := ⟨hwi, hi0⟩
          have hagree : ∀ j ∈ (inputWindow f i : Set J), x j = x₀ j := fun j hj => by
            dsimp only [x]; split_ifs with h
            · rcases h with ⟨a, ha0, hja⟩
              exact absurd hj (Finset.disjoint_left.mp (hdisj_win a ha0 i hi1) hja)
            · rfl
          have hfx0 := ((determines_iff _ _ _).mp (determines_inputWindow f i) x x₀ hagree).trans
            (congrFun hx₀ i)
          have : w₀ i = false := by simp [w₀, hwi, hi0]
          exact Bool.noConfusion (hfi.symm.trans (hfx0.trans this))
    exact hw.1 (hup (f x) (hf ▸ Set.mem_range_self x) w hfx_le)
  · rintro ⟨hLconn, hsing⟩
    let J := {S : Finset I // S ∈ K ∧ S.card ≤ 2}
    have : Finite J := Subtype.finite
    have : Finite L := Subtype.finite
    let f : (J → L) → (I → Bool) := fun x i =>
      if h : (∃ u ∈ L, u i = false) ∧ ∃ u : L, ∀ S : J, i ∈ S.1 → x S = u then
        (Classical.choose h.2).1 i
      else true
    refine Generates.of_finite f ?_ ?_
    · rw [generatesFun_iff]; ext y; constructor
      · rintro ⟨x, rfl⟩; by_contra hnot
        rcases exists_maximal_not_mem_ge hnot with ⟨w, hfxw, hwmax⟩
        have hconn := hLconn w hwmax
        have hval : ∀ i : I, w i = false →
            ∃ u : L, (∀ S : J, i ∈ S.1 → x S = u) ∧ u.1 i = false := by
          intro i hwi
          have hfi : f x i = false := by
            cases h : f x i with
            | false => rfl
            | true => exact absurd (pi_bool_le_iff.mp hfxw i h) (by simp [hwi])
          dsimp only [f] at hfi; split_ifs at hfi with hc
          exact ⟨Classical.choose hc.2, Classical.choose_spec hc.2, hfi⟩
        have hsame_adj : ∀ {a b : I}, K.oneSkeleton.Adj a b →
            ∀ ua ub : L, (∀ S : J, a ∈ S.1 → x S = ua) →
              (∀ S : J, b ∈ S.1 → x S = ub) → ua = ub := by
          intro a b hadj ua ub hua hub
          rcases PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj with ⟨hab, hpair⟩
          let e : J := ⟨{a, b}, hpair, by rw [Finset.card_pair hab]⟩
          exact (hua e (by simp [e])).symm.trans (hub e (by simp [e]))
        have hsame_walk : ∀ {a b : {i : I | w i = false}},
            (K.oneSkeleton.induce {i | w i = false}).Walk a b →
            ∀ ua ub : L, (∀ S : J, a.1 ∈ S.1 → x S = ua) →
              (∀ S : J, b.1 ∈ S.1 → x S = ub) → ua = ub := by
          intro a b p; induction p with
          | @nil u =>
            intro ua ub hua hub
            rcases hval u.1 u.2 with ⟨u0, _, hu0⟩
            let s : J := ⟨{u.1}, hsing u.1 ⟨u0.1, u0.2, hu0⟩, by simp⟩
            exact (hua s (by simp [s])).symm.trans (hub s (by simp [s]))
          | @cons u c _ hadj _ ih =>
            intro ua ub hua hub
            rcases hval c.1 c.2 with ⟨uc, huc, _⟩
            exact (hsame_adj hadj ua uc hua huc).trans (ih uc ub huc hub)
        rcases hconn.nonempty with ⟨i₀⟩
        rcases hval i₀.1 i₀.2 with ⟨u₀, hu₀, _⟩
        have hu₀_le : u₀.1 ≤ w := pi_bool_le_iff.mpr fun i hi => by
          cases hwi : w i with
          | true => rfl
          | false =>
            exfalso; rcases hval i hwi with ⟨ui, hui, huif⟩
            rcases hconn i₀ ⟨i, hwi⟩ with ⟨p⟩
            rw [hsame_walk p u₀ ui hu₀ hui, huif] at hi; exact Bool.noConfusion hi
        exact hwmax.1 (hup u₀.1 u₀.2 w hu₀_le)
      · intro hyL
        refine ⟨fun _ => ⟨y, hyL⟩, funext fun i => ?_⟩
        dsimp only [f]; split_ifs with hc
        · have heq := Classical.choose_spec hc.2 ⟨{i}, hsing i hc.1, by simp⟩ (by simp)
          rw [← heq]
        · cases hyi : y i with
          | false => exact absurd ⟨⟨y, hyL, hyi⟩, ⟨y, hyL⟩, fun _ _ => rfl⟩ hc
          | true => rfl
    · intro _; rw [commComplex_le_iff]; intro S hSne
      have hsub : dualWindow f S ⊆ S.1 := by
        intro i hi
        rw [mem_dualWindow_iff, mem_inputWindow_iff_exists_diff] at hi
        rcases hi with ⟨x, y, hxy, hne⟩; by_contra hiS; apply hne
        have heq_inc : ∀ T : J, i ∈ T.1 → x T = y T := fun T hiT =>
          hxy T fun hTS => hiS (hTS ▸ hiT)
        dsimp only [f]; split_ifs with h1 h2 h2
        · let s : J := ⟨{i}, hsing i h1.1, by simp⟩
          rw [← Classical.choose_spec h1.2 s (by simp [s]), heq_inc s (by simp [s]),
            Classical.choose_spec h2.2 s (by simp [s])]
        · rcases h1 with ⟨hact, u, hu⟩
          exact absurd ⟨hact, u, fun T hT => (heq_inc T hT).symm.trans (hu T hT)⟩ h2
        · rcases h2 with ⟨hact, u, hu⟩
          exact absurd ⟨hact, u, fun T hT => (heq_inc T hT).trans (hu T hT)⟩ h1
        · rfl
      exact (K.isRelLowerSet_faces S.2.1).2 hsub hSne

private theorem inactive_vertex_singleton_of_maximal {I : Type*} {L : Set (I → Bool)}
    {v : I} (hinact : ∀ x ∈ L, x v = true) {w : I → Bool} (hw : Maximal (· ∉ L) w)
    (hwv : w v = false) : ∀ u : I, w u = false → u = v := by
  classical
  intro u hwu; by_contra huv
  let w' : I → Bool := Function.update w u true
  have hw'L : w' ∈ L := by
    by_contra hnot
    have hle : w ≤ w' := pi_bool_le_iff.mpr fun i hi => by
      by_cases h : i = u <;> simp [w', h, hi]
    have := pi_bool_le_iff.mp (hw.2 hnot hle) u (by simp [w'])
    rw [hwu] at this; exact Bool.noConfusion this
  have hv2 : w' v = false := by simp [w', Ne.symm huv, hwv]
  exact Bool.noConfusion ((hinact w' hw'L).symm.trans hv2)

private def activeGraph {I : Type*} (G : SimpleGraph I) (L : Set (I → Bool)) : SimpleGraph I where
  Adj u v := G.Adj u v ∧ (∃ x ∈ L, x u = false) ∧ (∃ x ∈ L, x v = false)
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _, _⟩ => h.ne rfl⟩

private theorem isLConnected_activeGraph {I : Type*} {L : Set (I → Bool)}
    {G : SimpleGraph I} (hconn : IsLConnected G L) : IsLConnected (activeGraph G L) L := by
  intro w hw
  by_cases hin : ∃ v : I, (∀ x ∈ L, x v = true) ∧ w v = false
  · rcases hin with ⟨v, hv, hwv⟩
    have huniq := inactive_vertex_singleton_of_maximal hv hw hwv
    have : Nonempty {i : I | w i = false} := ⟨⟨v, hwv⟩⟩
    exact ⟨fun a b => by rw [Subtype.ext ((huniq a.1 a.2).trans (huniq b.1 b.2).symm)]⟩
  · have hact : ∀ i : I, w i = false → ∃ x ∈ L, x i = false := fun i hwi => by
      by_contra hno
      apply hin; refine ⟨i, fun x hx => ?_, hwi⟩
      cases hxi : x i with
      | false => exact absurd ⟨x, hx, hxi⟩ hno
      | true => rfl
    have hG := hconn w hw
    have : Nonempty {i : I | w i = false} := hG.nonempty
    refine ⟨fun a b => ?_⟩
    rcases hG a b with ⟨p⟩
    let emb : (G.induce {i : I | w i = false}) →g
        ((activeGraph G L).induce {i : I | w i = false}) :=
      { toFun := id, map_rel' := fun {x y} hadj => ⟨hadj, hact x.1 x.2, hact y.1 y.2⟩ }
    exact ⟨p.map emb⟩

/-- Sharp characterization of minimal `PreAbstractSimplicialComplex` generators for a nonempty
upwards closed language `L`. -/
theorem minimalGen_upwards_iff {I : Type*} [Finite I] {L : Set (I → Bool)}
    (hLne : L.Nonempty) (hup : IsUpwardsClosed L) (K : PreAbstractSimplicialComplex I) :
    MinimalGen K L ↔
      IsLConnected K.oneSkeleton L ∧
      (∀ G : SimpleGraph I, IsLConnected G L → G ≤ K.oneSkeleton → G = K.oneSkeleton) ∧
      (∀ v : I, ({v} : Finset I) ∈ K ↔ ∃ x ∈ L, x v = false) ∧
      (∀ S ∈ K, S.card ≤ 2) := by
  classical
  rw [minimalGen_iff]; constructor
  · rintro ⟨hgen, hmin⟩
    rcases (generates_upwards_iff hLne hup K).mp hgen with ⟨hLconn, hsing⟩
    let K₀ : PreAbstractSimplicialComplex I :=
      { faces := {S : Finset I | S ∈ K ∧ S.card ≤ 2 ∧ ∀ v ∈ S, ∃ x ∈ L, x v = false}
        isRelLowerSet_faces := fun S ⟨hSK, hcard, hact⟩ =>
          ⟨(K.isRelLowerSet_faces hSK).1, fun {T} hTS hTne =>
            ⟨(K.isRelLowerSet_faces hSK).2 hTS hTne, (Finset.card_le_card hTS).trans hcard,
              fun v hv => hact v (hTS hv)⟩⟩ }
    have hK₀skel : K₀.oneSkeleton = activeGraph K.oneSkeleton L := by
      ext u v; rw [PreAbstractSimplicialComplex.oneSkeleton_adj]
      change (u ≠ v ∧ ({u, v} : Finset I) ∈ K ∧ ({u, v} : Finset I).card ≤ 2 ∧
        ∀ z ∈ ({u, v} : Finset I), ∃ x ∈ L, x z = false) ↔ _
      refine ⟨fun ⟨hne, hmem, _, hact⟩ => ⟨PreAbstractSimplicialComplex.oneSkeleton_adj.mpr
          ⟨hne, hmem⟩, hact u (by simp), hact v (by simp)⟩, fun ⟨hadj, hu, hv⟩ => ?_⟩
      rcases PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj with ⟨hne, hmem⟩
      refine ⟨hne, hmem, by rw [Finset.card_pair hne], fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hu
      · rw [Finset.mem_singleton.mp hz']; exact hv
    have hK₀gen : Generates K₀ L := (generates_upwards_iff hLne hup K₀).mpr
      ⟨hK₀skel ▸ isLConnected_activeGraph hLconn, fun v hv =>
        ⟨hsing v hv, by simp, fun z hz => by simpa [Finset.mem_singleton.mp hz] using hv⟩⟩
    have hKeq : K₀ = K := hmin K₀ hK₀gen (fun _ hS => hS.1)
    refine ⟨hLconn, fun G hGL hGle => ?_, fun v => ⟨fun hv => (hKeq.symm ▸ hv).2.2 v (by simp),
      hsing v⟩, fun S hS => (hKeq.symm ▸ hS).2.1⟩
    let K_G : PreAbstractSimplicialComplex I :=
      { faces := {S : Finset I | S.Nonempty ∧ G.IsClique (S : Set I) ∧ S.card ≤ 2 ∧
          ∀ v ∈ S, ∃ x ∈ L, x v = false}
        isRelLowerSet_faces := fun S ⟨hSne, hcl, hcard, hact⟩ =>
          ⟨hSne, fun {T} hTS hTne => ⟨hTne, hcl.subset (Finset.coe_subset.mpr hTS),
            (Finset.card_le_card hTS).trans hcard, fun v hv => hact v (hTS hv)⟩⟩ }
    have hKGle : K_G ≤ K := fun S ⟨hSne, hcl, hcard, hact⟩ => by
      have hpos := Finset.card_pos.mpr hSne
      rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h2
      · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩; exact hsing v (hact v (by simp))
      · rcases Finset.card_eq_two.mp h2 with ⟨u, v, hne, rfl⟩
        exact (PreAbstractSimplicialComplex.oneSkeleton_adj.mp
          (hGle (hcl (by simp) (by simp) hne))).2
    have hKGskel : K_G.oneSkeleton = G := by
      ext u v; rw [PreAbstractSimplicialComplex.oneSkeleton_adj]
      change (u ≠ v ∧ ({u, v} : Finset I).Nonempty ∧ G.IsClique (({u, v} : Finset I) : Set I) ∧
        ({u, v} : Finset I).card ≤ 2 ∧ ∀ z ∈ ({u, v} : Finset I), ∃ x ∈ L, x z = false) ↔ _
      refine ⟨fun ⟨hne, _, hcl, _, _⟩ => hcl (by simp) (by simp) hne, fun hadj => ?_⟩
      have hpairK₀ : ({u, v} : Finset I) ∈ K₀ :=
        hKeq.symm ▸ (PreAbstractSimplicialComplex.oneSkeleton_adj.mp (hGle hadj)).2
      refine ⟨hadj.ne, Finset.insert_nonempty u {v}, ?_, by rw [Finset.card_pair hadj.ne],
        hpairK₀.2.2⟩
      rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]; exact fun _ => hadj
    have hKGgen : Generates K_G L := (generates_upwards_iff hLne hup K_G).mpr
      ⟨hKGskel ▸ hGL, fun v hv => ⟨Finset.singleton_nonempty v, by simp, by simp,
        fun z hz => by simpa [Finset.mem_singleton.mp hz] using hv⟩⟩
    rw [← hKGskel, hmin K_G hKGgen hKGle]
  · rintro ⟨hLconn, hGmin, hsing, hdim⟩
    refine ⟨(generates_upwards_iff hLne hup K).mpr ⟨hLconn, fun v hv => (hsing v).mpr hv⟩,
      fun K' hgen' hle => ?_⟩
    rcases (generates_upwards_iff hLne hup K').mp hgen' with ⟨hLconn', hsing'⟩
    have hskel_eq :=
      hGmin K'.oneSkeleton hLconn' (PreAbstractSimplicialComplex.oneSkeleton_mono hle)
    refine le_antisymm hle fun S hS => ?_
    have hpos := Finset.card_pos.mpr (K.isRelLowerSet_faces hS).1
    have hcard := hdim S hS
    rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h2
    · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩; exact hsing' v ((hsing v).mp hS)
    · rcases Finset.card_eq_two.mp h2 with ⟨u, v, hne, rfl⟩
      have hadj : K'.oneSkeleton.Adj u v :=
        hskel_eq.symm ▸ PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hne, hS⟩
      exact (PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2

/-- For an `AbstractSimplicialComplex` (which automatically contains all singletons), `K`
generates a nonempty upwards closed language `L` iff `K.oneSkeleton` is `L`-connected. -/
theorem generates_upwards_abstract_iff {I : Type*} [Finite I] {L : Set (I → Bool)}
    (hLne : L.Nonempty) (hup : IsUpwardsClosed L) (K : AbstractSimplicialComplex I) :
    Generates K.toPreAbstractSimplicialComplex L ↔ IsLConnected K.oneSkeleton L := by
  rw [generates_upwards_iff hLne hup,
    AbstractSimplicialComplex.toPreAbstractSimplicialComplex_oneSkeleton]
  exact and_iff_left fun v _ => K.singleton_mem v

private theorem skeleton_one_le_iff {I : Type*} {G : SimpleGraph I}
    {K : AbstractSimplicialComplex I} :
    G.cliqueComplex.skeleton 1 ≤ K ↔ G ≤ K.oneSkeleton := by
  classical
  refine ⟨fun hle => ?_, fun hle S hS => ?_⟩
  · have h := AbstractSimplicialComplex.oneSkeleton_mono hle
    rwa [AbstractSimplicialComplex.oneSkeleton_skeleton _ le_rfl,
      SimpleGraph.oneSkeleton_cliqueComplex] at h
  · change S ∈ G.cliqueComplex.skeleton 1 at hS; change S ∈ K
    rw [AbstractSimplicialComplex.mem_skeleton, SimpleGraph.mem_cliqueComplex_iff] at hS
    rcases hS with ⟨⟨hSne, hcl⟩, hcard⟩
    have hpos := Finset.card_pos.mpr hSne
    rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h2
    · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩; exact K.singleton_mem v
    · rcases Finset.card_eq_two.mp h2 with ⟨u, v, hne, rfl⟩
      exact (AbstractSimplicialComplex.oneSkeleton_adj.mp (hle (hcl (by simp) (by simp) hne))).2

/-- Minimal `AbstractSimplicialComplex` generators of a nonempty upwards closed language `L` are
precisely the `1`-dimensional complexes of minimal `L`-connected graphs. -/
theorem minimalGen_upwards_abstract_iff {I : Type*} [Finite I] {L : Set (I → Bool)}
    (hLne : L.Nonempty) (hup : IsUpwardsClosed L) (K : AbstractSimplicialComplex I) :
    (Generates K.toPreAbstractSimplicialComplex L ∧
      ∀ K' : AbstractSimplicialComplex I,
        Generates K'.toPreAbstractSimplicialComplex L → K' ≤ K → K' = K) ↔
      ∃ G : SimpleGraph I, IsLConnected G L ∧
        (∀ H : SimpleGraph I, IsLConnected H L → H ≤ G → H = G) ∧
        K = G.cliqueComplex.skeleton 1 := by
  have hskel : ∀ G : SimpleGraph I, (G.cliqueComplex.skeleton 1).oneSkeleton = G := fun G => by
    rw [AbstractSimplicialComplex.oneSkeleton_skeleton _ le_rfl,
      SimpleGraph.oneSkeleton_cliqueComplex]
  constructor
  · rintro ⟨hgen, hmin⟩
    have hLconn := (generates_upwards_abstract_iff hLne hup K).mp hgen
    have hK_eq : K.oneSkeleton.cliqueComplex.skeleton 1 = K :=
      hmin _ ((generates_upwards_abstract_iff hLne hup _).mpr (by rw [hskel]; exact hLconn))
        (skeleton_one_le_iff.mpr le_rfl)
    refine ⟨K.oneSkeleton, hLconn, fun H hHL hHle => ?_, hK_eq.symm⟩
    have hH_eq : H.cliqueComplex.skeleton 1 = K :=
      hmin _ ((generates_upwards_abstract_iff hLne hup _).mpr (by rw [hskel]; exact hHL))
        (skeleton_one_le_iff.mpr hHle)
    rw [← hskel H, hH_eq]
  · rintro ⟨G, hGL, hGmin, rfl⟩
    refine ⟨(generates_upwards_abstract_iff hLne hup _).mpr (by rw [hskel]; exact hGL),
      fun K' hgen' hle => ?_⟩
    have hK'skel := hGmin K'.oneSkeleton ((generates_upwards_abstract_iff hLne hup K').mp hgen')
      (hskel G ▸ AbstractSimplicialComplex.oneSkeleton_mono hle)
    exact le_antisymm hle (skeleton_one_le_iff.mpr hK'skel.ge)

end UpwardsClosedCharacterization

section DownwardsClosedAndExamples

private theorem minimal_not_mem_iff_maximal_compl {I : Type*} {L : Set (I → Bool)} (w : I → Bool) :
    Minimal (· ∉ L) w ↔ Maximal (· ∉ complLang L) (fun i => !(w i)) := by
  have hle_not : ∀ a b : I → Bool, a ≤ b ↔ (fun i => !(b i)) ≤ (fun i => !(a i)) := fun a b => by
    simp only [pi_bool_le_iff]
    exact ⟨fun h i hi => by cases ha : a i <;> cases hb : b i <;> simp_all,
      fun h i hi => by cases ha : a i <;> cases hb : b i <;> simp_all⟩
  constructor
  · rintro ⟨hw, hmin⟩
    refine ⟨?_, fun y hy hwy => ?_⟩
    · change (fun i => !(w i)) ∉ complLang L
      simpa [mem_complLang_iff, Bool.not_not] using hw
    have hy' : (fun i => !(y i)) ∉ L := by simpa [mem_complLang_iff] using hy
    have hwy' : (fun i => !(w i)) ≤ (fun i => !!(y i)) := by simpa [Bool.not_not] using hwy
    have hge' := hmin hy' ((hle_not (fun i => !(y i)) w).mpr hwy')
    simpa [Bool.not_not] using (hle_not w (fun i => !(y i))).mp hge'
  · rintro ⟨hw, hmax⟩
    refine ⟨by change w ∉ L; simpa [mem_complLang_iff, Bool.not_not] using hw, fun y hy hwy => ?_⟩
    have hy' : (fun i => !(y i)) ∉ complLang L := by
      simpa [mem_complLang_iff, Bool.not_not] using hy
    exact (hle_not w y).mpr (hmax hy' ((hle_not y w).mp hwy))

/-- Sharp characterization of `PreAbstractSimplicialComplex` generation for a nonempty downwards
closed language `L`. -/
theorem generates_downwards_iff {I : Type*} [Finite I] {L : Set (I → Bool)}
    (hLne : L.Nonempty) (hdown : IsDownwardsClosed L) (K : PreAbstractSimplicialComplex I) :
    Generates K L ↔
      (∀ w : I → Bool, Minimal (· ∉ L) w →
        (K.oneSkeleton.induce {i : I | w i = true}).Connected) ∧
      ∀ v : I, (∃ x ∈ L, x v = true) → ({v} : Finset I) ∈ K := by
  have hcomp_ne : (complLang L).Nonempty := by
    rcases hLne with ⟨x, hx⟩; exact ⟨fun i => !(x i), x, hx, rfl⟩
  rw [← generates_complLang_iff,
    generates_upwards_iff hcomp_ne ((isUpwardsClosed_complLang L).mpr hdown), isLConnected_iff]
  constructor
  · rintro ⟨hconn, hsing⟩
    refine ⟨fun w hw => ?_, fun v ⟨x, hxL, hxv⟩ =>
      hsing v ⟨fun i => !(x i), ⟨x, hxL, rfl⟩, by simp [hxv]⟩⟩
    have hset : {i : I | (!w i) = false} = {i : I | w i = true} := by ext i; cases w i <;> simp
    rw [← hset]; exact hconn (fun i => !w i) ((minimal_not_mem_iff_maximal_compl w).mp hw)
  · rintro ⟨hconn, hsing⟩
    refine ⟨fun w hw => ?_, fun v ⟨x, hx, hxv⟩ => ?_⟩
    · have hmin : Minimal (· ∉ L) (fun i => !w i) := by
        rw [minimal_not_mem_iff_maximal_compl]; simpa [Bool.not_not] using hw
      have hset : {i : I | (!w i) = true} = {i : I | w i = false} := by ext i; cases w i <;> simp
      rw [← hset]; exact hconn (fun i => !w i) hmin
    · rw [mem_complLang_iff] at hx; exact hsing v ⟨fun i => !x i, hx, by simp [hxv]⟩

/-- For an `AbstractSimplicialComplex`, `K` generates a nonempty downwards closed language `L` iff
`K.oneSkeleton` induces a connected subgraph on the `true`-support of every minimal word outside
`L`. -/
theorem generates_downwards_abstract_iff {I : Type*} [Finite I] {L : Set (I → Bool)}
    (hLne : L.Nonempty) (hdown : IsDownwardsClosed L) (K : AbstractSimplicialComplex I) :
    Generates K.toPreAbstractSimplicialComplex L ↔
      ∀ w : I → Bool, Minimal (· ∉ L) w →
        (K.oneSkeleton.induce {i : I | w i = true}).Connected := by
  rw [generates_downwards_iff hLne hdown,
    AbstractSimplicialComplex.toPreAbstractSimplicialComplex_oneSkeleton]
  exact and_iff_left fun v _ => K.singleton_mem v

/-- Counterexample to the literal `PreAbstractSimplicialComplex` version of `cor_downwards` on
`Fin 3`. -/
theorem cor_downwards_counterexample :
    ∃ (K : PreAbstractSimplicialComplex (Fin 3)),
      IsDownwardsClosed (complLang exFin3Lang) ∧ (complLang exFin3Lang).Nonempty ∧
      (∀ w : Fin 3 → Bool, Minimal (· ∉ complLang exFin3Lang) w →
        (K.oneSkeleton.induce {i : Fin 3 | w i = true}).Connected) ∧
      ¬Generates K (complLang exFin3Lang) := by
  rcases thm_L_connected_counterexample with ⟨K, hup, hne, hconn, hnotgen⟩
  refine ⟨K, (isDownwardsClosed_complLang _).mpr hup, ?_, fun w hw => ?_, ?_⟩
  · rcases hne with ⟨x, hx⟩; exact ⟨fun i => !(x i), x, hx, rfl⟩
  · have hmax : Maximal (· ∉ exFin3Lang) (fun i => !w i) := by
      have := (minimal_not_mem_iff_maximal_compl (L := complLang exFin3Lang) w).mp hw
      simpa [complLang_complLang] using this
    have hset : {i : Fin 3 | (!w i) = false} = {i : Fin 3 | w i = true} := by
      ext i; cases w i <;> simp
    rw [← hset]; exact hconn (fun i => !w i) hmax
  · rwa [generates_complLang_iff]

/-- Counterexample at `k = 0` for `PreAbstractSimplicialComplex`: the empty precomplex on `Fin 1`
has `0`-vertex-connected `1`-skeleton yet does not generate `cardGeLang (Fin 1) 0`. -/
theorem cor_at_least_zero_counterexample :
    ∃ K : PreAbstractSimplicialComplex (Fin 1),
      K.oneSkeleton.IsVertexConnected 0 ∧ ¬Generates K (cardGeLang (Fin 1) 0) := by
  refine ⟨⊥, SimpleGraph.isVertexConnected_zero.mpr ⟨0⟩, fun hgen => ?_⟩
  exact singleton_mem_of_generates_ne hgen (v := (0 : Fin 1)) (x := fun _ => true)
    (y := fun _ => false) (by simp) (by simp) (by decide)

/-- For `1 ≤ k` and `k + 1 ≤ |I|`, a precomplex `K` generates `cardGeLang I k` iff its
`1`-skeleton is `k`-vertex connected. -/
theorem generates_cardGeLang_iff {I : Type*} [Fintype I] {k : ℕ}
    (hk : 1 ≤ k) (hcard : k + 1 ≤ Fintype.card I) (K : PreAbstractSimplicialComplex I) :
    Generates K (cardGeLang I k) ↔ K.oneSkeleton.IsVertexConnected k := by
  have hLne : (cardGeLang I k).Nonempty := ⟨fun _ => true, by simp; omega⟩
  rw [generates_upwards_iff hLne (isUpwardsClosed_cardGeLang k),
    isLConnected_cardGeLang_iff hcard]
  refine ⟨fun h => h.1, fun hvc => ⟨hvc, fun v _ => ?_⟩⟩
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact singleton_mem_of_connected_le (hvc.connected (Nat.cast_ne_zero.mpr (by omega))) le_rfl v

/-- For an `AbstractSimplicialComplex`, `K` generates `cardGeLang I k` iff `K.oneSkeleton` is
`k`-vertex connected, for all `k` with `k + 1 ≤ |I|`. -/
theorem generates_cardGeLang_abstract_iff {I : Type*} [Fintype I] {k : ℕ}
    (hcard : k + 1 ≤ Fintype.card I) (K : AbstractSimplicialComplex I) :
    Generates K.toPreAbstractSimplicialComplex (cardGeLang I k) ↔
      K.oneSkeleton.IsVertexConnected k := by
  have hLne : (cardGeLang I k).Nonempty := ⟨fun _ => true, by simp; omega⟩
  rw [generates_upwards_abstract_iff hLne (isUpwardsClosed_cardGeLang k),
    isLConnected_cardGeLang_iff hcard]

/-- When `|I| = k`, `cardGeLang I k` is the singleton `{fun _ => true}` and is generated by every
complex over `I`. -/
theorem generates_cardGeLang_of_card_eq {I : Type*} [Fintype I] {k : ℕ}
    (hcard : Fintype.card I = k) (K : PreAbstractSimplicialComplex I) :
    Generates K (cardGeLang I k) := by
  have heq : cardGeLang I k = {fun _ => true} := by
    ext x; rw [mem_cardGeLang_iff, Set.mem_singleton_iff]
    refine ⟨fun hx => ?_, by rintro rfl; simp [hcard]⟩
    have hge : (Finset.univ : Finset I).card ≤ (Finset.univ.filter fun i => x i = true).card := by
      rw [Finset.card_univ, hcard]; exact hx
    have hfeq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hge
    funext i
    have : i ∈ Finset.univ.filter fun i => x i = true := by rw [hfeq]; exact Finset.mem_univ i
    simpa using this
  rw [heq]; exact (generates_singleton (fun _ : I => true)).mono bot_le

/-- For `2 ≤ |I|`, the minimal complexes generating `cardGeLang I 1` are precisely the spanning
trees on `I`. -/
theorem minimalGen_cardGeLang_one_iff {I : Type*} [Fintype I] (hcard : 2 ≤ Fintype.card I)
    (K : PreAbstractSimplicialComplex I) :
    MinimalGen K (cardGeLang I 1) ↔ ∃ T : SimpleGraph I, T.IsTree ∧ K = graphComplex T := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hgen_eq : ∀ C : PreAbstractSimplicialComplex I,
      Generates C (cardGeLang I 1) ↔ Generates C (evLang I) := fun C => by
    rw [generates_cardGeLang_iff le_rfl hcard, Nat.cast_one, SimpleGraph.isVertexConnected_one,
      generates_evLang_iff, isConnectedComplex_iff_oneSkeleton_connected]
    exact and_iff_left ‹Nontrivial I›
  rw [← minimalGen_evLang_iff, minimalGen_iff, minimalGen_iff]
  simp only [hgen_eq]

private theorem minimal_not_mem_cardLeLang_iff {I : Type*} [Fintype I] {k : ℕ}
    (hcard : k + 1 ≤ Fintype.card I) (w : I → Bool) :
    Minimal (· ∉ cardLeLang I k) w ↔
      (Finset.univ.filter fun i => w i = true).card = k + 1 := by
  rw [minimal_not_mem_iff_maximal_compl, complLang_cardLeLang (by omega),
    maximal_not_mem_cardGeLang_iff (by omega) (by omega), filter_not_true_eq_false]
  have hsum := card_filter_true_add_false w; omega

/-- For every `k : ℕ` with `k + 1 ≤ |I|`, a precomplex `K` generates `cardLeLang I k` iff every
induced subgraph of `K.oneSkeleton` on `k + 1` vertices is connected. -/
theorem generates_cardLeLang_iff {I : Type*} [Fintype I] {k : ℕ}
    (hcard : k + 1 ≤ Fintype.card I) (K : PreAbstractSimplicialComplex I) :
    Generates K (cardLeLang I k) ↔
      ∀ S : Finset I, S.card = k + 1 → (K.oneSkeleton.induce (S : Set I)).Connected := by
  classical
  have hLne : (cardLeLang I k).Nonempty := ⟨fun _ => false, by simp⟩
  rw [generates_downwards_iff hLne (isDownwardsClosed_cardLeLang k)]; constructor
  · rintro ⟨hconn, _⟩ S hScard
    let w : I → Bool := fun i => decide (i ∈ S)
    have hwf : (Finset.univ.filter fun i => w i = true) = S := by ext i; simp [w]
    have hset : {i : I | w i = true} = (S : Set I) := by ext i; simp [w]
    rw [← hset]; exact hconn w ((minimal_not_mem_cardLeLang_iff hcard w).mpr (by rw [hwf, hScard]))
  · intro hall; refine ⟨fun w hw => ?_, fun v ⟨x, hxL, hxv⟩ => ?_⟩
    · have hset : ((Finset.univ.filter fun i => w i = true : Finset I) : Set I) =
          {i : I | w i = true} := by ext i; simp
      rw [← hset]; exact hall _ ((minimal_not_mem_cardLeLang_iff hcard w).mp hw)
    · have hkpos : 1 ≤ k := le_trans (Finset.card_pos.mpr ⟨v, by simp [hxv]⟩) hxL
      rcases Finset.exists_subset_card_eq (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega :
        k ≤ (Finset.univ.erase v).card) with ⟨T, hTsub, hTcard⟩
      have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
      rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨u, huT⟩
      have huv : v ≠ u := fun h => hvT (h ▸ huT)
      rcases hall (insert v T) (by rw [Finset.card_insert_of_notMem hvT, hTcard])
        ⟨v, Finset.mem_insert_self v T⟩ ⟨u, Finset.mem_insert_of_mem huT⟩ with ⟨p⟩
      have hadj : K.oneSkeleton.Adj v p.snd.1 :=
        p.adj_snd (Walk.not_nil_of_ne (fun h => huv (congrArg Subtype.val h)))
      exact (K.isRelLowerSet_faces (PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2).2
        (by simp) (Finset.singleton_nonempty v)

private theorem induce_pair_connected_iff_adj {I : Type*} [DecidableEq I] {G : SimpleGraph I}
    {u v : I} (huv : u ≠ v) :
    (G.induce (({u, v} : Finset I) : Set I)).Connected ↔ G.Adj u v := by
  constructor
  · intro hconn; rcases hconn ⟨u, by simp⟩ ⟨v, by simp⟩ with ⟨p⟩
    have hadj := p.adj_snd (Walk.not_nil_of_ne (fun h => huv (congrArg Subtype.val h)))
    have hsnd_mem : p.snd.1 = u ∨ p.snd.1 = v := by simpa using p.snd.2
    exact (hsnd_mem.resolve_left (fun h => hadj.ne (Subtype.ext h.symm))) ▸ hadj
  · intro hadj
    have : Nonempty (({u, v} : Finset I) : Set I) := ⟨⟨u, by simp⟩⟩
    refine ⟨fun a b => ?_⟩
    rcases (by simpa using a.2 : a.1 = u ∨ a.1 = v) with ha | ha <;>
      rcases (by simpa using b.2 : b.1 = u ∨ b.1 = v) with hb | hb
    · exact Subtype.ext (ha.trans hb.symm) ▸ SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (show G.Adj a.1 b.1 by rw [ha, hb]; exact hadj)
    · exact SimpleGraph.Adj.reachable (show G.Adj a.1 b.1 by rw [ha, hb]; exact hadj.symm)
    · exact Subtype.ext (ha.trans hb.symm) ▸ SimpleGraph.Reachable.refl _

/-- For `2 ≤ |I|`, the unique minimal complex generating `cardLeLang I 1` is the complete graph
complex `graphComplex ⊤`. -/
theorem minimalGen_cardLeLang_one_iff {I : Type*} [Fintype I] (hcard : 2 ≤ Fintype.card I)
    (K : PreAbstractSimplicialComplex I) :
    MinimalGen K (cardLeLang I 1) ↔ K = graphComplex (⊤ : SimpleGraph I) := by
  classical
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hgen_iff : ∀ C : PreAbstractSimplicialComplex I,
      Generates C (cardLeLang I 1) ↔ graphComplex (⊤ : SimpleGraph I) ≤ C := fun C => by
    rw [generates_cardLeLang_iff hcard]
    refine ⟨fun hall => graphComplex_le_of_connected SimpleGraph.connected_top fun u v huv =>
        (induce_pair_connected_iff_adj huv).mp (hall {u, v} (Finset.card_pair huv)),
      fun hle S hScard => ?_⟩
    rcases Finset.card_eq_two.mp hScard with ⟨u, v, huv, rfl⟩
    exact (induce_pair_connected_iff_adj huv).mpr ((graphComplex_le_iff.mp hle).2 huv)
  rw [minimalGen_iff]
  exact ⟨fun ⟨hgen, hmin⟩ => (hmin _ ((hgen_iff _).mpr le_rfl) ((hgen_iff K).mp hgen)).symm,
    by rintro rfl; exact ⟨(hgen_iff _).mpr le_rfl,
      fun K' hgen' hle => le_antisymm hle ((hgen_iff K').mp hgen')⟩⟩

/-- Concrete edge-choice map on the complete graph `K_n`: each oriented edge `(i, j)` with
`i < j` chooses `i` on `false` and `j` on `true`, and vertex `i` outputs `true` iff every
incident edge chooses `i`. -/
def edgeChoiceFun (n : ℕ) (x : {p : Fin n × Fin n // p.1 < p.2} → Bool) (i : Fin n) : Bool :=
  decide (∀ e : {p : Fin n × Fin n // p.1 < p.2},
    (e.1.1 = i → x e = false) ∧ (e.1.2 = i → x e = true))

/-- For `n = 2`, `edgeChoiceFun 2` does not produce the all-`false` word in `cardLeLang (Fin 2) 1`,
showing that the remark construction requires `n ≥ 3`. -/
theorem rmk_at_most1_counterexample_fin2 :
    (fun _ : Fin 2 => false) ∈ cardLeLang (Fin 2) 1 ∧
      (fun _ : Fin 2 => false) ∉ Set.range (edgeChoiceFun 2) := by
  refine ⟨by simp, ?_⟩
  rintro ⟨x, hx⟩
  let e : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  cases hxe : x e
  · have h0 : edgeChoiceFun 2 x 0 = true := by
      simp only [edgeChoiceFun, decide_eq_true_eq]
      rintro ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact ⟨fun _ => hxe, fun h => by simp at h⟩
    exact Bool.noConfusion (h0.symm.trans (congrFun hx 0))
  · have h1 : edgeChoiceFun 2 x 1 = true := by
      simp only [edgeChoiceFun, decide_eq_true_eq]
      rintro ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact ⟨fun h => by simp at h, fun _ => hxe⟩
    exact Bool.noConfusion (h1.symm.trans (congrFun hx 1))

/-- For `3 ≤ n`, `edgeChoiceFun n` generates `cardLeLang (Fin n) 1` and its communication complex
is contained in `graphComplex ⊤`. -/
theorem generates_cardLeLang_one_edgeChoiceFun {n : ℕ} (hn : 3 ≤ n) :
    GeneratesFun (edgeChoiceFun n) (cardLeLang (Fin n) 1) ∧
      commComplex (edgeChoiceFun n) ≤ graphComplex (⊤ : SimpleGraph (Fin n)) := by
  constructor
  · rw [generatesFun_iff]; ext y; constructor
    · rintro ⟨x, rfl⟩; rw [mem_cardLeLang_iff]
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeChoiceFun,
        decide_eq_true_eq] at hi hj
      by_contra hij; rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Bool.noConfusion ((hi ⟨(i, j), hlt⟩).1 rfl |>.symm.trans ((hj ⟨(i, j), hlt⟩).2 rfl))
      · exact Bool.noConfusion ((hj ⟨(j, i), hgt⟩).1 rfl |>.symm.trans ((hi ⟨(j, i), hgt⟩).2 rfl))
    · intro hy; rw [mem_cardLeLang_iff] at hy
      by_cases hex : ∃ i₀ : Fin n, y i₀ = true
      · rcases hex with ⟨i₀, hi₀⟩
        refine ⟨fun e => decide (e.1.2 = i₀), funext fun i => ?_⟩
        by_cases hii₀ : i = i₀
        · subst hii₀; rw [hi₀]; simp only [edgeChoiceFun, decide_eq_true_eq]; intro e
          exact ⟨fun h1 => by simp [ne_of_gt (h1 ▸ e.2)], fun h2 => by simp [h2]⟩
        · have hyi : y i = false := by
            cases h : y i with
            | false => rfl
            | true =>
              have heq := Finset.card_le_one.mp hy i (by simp [h]) i₀ (by simp [hi₀])
              exact absurd heq hii₀
          rw [hyi]; simp only [edgeChoiceFun, decide_eq_false_iff_not, not_forall]
          rcases lt_or_gt_of_ne hii₀ with hlt | hgt
          · exact ⟨⟨(i, i₀), hlt⟩, fun h => by simpa using h.1 rfl⟩
          · exact ⟨⟨(i₀, i), hgt⟩, fun h => by simpa [hii₀] using h.2 rfl⟩
      · push Not at hex
        have hyf : ∀ i : Fin n, y i = false := fun i => by cases h : y i <;> simp_all
        let v0 : Fin n := ⟨0, by omega⟩
        let v1 : Fin n := ⟨1, by omega⟩
        let last : Fin n := ⟨n - 1, by omega⟩
        let x : {p : Fin n × Fin n // p.1 < p.2} → Bool := fun e => decide (e.1 ≠ (v0, last))
        refine ⟨x, funext fun i => ?_⟩
        rw [hyf i]; simp only [edgeChoiceFun, decide_eq_false_iff_not, not_forall]
        by_cases h0 : i = v0
        · subst h0
          refine ⟨⟨(v0, v1), show (0 : ℕ) < 1 by omega⟩, fun h => ?_⟩
          have hne : (v0, v1) ≠ (v0, last) := fun heq => by
            have := congrArg (fun p : Fin n × Fin n => p.2.val) heq; dsimp [v1, last] at this; omega
          have := h.1 rfl; simp [x, hne] at this
        · by_cases hlast : i = last
          · subst hlast
            refine ⟨⟨(v0, last), show (0 : ℕ) < n - 1 by omega⟩, fun h => ?_⟩
            have := h.2 rfl; simp [x] at this
          · refine ⟨⟨(i, last), lt_of_le_of_ne (show i.val ≤ n - 1 by omega) hlast⟩, fun h => ?_⟩
            have hne : (i, last) ≠ (v0, last) := fun heq => h0 (congrArg Prod.fst heq)
            have := h.1 rfl; simp [x, hne] at this
  · rw [commComplex_le_iff]; intro e hene
    have hsub : dualWindow (edgeChoiceFun n) e ⊆ ({e.1.1, e.1.2} : Finset (Fin n)) := by
      intro i hi; rw [mem_dualWindow_iff, mem_inputWindow_iff_exists_diff] at hi
      rcases hi with ⟨x, y, hxy, hne⟩; by_contra hi_not
      have hne1 : e.1.1 ≠ i := fun h => hi_not (by simp [h])
      have hne2 : e.1.2 ≠ i := fun h => hi_not (by simp [h])
      apply hne; simp only [edgeChoiceFun]; congr 1
      refine propext ⟨fun hx e' => ?_, fun hy e' => ?_⟩
      · by_cases hee' : e' = e
        · subst hee'; exact ⟨fun h => absurd h hne1, fun h => absurd h hne2⟩
        · rw [← hxy e' hee']; exact hx e'
      · by_cases hee' : e' = e
        · subst hee'; exact ⟨fun h => absurd h hne1, fun h => absurd h hne2⟩
        · rw [hxy e' hee']; exact hy e'
    exact ((graphComplex (⊤ : SimpleGraph (Fin n))).isRelLowerSet_faces
      (pair_mem_graphComplex_of_adj (ne_of_lt e.2))).2 hsub hene

/-- A precomplex `K` generates the independent-set language `graphIndepLang G` iff
`graphComplex G ≤ K`. -/
theorem generates_graphIndepLang_iff {I : Type*} [Finite I] (G : SimpleGraph I)
    (K : PreAbstractSimplicialComplex I) :
    Generates K (graphIndepLang G) ↔ graphComplex G ≤ K := by
  classical
  have hLne : (graphIndepLang G).Nonempty := ⟨fun _ => false, fun _ _ _ h => by simp at h⟩
  rw [generates_downwards_iff hLne (isDownwardsClosed_graphIndepLang G), graphComplex_le_iff]
  have hact : ∀ v : I, ∃ x ∈ graphIndepLang G, x v = true := fun v =>
    ⟨fun i => decide (i = v), fun a b hadj ⟨ha, hb⟩ => by
      simp only [decide_eq_true_eq] at ha hb; exact hadj.ne (ha.trans hb.symm), by simp⟩
  constructor
  · rintro ⟨hconn, hsing⟩
    refine ⟨fun v => hsing v (hact v), fun u v hadj => ?_⟩
    let w : I → Bool := fun i => decide (i = u ∨ i = v)
    have hwmin : Minimal (· ∉ graphIndepLang G) w := by
      refine ⟨fun h => h u v hadj ⟨by simp [w], by simp [w]⟩, fun y hy hwy => ?_⟩
      rcases (by simpa [mem_graphIndepLang_iff] using hy :
        ∃ a b, G.Adj a b ∧ y a = true ∧ y b = true) with ⟨a, b, hab, hya, hyb⟩
      have ha : a = u ∨ a = v := by simpa [w] using pi_bool_le_iff.mp hwy a hya
      have hb : b = u ∨ b = v := by simpa [w] using pi_bool_le_iff.mp hwy b hyb
      exact pi_bool_le_iff.mpr fun i hi => by
        simp only [w, decide_eq_true_eq] at hi
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab.ne
        · rcases hi with rfl | rfl <;> assumption
        · rcases hi with rfl | rfl <;> assumption
        · exact absurd rfl hab.ne
    have hset : {i : I | w i = true} = (({u, v} : Finset I) : Set I) := by ext i; simp [w]
    exact (induce_pair_connected_iff_adj hadj.ne).mp (hset ▸ hconn w hwmin)
  · rintro ⟨hsing, hGle⟩
    refine ⟨fun w hw => ?_, fun v _ => hsing v⟩
    rcases (by simpa [mem_graphIndepLang_iff] using hw.1 :
      ∃ u v, G.Adj u v ∧ w u = true ∧ w v = true) with ⟨u, v, hadj, hwu, hwv⟩
    let w' : I → Bool := fun i => decide (i = u ∨ i = v)
    have hle : w' ≤ w := pi_bool_le_iff.mpr fun i hi => by
      simp only [w', decide_eq_true_eq] at hi; rcases hi with rfl | rfl <;> assumption
    have hge := hw.2 (fun h => h u v hadj ⟨by simp [w'], by simp [w']⟩) hle
    have hset : {i : I | w i = true} = (({u, v} : Finset I) : Set I) := by
      ext i; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hi => by simpa [w'] using pi_bool_le_iff.mp hge i hi,
        fun hi => by rcases hi with rfl | rfl <;> assumption⟩
    rw [hset]; exact (induce_pair_connected_iff_adj hadj.ne).mpr (hGle hadj)

/-- The unique minimal complex generating `graphIndepLang G` is `graphComplex G`. -/
theorem minimalGen_graphIndepLang_iff {I : Type*} [Finite I] (G : SimpleGraph I)
    (K : PreAbstractSimplicialComplex I) :
    MinimalGen K (graphIndepLang G) ↔ K = graphComplex G := by
  rw [minimalGen_iff]
  exact ⟨fun ⟨hgen, hmin⟩ => (hmin _ ((generates_graphIndepLang_iff G _).mpr le_rfl)
      ((generates_graphIndepLang_iff G K).mp hgen)).symm,
    by rintro rfl; exact ⟨(generates_graphIndepLang_iff G _).mpr le_rfl,
      fun K' hgen' hle => le_antisymm hle ((generates_graphIndepLang_iff G K').mp hgen')⟩⟩

end DownwardsClosedAndExamples

section OneOrAll

/-- Language of binary words of length `n` with either `1` or `n` occurrences of `true`. -/
def oneOrAllLang (n : ℕ) : Set (Fin n → Bool) :=
  {x | (Finset.univ.filter fun i => x i = true).card = 1 ∨
    (Finset.univ.filter fun i => x i = true).card = n}

@[simp]
theorem mem_oneOrAllLang_iff (n : ℕ) (x : Fin n → Bool) :
    x ∈ oneOrAllLang n ↔
      (Finset.univ.filter fun i => x i = true).card = 1 ∨
      (Finset.univ.filter fun i => x i = true).card = n := Iff.rfl

/-- Language of binary words of length `n` with `0`, `1`, or `n` occurrences of `true`. -/
def zeroOneOrAllLang (n : ℕ) : Set (Fin n → Bool) :=
  {x | (Finset.univ.filter fun i => x i = true).card = 0 ∨
    (Finset.univ.filter fun i => x i = true).card = 1 ∨
    (Finset.univ.filter fun i => x i = true).card = n}

@[simp]
theorem mem_zeroOneOrAllLang_iff (n : ℕ) (x : Fin n → Bool) :
    x ∈ zeroOneOrAllLang n ↔
      (Finset.univ.filter fun i => x i = true).card = 0 ∨
      (Finset.univ.filter fun i => x i = true).card = 1 ∨
      (Finset.univ.filter fun i => x i = true).card = n := Iff.rfl

/-- For `n = 2`, the unique minimal complex generating `oneOrAllLang 2` is the complete graph on
two vertices. -/
theorem minimalGen_oneOrAllLang_two_iff (K : PreAbstractSimplicialComplex (Fin 2)) :
    MinimalGen K (oneOrAllLang 2) ↔ K = graphComplex (⊤ : SimpleGraph (Fin 2)) := by
  have hlang : oneOrAllLang 2 = complLang (cardLeLang (Fin 2) 1) := by
    rw [complLang_cardLeLang (by simp)]; ext x; rw [mem_oneOrAllLang_iff, mem_cardGeLang_iff]
    have hle : (Finset.univ.filter fun i => x i = true).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans (by simp)
    simp only [Fintype.card_fin]; omega
  rw [hlang, ← minimalGen_cardLeLang_one_iff (by simp), minimalGen_iff, minimalGen_iff]
  simp only [generates_complLang_iff]

private theorem restrictPartial_inter {J B : Type*} (α : J → Option B) (E₁ E₂ : Set J) :
    restrictPartial (restrictPartial α E₁) E₂ = restrictPartial α (E₁ ∩ E₂) := by
  classical
  funext j; simp only [restrictPartial_apply, Set.mem_inter_iff]; split_ifs <;> simp_all

private theorem exists_erase_mem_of_two_implies_all {n : ℕ} (hn : 2 ≤ n)
    {L : Set (Fin n → Bool)} {K : PreAbstractSimplicialComplex (Fin n)}
    (hgen : Generates K L) (hall : (fun _ : Fin n => true) ∈ L)
    (hfalse : ∀ i : Fin n, ∃ x ∈ L, x i = false)
    (htwo : ∀ x ∈ L, ∀ j k : Fin n, j ≠ k → x j = true → x k = true → ∀ l, x l = true)
    (i : Fin n) : ∃ a : Fin n, a ≠ i ∧ Finset.univ.erase a ∈ K := by
  classical
  rw [generates_iff] at hgen; rcases hgen with ⟨B, J, _, _, f, hf, hK⟩; rw [generatesFun_iff] at hf
  have hstep : ∀ (α : J → Option B), (∀ l : Fin n, Forces f α l true) →
      ∀ j k : Fin n, j ≠ k → ∀ l : Fin n, Forces f
        (restrictPartial α ((inputWindow f j ∪ inputWindow f k : Finset J) : Set J)) l true := by
    intro α hF j k hjk l; rw [forces_iff]; intro x hx
    have hfj : f x j = true := (forces_iff _ _ _ _).mp (Forces.of_restrict_inputWindow (hF j)) x
      ((extends_iff _ _).mpr fun m b hm => by
        rw [restrictPartial_apply] at hm; split_ifs at hm with hmj
        exact (extends_iff _ _).mp hx m b (by simp [restrictPartial_apply, hmj, hm]))
    have hfk : f x k = true := (forces_iff _ _ _ _).mp (Forces.of_restrict_inputWindow (hF k)) x
      ((extends_iff _ _).mpr fun m b hm => by
        rw [restrictPartial_apply] at hm; split_ifs at hm with hmk
        exact (extends_iff _ _).mp hx m b (by simp [restrictPartial_apply, hmk, hm]))
    exact htwo (f x) (hf ▸ Set.mem_range_self x) j k hjk hfj hfk l
  have hiter : ∀ (P : Finset (Fin n × Fin n)), (∀ p ∈ P, p.1 ≠ p.2) →
      ∀ (α : J → Option B), (∀ l : Fin n, Forces f α l true) → ∀ l : Fin n, Forces f
        (restrictPartial α {h : J | ∀ p ∈ P, h ∈ inputWindow f p.1 ∨ h ∈ inputWindow f p.2})
        l true := by
    intro P; induction P using Finset.induction_on with
    | empty =>
      intro _ α hF l
      have heq : restrictPartial α {h : J | ∀ p ∈ (∅ : Finset (Fin n × Fin n)),
          h ∈ inputWindow f p.1 ∨ h ∈ inputWindow f p.2} = α := by
        funext j; simp [restrictPartial_apply]
      rw [heq]; exact hF l
    | @insert p P' _ ih =>
      intro hne α hF l
      have hF'' := hstep _ (ih (fun q hq => hne q (Finset.mem_insert_of_mem hq)) α hF)
        p.1 p.2 (hne p (Finset.mem_insert_self p P')) l
      rw [restrictPartial_inter] at hF''
      have hset : {h : J | ∀ q ∈ P', h ∈ inputWindow f q.1 ∨ h ∈ inputWindow f q.2} ∩
          ((inputWindow f p.1 ∪ inputWindow f p.2 : Finset J) : Set J) =
          {h : J | ∀ q ∈ insert p P', h ∈ inputWindow f q.1 ∨ h ∈ inputWindow f q.2} := by
        ext h; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union,
          Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ q hq => hq.elim (fun he => he ▸ h2) (h1 q),
          fun h1 => ⟨fun q hq => h1 q (Or.inr hq), h1 p (Or.inl rfl)⟩⟩
      rwa [hset] at hF''
  rcases (hf.symm ▸ hall : (fun _ : Fin n => true) ∈ Set.range f) with ⟨x₀, hx₀⟩
  let α₀ : J → Option B := fun j => some (x₀ j)
  have hF₀ : ∀ l : Fin n, Forces f α₀ l true := fun l => (forces_iff _ _ _ _).mpr fun x hx => by
    have hxeq : x = x₀ := funext fun j => (extends_iff x α₀).mp hx j (x₀ j) rfl
    rw [hxeq, hx₀]
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  let E : Set J := {h : J | ∀ p ∈ P, h ∈ inputWindow f p.1 ∨ h ∈ inputWindow f p.2}
  have hFi := Forces.of_restrict_inputWindow
    (hiter P (fun p hp => (Finset.mem_filter.mp hp).2) α₀ hF₀ i)
  rw [restrictPartial_inter] at hFi
  have hne_inter : (E ∩ (inputWindow f i : Set J)).Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
    rcases hfalse i with ⟨y, hyL, hyi⟩; rcases (hf.symm ▸ hyL : y ∈ Set.range f) with ⟨x, hx⟩
    have hxt := (forces_iff _ _ _ _).mp hFi x ((extends_iff _ _).mpr fun j b hjb => by
      rw [hem, restrictPartial_apply] at hjb; simp at hjb)
    rw [hx, hyi] at hxt; exact Bool.noConfusion hxt
  rcases hne_inter with ⟨h, hhE, hhi⟩
  have hi_dw : i ∈ dualWindow f h := (mem_dualWindow_iff f h i).mpr hhi
  have hpair_dw : ∀ j k : Fin n, j ≠ k → j ∈ dualWindow f h ∨ k ∈ dualWindow f h := fun j k hjk =>
    by simpa [mem_dualWindow_iff] using hhE (j, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩)
  have hex_a : ∃ a : Fin n, a ≠ i ∧ Finset.univ.erase a ⊆ dualWindow f h := by
    by_cases hout : ∃ a : Fin n, a ∉ dualWindow f h
    · rcases hout with ⟨a, ha⟩
      exact ⟨a, fun hai => ha (hai ▸ hi_dw), fun b hb =>
        (hpair_dw b a (Finset.mem_erase.mp hb).1).resolve_right ha⟩
    · push Not at hout
      have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
      rcases exists_ne i with ⟨a, hai⟩; exact ⟨a, hai, fun b _ => hout b⟩
  rcases hex_a with ⟨a, hai, hsub⟩
  exact ⟨a, hai, (K.isRelLowerSet_faces (hK (dualWindow_mem_commComplex f ⟨i, hi_dw⟩))).2 hsub
    ⟨i, Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩⟩⟩

private theorem generates_twoMissing_oneOrAll {n : ℕ} (hn : 3 ≤ n) (allowZero : Bool)
    {a b : Fin n} (hab : a ≠ b) :
    Generates (twoMissingComplex a b)
      (if allowZero then zeroOneOrAllLang n else oneOrAllLang n) := by
  classical
  let C := {c : Fin n // c ≠ a ∧ c ≠ b}
  rcases exists_notMem_of_card_lt (S := ({a, b} : Finset (Fin n))) (by
    rw [Finset.card_pair hab, Fintype.card_fin]; omega) with ⟨c₀, hc₀⟩
  let c0 : C := ⟨c₀, fun h => hc₀ (by simp [h]), fun h => hc₀ (by simp [h])⟩
  let f : (Bool → Bool × Option C) → (Fin n → Bool) := fun x i =>
    if i = a then (x false).1
    else if i = b then (x true).1
    else match (x false).1, (x true).1 with
      | true, true => true
      | false, false =>
        match (x false).2 with
        | some c => decide (i = c.1)
        | none => if allowZero then false else decide (i = c0.1)
      | _, _ => false
  have hsing_mem : ∀ v : Fin n, (fun i : Fin n => decide (i = v)) ∈
      (if allowZero then zeroOneOrAllLang n else oneOrAllLang n) := fun v => by
    have hc : (Finset.univ.filter fun i : Fin n => i = v).card = 1 := by simp [Finset.filter_eq']
    cases allowZero <;> simp [hc]
  have hall_mem : (fun _ : Fin n => true) ∈
      (if allowZero then zeroOneOrAllLang n else oneOrAllLang n) := by cases allowZero <;> simp
  refine Generates.of_finite f ?_ ?_
  · rw [generatesFun_iff]; ext y; constructor
    · rintro ⟨x, rfl⟩
      cases hxf : (x false).1 <;> cases hxt : (x true).1
      · cases hx2 : (x false).2 with
        | some c =>
          suffices f x = fun i => decide (i = c.1) by rw [this]; exact hsing_mem c.1
          funext i; by_cases h1 : i = a <;> by_cases h2 : i = b <;>
            simp [f, hxf, hxt, hx2, h1, h2, Ne.symm c.2.1, Ne.symm c.2.2]
        | none =>
          cases allowZero
          · suffices f x = fun i => decide (i = c0.1) by rw [this]; exact hsing_mem c0.1
            funext i; by_cases h1 : i = a <;> by_cases h2 : i = b <;>
              simp [f, hxf, hxt, hx2, h1, h2, Ne.symm c0.2.1, Ne.symm c0.2.2]
          · suffices f x = fun _ => false by rw [this]; simp
            funext i; by_cases h1 : i = a <;> by_cases h2 : i = b <;>
              simp [f, hxf, hxt, hx2, h1, h2]
      · suffices f x = fun i => decide (i = b) by rw [this]; exact hsing_mem b
        funext i; by_cases h1 : i = a <;> by_cases h2 : i = b <;>
          simp [f, hxf, hxt, h1, h2, hab, Ne.symm hab]
      · suffices f x = fun i => decide (i = a) by rw [this]; exact hsing_mem a
        funext i; by_cases h1 : i = a <;> by_cases h2 : i = b <;>
          simp [f, hxf, hxt, h1, h2, Ne.symm hab]
      · suffices f x = fun _ => true by rw [this]; exact hall_mem
        funext i; by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp [f, hxf, hxt, h1, h2]
    · intro hy
      have hcases : (allowZero = true ∧ (Finset.univ.filter fun i => y i = true).card = 0) ∨
          (Finset.univ.filter fun i => y i = true).card = 1 ∨
          (Finset.univ.filter fun i => y i = true).card = n := by cases allowZero <;> simp_all
      rcases hcases with ⟨haZ, h0⟩ | h1 | hn_eq
      · refine ⟨fun _ => (false, none), funext fun i => ?_⟩
        have hy0 : y i = false := by
          cases h : y i with
          | false => rfl
          | true =>
            have hpos : 0 < (Finset.univ.filter fun j => y j = true).card :=
              Finset.card_pos.mpr ⟨i, by simp [h]⟩
            omega
        rw [hy0]; by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp [f, haZ, h1, h2]
      · rcases Finset.card_eq_one.mp h1 with ⟨v, hv⟩
        have hyv : ∀ i, y i = decide (i = v) := fun i => by
          by_cases hiv : i = v
          · subst hiv; simpa using (hv ▸ Finset.mem_singleton_self i :
              i ∈ Finset.univ.filter fun j => y j = true)
          · cases h : y i with
            | false => simp [hiv]
            | true =>
              have : i ∈ ({v} : Finset (Fin n)) := hv ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              exact absurd (Finset.mem_singleton.mp this) hiv
        by_cases hva : v = a
        · subst hva
          refine ⟨fun j => if j then (false, none) else (true, none), funext fun i => ?_⟩
          rw [hyv i]; by_cases h1 : i = v <;> by_cases h2 : i = b <;> simp [f, h1, h2, Ne.symm hab]
        · by_cases hvb : v = b
          · subst hvb
            refine ⟨fun j => if j then (true, none) else (false, none), funext fun i => ?_⟩
            rw [hyv i]; by_cases h1 : i = a <;> by_cases h2 : i = v <;>
              simp [f, h1, h2, hab, Ne.symm hab]
          · refine ⟨fun _ => (false, some ⟨v, hva, hvb⟩), funext fun i => ?_⟩
            rw [hyv i]; by_cases h1 : i = a <;> by_cases h2 : i = b <;>
              simp [f, h1, h2, Ne.symm hva, Ne.symm hvb]
      · have hfeq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun j => y j = true) _)
          (by rw [Finset.card_univ, Fintype.card_fin, hn_eq])
        refine ⟨fun _ => (true, none), funext fun i => ?_⟩
        have hyi : y i = true := by
          simpa using (hfeq.symm ▸ Finset.mem_univ i : i ∈ Finset.univ.filter fun j => y j = true)
        rw [hyi]; by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp [f, h1, h2]
  · intro _; rw [commComplex_le_iff]; intro j hjne
    rw [mem_twoMissingComplex_iff hab]; refine ⟨hjne, fun ⟨ha, hb⟩ => ?_⟩
    cases j
    · rw [mem_dualWindow_iff, mem_inputWindow_iff_exists_diff] at hb
      rcases hb with ⟨x, y, hxy, hne⟩
      apply hne; dsimp only [f]; simp [Ne.symm hab, hxy true (by decide)]
    · rw [mem_dualWindow_iff, mem_inputWindow_iff_exists_diff] at ha
      rcases ha with ⟨x, y, hxy, hne⟩
      apply hne; dsimp only [f]; simp [hxy false (by decide)]

private theorem twoMissingComplex_symm {I : Type*} (a b : I) :
    twoMissingComplex a b = twoMissingComplex b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · refine SetLike.ext fun S => ?_
    rw [mem_twoMissingComplex_iff hab, mem_twoMissingComplex_iff (Ne.symm hab)]; tauto

private theorem minimalGen_of_two_implies_all {n : ℕ} (hn : 3 ≤ n) (allowZero : Bool)
    (K : PreAbstractSimplicialComplex (Fin n)) :
    MinimalGen K (if allowZero then zeroOneOrAllLang n else oneOrAllLang n) ↔
      ∃ a b : Fin n, a ≠ b ∧ K = twoMissingComplex a b := by
  let L := if allowZero then zeroOneOrAllLang n else oneOrAllLang n
  have hall : (fun _ : Fin n => true) ∈ L := by cases allowZero <;> simp [L]
  have hsing : ∀ i : Fin n, (fun j : Fin n => decide (j = i)) ∈ L := fun i => by
    have hc : (Finset.univ.filter fun j : Fin n => j = i).card = 1 := by simp [Finset.filter_eq']
    cases allowZero <;> simp [L, hc]
  have hfalse : ∀ i : Fin n, ∃ x ∈ L, x i = false := fun i => by
    have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    rcases exists_ne i with ⟨j, hji⟩
    exact ⟨fun k => decide (k = j), hsing j, by simp [Ne.symm hji]⟩
  have htwo : ∀ x ∈ L, ∀ j k : Fin n, j ≠ k → x j = true → x k = true → ∀ l, x l = true := by
    intro x hx j k hjk hxj hxk l
    have hge2 : 2 ≤ (Finset.univ.filter fun i => x i = true).card := by
      have hsub : ({j, k} : Finset (Fin n)) ⊆ Finset.univ.filter fun i => x i = true := by
        intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
        · simp [hxj]
        · simp [Finset.mem_singleton.mp ha', hxk]
      calc 2 = ({j, k} : Finset (Fin n)).card := (Finset.card_pair hjk).symm
        _ ≤ (Finset.univ.filter fun i => x i = true).card := Finset.card_le_card hsub
    have hn_eq : (Finset.univ.filter fun i => x i = true).card = n := by
      cases allowZero with
      | false =>
        have hx' : x ∈ oneOrAllLang n := hx
        rcases hx' with h1 | hn_eq <;> omega
      | true =>
        have hx' : x ∈ zeroOneOrAllLang n := hx
        rcases hx' with h0 | h1 | hn_eq <;> omega
    have hfeq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun i => x i = true) _)
      (by rw [Finset.card_univ, Fintype.card_fin, hn_eq])
    have : l ∈ Finset.univ.filter fun i => x i = true := by rw [hfeq]; exact Finset.mem_univ l
    simpa using this
  have hcontains : ∀ C : PreAbstractSimplicialComplex (Fin n), Generates C L →
      ∃ a b : Fin n, a ≠ b ∧ twoMissingComplex a b ≤ C := fun C hgen => by
    rcases exists_erase_mem_of_two_implies_all (by omega) hgen hall hfalse htwo ⟨0, by omega⟩
      with ⟨a, _, haK⟩
    rcases exists_erase_mem_of_two_implies_all (by omega) hgen hall hfalse htwo a
      with ⟨b, hba, hbK⟩
    refine ⟨a, b, Ne.symm hba, fun S hS => ?_⟩
    rcases (mem_twoMissingComplex_iff (Ne.symm hba) S).mp hS with ⟨hSne, hnot⟩
    by_cases haS : a ∈ S
    · have hbS : b ∉ S := fun hb => hnot ⟨haS, hb⟩
      exact (C.isRelLowerSet_faces hbK).2 (fun x hx => Finset.mem_erase.mpr
        ⟨fun h => hbS (h ▸ hx), Finset.mem_univ x⟩) hSne
    · exact (C.isRelLowerSet_faces haK).2 (fun x hx => Finset.mem_erase.mpr
        ⟨fun h => haS (h ▸ hx), Finset.mem_univ x⟩) hSne
  change MinimalGen K L ↔ _
  rw [minimalGen_iff]
  constructor
  · rintro ⟨hgen, hmin⟩
    rcases hcontains K hgen with ⟨a, b, hab, hle⟩
    exact ⟨a, b, hab, (hmin _ (generates_twoMissing_oneOrAll hn allowZero hab) hle).symm⟩
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨generates_twoMissing_oneOrAll hn allowZero hab, fun K' hgen' hle => ?_⟩
    rcases hcontains K' hgen' with ⟨a', b', ha'b', hle'⟩
    have hpair_not : ({a, b} : Finset (Fin n)) ∉ twoMissingComplex a' b' := fun h =>
      ((mem_twoMissingComplex_iff hab _).mp (hle (hle' h))).2 ⟨by simp, by simp⟩
    have hboth : a' ∈ ({a, b} : Finset (Fin n)) ∧ b' ∈ ({a, b} : Finset (Fin n)) := by
      by_contra hnot
      exact hpair_not ((mem_twoMissingComplex_iff ha'b' _).mpr ⟨Finset.insert_nonempty a {b}, hnot⟩)
    have heq_ab : twoMissingComplex a' b' = twoMissingComplex a b := by
      rcases Finset.mem_insert.mp hboth.1 with rfl | h1
      · rcases Finset.mem_insert.mp hboth.2 with h2 | h2
        · exact absurd h2.symm ha'b'
        · rw [Finset.mem_singleton.mp h2]
      · have ha' : a' = b := Finset.mem_singleton.mp h1
        rcases Finset.mem_insert.mp hboth.2 with h2 | h2
        · rw [ha', h2]; exact twoMissingComplex_symm b a
        · exact absurd (ha'.trans (Finset.mem_singleton.mp h2).symm) ha'b'
    exact le_antisymm hle (heq_ab ▸ hle')

/-- For `3 ≤ n`, the minimal complexes generating `oneOrAllLang n` are precisely the complexes
`twoMissingComplex a b` for distinct `a, b : Fin n`. -/
theorem minimalGen_oneOrAllLang_iff {n : ℕ} (hn : 3 ≤ n)
    (K : PreAbstractSimplicialComplex (Fin n)) :
    MinimalGen K (oneOrAllLang n) ↔ ∃ a b : Fin n, a ≠ b ∧ K = twoMissingComplex a b :=
  minimalGen_of_two_implies_all hn false K

/-- For `3 ≤ n`, the minimal complexes generating `zeroOneOrAllLang n` are likewise precisely the
complexes `twoMissingComplex a b` for distinct `a, b : Fin n`. -/
theorem minimalGen_zeroOneOrAllLang_iff {n : ℕ} (hn : 3 ≤ n)
    (K : PreAbstractSimplicialComplex (Fin n)) :
    MinimalGen K (zeroOneOrAllLang n) ↔ ∃ a b : Fin n, a ≠ b ∧ K = twoMissingComplex a b :=
  minimalGen_of_two_implies_all hn true K

end OneOrAll

end Papers.arxiv_2511_21226
end
