module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Lucchini, "Finite groups with
   regular subgroup graph", arXiv:2504.11480, https://arxiv.org/abs/2504.11480. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Algebra.Group.Subgroup.Cover

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Atoms

/-!
# The Subgroup Graph and Degree Functions

Foundational definitions and basic lattice/graph identities for the subgroup graph
$\Gamma(G) = \mathrm{hasse}(\mathrm{Subgroup}(G))$ of a finite group $G$:

1. **Adjacency**: `SimpleGraph.hasse (Subgroup G)` joins $H_1, H_2 \le G$ iff one is a maximal
   subgroup of the other (`H₁ ⋖ H₂ ∨ H₂ ⋖ H₁`).
2. **Degree decomposition**: $\delta(H) = \delta_1(H) + \delta_2(H)$, where $\delta_1(H)$ counts
   maximal subgroups of $H$ and $\delta_2(H)$ counts subgroups of $G$ containing $H$ as a maximal
   subgroup.
3. **Minimal subgroups**: $\mathcal{A}_p$ (subgroups of order $p$), $\mathcal{A}$ (atoms of
   `Subgroup G`), $\alpha_p = |\mathcal{A}_p|$, $\alpha = |\mathcal{A}| = \sum_p \alpha_p$,
   and $\delta(\{1\}) = \alpha$.
4. **Regularity**: `IsRegularSubgroupGraph G` and bridges to `SimpleGraph.IsRegular` and
   `SimpleGraph.IsRegularOfDegree`.

## Main declarations

- `Papers.arxiv_2504_11480.subgroupGraph`: the Hasse diagram `SimpleGraph.hasse (Subgroup G)`.
- `Papers.arxiv_2504_11480.delta`, `Papers.arxiv_2504_11480.delta₁`,
  `Papers.arxiv_2504_11480.delta₂`, `Papers.arxiv_2504_11480.delta_eq_delta₁_add_delta₂`.
- `Papers.arxiv_2504_11480.minimalSubgroupsOfPrime`,
  `Papers.arxiv_2504_11480.minimalSubgroups`, `Papers.arxiv_2504_11480.alphaP`,
  `Papers.arxiv_2504_11480.alpha`, `Papers.arxiv_2504_11480.delta_bot_eq_alpha`,
  `Papers.arxiv_2504_11480.alpha_eq_sum_alphaP`.
- `Papers.arxiv_2504_11480.IsRegularSubgroupGraph`,
  `Papers.arxiv_2504_11480.isRegularSubgroupGraph_iff_forall_delta_eq_alpha`,
  `Papers.arxiv_2504_11480.isRegularSubgroupGraph_iff_isRegular`.

## Source correspondence

`main.tex` (`arXiv:2504.11480`):
- `main.tex:134-135`: definition of the subgroup graph $L(G)$ / $\Gamma(G)$.
- `main.tex:147`: $\delta(H)$, $\delta_1(H)$, $\delta_2(H)$, and
  $\delta(H) = \delta_1(H) + \delta_2(H)$.
- `main.tex:151-153`: $\mathcal{A}_p$, $\mathcal{A}$, $\alpha_p$, $\alpha = \delta(\{1\})$, and
  regularity $\delta(H) = \alpha$ for all $H \le G$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11480

open Subgroup

section SubgroupGraphDefs

variable (G : Type*) [Group G]

/-- The **subgroup graph** $\Gamma(G)$ (or $L(G)$) of $G$, realized as the Hasse diagram
`SimpleGraph.hasse (Subgroup G)` on the subgroup lattice of $G$. -/
abbrev subgroupGraph : SimpleGraph (Subgroup G) :=
  SimpleGraph.hasse (Subgroup G)

/-- The **degree** $\delta(H)$ of a subgroup $H \le G$ in $\Gamma(G)$, defined as the cardinality
of its neighbor set in `SimpleGraph.hasse (Subgroup G)`. -/
noncomputable def delta (H : Subgroup G) : ℕ :=
  Nat.card ((SimpleGraph.hasse (Subgroup G)).neighborSet H)

/-- The **lower degree** $\delta_1(H)$ of $H \le G$: the number of maximal proper subgroups of
$H$. -/
noncomputable def delta₁ (H : Subgroup G) : ℕ :=
  Nat.card {K : Subgroup G // K ⋖ H}

/-- The **upper degree** $\delta_2(H)$ of $H \le G$: the number of subgroups $K \le G$ containing
$H$ as a maximal subgroup. -/
noncomputable def delta₂ (H : Subgroup G) : ℕ :=
  Nat.card {K : Subgroup G // H ⋖ K}

/-- The set $\mathcal{A}_p$ of subgroups of $G$ of order $p$. -/
def minimalSubgroupsOfPrime (p : ℕ) : Set (Subgroup G) :=
  {A : Subgroup G | Nat.card A = p}

/-- The set $\mathcal{A}$ of minimal (atomic) subgroups of $G$. -/
def minimalSubgroups : Set (Subgroup G) :=
  {A : Subgroup G | IsAtom A}

/-- The count $\alpha_p = |\mathcal{A}_p|$ of subgroups of $G$ of order $p$. -/
noncomputable def alphaP (p : ℕ) : ℕ :=
  Nat.card {A : Subgroup G // Nat.card A = p}

/-- The total count $\alpha = |\mathcal{A}|$ of minimal subgroups of $G$. -/
noncomputable def alpha : ℕ :=
  Nat.card {A : Subgroup G // IsAtom A}

/-- Regularity of the subgroup graph $\Gamma(G)$: every subgroup of $G$ has the same degree in
$\Gamma(G)$. -/
def IsRegularSubgroupGraph : Prop :=
  ∃ d : ℕ, ∀ H : Subgroup G, delta G H = d

end SubgroupGraphDefs

section BasicAPI

variable {G : Type*} [Group G]

theorem delta_def (H : Subgroup G) :
    delta G H = Nat.card ((SimpleGraph.hasse (Subgroup G)).neighborSet H) := by rfl

theorem delta₁_def (H : Subgroup G) :
    delta₁ G H = Nat.card {K : Subgroup G // K ⋖ H} := by rfl

theorem delta₂_def (H : Subgroup G) :
    delta₂ G H = Nat.card {K : Subgroup G // H ⋖ K} := by rfl

theorem minimalSubgroupsOfPrime_def (p : ℕ) :
    minimalSubgroupsOfPrime G p = {A : Subgroup G | Nat.card A = p} := by rfl

@[simp, grind =]
theorem mem_minimalSubgroupsOfPrime_iff {p : ℕ} {A : Subgroup G} :
    A ∈ minimalSubgroupsOfPrime G p ↔ Nat.card A = p := by rfl

theorem minimalSubgroups_def :
    minimalSubgroups G = {A : Subgroup G | IsAtom A} := by rfl

@[simp, grind =]
theorem mem_minimalSubgroups_iff {A : Subgroup G} :
    A ∈ minimalSubgroups G ↔ IsAtom A := by rfl

theorem alphaP_def (p : ℕ) :
    alphaP G p = Nat.card {A : Subgroup G // Nat.card A = p} := by rfl

theorem alpha_def :
    alpha G = Nat.card {A : Subgroup G // IsAtom A} := by rfl

theorem isRegularSubgroupGraph_def :
    IsRegularSubgroupGraph G ↔ ∃ d : ℕ, ∀ H : Subgroup G, delta G H = d := by rfl

@[simp, grind =]
theorem isRegularSubgroupGraph_iff :
    IsRegularSubgroupGraph G ↔ ∃ d : ℕ, ∀ H : Subgroup G, delta G H = d := by rfl

/-- Adjacency in `SimpleGraph.hasse (Subgroup G)` holds iff one subgroup covers the other. -/
theorem subgroupGraph_adj_iff (H₁ H₂ : Subgroup G) :
    (SimpleGraph.hasse (Subgroup G)).Adj H₁ H₂ ↔ H₁ ⋖ H₂ ∨ H₂ ⋖ H₁ :=
  SimpleGraph.hasse_adj

/-- Elementary lattice formulation of adjacency in $\Gamma(G)$: $H_1$ and $H_2$ are adjacent iff
one is strictly contained in the other with no strictly intermediate subgroup. -/
theorem subgroupGraph_adj_iff_no_intermediate (H₁ H₂ : Subgroup G) :
    (SimpleGraph.hasse (Subgroup G)).Adj H₁ H₂ ↔
      (H₁ < H₂ ∧ ∀ K : Subgroup G, ¬ (H₁ < K ∧ K < H₂)) ∨
        (H₂ < H₁ ∧ ∀ K : Subgroup G, ¬ (H₂ < K ∧ K < H₁)) := by
  simp only [SimpleGraph.hasse_adj, covBy_iff_lt_and_eq_or_eq]
  constructor <;> rintro (⟨hlt, h⟩ | ⟨hlt, h⟩)
  · left
    exact ⟨hlt, fun K ⟨h₁, h₂⟩ ↦ by
      rcases h K h₁.le h₂.le with rfl | rfl <;> exact lt_irrefl _ ‹_›⟩
  · right
    exact ⟨hlt, fun K ⟨h₁, h₂⟩ ↦ by
      rcases h K h₁.le h₂.le with rfl | rfl <;> exact lt_irrefl _ ‹_›⟩
  · left
    refine ⟨hlt, fun K h₁ h₂ ↦ ?_⟩
    by_contra hne
    push Not at hne
    exact h K ⟨lt_of_le_of_ne h₁ (Ne.symm hne.1), lt_of_le_of_ne h₂ hne.2⟩
  · right
    refine ⟨hlt, fun K h₁ h₂ ↦ ?_⟩
    by_contra hne
    push Not at hne
    exact h K ⟨lt_of_le_of_ne h₁ (Ne.symm hne.1), lt_of_le_of_ne h₂ hne.2⟩

/-- Adjacency in $\Gamma(G)$ in terms of maximal subgroups (`IsCoatom (H₁.subgroupOf H₂)`). -/
theorem subgroupGraph_adj_iff_isCoatom (H₁ H₂ : Subgroup G) :
    (SimpleGraph.hasse (Subgroup G)).Adj H₁ H₂ ↔
      (H₁ ≤ H₂ ∧ IsCoatom (H₁.subgroupOf H₂)) ∨
        (H₂ ≤ H₁ ∧ IsCoatom (H₂.subgroupOf H₁)) := by
  rw [SimpleGraph.hasse_adj]
  refine or_congr ⟨fun h ↦ ⟨h.le, h.isCoatom_subgroupOf⟩, fun h ↦ ?_⟩
    ⟨fun h ↦ ⟨h.le, h.isCoatom_subgroupOf⟩, fun h ↦ ?_⟩
  · exact (Subgroup.covBy_iff_isCoatom_subgroupOf h.1).mpr h.2
  · exact (Subgroup.covBy_iff_isCoatom_subgroupOf h.1).mpr h.2

/-- When `(SimpleGraph.hasse (Subgroup G)).LocallyFinite` is available, `delta G H` coincides
with `SimpleGraph.degree`. -/
theorem delta_eq_degree [(SimpleGraph.hasse (Subgroup G)).LocallyFinite] (H : Subgroup G) :
    delta G H = (SimpleGraph.hasse (Subgroup G)).degree H := by
  rw [delta_def, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

/-- Equivalence between `IsRegularSubgroupGraph G` and `SimpleGraph.IsRegular` on the Hasse
diagram of `Subgroup G` when `LocallyFinite` holds. -/
theorem isRegularSubgroupGraph_iff_isRegular
    [(SimpleGraph.hasse (Subgroup G)).LocallyFinite] :
    IsRegularSubgroupGraph G ↔ (SimpleGraph.hasse (Subgroup G)).IsRegular := by
  simp only [isRegularSubgroupGraph_iff, SimpleGraph.isRegular_iff,
    SimpleGraph.IsRegularOfDegree]
  constructor <;> rintro ⟨d, hd⟩ <;> exact ⟨d, fun H ↦ by
    have := hd H
    rw [delta_eq_degree] at *
    exact this⟩

/-- Equivalence between `IsRegularSubgroupGraph G` and existence of `d` with
`(SimpleGraph.hasse (Subgroup G)).IsRegularOfDegree d`. -/
theorem isRegularSubgroupGraph_iff_exists_isRegularOfDegree
    [(SimpleGraph.hasse (Subgroup G)).LocallyFinite] :
    IsRegularSubgroupGraph G ↔
      ∃ d : ℕ, (SimpleGraph.hasse (Subgroup G)).IsRegularOfDegree d := by
  rw [isRegularSubgroupGraph_iff_isRegular, SimpleGraph.isRegular_iff]

/-- If $H \le K$ and `[K : H]` (i.e. `(H.subgroupOf K).index`) is prime, then $K$ covers $H$ in
`Subgroup G`. -/
theorem covBy_of_le_of_prime_index_subgroupOf {H K : Subgroup G} (hHK : H ≤ K)
    (hp : (H.subgroupOf K).index.Prime) : H ⋖ K :=
  (Subgroup.covBy_iff_isCoatom_subgroupOf hHK).mpr (Subgroup.isCoatom_of_index_prime hp)

/-- $\delta(H) = \delta_1(H) + \delta_2(H)$ for every subgroup $H$ of a finite group $G$. -/
theorem delta_eq_delta₁_add_delta₂ [Finite G] (H : Subgroup G) :
    delta G H = delta₁ G H + delta₂ G H := by
  classical
  have e : (SimpleGraph.hasse (Subgroup G)).neighborSet H ≃
      {K : Subgroup G // K ⋖ H} ⊕ {K : Subgroup G // H ⋖ K} :=
    { toFun := fun ⟨K, hK⟩ ↦
        if h : K ⋖ H then Sum.inl ⟨K, h⟩
        else Sum.inr ⟨K, by
          have hadj : H ⋖ K ∨ K ⋖ H := (SimpleGraph.hasse_adj).mp hK
          exact hadj.resolve_right h⟩
      invFun := Sum.elim (fun ⟨K, hK⟩ ↦ ⟨K, (SimpleGraph.hasse_adj).mpr (Or.inr hK)⟩)
        (fun ⟨K, hK⟩ ↦ ⟨K, (SimpleGraph.hasse_adj).mpr (Or.inl hK)⟩)
      left_inv := fun ⟨K, hK⟩ ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := by
        rintro (⟨K, hK⟩ | ⟨K, hK⟩)
        · simp [hK]
        · have hnot : ¬ K ⋖ H := fun hKH ↦ lt_asymm hK.lt hKH.lt
          simp [hnot] }
  rw [delta_def, delta₁_def, delta₂_def, Nat.card_congr e, Nat.card_sum]

private lemma subgroupOf_map_subtype_eq (H : Subgroup G) (M : Subgroup H) :
    (M.map H.subtype).subgroupOf H = M := by
  ext ⟨x, hx⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hyM, hyx⟩ ↦ by subst hyx; exact hyM, fun hxM ↦ ⟨x, hx, hxM, rfl⟩⟩

/-- $\delta_1(H)$ equals the number of maximal proper subgroups (coatoms) of `H` viewed as a
group. -/
theorem delta₁_eq_natCard_isCoatom (H : Subgroup G) :
    delta₁ G H = Nat.card {M : Subgroup H | IsCoatom M} := by
  let e : {K : Subgroup G // K ⋖ H} ≃ {M : Subgroup H | IsCoatom M} :=
    { toFun := fun ⟨K, hKH⟩ ↦ ⟨K.subgroupOf H, hKH.isCoatom_subgroupOf⟩
      invFun := fun ⟨M, hM⟩ ↦
        ⟨M.map H.subtype, by
          have hle : M.map H.subtype ≤ H := Subgroup.map_subtype_le M
          rw [Subgroup.covBy_iff_isCoatom_subgroupOf hle, subgroupOf_map_subtype_eq]
          exact hM⟩
      left_inv := fun ⟨K, hKH⟩ ↦ by
        ext x
        simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_subgroupOf,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hxK⟩ ↦ hxK, fun hxK ↦ ⟨hKH.le hxK, hxK⟩⟩
      right_inv := fun ⟨M, _⟩ ↦ by
        ext1
        exact subgroupOf_map_subtype_eq H M }
  rw [delta₁_def, Nat.card_congr e]

/-- The trivial subgroup has no maximal subgroups: $\delta_1(\{1\}) = 0$. -/
theorem delta₁_bot : delta₁ G ⊥ = 0 := by
  rw [delta₁_def]
  have : IsEmpty {K : Subgroup G // K ⋖ ⊥} := ⟨fun ⟨K, hK⟩ ↦ not_lt_of_ge bot_le hK.lt⟩
  exact Nat.card_of_isEmpty

/-- The whole group has no proper overgroups: $\delta_2(G) = 0$. -/
theorem delta₂_top : delta₂ G ⊤ = 0 := by
  rw [delta₂_def]
  have : IsEmpty {K : Subgroup G // ⊤ ⋖ K} := ⟨fun ⟨K, hK⟩ ↦ not_lt_of_ge le_top hK.lt⟩
  exact Nat.card_of_isEmpty

/-- Any nontrivial finite group has a maximal subgroup ($\delta_1(H) > 0$). -/
theorem delta₁_pos_of_ne_bot [Finite G] {H : Subgroup G} (hH : H ≠ ⊥) :
    0 < delta₁ G H := by
  rw [delta₁_eq_natCard_isCoatom]
  obtain ⟨x, hxH, hx1⟩ : ∃ x ∈ H, x ≠ (1 : G) := by
    by_contra hall
    push Not at hall
    apply hH
    ext y
    exact ⟨fun hy ↦ Subgroup.mem_bot.mpr (hall y hy), fun hy ↦ (Subgroup.mem_bot.mp hy) ▸ H.one_mem⟩
  have hnt : Nontrivial H := ⟨⟨⟨x, hxH⟩, 1, fun h ↦ hx1 (congrArg Subtype.val h)⟩⟩
  have hwgt : WellFoundedGT (Subgroup H) := Finite.to_wellFoundedGT
  have ⟨M, _, hM⟩ := exists_le_covBy_of_lt (α := Subgroup H) bot_lt_top
  have hMco : IsCoatom M := covBy_top_iff.mp hM
  exact Nat.card_pos_iff.mpr ⟨⟨M, hMco⟩, inferInstance⟩

/-- In a finite group, $\delta_1(H) = 0$ implies $H = \{1\}$. -/
theorem eq_bot_of_delta₁_eq_zero [Finite G] {H : Subgroup G} (h : delta₁ G H = 0) :
    H = ⊥ := by
  by_contra hne
  exact (delta₁_pos_of_ne_bot hne).ne' h

/-- Every minimal subgroup of a finite group is cyclic of prime order. -/
theorem isCyclic_and_prime_natCard_of_isAtom [Finite G] {A : Subgroup G} (hA : IsAtom A) :
    IsCyclic A ∧ (Nat.card A).Prime := by
  have hne : A ≠ ⊥ := hA.ne_bot
  obtain ⟨x, hxA, hx1⟩ : ∃ x ∈ A, x ≠ (1 : G) := by
    by_contra hall
    push Not at hall
    apply hne
    ext y
    exact ⟨fun hy ↦ Subgroup.mem_bot.mpr (hall y hy), fun hy ↦ (Subgroup.mem_bot.mp hy) ▸ A.one_mem⟩
  have hfin : IsOfFinOrder x := isOfFinOrder_of_finite x
  have hord_gt : 1 < orderOf x :=
    Nat.lt_of_le_of_ne hfin.orderOf_pos (Ne.symm (orderOf_eq_one_iff.not.mpr hx1))
  let p := (orderOf x).minFac
  have hp : p.Prime := Nat.minFac_prime hord_gt.ne'
  let y := x ^ (orderOf x / p)
  have hy_ord : orderOf y = p := by
    dsimp [y]
    rw [orderOf_pow' x (Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero,
      Nat.le_of_dvd hfin.orderOf_pos (Nat.minFac_dvd _)⟩)]
    have hdvd : orderOf x / p ∣ orderOf x := Nat.div_dvd_of_dvd (Nat.minFac_dvd _)
    rw [Nat.gcd_eq_right hdvd, Nat.div_div_self (Nat.minFac_dvd _) hfin.orderOf_pos.ne']
  have hle : zpowers y ≤ A := zpowers_le.mpr (A.pow_mem hxA _)
  have hne_bot : zpowers y ≠ ⊥ := by
    intro hbot
    have hy1 : y = 1 := zpowers_eq_bot.mp hbot
    rw [hy1, orderOf_one] at hy_ord
    exact hp.ne_one hy_ord.symm
  have heq : zpowers y = A := (hA.le_iff_eq hne_bot).mp hle
  refine ⟨?_, ?_⟩
  · rw [← heq]
    exact isCyclic_zpowers y
  · rw [← heq, Nat.card_zpowers, hy_ord]
    exact hp

/-- In a finite group, a subgroup is minimal (an atom of `Subgroup G`) iff its order is prime. -/
theorem isAtom_iff_prime_natCard [Finite G] {A : Subgroup G} :
    IsAtom A ↔ (Nat.card A).Prime := by
  refine ⟨fun hA ↦ (isCyclic_and_prime_natCard_of_isAtom hA).2, fun hp ↦ ?_⟩
  refine ⟨fun hbot ↦ ?_, fun B hBA ↦ ?_⟩
  · rw [hbot, Subgroup.card_bot] at hp
    exact Nat.not_prime_one hp
  · by_cases hB : B = ⊥
    · exact hB
    · exfalso
      have hdvd : Nat.card B ∣ Nat.card A := Subgroup.card_dvd_of_le hBA.le
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hcard
      · exact hB (Subgroup.card_eq_one.mp h1)
      · exact hBA.ne (Subgroup.eq_of_le_of_card_ge hBA.le hcard.ge)

/-- Every subgroup of prime order is cyclic. -/
theorem isCyclic_of_prime_natCard {A : Subgroup G} (hp : (Nat.card A).Prime) :
    IsCyclic A := by
  have hfin : Finite A := Nat.finite_of_card_ne_zero hp.ne_zero
  have hfact : Fact (Nat.card A).Prime := ⟨hp⟩
  exact isCyclic_of_prime_card rfl

/-- In any group $G$, any subgroup of order $2$ has equal normalizer and centralizer. -/
theorem normalizer_eq_centralizer_of_natCard_eq_two {A : Subgroup G} (hA : Nat.card A = 2) :
    Subgroup.normalizer (A : Set G) = Subgroup.centralizer (A : Set G) := by
  refine le_antisymm ?_ (Subgroup.centralizer_le_normalizer (A : Set G))
  intro g hg x hx
  rw [Subgroup.mem_normalizer_iff] at hg
  have hgx_mem : g * x * g⁻¹ ∈ A := (hg x).mp hx
  rcases eq_or_ne x 1 with rfl | hx1
  · simp
  · have hA_fin : Finite A := Nat.finite_of_card_ne_zero (by omega)
    let _ := Fintype.ofFinite A
    have hsub : ∀ y : G, y ∈ A → y = 1 ∨ y = x := by
      intro y hy
      by_contra hnot
      push Not at hnot
      let f : Fin 3 → A := fun i ↦ match i with
        | 0 => ⟨1, A.one_mem⟩
        | 1 => ⟨x, hx⟩
        | 2 => ⟨y, hy⟩
      have hinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp [f] at hij
        · rfl
        · exact False.elim (hx1 (congrArg Subtype.val hij).symm)
        · exact False.elim (hnot.1 (congrArg Subtype.val hij).symm)
        · exact False.elim (hx1 (congrArg Subtype.val hij))
        · rfl
        · exact False.elim (hnot.2 (congrArg Subtype.val hij).symm)
        · exact False.elim (hnot.1 (congrArg Subtype.val hij))
        · exact False.elim (hnot.2 (congrArg Subtype.val hij))
        · rfl
      have hle := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hA] at hle
      omega
    rcases hsub _ hgx_mem with h1 | heq
    · exfalso
      have : x = 1 := by
        calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := by rw [h1]
          _ = 1 := by group
      exact hx1 this
    · calc x * g = (g * x * g⁻¹) * g := by rw [heq]
        _ = g * x := by group

/-- $\delta(\{1\}) = \alpha$ in any finite group $G$. -/
theorem delta_bot_eq_alpha [Finite G] : delta G ⊥ = alpha G := by
  rw [delta_eq_delta₁_add_delta₂, delta₁_bot, zero_add, delta₂_def, alpha_def]
  exact Nat.card_congr
    { toFun := fun ⟨A, hA⟩ ↦ ⟨A, bot_covBy_iff.mp hA⟩
      invFun := fun ⟨A, hA⟩ ↦ ⟨A, bot_covBy_iff.mpr hA⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- The minimal subgroups of a finite group $G$ partition into the sets $\mathcal{A}_p$ over
primes $p \mid |G|$. -/
theorem minimalSubgroups_eq_biUnion [Finite G] :
    minimalSubgroups G = ⋃ p ∈ (Nat.card G).primeFactors, minimalSubgroupsOfPrime G p := by
  ext A
  simp only [mem_minimalSubgroups_iff, Set.mem_iUnion, mem_minimalSubgroupsOfPrime_iff,
    Nat.mem_primeFactors, ne_eq]
  constructor
  · intro hA
    have hp := isAtom_iff_prime_natCard.mp hA
    exact ⟨Nat.card A, ⟨hp, Subgroup.card_subgroup_dvd_card A, Nat.card_pos.ne'⟩, rfl⟩
  · rintro ⟨p, ⟨hp, -, -⟩, rfl⟩
    exact isAtom_iff_prime_natCard.mpr hp

/-- $\alpha = \sum_{p \mid |G|} \alpha_p$ for every finite group $G$. -/
theorem alpha_eq_sum_alphaP [Finite G] :
    alpha G = ∑ p ∈ (Nat.card G).primeFactors, alphaP G p := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  have hpart : (Finset.univ.filter fun A : Subgroup G ↦ IsAtom A) =
      (Nat.card G).primeFactors.biUnion
        (fun p ↦ Finset.univ.filter fun A : Subgroup G ↦ Nat.card A = p) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Nat.mem_primeFactors, ne_eq, isAtom_iff_prime_natCard]
    exact ⟨fun hp ↦ ⟨Nat.card A, ⟨hp, Subgroup.card_subgroup_dvd_card A, Nat.card_pos.ne'⟩, rfl⟩,
      fun ⟨_, ⟨hp, _, _⟩, hAp⟩ ↦ hAp ▸ hp⟩
  have hdisj : Set.PairwiseDisjoint (↑(Nat.card G).primeFactors : Set ℕ)
      (fun p ↦ Finset.univ.filter fun A : Subgroup G ↦ Nat.card A = p) := by
    intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro A hAp hAq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hAp hAq
    exact hpq (hAp.symm.trans hAq)
  rw [alpha_def, Nat.card_eq_fintype_card, Fintype.card_subtype, hpart,
    Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [alphaP_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A finite group $G$ has regular subgroup graph iff $\delta(H) = \alpha$ for every subgroup
$H \le G$. -/
theorem isRegularSubgroupGraph_iff_forall_delta_eq_alpha [Finite G] :
    IsRegularSubgroupGraph G ↔ ∀ H : Subgroup G, delta G H = alpha G := by
  refine ⟨fun ⟨d, hd⟩ H ↦ ?_, fun h ↦ ⟨alpha G, h⟩⟩
  rw [hd H, ← hd ⊥, delta_bot_eq_alpha]

end BasicAPI

end Papers.arxiv_2504_11480
