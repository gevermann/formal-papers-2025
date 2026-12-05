module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, Sayinath Udupa N. V., B. R.
   Rakshith, "Secure coalitions in graphs", arXiv:2511.21170, https://arxiv.org/abs/2511.21170.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Coalition
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Foundational Definitions for Secure Coalitions in Graphs

Foundational definitions, characterizations, decidability instances, and graph-isomorphism
invariance for secure dominating sets, the secure domination number $\gamma_s(G)$, secure
coalitions, secure coalition partitions (`sec`-partitions), the secure coalition number
$\mathrm{SEC}(G)$, and secure coalition graphs $\mathrm{SCG}(G, \pi)$ on canonical `SimpleGraph`
and `Finpartition` carriers.

## Main declarations

- **Secure domination and $\gamma_s(G)$**:
  `Papers.arxiv_2511_21170.IsSecureDominatingSet`,
  `Papers.arxiv_2511_21170.isSecureDominatingSet_def`,
  `Papers.arxiv_2511_21170.isSecureDominatingSet_iff`,
  `Papers.arxiv_2511_21170.isSecureDominatingSet_singleton_iff`,
  `Papers.arxiv_2511_21170.isSecureDominatingSet_top_iff`,
  `Papers.arxiv_2511_21170.isSecureDominatingSet_bot_iff`,
  `Papers.arxiv_2511_21170.isSecureDominatingSet_pair_iff`,
  `Papers.arxiv_2511_21170.isSecureDominatingSet_image_iff`,
  `Papers.arxiv_2511_21170.decidableIsSecureDominatingSetCoe`,
  `Papers.arxiv_2511_21170.secureDominationNumber`,
  `Papers.arxiv_2511_21170.exists_isSecureDominatingSet_card_eq_secureDominationNumber`,
  `Papers.arxiv_2511_21170.dominationNumber_le_secureDominationNumber`,
  `Papers.arxiv_2511_21170.secureDominationNumber_eq_one_iff`,
  `Papers.arxiv_2511_21170.secureDominationNumber_top`,
  `Papers.arxiv_2511_21170.secureDominationNumber_bot`,
  `Papers.arxiv_2511_21170.secureDominationNumber_eq_of_iso`.
- **Secure coalitions**:
  `Papers.arxiv_2511_21170.IsSecureCoalition`,
  `Papers.arxiv_2511_21170.isSecureCoalition_def`,
  `Papers.arxiv_2511_21170.isSecureCoalition_iff`,
  `Papers.arxiv_2511_21170.isSecureCoalition_singleton_iff`,
  `Papers.arxiv_2511_21170.not_isSecureCoalition_top`,
  `Papers.arxiv_2511_21170.isSecureCoalition_image_iff`,
  `Papers.arxiv_2511_21170.decidableIsSecureCoalitionCoe`.
- **Secure coalition partitions and $\mathrm{SEC}(G)$**:
  `Papers.arxiv_2511_21170.IsSecPartition`,
  `Papers.arxiv_2511_21170.isSecPartition_iff_degree`,
  `Papers.arxiv_2511_21170.isSecPartition_iff_singleton_or_partner`,
  `Papers.arxiv_2511_21170.not_isSecureDominatingSet_of_mem_parts_of_ne_top`,
  `Papers.arxiv_2511_21170.isSecPartition_iff_forall_partner_of_ne_top`,
  `Papers.arxiv_2511_21170.isSecPartition_iff_of_ne_top`,
  `Papers.arxiv_2511_21170.isSecPartition_top_bot`,
  `Papers.arxiv_2511_21170.eq_bot_of_isSecPartition_top`,
  `Papers.arxiv_2511_21170.decidableIsSecPartition`,
  `Papers.arxiv_2511_21170.isSecPartition_map_iff`,
  `Papers.arxiv_2511_21170.secCoalitionNumber`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_top`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_of_subsingleton`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_bot_of_two_le`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_iff_isSecPartition_bot`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_of_iso`.
- **Secure coalition graphs $\mathrm{SCG}(G, \pi)$**:
  `Papers.arxiv_2511_21170.secCoalitionGraph`,
  `Papers.arxiv_2511_21170.secCoalitionGraph_adj_iff`,
  `Papers.arxiv_2511_21170.secCoalitionGraph_top`,
  `Papers.arxiv_2511_21170.secCoalitionGraphIso`.

## Source correspondence

Corresponds to `securecoalitioningraphsupdated.tex`
(`arXiv:2511.21170`):
- Section 2, secure domination and $\gamma_s(G)$ (line 142): `IsSecureDominatingSet`,
  `secureDominationNumber`.
- Section 2, Definition 1 (line 143): `IsSecureCoalition`.
- Section 2, Definition 2 (line 145): `IsSecPartition`, `secCoalitionNumber`.
- Section 5, Definition 3 (line 534): `secCoalitionGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_21170

/-! ### 1. Secure Dominating Sets and Secure Domination Number -/

section SecureDomination

variable {V W : Type*}

/-- A vertex subset `S` is a **secure dominating set** of `G` if `S` dominates `G` and every vertex
`u` outside `S` is adjacent to some vertex `v ∈ S` such that `(S \ {v}) ∪ {u}` also dominates
`G`. -/
def IsSecureDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsDominatingSet S ∧
    ∀ u, u ∉ S → ∃ v ∈ S, G.Adj u v ∧ G.IsDominatingSet ((S \ {v}) ∪ {u})

lemma isSecureDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    IsSecureDominatingSet G S =
      (G.IsDominatingSet S ∧
        ∀ u, u ∉ S → ∃ v ∈ S, G.Adj u v ∧ G.IsDominatingSet ((S \ {v}) ∪ {u})) := rfl

@[simp, grind =]
lemma isSecureDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    IsSecureDominatingSet G S ↔
      G.IsDominatingSet S ∧
        ∀ u, u ∉ S → ∃ v ∈ S, G.Adj u v ∧ G.IsDominatingSet ((S \ {v}) ∪ {u}) := Iff.rfl

lemma IsSecureDominatingSet.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (h : IsSecureDominatingSet G S) : G.IsDominatingSet S := h.1

/-- Constructor and characterization of `IsSecureDominatingSet` from the swap-domination property
alone, which already implies `G.IsDominatingSet S`. -/
theorem isSecureDominatingSet_iff_forall (G : SimpleGraph V) (S : Set V) :
    IsSecureDominatingSet G S ↔
      ∀ u, u ∉ S → ∃ v ∈ S, G.Adj u v ∧ G.IsDominatingSet ((S \ {v}) ∪ {u}) :=
  ⟨fun h ↦ h.2, fun h ↦
    ⟨G.isDominatingSet_iff S |>.mpr fun u hu ↦ let ⟨v, hv, hadj, _⟩ := h u hu; ⟨v, hv, hadj⟩, h⟩⟩

lemma IsSecureDominatingSet.mono {G : SimpleGraph V} {S T : Set V}
    (hS : IsSecureDominatingSet G S) (hST : S ⊆ T) : IsSecureDominatingSet G T := by
  refine ⟨hS.1.mono hST, fun u huT ↦ ?_⟩
  obtain ⟨v, hvS, hadj, hdom⟩ := hS.2 u fun huS ↦ huT (hST huS)
  refine ⟨v, hST hvS, hadj, hdom.mono fun x hx ↦ ?_⟩
  rcases hx with ⟨hxS, hxv⟩ | hxU
  · exact Or.inl ⟨hST hxS, hxv⟩
  · exact Or.inr hxU

lemma IsSecureDominatingSet.of_le {G H : SimpleGraph V} {S : Set V}
    (hS : IsSecureDominatingSet G S) (hGH : G ≤ H) : IsSecureDominatingSet H S :=
  ⟨hS.1.of_le hGH, fun u hu ↦
    let ⟨v, hv, hadj, hdom⟩ := hS.2 u hu; ⟨v, hv, hGH hadj, hdom.of_le hGH⟩⟩

lemma isSecureDominatingSet_univ (G : SimpleGraph V) : IsSecureDominatingSet G Set.univ :=
  ⟨G.isDominatingSet_univ, fun _ hu ↦ absurd (Set.mem_univ _) hu⟩

lemma isSecureDominatingSet_empty_iff (G : SimpleGraph V) :
    IsSecureDominatingSet G ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ G.isDominatingSet_empty_iff.mp h.1, fun _ ↦
    ⟨G.isDominatingSet_empty_iff.mpr inferInstance, fun u _ ↦ isEmptyElim u⟩⟩

private lemma isDominatingSet_singleton_iff (G : SimpleGraph V) (v : V) :
    G.IsDominatingSet ({v} : Set V) ↔ ∀ u, u ≠ v → G.Adj u v := by
  simp [SimpleGraph.isDominatingSet_iff]

/-- A singleton `{v}` is a secure dominating set of `G` if and only if `G` is the complete graph
`⊤`. -/
theorem isSecureDominatingSet_singleton_iff (G : SimpleGraph V) (v : V) :
    IsSecureDominatingSet G ({v} : Set V) ↔ G = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x y
    simp only [SimpleGraph.top_adj]
    refine ⟨G.ne_of_adj, fun hxy ↦ ?_⟩
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ∉ ({x} : Set V) := by simpa using hxy.symm
      obtain ⟨z, hz, hadj⟩ := (G.isDominatingSet_iff _).mp h.1 y hyv
      rw [Set.mem_singleton_iff] at hz
      exact hz ▸ hadj.symm
    · by_cases hyv : y = v
      · subst hyv
        have hxv' : x ∉ ({y} : Set V) := by simpa using hxy
        obtain ⟨z, hz, hadj⟩ := (G.isDominatingSet_iff _).mp h.1 x hxv'
        rw [Set.mem_singleton_iff] at hz
        exact hz ▸ hadj
      · have hxv' : x ∉ ({v} : Set V) := by simpa using hxv
        obtain ⟨z, hz, _, hdom⟩ := h.2 x hxv'
        rw [Set.mem_singleton_iff] at hz
        subst hz
        have hset : (({z} : Set V) \ {z}) ∪ {x} = {x} := by simp
        rw [hset] at hdom
        have hyx : y ∉ ({x} : Set V) := by simpa using hxy.symm
        obtain ⟨w, hw, hadj⟩ := (G.isDominatingSet_iff _).mp hdom y hyx
        rw [Set.mem_singleton_iff] at hw
        exact hw ▸ hadj.symm
  · subst h
    rw [isSecureDominatingSet_iff_forall]
    intro u hu
    have huv : u ≠ v := by simpa using hu
    refine ⟨v, Set.mem_singleton v, huv, ?_⟩
    have hset : (({v} : Set V) \ {v}) ∪ {u} = {u} := by simp
    rw [hset, isDominatingSet_singleton_iff]
    intro w hwu
    exact hwu

/-- In the complete graph `⊤`, a vertex subset `S` is a secure dominating set if and only if `S` is
nonempty or `V` is empty. -/
theorem isSecureDominatingSet_top_iff (S : Set V) :
    IsSecureDominatingSet (⊤ : SimpleGraph V) S ↔ S.Nonempty ∨ IsEmpty V := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · exact Or.inr ((isSecureDominatingSet_empty_iff _).mp h)
    · exact Or.inl hne
  · rintro (⟨v, hv⟩ | hEmpty)
    · exact ((isSecureDominatingSet_singleton_iff ⊤ v).mpr rfl).mono
        (Set.singleton_subset_iff.mpr hv)
    · have hS : S = ∅ := Set.eq_empty_of_isEmpty S
      exact hS ▸ (isSecureDominatingSet_empty_iff _).mpr hEmpty

/-- On a nonempty vertex type, a finset `s` securely dominates `⊤` if and only if `s` is
nonempty. -/
theorem isSecureDominatingSet_top_coe_iff [Nonempty V] (s : Finset V) :
    IsSecureDominatingSet (⊤ : SimpleGraph V) (s : Set V) ↔ s.Nonempty := by
  rw [isSecureDominatingSet_top_iff, Finset.coe_nonempty]
  exact or_iff_left (not_isEmpty_of_nonempty V)

/-- In the edgeless graph `⊥`, only `Set.univ` is a secure dominating set. -/
theorem isSecureDominatingSet_bot_iff (S : Set V) :
    IsSecureDominatingSet (⊥ : SimpleGraph V) S ↔ S = Set.univ := by
  refine ⟨fun h ↦ Set.eq_univ_of_forall fun u ↦ ?_, ?_⟩
  · by_contra hu
    obtain ⟨_, _, hadj⟩ := ((⊥ : SimpleGraph V).isDominatingSet_iff S).mp h.1 u hu
    exact hadj
  · rintro rfl
    exact isSecureDominatingSet_univ ⊥

/-- Explicit characterization of when a two-vertex set `{x, y}` (`x ≠ y`) is a secure dominating
set of `G`. -/
theorem isSecureDominatingSet_pair_iff {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    IsSecureDominatingSet G ({x, y} : Set V) ↔
      ∀ u, u ≠ x → u ≠ y →
        (G.Adj u x ∧ G.IsDominatingSet ({u, y} : Set V)) ∨
          (G.Adj u y ∧ G.IsDominatingSet ({x, u} : Set V)) := by
  have hswap_x : ∀ u : V, (({x, y} : Set V) \ {x}) ∪ {u} = {u, y} := fun u ↦ by
    ext z
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨hz, hzx⟩ ↦ Or.inr (hz.resolve_left hzx)) Or.inl,
      fun h ↦ h.elim Or.inr fun hzy ↦ Or.inl ⟨Or.inr hzy, hzy ▸ hxy.symm⟩⟩
  have hswap_y : ∀ u : V, (({x, y} : Set V) \ {y}) ∪ {u} = {x, u} := fun u ↦ by
    ext z
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨hz, hzy⟩ ↦ Or.inl (hz.resolve_right hzy)) Or.inr,
      fun h ↦ h.elim (fun hzx ↦ Or.inl ⟨Or.inl hzx, hzx ▸ hxy⟩) Or.inr⟩
  rw [isSecureDominatingSet_iff_forall]
  refine ⟨fun h u hux huy ↦ ?_, fun h u hu ↦ ?_⟩
  · have hu : u ∉ ({x, y} : Set V) := by simp [hux, huy]
    obtain ⟨v, hv, hadj, hdom⟩ := h u hu
    rcases hv with rfl | rfl
    · rw [hswap_x] at hdom
      exact Or.inl ⟨hadj, hdom⟩
    · rw [hswap_y] at hdom
      exact Or.inr ⟨hadj, hdom⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    rcases h u hu.1 hu.2 with ⟨hadj, hdom⟩ | ⟨hadj, hdom⟩
    · exact ⟨x, Or.inl rfl, hadj, by rwa [hswap_x]⟩
    · exact ⟨y, Or.inr rfl, hadj, by rwa [hswap_y]⟩

private lemma isSecureDominatingSet_image_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V} (hS : IsSecureDominatingSet G S) :
    IsSecureDominatingSet H (e '' S) := by
  refine ⟨(e.isDominatingSet_image_iff S).mpr hS.1, fun y hy ↦ ?_⟩
  have hu : e.symm y ∉ S := fun hm ↦ hy ⟨e.symm y, hm, e.apply_symm_apply y⟩
  obtain ⟨v, hv, hadj, hdom⟩ := hS.2 (e.symm y) hu
  refine ⟨e v, ⟨v, hv, rfl⟩, ?_, ?_⟩
  · simpa using e.map_adj_iff.mpr hadj
  · have himg : ((e '' S) \ {e v}) ∪ {y} = e '' ((S \ {v}) ∪ {e.symm y}) := by
      rw [Set.image_union, Set.image_sdiff e.injective, Set.image_singleton, Set.image_singleton,
        e.apply_symm_apply]
    rw [himg]
    exact (e.isDominatingSet_image_iff _).mpr hdom

/-- Secure dominating sets are preserved and reflected under graph isomorphisms. -/
theorem isSecureDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    IsSecureDominatingSet H (e '' S) ↔ IsSecureDominatingSet G S := by
  refine ⟨fun h ↦ ?_, isSecureDominatingSet_image_imp e⟩
  have himg : e.symm '' (e '' S) = S := by
    rw [Set.image_image]
    simp
  exact himg ▸ isSecureDominatingSet_image_imp e.symm h

/-- Decidability of the secure dominating set predicate for a finset in a finite decidable
graph. -/
instance decidableIsSecureDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (IsSecureDominatingSet G (S : Set V)) :=
  decidable_of_iff'
    (G.IsDominatingSet (S : Set V) ∧
      ∀ u : V, u ∉ S → ∃ v ∈ S, G.Adj u v ∧
        G.IsDominatingSet (((S \ {v}) ∪ {u} : Finset V) : Set V))
    (by simp [isSecureDominatingSet_iff, Finset.coe_sdiff])

/-- The **secure domination number** $\gamma_s(G)$ of a finite graph `G`: the minimum cardinality
of a secure dominating set of `G`. -/
noncomputable def secureDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, IsSecureDominatingSet G (S : Set V) ∧ S.card = k}

lemma secureDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    secureDominationNumber G =
      sInf {k | ∃ S : Finset V, IsSecureDominatingSet G (S : Set V) ∧ S.card = k} := by
  rw [secureDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a secure dominating finset achieving `secureDominationNumber G`. -/
theorem exists_isSecureDominatingSet_card_eq_secureDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, IsSecureDominatingSet G (S : Set V) ∧ S.card = secureDominationNumber G := by
  rw [secureDominationNumber_def]
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, IsSecureDominatingSet G (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ,
      by rw [Finset.coe_univ]; exact isSecureDominatingSet_univ G, Finset.card_univ⟩

lemma secureDominationNumber_le_of_isSecureDominatingSet [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : IsSecureDominatingSet G (S : Set V)) :
    secureDominationNumber G ≤ S.card := by
  rw [secureDominationNumber_def]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

lemma secureDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    secureDominationNumber G ≤ Fintype.card V :=
  (secureDominationNumber_le_of_isSecureDominatingSet
    (S := (Finset.univ : Finset V))
    (by rw [Finset.coe_univ]; exact isSecureDominatingSet_univ G)).trans_eq Finset.card_univ

lemma one_le_secureDominationNumber [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ secureDominationNumber G := by
  obtain ⟨S, hS, hcard⟩ := exists_isSecureDominatingSet_card_eq_secureDominationNumber G
  rw [← hcard]
  refine Nat.pos_of_ne_zero fun hc ↦ ?_
  rw [Finset.card_eq_zero.mp hc, Finset.coe_empty, isSecureDominatingSet_empty_iff] at hS
  exact not_isEmpty_of_nonempty V hS

lemma secureDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    secureDominationNumber G = 0 :=
  Nat.eq_zero_of_le_zero ((secureDominationNumber_le_card G).trans_eq Fintype.card_eq_zero)

@[grind =]
theorem secureDominationNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    secureDominationNumber G = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := one_le_secureDominationNumber G; omega,
    fun _ ↦ secureDominationNumber_of_isEmpty G⟩

/-- The domination number of a finite graph never exceeds its secure domination number. -/
theorem dominationNumber_le_secureDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ secureDominationNumber G := by
  obtain ⟨S, hS, hc⟩ := exists_isSecureDominatingSet_card_eq_secureDominationNumber G
  exact (G.dominationNumber_le_of_isDominatingSet hS.isDominatingSet).trans_eq hc

/-- On a nonempty finite vertex set, $\gamma_s(G) = 1$ if and only if `G` is complete. -/
theorem secureDominationNumber_eq_one_iff [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    secureDominationNumber G = 1 ↔ G = ⊤ := by
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · obtain ⟨S, hS, hcard⟩ := exists_isSecureDominatingSet_card_eq_secureDominationNumber G
    rw [h1] at hcard
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    exact (isSecureDominatingSet_singleton_iff G v).mp (by simpa using hS)
  · rintro rfl
    obtain ⟨v⟩ := ‹Nonempty V›
    have hsv : IsSecureDominatingSet (⊤ : SimpleGraph V) (({v} : Finset V) : Set V) := by
      simpa using (isSecureDominatingSet_singleton_iff (⊤ : SimpleGraph V) v).mpr rfl
    exact le_antisymm
      ((secureDominationNumber_le_of_isSecureDominatingSet hsv).trans_eq (Finset.card_singleton v))
      (one_le_secureDominationNumber ⊤)

/-- The secure domination number of a nonempty complete graph is `1`. -/
@[simp]
theorem secureDominationNumber_top [Fintype V] [Nonempty V] :
    secureDominationNumber (⊤ : SimpleGraph V) = 1 :=
  (secureDominationNumber_eq_one_iff ⊤).mpr rfl

/-- The secure domination number of the edgeless graph `⊥` equals `|V|`. -/
@[simp]
theorem secureDominationNumber_bot [Fintype V] :
    secureDominationNumber (⊥ : SimpleGraph V) = Fintype.card V := by
  obtain ⟨S, hS, hcard⟩ := exists_isSecureDominatingSet_card_eq_secureDominationNumber
    (⊥ : SimpleGraph V)
  rw [isSecureDominatingSet_bot_iff, Finset.coe_eq_univ] at hS
  rw [← hcard, hS, Finset.card_univ]

/-- Graph isomorphisms preserve the secure domination number. -/
theorem secureDominationNumber_eq_of_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    secureDominationNumber G = secureDominationNumber H := by
  rw [secureDominationNumber_def, secureDominationNumber_def]
  congr 1
  ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (isSecureDominatingSet_image_iff e (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (isSecureDominatingSet_image_iff e.symm (T : Set W)).mpr hT

end SecureDomination

/-! ### 2. Secure Coalitions -/

section SecureCoalitions

variable {V W : Type*}

/-- Two disjoint vertex sets `A` and `B` form a **secure coalition** in `G` if neither `A` nor `B`
is a secure dominating set of `G` individually, while their union `A ∪ B` is a secure dominating
set of `G`. -/
def IsSecureCoalition (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ¬ IsSecureDominatingSet G A ∧ ¬ IsSecureDominatingSet G B ∧
    IsSecureDominatingSet G (A ∪ B)

lemma isSecureCoalition_def (G : SimpleGraph V) (A B : Set V) :
    IsSecureCoalition G A B =
      (Disjoint A B ∧ ¬ IsSecureDominatingSet G A ∧ ¬ IsSecureDominatingSet G B ∧
        IsSecureDominatingSet G (A ∪ B)) := rfl

@[simp, grind =]
lemma isSecureCoalition_iff (G : SimpleGraph V) (A B : Set V) :
    IsSecureCoalition G A B ↔
      Disjoint A B ∧ ¬ IsSecureDominatingSet G A ∧ ¬ IsSecureDominatingSet G B ∧
        IsSecureDominatingSet G (A ∪ B) := Iff.rfl

lemma IsSecureCoalition.disjoint_sets {G : SimpleGraph V} {A B : Set V}
    (h : IsSecureCoalition G A B) : Disjoint A B := h.1

lemma IsSecureCoalition.not_isSecureDominatingSet_left {G : SimpleGraph V} {A B : Set V}
    (h : IsSecureCoalition G A B) : ¬ IsSecureDominatingSet G A := h.2.1

lemma IsSecureCoalition.not_isSecureDominatingSet_right {G : SimpleGraph V} {A B : Set V}
    (h : IsSecureCoalition G A B) : ¬ IsSecureDominatingSet G B := h.2.2.1

lemma IsSecureCoalition.isSecureDominatingSet_union {G : SimpleGraph V} {A B : Set V}
    (h : IsSecureCoalition G A B) : IsSecureDominatingSet G (A ∪ B) := h.2.2.2

lemma IsSecureCoalition.symm {G : SimpleGraph V} {A B : Set V} (h : IsSecureCoalition G A B) :
    IsSecureCoalition G B A :=
  ⟨h.1.symm, h.2.2.1, h.2.1, Set.union_comm A B ▸ h.2.2.2⟩

lemma IsSecureCoalition.ne {G : SimpleGraph V} {A B : Set V} (h : IsSecureCoalition G A B) :
    A ≠ B := by
  intro heq
  subst heq
  exact h.2.1 (by simpa using h.2.2.2)

/-- Finite vertex sets forming a secure coalition in `G` are disjoint. -/
lemma IsSecureCoalition.disjoint {G : SimpleGraph V} {A B : Finset V}
    (h : IsSecureCoalition G (A : Set V) (B : Set V)) : Disjoint A B :=
  Finset.disjoint_coe.mp h.1

/-- Any secure coalition between two non-dominating sets is also an ordinary dominating
coalition. -/
lemma IsSecureCoalition.isCoalition_of_not_isDominatingSet {G : SimpleGraph V} {A B : Set V}
    (h : IsSecureCoalition G A B) (hA : ¬ G.IsDominatingSet A) (hB : ¬ G.IsDominatingSet B) :
    G.IsCoalition A B :=
  ⟨h.disjoint_sets, hA, hB, h.isSecureDominatingSet_union.isDominatingSet⟩

/-- If two finsets `A` and `B` form a secure coalition in `G`, then
`secureDominationNumber G ≤ A.card + B.card`. -/
lemma IsSecureCoalition.secureDominationNumber_le_card_add_card [Fintype V]
    {G : SimpleGraph V} {A B : Finset V}
    (h : IsSecureCoalition G (A : Set V) (B : Set V)) :
    secureDominationNumber G ≤ A.card + B.card := by
  classical
  have hu : IsSecureDominatingSet G ((A ∪ B : Finset V) : Set V) := by
    simpa [Finset.coe_union] using h.isSecureDominatingSet_union
  exact (secureDominationNumber_le_of_isSecureDominatingSet hu).trans_eq
    (Finset.card_union_of_disjoint h.disjoint)

/-- Two singletons `{x}` and `{y}` form a secure coalition in `G` if and only if `x ≠ y`, `G ≠ ⊤`,
and `{x, y}` is a secure dominating set of `G`. -/
theorem isSecureCoalition_singleton_iff (G : SimpleGraph V) (x y : V) :
    IsSecureCoalition G ({x} : Set V) ({y} : Set V) ↔
      x ≠ y ∧ G ≠ ⊤ ∧ IsSecureDominatingSet G ({x, y} : Set V) := by
  have hunion : ({x} : Set V) ∪ {y} = {x, y} := by
    ext z
    simp [or_comm]
  rw [isSecureCoalition_iff, Set.disjoint_singleton, isSecureDominatingSet_singleton_iff,
    isSecureDominatingSet_singleton_iff, hunion]
  tauto

/-- No two vertex subsets form a secure coalition in the complete graph `⊤`. -/
theorem not_isSecureCoalition_top (A B : Set V) :
    ¬ IsSecureCoalition (⊤ : SimpleGraph V) A B := by
  rintro ⟨_, hnA, hnB, hAB⟩
  rcases isEmpty_or_nonempty V with hEmpty | hNe
  · exact hnA (Set.eq_empty_of_isEmpty A ▸ (isSecureDominatingSet_empty_iff ⊤).mpr hEmpty)
  · have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦
      hnA ((isSecureDominatingSet_top_iff A).mpr (Or.inl hne))
    have hBempty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦
      hnB ((isSecureDominatingSet_top_iff B).mpr (Or.inl hne))
    rw [hAempty, hBempty, Set.empty_union, isSecureDominatingSet_empty_iff] at hAB
    exact not_isEmpty_of_nonempty V hAB

/-- Graph isomorphisms preserve and reflect secure coalitions. -/
theorem isSecureCoalition_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (A B : Set V) : IsSecureCoalition H (e '' A) (e '' B) ↔ IsSecureCoalition G A B := by
  simp only [isSecureCoalition_iff, ← Set.image_union, isSecureDominatingSet_image_iff e]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h ↦ Set.disjoint_left.mpr fun x hxA hxB ↦
      Set.disjoint_left.mp h (Set.mem_image_of_mem e hxA) (Set.mem_image_of_mem e hxB),
    fun h ↦ Set.disjoint_left.mpr fun _ ⟨x, hxA, hxEq⟩ ⟨y, hxB, heq⟩ ↦
      Set.disjoint_left.mp h hxA (e.injective (heq.trans hxEq.symm) ▸ hxB)⟩

/-- Decidability of the secure coalition predicate on finsets of a finite decidable graph. -/
instance decidableIsSecureCoalitionCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    Decidable (IsSecureCoalition G (A : Set V) (B : Set V)) :=
  decidable_of_iff'
    (Disjoint A B ∧ ¬ IsSecureDominatingSet G (A : Set V) ∧
      ¬ IsSecureDominatingSet G (B : Set V) ∧
      IsSecureDominatingSet G ((A ∪ B : Finset V) : Set V))
    (by simp [isSecureCoalition_iff, Finset.coe_union])

end SecureCoalitions

/-! ### 3. Secure Coalition Partitions and Secure Coalition Number -/

section SecPartitions

variable {V W : Type*}

private lemma ncard_neighborSet_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (G.neighborSet v).ncard = G.degree v := by
  have heq : G.neighborSet v = ((G.neighborFinset v : Finset V) : Set V) :=
    (G.coe_neighborFinset v).symm
  rw [congrArg Set.ncard heq, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]

private lemma ncard_neighborSet_top [Fintype V] (v : V) :
    ((⊤ : SimpleGraph V).neighborSet v).ncard = Fintype.card V - 1 := by
  have hset : (⊤ : SimpleGraph V).neighborSet v = Set.univ \ {v} := by
    ext w
    simp [eq_comm]
  rw [hset]
  have hadd := Set.ncard_sdiff_singleton_add_one (Set.mem_univ v)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hadd
  omega

/-- A finite vertex partition `π` of `G` is a **secure coalition partition** (`sec`-partition) if
every part `A ∈ π.parts` is either a singleton secure dominating set `{v}` whose vertex `v` has
degree `|V| - 1`, or is not a secure dominating set of `G` and forms a secure coalition with some
part `B ∈ π.parts`. -/
def IsSecPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ A ∈ π.parts,
    (∃ v : V, A = {v} ∧ IsSecureDominatingSet G ({v} : Set V) ∧
        (G.neighborSet v).ncard = Fintype.card V - 1) ∨
      (¬ IsSecureDominatingSet G (A : Set V) ∧
        ∃ B ∈ π.parts, IsSecureCoalition G (A : Set V) (B : Set V))

lemma isSecPartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsSecPartition G π =
      (∀ A ∈ π.parts,
        (∃ v : V, A = {v} ∧ IsSecureDominatingSet G ({v} : Set V) ∧
            (G.neighborSet v).ncard = Fintype.card V - 1) ∨
          (¬ IsSecureDominatingSet G (A : Set V) ∧
            ∃ B ∈ π.parts, IsSecureCoalition G (A : Set V) (B : Set V))) := rfl

@[simp, grind =]
lemma isSecPartition_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsSecPartition G π ↔
      ∀ A ∈ π.parts,
        (∃ v : V, A = {v} ∧ IsSecureDominatingSet G ({v} : Set V) ∧
            (G.neighborSet v).ncard = Fintype.card V - 1) ∨
          (¬ IsSecureDominatingSet G (A : Set V) ∧
            ∃ B ∈ π.parts, IsSecureCoalition G (A : Set V) (B : Set V)) := Iff.rfl

/-- Formulation of `IsSecPartition` using `G.degree v = Fintype.card V - 1` when adjacency in `G`
is decidable. -/
theorem isSecPartition_iff_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Finpartition (Finset.univ : Finset V)) :
    IsSecPartition G π ↔
      ∀ A ∈ π.parts,
        (∃ v : V, A = {v} ∧ IsSecureDominatingSet G ({v} : Set V) ∧
            G.degree v = Fintype.card V - 1) ∨
          (¬ IsSecureDominatingSet G (A : Set V) ∧
            ∃ B ∈ π.parts, IsSecureCoalition G (A : Set V) (B : Set V)) := by
  simp_rw [isSecPartition_iff, ncard_neighborSet_eq_degree]

/-- Because any singleton secure dominating set forces `G = ⊤` (so every vertex automatically has
degree `|V| - 1`), `π` is a `sec`-partition if and only if every non-securely-dominating part has
a secure coalition partner in `π` and every securely dominating part is a singleton. -/
theorem isSecPartition_iff_singleton_or_partner [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsSecPartition G π ↔
      (∀ A ∈ π.parts, ¬ IsSecureDominatingSet G (A : Set V) →
          ∃ B ∈ π.parts, IsSecureCoalition G (A : Set V) (B : Set V)) ∧
        (∀ A ∈ π.parts, IsSecureDominatingSet G (A : Set V) → A.card = 1) := by
  refine ⟨fun hπ ↦ ⟨fun A hA hnA ↦ ?_, fun A hA hsA ↦ ?_⟩, fun ⟨hpart, hsing⟩ A hA ↦ ?_⟩
  · rcases hπ A hA with ⟨v, rfl, hsv, _⟩ | ⟨_, hB⟩
    · exact absurd (by simpa using hsv) hnA
    · exact hB
  · rcases hπ A hA with ⟨v, rfl, _, _⟩ | ⟨hnA, _⟩
    · exact Finset.card_singleton v
    · exact absurd hsA hnA
  · by_cases hsA : IsSecureDominatingSet G (A : Set V)
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hsing A hA hsA)
      have hsv : IsSecureDominatingSet G ({v} : Set V) := by simpa using hsA
      have htop : G = ⊤ := (isSecureDominatingSet_singleton_iff G v).mp hsv
      exact Or.inl ⟨v, rfl, hsv, htop ▸ ncard_neighborSet_top v⟩
    · exact Or.inr ⟨hsA, hpart A hA hsA⟩

/-- If every part of `π` has a secure coalition partner in `π`, then `π` is a `sec`-partition. -/
lemma IsSecPartition.of_forall_partner [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {π : Finpartition (Finset.univ : Finset V)}
    (h : ∀ A ∈ π.parts, ∃ B ∈ π.parts, IsSecureCoalition G (A : Set V) (B : Set V)) :
    IsSecPartition G π := fun A hA ↦
  let ⟨B, hB, hcoal⟩ := h A hA
  Or.inr ⟨hcoal.not_isSecureDominatingSet_left, B, hB, hcoal⟩

/-- When `G ≠ ⊤`, no part of a `sec`-partition of `G` is a secure dominating set. -/
theorem not_isSecureDominatingSet_of_mem_parts_of_ne_top [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hG : G ≠ ⊤) (hπ : IsSecPartition G π) {A : Finset V} (hA : A ∈ π.parts) :
    ¬ IsSecureDominatingSet G (A : Set V) := by
  rcases hπ A hA with ⟨v, _, hsv, _⟩ | ⟨hnA, _⟩
  · exact absurd ((isSecureDominatingSet_singleton_iff G v).mp hsv) hG
  · exact hnA

/-- When `G ≠ ⊤`, a vertex partition `π` is a `sec`-partition of `G` if and only if no part is a
secure dominating set and every part forms a secure coalition with some part of `π`. -/
theorem isSecPartition_iff_forall_partner_of_ne_top [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G ≠ ⊤) (π : Finpartition (Finset.univ : Finset V)) :
    IsSecPartition G π ↔
      ∀ A ∈ π.parts, ¬ IsSecureDominatingSet G (A : Set V) ∧
        ∃ B ∈ π.parts, IsSecureCoalition G (A : Set V) (B : Set V) := by
  refine ⟨fun hπ A hA ↦ ?_, fun h A hA ↦ Or.inr (h A hA)⟩
  rcases hπ A hA with ⟨v, _, hsv, _⟩ | hpartner
  · exact absurd ((isSecureDominatingSet_singleton_iff G v).mp hsv) hG
  · exact hpartner

/-- Concise partner-only characterization of `IsSecPartition` for non-complete graphs `G ≠ ⊤`. -/
theorem isSecPartition_iff_of_ne_top [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G ≠ ⊤) (π : Finpartition (Finset.univ : Finset V)) :
    IsSecPartition G π ↔
      ∀ A ∈ π.parts, ∃ B ∈ π.parts, IsSecureCoalition G (A : Set V) (B : Set V) :=
  ⟨fun hπ A hA ↦ ((isSecPartition_iff_forall_partner_of_ne_top hG π).mp hπ A hA).2,
    IsSecPartition.of_forall_partner⟩

/-- The discrete singleton partition `⊥` is a `sec`-partition of the complete graph `⊤`. -/
theorem isSecPartition_top_bot [Fintype V] [DecidableEq V] :
    IsSecPartition (⊤ : SimpleGraph V) ⊥ := by
  rw [isSecPartition_iff_singleton_or_partner]
  refine ⟨fun A hA hnA ↦ ?_, fun A hA _ ↦ ?_⟩
  · obtain ⟨v, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
    exact absurd (by simpa using (isSecureDominatingSet_singleton_iff ⊤ v).mpr rfl) hnA
  · obtain ⟨v, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
    exact Finset.card_singleton v

private lemma eq_bot_of_forall_card_eq_one [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} (h1 : ∀ A ∈ π.parts, A.card = 1) : π = ⊥ := by
  ext A
  rw [Finpartition.mem_bot_iff]
  refine ⟨fun hA ↦ ?_, fun ⟨v, hv, heq⟩ ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (h1 A hA)
    exact ⟨v, Finset.mem_univ v, rfl⟩
  · have hpart : π.part v ∈ π.parts := π.part_mem.mpr hv
    have hvmem : v ∈ π.part v := π.mem_part hv
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (h1 (π.part v) hpart)
    rw [hw, Finset.mem_singleton] at hvmem
    rw [← heq, hvmem, ← hw]
    exact hpart

/-- The complete graph `⊤` admits a unique `sec`-partition, namely the singleton partition `⊥`. -/
theorem eq_bot_of_isSecPartition_top [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)}
    (hπ : IsSecPartition (⊤ : SimpleGraph V) π) : π = ⊥ := by
  refine eq_bot_of_forall_card_eq_one fun A hA ↦ ?_
  have hsA : IsSecureDominatingSet (⊤ : SimpleGraph V) (A : Set V) :=
    (isSecureDominatingSet_top_iff (A : Set V)).mpr
      (Or.inl (Finset.coe_nonempty.mpr (π.nonempty_of_mem_parts hA)))
  exact ((isSecPartition_iff_singleton_or_partner ⊤ π).mp hπ).2 A hA hsA

/-- A partition `π` is a `sec`-partition of the complete graph `⊤` if and only if `π = ⊥`. -/
theorem isSecPartition_top_iff [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) :
    IsSecPartition (⊤ : SimpleGraph V) π ↔ π = ⊥ :=
  ⟨eq_bot_of_isSecPartition_top, fun h ↦ h ▸ isSecPartition_top_bot⟩

/-- For `G ≠ ⊤`, the singleton partition `⊥` is a `sec`-partition of `G` if and only if every
vertex `v` has a distinct partner `w ≠ v` such that `{v, w}` is a secure dominating set of `G`. -/
theorem isSecPartition_bot_iff_of_ne_top [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G ≠ ⊤) :
    IsSecPartition G ⊥ ↔
      ∀ v : V, ∃ w : V, v ≠ w ∧ IsSecureDominatingSet G ({v, w} : Set V) := by
  rw [isSecPartition_iff_of_ne_top hG]
  refine ⟨fun h v ↦ ?_, fun h A hA ↦ ?_⟩
  · obtain ⟨B, hB, hcoal⟩ := h {v} (Finpartition.mem_bot_iff.mpr ⟨v, Finset.mem_univ v, rfl⟩)
    obtain ⟨w, _, rfl⟩ := Finpartition.mem_bot_iff.mp hB
    simp only [Finset.coe_singleton, isSecureCoalition_singleton_iff] at hcoal
    exact ⟨w, hcoal.1, hcoal.2.2⟩
  · obtain ⟨v, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
    obtain ⟨w, hvw, hsd⟩ := h v
    refine ⟨{w}, Finpartition.mem_bot_iff.mpr ⟨w, Finset.mem_univ w, rfl⟩, ?_⟩
    simp only [Finset.coe_singleton]
    exact (isSecureCoalition_singleton_iff G v w).mpr ⟨hvw, hG, hsd⟩

/-- Decidability of `IsSecPartition` on a finite decidable graph. -/
instance decidableIsSecPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Finpartition (Finset.univ : Finset V)) :
    Decidable (IsSecPartition G π) :=
  decidable_of_iff'
    ((∀ A ∈ π.parts, ¬ IsSecureDominatingSet G (A : Set V) →
        ∃ B ∈ π.parts, IsSecureCoalition G (A : Set V) (B : Set V)) ∧
      (∀ A ∈ π.parts, IsSecureDominatingSet G (A : Set V) → A.card = 1))
    (isSecPartition_iff_singleton_or_partner G π)

private lemma isSecPartition_map_imp [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : IsSecPartition G π) :
    IsSecPartition H (e.mapFinpartition π) := by
  rw [isSecPartition_iff_singleton_or_partner] at hπ ⊢
  refine ⟨fun B hB hnB ↦ ?_, fun B hB hsB ↦ ?_⟩
  · obtain ⟨A, hA, rfl⟩ := (e.mem_parts_mapFinpartition_iff π B).mp hB
    rw [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      isSecureDominatingSet_image_iff e] at hnB
    obtain ⟨C, hC, hcoal⟩ := hπ.1 A hA hnB
    refine ⟨C.map e.toEquiv.toEmbedding,
      (e.mem_parts_mapFinpartition_iff π _).mpr ⟨C, hC, rfl⟩, ?_⟩
    simpa [Finset.coe_map] using (isSecureCoalition_image_iff e (A : Set V) (C : Set V)).mpr hcoal
  · obtain ⟨A, hA, rfl⟩ := (e.mem_parts_mapFinpartition_iff π B).mp hB
    rw [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      isSecureDominatingSet_image_iff e] at hsB
    simpa using hπ.2 A hA hsB

/-- Graph isomorphisms transport `sec`-partitions via `SimpleGraph.Iso.mapFinpartition`. -/
theorem isSecPartition_map_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsSecPartition H (e.mapFinpartition π) ↔ IsSecPartition G π :=
  ⟨fun h ↦ by simpa [e.symm_mapFinpartition] using isSecPartition_map_imp e.symm h,
    isSecPartition_map_imp e⟩

/-- The **secure coalition number** $\mathrm{SEC}(G)$ of a finite graph `G`: the maximum number of
parts in a secure coalition partition of `G`. -/
noncomputable def secCoalitionNumber [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sSup {k | ∃ π : Finpartition (Finset.univ : Finset V),
    IsSecPartition G π ∧ π.parts.card = k}

lemma secCoalitionNumber_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    secCoalitionNumber G =
      sSup {k | ∃ π : Finpartition (Finset.univ : Finset V),
        IsSecPartition G π ∧ π.parts.card = k} := by
  let f : DecidableEq V → ℕ := fun inst ↦
    @sSup ℕ _ {k | ∃ π : @Finpartition (Finset V) (@Finset.instLattice V inst) _ Finset.univ,
      @IsSecPartition V _ inst G π ∧ π.parts.card = k}
  exact congrArg f (Subsingleton.elim _ ‹DecidableEq V›)

lemma bddAbove_secPartition_card [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    BddAbove {k | ∃ π : Finpartition (Finset.univ : Finset V),
      IsSecPartition G π ∧ π.parts.card = k} :=
  ⟨Fintype.card V, fun _ ⟨π, _, hk⟩ ↦ hk ▸ π.card_parts_le_card.trans_eq Finset.card_univ⟩

/-- Whenever `G` admits at least one `sec`-partition, some `sec`-partition of `G` has cardinality
`secCoalitionNumber G`. -/
lemma exists_isSecPartition_card_eq_of_exists [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h : ∃ π : Finpartition (Finset.univ : Finset V), IsSecPartition G π) :
    ∃ π : Finpartition (Finset.univ : Finset V),
      IsSecPartition G π ∧ π.parts.card = secCoalitionNumber G := by
  rw [secCoalitionNumber_def]
  obtain ⟨π, hπ⟩ := h
  exact Nat.sSup_mem
    (s := {k | ∃ π : Finpartition (Finset.univ : Finset V),
      IsSecPartition G π ∧ π.parts.card = k})
    ⟨π.parts.card, π, hπ, rfl⟩ (bddAbove_secPartition_card G)

lemma card_le_secCoalitionNumber_of_isSecPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : IsSecPartition G π) : π.parts.card ≤ secCoalitionNumber G := by
  rw [secCoalitionNumber_def]
  exact le_csSup (bddAbove_secPartition_card G) ⟨π, hπ, rfl⟩

lemma secCoalitionNumber_le_card [Fintype V] (G : SimpleGraph V) :
    secCoalitionNumber G ≤ Fintype.card V := by
  classical
  rw [secCoalitionNumber_def]
  set S : Set ℕ := {k | ∃ π : Finpartition (Finset.univ : Finset V),
    IsSecPartition G π ∧ π.parts.card = k}
  rcases S.eq_empty_or_nonempty with hEmpty | hNe
  · rw [hEmpty]
    simp
  · exact csSup_le hNe fun _ ⟨π, _, hk⟩ ↦ hk ▸ π.card_parts_le_card.trans_eq Finset.card_univ

/-- The secure coalition number of the complete graph `⊤` equals `|V|`. -/
@[simp]
theorem secCoalitionNumber_top [Fintype V] :
    secCoalitionNumber (⊤ : SimpleGraph V) = Fintype.card V := by
  classical
  refine le_antisymm (secCoalitionNumber_le_card ⊤) ?_
  simpa [Finpartition.card_bot] using
    card_le_secCoalitionNumber_of_isSecPartition (isSecPartition_top_bot (V := V))

/-- On a subsingleton vertex type (`|V| ≤ 1`), `secCoalitionNumber G = |V|`. -/
theorem secCoalitionNumber_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    secCoalitionNumber G = Fintype.card V := by
  have hG : G = ⊤ := by
    ext x y
    simp [Subsingleton.elim x y]
  rw [hG, secCoalitionNumber_top]

/-- The secure coalition number of the edgeless graph `⊥` on at least `2` vertices is `2`. -/
theorem secCoalitionNumber_bot_of_two_le [Fintype V] (hV : 2 ≤ Fintype.card V) :
    secCoalitionNumber (⊥ : SimpleGraph V) = 2 := by
  classical
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have hne_top : (⊥ : SimpleGraph V) ≠ ⊤ := fun h ↦ by
    have hadj : (⊥ : SimpleGraph V).Adj x y := by rw [h]; exact hxy
    exact hadj
  let A : Finset V := {x}
  let B : Finset V := Finset.univ.erase x
  have hBne : B.Nonempty := ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩⟩
  have hABdisj : Disjoint B A := by simp [A, B]
  have hABuniv : B ⊔ A = Finset.univ := by simp [A, B]
  let π₀ : Finpartition (Finset.univ : Finset V) :=
    (Finpartition.indiscrete hBne.ne_empty).extend (Finset.singleton_ne_empty x) hABdisj hABuniv
  have hπ₀parts : π₀.parts = {A, B} := by
    rw [Finpartition.extend_parts, Finpartition.indiscrete_parts]
  have hABne : A ≠ B := fun heq ↦ by
    have hxB : x ∈ B := heq ▸ Finset.mem_singleton_self x
    exact (Finset.mem_erase.mp hxB).1 rfl
  have hnA : ¬ IsSecureDominatingSet (⊥ : SimpleGraph V) (A : Set V) := by
    rw [isSecureDominatingSet_bot_iff]
    intro huniv
    have hyA : y ∈ (A : Set V) := huniv ▸ Set.mem_univ y
    exact hxy.symm (by simpa [A] using hyA)
  have hnB : ¬ IsSecureDominatingSet (⊥ : SimpleGraph V) (B : Set V) := by
    rw [isSecureDominatingSet_bot_iff]
    intro huniv
    have hxB : x ∈ (B : Set V) := huniv ▸ Set.mem_univ x
    exact (Finset.mem_erase.mp hxB).1 rfl
  have hcoalBA : IsSecureCoalition (⊥ : SimpleGraph V) (B : Set V) (A : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr hABdisj, hnB, hnA, ?_⟩
    have hun : (B : Set V) ∪ (A : Set V) = Set.univ := by
      rw [← Finset.coe_union]
      exact Finset.coe_eq_univ.mpr hABuniv
    exact hun ▸ isSecureDominatingSet_univ ⊥
  have hπ₀sec : IsSecPartition (⊥ : SimpleGraph V) π₀ := by
    refine IsSecPartition.of_forall_partner fun C hC ↦ ?_
    rw [hπ₀parts, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact ⟨B, by simp [hπ₀parts], hcoalBA.symm⟩
    · exact ⟨A, by simp [hπ₀parts], hcoalBA⟩
  have hge : 2 ≤ secCoalitionNumber (⊥ : SimpleGraph V) := by
    have hcard : π₀.parts.card = 2 := by rw [hπ₀parts, Finset.card_pair hABne]
    exact hcard ▸ card_le_secCoalitionNumber_of_isSecPartition hπ₀sec
  refine le_antisymm ?_ hge
  obtain ⟨π, hπ, hcard⟩ := exists_isSecPartition_card_eq_of_exists ⟨π₀, hπ₀sec⟩
  rw [← hcard]
  have hne_univ : (Finset.univ : Finset V) ≠ ∅ := Finset.univ_nonempty_iff.mpr ⟨x⟩ |>.ne_empty
  obtain ⟨P, hP⟩ := π.parts_nonempty hne_univ
  obtain ⟨Q, hQ, hcoal⟩ := (isSecPartition_iff_of_ne_top hne_top π).mp hπ P hP
  have hPQuniv : P ∪ Q = Finset.univ := by
    apply Finset.coe_eq_univ.mp
    rw [Finset.coe_union]
    exact (isSecureDominatingSet_bot_iff _).mp hcoal.isSecureDominatingSet_union
  have hsub : π.parts ⊆ {P, Q} := fun C hC ↦ by
    obtain ⟨z, hzC⟩ := π.nonempty_of_mem_parts hC
    have hzPQ : z ∈ P ∪ Q := hPQuniv.symm ▸ Finset.mem_univ z
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_union.mp hzPQ with hzP | hzQ
    · exact Or.inl (by_contra fun hCP ↦ Finset.disjoint_left.mp (π.disjoint hC hP hCP) hzC hzP)
    · exact Or.inr (by_contra fun hCQ ↦ Finset.disjoint_left.mp (π.disjoint hC hQ hCQ) hzC hzQ)
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma eq_bot_of_card_parts_eq_card [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} (hcard : π.parts.card = Fintype.card V) :
    π = ⊥ := by
  refine eq_bot_of_forall_card_eq_one fun A hA ↦ ?_
  have hsum : ∑ B ∈ π.parts, B.card = Fintype.card V := by
    have hbi : π.parts.biUnion id = Finset.univ := by
      rw [← Finset.sup_eq_biUnion]
      exact π.sup_parts
    have hdisj : (π.parts : Set (Finset V)).PairwiseDisjoint id :=
      Finset.supIndep_iff_pairwiseDisjoint.mp π.supIndep
    have hcard_bi : (π.parts.biUnion id).card = ∑ B ∈ π.parts, B.card :=
      Finset.card_biUnion hdisj
    rw [← hcard_bi, hbi, Finset.card_univ]
  have hone : ∀ B ∈ π.parts, 1 ≤ B.card := fun B hB ↦
    Finset.one_le_card.mpr (π.nonempty_of_mem_parts hB)
  have hsum1 : ∑ B ∈ π.parts, 1 = ∑ B ∈ π.parts, B.card := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, hcard, hsum]
  exact ((Finset.sum_eq_sum_iff_of_le hone).mp hsum1 A hA).symm

/-- For any finite graph `G`, $\mathrm{SEC}(G) = |V|$ if and only if the singleton partition `⊥` is
a `sec`-partition of `G`. -/
theorem secCoalitionNumber_eq_card_iff_isSecPartition_bot [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    secCoalitionNumber G = Fintype.card V ↔ IsSecPartition G ⊥ := by
  refine ⟨fun hsec ↦ ?_, fun hbot ↦ ?_⟩
  · rcases isEmpty_or_nonempty V with hEmpty | hNe
    · intro A hA
      exact absurd hA (by simp)
    · have hpos : 0 < secCoalitionNumber G := by
        rw [hsec]
        exact Fintype.card_pos
      rw [secCoalitionNumber_def] at hpos hsec
      set S : Set ℕ := {k | ∃ π : Finpartition (Finset.univ : Finset V),
        IsSecPartition G π ∧ π.parts.card = k}
      have hSne : S.Nonempty := by
        by_contra hEmpty
        rw [Set.not_nonempty_iff_eq_empty] at hEmpty
        rw [hEmpty] at hpos
        simp at hpos
      obtain ⟨π, hπ, hcard⟩ := Nat.sSup_mem hSne (bddAbove_secPartition_card G)
      rw [hsec] at hcard
      exact eq_bot_of_card_parts_eq_card hcard ▸ hπ
  · exact le_antisymm (secCoalitionNumber_le_card G)
      (by simpa [Finpartition.card_bot] using card_le_secCoalitionNumber_of_isSecPartition hbot)

/-- For a non-complete finite graph `G ≠ ⊤`, $\mathrm{SEC}(G) = |V|$ if and only if every vertex
`v` has a partner `w ≠ v` such that `{v, w}` is a secure dominating set of `G`. -/
theorem secCoalitionNumber_eq_card_iff_of_ne_top [Fintype V]
    {G : SimpleGraph V} (hG : G ≠ ⊤) :
    secCoalitionNumber G = Fintype.card V ↔
      ∀ v : V, ∃ w : V, v ≠ w ∧ IsSecureDominatingSet G ({v, w} : Set V) := by
  classical
  rw [secCoalitionNumber_eq_card_iff_isSecPartition_bot, isSecPartition_bot_iff_of_ne_top hG]

/-- Graph isomorphisms preserve the secure coalition number. -/
theorem secCoalitionNumber_eq_of_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    secCoalitionNumber G = secCoalitionNumber H := by
  classical
  rw [secCoalitionNumber_def, secCoalitionNumber_def]
  congr 1
  ext k
  refine ⟨fun ⟨π, hπ, hk⟩ ↦ ?_, fun ⟨σ, hσ, hk⟩ ↦ ?_⟩
  · exact ⟨e.mapFinpartition π, (isSecPartition_map_iff e π).mpr hπ,
      by rw [e.card_parts_mapFinpartition, hk]⟩
  · exact ⟨e.symm.mapFinpartition σ, (isSecPartition_map_iff e.symm σ).mpr hσ,
      by rw [e.symm.card_parts_mapFinpartition, hk]⟩

end SecPartitions

/-! ### 4. Secure Coalition Graphs -/

section SecCoalitionGraphs

variable {V W : Type*}

/-- The **secure coalition graph** $\mathrm{SCG}(G, \pi)$ of a vertex partition `π` of `G`:
vertices are the parts `π.parts`, and two parts are adjacent if and only if they form a secure
coalition in `G`. -/
def secCoalitionGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) : SimpleGraph π.parts where
  Adj A B := IsSecureCoalition G (A.1 : Set V) (B.1 : Set V)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

@[simp, grind =]
lemma secCoalitionGraph_adj_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) (A B : π.parts) :
    (secCoalitionGraph G π).Adj A B ↔ IsSecureCoalition G (A.1 : Set V) (B.1 : Set V) := Iff.rfl

/-- Decidability of adjacency in `secCoalitionGraph G π` on a finite decidable graph. -/
instance decidableRelSecCoalitionGraphAdj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Finpartition (Finset.univ : Finset V)) :
    DecidableRel (secCoalitionGraph G π).Adj :=
  fun A B ↦ decidableIsSecureCoalitionCoe G A.1 B.1

/-- Every secure coalition graph of the complete graph `⊤` is edgeless (`⊥`). -/
@[simp]
theorem secCoalitionGraph_top [Fintype V] [DecidableEq V]
    (π : Finpartition (Finset.univ : Finset V)) :
    secCoalitionGraph (⊤ : SimpleGraph V) π = ⊥ := by
  ext A B
  simp only [secCoalitionGraph_adj_iff, SimpleGraph.bot_adj]
  exact ⟨fun h ↦ not_isSecureCoalition_top (A.1 : Set V) (B.1 : Set V) h, False.elim⟩

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism of secure coalition graphs
`secCoalitionGraph G π ≃g secCoalitionGraph H (e.mapFinpartition π)`. -/
def secCoalitionGraphIso [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) :
    secCoalitionGraph G π ≃g secCoalitionGraph H (e.mapFinpartition π) where
  toFun A := ⟨A.1.map e.toEquiv.toEmbedding,
    (e.mem_parts_mapFinpartition_iff π _).mpr ⟨A.1, A.2, rfl⟩⟩
  invFun B := ⟨B.1.map e.symm.toEquiv.toEmbedding, by
    obtain ⟨A, hA, hAB⟩ := (e.mem_parts_mapFinpartition_iff π B.1).mp B.2
    have heq : B.1.map e.symm.toEquiv.toEmbedding = A := by
      rw [← hAB, Finset.map_map]
      ext v
      simp
    rw [heq]
    exact hA⟩
  left_inv A := Subtype.ext <| by
    dsimp only
    rw [Finset.map_map]
    ext v
    simp
  right_inv B := Subtype.ext <| by
    dsimp only
    rw [Finset.map_map]
    ext w
    simp
  map_rel_iff' {A B} := by
    simp only [secCoalitionGraph_adj_iff, Equiv.coe_fn_mk, Finset.coe_map, Equiv.coe_toEmbedding]
    exact isSecureCoalition_image_iff e (A.1 : Set V) (B.1 : Set V)

lemma secCoalitionGraphIso_apply [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) (A : π.parts) :
    (secCoalitionGraphIso e π A).1 = A.1.map e.toEquiv.toEmbedding := rfl

lemma secCoalitionGraphIso_symm_apply [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) (B : (e.mapFinpartition π).parts) :
    ((secCoalitionGraphIso e π).symm B).1 = B.1.map e.symm.toEquiv.toEmbedding := rfl

end SecCoalitionGraphs

end Papers.arxiv_2511_21170
