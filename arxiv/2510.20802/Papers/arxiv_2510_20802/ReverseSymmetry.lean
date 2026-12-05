module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20802.ReverseEngineering
import Mathlib.Data.Finset.Interval

/-!
# Reverse-Engineering Long-Refinement Graphs: First and Second Symmetries

This module formalizes the second half of Section 4 (`sec:rev-eng`, `main.tex:640-885`) of Sandra
Kiefer and T. Devini de Mel, *A Classification of Long-Refinement Graphs for Colour Refinement*
(`arXiv:2510.20802`), under standard Lean axioms:

* Canonical template structure `ValidLRTemplate` recording the exact `π^p` tail alignment on
  `T.toGraph`, and `exists_validLRTemplate` producing a `ValidLRTemplate` isomorphic to any
  long-refinement graph of order `|V| > 1`.
* **Lemma 4.7** (`lem_first_symmetry`, `lem:first-symmetry`): exact partition `π^{p - h - 1}` for
  every `h ∈ [0, ℓ_{4 → 2}]`, where `ℓ_{4 → 2} = min (n_P - 1 - b) a`.
* **Lemma 4.8** (`lem_first_symmetry_neighbours`, `lem:first-symmetry-neighbours`): consecutive
  `4`-class degrees in `{1, 3}` and trivial attachment to all other classes of `π^{p - h - 2}`
  outside `{C_{p-h}, C_{p-h-1}, C_{p-h-2}}` (and outside `P_{a+1}` when `h = 0, b = a + 2`).
* **Lemma 4.9** (`lem_first_symmetry_end`, `lem:first-symmetry-end`): always `ℓ = n_P - 1 - b ≤ a`,
  with the sharp trichotomy `t = 0` (`c ≥ 1`, `C_{p-ℓ-2} = P_{c-1} ∪ P_c ∪ P_{n_P}`), `t = 1`
  (`c ≥ 2`, `C_{p-ℓ-2} = P_{c-1} ∪ S_q`, `C_{q-1} = P_{c-2} ∪ P_c ∪ P_{n_P}`), or the exceptional
  `c = 0, b = a + 2` branch (`n_P = 2a + 3`, `C_{p-ℓ-2} = P_a ∪ P_{a+1} ∪ P_b`).
* **Lemma 4.10** (`lem_end_neighbours`, `lem:end-neighbours`): exact degrees of `C_{q(1)} =
  S_{q(1)} ∪ P_{c-1}` into `C_{q(1)-1}` and all remaining classes of `π^{q(1)-1}`.
* **Lemma 4.11** (`lem_second_symmetry`, `lem:second-symmetry`): exact partition `π^{q(t) - h - 1}`
  for all `h ∈ [0, ℓ']`, where `ℓ' = min ℓ (d - 1)`.
* **Corollary 4.12** (`cor_second_symmetry_neighbours`, `cor:second-symmetry-neighbours`):
  consecutive `6`-class degrees in `{1, 5}`, self-degrees in `{0, 1, 4, 5}`, and trivial attachment
  to all remaining classes of `π^{q(t) - h - 2}`.
* **Lemma 4.13** (`lem_value_of_d`, `lem:value-of-d`): `d ∈ [ℓ, ℓ + 4]` when `b = a + 1`, and
  `d ∈ [ℓ, ℓ + 2]` when `b = a + 2`.
* Universal degree-`1` bound `card_degree_one_le_one` (`|{v | deg(v) = 1}| ≤ 1` for every
  long-refinement graph) and `not_isLongRefinement_of_degreeSet_one_even` (`deg(G) ≠ {1, 2m}`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset PaperLib

/-! ### General `classDeg` union and isomorphism helpers -/

section ClassDegHelpers

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- If `C` is balanced wrt `D` and contains nonempty `C₁, C₂` with `classDeg` values `d₁, d₂`,
then `d₁ = d₂` and `classDeg G C D = some d₁`. -/
theorem eq_of_isBalancedWrt_of_subsets {C C₁ C₂ D : Finset V} (hb : IsBalancedWrt G C D)
    (hs1 : C₁ ⊆ C) (hs2 : C₂ ⊆ C) {d₁ d₂ : ℕ}
    (h1 : classDeg G C₁ D = some d₁) (h2 : classDeg G C₂ D = some d₂) :
    d₁ = d₂ := by
  obtain ⟨_, d, hd⟩ := isBalancedWrt_iff.1 hb
  obtain ⟨⟨u₁, hu₁⟩, f1⟩ := classDeg_eq_some_iff.1 h1
  obtain ⟨⟨u₂, hu₂⟩, f2⟩ := classDeg_eq_some_iff.1 h2
  rw [← f1 u₁ hu₁, hd u₁ (hs1 hu₁), ← hd u₂ (hs2 hu₂), f2 u₂ hu₂]

/-- If `C₁, C₂ ⊆ C` have distinct uniform degrees into `D`, then `IsUnbalancedWrt G C D`. -/
theorem isUnbalancedWrt_of_subsets {C C₁ C₂ D : Finset V} (hs1 : C₁ ⊆ C) (hs2 : C₂ ⊆ C)
    {d₁ d₂ : ℕ} (h1 : classDeg G C₁ D = some d₁) (h2 : classDeg G C₂ D = some d₂)
    (hne : d₁ ≠ d₂) : IsUnbalancedWrt G C D := by
  obtain ⟨⟨u₁, hu₁⟩, f1⟩ := classDeg_eq_some_iff.1 h1
  obtain ⟨⟨u₂, hu₂⟩, f2⟩ := classDeg_eq_some_iff.1 h2
  exact isUnbalancedWrt_iff.2 ⟨u₁, hs1 hu₁, u₂, hs2 hu₂, by rw [f1 u₁ hu₁, f2 u₂ hu₂]; exact hne⟩

/-- In a long-refinement graph, every class `C ∈ π^{r+1}` is balanced wrt every class `D ∈ π^r`. -/
theorem isBalancedWrt_of_mem_succ [Fintype V] {r : ℕ} {C D : Finset V}
    (hC : C ∈ colorPartition G (r + 1)) (hD : D ∈ colorPartition G r) :
    IsBalancedWrt G C D := by
  refine isBalancedWrt_iff.2 ⟨nonempty_of_mem_colorPartition hC, ?_⟩
  obtain ⟨v, rfl⟩ := mem_colorPartition_iff.1 hC
  exact ⟨degInto G D v, fun u hu ↦
    ((crColor_succ_eq_iff (G := G) r u v).1 (mem_colorClass.1 hu)).2 D hD⟩

/-- For `r ≥ 1`, every vertex in a color class `C ∈ π^r` has the same total degree in `G`. -/
theorem degree_eq_of_mem_colorPartition [Fintype V] {r : ℕ} (hr : 1 ≤ r) {C : Finset V}
    (hC : C ∈ colorPartition G r) {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    G.degree u = G.degree v := by
  obtain ⟨w, rfl⟩ := mem_colorPartition_iff.1 hC
  have hu1 := colorClass_subset_of_le hr w hu
  have hv1 := colorClass_subset_of_le hr w hv
  rw [colorClass_one_eq_filter_degree] at hu1 hv1
  exact ((mem_filter.1 hu1).2).trans ((mem_filter.1 hv1).2).symm

omit [DecidableEq V] in
/-- Graph isomorphisms preserve `crColor` at every round. -/
theorem crColor_iso_apply {W : Type*} {H : SimpleGraph W} [H.LocallyFinite]
    (e : G ≃g H) (i : ℕ) (v : V) :
    crColor H i (e v) = crColor G i v :=
  e.refinementColoring_apply (χ₀ := fun _ ↦ ()) (ψ₀ := fun _ ↦ ()) (fun _ ↦ rfl) i v

/-- Graph isomorphisms map `colorPartition G i` bijectively to `colorPartition H i`. -/
theorem mem_colorPartition_map_iso {W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [H.LocallyFinite] (e : G ≃g H) (i : ℕ) (C : Finset V) :
    C.map e.toEquiv.toEmbedding ∈ colorPartition H i ↔ C ∈ colorPartition G i := by
  have hmap_cc : ∀ v : V, (colorClass G i v).map e.toEquiv.toEmbedding = colorClass H i (e v) := by
    intro v; ext w
    simp only [mem_map, Equiv.coe_toEmbedding, mem_colorClass]
    refine ⟨?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
    · rintro ⟨u, hu, rfl⟩
      exact (crColor_iso_apply e i u).trans (hu.trans (crColor_iso_apply e i v).symm)
    · exact (crColor_iso_apply e.symm i w).trans (hw.trans (crColor_iso_apply e i v))
  simp only [mem_colorPartition_iff]
  refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨e v, by rw [← hv, hmap_cc]⟩⟩
  rintro ⟨w, hw⟩
  refine ⟨e.symm w, Finset.map_injective e.toEquiv.toEmbedding ?_⟩
  rw [hmap_cc, e.apply_symm_apply, ← hw]

/-- Graph isomorphisms preserve `classDeg`. -/
theorem classDeg_map_iso {W : Type*} [DecidableEq W] {H : SimpleGraph W} [H.LocallyFinite]
    (e : G ≃g H) (C D : Finset V) :
    classDeg H (C.map e.toEquiv.toEmbedding) (D.map e.toEquiv.toEmbedding) = classDeg G C D := by
  classical
  have hdeg : ∀ v : V, degInto H (D.map e.toEquiv.toEmbedding) (e v) = degInto G D v := by
    intro v
    have hbij : (G.neighborFinset v ∩ D).map e.toEquiv.toEmbedding =
        H.neighborFinset (e v) ∩ D.map e.toEquiv.toEmbedding := by
      ext w
      simp only [mem_map, mem_inter, SimpleGraph.mem_neighborFinset, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨u, ⟨hvu, huD⟩, he⟩ ↦ ⟨he ▸ e.map_adj_iff.2 hvu, u, huD, he⟩,
        fun ⟨hw, u, huD, he⟩ ↦ ⟨u, ⟨e.map_adj_iff.1 (he ▸ hw), huD⟩, he⟩⟩
    simp only [degInto_eq_card_inter]; rw [← hbij, card_map]
  cases h : classDeg G C D with
  | none =>
    by_contra hne
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨hCne, hfd⟩ := classDeg_eq_some_iff.1 hd
    have hgd : classDeg G C D = some d := classDeg_eq_some_iff.2
      ⟨by rwa [map_nonempty] at hCne,
       fun v hv ↦ (hdeg v).symm.trans (hfd (e v) (mem_map_of_mem _ hv))⟩
    rw [h] at hgd; cases hgd
  | some d =>
    obtain ⟨hC, hfd⟩ := classDeg_eq_some_iff.1 h
    refine classDeg_eq_some_iff.2 ⟨hC.map, fun w hw ↦ ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hw
    exact (hdeg v).trans (hfd v hv)

end ClassDegHelpers

/-! ### `LRTemplate` pair/singleton calculus and `ValidLRTemplate` -/

/-- Total-indexed pair `P_m` (`m : ℕ`) of an `LRTemplate` (`∅` if `m ≥ T.nP`). -/
@[expose] def LRTemplate.pSet (T : LRTemplate) (m : ℕ) : Finset (LRVertex T) :=
  if hm : m < T.nP then T.pairSet ⟨m, hm⟩ else ∅

theorem LRTemplate.pSet_eq_dite (T : LRTemplate) (m : ℕ) :
    T.pSet m = if hm : m < T.nP then T.pairSet ⟨m, hm⟩ else ∅ := rfl

/-- Total-indexed internal-edge boolean of `P_m`. -/
@[expose] def LRTemplate.intr (T : LRTemplate) (m : ℕ) : Bool :=
  if hm : m < T.nP then T.internalEdge ⟨m, hm⟩ else false

theorem LRTemplate.intr_eq_dite (T : LRTemplate) (m : ℕ) :
    T.intr m = if hm : m < T.nP then T.internalEdge ⟨m, hm⟩ else false := rfl

/-- Total-indexed `K_{2,2}` boolean between `P_i` and `P_j`. -/
@[expose] def LRTemplate.k22 (T : LRTemplate) (i j : ℕ) : Bool :=
  if h : i < T.nP ∧ j < T.nP then T.pairK22 ⟨i, h.1⟩ ⟨j, h.2⟩ else false

theorem LRTemplate.k22_eq_dite (T : LRTemplate) (i j : ℕ) :
    T.k22 i j = if h : i < T.nP ∧ j < T.nP then T.pairK22 ⟨i, h.1⟩ ⟨j, h.2⟩ else false := rfl

/-- Total-indexed singleton-pair boolean between `S_s` and `P_i`. -/
@[expose] def LRTemplate.sp (T : LRTemplate) (s : Fin T.nS) (i : ℕ) : Bool :=
  if hi : i < T.nP then T.singPair s ⟨i, hi⟩ else false

theorem LRTemplate.sp_eq_dite (T : LRTemplate) (s : Fin T.nS) (i : ℕ) :
    T.sp s i = if hi : i < T.nP then T.singPair s ⟨i, hi⟩ else false := rfl

/-- First-symmetry `4`-vertex class `P_{a - i} ∪ P_{b + i}`. -/
@[expose] def LRTemplate.c4 (T : LRTemplate) (i : ℕ) : Finset (LRVertex T) :=
  T.pSet (T.a - i) ∪ T.pSet (T.b + i)

theorem LRTemplate.c4_eq_union (T : LRTemplate) (i : ℕ) :
    T.c4 i = T.pSet (T.a - i) ∪ T.pSet (T.b + i) := rfl

/-- Second-symmetry `6`-vertex class `P_{d - 1 - i} ∪ P_{c + i} ∪ P_{nP - 1 - i}`. -/
@[expose] def LRTemplate.c6 (T : LRTemplate) (d c i : ℕ) : Finset (LRVertex T) :=
  T.pSet (d - 1 - i) ∪ (T.pSet (c + i) ∪ T.pSet (T.nP - 1 - i))

theorem LRTemplate.c6_eq_union (T : LRTemplate) (d c i : ℕ) :
    T.c6 d c i = T.pSet (d - 1 - i) ∪ (T.pSet (c + i) ∪ T.pSet (T.nP - 1 - i)) := rfl

theorem LRTemplate.pSet_eq_pairSet (T : LRTemplate) (i : Fin T.nP) :
    T.pSet i.1 = T.pairSet i := by simp [LRTemplate.pSet, i.2]

theorem LRTemplate.card_pSet (T : LRTemplate) {m : ℕ} (hm : m < T.nP) :
    (T.pSet m).card = 2 := by
  simp only [LRTemplate.pSet, hm, ↓reduceDIte, LRTemplate.pairSet_eq_pair]
  exact card_pair fun h ↦ Bool.false_ne_true (congrArg Prod.snd (Sum.inl.inj h))

theorem LRTemplate.pSet_nonempty (T : LRTemplate) {m : ℕ} (hm : m < T.nP) :
    (T.pSet m).Nonempty := card_pos.1 (by rw [T.card_pSet hm]; decide)

theorem LRTemplate.card_singSet (T : LRTemplate) (s : Fin T.nS) :
    (T.singSet s).card = 1 := card_singleton _

theorem LRTemplate.pSet_disjoint (T : LRTemplate) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (T.pSet i) (T.pSet j) := by
  by_cases hi : i < T.nP <;> by_cases hj : j < T.nP
  · simp only [LRTemplate.pSet, hi, hj, ↓reduceDIte, LRTemplate.pairSet_eq_pair,
    Finset.disjoint_left,
      mem_insert, mem_singleton]
    rintro _ (rfl | rfl) (h | h) <;> exact hij (congrArg (Fin.val ∘ Prod.fst) (Sum.inl.inj h))
  · simp [LRTemplate.pSet, hj]
  · simp [LRTemplate.pSet, hi]
  · simp [LRTemplate.pSet, hi]

theorem LRTemplate.pSet_inj (T : LRTemplate) {i j : ℕ} (hi : i < T.nP) (_hj : j < T.nP)
    (heq : T.pSet i = T.pSet j) : i = j := by
  by_contra hne
  obtain ⟨x, hx⟩ := T.pSet_nonempty hi
  exact disjoint_left.1 (T.pSet_disjoint hne) hx (heq ▸ hx)

theorem LRTemplate.pSet_disjoint_singSet (T : LRTemplate) (i : ℕ) (s : Fin T.nS) :
    Disjoint (T.pSet i) (T.singSet s) := by
  by_cases hi : i < T.nP
  · simp only [LRTemplate.pSet, hi, ↓reduceDIte, LRTemplate.pairSet_eq_pair,
    LRTemplate.singSet_eq_singleton,
      Finset.disjoint_left, mem_insert, mem_singleton]
    rintro _ (rfl | rfl) h <;> cases h
  · simp [LRTemplate.pSet, hi]

theorem LRTemplate.singSet_disjoint (T : LRTemplate) {s₁ s₂ : Fin T.nS} (h : s₁ ≠ s₂) :
    Disjoint (T.singSet s₁) (T.singSet s₂) :=
  disjoint_singleton.2 fun he ↦ h (Sum.inr.inj he)

theorem LRTemplate.singSet_inj (T : LRTemplate) : Function.Injective T.singSet :=
  fun _ _ h ↦ Sum.inr.inj (singleton_injective h)

theorem LRTemplate.k22_symm (T : LRTemplate) (i j : ℕ) : T.k22 i j = T.k22 j i := by
  by_cases h : i < T.nP ∧ j < T.nP
  · simp only [LRTemplate.k22, h.1, h.2, and_self, ↓reduceDIte]; exact T.pairK22_symm _ _
  · have h' : ¬ (j < T.nP ∧ i < T.nP) := fun ⟨a, b⟩ ↦ h ⟨b, a⟩
    simp [LRTemplate.k22, h, h']

theorem LRTemplate.k22_clean (T : LRTemplate) (i j : ℕ)
    (hc : (i ≤ j + 1 ∧ j ≤ i + 1) ∨ (i = 0 ∧ (j = T.a ∨ j = T.b)) ∨
      (j = 0 ∧ (i = T.a ∨ i = T.b))) : T.k22 i j = false := by
  by_cases h : i < T.nP ∧ j < T.nP
  · simp only [LRTemplate.k22, h, and_self, ↓reduceDIte]
    exact T.pairK22_clean ⟨i, h.1⟩ ⟨j, h.2⟩ hc
  · simp [LRTemplate.k22, h]

section TemplateClassDeg

variable (T : LRTemplate)

theorem LRTemplate.mem_pSet_iff {i : ℕ} (hi : i < T.nP) {x : LRVertex T} :
    x ∈ T.pSet i ↔ ∃ β : Bool, x = .inl (⟨i, hi⟩, β) := by
  simp only [LRTemplate.pSet, hi, ↓reduceDIte, LRTemplate.pairSet_eq_pair, mem_insert,
    mem_singleton]
  exact ⟨fun h ↦ h.elim (fun e ↦ ⟨false, e⟩) (fun e ↦ ⟨true, e⟩),
    fun ⟨β, e⟩ ↦ by cases β <;> simp [e]⟩

theorem LRTemplate.classDeg_pSet_self (ha : 2 ≤ T.a) (hab : T.a < T.b) {i : ℕ} (hi : i < T.nP) :
    classDeg T.toGraph (T.pSet i) (T.pSet i) = some (T.intr i).toNat := by
  refine classDeg_eq_some_iff.2 ⟨T.pSet_nonempty hi, fun x hx ↦ ?_⟩
  obtain ⟨β, rfl⟩ := T.mem_pSet_iff hi |>.1 hx
  simp [LRTemplate.pSet, LRTemplate.intr, hi, T.degInto_pair_pair ha hab]

theorem LRTemplate.classDeg_pSet_consec (ha : 2 ≤ T.a) (hab : T.a < T.b) {i j : ℕ}
    (hi : i < T.nP) (hj : j < T.nP) (hc : i + 1 = j ∨ j + 1 = i) :
    classDeg T.toGraph (T.pSet i) (T.pSet j) = some 1 := by
  refine classDeg_eq_some_iff.2 ⟨T.pSet_nonempty hi, fun x hx ↦ ?_⟩
  obtain ⟨β, rfl⟩ := T.mem_pSet_iff hi |>.1 hx
  have hne : i ≠ j := by omega
  simp only [LRTemplate.pSet, hj, ↓reduceDIte, T.degInto_pair_pair ha hab, hne, hc, ↓reduceIte]

theorem LRTemplate.classDeg_pSet_P0 (ha : 2 ≤ T.a) (hab : T.a < T.b) (hb : T.b < T.nP)
    {i : ℕ} (hi : i = T.a ∨ i = T.b) :
    classDeg T.toGraph (T.pSet i) (T.pSet 0) = some 1 := by
  have hi_lt : i < T.nP := by omega
  have h0_lt : 0 < T.nP := by omega
  refine classDeg_eq_some_iff.2 ⟨T.pSet_nonempty hi_lt, fun x hx ↦ ?_⟩
  obtain ⟨β, rfl⟩ := T.mem_pSet_iff hi_lt |>.1 hx
  simp only [LRTemplate.pSet, h0_lt, ↓reduceDIte, T.degInto_pair_pair ha hab]
  rcases hi with rfl | rfl
  · simp [show T.a ≠ 0 by omega]
  · simp [show T.b ≠ 0 by omega, show T.b ≠ T.a by omega]

theorem LRTemplate.classDeg_P0_c4_zero (ha : 2 ≤ T.a) (hab : T.a < T.b) (hb : T.b < T.nP) :
    classDeg T.toGraph (T.pSet 0) (T.c4 0) = some 2 ∧
    classDeg T.toGraph (T.c4 0) (T.pSet 0) = some 1 := by
  have h0 : 0 < T.nP := by omega
  have ha' : T.a < T.nP := by omega
  refine ⟨classDeg_eq_some_iff.2 ⟨T.pSet_nonempty h0, fun x hx ↦ ?_⟩,
    classDeg_union_left (T.classDeg_pSet_P0 ha hab hb (Or.inl rfl))
      (T.classDeg_pSet_P0 ha hab hb (Or.inr rfl))⟩
  obtain ⟨β, rfl⟩ := (T.mem_pSet_iff h0).1 hx
  simp only [LRTemplate.c4, Nat.sub_zero, Nat.add_zero]
  rw [degInto_union (T.pSet_disjoint (by omega))]
  have n0a : 0 ≠ T.a := by omega
  have n0b : 0 ≠ T.b := by omega
  have n1a : 1 ≠ T.a := by omega
  have n1b : 1 ≠ T.b := by omega
  cases β <;> simp [LRTemplate.pSet, ha', hb, T.degInto_pair_pair ha hab, n0a, n0b, n1a, n1b] <;>
    omega

theorem LRTemplate.classDeg_pSet_k22 (ha : 2 ≤ T.a) (hab : T.a < T.b) {i j : ℕ}
    (hi : i < T.nP) (hj : j < T.nP) (hnc : ¬ (i ≤ j + 1 ∧ j ≤ i + 1))
    (hn0 : ¬ (i = 0 ∧ (j = T.a ∨ j = T.b))) (hn1 : ¬ (j = 0 ∧ (i = T.a ∨ i = T.b))) :
    classDeg T.toGraph (T.pSet i) (T.pSet j) = some (2 * (T.k22 i j).toNat) := by
  refine classDeg_eq_some_iff.2 ⟨T.pSet_nonempty hi, fun x hx ↦ ?_⟩
  obtain ⟨β, rfl⟩ := T.mem_pSet_iff hi |>.1 hx
  simp only [LRTemplate.pSet, LRTemplate.k22, hi, hj, and_self, ↓reduceDIte,
    T.degInto_pair_pair ha hab]
  split_ifs <;> omega

theorem LRTemplate.classDeg_pSet_singSet (ha : 2 ≤ T.a) (hab : T.a < T.b) {i : ℕ}
    (hi : i < T.nP) (s : Fin T.nS) :
    classDeg T.toGraph (T.pSet i) (T.singSet s) = some (T.sp s i).toNat ∧
    classDeg T.toGraph (T.singSet s) (T.pSet i) = some (2 * (T.sp s i).toNat) := by
  refine ⟨classDeg_eq_some_iff.2 ⟨T.pSet_nonempty hi, fun x hx ↦ ?_⟩, ?_⟩
  · obtain ⟨β, rfl⟩ := T.mem_pSet_iff hi |>.1 hx
    simp [LRTemplate.sp, hi, T.degInto_pair_sing ha hab]
  · simp only [LRTemplate.singSet_eq_singleton]
    rw [classDeg_singleton_left]
    simp [LRTemplate.pSet, LRTemplate.sp, hi, T.degInto_sing_pair ha hab]

theorem LRTemplate.classDeg_singSet_singSet (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (s₁ s₂ : Fin T.nS) :
    classDeg T.toGraph (T.singSet s₁) (T.singSet s₂) = some (T.singEdge s₁ s₂).toNat := by
  have h := classDeg_singleton_left (G := T.toGraph) (Sum.inr s₁) (T.singSet s₂)
  rw [T.degInto_sing_sing ha hab] at h
  exact h

end TemplateClassDeg

/-- Package asserting that an `LRTemplate` `T` is the exact canonical tail template of a
long-refinement graph `T.toGraph` (`|LRVertex T| > 1`). -/
structure ValidLRTemplate (T : LRTemplate) : Prop where
  /-- `T.toGraph` is a long-refinement graph. -/
  isLR : IsLongRefinement T.toGraph
  /-- `2 ≤ T.a`. -/
  ha2 : 2 ≤ T.a
  /-- `T.b = T.a + 1 ∨ T.b = T.a + 2`. -/
  hb_dist : T.b = T.a + 1 ∨ T.b = T.a + 2
  /-- `T.b < T.nP`. -/
  hb_lt : T.b < T.nP
  /-- `numPairs isLR = T.nP`. -/
  numPairs_eq : numPairs isLR = T.nP
  /-- `pairRound isLR = T.nP + T.nS - 1`. -/
  pairRound_eq : pairRound isLR = T.nP + T.nS - 1
  /-- Each `tailPair isLR k` equals `T.pSet k`. -/
  tailPair_eq : ∀ k : Fin (numPairs isLR), tailPair isLR k = T.pSet k.1
  /-- `singletonClasses isLR` is `univ.image T.singSet`. -/
  sing_eq : singletonClasses isLR = univ.image T.singSet
  /-- `{P_a, P_b}` is the split pair at round `p = pairRound isLR`. -/
  split_p : IsSplitPair T.toGraph (pairRound isLR) (T.pSet T.a) (T.pSet T.b)

namespace ValidLRTemplate

variable {T : LRTemplate}

theorem hab (h : ValidLRTemplate T) : T.a < T.b := by have := h.hb_dist; omega
theorem ha_lt (h : ValidLRTemplate T) : T.a < T.nP := lt_trans h.hab h.hb_lt
theorem hnP4 (h : ValidLRTemplate T) : 4 ≤ T.nP := by
  have := h.ha2; have := h.hab; have := h.hb_lt; omega
theorem hcard_gt1 (h : ValidLRTemplate T) : 1 < Fintype.card (LRVertex T) := by
  rw [T.card_vertex]; have := h.hnP4; omega
theorem hp3 (h : ValidLRTemplate T) : 3 ≤ pairRound h.isLR := by
  rw [h.pairRound_eq]; have := h.hnP4; omega

theorem partition_p (h : ValidLRTemplate T) :
    colorPartition T.toGraph (pairRound h.isLR) =
      univ.image T.singSet ∪ (range T.nP).image T.pSet := by
  rw [(colorPartition_pairRound_eq h.isLR).1, h.sing_eq, union_comm]
  congr 1; ext C; simp only [mem_image, mem_range]
  have hspec := tailPair_partition_spec h.isLR
  refine ⟨fun hC ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := hspec.2.2.2.2.1 C hC
    exact ⟨k.1, by have := k.2; have := h.numPairs_eq; omega, (h.tailPair_eq k).symm⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < numPairs h.isLR := by have := h.numPairs_eq; omega
    rw [← h.tailPair_eq ⟨i, hi'⟩]; exact hspec.2.2.1 _

end ValidLRTemplate

/-- Every long-refinement graph `G` with `|V| > 1` is isomorphic to `T.toGraph` for a
`ValidLRTemplate T` whose isomorphism maps `pSet` to `tailPair` and `singSet` to
`singletonClasses`. -/
theorem exists_validLRTemplate {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V) :
    ∃ (T : LRTemplate) (hT : ValidLRTemplate T) (e : T.toGraph ≃g G),
      pairRound hT.isLR = pairRound hG ∧
      numPairs hT.isLR = numPairs hG ∧
      (∀ i : ℕ, (T.pSet i).map e.toEquiv.toEmbedding =
        if hi : i < numPairs hG then tailPair hG ⟨i, hi⟩ else ∅) ∧
      (∀ s : Fin T.nS, (T.singSet s).map e.toEquiv.toEmbedding ∈ singletonClasses hG) ∧
      (∀ S ∈ singletonClasses hG, ∃ s : Fin T.nS,
        (T.singSet s).map e.toEquiv.toEmbedding = S) := by
  classical
  obtain ⟨T, e, hnp, ha2, hab, hb, hbdist, _, _, _, hp_eq, hsp_ab, hmapP, hmapS, hsurjS⟩ :=
    exists_lrTemplate_iso hG hcard
  have hLR : IsLongRefinement T.toGraph :=
    (PaperLib.SimpleGraph.isLongRefinement_iff_of_iso e).2 hG
  have hcard_eq : Fintype.card (LRVertex T) = Fintype.card V := Fintype.card_congr e.toEquiv
  have hall2 : ∀ r : ℕ, (∀ C ∈ colorPartition T.toGraph r, C.card ≤ 2) ↔
      (∀ D ∈ colorPartition G r, D.card ≤ 2) := fun r ↦
    ⟨fun h D hD ↦ by
      let C := D.map e.symm.toEquiv.toEmbedding
      have hCD : C.map e.toEquiv.toEmbedding = D := by
        ext x; simp only [C, mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨z, hz, h1⟩, h2⟩ ↦ by
            have : z = x := by rw [← h2, ← h1]; exact (e.apply_symm_apply z).symm
            exact this ▸ hz,
          fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
      rw [← hCD, card_map]
      exact h C ((mem_colorPartition_map_iso e r C).1 (hCD ▸ hD)),
     fun h C hC ↦ by
      rw [← card_map e.toEquiv.toEmbedding]
      exact h _ ((mem_colorPartition_map_iso e r C).2 hC)⟩
  have hpT : pairRound hLR = pairRound hG := le_antisymm
    (pairRound_le_of hLR ((hall2 _).2 (fun _ h ↦ card_le_two_of_pairRound_le hG le_rfl h)))
    (pairRound_le_of hG ((hall2 _).1 (fun _ h ↦ card_le_two_of_pairRound_le hLR le_rfl h)))
  have hnpT : numPairs hLR = numPairs hG := by simp only [numPairs_eq_sub]; rw [hcard_eq, hpT]
  have hsplit_map : ∀ (r : ℕ) (hrT : r + 1 < Fintype.card (LRVertex T)),
      (splitClass hLR r hrT).map e.toEquiv.toEmbedding =
        splitClass hG r (hcard_eq ▸ hrT) := by
    intro r hrT
    have hmem : splitClass hLR r hrT ∈
        colorPartition T.toGraph r \ colorPartition T.toGraph (r + 1) :=
      (splitClass_spec hLR hrT).2.1 ▸ mem_singleton_self _
    obtain ⟨hm0, hm1⟩ := mem_sdiff.1 hmem
    exact splitClass_eq_of_sdiff hG (hcard_eq ▸ hrT)
      ((mem_colorPartition_map_iso e r _).2 hm0)
      (fun h ↦ hm1 ((mem_colorPartition_map_iso e (r + 1) _).1 h))
  have htail : ∀ k : Fin (numPairs hLR), tailPair hLR k = T.pSet k.1 := by
    intro k
    have hkP : k.1 < T.nP := by have := k.2; omega
    apply Finset.map_injective e.toEquiv.toEmbedding
    simp only [LRTemplate.pSet, hkP, ↓reduceDIte, hmapP ⟨k.1, hkP⟩, tailPair_eq_splitClass]
    rw [hsplit_map]; simp only [hpT]; rfl
  have hsing : singletonClasses hLR = univ.image T.singSet := by
    ext C; simp only [singletonClasses_eq_filter, mem_filter, mem_image, mem_univ, true_and]
    refine ⟨fun ⟨hC, hc1⟩ ↦ ?_, ?_⟩
    · have hDm : C.map e.toEquiv.toEmbedding ∈ singletonClasses hG :=
        mem_filter.2 ⟨hpT ▸ (mem_colorPartition_map_iso e _ C).2 hC, by rwa [card_map]⟩
      obtain ⟨s, hs⟩ := hsurjS _ hDm
      exact ⟨s, Finset.map_injective e.toEquiv.toEmbedding hs⟩
    · rintro ⟨s, rfl⟩
      have hSm := mem_filter.1 (hmapS s)
      exact ⟨(mem_colorPartition_map_iso e _ _).1 (hpT.symm ▸ hSm.1), T.card_singSet s⟩
  have hsp_T : IsSplitPair T.toGraph (pairRound hLR) (T.pSet T.a) (T.pSet T.b) := by
    have ha' : T.a < T.nP := lt_trans hab hb
    refine ⟨hpT ▸ hsp_ab.1, fun h ↦ by have := T.pSet_inj ha' hb h; omega, ?_⟩
    ext C; simp only [mem_sdiff, mem_insert, mem_singleton]
    rw [← mem_colorPartition_map_iso e (pairRound hLR) C,
      ← mem_colorPartition_map_iso e (pairRound hLR - 1) C, hpT, ← mem_sdiff,
      hsp_ab.2.2, mem_insert, mem_singleton]
    have hma : (T.pSet T.a).map e.toEquiv.toEmbedding = tailPair hG ⟨T.a, hnp ▸ ha'⟩ := by
      simpa [LRTemplate.pSet, ha'] using hmapP ⟨T.a, ha'⟩
    have hmb : (T.pSet T.b).map e.toEquiv.toEmbedding = tailPair hG ⟨T.b, hnp ▸ hb⟩ := by
      simpa [LRTemplate.pSet, hb] using hmapP ⟨T.b, hb⟩
    rw [← hma, ← hmb]
    exact ⟨fun h ↦ h.imp (fun h1 ↦ Finset.map_injective _ h1) (fun h2 ↦ Finset.map_injective _ h2),
      fun h ↦ h.imp (congrArg _) (congrArg _)⟩
  have hVT : ValidLRTemplate T :=
    { isLR := hLR, ha2 := ha2, hb_dist := hbdist, hb_lt := hb
      numPairs_eq := hnpT.trans hnp.symm, pairRound_eq := hpT.trans hp_eq
      tailPair_eq := htail, sing_eq := hsing, split_p := hsp_T }
  refine ⟨T, hVT, e, hpT, hnpT, fun i ↦ ?_, hmapS, hsurjS⟩
  by_cases hi : i < numPairs hG
  · have hi' : i < T.nP := hnp ▸ hi
    simp only [LRTemplate.pSet, hi', hi, ↓reduceDIte]
    exact hmapP ⟨i, hi'⟩
  · have hi' : ¬ i < T.nP := hnp ▸ hi
    simp [LRTemplate.pSet, hi, hi']

/-! ### Lemmas 4.7–4.13 on `ValidLRTemplate` -/

/-- The parameter `ℓ_{4 → 2} := min (nP - 1 - b) a` (`main.tex:640`). -/
@[expose] def LRTemplate.l42 (T : LRTemplate) : ℕ :=
  min (T.nP - 1 - T.b) T.a

/-- The parameter `ℓ := nP - 1 - b` (`main.tex:704, 739`). -/
@[expose] def LRTemplate.ell (T : LRTemplate) : ℕ :=
  T.nP - 1 - T.b

theorem LRTemplate.ell_eq_sub (T : LRTemplate) : T.ell = T.nP - 1 - T.b := rfl

/-- **Lemma 4.7** (`lem:first-symmetry`, `main.tex:642-651`) in canonical `LRTemplate` coordinates,
including the split pairs `{P_{a-h}, P_{b+h}}`, splitting classes `C_{p-h-1} = c4 h`, and cross-
balance `k22 (a - h) (b + h + 1) = k22 (a - h - 1) (b + h)`. -/
theorem ValidLRTemplate.first_symmetry {T : LRTemplate} (hT : ValidLRTemplate T) :
    (∀ h ≤ T.l42,
      2 ≤ pairRound hT.isLR - h - 1 ∧
      IsSplitPair T.toGraph (pairRound hT.isLR - h) (T.pSet (T.a - h)) (T.pSet (T.b + h)) ∧
      (∃ hlt : (pairRound hT.isLR - h - 1) + 1 < Fintype.card (LRVertex T),
        splitClass hT.isLR (pairRound hT.isLR - h - 1) hlt = T.c4 h) ∧
      colorPartition T.toGraph (pairRound hT.isLR - h - 1) =
        univ.image T.singSet ∪ (Iic h).image T.c4 ∪
          ((range T.nP).filter
            (fun i ↦ i + h < T.a ∨ (T.a < i ∧ i < T.b) ∨ T.b + h < i)).image T.pSet) ∧
    (∀ h < T.l42, T.k22 (T.a - h) (T.b + h + 1) = T.k22 (T.a - h - 1) (T.b + h)) := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hl_le : T.l42 ≤ T.nP - 1 - T.b ∧ T.l42 ≤ T.a := ⟨min_le_left _ _, min_le_right _ _⟩
  have hge2 : ∀ h ≤ T.l42, 2 ≤ pairRound hT.isLR - h - 1 := fun h hh ↦ by
    rw [hT.pairRound_eq]; omega
  have hlt_card : ∀ h ≤ T.l42, (pairRound hT.isLR - h - 1) + 1 < Fintype.card (LRVertex T) :=
    fun h hh ↦ by rw [T.card_vertex, hT.pairRound_eq]; omega
  have hmain : ∀ (h : ℕ) (hh : h ≤ T.l42),
      IsSplitPair T.toGraph (pairRound hT.isLR - h) (T.pSet (T.a - h)) (T.pSet (T.b + h)) ∧
      splitClass hT.isLR (pairRound hT.isLR - h - 1) (hlt_card h hh) = T.c4 h ∧
      colorPartition T.toGraph (pairRound hT.isLR - h - 1) =
        univ.image T.singSet ∪ (Iic h).image T.c4 ∪
          ((range T.nP).filter
            (fun i ↦ i + h < T.a ∨ (T.a < i ∧ i < T.b) ∨ T.b + h < i)).image T.pSet ∧
      (0 < h → T.k22 (T.a - (h - 1)) (T.b + h) = T.k22 (T.a - h) (T.b + (h - 1))) := by
    intro h; induction h with
    | zero =>
      intro hh
      have hsp : IsSplitPair T.toGraph (pairRound hT.isLR - 0)
          (T.pSet (T.a - 0)) (T.pSet (T.b + 0)) := by simpa using hT.split_p
      have h0add : (pairRound hT.isLR - 0 - 1) + 1 = pairRound hT.isLR - 0 := by
        have := hge2 0 hh; omega
      obtain ⟨_, _, _, hC, hπ⟩ :=
        splitClass_eq_union_of_isSplitPair hT.isLR (hlt_card 0 hh) (h0add.symm ▸ hsp)
      have hπ0 : colorPartition T.toGraph (pairRound hT.isLR - 0 - 1) =
          insert (T.pSet (T.a - 0) ∪ T.pSet (T.b + 0))
            (((colorPartition T.toGraph (pairRound hT.isLR - 0)).erase (T.pSet (T.a - 0))).erase
              (T.pSet (T.b + 0))) := by
        simpa only [h0add, Nat.add_sub_cancel] using hπ
      refine ⟨hsp, hC, ?_, fun h0 ↦ by omega⟩
      rw [hπ0]
      simp only [Nat.sub_zero, Nat.add_zero, hT.partition_p, Iic_zero, image_singleton]
      ext X; simp only [mem_insert, mem_singleton, mem_erase, mem_union, mem_image, mem_univ,
        true_and, mem_filter, mem_range, LRTemplate.c4, Nat.sub_zero, Nat.add_zero]
      constructor
      · rintro (rfl | ⟨hXnb, hXna, ⟨s, rfl⟩ | ⟨i, hi, rfl⟩⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl ⟨s, rfl⟩)
        · right; refine ⟨i, ⟨hi, ?_⟩, rfl⟩
          have hia : i ≠ T.a := fun e ↦ hXna (e ▸ rfl)
          have hib : i ≠ T.b := fun e ↦ hXnb (e ▸ rfl)
          omega
      · rintro ((⟨s, rfl⟩ | rfl) | ⟨i, ⟨hi, hcond⟩, rfl⟩)
        · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inl ⟨s, rfl⟩⟩
          · have hc := congrArg Finset.card e
            rw [T.card_singSet, T.card_pSet hb] at hc; omega
          · have hc := congrArg Finset.card e
            rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
        · exact Or.inl rfl
        · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inr ⟨i, hi, rfl⟩⟩
          · have := T.pSet_inj hi hb e; omega
          · have := T.pSet_inj hi (by omega) e; omega
    | succ h' ih =>
      intro hh
      obtain ⟨_, hC', hπ', _⟩ := ih (by omega)
      have hr_eq : pairRound hT.isLR - h' - 1 = pairRound hT.isLR - (h' + 1) := by
        have := hge2 h' (by omega); omega
      have hpos : 0 < pairRound hT.isLR - (h' + 1) := by have := hge2 h' (by omega); omega
      have hr_lt : (pairRound hT.isLR - (h' + 1)) + 1 < Fintype.card (LRVertex T) := by
        simpa only [hr_eq] using hlt_card h' (by omega)
      have hC_eq : splitClass hT.isLR (pairRound hT.isLR - (h' + 1)) hr_lt = T.c4 h' := by
        convert hC' using 2
      have hπ_cur : colorPartition T.toGraph (pairRound hT.isLR - (h' + 1)) = _ := hr_eq ▸ hπ'
      let ia := T.a - (h' + 1); let ib := T.b + (h' + 1)
      let ja := T.a - h'; let jb := T.b + h'
      have hia_lt : ia < T.nP := by omega
      have hib_lt : ib < T.nP := by omega
      have hja_lt : ja < T.nP := by omega
      have hjb_lt : jb < T.nP := by omega
      have hia_mem : T.pSet ia ∈ colorPartition T.toGraph (pairRound hT.isLR - (h' + 1)) := by
        rw [hπ_cur]; exact mem_union_right _ (mem_image.2 ⟨ia, mem_filter.2
          ⟨mem_range.2 hia_lt, Or.inl (by omega)⟩, rfl⟩)
      have hib_mem : T.pSet ib ∈ colorPartition T.toGraph (pairRound hT.isLR - (h' + 1)) := by
        rw [hπ_cur]; exact mem_union_right _ (mem_image.2 ⟨ib, mem_filter.2
          ⟨mem_range.2 hib_lt, Or.inr (Or.inr (by omega))⟩, rfl⟩)
      have hda1 : classDeg T.toGraph (T.pSet ja) (T.pSet ia) = some 1 :=
        T.classDeg_pSet_consec ha2 hab hja_lt hia_lt (Or.inr (by omega))
      have hdb1 : classDeg T.toGraph (T.pSet jb) (T.pSet ia) = some (2 * (T.k22 jb ia).toNat) :=
        T.classDeg_pSet_k22 ha2 hab hjb_lt hia_lt (by omega) (by omega) (by omega)
      have hda2 : classDeg T.toGraph (T.pSet ja) (T.pSet ib) = some (2 * (T.k22 ja ib).toNat) :=
        T.classDeg_pSet_k22 ha2 hab hja_lt hib_lt (by omega) (by omega) (by omega)
      have hdb2 : classDeg T.toGraph (T.pSet jb) (T.pSet ib) = some 1 :=
        T.classDeg_pSet_consec ha2 hab hjb_lt hib_lt (Or.inl (by omega))
      have huA : IsUnbalancedWrt T.toGraph
          (splitClass hT.isLR (pairRound hT.isLR - (h' + 1)) hr_lt) (T.pSet ia) := by
        rw [hC_eq]
        exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right hda1 hdb1 (by omega)
      have huB : IsUnbalancedWrt T.toGraph
          (splitClass hT.isLR (pairRound hT.isLR - (h' + 1)) hr_lt) (T.pSet ib) := by
        rw [hC_eq]
        exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right hda2 hdb2 (by omega)
      have hneAB : T.pSet ia ≠ T.pSet ib := fun e ↦ by
        have := T.pSet_inj hia_lt hib_lt e; omega
      obtain ⟨hsp, hC_new, hπ_new⟩ :=
        isSplitPair_of_two_unbalanced hT.isLR hpos hr_lt hia_mem hib_mem hneAB huA huB
      have hsp_next : IsSplitPair T.toGraph ((pairRound hT.isLR - (h' + 1)) + 1)
          (T.pSet ja) (T.pSet jb) := by
        have hidx : (pairRound hT.isLR - (h' + 1)) + 1 = pairRound hT.isLR - h' := by omega
        exact hidx ▸ (ih (by omega)).1
      have heod := (equal_opposite_deg_diff hT.isLR hpos hr_lt hsp hsp_next hda1 hda2 hdb1 hdb2).1
      have hk_eq : T.k22 ja ib = T.k22 ia jb := by
        rw [T.k22_symm ia jb]
        cases h1 : T.k22 ja ib <;> cases h2 : T.k22 jb ia <;> simp [h1, h2] at heod ⊢
      refine ⟨hsp, hC_new, ?_, fun _ ↦ hk_eq⟩
      have hcard_c4 : ∀ j ≤ h' + 1, (T.c4 j).card = 4 := fun j hj ↦ by
        dsimp [LRTemplate.c4]
        rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega)]
      rw [hπ_new, hπ_cur]
      ext X; simp only [mem_insert, mem_erase, mem_union, mem_image, mem_univ, true_and,
        mem_Iic, mem_filter, mem_range]
      constructor
      · rintro (rfl | ⟨hXnb, hXna, (⟨s, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨i, ⟨hi, hcond⟩, rfl⟩⟩)
        · exact Or.inl (Or.inr ⟨h' + 1, le_rfl, rfl⟩)
        · exact Or.inl (Or.inl ⟨s, rfl⟩)
        · exact Or.inl (Or.inr ⟨j, by omega, rfl⟩)
        · right; refine ⟨i, ⟨hi, ?_⟩, rfl⟩
          have n1 : i ≠ ia := fun e ↦ hXna (e ▸ rfl)
          have n2 : i ≠ ib := fun e ↦ hXnb (e ▸ rfl)
          omega
      · rintro ((⟨s, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨i, ⟨hi, hcond⟩, rfl⟩)
        · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inl (Or.inl ⟨s, rfl⟩)⟩ <;>
            (have hc := congrArg Finset.card e;
              rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega)
        · by_cases hje : j = h' + 1
          · exact Or.inl (hje ▸ rfl)
          · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inl (Or.inr ⟨j, by omega, rfl⟩)⟩ <;>
              (have hc := congrArg Finset.card e;
                rw [hcard_c4 j hj, T.card_pSet (by omega)] at hc; omega)
        · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inr ⟨i, ⟨hi, by omega⟩, rfl⟩⟩
          · have := T.pSet_inj hi hib_lt e; omega
          · have := T.pSet_inj hi hia_lt e; omega
  exact ⟨fun h hh ↦ ⟨hge2 h hh, (hmain h hh).1, ⟨hlt_card h hh, (hmain h hh).2.1⟩,
      (hmain h hh).2.2.1⟩,
    fun h hh ↦ by
      simpa [Nat.sub_sub, ← Nat.add_assoc] using (hmain (h + 1) hh).2.2.2 (Nat.succ_pos h)⟩

/-- **Lemma 4.8** (`lem:first-symmetry-neighbours`, `main.tex:707-714`) in canonical `LRTemplate`
coordinates, including exact boolean symmetries for `intr`, `sp`, and `k22` on every `c4 h`
(`h < l42`). -/
theorem ValidLRTemplate.first_symmetry_neighbours {T : LRTemplate} (hT : ValidLRTemplate T) :
    (∀ h < T.l42,
      let d := 1 + 2 * (T.k22 (T.a - h) (T.b + h + 1)).toNat
      (d = 1 ∨ d = 3) ∧
      classDeg T.toGraph (T.c4 h) (T.c4 (h + 1)) = some d ∧
      classDeg T.toGraph (T.c4 (h + 1)) (T.c4 h) = some d ∧
      T.intr (T.a - h) = T.intr (T.b + h) ∧
      classDeg T.toGraph (T.c4 h) (T.c4 h) =
        some ((T.intr (T.a - h)).toNat +
          if h = 0 ∧ T.b = T.a + 1 then 1 else 2 * (T.k22 (T.a - h) (T.b + h)).toNat) ∧
      (∀ s : Fin T.nS, T.sp s (T.a - h) = T.sp s (T.b + h)) ∧
      (∀ j < T.nP, (j + h + 1 < T.a ∨ (T.a < j ∧ j < T.b) ∨ T.b + h + 1 < j) →
        ¬ (h = 0 ∧ j = 0) → ¬ (h = 0 ∧ T.b = T.a + 2 ∧ j = T.a + 1) →
        T.k22 j (T.a - h) = T.k22 j (T.b + h)) ∧
      (∀ i, i + 2 ≤ h →
        T.k22 (T.a - h) (T.a - i) = T.k22 (T.b + h) (T.a - i) ∧
        classDeg T.toGraph (T.c4 h) (T.c4 i) = some (4 * (T.k22 (T.a - h) (T.a - i)).toNat) ∧
        classDeg T.toGraph (T.c4 i) (T.c4 h) = some (4 * (T.k22 (T.a - h) (T.a - i)).toNat))) ∧
    (∀ h < T.l42, ∀ C ∈ colorPartition T.toGraph (pairRound hT.isLR - h - 2),
      C ≠ (if h = 0 then T.pSet 0 else T.c4 (h - 1)) →
      C ≠ T.c4 h → C ≠ T.c4 (h + 1) →
      ¬ (h = 0 ∧ T.b = T.a + 2 ∧ C = T.pSet (T.a + 1)) →
      (classDeg T.toGraph (T.c4 h) C = some 0 ∧ classDeg T.toGraph C (T.c4 h) = some 0) ∨
      (classDeg T.toGraph (T.c4 h) C = some C.card ∧ classDeg T.toGraph C (T.c4 h) = some 4)) := by
  obtain ⟨hfs, hcross⟩ := hT.first_symmetry
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt; have hbd := hT.hb_dist
  have hl : T.l42 ≤ T.nP - 1 - T.b ∧ T.l42 ≤ T.a := ⟨min_le_left _ _, min_le_right _ _⟩
  have hbal_c4 : ∀ h < T.l42, ∀ D ∈ colorPartition T.toGraph (pairRound hT.isLR - h - 2),
      IsBalancedWrt T.toGraph (T.c4 h) D := fun h hh D hD ↦ by
    have hge := (hfs (h + 1) hh).1
    have hidx : (pairRound hT.isLR - h - 2) + 1 = pairRound hT.isLR - h - 1 := by omega
    have hmem : T.c4 h ∈ colorPartition T.toGraph (pairRound hT.isLR - h - 1) := by
      rw [(hfs h (by omega)).2.2.2]
      exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨h, mem_Iic.2 le_rfl, rfl⟩))
    exact isBalancedWrt_of_mem_succ (hidx ▸ hmem) hD
  have hπ2 : ∀ h < T.l42, colorPartition T.toGraph (pairRound hT.isLR - h - 2) =
      univ.image T.singSet ∪ (Iic (h + 1)).image T.c4 ∪
        ((range T.nP).filter
          (fun i ↦ i + (h + 1) < T.a ∨ (T.a < i ∧ i < T.b) ∨ T.b + (h + 1) < i)).image T.pSet :=
    fun h hh ↦ by simpa only [Nat.sub_sub] using (hfs (h + 1) hh).2.2.2
  have hpair_sym : ∀ h < T.l42, ∀ j < T.nP,
      (j + h + 1 < T.a ∨ (T.a < j ∧ j < T.b) ∨ T.b + h + 1 < j) →
      ¬ (h = 0 ∧ j = 0) → ¬ (h = 0 ∧ T.b = T.a + 2 ∧ j = T.a + 1) →
      T.k22 j (T.a - h) = T.k22 j (T.b + h) := by
    intro h hh j hj hcond hn00 hnmid
    have hjm : T.pSet j ∈ colorPartition T.toGraph (pairRound hT.isLR - h - 2) := by
      rw [hπ2 h hh]; exact mem_union_right _ (mem_image.2 ⟨j, mem_filter.2
        ⟨mem_range.2 hj, by omega⟩, rfl⟩)
    have d1 := T.classDeg_pSet_k22 ha2 hab (i := T.a - h) (j := j) (by omega) hj
      (by omega) (by omega) (by omega)
    have d2 := T.classDeg_pSet_k22 ha2 hab (i := T.b + h) (j := j) (by omega) hj
      (by omega) (by omega) (by omega)
    have he := eq_of_isBalancedWrt_of_subsets (hbal_c4 h hh _ hjm)
      subset_union_left subset_union_right d1 d2
    rw [T.k22_symm j (T.a - h), T.k22_symm j (T.b + h)]
    cases b1 : T.k22 (T.a - h) j <;> cases b2 : T.k22 (T.b + h) j <;> simp [b1, b2] at he ⊢
  have hpart1 : ∀ h < T.l42,
      let d := 1 + 2 * (T.k22 (T.a - h) (T.b + h + 1)).toNat
      (d = 1 ∨ d = 3) ∧
      classDeg T.toGraph (T.c4 h) (T.c4 (h + 1)) = some d ∧
      classDeg T.toGraph (T.c4 (h + 1)) (T.c4 h) = some d ∧
      T.intr (T.a - h) = T.intr (T.b + h) ∧
      classDeg T.toGraph (T.c4 h) (T.c4 h) =
        some ((T.intr (T.a - h)).toNat +
          if h = 0 ∧ T.b = T.a + 1 then 1 else 2 * (T.k22 (T.a - h) (T.b + h)).toNat) ∧
      (∀ s : Fin T.nS, T.sp s (T.a - h) = T.sp s (T.b + h)) ∧
      (∀ j < T.nP, (j + h + 1 < T.a ∨ (T.a < j ∧ j < T.b) ∨ T.b + h + 1 < j) →
        ¬ (h = 0 ∧ j = 0) → ¬ (h = 0 ∧ T.b = T.a + 2 ∧ j = T.a + 1) →
        T.k22 j (T.a - h) = T.k22 j (T.b + h)) ∧
      (∀ i, i + 2 ≤ h →
        T.k22 (T.a - h) (T.a - i) = T.k22 (T.b + h) (T.a - i) ∧
        classDeg T.toGraph (T.c4 h) (T.c4 i) = some (4 * (T.k22 (T.a - h) (T.a - i)).toNat) ∧
        classDeg T.toGraph (T.c4 i) (T.c4 h) = some (4 * (T.k22 (T.a - h) (T.a - i)).toNat)) := by
    intro h hh
    have hk := hcross h hh
    have hd13 : 1 + 2 * (T.k22 (T.a - h) (T.b + h + 1)).toNat = 1 ∨
        1 + 2 * (T.k22 (T.a - h) (T.b + h + 1)).toNat = 3 := by
      cases T.k22 (T.a - h) (T.b + h + 1) <;> simp
    have hdisj1 : Disjoint (T.pSet (T.a - (h + 1))) (T.pSet (T.b + (h + 1))) :=
      T.pSet_disjoint (by omega)
    have hdisj0 : Disjoint (T.pSet (T.a - h)) (T.pSet (T.b + h)) := T.pSet_disjoint (by omega)
    have hc4_fwd : classDeg T.toGraph (T.c4 h) (T.c4 (h + 1)) =
        some (1 + 2 * (T.k22 (T.a - h) (T.b + h + 1)).toNat) := by
      apply classDeg_union_left
      · exact classDeg_union_right hdisj1
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
      · rw [hk, T.k22_symm (T.a - h - 1), add_comm 1]
        have htmp := T.classDeg_pSet_k22 ha2 hab (i := T.b + h) (j := T.a - h - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        exact classDeg_union_right hdisj1 (by simpa only [Nat.sub_sub] using htmp)
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
    have hc4_bwd : classDeg T.toGraph (T.c4 (h + 1)) (T.c4 h) =
        some (1 + 2 * (T.k22 (T.a - h) (T.b + h + 1)).toNat) := by
      apply classDeg_union_left
      · rw [hk]
        have htmp := T.classDeg_pSet_k22 ha2 hab (i := T.a - h - 1) (j := T.b + h)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        exact classDeg_union_right hdisj0
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
          (by simpa only [Nat.sub_sub] using htmp)
      · rw [T.k22_symm (T.a - h), add_comm 1]
        exact classDeg_union_right hdisj0
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
    have hself_mem : T.c4 h ∈ colorPartition T.toGraph (pairRound hT.isLR - h - 2) := by
      rw [hπ2 h hh]; exact mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨h, mem_Iic.2 (by omega), rfl⟩))
    let cross0 : ℕ := if h = 0 ∧ T.b = T.a + 1 then 1 else 2 * (T.k22 (T.a - h) (T.b + h)).toNat
    have hcross_ab : classDeg T.toGraph (T.pSet (T.a - h)) (T.pSet (T.b + h)) = some cross0 ∧
        classDeg T.toGraph (T.pSet (T.b + h)) (T.pSet (T.a - h)) = some cross0 := by
      by_cases hc0 : h = 0 ∧ T.b = T.a + 1
      · simp only [cross0, hc0, and_self, ↓reduceIte]
        exact ⟨T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)),
          T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega))⟩
      · simp only [cross0, hc0, ↓reduceIte]
        have hn1 : ¬ (T.a - h = 0 ∧ (T.b + h = T.a ∨ T.b + h = T.b)) := by omega
        have hn2 : ¬ (T.b + h = 0 ∧ (T.a - h = T.a ∨ T.a - h = T.b)) := by omega
        refine ⟨T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) hn1 hn2, ?_⟩
        rw [T.k22_symm]
        exact T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) hn2 hn1
    have hself_a : classDeg T.toGraph (T.pSet (T.a - h)) (T.c4 h) =
        some ((T.intr (T.a - h)).toNat + cross0) :=
      classDeg_union_right hdisj0 (T.classDeg_pSet_self ha2 hab (by omega)) hcross_ab.1
    have hself_b : classDeg T.toGraph (T.pSet (T.b + h)) (T.c4 h) =
        some ((T.intr (T.b + h)).toNat + cross0) := by
      rw [add_comm (T.intr (T.b + h)).toNat]
      exact classDeg_union_right hdisj0 hcross_ab.2 (T.classDeg_pSet_self ha2 hab (by omega))
    have hintr_eq : T.intr (T.a - h) = T.intr (T.b + h) := by
      have he := eq_of_isBalancedWrt_of_subsets (hbal_c4 h hh _ hself_mem)
        subset_union_left subset_union_right hself_a hself_b
      cases b1 : T.intr (T.a - h) <;> cases b2 : T.intr (T.b + h) <;> simp [b1, b2] at he ⊢
    have hself_deg : classDeg T.toGraph (T.c4 h) (T.c4 h) =
        some ((T.intr (T.a - h)).toNat + cross0) :=
      classDeg_union_left hself_a (hintr_eq ▸ hself_b)
    have hsp_eq : ∀ s : Fin T.nS, T.sp s (T.a - h) = T.sp s (T.b + h) := fun s ↦ by
      have hsm : T.singSet s ∈ colorPartition T.toGraph (pairRound hT.isLR - h - 2) := by
        rw [hπ2 h hh]; exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ s)))
      have he := eq_of_isBalancedWrt_of_subsets (hbal_c4 h hh _ hsm)
        subset_union_left subset_union_right
        (T.classDeg_pSet_singSet ha2 hab (by omega) s).1
        (T.classDeg_pSet_singSet ha2 hab (by omega) s).1
      cases b1 : T.sp s (T.a - h) <;> cases b2 : T.sp s (T.b + h) <;> simp [b1, b2] at he ⊢
    have hc4_far : ∀ i, i + 2 ≤ h →
        T.k22 (T.a - h) (T.a - i) = T.k22 (T.b + h) (T.a - i) ∧
        classDeg T.toGraph (T.c4 h) (T.c4 i) = some (4 * (T.k22 (T.a - h) (T.a - i)).toNat) ∧
        classDeg T.toGraph (T.c4 i) (T.c4 h) = some (4 * (T.k22 (T.a - h) (T.a - i)).toNat) := by
      intro i hi
      have hka := hpair_sym i (by omega) (T.a - h) (by omega) (by omega) (by omega) (by omega)
      have hkb := hpair_sym i (by omega) (T.b + h) (by omega) (by omega) (by omega) (by omega)
      have hdi : Disjoint (T.pSet (T.a - i)) (T.pSet (T.b + i)) := T.pSet_disjoint (by omega)
      have da : classDeg T.toGraph (T.pSet (T.a - h)) (T.c4 i) =
          some (4 * (T.k22 (T.a - h) (T.a - i)).toNat) := by
        rw [show 4 * (T.k22 (T.a - h) (T.a - i)).toNat =
          2 * (T.k22 (T.a - h) (T.a - i)).toNat + 2 * (T.k22 (T.a - h) (T.b + i)).toNat
          by rw [hka]; omega]
        exact classDeg_union_right hdi
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
      have db : classDeg T.toGraph (T.pSet (T.b + h)) (T.c4 i) =
          some (4 * (T.k22 (T.b + h) (T.a - i)).toNat) := by
        rw [show 4 * (T.k22 (T.b + h) (T.a - i)).toNat =
          2 * (T.k22 (T.b + h) (T.a - i)).toNat + 2 * (T.k22 (T.b + h) (T.b + i)).toNat
          by rw [hkb]; omega]
        exact classDeg_union_right hdi
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
      have him : T.c4 i ∈ colorPartition T.toGraph (pairRound hT.isLR - h - 2) := by
        rw [hπ2 h hh]; exact mem_union_left _ (mem_union_right _
          (mem_image.2 ⟨i, mem_Iic.2 (by omega), rfl⟩))
      have he := eq_of_isBalancedWrt_of_subsets (hbal_c4 h hh _ him)
        subset_union_left subset_union_right da db
      have hkab : T.k22 (T.a - h) (T.a - i) = T.k22 (T.b + h) (T.a - i) := by
        cases b1 : T.k22 (T.a - h) (T.a - i) <;> cases b2 : T.k22 (T.b + h) (T.a - i) <;>
          simp [b1, b2] at he ⊢
      refine ⟨hkab, classDeg_union_left da (hkab ▸ db), classDeg_union_left ?_ ?_⟩
      · rw [show 4 * (T.k22 (T.a - h) (T.a - i)).toNat =
          2 * (T.k22 (T.a - i) (T.a - h)).toNat + 2 * (T.k22 (T.a - i) (T.b + h)).toNat by
          rw [T.k22_symm (T.a - i), T.k22_symm (T.a - i), ← hkab]; omega]
        exact classDeg_union_right hdisj0
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
      · rw [show 4 * (T.k22 (T.a - h) (T.a - i)).toNat =
          2 * (T.k22 (T.b + i) (T.a - h)).toNat + 2 * (T.k22 (T.b + i) (T.b + h)).toNat by
          rw [T.k22_symm (T.b + i), T.k22_symm (T.b + i), ← hka, ← hkb, ← hkab]; omega]
        exact classDeg_union_right hdisj0
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
    exact ⟨hd13, hc4_fwd, hc4_bwd, hintr_eq, hself_deg, hsp_eq, hpair_sym h hh, hc4_far⟩
  refine ⟨hpart1, fun h hh C hC hn_prev hn_cur hn_next hn_mid ↦ ?_⟩
  obtain ⟨_, _, _, _, _, hsp_eq, hps, hc4_far⟩ := hpart1 h hh
  have hdisj0 : Disjoint (T.pSet (T.a - h)) (T.pSet (T.b + h)) := T.pSet_disjoint (by omega)
  rw [hπ2 h hh] at hC
  simp only [mem_union, mem_image, mem_univ, true_and, mem_Iic, mem_filter, mem_range] at hC
  rcases hC with (⟨s, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨j, ⟨hj, hcond⟩, rfl⟩
  · have d1 : classDeg T.toGraph (T.c4 h) (T.singSet s) = some (T.sp s (T.a - h)).toNat :=
      classDeg_union_left (T.classDeg_pSet_singSet ha2 hab (by omega) s).1
        (hsp_eq s ▸ (T.classDeg_pSet_singSet ha2 hab (by omega) s).1)
    have d2 : classDeg T.toGraph (T.singSet s) (T.c4 h) = some (4 * (T.sp s (T.a - h)).toNat) := by
      rw [show 4 * (T.sp s (T.a - h)).toNat =
        2 * (T.sp s (T.a - h)).toNat + 2 * (T.sp s (T.b + h)).toNat by rw [hsp_eq s]; omega]
      exact classDeg_union_right hdisj0 (T.classDeg_pSet_singSet ha2 hab (by omega) s).2
        (T.classDeg_pSet_singSet ha2 hab (by omega) s).2
    rw [T.card_singSet]; cases hb' : T.sp s (T.a - h) <;> simp [d1, d2, hb']
  · have hi2 : i + 2 ≤ h := by
      by_cases h0 : h = 0
      · subst h0; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact absurd rfl hn_cur
        · exact absurd rfl hn_next
      · simp only [h0, ↓reduceIte] at hn_prev
        by_contra hlt
        rcases (by omega : i = h - 1 ∨ i = h ∨ i = h + 1) with rfl | rfl | rfl
        · exact hn_prev rfl
        · exact hn_cur rfl
        · exact hn_next rfl
    obtain ⟨_, d1, d2⟩ := hc4_far i hi2
    have hci : (T.c4 i).card = 4 := by
      dsimp [LRTemplate.c4]; rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
        T.card_pSet (by omega), T.card_pSet (by omega)]
    rw [hci]; cases hb' : T.k22 (T.a - h) (T.a - i) <;> simp [d1, d2, hb']
  · have hn00 : ¬ (h = 0 ∧ j = 0) := fun ⟨e1, e2⟩ ↦ hn_prev (by simp [e1, e2])
    have hnmid' : ¬ (h = 0 ∧ T.b = T.a + 2 ∧ j = T.a + 1) :=
      fun ⟨e1, e2, e3⟩ ↦ hn_mid ⟨e1, e2, e3 ▸ rfl⟩
    have hkj := hps j hj (by omega) hn00 hnmid'
    have d1 : classDeg T.toGraph (T.c4 h) (T.pSet j) = some (2 * (T.k22 j (T.a - h)).toNat) := by
      apply classDeg_union_left
      · rw [T.k22_symm j]
        exact T.classDeg_pSet_k22 ha2 hab (by omega) hj (by omega) (by omega) (by omega)
      · rw [hkj, T.k22_symm j]
        exact T.classDeg_pSet_k22 ha2 hab (by omega) hj (by omega) (by omega) (by omega)
    have d2 : classDeg T.toGraph (T.pSet j) (T.c4 h) = some (4 * (T.k22 j (T.a - h)).toNat) := by
      rw [show 4 * (T.k22 j (T.a - h)).toNat =
        2 * (T.k22 j (T.a - h)).toNat + 2 * (T.k22 j (T.b + h)).toNat by rw [hkj]; omega]
      exact classDeg_union_right hdisj0
        (T.classDeg_pSet_k22 ha2 hab hj (by omega) (by omega) (by omega) (by omega))
        (T.classDeg_pSet_k22 ha2 hab hj (by omega) (by omega) (by omega) (by omega))
    rw [T.card_pSet hj]; cases hb' : T.k22 j (T.a - h) <;> simp [d1, d2, hb']


end Papers.arxiv_2510_20802
