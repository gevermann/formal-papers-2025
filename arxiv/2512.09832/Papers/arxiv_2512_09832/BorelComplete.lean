module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09832.CycleFreeReduction
public import Papers.arxiv_2512_09832.FriedmanStanley
public import TauCeti.SetTheory.Descriptive.EZero

/-!
# Borel Completeness Dichotomy for `Free(G)` (Theorems 4.13 and 4.14)

This module completes Section 4 of Cipriani–Fokina–Harrison-Trainor–Ko–Rossegger:

1. **Smoothness of `FreeClass (pathGraph 3)` (`isSmooth_freeClass_pathGraph_three`)**: every
   `P₃`-free countable graph is a disjoint union of cliques, classified up to isomorphism by a
   Borel invariant counting cliques of each finite size `s ≥ 1` and countably infinite cliques.
2. **Non-universality of `FreeClass (pathGraph 3)` and `FreeClass (pathGraph 3)ᶜ`**: using a
   Borel realization of Vitali / eventual equality `TauCeti.eZero` into countable unary
   structures together with `TauCeti.not_isSmooth_of_borelReducible_eZero`, neither
   `FreeClass (pathGraph 3)` nor `FreeClass (pathGraph 3)ᶜ` is on top for Borel reducibility.
3. **Theorem 4.13 (`characterizationborelcomplete_iff`)**: for any finite graph `G`,
   `OnTopBorel (FreeClass G)` iff `¬ (FreeClass G ⊆ FreeClass (pathGraph 3))` and
   `¬ (FreeClass G ⊆ FreeClass (pathGraph 3)ᶜ)`.
4. **Theorem 4.14 (`p4_borel_not_biinterpret`, `onTopBorel_not_onTopBBF_iff`)**: `FreeClass P₄`
   is the unique hereditary class `FreeClass G` (for finite `G`) that is on top for Borel
   reducibility but not on top for infinitary or effective bi-interpretability.
-/

public section

open FirstOrder TauCeti TauCeti.RelationalConfiguration SimpleGraph

namespace Papers.arxiv_2512_09832

section BorelComplete

/-! ### 1. Cardinality equivalence for countable types -/

private theorem nonempty_equiv_nat_of_infinite (α : Type*) [Countable α] [Infinite α] :
    Nonempty (α ≃ ℕ) := by
  let _ : Encodable α := Encodable.ofCountable α
  let _ : Denumerable α := Denumerable.ofEncodableOfInfinite α
  exact ⟨Denumerable.eqv α⟩

private theorem nonempty_equiv_of_fin_emb_iff {α β : Type*} [Countable α] [Countable β]
    (h : ∀ m : ℕ, Nonempty (Fin (m + 1) ↪ α) ↔ Nonempty (Fin (m + 1) ↪ β)) :
    Nonempty (α ≃ β) := by
  classical
  by_cases hα : Finite α
  · let _ := Fintype.ofFinite α
    by_cases hβ : Finite β
    · let _ := Fintype.ofFinite β
      have hcard : Fintype.card α = Fintype.card β := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨e⟩ := (h (Fintype.card α)).mpr
            ⟨(Fin.castLEEmb (by omega : Fintype.card α + 1 ≤ Fintype.card β)).trans
              (Fintype.equivFin β).symm.toEmbedding⟩
          have := Fintype.card_le_of_injective e e.injective
          simp at this
        · obtain ⟨e⟩ := (h (Fintype.card β)).mp
            ⟨(Fin.castLEEmb (by omega : Fintype.card β + 1 ≤ Fintype.card α)).trans
              (Fintype.equivFin α).symm.toEmbedding⟩
          have := Fintype.card_le_of_injective e e.injective
          simp at this
      exact ⟨Fintype.equivOfCardEq hcard⟩
    · have : Infinite β := not_finite_iff_infinite.mp hβ
      obtain ⟨e⟩ := (h (Fintype.card α)).mpr
        ⟨(Fin.valEmbedding).trans (Infinite.natEmbedding β)⟩
      have := Fintype.card_le_of_injective e e.injective
      simp at this
  · have : Infinite α := not_finite_iff_infinite.mp hα
    have : Infinite β := by
      by_contra hnb
      have : Finite β := not_infinite_iff_finite.mp hnb
      let _ := Fintype.ofFinite β
      obtain ⟨e⟩ := (h (Fintype.card β)).mp
        ⟨(Fin.valEmbedding).trans (Infinite.natEmbedding α)⟩
      have := Fintype.card_le_of_injective e e.injective
      simp at this
    exact ⟨(Nonempty.some (nonempty_equiv_nat_of_infinite α)).trans
      (Nonempty.some (nonempty_equiv_nat_of_infinite β)).symm⟩

/-! ### 2. Structure and smoothness of `FreeClass (pathGraph 3)` -/

/-- Clique equivalence relation `u = v ∨ G.Adj u v` on a graph `G`. -/
def cliqueRel (G : SimpleGraph ℕ) (u v : ℕ) : Prop :=
  u = v ∨ G.Adj u v

/-- In a `P₃`-free graph, `u = v ∨ G.Adj u v` is an equivalence relation. -/
theorem equivalence_cliqueRel {G : SimpleGraph ℕ} (hfree : IsEmpty (pathGraph 3 ↪g G)) :
    Equivalence (cliqueRel G) where
  refl _ := .inl rfl
  symm h := h.imp Eq.symm (fun h => h.symm)
  trans {u v w} huv hvw := by
    rcases huv with rfl | huv
    · exact hvw
    · rcases hvw with rfl | hvw
      · exact .inr huv
      · by_cases huw : u = w
        · exact .inl huw
        · by_cases hadj : G.Adj u w
          · exact .inr hadj
          · exfalso
            have huv_ne : u ≠ v := G.ne_of_adj huv
            have hvw_ne : v ≠ w := G.ne_of_adj hvw
            have hwu : ¬ G.Adj w u := fun h => hadj h.symm
            refine hfree.false
              { toFun := ![u, v, w]
                inj' := by
                  intro a b hab
                  fin_cases a <;> fin_cases b <;> simp_all
                map_rel_iff' := by
                  intro a b
                  change G.Adj (![u, v, w] a) (![u, v, w] b) ↔ (pathGraph 3).Adj a b
                  fin_cases a <;> fin_cases b <;>
                    simp [pathGraph_adj, huv, huv.symm, hvw, hvw.symm, hadj, hwu] }

/-- The clique setoid of a `P₃`-free graph `G`. -/
def cliqueSetoid {G : SimpleGraph ℕ} (hfree : IsEmpty (pathGraph 3 ↪g G)) : Setoid ℕ where
  r := cliqueRel G
  iseqv := equivalence_cliqueRel hfree

/-- The clique containing vertex `v` in a graph `G`. -/
def cliqueOf (G : SimpleGraph ℕ) (v : ℕ) : Set ℕ :=
  {u | cliqueRel G v u}

theorem mem_cliqueOf_iff {G : SimpleGraph ℕ} {v u : ℕ} :
    u ∈ cliqueOf G v ↔ u = v ∨ G.Adj v u := by
  simp only [cliqueOf, Set.mem_ofPred_eq, cliqueRel, eq_comm]

theorem cliqueOf_eq_of_cliqueRel {G : SimpleGraph ℕ} (hfree : IsEmpty (pathGraph 3 ↪g G))
    {u v : ℕ} (h : cliqueRel G u v) : cliqueOf G u = cliqueOf G v := by
  have heq := equivalence_cliqueRel hfree
  ext w
  exact ⟨fun huw => heq.trans (heq.symm h) huw, fun hvw => heq.trans h hvw⟩

theorem cliqueOf_eq_iff {G : SimpleGraph ℕ} (hfree : IsEmpty (pathGraph 3 ↪g G)) {u v : ℕ} :
    cliqueOf G u = cliqueOf G v ↔ cliqueRel G u v := by
  refine ⟨fun h => ?_, cliqueOf_eq_of_cliqueRel hfree⟩
  have hv : v ∈ cliqueOf G v := .inl rfl
  rwa [← h] at hv

private theorem cliqueCard_congr {S₁ S₂ : Set ℕ} [Decidable S₁.Finite] [Decidable S₂.Finite]
    (h : S₁ = S₂) :
    (if h₁ : S₁.Finite then h₁.toFinset.card else 0) =
      (if h₂ : S₂.Finite then h₂.toFinset.card else 0) := by
  subst h; split_ifs <;> rfl

/-- Complete Borel invariant for `P₃`-free graphs: on `k = Nat.pair s m`, records whether the
graph has at least `m + 1` distinct cliques of exact size `s` (for `s ≥ 1`) or at least `m + 1`
distinct infinite cliques (for `s = 0`). -/
noncomputable def cliqueInvariant (c : RelationalConfiguration Language.graph ℕ) : ℕ → Bool := by
  classical
  exact fun k =>
    let s := k.unpair.1
    let m := k.unpair.2
    if s = 0 then
      decide (∃ v : Fin (m + 1) → ℕ,
        (∀ i j, i ≠ j → v i ≠ v j ∧ c.eval (adjAtom (v i) (v j)) = false) ∧
        ∀ i N, ∃ x : ℕ, N ≤ x ∧ c.eval (adjAtom (v i) x) = true)
    else
      decide (∃ v : Fin (m + 1) → ℕ, ∃ w : Fin (m + 1) → Fin s → ℕ,
        (∀ i j, i ≠ j → v i ≠ v j ∧ c.eval (adjAtom (v i) (v j)) = false) ∧
        (∀ i a b, a ≠ b → w i a ≠ w i b) ∧
        (∀ i x, (x = v i ∨ c.eval (adjAtom (v i) x) = true) ↔ ∃ a, x = w i a))

private theorem measurableSet_eval_eq (a : Atom Language.graph ℕ) (b : Bool) :
    MeasurableSet {c : RelationalConfiguration Language.graph ℕ | c.eval a = b} :=
  (RelationalConfiguration.measurable_eval a) (MeasurableSet.singleton b)

theorem measurable_cliqueInvariant : Measurable cliqueInvariant := by
  classical
  refine measurable_pi_iff.mpr fun k => ?_
  have hbool : ∀ P : RelationalConfiguration Language.graph ℕ → Prop,
      MeasurableSet {c | P c} → Measurable (fun c => decide (P c)) := by
    intro P hP s _
    have hpre : (fun c => decide (P c)) ⁻¹' s =
        (if true ∈ s then {c | P c} else ∅) ∪ (if false ∈ s then {c | P c}ᶜ else ∅) := by
      ext c
      simp only [Set.mem_preimage, Set.mem_union]
      by_cases hc : P c <;> simp [hc]
    rw [hpre]
    have h1 : MeasurableSet (if true ∈ s then {c | P c} else ∅) := by
      split_ifs
      · exact hP
      · exact MeasurableSet.empty
    have h2 : MeasurableSet (if false ∈ s then {c | P c}ᶜ else ∅) := by
      split_ifs
      · exact hP.compl
      · exact MeasurableSet.empty
    exact h1.union h2
  dsimp only [cliqueInvariant]
  split_ifs with hs
  · refine hbool _ ?_
    have hEq : {c : RelationalConfiguration Language.graph ℕ |
        ∃ v : Fin (k.unpair.2 + 1) → ℕ,
          (∀ i j, i ≠ j → v i ≠ v j ∧ c.eval (adjAtom (v i) (v j)) = false) ∧
          ∀ i N, ∃ x : ℕ, N ≤ x ∧ c.eval (adjAtom (v i) x) = true} =
        ⋃ v : Fin (k.unpair.2 + 1) → ℕ,
          ((⋂ i, ⋂ j, ⋂ (_ : i ≠ j),
            {c | v i ≠ v j} ∩ {c | c.eval (adjAtom (v i) (v j)) = false}) ∩
          (⋂ i, ⋂ N : ℕ, ⋃ x : ℕ, ⋃ (_ : N ≤ x), {c | c.eval (adjAtom (v i) x) = true})) := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, exists_prop]
    rw [hEq]
    refine MeasurableSet.iUnion fun v => (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (MeasurableSet.const _).inter (measurableSet_eval_eq _ _)).inter ?_
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ => measurableSet_eval_eq _ _
  · refine hbool _ ?_
    have hEq : {c : RelationalConfiguration Language.graph ℕ |
        ∃ v : Fin (k.unpair.2 + 1) → ℕ, ∃ w : Fin (k.unpair.2 + 1) → Fin k.unpair.1 → ℕ,
          (∀ i j, i ≠ j → v i ≠ v j ∧ c.eval (adjAtom (v i) (v j)) = false) ∧
          (∀ i a b, a ≠ b → w i a ≠ w i b) ∧
          (∀ i x, (x = v i ∨ c.eval (adjAtom (v i) x) = true) ↔ ∃ a, x = w i a)} =
        ⋃ v : Fin (k.unpair.2 + 1) → ℕ, ⋃ w : Fin (k.unpair.2 + 1) → Fin k.unpair.1 → ℕ,
          ((⋂ i, ⋂ j, ⋂ (_ : i ≠ j),
            {c | v i ≠ v j} ∩ {c | c.eval (adjAtom (v i) (v j)) = false}) ∩
          ({c | ∀ i a b, a ≠ b → w i a ≠ w i b} ∩
          (⋂ i, ⋂ x : ℕ,
            (({c | x = v i} ∪ {c | c.eval (adjAtom (v i) x) = true}) ∩
              {c | ∃ a, x = w i a}) ∪
            (({c | x = v i} ∪ {c | c.eval (adjAtom (v i) x) = true})ᶜ ∩
              {c | ∃ a, x = w i a}ᶜ)))) := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_union, Set.mem_compl_iff]
      constructor
      · rintro ⟨v, w, h1, h2, h3⟩
        refine ⟨v, w, h1, h2, fun i x => ?_⟩
        by_cases hx : ∃ a, x = w i a
        · exact .inl ⟨(h3 i x).mpr hx, hx⟩
        · exact .inr ⟨fun h => hx ((h3 i x).mp h), hx⟩
      · rintro ⟨v, w, h1, h2, h3⟩
        refine ⟨v, w, h1, h2, fun i x => ?_⟩
        rcases h3 i x with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · exact ⟨fun _ => hr, fun _ => hl⟩
        · exact ⟨fun h => absurd h hl, fun h => absurd h hr⟩
    rw [hEq]
    refine MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun w => ?_
    refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ =>
        (MeasurableSet.const _).inter (measurableSet_eval_eq _ _)).inter ?_
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun x => ?_)
    have hL : MeasurableSet ({c : RelationalConfiguration Language.graph ℕ | x = v i} ∪
        {c | c.eval (adjAtom (v i) x) = true}) :=
      (MeasurableSet.const _).union (measurableSet_eval_eq _ _)
    have hR : MeasurableSet {c : RelationalConfiguration Language.graph ℕ | ∃ a, x = w i a} :=
      MeasurableSet.const _
    exact (hL.inter hR).union (hL.compl.inter hR.compl)

/-- `cliqueInvariant` is invariant under graph isomorphism. -/
theorem cliqueInvariant_perm_smul (π : Equiv.Perm ℕ)
    (c : RelationalConfiguration Language.graph ℕ) :
    cliqueInvariant (π • c) = cliqueInvariant c := by
  classical
  funext k
  dsimp only [cliqueInvariant]
  split_ifs with hs
  · refine decide_eq_decide.mpr ⟨?_, ?_⟩
    · rintro ⟨v, hne, hinf⟩
      refine ⟨fun i => π⁻¹ (v i), fun i j hij => ?_, fun i N => ?_⟩
      · obtain ⟨h1, h2⟩ := hne i j hij
        refine ⟨π⁻¹.injective.ne h1, ?_⟩
        simpa [eval_perm_smul_adjAtom] using h2
      · let M := ((Finset.range N).image (⇑π)).sup id + 1
        obtain ⟨x, hxM, hadj⟩ := hinf i M
        refine ⟨π⁻¹ x, ?_, by simpa [eval_perm_smul_adjAtom] using hadj⟩
        by_contra hlt
        push Not at hlt
        have hmem : x ∈ (Finset.range N).image (⇑π) :=
          Finset.mem_image.mpr ⟨π⁻¹ x, Finset.mem_range.mpr hlt, π.apply_symm_apply x⟩
        have hle : x ≤ ((Finset.range N).image (⇑π)).sup id := Finset.le_sup (f := id) hmem
        omega
    · rintro ⟨v, hne, hinf⟩
      refine ⟨fun i => π (v i), fun i j hij => ?_, fun i N => ?_⟩
      · obtain ⟨h1, h2⟩ := hne i j hij
        refine ⟨π.injective.ne h1, ?_⟩
        simpa [eval_perm_smul_adjAtom] using h2
      · let M := ((Finset.range N).image (⇑π⁻¹)).sup id + 1
        obtain ⟨x, hxM, hadj⟩ := hinf i M
        refine ⟨π x, ?_, by simpa [eval_perm_smul_adjAtom] using hadj⟩
        by_contra hlt
        push Not at hlt
        have hmem : x ∈ (Finset.range N).image (⇑π⁻¹) :=
          Finset.mem_image.mpr ⟨π x, Finset.mem_range.mpr hlt, π.symm_apply_apply x⟩
        have hle : x ≤ ((Finset.range N).image (⇑π⁻¹)).sup id := Finset.le_sup (f := id) hmem
        omega
  · refine decide_eq_decide.mpr ⟨?_, ?_⟩
    · rintro ⟨v, w, hne, hwinj, hcov⟩
      refine ⟨fun i => π⁻¹ (v i), fun i a => π⁻¹ (w i a), fun i j hij => ?_,
        fun i a b hab => π⁻¹.injective.ne (hwinj i a b hab), fun i x => ?_⟩
      · obtain ⟨h1, h2⟩ := hne i j hij
        exact ⟨π⁻¹.injective.ne h1, by simpa [eval_perm_smul_adjAtom] using h2⟩
      · have h := hcov i (π x)
        simp only [eval_perm_smul_adjAtom, Equiv.symm_apply_apply] at h
        constructor
        · intro hx
          have hx' : π x = v i ∨ c.eval (adjAtom (π⁻¹ (v i)) x) = true := by
            rcases hx with rfl | hx
            · exact .inl (π.apply_symm_apply _)
            · exact .inr hx
          obtain ⟨a, ha⟩ := h.mp hx'
          exact ⟨a, by simp [← ha]⟩
        · rintro ⟨a, rfl⟩
          rcases h.mpr ⟨a, by dsimp only; exact π.apply_symm_apply _⟩ with heq | hadj
          · exact .inl (by simp [← heq])
          · exact .inr hadj
    · rintro ⟨v, w, hne, hwinj, hcov⟩
      refine ⟨fun i => π (v i), fun i a => π (w i a), fun i j hij => ?_,
        fun i a b hab => π.injective.ne (hwinj i a b hab), fun i x => ?_⟩
      · obtain ⟨h1, h2⟩ := hne i j hij
        exact ⟨π.injective.ne h1, by simpa [eval_perm_smul_adjAtom] using h2⟩
      · have h := hcov i (π⁻¹ x)
        constructor
        · intro hx
          have hx' : π⁻¹ x = v i ∨ c.eval (adjAtom (v i) (π⁻¹ x)) = true := by
            rcases hx with rfl | hx
            · exact .inl (π.symm_apply_apply _)
            · exact .inr (by simpa [eval_perm_smul_adjAtom] using hx)
          obtain ⟨a, ha⟩ := h.mp hx'
          exact ⟨a, by simp [← ha]⟩
        · rintro ⟨a, rfl⟩
          rcases h.mpr ⟨a, by simp⟩ with heq | hadj
          · exact .inl (by simp [← heq])
          · exact .inr (by simpa [eval_perm_smul_adjAtom] using hadj)

private noncomputable def cliqueSize {G : SimpleGraph ℕ} (hfree : IsEmpty (pathGraph 3 ↪g G)) :
    Quotient (cliqueSetoid hfree) → ℕ := by
  classical
  exact Quotient.lift
    (fun v => if h : (cliqueOf G v).Finite then h.toFinset.card else 0)
    (fun _ _ huv => cliqueCard_congr (cliqueOf_eq_of_cliqueRel hfree huv))

/-- Helper: characterizing `cliqueInvariant c (Nat.pair s m) = true` in terms of embeddings of
`Fin (m + 1)` into the set of cliques of size `s` (or infinite cliques for `s = 0`). -/
private theorem cliqueInvariant_eq_true_iff {c : RelationalConfiguration Language.graph ℕ}
    (hc : c ∈ FreeClass (pathGraph 3)) (s m : ℕ) :
    cliqueInvariant c (Nat.pair s m) = true ↔
      Nonempty (Fin (m + 1) ↪
        {q : Quotient (cliqueSetoid (mem_freeClass_iff.mp hc).2) //
          cliqueSize (mem_freeClass_iff.mp hc).2 q = s}) := by
  classical
  set hsg := (mem_freeClass_iff.mp hc).1
  set hfree := (mem_freeClass_iff.mp hc).2
  set G := c.toSimpleGraph hsg
  set Q := Quotient (cliqueSetoid hfree)
  set sizeOf := cliqueSize hfree
  have hadj_iff : ∀ u v, c.eval (adjAtom u v) = true ↔ G.Adj u v := fun u v =>
    (toSimpleGraph_adj c hsg u v).symm
  have hnot_adj_iff : ∀ u v, c.eval (adjAtom u v) = false ↔ ¬ G.Adj u v := fun u v => by
    rw [← Bool.not_eq_true, hadj_iff]
  have hclique_ne : ∀ u v : ℕ, (Quotient.mk (cliqueSetoid hfree) u ≠
      Quotient.mk (cliqueSetoid hfree) v) ↔ (u ≠ v ∧ c.eval (adjAtom u v) = false) := by
    intro u v
    rw [ne_eq, Quotient.eq (r := cliqueSetoid hfree)]
    change ¬ (u = v ∨ G.Adj u v) ↔ u ≠ v ∧ c.eval (adjAtom u v) = false
    rw [not_or, hnot_adj_iff]
  have hinf_iff : ∀ v : ℕ, (cliqueOf G v).Infinite ↔
      ∀ N, ∃ x : ℕ, N ≤ x ∧ c.eval (adjAtom v x) = true := by
    intro v
    constructor
    · intro hinf N
      obtain ⟨x, hxC, hxge⟩ := hinf.exists_gt (max N v)
      rcases mem_cliqueOf_iff.mp hxC with rfl | hadj
      · omega
      · exact ⟨x, by omega, (hadj_iff v x).mpr hadj⟩
    · intro hN
      refine Set.infinite_of_forall_exists_gt fun a => ?_
      obtain ⟨x, hxge, hadj⟩ := hN (a + 1)
      exact ⟨x, mem_cliqueOf_iff.mpr (.inr ((hadj_iff v x).mp hadj)), by omega⟩
  have hfin_iff : ∀ v : ℕ, s ≠ 0 →
      (sizeOf (Quotient.mk (cliqueSetoid hfree) v) = s ↔
        ∃ w : Fin s → ℕ, Function.Injective w ∧
          ∀ x, (x = v ∨ c.eval (adjAtom v x) = true) ↔ ∃ a, x = w a) := by
    intro v hs
    change (if h : (cliqueOf G v).Finite then h.toFinset.card else 0) = s ↔ _
    constructor
    · intro hcard
      split_ifs at hcard with hfin
      · let e : Fin s ≃ hfin.toFinset :=
          (Fin.castOrderIso (by rw [Fintype.card_coe]; exact hcard.symm)).toEquiv.trans
            (Fintype.equivFin hfin.toFinset).symm
        refine ⟨fun a => (e a).1, fun a b hab => e.injective (Subtype.ext hab), fun x => ?_⟩
        rw [hadj_iff, ← mem_cliqueOf_iff, ← hfin.mem_toFinset]
        exact ⟨fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩,
          fun ⟨a, ha⟩ => ha ▸ (e a).2⟩
      · exact absurd hcard.symm hs
    · rintro ⟨w, hwinj, hcov⟩
      have hset : cliqueOf G v = Set.range w := by
        ext x
        rw [mem_cliqueOf_iff, ← hadj_iff, hcov, Set.mem_range]
        exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
      have hfin : (cliqueOf G v).Finite := hset ▸ Set.finite_range w
      rw [dite_eq_left hfin]
      have htoFin : hfin.toFinset = Finset.univ.image w := by
        ext x; simp [hset]
      rw [htoFin, Finset.card_image_of_injective _ hwinj, Finset.card_univ, Fintype.card_fin]
  have hzero_iff : ∀ v : ℕ,
      (sizeOf (Quotient.mk (cliqueSetoid hfree) v) = 0 ↔ (cliqueOf G v).Infinite) := by
    intro v
    change (if h : (cliqueOf G v).Finite then h.toFinset.card else 0) = 0 ↔ _
    split_ifs with hfin
    · have hv : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr (.inl rfl)
      have hpos : 0 < hfin.toFinset.card := Finset.card_pos.mpr ⟨v, hv⟩
      exact ⟨fun h => by omega, fun hinf => absurd hfin hinf⟩
    · exact ⟨fun _ => hfin, fun _ => rfl⟩
  dsimp only [cliqueInvariant]
  rw [Nat.unpair_pair]
  split_ifs with hs
  · subst hs
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨v, hne, hinf⟩
      refine ⟨{
        toFun := fun i => ⟨Quotient.mk (cliqueSetoid hfree) (v i),
          (hzero_iff (v i)).mpr ((hinf_iff (v i)).mpr (hinf i))⟩
        inj' := fun i j hij => by
          by_contra hne_ij
          exact ((hclique_ne (v i) (v j)).mpr (hne i j hne_ij)) (congrArg Subtype.val hij) }⟩
    · rintro ⟨e⟩
      let v : Fin (m + 1) → ℕ := fun i => Quotient.out (e i).1
      refine ⟨v, fun i j hij => (hclique_ne (v i) (v j)).mp ?_, fun i => ?_⟩
      · intro heq
        have h1 : (e i).1 = (e j).1 := by
          simpa [v, Quotient.out_eq] using heq
        exact hij (e.injective (Subtype.ext h1))
      · rw [← hinf_iff, ← hzero_iff]
        simpa [v, Quotient.out_eq] using (e i).2
  · rw [decide_eq_true_eq]
    constructor
    · rintro ⟨v, w, hne, hwinj, hcov⟩
      refine ⟨{
        toFun := fun i => ⟨Quotient.mk (cliqueSetoid hfree) (v i),
          (hfin_iff (v i) hs).mpr ⟨w i, fun a b hab => by
            by_contra hne_ab; exact hwinj i a b hne_ab hab, hcov i⟩⟩
        inj' := fun i j hij => by
          by_contra hne_ij
          exact ((hclique_ne (v i) (v j)).mpr (hne i j hne_ij)) (congrArg Subtype.val hij) }⟩
    · rintro ⟨e⟩
      let v : Fin (m + 1) → ℕ := fun i => Quotient.out (e i).1
      have hwi : ∀ i, ∃ w : Fin s → ℕ, Function.Injective w ∧
          ∀ x, (x = v i ∨ c.eval (adjAtom (v i) x) = true) ↔ ∃ a, x = w a := fun i => by
        rw [← hfin_iff (v i) hs]
        simpa [v, Quotient.out_eq] using (e i).2
      refine ⟨v, fun i => Classical.choose (hwi i), fun i j hij => (hclique_ne (v i) (v j)).mp ?_,
        fun i a b hab => (Classical.choose_spec (hwi i)).1.ne hab,
        fun i => (Classical.choose_spec (hwi i)).2⟩
      intro heq
      have h1 : (e i).1 = (e j).1 := by simpa [v, Quotient.out_eq] using heq
      exact hij (e.injective (Subtype.ext h1))

/-- Two `P₃`-free graphs are isomorphic iff they have the same `cliqueInvariant`. -/
theorem iso_iff_cliqueInvariant_eq {c₁ c₂ : RelationalConfiguration Language.graph ℕ}
    (hc₁ : c₁ ∈ FreeClass (pathGraph 3)) (hc₂ : c₂ ∈ FreeClass (pathGraph 3)) :
    isoSetoid Language.graph ℕ c₁ c₂ ↔ cliqueInvariant c₁ = cliqueInvariant c₂ := by
  classical
  constructor
  · intro h
    obtain ⟨π, rfl⟩ := isoSetoid_iff_exists_perm_smul_eq.mp h
    exact (cliqueInvariant_perm_smul π c₁).symm
  · intro heq
    have hsg₁ := (mem_freeClass_iff.mp hc₁).1
    have hfree₁ := (mem_freeClass_iff.mp hc₁).2
    have hsg₂ := (mem_freeClass_iff.mp hc₂).1
    have hfree₂ := (mem_freeClass_iff.mp hc₂).2
    let G₁ := c₁.toSimpleGraph hsg₁
    let G₂ := c₂.toSimpleGraph hsg₂
    let Q₁ := Quotient (cliqueSetoid hfree₁)
    let Q₂ := Quotient (cliqueSetoid hfree₂)
    let size₁ : Q₁ → ℕ := cliqueSize hfree₁
    let size₂ : Q₂ → ℕ := cliqueSize hfree₂
    -- For each `s : ℕ`, the sets of cliques of size `s` in `Q₁` and `Q₂` are equinumerous.
    have hQs : ∀ s : ℕ, Nonempty ({q : Q₁ // size₁ q = s} ≃ {q : Q₂ // size₂ q = s}) := fun s => by
      refine nonempty_equiv_of_fin_emb_iff fun m => ?_
      rw [← cliqueInvariant_eq_true_iff hc₁ s m, ← cliqueInvariant_eq_true_iff hc₂ s m, heq]
    let eQs : ∀ s : ℕ, {q : Q₁ // size₁ q = s} ≃ {q : Q₂ // size₂ q = s} :=
      fun s => Classical.choice (hQs s)
    let eQ : Q₁ ≃ Q₂ :=
      (Equiv.sigmaFiberEquiv size₁).symm.trans
        ((Equiv.sigmaCongrRight eQs).trans (Equiv.sigmaFiberEquiv size₂))
    have heQ_size : ∀ q : Q₁, size₂ (eQ q) = size₁ q := fun q =>
      (eQs (size₁ q) ⟨q, rfl⟩).2
    -- Each clique `q : Q₁` has the same cardinality as `eQ q : Q₂`.
    have hfib : ∀ q : Q₁,
        Nonempty ({v : ℕ // Quotient.mk (cliqueSetoid hfree₁) v = q} ≃
          {u : ℕ // Quotient.mk (cliqueSetoid hfree₂) u = eQ q}) := fun q => by
      let v₀ : ℕ := Quotient.out q
      let u₀ : ℕ := Quotient.out (eQ q)
      have hv₀ : Quotient.mk (cliqueSetoid hfree₁) v₀ = q := Quotient.out_eq q
      have hu₀ : Quotient.mk (cliqueSetoid hfree₂) u₀ = eQ q := Quotient.out_eq (eQ q)
      have hset₁ : {v : ℕ | Quotient.mk (cliqueSetoid hfree₁) v = q} = cliqueOf G₁ v₀ := by
        ext v
        rw [Set.mem_ofPred_eq, ← hv₀, Quotient.eq (r := cliqueSetoid hfree₁)]
        exact ⟨fun h => (equivalence_cliqueRel hfree₁).symm h,
          fun h => (equivalence_cliqueRel hfree₁).symm h⟩
      have hset₂ : {u : ℕ | Quotient.mk (cliqueSetoid hfree₂) u = eQ q} = cliqueOf G₂ u₀ := by
        ext u
        rw [Set.mem_ofPred_eq, ← hu₀, Quotient.eq (r := cliqueSetoid hfree₂)]
        exact ⟨fun h => (equivalence_cliqueRel hfree₂).symm h,
          fun h => (equivalence_cliqueRel hfree₂).symm h⟩
      have hsEq := heQ_size q
      rw [← hu₀, ← hv₀] at hsEq
      change (if h : (cliqueOf G₂ u₀).Finite then h.toFinset.card else 0) =
        (if h : (cliqueOf G₁ v₀).Finite then h.toFinset.card else 0) at hsEq
      by_cases hf₁ : (cliqueOf G₁ v₀).Finite
      · have hv_pos : 0 < hf₁.toFinset.card :=
          Finset.card_pos.mpr ⟨v₀, hf₁.mem_toFinset.mpr (.inl rfl)⟩
        have hf₂ : (cliqueOf G₂ u₀).Finite := by
          by_contra hnf₂
          rw [dite_eq_left hf₁, dite_eq_right hnf₂] at hsEq
          omega
        rw [dite_eq_left hf₁, dite_eq_left hf₂] at hsEq
        have e₁ : {v : ℕ // Quotient.mk (cliqueSetoid hfree₁) v = q} ≃ hf₁.toFinset :=
          { toFun := fun ⟨v, hv⟩ => ⟨v, hf₁.mem_toFinset.mpr ((Set.ext_iff.mp hset₁ v).mp hv)⟩
            invFun := fun ⟨v, hv⟩ => ⟨v, (Set.ext_iff.mp hset₁ v).mpr (hf₁.mem_toFinset.mp hv)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have e₂ : {u : ℕ // Quotient.mk (cliqueSetoid hfree₂) u = eQ q} ≃ hf₂.toFinset :=
          { toFun := fun ⟨u, hu⟩ => ⟨u, hf₂.mem_toFinset.mpr ((Set.ext_iff.mp hset₂ u).mp hu)⟩
            invFun := fun ⟨u, hu⟩ => ⟨u, (Set.ext_iff.mp hset₂ u).mpr (hf₂.mem_toFinset.mp hu)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact ⟨e₁.trans ((Fintype.equivOfCardEq (by simpa using hsEq.symm)).trans e₂.symm)⟩
      · have hf₂ : ¬ (cliqueOf G₂ u₀).Finite := by
          intro hf₂
          have hu_pos : 0 < hf₂.toFinset.card :=
            Finset.card_pos.mpr ⟨u₀, hf₂.mem_toFinset.mpr (.inl rfl)⟩
          rw [dite_eq_right hf₁, dite_eq_left hf₂] at hsEq
          omega
        have : Infinite {v : ℕ // Quotient.mk (cliqueSetoid hfree₁) v = q} := by
          change Infinite ↥{v : ℕ | Quotient.mk (cliqueSetoid hfree₁) v = q}
          rw [Set.infinite_coe_iff, hset₁]; exact hf₁
        have : Infinite {u : ℕ // Quotient.mk (cliqueSetoid hfree₂) u = eQ q} := by
          change Infinite ↥{u : ℕ | Quotient.mk (cliqueSetoid hfree₂) u = eQ q}
          rw [Set.infinite_coe_iff, hset₂]; exact hf₂
        exact ⟨(Nonempty.some (nonempty_equiv_nat_of_infinite _)).trans
          (Nonempty.some (nonempty_equiv_nat_of_infinite _)).symm⟩
    let eFib : ∀ q : Q₁,
        {v : ℕ // Quotient.mk (cliqueSetoid hfree₁) v = q} ≃
          {u : ℕ // Quotient.mk (cliqueSetoid hfree₂) u = eQ q} :=
      fun q => Classical.choice (hfib q)
    let π : Equiv.Perm ℕ :=
      (Equiv.sigmaFiberEquiv (Quotient.mk (cliqueSetoid hfree₁))).symm.trans
        ((Equiv.sigmaCongr eQ eFib).trans
          (Equiv.sigmaFiberEquiv (Quotient.mk (cliqueSetoid hfree₂))))
    have hπ_q : ∀ v : ℕ,
        Quotient.mk (cliqueSetoid hfree₂) (π v) = eQ (Quotient.mk (cliqueSetoid hfree₁) v) :=
      fun v => (eFib (Quotient.mk (cliqueSetoid hfree₁) v) ⟨v, rfl⟩).2
    have hπ_adj : ∀ u v : ℕ, G₂.Adj (π u) (π v) ↔ G₁.Adj u v := fun u v => by
      have hrel : cliqueRel G₂ (π u) (π v) ↔ cliqueRel G₁ u v := by
        change (cliqueSetoid hfree₂).r (π u) (π v) ↔ (cliqueSetoid hfree₁).r u v
        rw [← Quotient.eq (r := cliqueSetoid hfree₂), hπ_q, hπ_q,
          eQ.injective.eq_iff, Quotient.eq (r := cliqueSetoid hfree₁)]
      constructor
      · intro h
        rcases hrel.mp (.inr h) with heq | hadj
        · exact absurd (congrArg π heq) (G₂.ne_of_adj h)
        · exact hadj
      · intro h
        rcases hrel.mpr (.inr h) with heq | hadj
        · exact absurd (π.injective heq) (G₁.ne_of_adj h)
        · exact hadj
    rw [isoSetoid_iff_exists_perm_smul_eq]
    refine ⟨π, ?_⟩
    ext a
    induction a using Atom.induction_adjAtom with
    | h u v =>
      have hu : u = π (π⁻¹ u) := (π.apply_symm_apply u).symm
      have hv : v = π (π⁻¹ v) := (π.apply_symm_apply v).symm
      rw [hu, hv, eval_perm_smul_adjAtom]
      simp only [Equiv.symm_apply_apply]
      apply Bool.eq_iff_iff.mpr
      rw [← toSimpleGraph_adj c₁ hsg₁, ← toSimpleGraph_adj c₂ hsg₂]
      exact (hπ_adj (π⁻¹ u) (π⁻¹ v)).symm

/-- `FreeClass (pathGraph 3)` is smooth (`Setoid.IsSmooth`). -/
theorem isSmooth_freeClass_pathGraph_three :
    (isoSetoidOn (FreeClass (pathGraph 3))).IsSmooth := by
  rw [Setoid.isSmooth_iff]
  refine ⟨fun c => cliqueInvariant c.1,
    measurable_cliqueInvariant.comp measurable_subtype_coe,
    fun c₁ c₂ => isoSetoidOn_iff.trans (iso_iff_cliqueInvariant_eq c₁.2 c₂.2)⟩

/-! ### 3. Non-universality of `FreeClass (pathGraph 3)` and its complement -/

/-- Countable unary relational language with one unary predicate `U_n` for each `n : ℕ`. -/
abbrev Language.e0 : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => ℕ
    | _ => Empty

instance : Language.e0.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

instance (n : ℕ) : Countable (Language.e0.Relations n) := by
  cases n with
  | zero => exact inferInstanceAs (Countable Empty)
  | succ k =>
    cases k with
    | zero => exact inferInstanceAs (Countable ℕ)
    | succ _ => exact inferInstanceAs (Countable Empty)

/-- Override the first `s.length` coordinates of `x : ℕ → Bool` by the finite word `s`. -/
def e0Point (x : ℕ → Bool) (s : List Bool) (n : ℕ) : Bool :=
  if h : n < s.length then s[n] else x n

theorem eZero_e0Point (x : ℕ → Bool) (s : List Bool) : TauCeti.eZero (e0Point x s) x :=
  TauCeti.eZero_iff.mpr <| (Filter.eventually_ge_atTop s.length).mono fun n hn => by
    simp [e0Point, not_lt.mpr hn]

/-- Fixed encoding `ℕ ≃ List Bool × ℕ`. -/
noncomputable def e0Equiv : ℕ ≃ List Bool × ℕ :=
  (nonempty_equiv_nat_of_infinite (List Bool × ℕ)).some.symm

/-- Borel realization of `TauCeti.eZero` into countable `Language.e0`-structures: vertex `v` with
`e0Equiv v = (s, k)` realizes the unary type `e0Point x s`. -/
noncomputable def e0Config (x : ℕ → Bool) : RelationalConfiguration Language.e0 ℕ :=
  let _ : Language.e0.Structure ℕ :=
    { funMap := fun f _ => (IsEmpty.false f).elim
      RelMap := fun {n} R v =>
        match n, R, v with
        | 1, k, v => e0Point x (e0Equiv (v 0)).1 k = true
        | 0, R, _ => R.elim
        | _ + 2, R, _ => R.elim }
  ofStructure Language.e0 ℕ

theorem eval_e0Config (x : ℕ → Bool) (k : ℕ) (v : Fin 1 → ℕ) :
    (e0Config x).eval (atom (L := Language.e0) (n := 1) k v) =
      e0Point x (e0Equiv (v 0)).1 k := by
  unfold e0Config
  rw [@eval_ofStructure Language.e0 ℕ
    { funMap := fun f _ => (IsEmpty.false f).elim
      RelMap := fun {n} R v =>
        match n, R, v with
        | 1, k, v => e0Point x (e0Equiv (v 0)).1 k = true
        | 0, R, _ => R.elim
        | _ + 2, R, _ => R.elim } 1 k v]
  simp

theorem measurable_e0Config : Measurable e0Config := by
  rw [RelationalConfiguration.measurable_iff]
  intro a
  induction a using Atom.induction_atom with
  | h R v =>
    rename_i n
    match n, R with
    | 0, R => exact R.elim
    | 1, k =>
      have hfn : (fun x => (e0Config x).eval (atom (L := Language.e0) (n := 1) k v)) =
          fun x => e0Point x (e0Equiv (v 0)).1 k := by
        funext x; exact eval_e0Config x k v
      rw [hfn]
      dsimp only [e0Point]
      split_ifs with hlt
      · exact measurable_const
      · exact (continuous_apply k).measurable
    | _ + 2, R => exact R.elim

theorem eZero_iff_iso_e0Config (x y : ℕ → Bool) :
    TauCeti.eZero x y ↔ isoSetoid Language.e0 ℕ (e0Config x) (e0Config y) := by
  classical
  constructor
  · intro hxy
    let fx : List Bool × ℕ → (ℕ → Bool) := fun p => e0Point x p.1
    let fy : List Bool × ℕ → (ℕ → Bool) := fun p => e0Point y p.1
    have hfib_inf : ∀ (z : ℕ → Bool) (w : ℕ → Bool), TauCeti.eZero w z →
        Infinite {p : List Bool × ℕ // e0Point w p.1 = z} := by
      intro z w hwz
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (TauCeti.eZero_iff.mp hwz)
      let s₀ : List Bool := (List.range N).map z
      have hs₀ : e0Point w s₀ = z := by
        funext n
        dsimp only [e0Point, s₀]
        by_cases hn : n < N
        · simp [hn]
        · simp [hN n (by omega)]
      exact Infinite.of_injective (fun k : ℕ => ⟨(s₀, k), hs₀⟩) fun a b h => by
        have := congrArg (fun q => q.1.2) h; exact this
    have hfib_equiv : ∀ z : ℕ → Bool,
        Nonempty ({p : List Bool × ℕ // fx p = z} ≃ {p : List Bool × ℕ // fy p = z}) := by
      intro z
      by_cases hxz : TauCeti.eZero x z
      · have hyz : TauCeti.eZero y z := TauCeti.eZero.trans (TauCeti.eZero.symm hxy) hxz
        have := hfib_inf z x hxz
        have := hfib_inf z y hyz
        exact ⟨(Nonempty.some (nonempty_equiv_nat_of_infinite _)).trans
          (Nonempty.some (nonempty_equiv_nat_of_infinite _)).symm⟩
      · have hyz : ¬ TauCeti.eZero y z := fun hyz => hxz (TauCeti.eZero.trans hxy hyz)
        have he₁ : IsEmpty {p : List Bool × ℕ // fx p = z} :=
          ⟨fun ⟨p, hp⟩ => hxz (hp ▸ TauCeti.eZero.symm (eZero_e0Point x p.1))⟩
        have he₂ : IsEmpty {p : List Bool × ℕ // fy p = z} :=
          ⟨fun ⟨p, hp⟩ => hyz (hp ▸ TauCeti.eZero.symm (eZero_e0Point y p.1))⟩
        exact ⟨Equiv.equivOfIsEmpty _ _⟩
    let φ : Equiv.Perm (List Bool × ℕ) :=
      (Equiv.sigmaFiberEquiv fx).symm.trans
        ((Equiv.sigmaCongrRight fun z => Classical.choice (hfib_equiv z)).trans
          (Equiv.sigmaFiberEquiv fy))
    have hφ : ∀ p : List Bool × ℕ, e0Point y (φ p).1 = e0Point x p.1 := fun p =>
      (Classical.choice (hfib_equiv (fx p)) ⟨p, rfl⟩).2
    let π : Equiv.Perm ℕ := (e0Equiv.trans φ).trans e0Equiv.symm
    rw [isoSetoid_iff_exists_perm_smul_eq]
    refine ⟨π, ?_⟩
    ext a
    induction a using Atom.induction_atom with
    | h R v =>
      rename_i n
      match n, R with
      | 0, R => exact R.elim
      | 1, k =>
        rw [eval_perm_smul, Atom.map_atom, eval_e0Config, eval_e0Config]
        have h1 : e0Equiv (v 0) = φ (e0Equiv (π.symm (v 0))) := by
          simp [π]
        simp only [Function.comp_apply, h1, hφ]
      | _ + 2, R => exact R.elim
  · intro hiso
    obtain ⟨π, hπ⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hiso
    let v₀ : ℕ := e0Equiv.symm ([], 0)
    let s : List Bool := (e0Equiv (π v₀)).1
    rw [TauCeti.eZero_iff]
    refine (Filter.eventually_ge_atTop s.length).mono fun k hk => ?_
    have h := congrArg (fun c => c.eval (atom (L := Language.e0) (n := 1) k ![π v₀])) hπ
    rw [eval_perm_smul, Atom.map_atom] at h
    have hcomp : (⇑(Equiv.symm π) ∘ ![π v₀]) = ![v₀] := by
      ext i; fin_cases i; simp
    rw [hcomp, eval_e0Config, eval_e0Config] at h
    simp only [Matrix.cons_val_zero, v₀, Equiv.apply_symm_apply] at h
    have hnot : ¬ k < (e0Equiv (π (e0Equiv.symm ([], 0)))).1.length := not_lt.mpr hk
    simpa [e0Point, hnot] using h

/-- `TauCeti.eZero` Borel reduces to the class of all countable `Language.e0`-structures. -/
theorem eZero_borelReducible_univ_e0 :
    TauCeti.eZero.BorelReducible
      (isoSetoidOn (Set.univ : Set (RelationalConfiguration Language.e0 ℕ))) :=
  Setoid.borelReducible_iff.mpr
    ⟨fun x => ⟨e0Config x, Set.mem_univ _⟩,
      measurable_e0Config.subtype_mk,
      fun x y => (eZero_iff_iso_e0Config x y).trans
        (isoSetoidOn_iff (c := ⟨e0Config x, Set.mem_univ _⟩)
          (d := ⟨e0Config y, Set.mem_univ _⟩)).symm⟩

/-- `FreeClass (pathGraph 3)` is NOT on top for Borel reducibility. -/
theorem not_onTopBorel_free_pathGraph_three : ¬ OnTopBorel (FreeClass (pathGraph 3)) := by
  intro htop
  have hred : BorelReducibleClass (Set.univ : Set (RelationalConfiguration Language.e0 ℕ))
      (FreeClass (pathGraph 3)) :=
    htop.apply Language.e0 Set.univ (by
      rw [isomorphismInvariant_iff]
      intro _ _ _ _; trivial) MeasurableSet.univ
  have he0 : TauCeti.eZero.BorelReducible (isoSetoidOn (FreeClass (pathGraph 3))) :=
    eZero_borelReducible_univ_e0.trans hred.toSetoid
  exact TauCeti.not_isSmooth_of_borelReducible_eZero he0 isSmooth_freeClass_pathGraph_three

/-- `FreeClass (pathGraph 3)ᶜ` is NOT on top for Borel reducibility. -/
theorem not_onTopBorel_free_pathGraph_three_compl :
    ¬ OnTopBorel (FreeClass (pathGraph 3)ᶜ) := by
  intro htop
  have hcompl : BorelReducibleClass (FreeClass (pathGraph 3)ᶜ) (FreeClass (pathGraph 3)) := by
    have h := borelReducibleClass_freeClass_compl (pathGraph 3)ᶜ
    rwa [compl_compl] at h
  exact not_onTopBorel_free_pathGraph_three (htop.of_borelReducible hcompl)

/-! ### 4. Theorems 4.13 and 4.14 -/

private theorem freeClass_empty_subset {G : SimpleGraph (Fin 0)}
    {V : Type*} (H : SimpleGraph V) : FreeClass G ⊆ FreeClass H := by
  intro c hc
  exfalso
  exact (mem_freeClass_iff.mp hc).2.false
    ⟨⟨Fin.elim0, fun a => a.elim0⟩, fun {a} => a.elim0⟩

/-- **Theorem 4.13 (`theorem:characterizationborelcomplete`)**: For any finite graph `G`,
`FreeClass G` is on top for Borel reducibility (`OnTopBorel`) if and only if
`FreeClass G` is contained in neither `FreeClass (pathGraph 3)` nor
`FreeClass (pathGraph 3)ᶜ`. -/
theorem characterizationborelcomplete_iff {m : ℕ} (G : SimpleGraph (Fin m)) :
    OnTopBorel (FreeClass G) ↔
      ¬ (FreeClass G ⊆ FreeClass (pathGraph 3)) ∧
      ¬ (FreeClass G ⊆ FreeClass (pathGraph 3)ᶜ) := by
  constructor
  · intro htop
    exact ⟨fun hsub => not_onTopBorel_free_pathGraph_three (htop.mono hsub),
      fun hsub => not_onTopBorel_free_pathGraph_three_compl (htop.mono hsub)⟩
  · rintro ⟨hnotP3, hnotP3c⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd (freeClass_empty_subset (pathGraph 3)) hnotP3
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      by_cases hP4 : FreeClass G ⊆ FreeClass (pathGraph 4)
      · by_cases hEq : FreeClass G = FreeClass (pathGraph 4)
        · rw [hEq]
          exact onTopBorel_free_pathGraph_four
        · exfalso
          have hG_in_P4 : Nonempty (G ↪g pathGraph 4) := (forbiddenGH_iff G (pathGraph 4)).mpr hP4
          have hP4_not_in_G : IsEmpty (pathGraph 4 ↪g G) := by
            rw [← not_nonempty_iff]
            intro hP4_in_G
            exact hEq (Set.Subset.antisymm hP4 ((forbiddenGH_iff (pathGraph 4) G).mp hP4_in_G))
          rcases proper_induced_pathGraph_four hG_in_P4 hP4_not_in_G with h3 | h3c
          · exact hnotP3 ((forbiddenGH_iff G (pathGraph 3)).mp h3)
          · exact hnotP3c ((forbiddenGH_iff G (pathGraph 3)ᶜ).mp h3c)
      · exact ((onTopBBF_freeClass_iff G).mpr hP4).toOnTopBorel

/-- **Theorem 4.14 (`theorem:p4_borel_not_biinterpret`)**: The class of countable cographs
`FreeClass (pathGraph 4)` is on top for Borel reducibility, but is on top for neither infinitary
nor effective bi-interpretability. -/
theorem p4_borel_not_biinterpret :
    OnTopBorel (FreeClass (pathGraph 4)) ∧
    ¬ OnTopBBF (FreeClass (pathGraph 4)) ∧
    ¬ OnTopCBF (FreeClass (pathGraph 4)) :=
  ⟨onTopBorel_free_pathGraph_four,
    not_onTopBBF_free_pathGraph_four,
    not_onTopCBF_free_pathGraph_four⟩

/-- **Uniqueness clause of Theorem 4.14**: Among all hereditary classes `FreeClass G` (for finite
graphs `G`), `FreeClass (pathGraph 4)` is the unique class that is on top for Borel reducibility
but not on top for infinitary bi-interpretability. -/
theorem onTopBorel_not_onTopBBF_iff {m : ℕ} (G : SimpleGraph (Fin m)) :
    (OnTopBorel (FreeClass G) ∧ ¬ OnTopBBF (FreeClass G)) ↔
      FreeClass G = FreeClass (pathGraph 4) := by
  constructor
  · rintro ⟨hborel, hnotbbf⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd (hborel.mono (freeClass_empty_subset (pathGraph 3)))
        not_onTopBorel_free_pathGraph_three
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hsub : FreeClass G ⊆ FreeClass (pathGraph 4) := by
        by_contra hnsub
        exact hnotbbf ((onTopBBF_freeClass_iff G).mpr hnsub)
      by_contra hne
      have hG_in_P4 : Nonempty (G ↪g pathGraph 4) := (forbiddenGH_iff G (pathGraph 4)).mpr hsub
      have hP4_not_in_G : IsEmpty (pathGraph 4 ↪g G) := by
        rw [← not_nonempty_iff]
        intro hP4_in_G
        exact hne (Set.Subset.antisymm hsub ((forbiddenGH_iff (pathGraph 4) G).mp hP4_in_G))
      rcases proper_induced_pathGraph_four hG_in_P4 hP4_not_in_G with h3 | h3c
      · exact not_onTopBorel_free_pathGraph_three
          (hborel.mono ((forbiddenGH_iff G (pathGraph 3)).mp h3))
      · exact not_onTopBorel_free_pathGraph_three_compl
          (hborel.mono ((forbiddenGH_iff G (pathGraph 3)ᶜ).mp h3c))
  · intro hEq
    rw [hEq]
    exact ⟨onTopBorel_free_pathGraph_four, not_onTopBBF_free_pathGraph_four⟩

end BorelComplete

end Papers.arxiv_2512_09832
