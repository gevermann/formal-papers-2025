module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.RegularizeHelpers

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `Ω(n^2)` Word-RAM Lower Bound for Regular `k`-Clique (`h = 2`, `γ < 2`)

Proves `executes_eq_of_disjoint_mem_blocks` and `not_regularPartiteHypercliqueAtRate_two_of_lt_two`
via parity-interleaved `C_4`-switches on `(k - 1) * m`-regular `k`-partite graphs (`k ≥ 3`),
supporting the unconditional equivalence `PartiteHypercliqueConjecture 2 k ↔
RegularPartiteHypercliqueConjecture 2 k` for arbitrary `ε > 0`.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib

/-- Memory-level pigeonhole uninspected-block theorem over any `[Fintype ι]`: if `p` halts in
`n < Fintype.card ι` instructions on `State.init inp` and `blocks : ι → Finset ℕ` are
pairwise-disjoint memory-address blocks outside which `(Data.init (alt i)).mem` agrees with
`(Data.init inp).mem`, then for some `i : ι` the program `p` halts with the exact same output `v`
and step count `n` on `State.init (alt i)`. -/
theorem executes_eq_of_disjoint_mem_blocks {B : Basis} {r w v n : ℕ} {ι : Type*} [Fintype ι]
    {p : Program B r} {inp : List ℕ} {alt : ι → List ℕ}
    (hexec : Executes w p (.init inp) v n)
    (blocks : ι → Finset ℕ)
    (hdisj : Pairwise fun i j : ι ↦ Disjoint (blocks i) (blocks j))
    (hn : n < Fintype.card ι)
    (hmem : ∀ (i : ι) (a : ℕ), a ∉ blocks i →
      (Data.init (alt i) : Data r).mem a = (Data.init inp : Data r).mem a) :
    ∃ i : ι, Executes w p (.init (alt i)) v n := by
  classical
  obtain ⟨S, hScard, hS⟩ := exists_readSet_of_executes hexec
  have hhit_lt : #(Finset.univ.filter fun i : ι ↦ ¬ Disjoint S (blocks i)) < Fintype.card ι := by
    let hit := Finset.univ.filter fun i : ι ↦ ¬ Disjoint S (blocks i)
    have hsub : hit.biUnion (fun i ↦ S ∩ blocks i) ⊆ S :=
      Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left
    have hpw : (hit : Set ι).PairwiseDisjoint (fun i ↦ S ∩ blocks i) := fun i _ j _ hij ↦
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj hij)
    have hcard_le : hit.card ≤ (hit.biUnion fun i ↦ S ∩ blocks i).card := by
      rw [Finset.card_biUnion hpw]
      calc hit.card = ∑ _i ∈ hit, 1 := by simp
        _ ≤ ∑ i ∈ hit, (S ∩ blocks i).card := Finset.sum_le_sum fun i hi ↦ by
            obtain ⟨a, haS, haB⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
            exact Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haS, haB⟩⟩
    exact (hcard_le.trans (Finset.card_le_card hsub)).trans_lt (hScard.trans hn)
  have hexists : ∃ i₀ : ι, Disjoint S (blocks i₀) := by
    by_contra hall
    push Not at hall
    have heq : (Finset.univ.filter fun i : ι ↦ ¬ Disjoint S (blocks i)) = Finset.univ :=
      Finset.eq_univ_of_forall fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i⟩
    rw [heq, Finset.card_univ] at hhit_lt
    exact Nat.lt_irrefl _ hhit_lt
  obtain ⟨i₀, hi₀⟩ := hexists
  exact ⟨i₀, hS (Data.init (alt i₀) : Data r).mem fun a haS ↦
    hmem i₀ a fun haB ↦ Finset.disjoint_left.mp hi₀ haS haB⟩

/-! ### 3. Unconditional `Ω(n^2)` Lower Bound for Regular `k`-Clique (`h = 2`, `γ < 2`) -/

private def blockParityGraph (k m : ℕ) (flip : Fin m × Fin m → Bool) :
    PartiteHypergraph 2 k (Fin (2 * m)) where
  edges := (Finset.univ.powersetCard 2).filter fun e ↦
    IsPartiteSubset e ∧
      ∀ p ∈ e, ∀ q ∈ e, p ≠ q →
        if (p.1.val = 0 ∧ q.1.val = 1) then
          decide (p.2.val % 2 = q.2.val % 2) = flip (⟨p.2.val / 2, by have := p.2.isLt; omega⟩,
            ⟨q.2.val / 2, by have := q.2.isLt; omega⟩)
        else if (p.1.val = 1 ∧ q.1.val = 0) then
          decide (q.2.val % 2 = p.2.val % 2) = flip (⟨q.2.val / 2, by have := q.2.isLt; omega⟩,
            ⟨p.2.val / 2, by have := p.2.isLt; omega⟩)
        else p.2.val % 2 = q.2.val % 2
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  partite _ he := (Finset.mem_filter.mp he).2.1

private lemma mem_blockParityGraph_pair {k m : ℕ} (flip : Fin m × Fin m → Bool)
    {p q : Fin k × Fin (2 * m)} (hpq : p.1 ≠ q.1) :
    ({p, q} : Finset (Fin k × Fin (2 * m))) ∈ (blockParityGraph k m flip).edges ↔
      if (p.1.val = 0 ∧ q.1.val = 1) then
        decide (p.2.val % 2 = q.2.val % 2) = flip (⟨p.2.val / 2, by have := p.2.isLt; omega⟩,
          ⟨q.2.val / 2, by have := q.2.isLt; omega⟩)
      else if (p.1.val = 1 ∧ q.1.val = 0) then
        decide (q.2.val % 2 = p.2.val % 2) = flip (⟨q.2.val / 2, by have := q.2.isLt; omega⟩,
          ⟨p.2.val / 2, by have := p.2.isLt; omega⟩)
      else p.2.val % 2 = q.2.val % 2 := by
  have hne : p ≠ q := fun h ↦ hpq (congrArg Prod.fst h)
  have hpart : IsPartiteSubset ({p, q} : Finset (Fin k × Fin (2 * m))) := fun a ha b hb h1 ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · rfl
    · rw [Finset.mem_singleton.mp hb'] at h1; exact absurd h1 hpq
    · rw [Finset.mem_singleton.mp ha'] at h1; exact absurd h1.symm hpq
    · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
  simp only [blockParityGraph, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    Finset.card_pair hne, hpart, true_and]
  refine ⟨fun h ↦ h p (by simp) q (by simp) hne, fun h a ha b hb hab ↦ ?_⟩
  rcases Finset.mem_insert.mp ha with ha1 | ha2 <;>
    rcases Finset.mem_insert.mp hb with hb1 | hb2
  · rw [ha1, hb1] at hab; exact absurd rfl hab
  · rw [ha1, Finset.mem_singleton.mp hb2]; exact h
  · rw [Finset.mem_singleton.mp ha2, hb1]
    by_cases h01 : q.1.val = 0 ∧ p.1.val = 1
    · have h10 : p.1.val = 1 ∧ q.1.val = 0 := ⟨h01.2, h01.1⟩
      have hnot01 : ¬(p.1.val = 0 ∧ q.1.val = 1) := by omega
      rw [ite_eq_left h01]; rwa [ite_eq_right hnot01, ite_eq_left h10] at h
    · by_cases h10 : q.1.val = 1 ∧ p.1.val = 0
      · have h01' : p.1.val = 0 ∧ q.1.val = 1 := ⟨h10.2, h10.1⟩
        rw [ite_eq_right h01, ite_eq_left h10]; rwa [ite_eq_left h01'] at h
      · have hnot01 : ¬(p.1.val = 0 ∧ q.1.val = 1) := by omega
        have hnot10 : ¬(p.1.val = 1 ∧ q.1.val = 0) := by omega
        rw [ite_eq_right h01, ite_eq_right h10]
        rw [ite_eq_right hnot01, ite_eq_right hnot10] at h
        exact h.symm
  · rw [Finset.mem_singleton.mp ha2, Finset.mem_singleton.mp hb2] at hab
    exact absurd rfl hab

private lemma isRegular_blockParityGraph {k m : ℕ} (_hk : 1 ≤ k) (flip : Fin m × Fin m → Bool) :
    (blockParityGraph k m flip).IsRegular ((k - 1) * m) := by
  intro S₀ hS₀_card _
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hS₀_card
  rw [TauCeti.UniformHypergraph.codegree_def]
  let others : Finset (Fin k × Fin m) :=
    ((Finset.univ : Finset (Fin k)).erase p.1) ×ˢ Finset.univ
  have hothers_card : others.card = (k - 1) * m := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ p.1),
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
  rw [← hothers_card]
  symm
  let targetBit (j : Fin k) (t : Fin m) : ℕ :=
    if p.1.val = 0 ∧ j.val = 1 then
      if flip (⟨p.2.val / 2, by have := p.2.isLt; omega⟩, t)
      then p.2.val % 2 else 1 - p.2.val % 2
    else if p.1.val = 1 ∧ j.val = 0 then
      if flip (t, ⟨p.2.val / 2, by have := p.2.isLt; omega⟩)
      then p.2.val % 2 else 1 - p.2.val % 2
    else p.2.val % 2
  have hbit_lt : ∀ j t, targetBit j t < 2 := fun j t ↦ by
    have := Nat.mod_lt p.2.val (by decide : 0 < 2)
    dsimp only [targetBit]; split_ifs <;> omega
  let mkNeighbor (jt : Fin k × Fin m) : Fin k × Fin (2 * m) :=
    (jt.1, ⟨2 * jt.2.val + targetBit jt.1 jt.2, by
      have hb := hbit_lt jt.1 jt.2; have ht := jt.2.isLt; omega⟩)
  refine Finset.card_bij (fun jt _ ↦ {p, mkNeighbor jt}) ?_ ?_ ?_
  · rintro ⟨j, t⟩ hjt
    have hjp : j ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_product.mp hjt).1).1
    refine Finset.mem_filter.mpr ⟨(mem_blockParityGraph_pair flip hjp.symm).mpr ?_,
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self p _)⟩
    have hdiv_fin : (⟨(mkNeighbor (j, t)).2.val / 2,
        by have := (mkNeighbor (j, t)).2.isLt; omega⟩ : Fin m) = t :=
      Fin.ext (by dsimp only [mkNeighbor]; have := hbit_lt j t; omega)
    have hmod : (mkNeighbor (j, t)).2.val % 2 = targetBit j t := by
      dsimp only [mkNeighbor]; have := hbit_lt j t; omega
    have hp_mod := Nat.mod_lt p.2.val (by decide : 0 < 2)
    have hfst : (mkNeighbor (j, t)).1 = j := rfl
    simp only [hfst, hdiv_fin, hmod]
    by_cases h01 : p.1.val = 0 ∧ j.val = 1
    · have htb : targetBit j t =
          if flip (⟨p.2.val / 2, by have := p.2.isLt; omega⟩, t) then p.2.val % 2
          else 1 - p.2.val % 2 := by dsimp only [targetBit]; rw [ite_eq_left h01]
      rw [ite_eq_left h01]; simp only [htb]
      cases hfl : flip (⟨p.2.val / 2, _⟩, t)
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; omega
      · simp only [↓reduceIte, decide_eq_true_eq]
    · by_cases h10 : p.1.val = 1 ∧ j.val = 0
      · have htb : targetBit j t =
            if flip (t, ⟨p.2.val / 2, by have := p.2.isLt; omega⟩) then p.2.val % 2
            else 1 - p.2.val % 2 := by
          dsimp only [targetBit]; rw [ite_eq_right h01, ite_eq_left h10]
        rw [ite_eq_right h01, ite_eq_left h10]; simp only [htb]
        cases hfl : flip (t, ⟨p.2.val / 2, _⟩)
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; omega
        · simp only [↓reduceIte, decide_eq_true_eq]
      · have htb : targetBit j t = p.2.val % 2 := by
          dsimp only [targetBit]; rw [ite_eq_right h01, ite_eq_right h10]
        rw [ite_eq_right h01, ite_eq_right h10]; simp only [htb]
  · rintro ⟨j₁, t₁⟩ h₁ ⟨j₂, t₂⟩ h₂ hEq
    have hjp₁ : j₁ ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_product.mp h₁).1).1
    have hne₁ : mkNeighbor (j₁, t₁) ≠ p := fun h ↦ hjp₁ (congrArg Prod.fst h)
    have hm : mkNeighbor (j₁, t₁) ∈ ({p, mkNeighbor (j₂, t₂)} : Finset _) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hmk_eq : mkNeighbor (j₁, t₁) = mkNeighbor (j₂, t₂) := by
      rcases Finset.mem_insert.mp hm with h | h
      · exact absurd h hne₁
      · exact Finset.mem_singleton.mp h
    have hj : j₁ = j₂ := congrArg Prod.fst hmk_eq
    subst hj
    have hv := congrArg (fun q ↦ q.2.val / 2) hmk_eq
    dsimp only [mkNeighbor] at hv
    have hb₁ := hbit_lt j₁ t₁; have hb₂ := hbit_lt j₁ t₂
    exact Prod.ext rfl (Fin.ext (by dsimp at hv ⊢; omega))
  · intro e he
    obtain ⟨heG, hpe⟩ := Finset.mem_filter.mp he
    have hp_in : p ∈ e := Finset.singleton_subset_iff.mp hpe
    have he_card : e.card = 2 := (blockParityGraph k m flip).edge_card e heG
    have her_card : (e.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp_in, he_card]
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp her_card
    have hq_er : q ∈ e.erase p := by rw [hq_eq]; simp
    have hqp : q ≠ p := (Finset.mem_erase.mp hq_er).1
    have hpair_eq : ({p, q} : Finset _) = e := by
      rw [← Finset.insert_erase hp_in, hq_eq]
    rw [← hpair_eq] at heG
    have hpart_pq : p.1 ≠ q.1 := fun h1 ↦
      hqp (((blockParityGraph k m flip).partite _ heG q (by simp) p (by simp) h1.symm))
    have hcond := (mem_blockParityGraph_pair flip hpart_pq).mp heG
    let t : Fin m := ⟨q.2.val / 2, by have := q.2.isLt; omega⟩
    refine ⟨(q.1, t), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨hpart_pq.symm, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩
    rw [← hpair_eq]
    suffices hq_mk : mkNeighbor (q.1, t) = q by rw [hq_mk]
    ext
    · rfl
    · dsimp only [mkNeighbor]
      have hq_div := Nat.div_add_mod q.2.val 2
      have hq_mod := Nat.mod_lt q.2.val (by decide : 0 < 2)
      have hp_mod := Nat.mod_lt p.2.val (by decide : 0 < 2)
      suffices hbit_eq : targetBit q.1 t = q.2.val % 2 by
        rw [hbit_eq]; dsimp only [t]; omega
      by_cases h01 : p.1.val = 0 ∧ q.1.val = 1
      · rw [ite_eq_left h01] at hcond
        dsimp only [targetBit]; rw [ite_eq_left h01]
        cases hfl : flip (⟨p.2.val / 2, _⟩, t)
        · dsimp only [t] at hfl; rw [hfl] at hcond
          simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [decide_eq_false_iff_not] at hcond; omega
        · dsimp only [t] at hfl; rw [hfl] at hcond
          simp only [↓reduceIte]
          simp only [decide_eq_true_eq] at hcond; omega
      · by_cases h10 : p.1.val = 1 ∧ q.1.val = 0
        · rw [ite_eq_right h01, ite_eq_left h10] at hcond
          dsimp only [targetBit]; rw [ite_eq_right h01, ite_eq_left h10]
          cases hfl : flip (t, ⟨p.2.val / 2, _⟩)
          · dsimp only [t] at hfl; rw [hfl] at hcond
            simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [decide_eq_false_iff_not] at hcond; omega
          · dsimp only [t] at hfl; rw [hfl] at hcond
            simp only [↓reduceIte]
            simp only [decide_eq_true_eq] at hcond; omega
        · rw [ite_eq_right h01, ite_eq_right h10] at hcond
          dsimp only [targetBit]; rw [ite_eq_right h01, ite_eq_right h10]
          exact hcond

private lemma not_hasPartiteClique_blockParity_false {k m : ℕ} (hk : 3 ≤ k) :
    ¬(blockParityGraph k m (fun _ ↦ false)).HasPartiteClique := by
  rintro ⟨S, hS_part, hS_card, hS_clq⟩
  have hsurj : ∀ i : Fin k, ∃ v : Fin (2 * m), (i, v) ∈ S := fun i ↦ by
    have himg : S.image Prod.fst = Finset.univ :=
      Finset.eq_univ_of_card _ (hS_part.card_image_fst.trans (by simpa using hS_card))
    obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i)
    exact ⟨p.2, by rwa [← p.eta, hp1] at hp⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let i₂ : Fin k := ⟨2, by omega⟩
  obtain ⟨v₀, hv₀⟩ := hsurj i₀
  obtain ⟨v₁, hv₁⟩ := hsurj i₁
  obtain ⟨v₂, hv₂⟩ := hsurj i₂
  let p₀ : Fin k × Fin (2 * m) := (i₀, v₀)
  let p₁ : Fin k × Fin (2 * m) := (i₁, v₁)
  let p₂ : Fin k × Fin (2 * m) := (i₂, v₂)
  have hne02 : p₀.1 ≠ p₂.1 := fun e ↦ by
    have := congrArg Fin.val e; dsimp [p₀, p₂, i₀, i₂] at this; omega
  have hne12 : p₁.1 ≠ p₂.1 := fun e ↦ by
    have := congrArg Fin.val e; dsimp [p₁, p₂, i₁, i₂] at this; omega
  have hne01 : p₀.1 ≠ p₁.1 := fun e ↦ by
    have := congrArg Fin.val e; dsimp [p₀, p₁, i₀, i₁] at this; omega
  have e02 := (mem_blockParityGraph_pair (fun _ ↦ false) hne02).mp
    (hS_clq {p₀, p₂}
      (fun x hx ↦ by rcases Finset.mem_insert.mp hx with rfl | hx'
                     · exact hv₀
                     · rw [Finset.mem_singleton.mp hx']; exact hv₂)
      (Finset.card_pair fun h ↦ hne02 (congrArg Prod.fst h)))
  have e12 := (mem_blockParityGraph_pair (fun _ ↦ false) hne12).mp
    (hS_clq {p₁, p₂}
      (fun x hx ↦ by rcases Finset.mem_insert.mp hx with rfl | hx'
                     · exact hv₁
                     · rw [Finset.mem_singleton.mp hx']; exact hv₂)
      (Finset.card_pair fun h ↦ hne12 (congrArg Prod.fst h)))
  have e01 := (mem_blockParityGraph_pair (fun _ ↦ false) hne01).mp
    (hS_clq {p₀, p₁}
      (fun x hx ↦ by rcases Finset.mem_insert.mp hx with rfl | hx'
                     · exact hv₀
                     · rw [Finset.mem_singleton.mp hx']; exact hv₁)
      (Finset.card_pair fun h ↦ hne01 (congrArg Prod.fst h)))
  dsimp only [p₀, p₁, p₂, i₀, i₁, i₂] at e02 e12 e01
  rw [ite_eq_right (by decide), ite_eq_right (by decide)] at e02
  rw [ite_eq_right (by decide), ite_eq_right (by decide)] at e12
  rw [ite_eq_left ⟨rfl, rfl⟩, decide_eq_false_iff_not] at e01
  omega

private lemma hasPartiteClique_blockParity_single {k m : ℕ} (_hk : 3 ≤ k) (hm : 1 ≤ m)
    (xy : Fin m × Fin m) :
    (blockParityGraph k m (fun p ↦ decide (p = xy))).HasPartiteClique := by
  let f : Fin k → Fin k × Fin (2 * m) := fun i ↦
    if i.val = 0 then (i, ⟨2 * xy.1.val, by have := xy.1.isLt; omega⟩)
    else if i.val = 1 then (i, ⟨2 * xy.2.val, by have := xy.2.isLt; omega⟩)
    else (i, ⟨0, by omega⟩)
  have hf_fst : ∀ i, (f i).1 = i := fun i ↦ by dsimp only [f]; split_ifs <;> rfl
  have hf_inj : Function.Injective f := fun i j h ↦ by
    have := congrArg Prod.fst h; rwa [hf_fst, hf_fst] at this
  have hf_even : ∀ i, (f i).2.val % 2 = 0 := fun i ↦ by
    dsimp only [f]; split_ifs <;> simp
  let S := Finset.univ.image f
  have hS_part : IsPartiteSubset S := fun a ha b hb h1 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    rw [hf_fst, hf_fst] at h1; rw [h1]
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨S, hS_part, hS_card, fun e heS he2 ↦ ?_⟩
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp he2
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (heS (Finset.mem_insert_self _ _))
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp
    (heS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hij : (f i).1 ≠ (f j).1 := by
    rw [hf_fst, hf_fst]; exact fun h ↦ hpq (congrArg f h)
  refine (mem_blockParityGraph_pair _ hij).mpr ?_
  rw [hf_fst, hf_fst]
  have hx_lt := xy.1.isLt
  have hy_lt := xy.2.isLt
  split_ifs with h01 h10
  · obtain ⟨hi0, hj1⟩ := h01
    have hfi : (f i).2.val = 2 * xy.1.val := by dsimp [f]; rw [ite_eq_left hi0]
    have hfj : (f j).2.val = 2 * xy.2.val := by
      dsimp [f]; rw [ite_eq_right (by omega), ite_eq_left hj1]
    have hpair : ((⟨(f i).2.val / 2, by have := (f i).2.isLt; omega⟩ : Fin m),
        (⟨(f j).2.val / 2, by have := (f j).2.isLt; omega⟩ : Fin m)) = xy :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    rw [hpair]; simp [hfi, hfj]
  · obtain ⟨hi1, hj0⟩ := h10
    have hfi : (f i).2.val = 2 * xy.2.val := by
      dsimp [f]; rw [ite_eq_right (by omega), ite_eq_left hi1]
    have hfj : (f j).2.val = 2 * xy.1.val := by dsimp [f]; rw [ite_eq_left hj0]
    have hpair : ((⟨(f j).2.val / 2, by have := (f j).2.isLt; omega⟩ : Fin m),
        (⟨(f i).2.val / 2, by have := (f i).2.isLt; omega⟩ : Fin m)) = xy :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    rw [hpair]; simp [hfi, hfj]
  · rw [hf_even i, hf_even j]

private def blockParityTuples (k m : ℕ) : List (Fin k × Fin (2 * m) × Fin k × Fin m) :=
  ((List.finRange k).drop 1).flatMap fun j ↦
    (List.finRange (2 * m)).flatMap fun b ↦
      ((List.finRange k).take j.val).flatMap fun i ↦
        (List.finRange m).map fun t ↦ (j, b, i, t)

private def blockParityEdgeCode (k m : ℕ) (flip : Fin m × Fin m → Bool)
    (x : Fin k × Fin (2 * m) × Fin k × Fin m) : ℕ :=
  match x with
  | (j, b, i, t) =>
    let bit := if i.val = 0 ∧ j.val = 1 then
        if flip (t, ⟨b.val / 2, by have := b.isLt; omega⟩)
        then b.val % 2 else 1 - b.val % 2
      else b.val % 2
    (i.val * (2 * m) + (2 * t.val + bit)) + (k * (2 * m)) * (j.val * (2 * m) + b.val)

private lemma sortedCodes_blockParityGraph {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (flip : Fin m × Fin m → Bool) :
    ((toFinUniform (blockParityGraph k m flip)).edges.image fun e ↦
      listBaseCode (k * (2 * m)) (edgeSortedList e)).sort (· ≤ ·) =
    (blockParityTuples k m).map (blockParityEdgeCode k m flip) := by
  let N := k * (2 * m)
  let G := blockParityGraph k m flip
  let codes := ((toFinUniform G).edges.image fun e ↦ listBaseCode N (edgeSortedList e)).sort (· ≤ ·)
  have hN : 0 < N := by dsimp only [N]; positivity
  let rhs := ((List.finRange k).drop 1).flatMap fun j ↦
    (List.finRange (2 * m)).flatMap fun b ↦
      ((List.finRange k).take j.val).flatMap fun i ↦
        (List.finRange m).map fun t ↦
          let bit := if i.val = 0 ∧ j.val = 1 then
              if flip (t, ⟨b.val / 2, by have := b.isLt; omega⟩)
              then b.val % 2 else 1 - b.val % 2
            else b.val % 2
          (i.val * (2 * m) + (2 * t.val + bit)) + N * (j.val * (2 * m) + b.val)
  have hrhs_eq : rhs = (blockParityTuples k m).map (blockParityEdgeCode k m flip) := by
    dsimp only [rhs, N, blockParityTuples]
    simp only [List.map_flatMap, List.map_map]
    rfl
  rw [← hrhs_eq]
  change codes = rhs
  let codeSet := (toFinUniform G).edges.image fun e ↦ listBaseCode N (edgeSortedList e)
  have hp_codes : codes.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort codeSet (· ≤ ·)
    have hnd := Finset.sort_nodup codeSet (· ≤ ·)
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    exact List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle a b ha hb hab) fun hEq ↦
        Nat.ne_of_lt hab
          (congrArg Fin.val (hinj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hEq))
  have hpair_flatMap : ∀ {α : Type} {xs : List α} (r : α → α → Prop) (f : α → List ℕ),
      xs.Pairwise r →
      (∀ x ∈ xs, (f x).Pairwise (· < ·)) →
      (∀ x y, r x y → ∀ u ∈ f x, ∀ v ∈ f y, u < v) →
      (xs.flatMap f).Pairwise (· < ·) := by
    intro α xs r f hxs hfx hcross
    induction hxs with
    | nil => simp
    | @cons x xs hrel _ ih =>
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨hfx x List.mem_cons_self, ih fun y hy ↦ hfx y (List.mem_cons_of_mem x hy),
        fun u hu v hv ↦ ?_⟩
      obtain ⟨y, hy, hvy⟩ := List.mem_flatMap.mp hv
      exact hcross x y (hrel y hy) u hu v hvy
  have hfinRange_pw : ∀ M, (List.finRange M).Pairwise (fun a b : Fin M ↦ a.val < b.val) :=
    fun M ↦ List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by simpa using hab
  have hbit_lt : ∀ (i j : Fin k) (b : Fin (2 * m)) (t : Fin m),
      (if i.val = 0 ∧ j.val = 1 then
        if flip (t, ⟨b.val / 2, by have := b.isLt; omega⟩)
        then b.val % 2 else 1 - b.val % 2
       else b.val % 2) < 2 := fun i j b t ↦ by
    have := Nat.mod_lt b.val (by decide : 0 < 2)
    split_ifs <;> omega
  have hu_bound : ∀ (i j : Fin k) (b : Fin (2 * m)) (t : Fin m), i.val < j.val →
      i.val * (2 * m) + (2 * t.val + if i.val = 0 ∧ j.val = 1 then
          if flip (t, ⟨b.val / 2, by have := b.isLt; omega⟩)
          then b.val % 2 else 1 - b.val % 2
        else b.val % 2) < N := fun i j b t hij ↦ by
    have hb := hbit_lt i j b t
    have ht := t.isLt
    have hj_lt := j.isLt
    have hj_le : i.val + 1 ≤ k := by omega
    have hmul := Nat.mul_le_mul_right (2 * m) hj_le
    dsimp only [N]
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hp_rhs : rhs.Pairwise (· < ·) := by
    refine hpair_flatMap (fun j₁ j₂ : Fin k ↦ j₁.val < j₂.val) _
      (List.Pairwise.sublist (List.drop_sublist 1 _) (hfinRange_pw k)) (fun j hj ↦ ?_)
      (fun j₁ j₂ hj u hu v hv ↦ ?_)
    · refine hpair_flatMap (fun b₁ b₂ : Fin (2 * m) ↦ b₁.val < b₂.val) _
        (hfinRange_pw (2 * m)) (fun b _ ↦ ?_) (fun b₁ b₂ hb u hu v hv ↦ ?_)
      · refine hpair_flatMap (fun i₁ i₂ : Fin k ↦ i₁.val < i₂.val) _
          (List.Pairwise.sublist (List.take_sublist j.val _) (hfinRange_pw k)) (fun i _ ↦ ?_)
          (fun i₁ i₂ hi u hu v hv ↦ ?_)
        · rw [List.pairwise_map]
          refine List.Pairwise.imp_of_mem ?_ (hfinRange_pw m)
          intro t₁ t₂ _ _ ht
          have hb1 := hbit_lt i j b t₁; have hb2 := hbit_lt i j b t₂
          dsimp only; omega
        · obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hu
          obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hv
          have hb1 := hbit_lt i₁ j b t₁
          have ht1 := t₁.isLt
          have hmul := Nat.mul_le_mul_right (2 * m) (show i₁.val + 1 ≤ i₂.val from hi)
          rw [Nat.add_mul, Nat.one_mul] at hmul
          dsimp only; omega
      · obtain ⟨i₁, hi₁, hu'⟩ := List.mem_flatMap.mp hu
        obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hu'
        obtain ⟨i₂, hi₂, hv'⟩ := List.mem_flatMap.mp hv
        obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hv'
        have hi₁_lt : i₁.val < j.val := by
          obtain ⟨idx, hlt, hEq⟩ := List.mem_take_iff_getElem.mp hi₁
          simp only [List.length_finRange] at hlt
          have hidx : i₁.val = idx := by simpa using (congrArg Fin.val hEq).symm
          omega
        have hu_lt_N := hu_bound i₁ j b₁ t₁ hi₁_lt
        have hmul := Nat.mul_le_mul_left N (show j.val * (2 * m) + b₁.val + 1 ≤
          j.val * (2 * m) + b₂.val from by omega)
        rw [Nat.mul_add, Nat.mul_one] at hmul
        dsimp only; omega
    · obtain ⟨b₁, _, hu1⟩ := List.mem_flatMap.mp hu
      obtain ⟨i₁, hi₁, hu2⟩ := List.mem_flatMap.mp hu1
      obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hu2
      obtain ⟨b₂, _, hv1⟩ := List.mem_flatMap.mp hv
      obtain ⟨i₂, _, hv2⟩ := List.mem_flatMap.mp hv1
      obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hv2
      have hi₁_lt : i₁.val < j₁.val := by
        obtain ⟨idx, hlt, hEq⟩ := List.mem_take_iff_getElem.mp hi₁
        simp only [List.length_finRange] at hlt
        have hidx : i₁.val = idx := by simpa using (congrArg Fin.val hEq).symm
        omega
      have hu_lt_N := hu_bound i₁ j₁ b₁ t₁ hi₁_lt
      have hb1_lt := b₁.isLt
      have hj_mul := Nat.mul_le_mul_right (2 * m) (show j₁.val + 1 ≤ j₂.val from hj)
      rw [Nat.add_mul, Nat.one_mul] at hj_mul
      have hmul := Nat.mul_le_mul_left N (show j₁.val * (2 * m) + b₁.val + 1 ≤
        j₂.val * (2 * m) + b₂.val from by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      dsimp only; omega
  refine eq_of_pairwise_lt_of_mem_iff hp_codes hp_rhs fun c ↦ ?_
  rw [Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    obtain ⟨e, heG, rfl⟩ := Finset.mem_image.mp he'
    have he2 : e.card = 2 := G.edge_card e heG
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp he2
    have hpart_pq : p.1 ≠ q.1 := fun h1 ↦ hpq (G.partite _ heG p (by simp) q (by simp) h1)
    have hord : ∀ (p q : Fin k × Fin (2 * m)),
        ({p, q} : Finset _) ∈ G.edges → p.1 ≠ q.1 → p.1.val < q.1.val →
        listBaseCode N (edgeSortedList (({p, q} : Finset _).map
          (partiteVertexEquiv k (2 * m)).toEmbedding)) ∈ rhs := by
      intro p q heG hpart_pq hij
      let u := partiteVertexEquiv k (2 * m) p
      let w := partiteVertexEquiv k (2 * m) q
      have huw : u.val < w.val := by
        simp only [u, w, partiteVertexEquiv_apply_val]
        have := p.2.isLt
        have hmul := Nat.mul_le_mul_right (2 * m) (show p.1.val + 1 ≤ q.1.val from hij)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      have hsort_pair : edgeSortedList (({p, q} : Finset _).map
          (partiteVertexEquiv k (2 * m)).toEmbedding) = [u.val, w.val] := by
        have hp1 := pairwise_lt_edgeSortedList
          (({p, q} : Finset _).map (partiteVertexEquiv k (2 * m)).toEmbedding)
        have hp2 : ([u.val, w.val] : List ℕ).Pairwise (· < ·) := by simp [huw]
        exact eq_of_pairwise_lt_of_mem_iff hp1 hp2 fun x ↦ by
          simp [edgeSortedList_eq_sort, u, w]
      rw [hsort_pair]
      simp only [listBaseCode_cons, listBaseCode_nil, Nat.mul_zero, Nat.add_zero]
      have hcond := (mem_blockParityGraph_pair flip hpart_pq).mp heG
      let t : Fin m := ⟨p.2.val / 2, by have := p.2.isLt; omega⟩
      have hp_div := Nat.div_add_mod p.2.val 2
      have hp_mod := Nat.mod_lt p.2.val (by decide : 0 < 2)
      have hq_mod := Nat.mod_lt q.2.val (by decide : 0 < 2)
      have hbit_eq : p.2.val % 2 = (if p.1.val = 0 ∧ q.1.val = 1 then
          if flip (t, ⟨q.2.val / 2, by have := q.2.isLt; omega⟩)
          then q.2.val % 2 else 1 - q.2.val % 2
        else q.2.val % 2) := by
        have hnot10 : ¬(p.1.val = 1 ∧ q.1.val = 0) := by omega
        by_cases h01 : p.1.val = 0 ∧ q.1.val = 1
        · rw [ite_eq_left h01] at hcond ⊢
          cases hfl : flip (t, ⟨q.2.val / 2, _⟩)
          · dsimp only [t] at hfl; rw [hfl] at hcond
            simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [decide_eq_false_iff_not] at hcond; omega
          · dsimp only [t] at hfl; rw [hfl] at hcond
            simp only [↓reduceIte]
            simp only [decide_eq_true_eq] at hcond; omega
        · rw [ite_eq_right h01, ite_eq_right hnot10] at hcond
          rw [ite_eq_right h01]
          exact hcond
      dsimp only [rhs]
      simp only [List.mem_flatMap, List.mem_map]
      refine ⟨q.1, ?_, q.2, List.mem_finRange _, p.1, ?_, t, List.mem_finRange _, ?_⟩
      · rw [List.mem_drop_iff_getElem]
        have hq_lt := q.1.isLt
        have hq_pos : 1 ≤ q.1.val := by omega
        exact ⟨q.1.val - 1, by simp; omega, by simp [Fin.ext_iff]; omega⟩
      · rw [List.mem_take_iff_getElem]
        exact ⟨p.1.val, by simp [q.1.isLt.le, hij], by simp⟩
      · simp only [u, w, partiteVertexEquiv_apply_val, t] at hbit_eq ⊢
        rw [← hbit_eq]; omega
    by_cases hij : p.1.val < q.1.val
    · exact hord p q heG hpart_pq hij
    · have hji : q.1.val < p.1.val :=
        lt_of_le_of_ne (Nat.le_of_not_lt hij) fun h ↦ hpart_pq (Fin.ext h).symm
      rw [Finset.pair_comm] at heG ⊢
      exact hord q p heG hpart_pq.symm hji
  · intro hc
    dsimp only [rhs] at hc
    simp only [List.mem_flatMap, List.mem_map] at hc
    obtain ⟨j, hj_mem, b, _, i, hi_mem, t, _, rfl⟩ := hc
    have hij : i.val < j.val := by
      obtain ⟨idx, hlt, hEq⟩ := List.mem_take_iff_getElem.mp hi_mem
      simp only [List.length_finRange] at hlt
      have hidx : i.val = idx := by simpa using (congrArg Fin.val hEq).symm
      omega
    let bit := if i.val = 0 ∧ j.val = 1 then
        if flip (t, ⟨b.val / 2, by have := b.isLt; omega⟩)
        then b.val % 2 else 1 - b.val % 2
      else b.val % 2
    have hb_lt2 : bit < 2 := hbit_lt i j b t
    let p : Fin k × Fin (2 * m) := (i, ⟨2 * t.val + bit, by have := t.isLt; omega⟩)
    let q : Fin k × Fin (2 * m) := (j, b)
    have hpart_pq : p.1 ≠ q.1 := fun h ↦ Nat.ne_of_lt hij (congrArg Fin.val h)
    have heG : ({p, q} : Finset _) ∈ G.edges := by
      refine (mem_blockParityGraph_pair flip hpart_pq).mpr ?_
      have hnot10 : ¬(i.val = 1 ∧ j.val = 0) := by omega
      have hp_mod : (2 * t.val + bit) % 2 = bit := by omega
      have hq_mod := Nat.mod_lt b.val (by decide : 0 < 2)
      have hdiv_t : (⟨p.2.val / 2, by have := p.2.isLt; omega⟩ : Fin m) = t :=
        Fin.ext (by dsimp only [p]; omega)
      have hmod_p : p.2.val % 2 = bit := by dsimp only [p]; omega
      have hfst_p : p.1 = i := rfl
      have hfst_q : q.1 = j := rfl
      have hsnd_q : q.2 = b := rfl
      simp only [hfst_p, hfst_q, hsnd_q, hdiv_t, hmod_p]
      by_cases h01 : i.val = 0 ∧ j.val = 1
      · have htb : bit = if flip (t, ⟨b.val / 2, by have := b.isLt; omega⟩)
            then b.val % 2 else 1 - b.val % 2 := by
          dsimp only [bit]; rw [ite_eq_left h01]
        rw [ite_eq_left h01]; simp only [htb]
        cases hfl : flip (t, ⟨b.val / 2, _⟩)
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; omega
        · simp only [↓reduceIte, decide_eq_true_eq]
      · have htb : bit = b.val % 2 := by dsimp only [bit]; rw [ite_eq_right h01]
        rw [ite_eq_right h01, ite_eq_right hnot10]; simp only [htb]
    let e' := ({p, q} : Finset _).map (partiteVertexEquiv k (2 * m)).toEmbedding
    refine ⟨e', Finset.mem_image_of_mem _ heG, ?_⟩
    let u := partiteVertexEquiv k (2 * m) p
    let w := partiteVertexEquiv k (2 * m) q
    have huw : u.val < w.val := by
      simp only [u, w, partiteVertexEquiv_apply_val, p, q]
      have := t.isLt
      have hmul := Nat.mul_le_mul_right (2 * m) (show i.val + 1 ≤ j.val from hij)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hsort_pair : edgeSortedList e' = [u.val, w.val] := by
      have hp1 := pairwise_lt_edgeSortedList e'
      have hp2 : ([u.val, w.val] : List ℕ).Pairwise (· < ·) := by simp [huw]
      exact eq_of_pairwise_lt_of_mem_iff hp1 hp2 fun x ↦ by
        simp [e', edgeSortedList_eq_sort, u, w]
    rw [hsort_pair]
    simp [u, w, p, q, bit]

/-- Unconditional `Ω(n^2)` Word-RAM lower bound: for `3 ≤ k` and any `γ < 2`, no deterministic
`Cslib.WordRAM` program solves `RegularPartiteHypercliqueAtRate 2 k γ`. -/
theorem not_regularPartiteHypercliqueAtRate_two_of_lt_two {k : ℕ} (hk : 3 ≤ k) {γ : ℝ}
    (hγ : γ < 2) : ¬RegularPartiteHypercliqueAtRate 2 k γ := by
  rintro ⟨kW, R, p, time, K, hkW, hK, hp_dec, htime⟩
  -- Pick `m ≥ 2` large enough that `K * (2 * m) ^ γ < m ^ 2`:
  have h2_sub_pos : 0 < 2 - γ := by linarith
  have hγ_le2 : γ ≤ 2 := hγ.le
  -- Choose `m` using `(K * 4 + 2) < m ^ (2 - γ)`:
  let B_real : ℝ := ((4 * K + 4 : ℕ) : ℝ) ^ (1 / (2 - γ))
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt B_real
  let m := max m₀ 2
  have hm_ge2 : 2 ≤ m := le_max_right _ _
  have hm_pos : 1 ≤ m := by omega
  have hm_gt : B_real < (m : ℝ) := lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_left m₀ 2)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hB_nonneg : 0 ≤ B_real := by dsimp only [B_real]; positivity
  have hpow_gt : ((4 * K + 4 : ℕ) : ℝ) < (m : ℝ) ^ (2 - γ) := by
    have h1 := Real.rpow_lt_rpow hB_nonneg hm_gt h2_sub_pos
    dsimp only [B_real] at h1
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one] at h1
    exact h1
  have htime_lt_m2 : (K : ℝ) * ((2 * m : ℕ) : ℝ) ^ γ < ((m * m : ℕ) : ℝ) := by
    have h2m_le : ((2 * m : ℕ) : ℝ) ^ γ ≤ 4 * (m : ℝ) ^ γ := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
      have h2pow : (2 : ℝ) ^ γ ≤ 4 := by
        calc (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ.le
          _ = 4 := by norm_num
      have hmγ_pos : 0 < (m : ℝ) ^ γ := Real.rpow_pos_of_pos hm_rpos γ
      nlinarith
    have hsplit_m2 : ((m * m : ℕ) : ℝ) = (m : ℝ) ^ (2 - γ) * (m : ℝ) ^ γ := by
      rw [← Real.rpow_add hm_rpos, show 2 - γ + γ = (2 : ℝ) from by ring]
      norm_num [Nat.cast_mul, sq]
    have hmγ_pos : 0 < (m : ℝ) ^ γ := Real.rpow_pos_of_pos hm_rpos γ
    rw [hsplit_m2]
    have hK4 : (K : ℝ) * 4 < ((4 * K + 4 : ℕ) : ℝ) := by push_cast; linarith
    calc (K : ℝ) * ((2 * m : ℕ) : ℝ) ^ γ ≤ (K : ℝ) * (4 * (m : ℝ) ^ γ) :=
          mul_le_mul_of_nonneg_left h2m_le (Nat.cast_nonneg K)
      _ = ((K : ℝ) * 4) * (m : ℝ) ^ γ := by ring
      _ < ((4 * K + 4 : ℕ) : ℝ) * (m : ℝ) ^ γ := mul_lt_mul_of_pos_right hK4 hmγ_pos
      _ < (m : ℝ) ^ (2 - γ) * (m : ℝ) ^ γ := mul_lt_mul_of_pos_right hpow_gt hmγ_pos
  -- Evaluate `p` on the clique-free base instance at admissible width `w`:
  let instBase : RegularPartiteHypercliqueInstance 2 k :=
    { n := 2 * m
      lam := (k - 1) * m
      graph := blockParityGraph k m (fun _ ↦ false)
      isRegular := isRegular_blockParityGraph (by omega) _ }
  let instSw (xy : Fin m × Fin m) : RegularPartiteHypercliqueInstance 2 k :=
    { n := 2 * m
      lam := (k - 1) * m
      graph := blockParityGraph k m (fun q ↦ decide (q = xy))
      isRegular := isRegular_blockParityGraph (by omega) _ }
  let w := max (logWidth kW (k * (2 * m) + 3)) (logWidth 4 (k * (2 * m) + 2))
  have hw_allow : logWidth kW (k * (2 * m) + 3) ≤ w := le_max_left _ _
  have hw_fit4 : logWidth 4 (k * (2 * m) + 2) ≤ w := le_max_right _ _
  have hfit_base : InputFits w (encodePartiteHypergraph (2 * m) instBase.graph) :=
    (inputFits_encodeUniformHypergraph (by decide : 1 ≤ 2) (k * (2 * m))
      (toFinUniform instBase.graph)).mono hw_fit4
  have hnot_clq := not_hasPartiteClique_blockParity_false (m := m) hk
  obtain ⟨vBase, nSteps, hexec_base, hn_le, hvBase_le, hvBase_iff⟩ :=
    hp_dec instBase w hw_allow hfit_base
  have hvBase : vBase = 0 := by
    have : vBase ≠ 1 := mt hvBase_iff.mp hnot_clq
    omega
  subst hvBase
  have hn_lt_m2 : nSteps < Fintype.card (Fin m × Fin m) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have h1 : (nSteps : ℝ) ≤ (time instBase w : ℝ) := by exact_mod_cast hn_le
    have h2 := htime instBase w (by dsimp [instBase]; omega) hw_allow
    have hlt_r : (nSteps : ℝ) < ((m * m : ℕ) : ℝ) := (h1.trans h2).trans_lt htime_lt_m2
    exact_mod_cast hlt_r
  -- Disjoint 2-cell blocks `B xy = {3 + 2 * (2 * xy.2 * m + xy.1), 3 + 2 * ((2 * xy.2 + 1) * m +
  -- xy.1)}`
  let addr0 (xy : Fin m × Fin m) : ℕ := 3 + 2 * (2 * xy.2.val * m + xy.1.val)
  let addr1 (xy : Fin m × Fin m) : ℕ := 3 + 2 * ((2 * xy.2.val + 1) * m + xy.1.val)
  let blocks (xy : Fin m × Fin m) : Finset ℕ := {addr0 xy, addr1 xy}
  have hdisj : Pairwise fun xy₁ xy₂ ↦ Disjoint (blocks xy₁) (blocks xy₂) := by
    intro xy₁ xy₂ hne
    refine Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ hne ?_
    have hrecover : ∀ xy : Fin m × Fin m, a ∈ blocks xy →
        ((a - 3) / 2) % m = xy.1.val ∧ (((a - 3) / 2) / m) / 2 = xy.2.val := by
      intro xy ha
      have hx_lt := xy.1.isLt
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · dsimp only [addr0]
        have hd1 : ((3 + 2 * (2 * xy.2.val * m + xy.1.val) - 3) / 2) =
            xy.1.val + m * (2 * xy.2.val) := by ring_nf; omega
        rw [hd1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx_lt,
          Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt hx_lt, Nat.zero_add]
        exact ⟨rfl, by omega⟩
      · rw [Finset.mem_singleton.mp ha']
        dsimp only [addr1]
        have hd1 : ((3 + 2 * ((2 * xy.2.val + 1) * m + xy.1.val) - 3) / 2) =
            xy.1.val + m * (2 * xy.2.val + 1) := by ring_nf; omega
        rw [hd1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx_lt,
          Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt hx_lt, Nat.zero_add]
        exact ⟨rfl, by omega⟩
    obtain ⟨h1a, h1b⟩ := hrecover xy₁ ha₁
    obtain ⟨h2a, h2b⟩ := hrecover xy₂ ha₂
    exact Prod.ext (Fin.ext (h1a.symm.trans h2a)) (Fin.ext (h1b.symm.trans h2b))
  -- Outside `blocks xy`, `(Data.init (encodePartiteHypergraph (2*m) (instSw xy).graph)).mem`
  -- agrees with `(Data.init (encodePartiteHypergraph (2*m) instBase.graph)).mem`!
  have hmem_agree : ∀ (xy : Fin m × Fin m) (a : ℕ), a ∉ blocks xy →
      (Data.init (encodePartiteHypergraph (2 * m) (instSw xy).graph) : Data R).mem a =
        (Data.init (encodePartiteHypergraph (2 * m) instBase.graph) : Data R).mem a := by
    intro xy a ha_not
    let N' := k * (2 * m)
    have hN'_pos : 0 < N' := by dsimp [N']; positivity
    let cBase := ((toFinUniform instBase.graph).edges.image fun e ↦
      listBaseCode N' (edgeSortedList e)).sort (· ≤ ·)
    let cSw := ((toFinUniform (instSw xy).graph).edges.image fun e ↦
      listBaseCode N' (edgeSortedList e)).sort (· ≤ ·)
    have hcBase_eq :
        cBase = (blockParityTuples k m).map (blockParityEdgeCode k m (fun _ ↦ false)) :=
      sortedCodes_blockParityGraph hk hm_pos (fun _ ↦ false)
    have hcSw_eq :
        cSw = (blockParityTuples k m).map (blockParityEdgeCode k m (fun q ↦ decide (q = xy))) :=
      sortedCodes_blockParityGraph hk hm_pos (fun q ↦ decide (q = xy))
    have hlen_c : cSw.length = cBase.length := by
      rw [hcSw_eq, hcBase_eq, List.length_map, List.length_map]
    have hlen_enc : (encodePartiteHypergraph (2 * m) (instSw xy).graph).length =
        (encodePartiteHypergraph (2 * m) instBase.graph).length := by
      rw [encodePartiteHypergraph_eq, encodePartiteHypergraph_eq,
        length_encodeUniformHypergraph (by decide) N',
          length_encodeUniformHypergraph (by decide) N',
        card_edges_toFinUniform, card_edges_toFinUniform]
      have h1 := card_image_edgeCode (by decide : 1 ≤ 2) N' (toFinUniform (instSw xy).graph)
      have h2 := card_image_edgeCode (by decide : 1 ≤ 2) N' (toFinUniform instBase.graph)
      have hs1 : cSw.length = (instSw xy).graph.edges.card := by
        dsimp [cSw]; rw [Finset.length_sort, h1, card_edges_toFinUniform]
      have hs2 : cBase.length = instBase.graph.edges.card := by
        dsimp [cBase]; rw [Finset.length_sort, h2, card_edges_toFinUniform]
      omega
    cases a with
    | zero => simp [Data.init_mem_zero, hlen_enc]
    | succ idx =>
      simp only [Data.init_mem_succ]
      cases idx with
      | zero => rfl
      | succ idx1 =>
        cases idx1 with
        | zero =>
          change ([N', (toFinUniform (instSw xy).graph).edges.card] ++ _)[1]?.getD 0 =
            ([N', (toFinUniform instBase.graph).edges.card] ++ _)[1]?.getD 0
          have hlen_eq := hlen_enc
          rw [encodePartiteHypergraph_eq, encodePartiteHypergraph_eq,
            length_encodeUniformHypergraph (by decide) N',
            length_encodeUniformHypergraph (by decide) N'] at hlen_eq
          have hcards : (toFinUniform (instSw xy).graph).edges.card =
              (toFinUniform instBase.graph).edges.card := by omega
          simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some, hcards]
        | succ t =>
          -- `a = t + 3`, accessing `cSw.flatMap (decodeBaseList N' 2)` at `t`!
          let eIdx := t / 2
          let rBit := t % 2
          by_cases heIdx : eIdx < cBase.length
          · have heSw : eIdx < cSw.length := by rwa [hlen_c]
            have hget1 := getElem?_flatMap_decodeBaseList (B := N') (h := 2) cSw eIdx heSw
              ⟨rBit, Nat.mod_lt t (by decide)⟩
            have hget2 := getElem?_flatMap_decodeBaseList (B := N') (h := 2) cBase eIdx heIdx
              ⟨rBit, Nat.mod_lt t (by decide)⟩
            have henc1 : encodePartiteHypergraph (2 * m) (instSw xy).graph =
                [N', cSw.length] ++ cSw.flatMap (decodeBaseList N' 2) := by
              dsimp only [cSw]; rw [encodePartiteHypergraph_eq, encodeUniformHypergraph_eq]
              rw [Finset.length_sort, card_image_edgeCode (by decide) N']
            have henc2 : encodePartiteHypergraph (2 * m) instBase.graph =
                [N', cBase.length] ++ cBase.flatMap (decodeBaseList N' 2) := by
              dsimp only [cBase]; rw [encodePartiteHypergraph_eq, encodeUniformHypergraph_eq]
              rw [Finset.length_sort, card_image_edgeCode (by decide) N']
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, henc1, henc2,
              show t + 2 = 2 + eIdx * 2 + rBit from by dsimp [eIdx, rBit]; omega, hget1, hget2]
            simp only [Option.getD_some]
            -- Inspect `cSw[eIdx]` vs `cBase[eIdx]` via `decodeBaseList N' 2`:
            -- Second digit (`rBit = 1`, `c / N'`) is ALWAYS `j * 2m + b`, independent of `flip`!
            -- First digit (`rBit = 0`, `c % N'`) only differs when `j = 1`, `i = 0`, `b / 2 =
            -- xy.2`,
            -- `t' = xy.1`, which gives `eIdx = b * m + xy.1` and `rBit = 0`, i.e. `a ∈ blocks xy`!
            let tuples := blockParityTuples k m
            have htuples_len : eIdx < tuples.length := by
              have hcB : cBase.length = tuples.length := by
                rw [hcBase_eq, List.length_map]
              omega
            rcases htup : tuples[eIdx]'htuples_len with ⟨j, b, i, t'⟩
            have hcSw_val : cSw[eIdx]'heSw =
                (let bit := if i.val = 0 ∧ j.val = 1 then
                    if decide ((t', (⟨b.val / 2, by have := b.isLt; omega⟩ : Fin m)) = xy)
                    then b.val % 2 else 1 - b.val % 2
                  else b.val % 2
                (i.val * (2 * m) + (2 * t'.val + bit)) + N' * (j.val * (2 * m) + b.val)) := by
              have hgetL := congrArg (·[eIdx]?) hcSw_eq
              rw [List.getElem?_eq_getElem heSw, List.getElem?_map,
                List.getElem?_eq_getElem htuples_len, htup] at hgetL
              simpa [blockParityEdgeCode, N'] using Option.some.inj hgetL
            have hcBase_val : cBase[eIdx]'heIdx =
                (let bit := if i.val = 0 ∧ j.val = 1 then 1 - b.val % 2 else b.val % 2
                (i.val * (2 * m) + (2 * t'.val + bit)) + N' * (j.val * (2 * m) + b.val)) := by
              have hgetL := congrArg (·[eIdx]?) hcBase_eq
              rw [List.getElem?_eq_getElem heIdx, List.getElem?_map,
                List.getElem?_eq_getElem htuples_len, htup] at hgetL
              simpa [blockParityEdgeCode, N'] using Option.some.inj hgetL
            have hij_tup : i.val < j.val := by
              have hmem_tup : (j, b, i, t') ∈ tuples := htup ▸ List.getElem_mem htuples_len
              dsimp only [tuples, blockParityTuples] at hmem_tup
              simp only [List.mem_flatMap, List.mem_map] at hmem_tup
              obtain ⟨j', _, b', _, i', hi'_m, t'', _, heq_p⟩ := hmem_tup
              have hj'_eq : j' = j := (Prod.mk.inj heq_p).1
              have hi'_eq : i' = i := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq_p).2).2).1
              obtain ⟨idx', hlt', hEq'⟩ := List.mem_take_iff_getElem.mp hi'_m
              simp only [List.length_finRange] at hlt'
              have hidx' : i'.val = idx' := by simpa using (congrArg Fin.val hEq').symm
              rw [← hi'_eq, ← hj'_eq]
              omega
            have hu1_lt : ∀ bit < 2, i.val * (2 * m) + (2 * t'.val + bit) < N' := fun bit hbit ↦ by
              have ht_lt := t'.isLt
              have hj_lt := j.isLt
              have hj_le : i.val + 1 ≤ k := by omega
              have hmul := Nat.mul_le_mul_right (2 * m) hj_le
              rw [Nat.add_mul, Nat.one_mul] at hmul
              dsimp only [N']; omega
            have hb_mod2 := Nat.mod_lt b.val (by decide : 0 < 2)
            rw [hcSw_val, hcBase_val]
            rcases Nat.mod_two_eq_zero_or_one t with hr0 | hr1
            · -- `rBit = 0` (`t % 2 = 0`): first vertex digit
              have hr_eq : rBit = 0 := hr0
              simp only [hr_eq, decodeBaseList_succ, List.getElem_cons_zero]
              rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (hu1_lt _ (by split_ifs <;> omega)),
                Nat.mod_eq_of_lt (hu1_lt _ (by split_ifs <;> omega))]
              by_cases h01 : i.val = 0 ∧ j.val = 1
              · by_cases hxy : (t', (⟨b.val / 2, by have := b.isLt; omega⟩ : Fin m)) = xy
                · exfalso
                  -- Here `j = 1`, `i = 0`, `t' = xy.1`, `b / 2 = xy.2`, so `eIdx = b * m + xy.1`!
                  -- In `tuples`, the `j = 1` prefix has length `(2 * m) * (1 * m) = 2 * m^2`,
                  -- and at `(j = 1, b, i = 0, t')` the index IS `b.val * m + t'.val`!
                  have hj1_block : eIdx = b.val * m + t'.val := by
                    have hdrop1 : (List.finRange k).drop 1 =
                        ⟨1, by omega⟩ :: (List.finRange k).drop 2 := by
                      rw [← List.getElem_cons_drop (by simp; omega)]; simp
                    have htake1 : (List.finRange k).take 1 = [⟨0, by omega⟩] :=
                      List.ext_getElem (by simp; omega) fun idx h1 _ ↦ by
                        have hidx0 : idx = 0 := by
                          simp [Nat.min_eq_left (by omega : 1 ≤ k)] at h1; omega
                        subst hidx0; simp
                    let j1List : List (Fin k × Fin (2 * m) × Fin k × Fin m) :=
                      (List.finRange (2 * m)).flatMap fun b' ↦
                        (List.finRange m).map fun t'' ↦ (⟨1, by omega⟩, b', ⟨0, by omega⟩, t'')
                    have htuples_head : tuples = j1List ++
                        (((List.finRange k).drop 2).flatMap fun j' ↦
                          (List.finRange (2 * m)).flatMap fun b' ↦
                            ((List.finRange k).take j'.val).flatMap fun i' ↦
                              (List.finRange m).map fun t'' ↦ (j', b', i', t'')) := by
                      dsimp only [tuples, blockParityTuples]
                      rw [hdrop1, List.flatMap_cons, htake1]
                      simp [j1List]
                    have hj1_len : j1List.length = 2 * m * m := by
                      dsimp only [j1List]; rw [List.length_flatMap]; simp
                    have heIdx_lt_j1 : eIdx < j1List.length := by
                      by_contra hge
                      have hge' := Nat.le_of_not_lt hge
                      have hget_r := congrArg (·[eIdx]?) htuples_head
                      rw [List.getElem?_eq_getElem htuples_len, htup,
                        List.getElem?_append_right hge'] at hget_r
                      have hmem_tail := List.mem_of_getElem? hget_r.symm
                      simp only [List.mem_flatMap, List.mem_map] at hmem_tail
                      obtain ⟨j', hj'_m, _, _, _, _, _, _, heq_j⟩ := hmem_tail
                      have hj'_eq : j' = j := (Prod.mk.inj heq_j).1
                      obtain ⟨idx', _, hEq'⟩ := List.mem_drop_iff_getElem.mp hj'_m
                      simp only [List.getElem_finRange] at hEq'
                      have : j'.val = 2 + idx' := congrArg Fin.val hEq'.symm
                      rw [hj'_eq] at this
                      omega
                    have hget_l : j1List[eIdx]? = some (j, b, i, t') := by
                      have hget_r := congrArg (·[eIdx]?) htuples_head
                      rw [List.getElem?_eq_getElem htuples_len, htup,
                        List.getElem?_append_left heIdx_lt_j1] at hget_r
                      exact hget_r.symm
                    have hj1_at : ∀ (b0 : Fin (2 * m)) (t0 : Fin m),
                        j1List[b0.val * m + t0.val]? =
                          some (⟨1, by omega⟩, b0, ⟨0, by omega⟩, t0) := fun b0 t0 ↦ by
                      have hsplit_b : List.finRange (2 * m) =
                          (List.finRange (2 * m)).take b0.val ++
                            b0 :: (List.finRange (2 * m)).drop (b0.val + 1) := by
                        conv_lhs => rw [← List.take_append_drop b0.val (List.finRange (2 * m))]
                        rw [List.drop_eq_getElem_cons (by simp)]
                        simp
                      have htake_b : (((List.finRange (2 * m)).take b0.val).flatMap fun b' ↦
                          (List.finRange m).map fun t'' ↦
                            ((⟨1, by omega⟩ : Fin k), b', (⟨0, by omega⟩ : Fin k), t'')).length =
                          b0.val * m := by
                        rw [List.length_flatMap]; simp
                      dsimp only [j1List]
                      rw [hsplit_b, List.flatMap_append, List.flatMap_cons,
                        List.getElem?_append_right (by rw [htake_b]; omega), htake_b,
                        Nat.add_sub_cancel_left,
                        List.getElem?_append_left (by simp [t0.isLt]),
                        List.getElem?_map, List.getElem?_eq_getElem (by simp)]
                      simp
                    let b0 : Fin (2 * m) := ⟨eIdx / m, Nat.div_lt_of_lt_mul
                      (by rw [Nat.mul_comm]; simpa [hj1_len] using heIdx_lt_j1)⟩
                    let t0 : Fin m := ⟨eIdx % m, Nat.mod_lt eIdx (by omega)⟩
                    have hdiv_eIdx : b0.val * m + t0.val = eIdx := by
                      dsimp only [b0, t0]; rw [Nat.mul_comm]; exact Nat.div_add_mod eIdx m
                    have heq_some := (hj1_at b0 t0).symm.trans (hdiv_eIdx.symm ▸ hget_l)
                    have hb_eq : b0 = b :=
                      (Prod.mk.inj (Prod.mk.inj (Option.some.inj heq_some)).2).1
                    have ht_eq : t0 = t' :=
                      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Option.some.inj heq_some)).2).2).2
                    rw [← hb_eq, ← ht_eq, hdiv_eIdx]
                  have ht'_eq : t'.val = xy.1.val := congrArg (fun p ↦ p.1.val) hxy
                  have hb_div : b.val / 2 = xy.2.val := congrArg (fun p ↦ p.2.val) hxy
                  have ht_even : t = 2 * eIdx := by dsimp [eIdx]; omega
                  have hb_cases : b.val = 2 * xy.2.val ∨ b.val = 2 * xy.2.val + 1 := by omega
                  rcases hb_cases with hb0 | hb1
                  · exact ha_not (Finset.mem_insert.mpr (Or.inl (by
                      dsimp only [addr0]; rw [ht_even, hj1_block, hb0, ht'_eq]; ring)))
                  · exact ha_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by
                      dsimp only [addr1]; rw [ht_even, hj1_block, hb1, ht'_eq]; ring))))
                · simp [h01, hxy]
              · simp [h01]
            · -- `rBit = 1` (`t % 2 = 1`): second vertex digit `j * 2m + b`, identical!
              have hr_eq : rBit = 1 := hr1
              simp only [hr_eq, decodeBaseList_succ, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [Nat.add_mul_div_left _ _ hN'_pos, Nat.add_mul_div_left _ _ hN'_pos,
                Nat.div_eq_of_lt (hu1_lt _ (by split_ifs <;> omega)),
                Nat.div_eq_of_lt (hu1_lt _ (by split_ifs <;> omega)), Nat.zero_add]
          · -- Beyond `cBase.length`: out of bounds in both encodings!
            have hge1 : (encodePartiteHypergraph (2 * m) (instSw xy).graph).length ≤ t + 2 := by
              rw [hlen_enc, encodePartiteHypergraph_eq,
                length_encodeUniformHypergraph (by decide) N', card_edges_toFinUniform]
              have hs2 : cBase.length = instBase.graph.edges.card := by
                dsimp [cBase]
                rw [Finset.length_sort, card_image_edgeCode (by decide) N',
                  card_edges_toFinUniform]
              dsimp [eIdx] at heIdx; omega
            have hge2 : (encodePartiteHypergraph (2 * m) instBase.graph).length ≤ t + 2 := by
              rwa [← hlen_enc]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1,
              List.getElem?_eq_none hge2]
  obtain ⟨xy, hexec_sw⟩ := executes_eq_of_disjoint_mem_blocks
    (alt := fun xy ↦ encodePartiteHypergraph (2 * m) (instSw xy).graph)
    hexec_base blocks hdisj hn_lt_m2 hmem_agree
  have hfit_sw : InputFits w (encodePartiteHypergraph (2 * m) (instSw xy).graph) :=
    (inputFits_encodeUniformHypergraph (by decide : 1 ≤ 2) (k * (2 * m))
      (toFinUniform (instSw xy).graph)).mono hw_fit4
  have hclq_sw := hasPartiteClique_blockParity_single hk hm_pos xy
  obtain ⟨vSw, nSw, hexec_sw_true, _, _, hvSw_iff⟩ :=
    hp_dec (instSw xy) w hw_allow hfit_sw
  have hvSw : vSw = 1 := hvSw_iff.mpr hclq_sw
  subst hvSw
  obtain ⟨t1, m1, hr1, hh1, _⟩ := hexec_sw
  obtain ⟨t2, m2, hr2, hh2, _⟩ := hexec_sw_true
  obtain ⟨_, hval_eq, _⟩ := runs_halt_unique hr1 hh1 hr2 hh2
  exact Nat.zero_ne_one hval_eq

end Papers.arxiv_2505_17314

end
