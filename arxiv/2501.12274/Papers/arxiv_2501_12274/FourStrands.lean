module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Ohad Elishco, Ryan
   Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi, "Making It to First: The Random Access
   Problem in DNA Storage", arXiv:2501.12274, https://arxiv.org/abs/2501.12274, DOI:
   https://doi.org/10.1109/tit.2026.3699871. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12274.Defs
public import Papers.arxiv_2501_12274.GkConstruction

import PaperLib.Combinatorics.LabeledTree.Cayley
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2501_12274.HittingFormula
import Papers.arxiv_2501_12274.ProblemBridge
import Papers.arxiv_2501_12274.RecoveryGraph

/-!
# Four-Strand Random Access Analysis (`k = 4`)

Formalizes Section 4.2.2 (`Four Information Strands`) of Boruchovsky et al., "Making It to First:
The Random Access Problem in DNA Storage" (`arXiv:2501.12274v2`):
- exact non-recovery subset count `betaCount_g4Rep` for `G_4(x, y)` via connected-component tree
  decomposition and Cayley's formula;
- Lemma 6, all five cases `(i)–(v)` for `α_i^s(G_4(x, y))`;
- a general hockey-stick ratio identity `sum_Ico_choose_sub_div_choose` and the resulting exact
  closed form `toReal_TmaxMatrix_g4Rep` for `T_max(G_4(x, y))`;
- Proposition 1: `TAsymp 4 ≤ ENNReal.ofReal (0.863814 * 4)` via `x = 1000`,
  `y = 950`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_12274

open scoped ENNReal

/-! ### Graph-component tree decomposition and `betaCount` for `G_4(x, y)` -/

private def walkInduce {V : Type*} {Γ : SimpleGraph V} (C : Set V) :
    ∀ {a b : V} (p : Γ.Walk a b), (∀ z ∈ p.support, z ∈ C) →
      (ha : a ∈ C) → (hb : b ∈ C) → (Γ.induce C).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := c) hadj q, hp, _, hb =>
    have hc : c ∈ C := hp c (List.mem_cons_of_mem _ q.start_mem_support)
    .cons (v := (⟨c, hc⟩ : C)) hadj
      (walkInduce C q (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)) hc hb)

private lemma walkInduce_support {V : Type*} {Γ : SimpleGraph V} (C : Set V) :
    ∀ {a b : V} (p : Γ.Walk a b) (hp : ∀ z ∈ p.support, z ∈ C) (ha : a ∈ C) (hb : b ∈ C),
      (walkInduce C p hp ha hb).support.map Subtype.val = p.support
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ q, hp, _, hb => by
    simp only [walkInduce, SimpleGraph.Walk.support_cons]
    exact congrArg (_ :: ·)
      (walkInduce_support C q (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)) _ hb)

private lemma walkInduce_edges {V : Type*} {Γ : SimpleGraph V} (C : Set V) :
    ∀ {a b : V} (p : Γ.Walk a b) (hp : ∀ z ∈ p.support, z ∈ C) (ha : a ∈ C) (hb : b ∈ C),
      (walkInduce C p hp ha hb).edges.map (Sym2.map Subtype.val) = p.edges
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ q, hp, _, hb => by
    simp only [walkInduce, SimpleGraph.Walk.edges_cons]
    exact congrArg (_ :: ·)
      (walkInduce_edges C q (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)) _ hb)

private lemma walkInduce_isCycle {V : Type*} {Γ : SimpleGraph V} (C : Set V) {u : V}
    {c : Γ.Walk u u} (hc : c.IsCycle) (hc_supp : ∀ z ∈ c.support, z ∈ C) (hu : u ∈ C) :
    (walkInduce C c hc_supp hu hu).IsCycle := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def]
    have hnd : ((walkInduce C c hc_supp hu hu).edges.map (Sym2.map Subtype.val)).Nodup := by
      rw [walkInduce_edges]
      exact hc.edges_nodup
    exact List.Nodup.of_map _ hnd
  · cases c with
    | nil => exact (hc.ne_nil rfl).elim
    | cons _ _ => intro h; cases h
  · have hnd : ((walkInduce C c hc_supp hu hu).support.tail.map Subtype.val).Nodup := by
      rw [List.map_tail, walkInduce_support]
      exact hc.support_nodup
    exact List.Nodup.of_map _ hnd

private noncomputable def reachComp {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (i : Fin k) : Finset (Fin k) :=
  let _ : DecidablePred (fun w ↦ (colSubsetGraph S).Reachable i w) := Classical.decPred _
  Finset.univ.filter fun w ↦ (colSubsetGraph S).Reachable i w

private lemma mem_reachComp {k x y : ℕ}
    {S : Finset (Fin (k * y + k.choose 2 * x))} {i w : Fin k} :
    w ∈ reachComp S i ↔ (colSubsetGraph S).Reachable i w := by
  simp [reachComp]

private lemma self_mem_reachComp {k x y : ℕ}
    (S : Finset (Fin (k * y + k.choose 2 * x))) (i : Fin k) :
    i ∈ reachComp S i :=
  mem_reachComp.mpr (SimpleGraph.Reachable.refl i)

private def isOutside {k : ℕ} (x y : ℕ) (W : Finset (Fin k))
    (c : Fin (k * y + k.choose 2 * x)) : Prop :=
  match (gkColEquiv k x y).symm c with
  | Sum.inl (p, _) => p.1.1 ∉ W ∧ p.1.2 ∉ W
  | Sum.inr (w, _) => w ∉ W

private noncomputable def outsideFinset {k : ℕ} (x y : ℕ) (W : Finset (Fin k)) :
    Finset (Fin (k * y + k.choose 2 * x)) :=
  let _ : DecidablePred (isOutside x y W) := Classical.decPred _
  Finset.univ.filter (isOutside x y W)

private lemma mem_outsideFinset {k x y : ℕ} {W : Finset (Fin k)}
    {c : Fin (k * y + k.choose 2 * x)} :
    c ∈ outsideFinset x y W ↔ isOutside x y W c := by
  simp [outsideFinset]

private noncomputable def edgePairs {k : ℕ} {W : Finset (Fin k)} (T : SimpleGraph W) :
    Finset (PairIdx k) :=
  let _ : DecidablePred (fun p : PairIdx k ↦
      ∃ (h1 : p.1.1 ∈ W) (h2 : p.1.2 ∈ W), T.Adj ⟨p.1.1, h1⟩ ⟨p.1.2, h2⟩) :=
    Classical.decPred _
  Finset.univ.filter fun p : PairIdx k ↦
    ∃ (h1 : p.1.1 ∈ W) (h2 : p.1.2 ∈ W), T.Adj ⟨p.1.1, h1⟩ ⟨p.1.2, h2⟩

private lemma mem_edgePairs {k : ℕ} {W : Finset (Fin k)} {T : SimpleGraph W}
    {p : PairIdx k} :
    p ∈ edgePairs T ↔ ∃ (h1 : p.1.1 ∈ W) (h2 : p.1.2 ∈ W), T.Adj ⟨p.1.1, h1⟩ ⟨p.1.2, h2⟩ := by
  simp [edgePairs]

private lemma edgePairs_fst_mem {k : ℕ} {W : Finset (Fin k)} {T : SimpleGraph W}
    {p : PairIdx k} (hp : p ∈ edgePairs T) : p.1.1 ∈ W :=
  (mem_edgePairs.mp hp).1

private lemma edgePairs_snd_mem {k : ℕ} {W : Finset (Fin k)} {T : SimpleGraph W}
    {p : PairIdx k} (hp : p ∈ edgePairs T) : p.1.2 ∈ W :=
  (mem_edgePairs.mp hp).2.1

private lemma edgePairs_adj {k : ℕ} {W : Finset (Fin k)} {T : SimpleGraph W}
    {p : PairIdx k} (hp : p ∈ edgePairs T) :
    T.Adj ⟨p.1.1, edgePairs_fst_mem hp⟩ ⟨p.1.2, edgePairs_snd_mem hp⟩ :=
  (mem_edgePairs.mp hp).2.2

private lemma card_edgePairs_of_isTree {k : ℕ} {W : Finset (Fin k)} {T : SimpleGraph W}
    (hT : T.IsTree) : (edgePairs T).card = W.card - 1 := by
  classical
  let eFun : edgePairs T → T.edgeFinset := fun ⟨p, hp⟩ ↦
    ⟨s(⟨p.1.1, edgePairs_fst_mem hp⟩, ⟨p.1.2, edgePairs_snd_mem hp⟩),
      by simpa using edgePairs_adj hp⟩
  have heBij : Function.Bijective eFun := by
    constructor
    · rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
      have hsym : s((⟨p₁.1.1, edgePairs_fst_mem hp₁⟩ : W), ⟨p₁.1.2, edgePairs_snd_mem hp₁⟩) =
          s((⟨p₂.1.1, edgePairs_fst_mem hp₂⟩ : W), ⟨p₂.1.2, edgePairs_snd_mem hp₂⟩) :=
        congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val h1)
          (congrArg Subtype.val h2)))
      · exfalso
        have ha : p₁.1.1 < p₁.1.2 := p₁.2
        have hb : p₂.1.1 < p₂.1.2 := p₂.2
        have hv1 : p₁.1.1 = p₂.1.2 := congrArg Subtype.val h1
        have hv2 : p₁.1.2 = p₂.1.1 := congrArg Subtype.val h2
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : T.Adj u v := by simpa using he
        have hne : u.1 ≠ v.1 := Subtype.val_injective.ne hadj.ne
        let p := PairIdx.pair u.1 v.1 hne
        have hp : p ∈ edgePairs T := by
          rw [mem_edgePairs]
          rcases (PairIdx.pair_eq_iff hne p).mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨h1.symm ▸ u.2, h2.symm ▸ v.2, ?_⟩
            convert hadj using 1 <;> ext <;> simp [h1, h2]
          · refine ⟨h1.symm ▸ v.2, h2.symm ▸ u.2, ?_⟩
            convert hadj.symm using 1 <;> ext <;> simp [h1, h2]
        refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
        dsimp only [eFun]
        rw [Sym2.eq_iff]
        rcases (PairIdx.pair_eq_iff hne p).mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  have hcard := Fintype.card_of_bijective heBij
  simp only [Fintype.card_coe] at hcard
  have htree := hT.card_edgeFinset
  rw [Fintype.card_coe] at htree
  omega

private lemma card_pairIdx_outside {k : ℕ} (W : Finset (Fin k)) :
    (Finset.univ.filter fun p : PairIdx k ↦ p.1.1 ∉ W ∧ p.1.2 ∉ W).card =
      (k - W.card).choose 2 := by
  classical
  let A := Finset.univ.filter fun p : PairIdx k ↦ p.1.1 ∉ W ∧ p.1.2 ∉ W
  let B := Finset.powersetCard 2 Wᶜ
  let f : A → B := fun ⟨p, hp⟩ ↦
    ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr ⟨fun z hz ↦ by
      have hp' := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [hp'],
      Finset.card_pair p.2.ne⟩⟩
  have hfBij : Function.Bijective f := by
    constructor
    · rintro ⟨p₁, _⟩ ⟨p₂, _⟩ heq
      have hset : ({p₁.1.1, p₁.1.2} : Finset (Fin k)) = {p₂.1.1, p₂.1.2} :=
        congrArg Subtype.val heq
      have hm1 : p₁.1.1 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin k)) :=
        hset ▸ Finset.mem_insert_self _ _
      have hm2 : p₁.1.2 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin k)) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hn1 : p₂.1.1 ∈ ({p₁.1.1, p₁.1.2} : Finset (Fin k)) :=
        hset.symm ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hn1
      have hp1 : p₁.1.1 < p₁.1.2 := p₁.2
      have hp2 : p₂.1.1 < p₂.1.2 := p₂.2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> rcases hn1 with h3 | h3 <;>
        first | omega | exact Subtype.ext (Subtype.ext (Prod.ext (by omega) (by omega)))
    · rintro ⟨S, hS⟩
      obtain ⟨hsub, hcard2⟩ := Finset.mem_powersetCard.mp hS
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard2
      have hu : u ∉ W := Finset.mem_compl.mp (hsub (Finset.mem_insert_self _ _))
      have hv : v ∉ W := Finset.mem_compl.mp (hsub (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))
      let p := PairIdx.pair u v huv
      have hp : p ∈ A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (PairIdx.pair_eq_iff huv p).mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hu, h2 ▸ hv⟩
        · exact ⟨h1 ▸ hv, h2 ▸ hu⟩
      refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
      dsimp only [f]
      rcases (PairIdx.pair_eq_iff huv p).mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Finset.pair_comm]
  have hcard := Fintype.card_of_bijective hfBij
  simp only [Fintype.card_coe] at hcard
  rw [hcard, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]

private lemma card_outsideFinset {k : ℕ} (x y : ℕ) (W : Finset (Fin k)) :
    (outsideFinset x y W).card = (k - W.card).choose 2 * x + (k - W.card) * y := by
  classical
  let e := gkColEquiv k x y
  let P₁ : Finset (PairIdx k × Fin x) := Finset.univ.filter fun pr ↦
    pr.1.1.1 ∉ W ∧ pr.1.1.2 ∉ W
  let P₂ : Finset (Fin k × Fin y) := Finset.univ.filter fun wr ↦ wr.1 ∉ W
  have himg : outsideFinset x y W =
      (P₁.image (fun pr ↦ e (Sum.inl pr))) ∪ (P₂.image (fun wr ↦ e (Sum.inr wr))) := by
    ext c
    rw [mem_outsideFinset, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · intro hc
      obtain ⟨a, ha⟩ := e.surjective c
      subst ha
      simp only [isOutside, e, Equiv.symm_apply_apply] at hc
      cases a with
      | inl pr => exact Or.inl ⟨pr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
      | inr wr => exact Or.inr ⟨wr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
    · rintro (⟨pr, hpr, rfl⟩ | ⟨wr, hwr, rfl⟩)
      · simp only [isOutside, e, Equiv.symm_apply_apply]
        exact (Finset.mem_filter.mp hpr).2
      · simp only [isOutside, e, Equiv.symm_apply_apply]
        exact (Finset.mem_filter.mp hwr).2
  have hdisj : Disjoint (P₁.image (fun pr ↦ e (Sum.inl pr)))
      (P₂.image (fun wr ↦ e (Sum.inr wr))) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨pr, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨wr, _, heq⟩
    exact Sum.inl_ne_inr (e.injective heq).symm
  have hinj1 : Function.Injective (fun pr ↦ e (Sum.inl pr)) := e.injective.comp Sum.inl_injective
  have hinj2 : Function.Injective (fun wr ↦ e (Sum.inr wr)) := e.injective.comp Sum.inr_injective
  rw [himg, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]
  have hP1 : P₁.card = (k - W.card).choose 2 * x := by
    have hprod : P₁ = (Finset.univ.filter fun p : PairIdx k ↦ p.1.1 ∉ W ∧ p.1.2 ∉ W) ×ˢ
        (Finset.univ : Finset (Fin x)) := by ext ⟨p, r⟩; simp [P₁]
    rw [hprod, Finset.card_product, Finset.card_fin, card_pairIdx_outside]
  have hP2 : P₂.card = (k - W.card) * y := by
    have hprod : P₂ = Wᶜ ×ˢ (Finset.univ : Finset (Fin y)) := by ext ⟨w, r⟩; simp [P₂]
    rw [hprod, Finset.card_product, Finset.card_fin, Finset.card_compl, Fintype.card_fin]
  rw [hP1, hP2]

private lemma card_subsets_mem_card {k : ℕ} (i : Fin k) {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun W : Finset (Fin k) ↦ i ∈ W ∧ W.card = m).card =
      (k - 1).choose (m - 1) := by
  classical
  let A := Finset.univ.filter fun W : Finset (Fin k) ↦ i ∈ W ∧ W.card = m
  let B := Finset.powersetCard (m - 1) (Finset.univ.erase i)
  let f : A → B := fun ⟨W, hW⟩ ↦ ⟨W.erase i, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
    rw [Finset.mem_erase] at hx ⊢; exact ⟨hx.1, Finset.mem_univ _⟩, by
    have := (Finset.mem_filter.mp hW).2
    rw [Finset.card_erase_of_mem this.1, this.2]⟩⟩
  have hfBij : Function.Bijective f := by
    constructor
    · rintro ⟨W₁, hW₁⟩ ⟨W₂, hW₂⟩ heq
      have h1 : i ∈ W₁ := (Finset.mem_filter.mp hW₁).2.1
      have h2 : i ∈ W₂ := (Finset.mem_filter.mp hW₂).2.1
      refine Subtype.ext ?_
      dsimp only
      have hval : W₁.erase i = W₂.erase i := congrArg Subtype.val heq
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hval]
    · rintro ⟨S, hS⟩
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
      have hiS : i ∉ S := fun hi ↦ (Finset.mem_erase.mp (hsub hi)).1 rfl
      refine ⟨⟨insert i S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _,
        by rw [Finset.card_insert_of_notMem hiS, hcard]; omega⟩⟩, Subtype.ext ?_⟩
      exact Finset.erase_insert hiS
  have hcard := Fintype.card_of_bijective hfBij
  simp only [Fintype.card_coe] at hcard
  rw [hcard, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin]

private lemma exists_edge_idx_of_mem_edgePairs {x y : ℕ}
    {W : Finset (Fin 4)} {T : SimpleGraph W}
    {S : Finset (Fin (4 * y + Nat.choose 4 2 * x))}
    (hind : (colSubsetGraph S).induce W = T) (p : edgePairs T) :
    ∃ r : Fin x, gkColEquiv 4 x y (Sum.inl (p.1, r)) ∈ S := by
  have hadjS : (colSubsetGraph S).Adj p.1.1.1 p.1.1.2 := by
    have heq : ((colSubsetGraph S).induce W).Adj ⟨p.1.1.1, edgePairs_fst_mem p.2⟩
        ⟨p.1.1.2, edgePairs_snd_mem p.2⟩ =
        T.Adj ⟨p.1.1.1, edgePairs_fst_mem p.2⟩ ⟨p.1.1.2, edgePairs_snd_mem p.2⟩ :=
      congrFun (congrFun (congrArg SimpleGraph.Adj hind) _) _
    exact heq.mpr (edgePairs_adj p.2)
  rw [colSubsetGraph_adj] at hadjS
  rcases hadjS with ⟨_, r, hr⟩
  refine ⟨r, ?_⟩
  simpa [PairIdx.pair_of_lt p.1.2] using hr

private lemma edge_idx_unique_of_not_hasRecoveryCycle {x y : ℕ} {i : Fin 4}
    {W : Finset (Fin 4)} {S : Finset (Fin (4 * y + Nat.choose 4 2 * x))}
    (hnot : ¬ HasRecoveryCycle S i) (hcomp : reachComp S i = W)
    (p : PairIdx 4) (hp1 : p.1.1 ∈ W) (hp2 : p.1.2 ∈ W) {r₁ r₂ : Fin x}
    (hr₁ : gkColEquiv 4 x y (Sum.inl (p, r₁)) ∈ S)
    (hr₂ : gkColEquiv 4 x y (Sum.inl (p, r₂)) ∈ S) : r₁ = r₂ := by
  by_contra hne
  have hreach1 : (colSubsetGraph S).Reachable i p.1.1 := mem_reachComp.mp (hcomp ▸ hp1)
  have hreach2 : (colSubsetGraph S).Reachable i p.1.2 := mem_reachComp.mp (hcomp ▸ hp2)
  apply hnot
  rw [hasRecoveryCycle_iff]
  refine Or.inr (Or.inl ⟨p.1.1, p.1.2, hreach1, hreach2, ?_⟩)
  rw [hasDoubleEdge_iff]
  exact ⟨p.2.ne, r₁, r₂, hne, by simpa [PairIdx.pair_fst_snd] using hr₁,
    by simpa [PairIdx.pair_fst_snd] using hr₂⟩

private lemma subset_decomp_of_not_hasRecoveryCycle {x y : ℕ} {i : Fin 4}
    {W : Finset (Fin 4)} {T : SimpleGraph W}
    {S : Finset (Fin (4 * y + Nat.choose 4 2 * x))}
    (hSnot : ¬ HasRecoveryCycle S i) (hcomp : reachComp S i = W)
    (hind : (colSubsetGraph S).induce W = T) (f : edgePairs T → Fin x)
    (hf : ∀ p : edgePairs T, gkColEquiv 4 x y (Sum.inl (p.1, f p)) ∈ S) :
    let _ : DecidablePred (isOutside x y W) := Classical.decPred _
    S = S.filter (isOutside x y W) ∪
      (edgePairs T).attach.image (fun p ↦ gkColEquiv 4 x y (Sum.inl (p.1, f p))) := by
  classical
  intro _
  ext c
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · intro hc
    obtain ⟨a, ha⟩ := (gkColEquiv 4 x y).surjective c
    rcases a with ⟨p, r⟩ | ⟨w, r⟩
    · by_cases hp1 : p.1.1 ∈ W
      · have hreach1 : (colSubsetGraph S).Reachable i p.1.1 := mem_reachComp.mp (hcomp ▸ hp1)
        have hadjS : (colSubsetGraph S).Adj p.1.1 p.1.2 := (colSubsetGraph_adj S _ _).mpr
          ⟨p.2.ne, r, by simpa [PairIdx.pair_fst_snd, ha] using hc⟩
        have hp2 : p.1.2 ∈ W := hcomp ▸ mem_reachComp.mpr (hreach1.trans hadjS.reachable)
        have hpT : p ∈ edgePairs T := by
          rw [mem_edgePairs]
          refine ⟨hp1, hp2, ?_⟩
          have heq : ((colSubsetGraph S).induce W).Adj ⟨p.1.1, hp1⟩ ⟨p.1.2, hp2⟩ =
              T.Adj ⟨p.1.1, hp1⟩ ⟨p.1.2, hp2⟩ :=
            congrFun (congrFun (congrArg SimpleGraph.Adj hind) _) _
          exact heq.mp hadjS
        right
        refine ⟨⟨p, hpT⟩, Finset.mem_attach _ _, ?_⟩
        have hreq := edge_idx_unique_of_not_hasRecoveryCycle hSnot hcomp p hp1 hp2
          (ha.symm ▸ hc) (hf ⟨p, hpT⟩)
        rw [← hreq, ha]
      · have hp2 : p.1.2 ∉ W := by
          intro hp2'
          have hreach2 : (colSubsetGraph S).Reachable i p.1.2 := mem_reachComp.mp (hcomp ▸ hp2')
          have hadjS : (colSubsetGraph S).Adj p.1.2 p.1.1 := (colSubsetGraph_adj S _ _).mpr
            ⟨p.2.ne', r, by simpa [PairIdx.pair_comm p.2.ne', PairIdx.pair_fst_snd, ha] using hc⟩
          exact hp1 (hcomp ▸ mem_reachComp.mpr (hreach2.trans hadjS.reachable))
        left
        refine ⟨hc, ?_⟩
        simp only [isOutside, ← ha, Equiv.symm_apply_apply]
        exact ⟨hp1, hp2⟩
    · have hw : w ∉ W := by
        intro hw'
        have hreach : (colSubsetGraph S).Reachable i w := mem_reachComp.mp (hcomp ▸ hw')
        apply hSnot
        rw [hasRecoveryCycle_iff]
        exact Or.inl ⟨w, hreach, (hasVertexInSubset_iff S w).mpr ⟨r, ha.symm ▸ hc⟩⟩
      left
      refine ⟨hc, ?_⟩
      simp only [isOutside, ← ha, Equiv.symm_apply_apply]
      exact hw
  · rintro (⟨hc, _⟩ | ⟨p, _, rfl⟩)
    · exact hc
    · exact hf p

private lemma card_fiber_fixed_tree {x y : ℕ} (i : Fin 4) (s : ℕ)
    (W : {W : Finset (Fin 4) // i ∈ W}) (T : {T : SimpleGraph W.1 // T.IsTree})
    (hsW : W.1.card - 1 ≤ s) :
    Nat.card {S : {S : Finset (Fin (4 * y + Nat.choose 4 2 * x)) //
        S.card = s ∧ ¬ HasRecoveryCycle S i} //
        reachComp S.1 i = W.1 ∧ ((colSubsetGraph S.1).induce W.1) = T.1} =
      x ^ (W.1.card - 1) *
        ((4 - W.1.card).choose 2 * x + (4 - W.1.card) * y).choose (s - (W.1.card - 1)) := by
  classical
  let SubT := {S : {S : Finset (Fin (4 * y + Nat.choose 4 2 * x)) //
      S.card = s ∧ ¬ HasRecoveryCycle S i} //
      reachComp S.1 i = W.1 ∧ ((colSubsetGraph S.1).induce W.1) = T.1}
  let RSub := {R : Finset (Fin (4 * y + Nat.choose 4 2 * x)) //
      R ⊆ outsideFinset x y W.1 ∧ R.card = s - (W.1.card - 1)}
  let Target := (edgePairs T.1 → Fin x) × RSub
  let toFun : SubT → Target := fun ⟨⟨S, hScard, hSnot⟩, hcomp, hind⟩ ↦
    let f : edgePairs T.1 → Fin x :=
      fun p ↦ Classical.choose (exists_edge_idx_of_mem_edgePairs hind p)
    let R : Finset (Fin (4 * y + Nat.choose 4 2 * x)) :=
      let _ : DecidablePred (isOutside x y W.1) := Classical.decPred _
      S.filter (isOutside x y W.1)
    have hRsub : R ⊆ outsideFinset x y W.1 := fun c hc ↦ by
      rw [Finset.mem_filter] at hc; exact mem_outsideFinset.mpr hc.2
    have hpart := subset_decomp_of_not_hasRecoveryCycle hSnot hcomp hind f
      (fun p ↦ Classical.choose_spec (exists_edge_idx_of_mem_edgePairs hind p))
    have hdisj : Disjoint R ((edgePairs T.1).attach.image
        (fun p ↦ gkColEquiv 4 x y (Sum.inl (p.1, f p)))) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rw [Finset.mem_filter] at hc1
      rcases Finset.mem_image.mp hc2 with ⟨p, _, rfl⟩
      simp only [isOutside, Equiv.symm_apply_apply] at hc1
      exact hc1.2.1 (edgePairs_fst_mem p.2)
    have hinj : Function.Injective (fun p : edgePairs T.1 ↦
        gkColEquiv 4 x y (Sum.inl (p.1, f p))) := fun p₁ p₂ heq ↦
      Subtype.ext (Prod.mk.inj (Sum.inl.inj ((gkColEquiv 4 x y).injective heq))).1
    have hcard_eq : S.card = R.card + (edgePairs T.1).card := by
      conv_lhs => rw [hpart]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
        Finset.card_attach]
    have hRcard : R.card = s - (W.1.card - 1) := by
      have hed := card_edgePairs_of_isTree T.2; omega
    (f, ⟨R, hRsub, hRcard⟩)
  let buildS : Target → Finset (Fin (4 * y + Nat.choose 4 2 * x)) := fun (f, ⟨R, _, _⟩) ↦
    R ∪ (edgePairs T.1).attach.image (fun p ↦ gkColEquiv 4 x y (Sum.inl (p.1, f p)))
  have hbuild_props : ∀ (f : edgePairs T.1 → Fin x) (R : RSub),
      let S := buildS (f, R)
      S.card = s ∧ reachComp S i = W.1 ∧ ((colSubsetGraph S).induce W.1) = T.1 ∧
      ¬ HasRecoveryCycle S i := by
    intro f ⟨R, hRsub, hRcard⟩ S
    have hdisj : Disjoint R ((edgePairs T.1).attach.image
        (fun p ↦ gkColEquiv 4 x y (Sum.inl (p.1, f p)))) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      have hc1' := mem_outsideFinset.mp (hRsub hc1)
      rcases Finset.mem_image.mp hc2 with ⟨p, _, rfl⟩
      simp only [isOutside, Equiv.symm_apply_apply] at hc1'
      exact hc1'.1 (edgePairs_fst_mem p.2)
    have hinj : Function.Injective (fun p : edgePairs T.1 ↦
        gkColEquiv 4 x y (Sum.inl (p.1, f p))) := fun p₁ p₂ heq ↦
      Subtype.ext (Prod.mk.inj (Sum.inl.inj ((gkColEquiv 4 x y).injective heq))).1
    have hScard : S.card = s := by
      dsimp only [S, buildS]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
        Finset.card_attach, card_edgePairs_of_isTree T.2, hRcard]
      omega
    have hstep_W : ∀ {u v : Fin 4}, u ∈ W.1 → (colSubsetGraph S).Adj u v → v ∈ W.1 := by
      intro u v hu hadj
      rw [colSubsetGraph_adj] at hadj
      rcases hadj with ⟨huv, r, hr⟩
      dsimp only [S, buildS] at hr
      rw [Finset.mem_union] at hr
      rcases hr with hrR | hrE
      · exfalso
        have hOut := mem_outsideFinset.mp (hRsub hrR)
        simp only [isOutside, Equiv.symm_apply_apply] at hOut
        rcases PairIdx.fst_mem_pair huv with h | h
        · exact hOut.1 (h.symm ▸ hu)
        · exact hOut.2 (h.symm ▸ hu)
      · rcases Finset.mem_image.mp hrE with ⟨p, _, hp_eq⟩
        have hp_eq' := (Prod.mk.inj (Sum.inl.inj ((gkColEquiv 4 x y).injective hp_eq))).1
        rcases (PairIdx.pair_eq_iff huv p.1).mp hp_eq'.symm with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 ▸ edgePairs_snd_mem p.2
        · exact h1 ▸ edgePairs_fst_mem p.2
    have hcomp : reachComp S i = W.1 := by
      ext w
      rw [mem_reachComp]
      constructor
      · rintro ⟨q⟩
        have hwalk : ∀ {a b : Fin 4} (q : (colSubsetGraph S).Walk a b), a ∈ W.1 → b ∈ W.1 := by
          intro a b q ha
          induction q with
          | nil => exact ha
          | cons hadj _ ih => exact ih (hstep_W ha hadj)
        exact hwalk q W.2
      · intro hw
        obtain ⟨q⟩ := T.2.connected ⟨i, W.2⟩ ⟨w, hw⟩
        have hwalk : ∀ {a b : W.1} (q : T.1.Walk a b), (colSubsetGraph S).Walk a.1 b.1 := by
          intro a b q
          induction q with
          | nil => exact .nil
          | @cons a c b hac _ ih =>
            have hne : a.1 ≠ c.1 := Subtype.val_injective.ne hac.ne
            let p := PairIdx.pair a.1 c.1 hne
            have hpT : p ∈ edgePairs T.1 := by
              rw [mem_edgePairs]
              rcases (PairIdx.pair_eq_iff hne p).mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · refine ⟨h1.symm ▸ a.2, h2.symm ▸ c.2, ?_⟩
                convert hac using 1 <;> ext <;> simp [h1, h2]
              · refine ⟨h1.symm ▸ c.2, h2.symm ▸ a.2, ?_⟩
                convert hac.symm using 1 <;> ext <;> simp [h1, h2]
            have hadjS : (colSubsetGraph S).Adj a.1 c.1 := (colSubsetGraph_adj S _ _).mpr
              ⟨hne, f ⟨p, hpT⟩, Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨⟨p, hpT⟩, Finset.mem_attach _ _, rfl⟩)⟩
            exact .cons hadjS ih
        exact ⟨hwalk q⟩
    have hind : (colSubsetGraph S).induce W.1 = T.1 := by
      ext u v
      simp only [SimpleGraph.induce_adj]
      constructor
      · intro hadj
        rw [colSubsetGraph_adj] at hadj
        rcases hadj with ⟨huv, r, hr⟩
        dsimp only [S, buildS] at hr
        rw [Finset.mem_union] at hr
        rcases hr with hrR | hrE
        · exfalso
          have hOut := mem_outsideFinset.mp (hRsub hrR)
          simp only [isOutside, Equiv.symm_apply_apply] at hOut
          rcases PairIdx.fst_mem_pair huv with h | h
          · exact hOut.1 (h.symm ▸ u.2)
          · exact hOut.2 (h.symm ▸ u.2)
        · rcases Finset.mem_image.mp hrE with ⟨p, _, hp_eq⟩
          have hp_eq' := (Prod.mk.inj (Sum.inl.inj ((gkColEquiv 4 x y).injective hp_eq))).1
          rcases (PairIdx.pair_eq_iff huv p.1).mp hp_eq'.symm with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · convert edgePairs_adj p.2 using 1 <;> ext <;> simp [ha, hb]
          · convert (edgePairs_adj p.2).symm using 1 <;> ext <;> simp [ha, hb]
      · intro hadj
        have hne : u.1 ≠ v.1 := Subtype.val_injective.ne hadj.ne
        let p := PairIdx.pair u.1 v.1 hne
        have hpT : p ∈ edgePairs T.1 := by
          rw [mem_edgePairs]
          rcases (PairIdx.pair_eq_iff hne p).mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨h1.symm ▸ u.2, h2.symm ▸ v.2, ?_⟩
            convert hadj using 1 <;> ext <;> simp [h1, h2]
          · refine ⟨h1.symm ▸ v.2, h2.symm ▸ u.2, ?_⟩
            convert hadj.symm using 1 <;> ext <;> simp [h1, h2]
        exact (colSubsetGraph_adj S _ _).mpr ⟨hne, f ⟨p, hpT⟩, Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨p, hpT⟩, Finset.mem_attach _ _, rfl⟩)⟩
    have hnot : ¬ HasRecoveryCycle S i := by
      intro hrec
      rw [hasRecoveryCycle_iff] at hrec
      rcases hrec with ⟨w, hw, hv⟩ | ⟨u, v, hu, _, hdbl⟩ | ⟨u, c, hu, hc⟩
      · rw [hasVertexInSubset_iff] at hv
        rcases hv with ⟨r, hr⟩
        have hwW : w ∈ W.1 := hcomp ▸ mem_reachComp.mpr hw
        dsimp only [S, buildS] at hr
        rw [Finset.mem_union] at hr
        rcases hr with hrR | hrE
        · have hOut := mem_outsideFinset.mp (hRsub hrR)
          simp only [isOutside, Equiv.symm_apply_apply] at hOut
          exact hOut hwW
        · rcases Finset.mem_image.mp hrE with ⟨_, _, heq⟩
          exact Sum.inl_ne_inr ((gkColEquiv 4 x y).injective heq)
      · rw [hasDoubleEdge_iff] at hdbl
        rcases hdbl with ⟨huv, r₁, r₂, hne, hr₁, hr₂⟩
        have huW : u ∈ W.1 := hcomp ▸ mem_reachComp.mpr hu
        have extract : ∀ r, gkColEquiv 4 x y (Sum.inl (PairIdx.pair u v huv, r)) ∈ S →
            ∃ p : edgePairs T.1, p.1 = PairIdx.pair u v huv ∧ r = f p := by
          intro r hr
          dsimp only [S, buildS] at hr
          rw [Finset.mem_union] at hr
          rcases hr with hrR | hrE
          · exfalso
            have hOut := mem_outsideFinset.mp (hRsub hrR)
            simp only [isOutside, Equiv.symm_apply_apply] at hOut
            rcases PairIdx.fst_mem_pair huv with h | h
            · exact hOut.1 (h.symm ▸ huW)
            · exact hOut.2 (h.symm ▸ huW)
          · rcases Finset.mem_image.mp hrE with ⟨p, _, heq⟩
            have hpr := Prod.mk.inj (Sum.inl.inj ((gkColEquiv 4 x y).injective heq))
            exact ⟨p, hpr.1, hpr.2.symm⟩
        obtain ⟨p₁, hp₁, rfl⟩ := extract r₁ hr₁
        obtain ⟨p₂, hp₂, rfl⟩ := extract r₂ hr₂
        exact hne (congrArg f (Subtype.ext (hp₁.trans hp₂.symm)))
      · have huW : u ∈ W.1 := hcomp ▸ mem_reachComp.mpr hu
        have hc_supp : ∀ z ∈ c.support, z ∈ (W.1 : Set (Fin 4)) := fun z hz ↦
          Finset.mem_coe.mpr (hcomp ▸ mem_reachComp.mpr (hu.trans ⟨c.takeUntil z hz⟩))
        have hc_ind := walkInduce_isCycle (W.1 : Set (Fin 4)) hc hc_supp huW
        have hAcyc : ((colSubsetGraph S).induce (W.1 : Set (Fin 4))).IsAcyclic := by
          rw [hind]; exact T.2.isAcyclic
        exact hAcyc _ hc_ind
    exact ⟨hScard, hcomp, hind, hnot⟩
  let invFun : Target → SubT := fun (f, R) ↦
    let props := hbuild_props f R
    ⟨⟨buildS (f, R), props.1, props.2.2.2⟩, props.2.1, props.2.2.1⟩
  let e : SubT ≃ Target :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨⟨S, _, hSnot⟩, hcomp, hind⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext
        dsimp only [invFun, buildS, toFun]
        exact (subset_decomp_of_not_hasRecoveryCycle hSnot hcomp hind _
          (fun p ↦ Classical.choose_spec (exists_edge_idx_of_mem_edgePairs hind p))).symm
      right_inv := fun ⟨f, ⟨R, hRsub, hRcard⟩⟩ ↦ by
        dsimp only [toFun, invFun]
        apply Prod.ext
        · funext p
          have props := hbuild_props f ⟨R, hRsub, hRcard⟩
          have hf_spec :=
            Classical.choose_spec (exists_edge_idx_of_mem_edgePairs props.2.2.1 p)
          have hf_mem :
              gkColEquiv 4 x y (Sum.inl (p.1, f p)) ∈ buildS (f, ⟨R, hRsub, hRcard⟩) :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩)
          exact edge_idx_unique_of_not_hasRecoveryCycle props.2.2.2 props.2.1 p.1
            (edgePairs_fst_mem p.2) (edgePairs_snd_mem p.2) hf_spec hf_mem
        · apply Subtype.ext
          ext c
          rw [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hc1 | hc2, hcOut⟩
            · exact hc1
            · exfalso
              rcases Finset.mem_image.mp hc2 with ⟨q, _, rfl⟩
              simp only [isOutside, Equiv.symm_apply_apply] at hcOut
              exact hcOut.1 (edgePairs_fst_mem q.2)
          · intro hcR
            exact ⟨Or.inl hcR, mem_outsideFinset.mp (hRsub hcR)⟩ }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := edgePairs T.1),
    Fintype.card_coe, card_edgePairs_of_isTree T.2, Nat.card_eq_fintype_card (α := Fin x),
    Fintype.card_fin]
  congr 1
  let eR : RSub ≃ ((outsideFinset x y W.1).powersetCard (s - (W.1.card - 1))) :=
    { toFun := fun ⟨R, h1, h2⟩ ↦ ⟨R, Finset.mem_powersetCard.mpr ⟨h1, h2⟩⟩
      invFun := fun ⟨R, h⟩ ↦ ⟨R, (Finset.mem_powersetCard.mp h).1, (Finset.mem_powersetCard.mp h).2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr eR, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    card_outsideFinset]

private lemma card_fiber_comp {x y : ℕ} (i : Fin 4) (s : ℕ)
    (W : {W : Finset (Fin 4) // i ∈ W}) :
    Nat.card {S : {S : Finset (Fin (4 * y + Nat.choose 4 2 * x)) //
        S.card = s ∧ ¬ HasRecoveryCycle S i} // reachComp S.1 i = W.1} =
      if W.1.card - 1 ≤ s then
        W.1.card ^ (W.1.card - 2) * x ^ (W.1.card - 1) *
          ((4 - W.1.card).choose 2 * x + (4 - W.1.card) * y).choose (s - (W.1.card - 1))
      else 0 := by
  classical
  let SubW := {S : {S : Finset (Fin (4 * y + Nat.choose 4 2 * x)) //
      S.card = s ∧ ¬ HasRecoveryCycle S i} // reachComp S.1 i = W.1}
  have hTree_of : ∀ S : SubW, ((colSubsetGraph S.1.1).induce W.1).IsTree := by
    rintro ⟨⟨S, _, hSnot⟩, hcomp⟩
    let Γ := colSubsetGraph S
    let H := Γ.induce (W.1 : Set (Fin 4))
    have _ : Nonempty (W.1 : Set (Fin 4)) := ⟨⟨i, W.2⟩⟩
    have hH_conn : H.Connected := by
      refine ⟨fun u v ↦ ?_⟩
      have hu : Γ.Reachable i u.1 :=
        mem_reachComp.mp (by rw [hcomp]; exact Finset.mem_coe.mp u.2)
      have hv : Γ.Reachable i v.1 :=
        mem_reachComp.mp (by rw [hcomp]; exact Finset.mem_coe.mp v.2)
      obtain ⟨pu⟩ := hu; obtain ⟨pv⟩ := hv
      have hp_supp : ∀ z ∈ (pu.reverse.append pv).support, z ∈ (W.1 : Set (Fin 4)) := fun z hz ↦ by
        refine Finset.mem_coe.mpr (hcomp ▸ mem_reachComp.mpr ?_)
        rw [SimpleGraph.Walk.mem_support_append_iff] at hz
        rcases hz with h1 | h2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
          exact ⟨pu.takeUntil z h1⟩
        · exact ⟨pv.takeUntil z h2⟩
      exact ⟨walkInduce (W.1 : Set (Fin 4)) (pu.reverse.append pv) hp_supp u.2 v.2⟩
    have hH_acyc : H.IsAcyclic := by
      intro u c hc
      apply hSnot
      have hu : Γ.Reachable i u.1 :=
        mem_reachComp.mp (by rw [hcomp]; exact Finset.mem_coe.mp u.2)
      rw [hasRecoveryCycle_iff]
      refine Or.inr (Or.inr ⟨u.1,
        c.map (SimpleGraph.Embedding.induce (G := Γ) (W.1 : Set (Fin 4))).toHom, hu, ?_⟩)
      exact hc.map (SimpleGraph.Embedding.induce (G := Γ) (W.1 : Set (Fin 4))).injective
    exact ⟨hH_conn, hH_acyc⟩
  by_cases hsW : W.1.card - 1 ≤ s
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hsW).elim)]
    let treeOf : SubW → {T : SimpleGraph W.1 // T.IsTree} := fun S ↦
      ⟨(colSubsetGraph S.1.1).induce W.1, hTree_of S⟩
    let _ : Fintype {T : SimpleGraph W.1 // T.IsTree} := Fintype.ofFinite _
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv treeOf), Nat.card_sigma]
    have hfib : ∀ T : {T : SimpleGraph W.1 // T.IsTree},
        Nat.card {S : SubW // treeOf S = T} =
          x ^ (W.1.card - 1) *
            ((4 - W.1.card).choose 2 * x + (4 - W.1.card) * y).choose (s - (W.1.card - 1)) := by
      intro T
      let eFib : {S : SubW // treeOf S = T} ≃
          {S : {S : Finset (Fin (4 * y + Nat.choose 4 2 * x)) //
            S.card = s ∧ ¬ HasRecoveryCycle S i} //
            reachComp S.1 i = W.1 ∧ ((colSubsetGraph S.1).induce W.1) = T.1} :=
        { toFun := fun ⟨⟨S, hcomp⟩, hT⟩ ↦ ⟨S, hcomp, congrArg Subtype.val hT⟩
          invFun := fun ⟨S, hcomp, hT⟩ ↦ ⟨⟨S, hcomp⟩, Subtype.ext hT⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      rw [Nat.card_congr eFib, card_fiber_fixed_tree i s W T hsW]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    have _ : Nonempty W.1 := ⟨⟨i, W.2⟩⟩
    rw [SimpleGraph.natCard_isTree W.1, Nat.card_eq_fintype_card, Fintype.card_coe]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hsW h).elim)]
    have hempty : IsEmpty SubW := by
      refine ⟨fun ⟨⟨S, hScard, _⟩, hcomp⟩ ↦ ?_⟩
      let T : SimpleGraph W.1 := (colSubsetGraph S).induce W.1
      have hT : T.IsTree := hTree_of ⟨⟨S, hScard, ‹_›⟩, hcomp⟩
      have hadj_ex : ∀ p : edgePairs T, ∃ r : Fin x, gkColEquiv 4 x y (Sum.inl (p.1, r)) ∈ S :=
        fun p ↦ exists_edge_idx_of_mem_edgePairs rfl p
      let g : edgePairs T → S := fun p ↦
        ⟨gkColEquiv 4 x y (Sum.inl (p.1, Classical.choose (hadj_ex p))),
          Classical.choose_spec (hadj_ex p)⟩
      have hg_inj : Function.Injective g := fun p₁ p₂ heq ↦
        Subtype.ext (Prod.mk.inj (Sum.inl.inj ((gkColEquiv 4 x y).injective
          (congrArg Subtype.val heq)))).1
      have hle : (edgePairs T).card ≤ S.card := by
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg_inj
      rw [card_edgePairs_of_isTree hT, hScard] at hle
      exact hsW hle
    exact Nat.card_of_isEmpty

/-- Exact formula for the number `β_i^s(G_4(x, y))` of non-recovering `s`-column subsets (`s ≥ 1`)
for any recovery-complete `G_4(x, y)` matrix with `β ≠ 0`. -/
theorem betaCount_g4Rep {F : Type*} [Field F] {x y : ℕ} {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 4 × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (i : Fin 4) {s : ℕ} (hs : 1 ≤ s) :
    betaCount (gkRepMatrix β exps y) i s =
      (3 * x + 3 * y).choose s + 3 * x * (x + 2 * y).choose (s - 1) +
        (if 2 ≤ s then 9 * x ^ 2 * y.choose (s - 2) else 0) +
        (if s = 3 then 16 * x ^ 3 else 0) := by
  classical
  let Sub := {S : Finset (Fin (4 * y + Nat.choose 4 2 * x)) // S.card = s ∧ ¬ HasRecoveryCycle S i}
  have hbeta_eq : betaCount (gkRepMatrix β exps y) i s = Nat.card Sub := by
    rw [betaCount_def]
    exact Nat.card_congr
      { toFun := fun ⟨S, h1, h2⟩ ↦
          ⟨S, h1, fun hrec ↦ h2 ((mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc S i).mpr hrec)⟩
        invFun := fun ⟨S, h1, h2⟩ ↦
          ⟨S, h1, fun hrec ↦ h2 ((mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc S i).mp hrec)⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let compOf : Sub → {W : Finset (Fin 4) // i ∈ W} := fun S ↦
    ⟨reachComp S.1 i, self_mem_reachComp S.1 i⟩
  rw [hbeta_eq, ← Nat.card_congr (Equiv.sigmaFiberEquiv compOf), Nat.card_sigma]
  have hfib : ∀ W : {W : Finset (Fin 4) // i ∈ W},
      Nat.card {S : Sub // compOf S = W} =
        if W.1.card - 1 ≤ s then
          W.1.card ^ (W.1.card - 2) * x ^ (W.1.card - 1) *
            ((4 - W.1.card).choose 2 * x + (4 - W.1.card) * y).choose (s - (W.1.card - 1))
        else 0 := by
    intro W
    let eW : {S : Sub // compOf S = W} ≃ {S : Sub // reachComp S.1 i = W.1} :=
      { toFun := fun ⟨S, h⟩ ↦ ⟨S, congrArg Subtype.val h⟩
        invFun := fun ⟨S, h⟩ ↦ ⟨S, Subtype.ext h⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr eW, card_fiber_comp i s W]
  simp_rw [hfib]
  let term : ℕ → ℕ := fun m ↦
    if m - 1 ≤ s then
      m ^ (m - 2) * x ^ (m - 1) * ((4 - m).choose 2 * x + (4 - m) * y).choose (s - (m - 1))
    else 0
  have hsum_univ :
      (∑ W : {W : Finset (Fin 4) // i ∈ W}, term W.1.card) =
        ∑ m ∈ Finset.Icc 1 4,
          (Finset.univ.filter fun W : Finset (Fin 4) ↦ i ∈ W ∧ W.card = m).card * term m := by
    let eSub : {W : Finset (Fin 4) // i ∈ W} ≃
        ↥(Finset.univ.filter fun W : Finset (Fin 4) ↦ i ∈ W) :=
      { toFun := fun W ↦ ⟨W.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, W.2⟩⟩
        invFun := fun W ↦ ⟨W.1, (Finset.mem_filter.mp W.2).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv eSub (fun W ↦ term W.1.card) (fun W ↦ term W.1.card) (fun _ ↦ rfl),
      Finset.sum_coe_sort (Finset.univ.filter fun W : Finset (Fin 4) ↦ i ∈ W)
        (fun W ↦ term W.card)]
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun W : Finset (Fin 4) ↦ i ∈ W)
      (t := Finset.Icc 1 4) (g := Finset.card) (f := fun W ↦ term W.card) (fun W hW ↦ by
        rw [Finset.mem_Icc]
        exact ⟨Finset.card_pos.mpr ⟨i, (Finset.mem_filter.mp hW).2⟩,
          (Finset.card_le_univ W).trans_eq (Fintype.card_fin 4)⟩)
    rw [← hpart]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcongr : ∑ W ∈ (Finset.univ.filter fun W : Finset (Fin 4) ↦ i ∈ W).filter
          (fun W ↦ W.card = m), term W.card =
        ∑ _W ∈ Finset.univ.filter (fun W : Finset (Fin 4) ↦ i ∈ W ∧ W.card = m), term m := by
      rw [Finset.filter_filter]
      refine Finset.sum_congr rfl fun W hW ↦ ?_
      rw [(Finset.mem_filter.mp hW).2.2]
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  change (∑ W : {W : Finset (Fin 4) // i ∈ W}, term W.1.card) = _
  rw [hsum_univ, show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton,
    card_subsets_mem_card i (by decide : 1 ≤ 1), card_subsets_mem_card i (by decide : 1 ≤ 2),
    card_subsets_mem_card i (by decide : 1 ≤ 3), card_subsets_mem_card i (by decide : 1 ≤ 4)]
  rw [show (4 - 1 : ℕ).choose (1 - 1) = 1 by decide,
    show (4 - 1 : ℕ).choose (2 - 1) = 3 by decide,
    show (4 - 1 : ℕ).choose (3 - 1) = 3 by decide,
    show (4 - 1 : ℕ).choose (4 - 1) = 1 by decide]
  have ht1 : term 1 = (3 * x + 3 * y).choose s := by
    simp [term, mul_comm 3 x]
  have ht2 : term 2 = x * (x + 2 * y).choose (s - 1) := by
    simp [term, hs]
  have ht3 : term 3 = if 2 ≤ s then 3 * x ^ 2 * y.choose (s - 2) else 0 := by
    dsimp only [term]
    norm_num [Nat.choose]
  have ht4 : term 4 = if s = 3 then 16 * x ^ 3 else 0 := by
    dsimp only [term]
    norm_num [Nat.choose]
    by_cases h3 : 3 ≤ s
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h h3).elim)]
      by_cases hs3 : s = 3
      · subst hs3; norm_num
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hs3 h).elim),
          Nat.choose_eq_zero_of_lt (by omega : 0 < s - 3)]
        simp
    · have hs3 : s ≠ 3 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim), ite_eq_right_iff.mpr (fun h ↦ (hs3 h).elim)]
  have h9 : (if 2 ≤ s then 3 * x ^ 2 * y.choose (s - 2) else 0) * 3 =
      if 2 ≤ s then 9 * x ^ 2 * y.choose (s - 2) else 0 := by
    split_ifs <;> ring
  rw [ht1, ht2, ht3, ht4]
  linarith [h9]

/-! ### Lemma 6: Recovering subset counts for `G_4(x, y)` -/

private lemma col_count_g4 (x y : ℕ) : 4 * y + Nat.choose 4 2 * x = 6 * x + 4 * y := by
  rw [show Nat.choose 4 2 = 6 by decide]; ring

private lemma alphaCount_add_betaCount_g4 {F : Type*} [Field F] (x y : ℕ) (β : F)
    (exps : PairIdx 4 × Fin x → ℕ) (i : Fin 4) (s : ℕ) :
    alphaCount (gkRepMatrix β exps y) i s + betaCount (gkRepMatrix β exps y) i s =
      (6 * x + 4 * y).choose s := by
  rw [alphaCount_add_betaCount, col_count_g4]

private lemma two_mul_choose_two_int (n : ℕ) :
    (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  rw [Nat.choose_two_right]
  cases n with
  | zero => simp
  | succ m =>
    have h : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    obtain ⟨q, hq⟩ := h
    rw [Nat.succ_sub_one, hq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    push_cast
    linarith [show (m + 1 : ℤ) * m = 2 * q from by exact_mod_cast hq]

private lemma six_mul_choose_three_int (n : ℕ) :
    (6 : ℤ) * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  have hd := Nat.descFactorial_eq_factorial_mul_choose n 3
  have hp := Nat.descFactorial_eq_prod_range n 3
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at hp
  rw [show Nat.factorial 3 = 6 by decide] at hd
  rcases n with _ | _ | _ | m
  · decide
  · decide
  · decide
  · rw [hp] at hd
    have h1 : (m + 1 + 1 + 1 - 0 : ℕ) = m + 3 := by omega
    have h2 : (m + 1 + 1 + 1 - 1 : ℕ) = m + 2 := by omega
    have h3 : (m + 1 + 1 + 1 - 2 : ℕ) = m + 1 := by omega
    rw [h1, h2, h3] at hd
    have hdZ : ((m + 3 : ℕ) : ℤ) * (m + 2 : ℤ) * (m + 1 : ℤ) =
        6 * ((Nat.choose (m + 1 + 1 + 1) 3 : ℕ) : ℤ) := by exact_mod_cast hd
    push_cast at hdZ ⊢
    linarith

/-- Lemma 6 `(i)`: `α_i^1(G_4(x, y)) = y`. -/
theorem alphaCount_g4Rep_one {F : Type*} [Field F] {x y : ℕ} {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 4 × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y)) (i : Fin 4) :
    alphaCount (gkRepMatrix β exps y) i 1 = y := by
  have hadd := alphaCount_add_betaCount_g4 x y β exps i 1
  rw [Nat.choose_one_right, betaCount_g4Rep hβ hrc i (by decide : 1 ≤ 1)] at hadd
  simp only [Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right, mul_one,
    show ¬ (2 ≤ 1) by decide, ↓reduceIte, show (1 : ℕ) ≠ 3 by decide, add_zero] at hadd
  omega

/-- Lemma 6 `(ii)`: exact formula for `α_i^2(G_4(x, y))`. -/
theorem alphaCount_g4Rep_two {F : Type*} [Field F] {x y : ℕ} {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 4 × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y)) (i : Fin 4) :
    alphaCount (gkRepMatrix β exps y) i 2 =
      3 * (x.choose 2 + x * y) + y.choose 2 + y * (6 * x + 3 * y) := by
  have hadd := alphaCount_add_betaCount_g4 x y β exps i 2
  rw [betaCount_g4Rep hβ hrc i (by decide : 1 ≤ 2)] at hadd
  simp only [show (2 : ℕ) - 1 = 1 by decide, Nat.choose_one_right,
    show (2 : ℕ) ≤ 2 by decide, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right, mul_one,
    show (2 : ℕ) ≠ 3 by decide, add_zero] at hadd
  have hZ : (2 : ℤ) * (alphaCount (gkRepMatrix β exps y) i 2 : ℤ) =
      (2 : ℤ) * ((3 * (x.choose 2 + x * y) + y.choose 2 + y * (6 * x + 3 * y) : ℕ) : ℤ) := by
    zify at hadd
    have h1 : (2 : ℤ) * (alphaCount (gkRepMatrix β exps y) i 2 : ℤ) =
        (2 : ℤ) * ((6 * x + 4 * y).choose 2 : ℤ) - (2 : ℤ) * ((3 * x + 3 * y).choose 2 : ℤ) -
          6 * (x : ℤ) * ((x : ℤ) + 2 * (y : ℤ)) - 18 * (x : ℤ) ^ 2 := by linarith
    rw [h1, two_mul_choose_two_int (6 * x + 4 * y), two_mul_choose_two_int (3 * x + 3 * y)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [show (2 : ℤ) * (3 * ((x.choose 2 : ℤ) + (x : ℤ) * (y : ℤ)) + (y.choose 2 : ℤ) +
          (y : ℤ) * (6 * (x : ℤ) + 3 * (y : ℤ))) =
        3 * (2 * (x.choose 2 : ℤ)) + 6 * (x : ℤ) * (y : ℤ) + 2 * (y.choose 2 : ℤ) +
          2 * (y : ℤ) * (6 * (x : ℤ) + 3 * (y : ℤ)) by ring,
      two_mul_choose_two_int x, two_mul_choose_two_int y]
    ring
  omega

private lemma lemma6_iii_sub1_le (x y : ℕ) :
    (x + 2 * y).choose 3 + 2 * x * y.choose 2 ≤ (3 * x + 2 * y).choose 3 := by
  zify
  suffices h : 0 ≤ (6 : ℤ) * (((3 * x + 2 * y).choose 3 : ℤ) -
      (((x + 2 * y).choose 3 : ℤ) + 2 * (x : ℤ) * (y.choose 2 : ℤ))) by linarith
  have hid : (6 : ℤ) * (((3 * x + 2 * y).choose 3 : ℤ) -
      (((x + 2 * y).choose 3 : ℤ) + 2 * (x : ℤ) * (y.choose 2 : ℤ))) =
      2 * (x : ℤ) * (13 * (x : ℤ) ^ 2 + 24 * (x : ℤ) * (y : ℤ) - 12 * (x : ℤ) +
        9 * (y : ℤ) ^ 2 - 9 * (y : ℤ) + 2) := by
    rw [mul_sub, mul_add,
      show (6 : ℤ) * (2 * (x : ℤ) * (y.choose 2 : ℤ)) =
        6 * (x : ℤ) * (2 * (y.choose 2 : ℤ)) by ring,
      six_mul_choose_three_int, six_mul_choose_three_int, two_mul_choose_two_int]
    push_cast; ring
  rw [hid]
  rcases x with _ | x'
  · simp
  · have hx' : (0 : ℤ) ≤ x' := Int.natCast_nonneg _
    have hy : (0 : ℤ) ≤ y := Int.natCast_nonneg _
    have hpos : 2 * ((x' + 1 : ℤ)) * (13 * (x' + 1 : ℤ) ^ 2 + 24 * (x' + 1 : ℤ) * (y : ℤ) -
        12 * (x' + 1 : ℤ) + 9 * (y : ℤ) ^ 2 - 9 * (y : ℤ) + 2) =
        2 * ((x' : ℤ) + 1) * (13 * (x' : ℤ) ^ 2 + 14 * (x' : ℤ) + 24 * (x' : ℤ) * (y : ℤ) +
          9 * (y : ℤ) ^ 2 + 15 * (y : ℤ) + 3) := by ring
    push_cast
    rw [hpos]
    positivity

private lemma lemma6_iii_sub2_le (x y : ℕ) :
    x.choose 3 + x.choose 2 * y + x * y.choose 2 ≤
      (3 * x + 2 * y).choose 3 - (x + 2 * y).choose 3 - 2 * x * y.choose 2 := by
  have h1 := lemma6_iii_sub1_le x y
  suffices h : x.choose 3 + x.choose 2 * y + x * y.choose 2 +
      ((x + 2 * y).choose 3 + 2 * x * y.choose 2) ≤ (3 * x + 2 * y).choose 3 by omega
  zify
  suffices h0 : 0 ≤ (6 : ℤ) * (((3 * x + 2 * y).choose 3 : ℤ) -
      (((x.choose 3 : ℤ) + (x.choose 2 : ℤ) * y + x * (y.choose 2 : ℤ)) +
        (((x + 2 * y).choose 3 : ℤ) + 2 * (x : ℤ) * (y.choose 2 : ℤ)))) by linarith
  have hid : (6 : ℤ) * (((3 * x + 2 * y).choose 3 : ℤ) -
      (((x.choose 3 : ℤ) + (x.choose 2 : ℤ) * y + x * (y.choose 2 : ℤ)) +
        (((x + 2 * y).choose 3 : ℤ) + 2 * (x : ℤ) * (y.choose 2 : ℤ)))) =
      (x : ℤ) * (25 * (x : ℤ) ^ 2 + 45 * (x : ℤ) * y - 21 * (x : ℤ) +
        15 * (y : ℤ) ^ 2 - 12 * (y : ℤ) + 2) := by
    rw [mul_sub, mul_add, mul_add, mul_add, mul_add,
      show (6 : ℤ) * ((x.choose 2 : ℤ) * y) = 3 * (y : ℤ) * (2 * (x.choose 2 : ℤ)) by ring,
      show (6 : ℤ) * ((x : ℤ) * (y.choose 2 : ℤ)) = 3 * (x : ℤ) * (2 * (y.choose 2 : ℤ)) by ring,
      show (6 : ℤ) * (2 * (x : ℤ) * (y.choose 2 : ℤ)) =
        6 * (x : ℤ) * (2 * (y.choose 2 : ℤ)) by ring,
      six_mul_choose_three_int, six_mul_choose_three_int, six_mul_choose_three_int,
      two_mul_choose_two_int, two_mul_choose_two_int]
    push_cast; ring
  rw [hid]
  rcases x with _ | x'
  · simp
  · have hx' : (0 : ℤ) ≤ x' := Int.natCast_nonneg _
    have hy : (0 : ℤ) ≤ y := Int.natCast_nonneg _
    have hpos : ((x' + 1 : ℤ)) * (25 * (x' + 1 : ℤ) ^ 2 + 45 * (x' + 1 : ℤ) * y -
        21 * (x' + 1 : ℤ) + 15 * (y : ℤ) ^ 2 - 12 * (y : ℤ) + 2) =
        ((x' : ℤ) + 1) * (25 * (x' : ℤ) ^ 2 + 29 * (x' : ℤ) + 45 * (x' : ℤ) * (y : ℤ) +
          15 * (y : ℤ) ^ 2 + 33 * (y : ℤ) + 6) := by ring
    push_cast
    rw [hpos]
    positivity

/-- Lemma 6 `(iii)`: exact formula for `α_i^3(G_4(x, y))`. -/
theorem alphaCount_g4Rep_three {F : Type*} [Field F] {x y : ℕ} {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 4 × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y)) (i : Fin 4) :
    alphaCount (gkRepMatrix β exps y) i 3 =
      3 * ((3 * x + 2 * y).choose 3 - (x + 2 * y).choose 3 - 2 * x * y.choose 2) -
        3 * (x.choose 3 + x.choose 2 * y + x * y.choose 2) +
        3 * x * (x * y + x.choose 2) + y * (6 * x + 3 * y).choose 2 +
        y.choose 2 * (6 * x + 3 * y) + y.choose 3 := by
  have hadd := alphaCount_add_betaCount_g4 x y β exps i 3
  rw [betaCount_g4Rep hβ hrc i (by decide : 1 ≤ 3)] at hadd
  simp only [show (3 : ℕ) - 1 = 2 by decide, show (2 : ℕ) ≤ 3 by decide, ↓reduceIte,
    show (3 : ℕ) - 2 = 1 by decide, Nat.choose_one_right] at hadd
  have h1 := lemma6_iii_sub1_le x y
  have h2 := lemma6_iii_sub2_le x y
  have h1a : (x + 2 * y).choose 3 ≤ (3 * x + 2 * y).choose 3 := le_trans (Nat.le_add_right _ _) h1
  have h1b : 2 * x * y.choose 2 ≤ (3 * x + 2 * y).choose 3 - (x + 2 * y).choose 3 := by omega
  have h2_mul : 3 * (x.choose 3 + x.choose 2 * y + x * y.choose 2) ≤
      3 * ((3 * x + 2 * y).choose 3 - (x + 2 * y).choose 3 - 2 * x * y.choose 2) :=
    Nat.mul_le_mul_left 3 h2
  have hZ : (6 : ℤ) * (alphaCount (gkRepMatrix β exps y) i 3 : ℤ) =
      (6 : ℤ) * ((3 * ((3 * x + 2 * y).choose 3 - (x + 2 * y).choose 3 - 2 * x * y.choose 2) -
        3 * (x.choose 3 + x.choose 2 * y + x * y.choose 2) +
        3 * x * (x * y + x.choose 2) + y * (6 * x + 3 * y).choose 2 +
        y.choose 2 * (6 * x + 3 * y) + y.choose 3 : ℕ) : ℤ) := by
    zify at hadd
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2_mul, Nat.cast_sub h1b,
      Nat.cast_sub h1a, Nat.cast_ofNat]
    have h_a : (6 : ℤ) * (alphaCount (gkRepMatrix β exps y) i 3 : ℤ) =
        (6 : ℤ) * ((6 * x + 4 * y).choose 3 : ℤ) -
        (6 : ℤ) * ((3 * x + 3 * y).choose 3 : ℤ) -
        9 * (x : ℤ) * ((2 : ℤ) * ((x + 2 * y).choose 2 : ℤ)) -
        54 * (x : ℤ) ^ 2 * y - 96 * (x : ℤ) ^ 3 := by linarith
    rw [h_a]
    simp only [mul_add, mul_sub]
    rw [six_mul_choose_three_int (6 * x + 4 * y), six_mul_choose_three_int (3 * x + 3 * y),
      two_mul_choose_two_int (x + 2 * y),
      show (6 : ℤ) * (3 * ((3 * x + 2 * y).choose 3 : ℤ)) =
        3 * (6 * ((3 * x + 2 * y).choose 3 : ℤ)) by ring,
      six_mul_choose_three_int (3 * x + 2 * y),
      show (6 : ℤ) * (3 * ((x + 2 * y).choose 3 : ℤ)) =
        3 * (6 * ((x + 2 * y).choose 3 : ℤ)) by ring,
      six_mul_choose_three_int (x + 2 * y),
      show (6 : ℤ) * (3 * (2 * (x : ℤ) * (y.choose 2 : ℤ))) =
        18 * (x : ℤ) * (2 * (y.choose 2 : ℤ)) by ring,
      show (6 : ℤ) * (3 * (x.choose 3 : ℤ)) = 3 * (6 * (x.choose 3 : ℤ)) by ring,
      show (6 : ℤ) * (3 * ((x.choose 2 : ℤ) * y)) =
        9 * (y : ℤ) * (2 * (x.choose 2 : ℤ)) by ring,
      show (6 : ℤ) * (3 * ((x : ℤ) * (y.choose 2 : ℤ))) =
        9 * (x : ℤ) * (2 * (y.choose 2 : ℤ)) by ring,
      six_mul_choose_three_int x,
      show (6 : ℤ) * (3 * (x : ℤ) * (x.choose 2 : ℤ)) =
        9 * (x : ℤ) * (2 * (x.choose 2 : ℤ)) by ring,
      show (6 : ℤ) * ((y : ℤ) * ((6 * x + 3 * y).choose 2 : ℤ)) =
        3 * (y : ℤ) * (2 * ((6 * x + 3 * y).choose 2 : ℤ)) by ring,
      two_mul_choose_two_int (6 * x + 3 * y),
      show (6 : ℤ) * ((y.choose 2 : ℤ) * (6 * (x : ℤ))) =
        18 * (x : ℤ) * (2 * (y.choose 2 : ℤ)) by ring,
      show (6 : ℤ) * ((y.choose 2 : ℤ) * (3 * (y : ℤ))) =
        9 * (y : ℤ) * (2 * (y.choose 2 : ℤ)) by ring,
      two_mul_choose_two_int x, two_mul_choose_two_int y, six_mul_choose_three_int y]
    push_cast; ring
  omega

/-- Lemma 6 `(iv)`: exact formula for `α_i^s(G_4(x, y))` when
`4 ≤ s ≤ 3 * x + 3 * y`. -/
theorem alphaCount_g4Rep_of_four_le {F : Type*} [Field F] {x y : ℕ} {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 4 × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y)) (i : Fin 4)
    {s : ℕ} (hs4 : 4 ≤ s) (_ : s ≤ 3 * x + 3 * y) :
    alphaCount (gkRepMatrix β exps y) i s =
      (6 * x + 4 * y).choose s - (3 * x + 3 * y).choose s -
        3 * x * (x + 2 * y).choose (s - 1) -
        3 * x ^ 2 * y.choose (s - 2) - 6 * x ^ 2 * y.choose (s - 2) := by
  have hadd := alphaCount_add_betaCount_g4 x y β exps i s
  rw [betaCount_g4Rep hβ hrc i (by omega)] at hadd
  have hs2 : 2 ≤ s := by omega
  have hs3 : s ≠ 3 := by omega
  simp only [hs2, ↓reduceIte, hs3, add_zero] at hadd
  have h9 : 9 * x ^ 2 * y.choose (s - 2) =
      3 * x ^ 2 * y.choose (s - 2) + 6 * x ^ 2 * y.choose (s - 2) := by ring
  rw [h9] at hadd
  omega

/-- Lemma 6 `(v)`: `α_i^s(G_4(x, y)) = (6x + 4y).choose s` when
`3 * x + 3 * y + 1 ≤ s ≤ 6 * x + 4 * y - 1`. -/
theorem alphaCount_g4Rep_of_three_mul_add_one_le {F : Type*} [Field F] {x y : ℕ} {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 4 × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y)) (i : Fin 4)
    {s : ℕ} (hs_lo : 3 * x + 3 * y + 1 ≤ s) (_ : s ≤ 6 * x + 4 * y - 1) :
    alphaCount (gkRepMatrix β exps y) i s = (6 * x + 4 * y).choose s := by
  have hadd := alphaCount_add_betaCount_g4 x y β exps i s
  rw [betaCount_g4Rep hβ hrc i (by omega)] at hadd
  have h1 : (3 * x + 3 * y).choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h2 : (x + 2 * y).choose (s - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h3 : (if 2 ≤ s then 9 * x ^ 2 * y.choose (s - 2) else 0) = 0 := by
    by_cases hx : x = 0
    · subst hx; simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : y < s - 2)]
  have h4 : (if s = 3 then 16 * x ^ 3 else 0) = 0 := by
    by_cases hx : x = 0
    · subst hx; simp
    · simp [show s ≠ 3 by omega]
  rw [h1, h2, h3, h4] at hadd
  omega

/-! ### Hockey-stick identity and closed form for `T_max(G_4(x, y))` -/

private lemma sum_Ico_choose_shift {M r n : ℕ} :
    ∑ s ∈ Finset.Ico r (M + r + 1), (M.choose (s - r) : ℝ) / ((n - 1).choose s : ℝ) =
      ∑ t ∈ Finset.range (M + 1), (M.choose t : ℝ) / ((n - 1).choose (r + t) : ℝ) := by
  refine Finset.sum_bij (fun s _ ↦ s - r)
    (fun s hs ↦ by rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega)
    (fun s₁ hs₁ s₂ hs₂ _ ↦ by rw [Finset.mem_Ico] at hs₁ hs₂; omega)
    (fun t ht ↦ by
      rw [Finset.mem_range] at ht
      exact ⟨r + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun s hs ↦ by rw [Finset.mem_Ico] at hs; rw [show r + (s - r) = s by omega])

/-- Hockey-stick binomial ratio identity: for `M + r < n`,
`∑ s ∈ [r, M + r], C(M, s - r) / C(n - 1, s) = r! * n / ∏ j < r + 1, (n - M - j)`. -/
theorem sum_Ico_choose_sub_div_choose {M r n : ℕ} (h : M + r < n) :
    ∑ s ∈ Finset.Ico r (M + r + 1),
        (M.choose (s - r) : ℝ) / ((n - 1).choose s : ℝ) =
      (Nat.factorial r * n : ℝ) /
        ∏ j ∈ Finset.range (r + 1), ((n - M - j : ℕ) : ℝ) := by
  induction M generalizing r with
  | zero =>
    rw [zero_add, Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.sub_self,
      Nat.choose_zero_right, Nat.cast_one]
    have hprod_split : ∏ j ∈ Finset.range (r + 1), ((n - 0 - j : ℕ) : ℝ) =
        (n : ℝ) * ∏ j ∈ Finset.range r, ((n - 1 - j : ℕ) : ℝ) := by
      rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm (n : ℝ)]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show n - (j + 1) = n - 1 - j by omega]
    have hdesc : ∏ j ∈ Finset.range r, ((n - 1 - j : ℕ) : ℝ) =
        (Nat.factorial r : ℝ) * (((n - 1).choose r : ℕ) : ℝ) := by
      exact_mod_cast (show ∏ j ∈ Finset.range r, (n - 1 - j) =
        Nat.factorial r * (n - 1).choose r by
        rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose])
    have hne_ch : (((n - 1).choose r : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hne_n : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne_fac : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne'
    rw [hprod_split, hdesc]
    field_simp [hne_ch, hne_n, hne_fac]
  | succ M ih =>
    have ih1 := ih (r := r) (by omega)
    have ih2 := ih (r := r + 1) (by omega)
    have hsum_split :
        ∑ s ∈ Finset.Ico r (M + 1 + r + 1),
            ((M + 1).choose (s - r) : ℝ) / ((n - 1).choose s : ℝ) =
          (∑ s ∈ Finset.Ico r (M + r + 1),
              (M.choose (s - r) : ℝ) / ((n - 1).choose s : ℝ)) +
            ∑ s ∈ Finset.Ico (r + 1) (M + (r + 1) + 1),
              (M.choose (s - (r + 1)) : ℝ) / ((n - 1).choose s : ℝ) := by
      rw [show M + 1 + r + 1 = (M + 1) + r + 1 by rfl,
        sum_Ico_choose_shift (M := M + 1), sum_Ico_choose_shift (M := M),
        sum_Ico_choose_shift (M := M) (r := r + 1)]
      rw [Finset.sum_range_succ' (fun t ↦ ((M + 1).choose t : ℝ) / ((n - 1).choose (r + t) : ℝ)),
        Finset.sum_range_succ' (fun t ↦ (M.choose t : ℝ) / ((n - 1).choose (r + t) : ℝ)),
        Nat.choose_zero_right, Nat.choose_zero_right, add_zero]
      have hpas : ∀ t ∈ Finset.range (M + 1),
          ((M + 1).choose (t + 1) : ℝ) / ((n - 1).choose (r + (t + 1)) : ℝ) =
            (M.choose (t + 1) : ℝ) / ((n - 1).choose (r + (t + 1)) : ℝ) +
              (M.choose t : ℝ) / ((n - 1).choose (r + 1 + t) : ℝ) := fun t _ ↦ by
        rw [Nat.choose_succ_succ M t, show r + 1 + t = r + (t + 1) by omega]
        push_cast; ring
      have hzero_top :
          ∑ t ∈ Finset.range (M + 1),
              (M.choose (t + 1) : ℝ) / ((n - 1).choose (r + (t + 1)) : ℝ) =
            ∑ t ∈ Finset.range M,
              (M.choose (t + 1) : ℝ) / ((n - 1).choose (r + (t + 1)) : ℝ) := by
        rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_div, add_zero]
      rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib, hzero_top]
      ring
    rw [hsum_split, ih1, ih2]
    let D := n - M
    have hD_ge : r + 2 ≤ D := by omega
    let Q := ∏ j ∈ Finset.range (r + 2), ((D - j : ℕ) : ℝ)
    have hQ_eq1 : Q = ((D - (r + 1) : ℕ) : ℝ) * ∏ j ∈ Finset.range (r + 1), ((D - j : ℕ) : ℝ) := by
      dsimp only [Q]; rw [Finset.prod_range_succ, mul_comm]
    have hQ_eq2 : Q = (D : ℝ) * ∏ j ∈ Finset.range (r + 1), ((n - (M + 1) - j : ℕ) : ℝ) := by
      dsimp only [Q]; rw [Finset.prod_range_succ', Nat.sub_zero, mul_comm (D : ℝ)]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show D - (j + 1) = n - (M + 1) - j by omega]
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hDr1_ne : ((D - (r + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hP1_ne : (∏ j ∈ Finset.range (r + 1), ((n - M - j : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        Nat.cast_ne_zero.mpr (by rw [Finset.mem_range] at hj; omega)
    have hP2_ne : (∏ j ∈ Finset.range (r + 1), ((n - (M + 1) - j : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        Nat.cast_ne_zero.mpr (by rw [Finset.mem_range] at hj; omega)
    have hfac : (Nat.factorial (r + 1) : ℝ) = ((r : ℝ) + 1) * (Nat.factorial r : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hcastD : ((D - (r + 1) : ℕ) : ℝ) + ((r : ℝ) + 1) = (D : ℝ) := by
      have : D - (r + 1) + (r + 1) = D := by omega
      exact_mod_cast this
    change (Nat.factorial r * n : ℝ) / (∏ j ∈ Finset.range (r + 1), ((D - j : ℕ) : ℝ)) +
        (Nat.factorial (r + 1) * n : ℝ) / Q =
      (Nat.factorial r * n : ℝ) / ∏ j ∈ Finset.range (r + 1), ((n - (M + 1) - j : ℕ) : ℝ)
    rw [hQ_eq1, hfac]
    have hadd_eq :
        (Nat.factorial r * n : ℝ) / (∏ j ∈ Finset.range (r + 1), ((D - j : ℕ) : ℝ)) +
          ((r : ℝ) + 1) * (Nat.factorial r : ℝ) * n /
            (((D - (r + 1) : ℕ) : ℝ) * ∏ j ∈ Finset.range (r + 1), ((D - j : ℕ) : ℝ)) =
          (Nat.factorial r * n : ℝ) * (D : ℝ) /
            (((D - (r + 1) : ℕ) : ℝ) * ∏ j ∈ Finset.range (r + 1), ((D - j : ℕ) : ℝ)) := by
      field_simp [hP1_ne, hDr1_ne]
      rw [← hcastD]
    rw [hadd_eq, ← hQ_eq1, hQ_eq2]
    field_simp [hD_ne, hP2_ne]

/-- Exact closed form for the real per-strand expectation
`(tauExpMatrix (gkRepMatrix β exps y) i).toReal` for `1 ≤ x` and `1 ≤ y`. -/
theorem toReal_tauExpMatrix_g4Rep {F : Type*} [Field F] {x y : ℕ} {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 4 × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y)) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (i : Fin 4) :
    let n : ℕ := 6 * x + 4 * y
    (tauExpMatrix (gkRepMatrix β exps y) i).toReal =
      1 + (3 * x + 3 * y : ℝ) / (3 * x + y : ℝ) +
        3 * (x : ℝ) * (n : ℝ) / ((5 * x + 2 * y : ℝ) * (5 * x + 2 * y - 1 : ℝ)) +
        18 * (x : ℝ) ^ 2 * (n : ℝ) /
          ((6 * x + 3 * y : ℝ) * (6 * x + 3 * y - 1 : ℝ) * (6 * x + 3 * y - 2 : ℝ)) +
        16 * (x : ℝ) ^ 3 / (((n - 1).choose 3 : ℕ) : ℝ) := by
  intro n
  rw [toReal_tauExpMatrix_eq_one_add_sum_beta hrc.rank_eq i]
  have hIco_eq : Finset.Ico 1 (4 * y + Nat.choose 4 2 * x) = Finset.Ico 1 n := by rw [col_count_g4]
  have hden_eq : ∀ s : ℕ, ((4 * y + Nat.choose 4 2 * x - 1).choose s : ℝ) =
      ((n - 1).choose s : ℝ) := fun s ↦ by rw [col_count_g4]
  rw [hIco_eq]
  simp_rw [hden_eq]
  have hterm : ∀ s ∈ Finset.Ico 1 n,
      (betaCount (gkRepMatrix β exps y) i s : ℝ) / ((n - 1).choose s : ℝ) =
        ((3 * x + 3 * y).choose s : ℝ) / ((n - 1).choose s : ℝ) +
        3 * (x : ℝ) * ((x + 2 * y).choose (s - 1) : ℝ) / ((n - 1).choose s : ℝ) +
        (if 2 ≤ s then 9 * (x : ℝ) ^ 2 * (y.choose (s - 2) : ℝ) / ((n - 1).choose s : ℝ)
          else 0) +
        (if s = 3 then 16 * (x : ℝ) ^ 3 / ((n - 1).choose s : ℝ) else 0) := fun s hs ↦ by
    rw [betaCount_g4Rep hβ hrc i (Finset.mem_Ico.mp hs).1]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hS0 :
      ∑ s ∈ Finset.Ico 1 n, ((3 * x + 3 * y).choose s : ℝ) / ((n - 1).choose s : ℝ) =
        (3 * x + 3 * y : ℝ) / (3 * x + y : ℝ) := by
    have hsub : Finset.Ico 1 (3 * x + 3 * y + 1) ⊆ Finset.Ico 1 n :=
      Finset.Ico_subset_Ico_right (by dsimp [n]; omega)
    rw [← Finset.sum_subset hsub (fun s hs1 hs2 ↦ by
      rw [Finset.mem_Ico] at hs1 hs2
      simp [Nat.choose_eq_zero_of_lt (by omega : 3 * x + 3 * y < s)])]
    have hhk := sum_Ico_choose_sub_div_choose (M := 3 * x + 3 * y) (r := 0) (n := n)
      (by dsimp [n]; omega)
    have hsplit : Finset.Ico 0 (3 * x + 3 * y + 0 + 1) =
        insert 0 (Finset.Ico 1 (3 * x + 3 * y + 1)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.sub_zero, Nat.choose_zero_right,
      Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, one_mul,
      Finset.prod_range_one, Nat.sub_zero] at hhk
    simp only [Nat.sub_zero, div_one] at hhk
    have hsub_n : ((n - (3 * x + 3 * y) : ℕ) : ℝ) = (3 * x + y : ℝ) := by
      exact_mod_cast (show n - (3 * x + 3 * y) = 3 * x + y by dsimp [n]; omega)
    rw [hsub_n] at hhk
    have hne : (3 * (x : ℝ) + y) ≠ 0 := by positivity
    have hn_cast : (n : ℝ) = (3 * x + y : ℝ) + (3 * x + 3 * y : ℝ) := by
      dsimp [n]; push_cast; ring
    have h2 : (n : ℝ) / (3 * x + y : ℝ) - 1 = (3 * x + 3 * y : ℝ) / (3 * x + y : ℝ) := by
      rw [hn_cast]; field_simp [hne]; ring
    linarith
  have hS1 :
      ∑ s ∈ Finset.Ico 1 n, 3 * (x : ℝ) * ((x + 2 * y).choose (s - 1) : ℝ) /
          ((n - 1).choose s : ℝ) =
        3 * (x : ℝ) * (n : ℝ) / ((5 * x + 2 * y : ℝ) * (5 * x + 2 * y - 1 : ℝ)) := by
    have hsub : Finset.Ico 1 (x + 2 * y + 1 + 1) ⊆ Finset.Ico 1 n :=
      Finset.Ico_subset_Ico_right (by dsimp [n]; omega)
    rw [← Finset.sum_subset hsub (fun s hs1 hs2 ↦ by
      rw [Finset.mem_Ico] at hs1 hs2
      simp [Nat.choose_eq_zero_of_lt (by omega : x + 2 * y < s - 1)])]
    simp_rw [mul_div_assoc, ← Finset.mul_sum]
    rw [sum_Ico_choose_sub_div_choose (M := x + 2 * y) (r := 1) (n := n) (by dsimp [n]; omega),
      Nat.factorial_one, Nat.cast_one, one_mul, Finset.prod_range_succ, Finset.prod_range_one,
      Nat.sub_zero]
    have h1 : ((n - (x + 2 * y) : ℕ) : ℝ) = (5 * x + 2 * y : ℝ) := by
      exact_mod_cast (show n - (x + 2 * y) = 5 * x + 2 * y by dsimp [n]; omega)
    have h2 : ((n - (x + 2 * y) - 1 : ℕ) : ℝ) = (5 * x + 2 * y - 1 : ℝ) := by
      have : ((n - (x + 2 * y) - 1 : ℕ) : ℝ) + 1 = 5 * x + 2 * y := by
        exact_mod_cast (show n - (x + 2 * y) - 1 + 1 = 5 * x + 2 * y by dsimp [n]; omega)
      linarith
    rw [h1, h2]
  have hS2 :
      ∑ s ∈ Finset.Ico 1 n, (if 2 ≤ s then 9 * (x : ℝ) ^ 2 * (y.choose (s - 2) : ℝ) /
          ((n - 1).choose s : ℝ) else 0) =
        18 * (x : ℝ) ^ 2 * (n : ℝ) /
          ((6 * x + 3 * y : ℝ) * (6 * x + 3 * y - 1 : ℝ) * (6 * x + 3 * y - 2 : ℝ)) := by
    have hsub : Finset.Ico 2 (y + 2 + 1) ⊆ Finset.Ico 1 n :=
      Finset.Ico_subset_Ico (by omega) (by dsimp [n]; omega)
    rw [← Finset.sum_subset hsub (fun s hs1 hs2 ↦ by
      rw [Finset.mem_Ico] at hs1 hs2
      by_cases hs2' : 2 ≤ s
      · simp [hs2', Nat.choose_eq_zero_of_lt (by omega : y < s - 2)]
      · simp [hs2'])]
    have hcongr :
        ∑ s ∈ Finset.Ico 2 (y + 2 + 1),
            (if 2 ≤ s then 9 * (x : ℝ) ^ 2 * (y.choose (s - 2) : ℝ) / ((n - 1).choose s : ℝ)
              else 0) =
          9 * (x : ℝ) ^ 2 * ∑ s ∈ Finset.Ico 2 (y + 2 + 1),
            (y.choose (s - 2) : ℝ) / ((n - 1).choose s : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_Ico.mp hs).1).elim)]
      ring
    rw [hcongr, sum_Ico_choose_sub_div_choose (M := y) (r := 2) (n := n) (by dsimp [n]; omega),
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, Nat.sub_zero,
      show Nat.factorial 2 = 2 by decide]
    have h1 : ((n - y : ℕ) : ℝ) = (6 * x + 3 * y : ℝ) := by
      exact_mod_cast (show n - y = 6 * x + 3 * y by dsimp [n]; omega)
    have h2 : ((n - y - 1 : ℕ) : ℝ) = (6 * x + 3 * y - 1 : ℝ) := by
      have : ((n - y - 1 : ℕ) : ℝ) + 1 = 6 * x + 3 * y := by
        exact_mod_cast (show n - y - 1 + 1 = 6 * x + 3 * y by dsimp [n]; omega)
      linarith
    have h3 : ((n - y - 2 : ℕ) : ℝ) = (6 * x + 3 * y - 2 : ℝ) := by
      have : ((n - y - 2 : ℕ) : ℝ) + 2 = 6 * x + 3 * y := by
        exact_mod_cast (show n - y - 2 + 2 = 6 * x + 3 * y by dsimp [n]; omega)
      linarith
    rw [h1, h2, h3]; push_cast; ring
  have hS3 :
      ∑ s ∈ Finset.Ico 1 n, (if s = 3 then 16 * (x : ℝ) ^ 3 / ((n - 1).choose s : ℝ) else 0) =
        16 * (x : ℝ) ^ 3 / (((n - 1).choose 3 : ℕ) : ℝ) := by
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_Ico, show 3 < n by dsimp [n]; omega]
  rw [hS0, hS1, hS2, hS3]
  ring

/-- Exact closed form for `(TmaxMatrix (gkRepMatrix β exps y)).toReal` for `1 ≤ x`, `1 ≤ y`. -/
theorem toReal_TmaxMatrix_g4Rep {F : Type*} [Field F] {x y : ℕ} {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 4 × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y)) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    let n : ℕ := 6 * x + 4 * y
    (TmaxMatrix (gkRepMatrix β exps y)).toReal =
      1 + (3 * x + 3 * y : ℝ) / (3 * x + y : ℝ) +
        3 * (x : ℝ) * (n : ℝ) / ((5 * x + 2 * y : ℝ) * (5 * x + 2 * y - 1 : ℝ)) +
        18 * (x : ℝ) ^ 2 * (n : ℝ) /
          ((6 * x + 3 * y : ℝ) * (6 * x + 3 * y - 1 : ℝ) * (6 * x + 3 * y - 2 : ℝ)) +
        16 * (x : ℝ) ^ 3 / (((n - 1).choose 3 : ℕ) : ℝ) := by
  intro n
  rw [toReal_TmaxMatrix_eq_sup hrc.rank_eq]
  have hconst := fun i : Fin 4 ↦ toReal_tauExpMatrix_g4Rep hβ hrc hx hy i
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; exact fun i _ ↦ (hconst i).le
  · exact (hconst 0).ge.trans
      (Finset.le_sup' (fun i : Fin 4 ↦ (tauExpMatrix (gkRepMatrix β exps y) i).toReal)
        (Finset.mem_univ 0))

/-! ### Proposition 1: Asymptotic bound `T(4) ≤ 0.863814 · 4` -/

/-- For any field `F`, `β ≠ 0`, and recovery-complete `G_4(1000, 950)`, the worst-case expected
hitting time satisfies `T_max(G_4(1000, 950)) < 0.863814 * 4`. -/
theorem TmaxMatrix_g4Rep_witness_lt {F : Type*} [Field F] {β : F}
    (hβ : β ≠ 0) {exps : PairIdx 4 × Fin 1000 → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps 950)) :
    TmaxMatrix (gkRepMatrix β exps 950) < ENNReal.ofReal (0.863814 * 4) := by
  have hne : TmaxMatrix (gkRepMatrix β exps 950) ≠ ⊤ := TmaxMatrix_ne_top_of_rank_eq hrc.rank_eq
  rw [← ENNReal.ofReal_toReal hne, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  have hval := toReal_TmaxMatrix_g4Rep hβ hrc (by decide : 1 ≤ 1000) (by decide : 1 ≤ 950)
  dsimp only at hval
  have hc3 : (6 * 1000 + 4 * 950 - 1).choose 3 = 156769311299 := by
    rw [show 6 * 1000 + 4 * 950 - 1 = 9799 by decide]
    have h6 := six_mul_choose_three_int 9799
    have hmul : (9799 : ℤ) * (9799 - 1) * (9799 - 2) = 6 * 156769311299 := by norm_num
    omega
  rw [hval, hc3]
  norm_num

/-- Proposition 1: `T(4) ≤ 0.863814 · 4`. -/
theorem TAsymp_four_le : TAsymp 4 ≤ ENNReal.ofReal (0.863814 * 4) := by
  refine TAsymp_le_of_forall_exists fun N ↦ ?_
  let t : ℕ := max 13 N
  refine ⟨2 ^ (t * 4), ?_, ?_, ?_⟩
  · have htN : N ≤ t := le_max_right 13 N
    have htm : t ≤ t * 4 := Nat.le_mul_of_pos_right t (by decide)
    exact htN.trans (htm.trans (Nat.lt_two_pow_self.le))
  · exact Nat.prime_two.isPrimePow.pow (by omega)
  · have ht1 : 1 ≤ t := le_trans (by decide : 1 ≤ 13) (le_max_left 13 N)
    have ht13 : 13 ≤ t := le_max_left 13 N
    have hx : 1000 * Nat.choose 4 2 ≤ 2 ^ t + 1 := by
      have hpow : 2 ^ 13 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht13
      have hc : 1000 * Nat.choose 4 2 = 6000 := by decide
      omega
    obtain ⟨β, exps, hrc⟩ := exists_gkRepMatrix_isRecoveryComplete
      (k := 4) (x := 1000) (y := 950) (t := t) (by decide) (by decide) ht1 hx
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F := GaloisField 2 (t * 4)
    have : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card F = 2 ^ (t * 4) := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 2 (t * 4) (by omega)
    exact (Tq_le_TmaxMatrix_of_rank_eq hcard (by decide : 1 ≤ 4) hrc.rank_eq).trans
      (TmaxMatrix_g4Rep_witness_lt β.ne_zero hrc).le

end Papers.arxiv_2501_12274
