module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Raphael Steiner, "Proof of
   the KAMAK tree conjecture", arXiv:2505.21367, https://arxiv.org/abs/2505.21367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2505_21367.BroomPruning

import Mathlib.Tactic

/-!
# Pruning High-Degree Out-Arborescences to Brooms (Lemma 2.5)

This module proves **Lemma 2.5** (`\label{lem: get broom from degrees}`, `main.tex` L172–L184) of
`arXiv:2505.21367`: if `T` is a finite out-arborescence rooted at `r` with `d ≤ T.outDegree r`
(`k, d ≥ 1`) in which the last `k - 1` non-leaf vertices on every root-to-leaf path have out-degree
at least `d`, then `T` contains a `(k - 1, ⌈d / k⌉)`-broom rooted at `r` whose leaves are leaves of
`T`.

## Main declarations

- `Papers.arxiv_2505_21367.exists_broom_subgraph_of_outDegree_ge`

## Source correspondence

- `main.tex` (`arXiv:2505.21367`):
  - Section `\label{sec:aux}`, Lemma `\label{lem: get broom from degrees}` (L172–L184).

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2505_21367

section BroomFromDegrees

private noncomputable def descCard {V : Type*} [Fintype V] (T : Digraph V) (u : V) : ℕ := by
  classical exact (Finset.univ.filter fun z : V ↦ ReflTransGen T.Adj u z).card

private lemma descCard_lt_of_adj {V : Type*} [Fintype V] {T : Digraph V} (hAcyc : T.IsAcyclic)
    {u x : V} (hux : T.Adj u x) : descCard T x < descCard T u := by
  classical
  dsimp only [descCard]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ReflTransGen.head hux hz
  · have hu_mem : u ∈ Finset.univ.filter fun z : V ↦ ReflTransGen T.Adj u z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, .refl⟩
    rw [← heq] at hu_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
    exact hAcyc u (TransGen.head' hux hu_mem)

private lemma exists_bucket_ceil_le {α : Type*} [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ Fintype.card α) (f : α → Fin k) :
    ∃ j : Fin k, ⌈(Fintype.card α : ℝ) / (k : ℝ)⌉₊ ≤
      (Finset.univ.filter fun x : α ↦ f x = j).card := by
  classical
  let q : ℕ := ⌈(Fintype.card α : ℝ) / (k : ℝ)⌉₊
  have hq_pos : 1 ≤ q := by
    have hdiv_pos : (0 : ℝ) < (Fintype.card α : ℝ) / (k : ℝ) := by positivity
    exact Nat.ceil_pos.mpr hdiv_pos
  by_contra hnone
  push Not at hnone
  have hsum : Fintype.card α =
      ∑ j : Fin k, (Finset.univ.filter fun x : α ↦ f x = j).card := by
    rw [← Finset.card_biUnion]
    · simp only [← Finset.card_univ]
      congr 1; ext x; simp
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
  have hle : ∑ j : Fin k, (Finset.univ.filter fun x : α ↦ f x = j).card ≤ k * (q - 1) := by
    calc ∑ j : Fin k, (Finset.univ.filter fun x : α ↦ f x = j).card
        ≤ ∑ _ : Fin k, (q - 1) := Finset.sum_le_sum fun j _ ↦ by
          have hj : (Finset.univ.filter fun x : α ↦ f x = j).card < q := hnone j
          omega
      _ = k * (q - 1) := by simp
  have hlt_real : ((q - 1 : ℕ) : ℝ) < (Fintype.card α : ℝ) / (k : ℝ) :=
    Nat.lt_ceil.mp (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hmul : ((k * (q - 1) : ℕ) : ℝ) < (Fintype.card α : ℝ) := by
    push_cast
    calc (k : ℝ) * ((q - 1 : ℕ) : ℝ) < (k : ℝ) * ((Fintype.card α : ℝ) / (k : ℝ)) :=
          mul_lt_mul_of_pos_left hlt_real hk_pos
      _ = (Fintype.card α : ℝ) := mul_div_cancel₀ _ (ne_of_gt hk_pos)
  have hlt_nat : k * (q - 1) < Fintype.card α := by exact_mod_cast hmul
  omega

private noncomputable def phiPsi {V : Type*} [Fintype V] (T : Digraph V) (hAcyc : T.IsAcyclic)
    (k : ℕ) (hk : 1 ≤ k) (u : V) : Fin k × Fin k := by
  classical
  exact if hs : T.IsSink u then
    (⟨0, hk⟩, ⟨0, hk⟩)
  else
    let f : {x : V // T.Adj u x} → Fin k := fun x ↦
      have _hlt_desc : descCard T x.1 < descCard T u := descCard_lt_of_adj hAcyc x.2
      (phiPsi T hAcyc k hk x.1).1
    have hdeg_pos : 1 ≤ Fintype.card {x : V // T.Adj u x} := by
      rw [Digraph.isSink_iff] at hs; push Not at hs
      obtain ⟨y, huy⟩ := hs
      exact Fintype.card_pos_iff.mpr ⟨⟨y, huy⟩⟩
    let valid : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦
      ⌈(Fintype.card {x : V // T.Adj u x} : ℝ) / (k : ℝ)⌉₊ ≤
        (Finset.univ.filter fun x : {x : V // T.Adj u x} ↦ f x = j).card
    have hne : valid.Nonempty := by
      obtain ⟨j, hj⟩ := exists_bucket_ceil_le hk hdeg_pos f
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ : Fin k := valid.min' hne
    (⟨min (j₀.1 + 1) (k - 1), by omega⟩, j₀)
termination_by descCard T u

private lemma phiPsi_of_isSink {V : Type*} [Fintype V] {T : Digraph V} (hAcyc : T.IsAcyclic)
    {k : ℕ} (hk : 1 ≤ k) {u : V} (hs : T.IsSink u) :
    phiPsi T hAcyc k hk u = (⟨0, hk⟩, ⟨0, hk⟩) := by
  rw [phiPsi]; simp [hs]

private lemma phiPsi_of_not_isSink {V : Type*} [Fintype V] {T : Digraph V} (hAcyc : T.IsAcyclic)
    {k : ℕ} (hk : 1 ≤ k) {u : V} (hns : ¬ T.IsSink u) :
    (phiPsi T hAcyc k hk u).1.1 = min ((phiPsi T hAcyc k hk u).2.1 + 1) (k - 1) ∧
    ⌈(T.outDegree u : ℝ) / (k : ℝ)⌉₊ ≤
      ({x : V | T.Adj u x ∧ (phiPsi T hAcyc k hk x).1 = (phiPsi T hAcyc k hk u).2}).ncard := by
  classical
  have hpair : phiPsi T hAcyc k hk u =
      (let f : {x : V // T.Adj u x} → Fin k := fun x ↦ (phiPsi T hAcyc k hk x.1).1
       let valid : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦
         ⌈(Fintype.card {x : V // T.Adj u x} : ℝ) / (k : ℝ)⌉₊ ≤
           (Finset.univ.filter fun x : {x : V // T.Adj u x} ↦ f x = j).card
       have hdeg_pos : 1 ≤ Fintype.card {x : V // T.Adj u x} := by
         rw [Digraph.isSink_iff] at hns; push Not at hns
         obtain ⟨y, huy⟩ := hns; exact Fintype.card_pos_iff.mpr ⟨⟨y, huy⟩⟩
       have hne : valid.Nonempty := by
         obtain ⟨j, hj⟩ := exists_bucket_ceil_le hk hdeg_pos f
         exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
       let j₀ : Fin k := valid.min' hne
       (⟨min (j₀.1 + 1) (k - 1), by omega⟩, j₀)) := by
    conv_lhs => rw [phiPsi]
    simp [hns]
  refine ⟨?_, ?_⟩
  · rw [hpair]
  · let f : {x : V // T.Adj u x} → Fin k := fun x ↦ (phiPsi T hAcyc k hk x.1).1
    let j₀ := (phiPsi T hAcyc k hk u).2
    have hj₀_mem : ⌈(Fintype.card {x : V // T.Adj u x} : ℝ) / (k : ℝ)⌉₊ ≤
        (Finset.univ.filter fun x : {x : V // T.Adj u x} ↦ f x = j₀).card := by
      let valid : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦
        ⌈(Fintype.card {x : V // T.Adj u x} : ℝ) / (k : ℝ)⌉₊ ≤
          (Finset.univ.filter fun x : {x : V // T.Adj u x} ↦ f x = j).card
      have hdeg_pos : 1 ≤ Fintype.card {x : V // T.Adj u x} := by
        rw [Digraph.isSink_iff] at hns; push Not at hns
        obtain ⟨y, huy⟩ := hns; exact Fintype.card_pos_iff.mpr ⟨⟨y, huy⟩⟩
      have hne : valid.Nonempty := by
        obtain ⟨j, hj⟩ := exists_bucket_ceil_le hk hdeg_pos f
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      have h2 : j₀ = valid.min' hne := congrArg Prod.snd hpair
      rw [h2]
      exact (Finset.mem_filter.mp (Finset.min'_mem valid hne)).2
    have hcard_out : Fintype.card {x : V // T.Adj u x} = T.outDegree u := by
      rw [Digraph.outDegree_def]
      have himg : T.outNeighborSet u = Subtype.val '' (Set.univ : Set {x : V // T.Adj u x}) := by
        ext y; simp [Digraph.mem_outNeighborSet_iff]
      rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    have hnc_eq : ({x : V | T.Adj u x ∧ (phiPsi T hAcyc k hk x).1 = j₀}).ncard =
        (Finset.univ.filter fun x : {x : V // T.Adj u x} ↦ f x = j₀).card := by
      have himg : {x : V | T.Adj u x ∧ (phiPsi T hAcyc k hk x).1 = j₀} =
          Subtype.val '' (↑(Finset.univ.filter fun x : {x : V // T.Adj u x} ↦ f x = j₀) :
            Set {x : V // T.Adj u x}) := by
        ext y; simp [f, and_comm]
      rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    rw [← hcard_out, hnc_eq]
    exact hj₀_mem

/-- **Lemma 2.5** (`\label{lem: get broom from degrees}`, `main.tex` L172–L184): Let `k, d ≥ 1` and
let `T` be a finite out-arborescence rooted at `r` with `d ≤ T.outDegree r`. Suppose that on every
directed path in `T` from `r` through `v` to a sink (leaf) `l`, if the suffix from `v` to `l` has
length between `1` and `k - 1` (i.e. `v` is among the last `k - 1` non-leaf vertices on the path),
then `d ≤ T.outDegree v`. Then `T` contains a `(k - 1, ⌈d / k⌉)`-broom rooted at `r` whose leaves
are leaves of `T`. -/
theorem exists_broom_subgraph_of_outDegree_ge {V : Type*} [Fintype V] {T : Digraph V} {r : V}
    {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hT : IsOutArborescence T r)
    (hr_deg : d ≤ T.outDegree r)
    (hpath : ∀ (v l : V) (w₂ : TauCeti.ArrowWalk T.AdjHom v l),
      T.IsSink l → 1 ≤ TauCeti.ArrowWalk.length w₂ → TauCeti.ArrowWalk.length w₂ ≤ k - 1 →
        d ≤ T.outDegree v) :
    ∃ (B : T.Subgraph) (hr : r ∈ B.verts),
      IsBroom B.coe ⟨r, hr⟩ (k - 1) ⌈(d : ℝ) / (k : ℝ)⌉₊ ∧
      ∀ x : V, ∀ hx : x ∈ B.verts, B.coe.IsSink ⟨x, hx⟩ → T.IsSink x := by
  classical
  let m : ℕ := ⌈(d : ℝ) / (k : ℝ)⌉₊
  have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (by positivity)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hm_eq : m = d := by simp [m]
    change ∃ (B : T.Subgraph) (hr : r ∈ B.verts), IsBroom B.coe ⟨r, hr⟩ 0 m ∧ _
    rw [hm_eq]
    have hr_card : d ≤ (T.outNeighborSet r).toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← Digraph.outDegree_def]
      exact hr_deg
    obtain ⟨C_fin, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq hr_card
    let C : Set V := ↑C_fin
    have hC : C ⊆ T.outNeighborSet r := fun x hx ↦ Set.mem_toFinset.mp (hC_sub hx)
    have hC_ncard : C.ncard = d := by rw [Set.ncard_coe_finset, hC_card]
    have hex_sink : ∀ c : C, ∃ l : V, T.IsSink l ∧ ReflTransGen T.Adj c.1 l :=
      fun c ↦ hT.isOutForest.exists_isSink_reflTransGen c.1
    choose u hu_sink hcu using hex_sink
    let Gu : ∀ c : C, (T.induce {v : V | ReflTransGen T.Adj (u c) v}).Subgraph := fun c ↦
      { verts := {⟨u c, .refl⟩}
        Adj := fun _ _ ↦ False
        adj_sub := False.elim
        head_vert := False.elim
        tail_vert := False.elim }
    have hGu_bal : ∀ c : C, IsBalancedOutArborescence (Gu c).coe ⟨⟨u c, .refl⟩, rfl⟩ 0 d := by
      intro c
      have hTu := hT.induce_reflTransGen (u c)
      have hrGu : ⟨u c, .refl⟩ ∈ (Gu c).verts := Set.mem_singleton _
      have hArb_u : IsOutArborescence (Gu c).coe ⟨⟨u c, .refl⟩, hrGu⟩ := by
        apply hTu.of_subgraph_reflTransGen hrGu
        rintro ⟨v, hv⟩
        have hvu : v = ⟨u c, .refl⟩ := Set.mem_singleton_iff.mp hv
        subst hvu; exact .refl
      rw [isBalancedOutArborescence_iff]
      refine ⟨hArb_u, fun ⟨v, hv⟩ _ ↦ ?_, fun _ hns ↦ (hns fun _ hy ↦ hy).elim⟩
      have heq : (⟨v, hv⟩ : (Gu c).verts) = ⟨⟨u c, .refl⟩, hrGu⟩ := Subtype.ext hv
      rw [heq]; exact arborDepth_self hArb_u.isRootedTree.isAcyclic _
    exact exists_broom_by_stems hT hd hC hC_ncard u hcu Gu (fun _ ↦ rfl) hGu_bal
      (fun c x hx _ ↦ by
        have heq : x = ⟨u c, .refl⟩ := hx
        rw [heq]; exact hu_sink c)
  · have hAcyc : T.IsAcyclic := hT.isRootedTree.isAcyclic
    let φ : V → Fin k := fun u ↦ (phiPsi T hAcyc k hk u).1
    let ψ : V → Fin k := fun u ↦ (phiPsi T hAcyc k hk u).2
    let H_adj : V → V → Prop := fun u v ↦ T.Adj u v ∧ φ v = ψ u
    let S' : Set V := {v : V | ReflTransGen H_adj r v}
    let T' : T.Subgraph :=
      { verts := S'
        Adj := fun u v ↦ u ∈ S' ∧ v ∈ S' ∧ H_adj u v
        adj_sub := fun h ↦ h.2.2.1
        head_vert := fun h ↦ h.1
        tail_vert := fun h ↦ h.2.1 }
    have hr_S' : r ∈ T'.verts := .refl
    have hT'_arb : IsOutArborescence T'.coe ⟨r, hr_S'⟩ := by
      apply hT.of_subgraph_reflTransGen hr_S'
      intro ⟨v, hrv⟩
      induction hrv with
      | refl => exact .refl
      | @tail a b hra hab ih =>
        exact ih.tail ⟨hra, hra.tail hab, hab⟩
    have hT'_deg : ∀ u : T'.verts, ¬ T.IsSink u.1 →
        ⌈(T.outDegree u.1 : ℝ) / (k : ℝ)⌉₊ ≤ T'.coe.outDegree u := by
      intro u hnsu
      have hprop := (phiPsi_of_not_isSink hAcyc hk hnsu).2
      conv_rhs => rw [Digraph.outDegree_def]
      have hsub : {x : V | T.Adj u.1 x ∧ φ x = ψ u.1} ⊆
          Subtype.val '' (T'.coe.outNeighborSet u) := by
        intro x ⟨hux, hφx⟩
        have hxS' : x ∈ S' := u.2.tail ⟨hux, hφx⟩
        exact ⟨⟨x, hxS'⟩, ⟨u.2, hxS', hux, hφx⟩, rfl⟩
      exact hprop.trans ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (Set.ncard_image_le (Set.toFinite _)))
    have hT'_sink_iff : ∀ u : T'.verts, T'.coe.IsSink u ↔ T.IsSink u.1 := by
      intro u
      refine ⟨fun hsu ↦ ?_, fun hsu y huy ↦ hsu y.1 huy.2.2.1⟩
      by_contra hnsu
      have hposT : 1 ≤ T.outDegree u.1 := by
        rw [Digraph.isSink_iff] at hnsu; push Not at hnsu
        obtain ⟨y, huy⟩ := hnsu
        rw [Digraph.outDegree_def]
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, huy⟩
      have h1 : 1 ≤ T'.coe.outDegree u := by
        have hq : 1 ≤ ⌈(T.outDegree u.1 : ℝ) / (k : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
        exact hq.trans (hT'_deg u hnsu)
      have h0 : T'.coe.outDegree u = 0 := Digraph.isSink_iff_outDegree_eq_zero.mp hsu
      omega
    have hSubtree_bal : ∀ u : T'.verts, (ψ u.1).1 ≤ k - 2 →
        ∃ (Gu : (T'.coe.induce {w : T'.verts | ReflTransGen T'.coe.Adj u w}).Subgraph)
          (hru : ⟨u, .refl⟩ ∈ Gu.verts),
          IsBalancedOutArborescence Gu.coe ⟨⟨u, .refl⟩, hru⟩ (φ u.1).1 m ∧
          ∀ z : {w : T'.verts | ReflTransGen T'.coe.Adj u w}, ∀ hz : z ∈ Gu.verts,
            Gu.coe.IsSink ⟨z, hz⟩ → T'.coe.IsSink z.1 := by
      intro u hψu
      let Tu := T'.coe.induce {w : T'.verts | ReflTransGen T'.coe.Adj u w}
      have hTu_arb := hT'_arb.induce_reflTransGen u
      have hwalk_len : ∀ (a b : T'.verts) (p : TauCeti.ArrowWalk T'.coe.AdjHom a b),
          (ψ a.1).1 ≤ k - 2 → T'.coe.IsSink b → TauCeti.ArrowWalk.length p = (φ a.1).1 := by
        intro a b p
        generalize hlen : TauCeti.ArrowWalk.length p = n
        induction n generalizing a b with
        | zero =>
          intro _ hsb
          cases p with
          | nil =>
            have hsT : T.IsSink a.1 := (hT'_sink_iff a).mp hsb
            have h0 := congrArg (fun x ↦ x.1.1) (phiPsi_of_isSink hAcyc hk hsT)
            exact h0.symm
          | cons _ _ => nomatch hlen
        | succ n ihn =>
          intro hψa hsb
          have hab_rt : ReflTransGen T'.coe.Adj a b :=
            Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
          rcases ReflTransGen.cases_head hab_rt with rfl | ⟨a₁, haa₁, ha₁b⟩
          · have h0 := Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp
              hT'_arb.isRootedTree.isAcyclic a p
            omega
          · obtain ⟨p₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr ha₁b
            let p_comp : TauCeti.ArrowWalk T'.coe.AdjHom a b :=
              TauCeti.ArrowWalk.comp
                (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil a) ⟨haa₁⟩) p₁
            have hp_eq : p = p_comp := hT'_arb.isOutForest.eq_of_arrowWalk p p_comp
            have hcomp_len : TauCeti.ArrowWalk.length p_comp = 1 + TauCeti.ArrowWalk.length p₁ := by
              rw [arrowWalk_length_comp]
              rfl
            rw [hp_eq, hcomp_len] at hlen
            have hp₁_len : TauCeti.ArrowWalk.length p₁ = n := by omega
            have hnsa : ¬ T.IsSink a.1 := fun hs ↦ hs a₁.1 haa₁.2.2.1
            have hφa_eq : (φ a.1).1 = (ψ a.1).1 + 1 := by
              have hm_eq := (phiPsi_of_not_isSink hAcyc hk hnsa).1
              change (φ a.1).1 = min ((ψ a.1).1 + 1) (k - 1) at hm_eq
              omega
            have hφa₁ : φ a₁.1 = ψ a.1 := haa₁.2.2.2
            have hψa₁_le : (ψ a₁.1).1 ≤ k - 2 := by
              by_cases hsa₁ : T.IsSink a₁.1
              · have h0 := congrArg (fun x ↦ x.2.1) (phiPsi_of_isSink hAcyc hk hsa₁)
                change (ψ a₁.1).1 = 0 at h0; omega
              · have hm1 := (phiPsi_of_not_isSink hAcyc hk hsa₁).1
                have hlt : (φ a₁.1).1 ≤ k - 2 := by rw [hφa₁]; exact hψa
                change (φ a₁.1).1 = min ((ψ a₁.1).1 + 1) (k - 1) at hm1
                omega
            have hih := ihn a₁ b p₁ hp₁_len hψa₁_le hsb
            rw [hφa₁] at hih
            omega
      have hTu_sink_depth : ∀ w : {w : T'.verts | ReflTransGen T'.coe.Adj u w},
          Tu.IsSink w → arborDepth Tu ⟨u, .refl⟩ w = (φ u.1).1 := by
        intro w hsw
        obtain ⟨pw⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hTu_arb.reflTransGen w)
        let liftTu : ∀ {a b : {w : T'.verts | ReflTransGen T'.coe.Adj u w}},
            TauCeti.ArrowWalk Tu.AdjHom a b → TauCeti.ArrowWalk T'.coe.AdjHom a.1 b.1 := by
          intro a b q; induction q with
          | nil => exact TauCeti.ArrowWalk.nil a.1
          | cons q' e ih => exact TauCeti.ArrowWalk.cons ih ⟨Digraph.induce_adj.mp e.down⟩
        have hlen_lift : ∀ {a b : {w : T'.verts | ReflTransGen T'.coe.Adj u w}}
            (q : TauCeti.ArrowWalk Tu.AdjHom a b),
            TauCeti.ArrowWalk.length (liftTu q) = TauCeti.ArrowWalk.length q := by
          intro a b q; induction q with
          | nil => rfl
          | cons _ _ ih => exact congrArg Nat.succ ih
        have hsw_T' : T'.coe.IsSink w.1 := (isSink_induce_reflTransGen_iff u w).mp hsw
        rw [hTu_arb.arborDepth_eq_length pw, ← hlen_lift pw]
        exact hwalk_len u w.1 (liftTu pw) hψu hsw_T'
      have hTu_deg : ∀ w : {w : T'.verts | ReflTransGen T'.coe.Adj u w},
          ¬ Tu.IsSink w → m ≤ Tu.outDegree w := by
        intro w hnsw
        obtain ⟨l, hsl, hwl⟩ := hTu_arb.isOutForest.exists_isSink_reflTransGen w
        obtain ⟨pwl⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hwl
        obtain ⟨puw⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hTu_arb.reflTransGen w)
        let ptot : TauCeti.ArrowWalk Tu.AdjHom ⟨u, .refl⟩ l := TauCeti.ArrowWalk.comp puw pwl
        have htot_len := arrowWalk_length_comp puw pwl
        have htot_eq : TauCeti.ArrowWalk.length ptot = (φ u.1).1 := by
          rw [← hTu_arb.arborDepth_eq_length ptot, hTu_sink_depth l hsl]
        dsimp only [ptot] at htot_eq
        have hpwl_pos : 1 ≤ TauCeti.ArrowWalk.length pwl := by
          cases pwl with
          | nil => exact (hnsw hsl).elim
          | cons _ _ => exact Nat.succ_pos _
        have hφu_le : (φ u.1).1 ≤ k - 1 := Nat.le_sub_one_of_lt (φ u.1).2
        have hpwl_le : TauCeti.ArrowWalk.length pwl ≤ k - 1 := by omega
        let liftT : ∀ {a b : {w : T'.verts | ReflTransGen T'.coe.Adj u w}},
            TauCeti.ArrowWalk Tu.AdjHom a b → TauCeti.ArrowWalk T.AdjHom a.1.1 b.1.1 := by
          intro a b q; induction q with
          | nil => exact TauCeti.ArrowWalk.nil a.1.1
          | cons q' e ih =>
            exact TauCeti.ArrowWalk.cons ih ⟨T'.adj_sub (Digraph.induce_adj.mp e.down)⟩
        have hlen_T : ∀ {a b : {w : T'.verts | ReflTransGen T'.coe.Adj u w}}
            (q : TauCeti.ArrowWalk Tu.AdjHom a b),
            TauCeti.ArrowWalk.length (liftT q) = TauCeti.ArrowWalk.length q := by
          intro a b q; induction q with
          | nil => rfl
          | cons _ _ ih => exact congrArg Nat.succ ih
        have hsl_T : T.IsSink l.1.1 :=
          (hT'_sink_iff l.1).mp ((isSink_induce_reflTransGen_iff u l).mp hsl)
        have hd_le_T : d ≤ T.outDegree w.1.1 :=
          hpath w.1.1 l.1.1 (liftT pwl) hsl_T ((hlen_T pwl).symm ▸ hpwl_pos)
            ((hlen_T pwl).symm ▸ hpwl_le)
        have hnsw_T : ¬ T.IsSink w.1.1 := fun hs ↦
          hnsw ((isSink_induce_reflTransGen_iff u w).mpr ((hT'_sink_iff w.1).mpr hs))
        have hm_le_T' : m ≤ T'.coe.outDegree w.1 := by
          calc m = ⌈(d : ℝ) / (k : ℝ)⌉₊ := rfl
            _ ≤ ⌈(T.outDegree w.1.1 : ℝ) / (k : ℝ)⌉₊ := by
              apply Nat.ceil_mono
              exact div_le_div_of_nonneg_right (by exact_mod_cast hd_le_T) (by positivity)
            _ ≤ T'.coe.outDegree w.1 := hT'_deg w.1 hnsw_T
        rw [Digraph.outDegree_def, outNeighborSet_ncard_induce_reflTransGen,
          ← Digraph.outDegree_def]
        exact hm_le_T'
      obtain ⟨Gu, hru, hGu_bal, hGu_sink⟩ :=
        exists_balancedOutArborescence_subgraph_of_ge hm_pos hTu_arb hTu_sink_depth hTu_deg
      exact ⟨Gu, hru, hGu_bal, fun z hz hs ↦
        (isSink_induce_reflTransGen_iff u z).mp (hGu_sink z hz hs)⟩
    have hnsr_T : ¬ T.IsSink r := by
      intro hsr
      have h0 := Digraph.isSink_iff_outDegree_eq_zero.mp hsr
      omega
    by_cases hψr : (ψ r).1 ≤ k - 2
    · obtain ⟨Gr, hrr, hGr_bal, hGr_sink⟩ := hSubtree_bal ⟨r, hr_S'⟩ hψr
      let B : T.Subgraph :=
        { verts := {x : V | ∃ (hxS : x ∈ S') (hxr : ReflTransGen T'.coe.Adj ⟨r, hr_S'⟩ ⟨x, hxS⟩),
            ⟨⟨x, hxS⟩, hxr⟩ ∈ Gr.verts}
          Adj := fun x y ↦
            ∃ (hxS : x ∈ S') (hxr : ReflTransGen T'.coe.Adj ⟨r, hr_S'⟩ ⟨x, hxS⟩)
              (hyS : y ∈ S') (hyr : ReflTransGen T'.coe.Adj ⟨r, hr_S'⟩ ⟨y, hyS⟩),
              Gr.Adj ⟨⟨x, hxS⟩, hxr⟩ ⟨⟨y, hyS⟩, hyr⟩
          adj_sub := fun ⟨_, _, _, _, h⟩ ↦ T'.adj_sub (Digraph.induce_adj.mp (Gr.adj_sub h))
          head_vert := fun ⟨hxS, hxr, _, _, h⟩ ↦ ⟨hxS, hxr, Gr.head_vert h⟩
          tail_vert := fun ⟨_, _, hyS, hyr, h⟩ ↦ ⟨hyS, hyr, Gr.tail_vert h⟩ }
      have hrB : r ∈ B.verts := ⟨hr_S', .refl, hrr⟩
      let isoB : B.coe.Iso Gr.coe :=
        { toEquiv :=
            { toFun := fun z ↦ ⟨⟨⟨z.1, z.2.choose⟩, z.2.choose_spec.choose⟩,
                z.2.choose_spec.choose_spec⟩
              invFun := fun w ↦ ⟨w.1.1.1, w.1.1.2, w.1.2, w.2⟩
              left_inv := fun z ↦ by ext; rfl
              right_inv := fun w ↦ by ext; rfl }
          map_rel_iff' := by
            intro a b
            exact ⟨fun h ↦
              ⟨a.2.choose, a.2.choose_spec.choose, b.2.choose, b.2.choose_spec.choose, h⟩,
              fun h ↦ by rcases h with ⟨_, _, _, _, h⟩; exact h⟩ }
      have hroot_isoB : isoB ⟨r, hrB⟩ = ⟨⟨⟨r, hr_S'⟩, .refl⟩, hrr⟩ := by ext; rfl
      have hB_bal : IsBalancedOutArborescence B.coe ⟨r, hrB⟩ (φ r).1 m := by
        apply IsBalancedOutArborescence.of_iso isoB
        rwa [hroot_isoB]
      have hφr_eq : (φ r).1 = (ψ r).1 + 1 := by
        have hm1 := (phiPsi_of_not_isSink hAcyc hk hnsr_T).1
        change (φ r).1 = min ((ψ r).1 + 1) (k - 1) at hm1
        omega
      refine ⟨B, hrB, ?_, fun x hx hsx ↦ ?_⟩
      · rw [isBroom_iff]
        exact ⟨hm_pos, (isBalancedOutArborescence_iff.mp hB_bal).1,
          .inl ⟨(φ r).1, by omega, by omega, hB_bal⟩⟩
      · have hsGr : Gr.coe.IsSink ⟨⟨⟨x, hx.choose⟩, hx.choose_spec.choose⟩,
            hx.choose_spec.choose_spec⟩ := fun w hw ↦
          hsx (isoB.symm w) ⟨hx.choose, hx.choose_spec.choose, w.1.1.2, w.1.2, hw⟩
        exact (hT'_sink_iff ⟨x, hx.choose⟩).mp
          (hGr_sink ⟨⟨x, hx.choose⟩, hx.choose_spec.choose⟩ hx.choose_spec.choose_spec hsGr)
    · have hψr_eq : (ψ r).1 = k - 1 := by
        have hlt := (ψ r).2; omega
      have hr_T'_deg : m ≤ (T'.coe.outNeighborSet ⟨r, hr_S'⟩).toFinset.card := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset, ← Digraph.outDegree_def]
        calc m = ⌈(d : ℝ) / (k : ℝ)⌉₊ := rfl
          _ ≤ ⌈(T.outDegree r : ℝ) / (k : ℝ)⌉₊ := by
            apply Nat.ceil_mono
            exact div_le_div_of_nonneg_right (by exact_mod_cast hr_deg) (by positivity)
          _ ≤ T'.coe.outDegree ⟨r, hr_S'⟩ := hT'_deg ⟨r, hr_S'⟩ hnsr_T
      obtain ⟨C_fin, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq hr_T'_deg
      let C : Set T'.verts := ↑C_fin
      have hC : C ⊆ T'.coe.outNeighborSet ⟨r, hr_S'⟩ := fun x hx ↦ Set.mem_toFinset.mp (hC_sub hx)
      have hC_ncard : C.ncard = m := by rw [Set.ncard_coe_finset, hC_card]
      have hex_uc : ∀ c : C,
          ∃ u : T'.verts, ReflTransGen T'.coe.Adj c.1 u ∧ (φ u.1).1 = k - 1 ∧
            (ψ u.1).1 ≤ k - 2 := by
        intro c
        have hφc : (φ c.1.1).1 = k - 1 := by
          have hadj_rc : T'.coe.Adj ⟨r, hr_S'⟩ c.1 := hC c.2
          rw [hadj_rc.2.2.2, hψr_eq]
        obtain ⟨l, hsl, hcl⟩ := hT'_arb.isOutForest.exists_isSink_reflTransGen c.1
        have hfind : ∀ a : T'.verts, ReflTransGen T'.coe.Adj a l → (φ a.1).1 = k - 1 →
            ∃ u : T'.verts, ReflTransGen T'.coe.Adj a u ∧ (φ u.1).1 = k - 1 ∧
              (ψ u.1).1 ≤ k - 2 := by
          intro a hal
          obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hal
          generalize hq_len : TauCeti.ArrowWalk.length q = n
          induction n generalizing a with
          | zero =>
            intro hφa
            cases q with
            | nil =>
              have hsl_T : T.IsSink l.1 := (hT'_sink_iff l).mp hsl
              have h0 := congrArg (fun x ↦ x.1.1) (phiPsi_of_isSink hAcyc hk hsl_T)
              change (φ l.1).1 = 0 at h0; omega
            | cons _ _ => nomatch hq_len
          | succ n ihn =>
            intro hφa
            rcases ReflTransGen.cases_head hal with rfl | ⟨a₁, haa₁, ha₁l⟩
            · have h0 := Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp
                hT'_arb.isRootedTree.isAcyclic a q
              omega
            · obtain ⟨q₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr ha₁l
              let q_comp : TauCeti.ArrowWalk T'.coe.AdjHom a l :=
                TauCeti.ArrowWalk.comp
                  (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil a) ⟨haa₁⟩) q₁
              have hq_eq : q = q_comp := hT'_arb.isOutForest.eq_of_arrowWalk q q_comp
              have hcomp_len :
                  TauCeti.ArrowWalk.length q_comp = 1 + TauCeti.ArrowWalk.length q₁ := by
                rw [arrowWalk_length_comp]
                rfl
              rw [hq_eq, hcomp_len] at hq_len
              have hq₁_len : TauCeti.ArrowWalk.length q₁ = n := by omega
              have hφa₁_eq : φ a₁.1 = ψ a.1 := haa₁.2.2.2
              by_cases hψa : (ψ a.1).1 ≤ k - 2
              · exact ⟨a, .refl, hφa, hψa⟩
              · have hψa_eq : (ψ a.1).1 = k - 1 := by have := (ψ a.1).2; omega
                have hφa₁ : (φ a₁.1).1 = k - 1 := by rw [hφa₁_eq, hψa_eq]
                obtain ⟨u, ha₁u, hφu, hψu⟩ := ihn a₁ ha₁l q₁ hq₁_len hφa₁
                exact ⟨u, ReflTransGen.head haa₁ ha₁u, hφu, hψu⟩
        exact hfind c.1 hcl hφc
      choose u hcu hφu hψu using hex_uc
      have hex_Gu : ∀ c : C,
          ∃ (Gu : (T'.coe.induce {w : T'.verts | ReflTransGen T'.coe.Adj (u c) w}).Subgraph)
            (hru : ⟨u c, .refl⟩ ∈ Gu.verts),
            IsBalancedOutArborescence Gu.coe ⟨⟨u c, .refl⟩, hru⟩ (k - 1) m ∧
            ∀ z : {w : T'.verts | ReflTransGen T'.coe.Adj (u c) w}, ∀ hz : z ∈ Gu.verts,
              Gu.coe.IsSink ⟨z, hz⟩ → T'.coe.IsSink z.1 := by
        intro c
        obtain ⟨Gu, hru, hGu_bal, hGu_sink⟩ := hSubtree_bal (u c) (hψu c)
        rw [hφu c] at hGu_bal
        exact ⟨Gu, hru, hGu_bal, hGu_sink⟩
      choose Gu hru hGu_bal hGu_sink using hex_Gu
      obtain ⟨G', hrG', hG'_broom, hG'_sink⟩ :=
        exists_broom_by_stems hT'_arb hm_pos hC hC_ncard u hcu Gu hru hGu_bal hGu_sink
      let B : T.Subgraph :=
        { verts := {x : V | ∃ hxS : x ∈ S', ⟨x, hxS⟩ ∈ G'.verts}
          Adj := fun x y ↦ ∃ (hxS : x ∈ S') (hyS : y ∈ S'), G'.Adj ⟨x, hxS⟩ ⟨y, hyS⟩
          adj_sub := fun ⟨_, _, h⟩ ↦ T'.adj_sub (G'.adj_sub h)
          head_vert := fun ⟨hxS, _, h⟩ ↦ ⟨hxS, G'.head_vert h⟩
          tail_vert := fun ⟨_, hyS, h⟩ ↦ ⟨hyS, G'.tail_vert h⟩ }
      have hrB : r ∈ B.verts := ⟨hr_S', hrG'⟩
      let isoB : B.coe.Iso G'.coe :=
        { toEquiv :=
            { toFun := fun z ↦ ⟨⟨z.1, z.2.choose⟩, z.2.choose_spec⟩
              invFun := fun w ↦ ⟨w.1.1, w.1.2, w.2⟩
              left_inv := fun z ↦ by ext; rfl
              right_inv := fun w ↦ by ext; rfl }
          map_rel_iff' := by
            intro a b
            exact ⟨fun h ↦ ⟨a.2.choose, b.2.choose, h⟩,
              fun h ↦ by rcases h with ⟨_, _, h⟩; exact h⟩ }
      have hroot_isoB : isoB ⟨r, hrB⟩ = ⟨⟨r, hr_S'⟩, hrG'⟩ := by ext; rfl
      refine ⟨B, hrB, ?_, fun x hx hsx ↦ ?_⟩
      · apply IsBroom.of_iso isoB
        dsimp only [m] at hG'_broom
        rwa [hroot_isoB]
      · have hsG' : G'.coe.IsSink ⟨⟨x, hx.choose⟩, hx.choose_spec⟩ := fun w hw ↦
          hsx (isoB.symm w) ⟨hx.choose, w.1.2, hw⟩
        exact (hT'_sink_iff ⟨x, hx.choose⟩).mp (hG'_sink ⟨x, hx.choose⟩ hx.choose_spec hsG')

end BroomFromDegrees

end Papers.arxiv_2505_21367
