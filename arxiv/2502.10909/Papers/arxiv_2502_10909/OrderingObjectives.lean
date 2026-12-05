module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Tanmay
   Inamdar, Saket Saurabh, "Exponential-Time Approximation (Schemes) for Vertex-Ordering
   Problems", arXiv:2502.10909, https://arxiv.org/abs/2502.10909. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10909.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cutwidth, Optimal Linear Arrangement, and Directed Pathwidth Objectives

This module defines the remaining vertex-ordering objectives from `arXiv:2502.10909`
(Sections 1–2): Directed Cutwidth (`dcwCost`, `wdcwCost`, `optDCW`, `optWDCW`),
Directed Optimal Linear Arrangement (`dolaCost`, `wdolaCost`, `optDOLA`, `optWDOLA`),
Directed Pathwidth (`dpwCost`, `optDPW`, `prefDPWCost`), and Undirected Optimal Linear
Arrangement (`olaCost`, `wolaCost`, `optOLA`, `optWOLA`), together with their subgraph
monotonicity, concatenation, pigeonhole, and reversal-averaging lemmas.
-/

public section

namespace Papers.arxiv_2502_10909

open Finset

/-- Local decidability instance for adjacency in `inducedDigraph`. -/
local instance instDecRelInducedObj {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    (S : Finset V) : DecidableRel (inducedDigraph G S).Adj := decRelInduced G S

/-- Local decidability instance for adjacency in `complDigraph`. -/
local instance instDecRelComplObj {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    (L : Finset V) : DecidableRel (complDigraph G L).Adj := decRelCompl G L

section DirectedObjectives

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Directed Cutwidth -/

/-- Weighted directed cutwidth of ordering `π`: `max_{i ∈ [n - 1]} w(cut_π^i)`. -/
def wdcwCost (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) (π : VertexOrdering V) : ℕ :=
  Finset.univ.sup fun i : Fin (Fintype.card V - 1) ↦
    weightedDirectedCut G w (prefixSet π (i.val + 1))

theorem wdcwCost_eq_sup (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (π : VertexOrdering V) :
    wdcwCost G w π =
      Finset.univ.sup fun i : Fin (Fintype.card V - 1) ↦
        weightedDirectedCut G w (prefixSet π (i.val + 1)) := by
  simp [wdcwCost]

/-- Unweighted directed cutwidth of ordering `π`. -/
def dcwCost (G : Digraph V) [DecidableRel G.Adj] (π : VertexOrdering V) : ℕ :=
  Finset.univ.sup fun i : Fin (Fintype.card V - 1) ↦
    directedCutCard G (prefixSet π (i.val + 1))

theorem wdcwCost_one (G : Digraph V) [DecidableRel G.Adj] (π : VertexOrdering V) :
    wdcwCost G (fun _ _ ↦ 1) π = dcwCost G π := by
  simp [wdcwCost, dcwCost, weightedDirectedCut_one]

/-- Optimal weighted directed cutwidth of `G`. -/
noncomputable def optWDCW (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) : ℕ :=
  sInf {c : ℕ | ∃ π : VertexOrdering V, wdcwCost G w π = c}

/-- Optimal unweighted directed cutwidth of `G`. -/
noncomputable def optDCW (G : Digraph V) [DecidableRel G.Adj] : ℕ :=
  optWDCW G (fun _ _ ↦ 1)

theorem optDCW_eq_optWDCW (G : Digraph V) [DecidableRel G.Adj] :
    optDCW G = optWDCW G (fun _ _ ↦ 1) := by
  simp [optDCW]

theorem optWDCW_le (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) (π : VertexOrdering V) :
    optWDCW G w ≤ wdcwCost G w π :=
  Nat.sInf_le ⟨π, rfl⟩

theorem optDCW_le (G : Digraph V) [DecidableRel G.Adj] (π : VertexOrdering V) :
    optDCW G ≤ dcwCost G π := by
  simpa [optDCW, wdcwCost_one] using optWDCW_le G (fun _ _ ↦ 1) π

theorem exists_optWDCW (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    ∃ π : VertexOrdering V, wdcwCost G w π = optWDCW G w := by
  obtain ⟨π⟩ := (Fintype.truncEquivFin V).nonempty
  exact Nat.sInf_mem (s := {c : ℕ | ∃ π : VertexOrdering V, wdcwCost G w π = c})
    ⟨wdcwCost G w π, π, rfl⟩

theorem exists_optDCW (G : Digraph V) [DecidableRel G.Adj] :
    ∃ π : VertexOrdering V, dcwCost G π = optDCW G := by
  simpa [optDCW, wdcwCost_one] using exists_optWDCW G (fun _ _ ↦ 1)

/-- For `1 ≤ k ≤ n - 1`, `optWDKMC G w k ≤ optWDCW G w`. -/
theorem optWDKMC_le_optWDCW (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    optWDKMC G w k ≤ optWDCW G w := by
  obtain ⟨π, hπ⟩ := exists_optWDCW G w
  rw [← hπ]
  have hk_le : k ≤ Fintype.card V := by omega
  have hcard : (prefixSet π k).card = k := card_prefixSet π hk_le
  refine (optWDKMC_le G w hcard).trans ?_
  have hlt : k - 1 < Fintype.card V - 1 := by omega
  have hsup := Finset.le_sup (s := Finset.univ)
    (f := fun i : Fin (Fintype.card V - 1) ↦ weightedDirectedCut G w (prefixSet π (i.val + 1)))
    (Finset.mem_univ (⟨k - 1, hlt⟩ : Fin (Fintype.card V - 1)))
  have hadd : k - 1 + 1 = k := by omega
  simpa [wdcwCost, hadd] using hsup

/-- Subgraph monotonicity for weighted directed cutwidth: `optWDCW G[S] ≤ optWDCW G`. -/
theorem optWDCW_induced_le (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) (S : Finset V) :
    optWDCW (inducedDigraph G S) (fun u v ↦ w u.1 v.1) ≤ optWDCW G w := by
  obtain ⟨π, hπ⟩ := exists_optWDCW G w
  rw [← hπ]
  let πS := restrictOrdering π S
  refine (optWDCW_le _ _ πS).trans ?_
  rw [wdcwCost]
  refine Finset.sup_le fun i _ ↦ ?_
  have hi_lt : i.val < Fintype.card {v : V // v ∈ S} - 1 := i.isLt
  let lastV : {v : V // v ∈ S} := πS.symm ⟨i.val, by omega⟩
  have hlast_lt : (π lastV.1).val + 1 < Fintype.card V := by
    let nextV : {v : V // v ∈ S} := πS.symm ⟨i.val + 1, by omega⟩
    have hltS : πS lastV < πS nextV := by simp [lastV, nextV, Fin.lt_def]
    have hltV : π lastV.1 < π nextV.1 := (restrictOrdering_lt_iff π S lastV nextV).mp hltS
    have hbd := (π nextV.1).isLt
    have := Fin.lt_def.mp hltV
    omega
  let j : Fin (Fintype.card V - 1) := ⟨(π lastV.1).val, by omega⟩
  refine le_trans ?_ (Finset.le_sup (s := Finset.univ)
    (f := fun t : Fin (Fintype.card V - 1) ↦ weightedDirectedCut G w (prefixSet π (t.val + 1)))
    (Finset.mem_univ j))
  let f : ({v : V // v ∈ S} × {v : V // v ∈ S}) → (V × V) := fun e ↦ (e.1.1, e.2.1)
  have hfinj : Function.Injective f := fun a b h ↦
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  rw [weightedDirectedCut_eq_sum, weightedDirectedCut_eq_sum]
  rw [← Finset.sum_image (f := fun e : V × V ↦ w e.1 e.2) (g := f) (fun _ _ _ _ h ↦ hfinj h)]
  refine Finset.sum_le_sum_of_subset ?_
  intro e he
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
  simp only [mem_directedCutArcs, Digraph.induce_adj, mem_prefixSet, not_lt] at huv ⊢
  have hu_gt : π lastV.1 < π u.1 := by
    apply (restrictOrdering_lt_iff π S lastV u).mp
    change πS lastV < πS u
    exact Fin.lt_def.mpr (by simp only [lastV, Equiv.apply_symm_apply]; omega)
  have hv_le : π v.1 ≤ π lastV.1 := by
    by_contra hlt
    have hgt : π lastV.1 < π v.1 := lt_of_not_ge hlt
    have hgtS : πS lastV < πS v := (restrictOrdering_lt_iff π S lastV v).mpr hgt
    have hgtS' : i.val < (πS v).val := by simpa [lastV, Fin.lt_def] using hgtS
    omega
  refine ⟨huv.1, ?_, ?_⟩
  · have := Fin.lt_def.mp hu_gt; simp only [j, f]; omega
  · have := Fin.le_def.mp hv_le; simp only [j, f]; omega

theorem optWDCW_compl_le (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) (L : Finset V) :
    optWDCW (complDigraph G L) (fun u v ↦ w u.1 v.1) ≤ optWDCW G w := by
  have heq : optWDCW (complDigraph G L) (fun u v ↦ w u.1 v.1) =
      optWDCW (inducedDigraph G Lᶜ) (fun u v ↦ w u.1 v.1) := by
    let e : {v : V // v ∉ L} ≃ {v : V // v ∈ Lᶜ} := Equiv.subtypeEquivRight fun v ↦ by simp
    have hcard : Fintype.card {v : V // v ∉ L} = Fintype.card {v : V // v ∈ Lᶜ} :=
      Fintype.card_congr e
    unfold optWDCW
    congr 1
    ext c
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨π, rfl⟩
      refine ⟨e.symm.trans (π.trans (finCongr hcard)), ?_⟩
      unfold wdcwCost
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
      · let i' : Fin (Fintype.card {v : V // v ∉ L} - 1) := ⟨i.val, by omega⟩
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i'))
        rw [weightedDirectedCut_eq_sum, weightedDirectedCut_eq_sum]
        refine le_of_eq (Finset.sum_bij (fun p _ ↦ (e.symm p.1, e.symm p.2))
          (fun p hp ↦ ?_) (fun a _ b _ h ↦ Prod.ext (e.symm.injective (congrArg Prod.fst h))
            (e.symm.injective (congrArg Prod.snd h)))
          (fun p hp ↦ ⟨(e p.1, e p.2), ?_, by simp⟩) (fun _ _ ↦ rfl))
        · simp only [mem_directedCutArcs, Digraph.induce_adj, mem_prefixSet] at hp ⊢
          simpa [i', e] using hp
        · simp only [mem_directedCutArcs, Digraph.induce_adj, mem_prefixSet] at hp ⊢
          simpa [i', e] using hp
      · let i' : Fin (Fintype.card {v : V // v ∈ Lᶜ} - 1) := ⟨i.val, by omega⟩
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i'))
        rw [weightedDirectedCut_eq_sum, weightedDirectedCut_eq_sum]
        refine le_of_eq (Finset.sum_bij (fun p _ ↦ (e p.1, e p.2))
          (fun p hp ↦ ?_) (fun a _ b _ h ↦ Prod.ext (e.injective (congrArg Prod.fst h))
            (e.injective (congrArg Prod.snd h)))
          (fun p hp ↦ ⟨(e.symm p.1, e.symm p.2), ?_, by simp⟩) (fun _ _ ↦ rfl))
        · simp only [mem_directedCutArcs, Digraph.induce_adj, mem_prefixSet] at hp ⊢
          simpa [i', e] using hp
        · simp only [mem_directedCutArcs, Digraph.induce_adj, mem_prefixSet] at hp ⊢
          simpa [i', e] using hp
    · rintro ⟨π, rfl⟩
      refine ⟨e.trans (π.trans (finCongr hcard.symm)), ?_⟩
      unfold wdcwCost
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
      · let i' : Fin (Fintype.card {v : V // v ∈ Lᶜ} - 1) := ⟨i.val, by omega⟩
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i'))
        rw [weightedDirectedCut_eq_sum, weightedDirectedCut_eq_sum]
        refine le_of_eq (Finset.sum_bij (fun p _ ↦ (e p.1, e p.2))
          (fun p hp ↦ ?_) (fun a _ b _ h ↦ Prod.ext (e.injective (congrArg Prod.fst h))
            (e.injective (congrArg Prod.snd h)))
          (fun p hp ↦ ⟨(e.symm p.1, e.symm p.2), ?_, by simp⟩) (fun _ _ ↦ rfl))
        · simp only [mem_directedCutArcs, Digraph.induce_adj, mem_prefixSet] at hp ⊢
          simpa [i', e] using hp
        · simp only [mem_directedCutArcs, Digraph.induce_adj, mem_prefixSet] at hp ⊢
          simpa [i', e] using hp
      · let i' : Fin (Fintype.card {v : V // v ∉ L} - 1) := ⟨i.val, by omega⟩
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i'))
        rw [weightedDirectedCut_eq_sum, weightedDirectedCut_eq_sum]
        refine le_of_eq (Finset.sum_bij (fun p _ ↦ (e.symm p.1, e.symm p.2))
          (fun p hp ↦ ?_) (fun a _ b _ h ↦ Prod.ext (e.symm.injective (congrArg Prod.fst h))
            (e.symm.injective (congrArg Prod.snd h)))
          (fun p hp ↦ ⟨(e p.1, e p.2), ?_, by simp⟩) (fun _ _ ↦ rfl))
        · simp only [mem_directedCutArcs, Digraph.induce_adj, mem_prefixSet] at hp ⊢
          simpa [i', e] using hp
        · simp only [mem_directedCutArcs, Digraph.induce_adj, mem_prefixSet] at hp ⊢
          simpa [i', e] using hp
  rw [heq]
  exact optWDCW_induced_le G w Lᶜ

/-- Concatenation bound for weighted directed cutwidth (Propositions 2 & 7). -/
theorem wdcwCost_concatOrdering_le (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) :
    wdcwCost G w (concatOrdering L πL πR) ≤
      max (wdcwCost (inducedDigraph G L) (fun u v ↦ w u.1 v.1) πL)
        (wdcwCost (complDigraph G L) (fun u v ↦ w u.1 v.1) πR) +
      weightedDirectedCut G w L := by
  rw [wdcwCost]
  refine Finset.sup_le fun i _ ↦ ?_
  set k := i.val + 1
  by_cases hlt : k < L.card
  · -- Cut falls strictly inside `L`.
    have hpre := prefixSet_concatOrdering_le L πL πR (le_of_lt hlt)
    let C1 := (directedCutArcs G (prefixSet (concatOrdering L πL πR) k)).filter fun e ↦ e.1 ∈ L
    let C2 := (directedCutArcs G (prefixSet (concatOrdering L πL πR) k)).filter fun e ↦ e.1 ∉ L
    have hsplit : directedCutArcs G (prefixSet (concatOrdering L πL πR) k) = C1 ∪ C2 := by
      ext e; simp [C1, C2]; tauto
    have hdisj : Disjoint C1 C2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [weightedDirectedCut_eq_sum, hsplit, Finset.sum_union hdisj]
    have hC2 : ∑ e ∈ C2, w e.1 e.2 ≤ weightedDirectedCut G w L := by
      rw [weightedDirectedCut_eq_sum]
      refine Finset.sum_le_sum_of_subset fun e he ↦ ?_
      simp only [C2, Finset.mem_filter, mem_directedCutArcs, hpre, Finset.mem_map,
        Function.Embedding.coeFn_mk, Subtype.exists] at he ⊢
      rcases he with ⟨⟨hadj, _, w', hw', _, heq⟩, hu⟩
      exact ⟨hadj, hu, heq ▸ hw'⟩
    have hC1 : ∑ e ∈ C1, w e.1 e.2 ≤
        wdcwCost (inducedDigraph G L) (fun u v ↦ w u.1 v.1) πL := by
      have hiL : i.val < Fintype.card {v : V // v ∈ L} - 1 := by
        rw [Fintype.card_coe]; omega
      refine le_trans ?_ (Finset.le_sup (s := Finset.univ)
        (f := fun t : Fin (Fintype.card {v : V // v ∈ L} - 1) ↦
          weightedDirectedCut (inducedDigraph G L) (fun u v ↦ w u.1 v.1) (prefixSet πL (t.val + 1)))
        (Finset.mem_univ ⟨i.val, hiL⟩))
      rw [weightedDirectedCut_eq_sum]
      refine le_of_eq (Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_)
        (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (congrArg Prod.snd h)))
        (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
      · simp only [mem_directedCutArcs, Digraph.induce_adj, mem_prefixSet] at he
        simp only [C1, Finset.mem_filter, mem_directedCutArcs, hpre, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists, mem_prefixSet, e.1.2, and_true]
        refine ⟨he.1, ?_, e.2.1, e.2.2, he.2.2, rfl⟩
        rintro ⟨w', hw', hwlt, hweq⟩
        have heq : (⟨w', hw'⟩ : {x : V // x ∈ L}) = e.1 := Subtype.ext hweq
        exact he.2.1 (heq ▸ hwlt)
      · simp only [C1, Finset.mem_filter, mem_directedCutArcs, hpre, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists, mem_prefixSet] at he
        rcases he with ⟨⟨hadj, hu_not, v', hv', hvlt, hveq⟩, huL⟩
        refine ⟨(⟨e.1, huL⟩, ⟨v', hv'⟩), ?_, Prod.ext rfl hveq⟩
        simp only [mem_directedCutArcs, Digraph.induce_adj, mem_prefixSet]
        exact ⟨hveq ▸ hadj, fun h ↦ hu_not ⟨e.1, huL, h, rfl⟩, hvlt⟩
    exact Nat.add_le_add (hC1.trans (le_max_left _ _)) hC2
  · by_cases heq : k = L.card
    · -- Cut falls exactly between `L` and `Lᶜ`.
      rw [heq, prefixSet_concatOrdering_eq_card]
      exact Nat.le_add_left _ _
    · -- Cut falls strictly inside `Lᶜ`.
      have hgt : L.card < k := by omega
      have hpre := prefixSet_concatOrdering_gt L πL πR (le_of_lt hgt)
      let C1 := (directedCutArcs G (prefixSet (concatOrdering L πL πR) k)).filter fun e ↦ e.2 ∉ L
      let C2 := (directedCutArcs G (prefixSet (concatOrdering L πL πR) k)).filter fun e ↦ e.2 ∈ L
      have hsplit : directedCutArcs G (prefixSet (concatOrdering L πL πR) k) = C1 ∪ C2 := by
        ext e; simp [C1, C2]; tauto
      have hdisj : Disjoint C1 C2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
      rw [weightedDirectedCut_eq_sum, hsplit, Finset.sum_union hdisj]
      have hC2 : ∑ e ∈ C2, w e.1 e.2 ≤ weightedDirectedCut G w L := by
        rw [weightedDirectedCut_eq_sum]
        refine Finset.sum_le_sum_of_subset fun e he ↦ ?_
        simp only [C2, Finset.mem_filter, mem_directedCutArcs, hpre, Finset.mem_union] at he ⊢
        exact ⟨he.1.1, fun huL ↦ he.1.2.1 (Or.inl huL), he.2⟩
      have hC1 : ∑ e ∈ C1, w e.1 e.2 ≤
          wdcwCost (complDigraph G L) (fun u v ↦ w u.1 v.1) πR := by
        have hiR : k - L.card - 1 < Fintype.card {v : V // v ∉ L} - 1 := by
          have hcardR : Fintype.card {v : V // v ∉ L} = Fintype.card V - L.card := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe]
          have := i.isLt
          omega
        refine le_trans ?_ (Finset.le_sup (s := Finset.univ)
          (f := fun t : Fin (Fintype.card {v : V // v ∉ L} - 1) ↦
            weightedDirectedCut (complDigraph G L) (fun u v ↦ w u.1 v.1)
              (prefixSet πR (t.val + 1)))
          (Finset.mem_univ ⟨k - L.card - 1, hiR⟩))
        have hsub : k - L.card - 1 + 1 = k - L.card := by omega
        rw [hsub, weightedDirectedCut_eq_sum]
        refine le_of_eq (Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_)
          (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
            (Subtype.ext (congrArg Prod.snd h)))
          (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
        · simp only [mem_directedCutArcs, Digraph.induce_adj, mem_prefixSet] at he
          simp only [C1, Finset.mem_filter, mem_directedCutArcs, hpre, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_prefixSet,
            e.2.2, not_false_eq_true, and_true]
          refine ⟨he.1, ?_, Or.inr ⟨e.2.1, e.2.2, he.2.2, rfl⟩⟩
          rintro (huL | ⟨u', hu', hult, hueq⟩)
          · exact e.1.2 huL
          · have heq : (⟨u', hu'⟩ : {x : V // x ∉ L}) = e.1 := Subtype.ext hueq
            exact he.2.1 (heq ▸ hult)
        · simp only [C1, Finset.mem_filter, mem_directedCutArcs, hpre, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_prefixSet] at he
          rcases he with ⟨⟨hadj, hu_not, hv_mem⟩, hvL⟩
          have huL : e.1 ∉ L := fun h ↦ hu_not (Or.inl h)
          rcases hv_mem with hvL' | ⟨v', hv', hvlt, hveq⟩
          · exact (hvL hvL').elim
          · refine ⟨(⟨e.1, huL⟩, ⟨v', hv'⟩), ?_, Prod.ext rfl hveq⟩
            simp only [mem_directedCutArcs, Digraph.induce_adj, mem_prefixSet]
            exact ⟨hveq ▸ hadj, fun h ↦ hu_not (Or.inr ⟨e.1, huL, h, rfl⟩), hvlt⟩
      exact Nat.add_le_add (hC1.trans (le_max_right _ _)) hC2

/-! ### Directed Optimal Linear Arrangement -/

/-- Weighted Directed Optimal Linear Arrangement cost of ordering `π`:
`∑_{i ∈ [n - 1]} w(cut_π^i)`. -/
def wdolaCost (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) (π : VertexOrdering V) : ℕ :=
  ∑ i : Fin (Fintype.card V - 1), weightedDirectedCut G w (prefixSet π (i.val + 1))

theorem wdolaCost_eq_sum (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (π : VertexOrdering V) :
    wdolaCost G w π =
      ∑ i : Fin (Fintype.card V - 1), weightedDirectedCut G w (prefixSet π (i.val + 1)) := by
  simp [wdolaCost]

/-- Unweighted Directed Optimal Linear Arrangement cost of ordering `π`. -/
def dolaCost (G : Digraph V) [DecidableRel G.Adj] (π : VertexOrdering V) : ℕ :=
  ∑ i : Fin (Fintype.card V - 1), directedCutCard G (prefixSet π (i.val + 1))

theorem wdolaCost_one (G : Digraph V) [DecidableRel G.Adj] (π : VertexOrdering V) :
    wdolaCost G (fun _ _ ↦ 1) π = dolaCost G π := by
  simp [wdolaCost, dolaCost, weightedDirectedCut_one]

/-- Optimal weighted DOLA value of `G`. -/
noncomputable def optWDOLA (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) : ℕ :=
  sInf {c : ℕ | ∃ π : VertexOrdering V, wdolaCost G w π = c}

/-- Optimal unweighted DOLA value of `G`. -/
noncomputable def optDOLA (G : Digraph V) [DecidableRel G.Adj] : ℕ :=
  optWDOLA G (fun _ _ ↦ 1)

theorem optDOLA_eq_optWDOLA (G : Digraph V) [DecidableRel G.Adj] :
    optDOLA G = optWDOLA G (fun _ _ ↦ 1) := by
  simp [optDOLA]

theorem optWDOLA_le (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) (π : VertexOrdering V) :
    optWDOLA G w ≤ wdolaCost G w π :=
  Nat.sInf_le ⟨π, rfl⟩

theorem optDOLA_le (G : Digraph V) [DecidableRel G.Adj] (π : VertexOrdering V) :
    optDOLA G ≤ dolaCost G π := by
  simpa [optDOLA, wdolaCost_one] using optWDOLA_le G (fun _ _ ↦ 1) π

theorem exists_optWDOLA (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    ∃ π : VertexOrdering V, wdolaCost G w π = optWDOLA G w := by
  obtain ⟨π⟩ := (Fintype.truncEquivFin V).nonempty
  exact Nat.sInf_mem (s := {c : ℕ | ∃ π : VertexOrdering V, wdolaCost G w π = c})
    ⟨wdolaCost G w π, π, rfl⟩

theorem exists_optDOLA (G : Digraph V) [DecidableRel G.Adj] :
    ∃ π : VertexOrdering V, dolaCost G π = optDOLA G := by
  simpa [optDOLA, wdolaCost_one] using exists_optWDOLA G (fun _ _ ↦ 1)

/-- Equivalence between sum of cut weights and sum of weighted stretches of backward arcs
(`main.tex`, Section 1). -/
theorem wdolaCost_eq_sum_stretch (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (π : VertexOrdering V) :
    wdolaCost G w π = ∑ e ∈ backwardArcs G π, w e.1 e.2 * ((π e.1).val - (π e.2).val) := by
  rw [wdolaCost]
  have h1 : ∀ i : Fin (Fintype.card V - 1),
      weightedDirectedCut G w (prefixSet π (i.val + 1)) =
        ∑ e ∈ backwardArcs G π,
          if (π e.2).val ≤ i.val ∧ i.val < (π e.1).val then w e.1 e.2 else 0 := by
    intro i
    rw [weightedDirectedCut_eq_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext ⟨u, v⟩
    simp only [mem_directedCutArcs, mem_prefixSet, Finset.mem_filter, mem_backwardArcs,
      Fin.lt_def, not_lt]
    constructor
    · rintro ⟨hadj, hu, hv⟩
      exact ⟨⟨hadj, by omega⟩, by omega, by omega⟩
    · rintro ⟨⟨hadj, _⟩, hv, hu⟩
      exact ⟨hadj, by omega, by omega⟩
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  simp only [mem_backwardArcs, Fin.lt_def] at he
  have hcard : (Finset.univ.filter fun i : Fin (Fintype.card V - 1) ↦
      (π e.2).val ≤ i.val ∧ i.val < (π e.1).val).card =
      (Finset.Ico (π e.2).val (π e.1).val).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr hi
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hlt : m < Fintype.card V - 1 := by
        have := (π e.1).isLt; omega
      exact ⟨⟨m, hlt⟩, by simp [hm], rfl⟩
  rw [hcard, Nat.card_Ico]

/-- Subgraph additivity lower bound for weighted DOLA:
`optWDOLA G[L] + optWDOLA G[Lᶜ] ≤ optWDOLA G`. -/
theorem optWDOLA_induced_add_compl_le (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (L : Finset V) :
    optWDOLA (inducedDigraph G L) (fun u v ↦ w u.1 v.1) +
      optWDOLA (complDigraph G L) (fun u v ↦ w u.1 v.1) ≤ optWDOLA G w := by
  obtain ⟨π, hπ⟩ := exists_optWDOLA G w
  rw [← hπ, wdolaCost_eq_sum_stretch]
  refine (Nat.add_le_add (optWDOLA_le _ _ (restrictOrdering π L))
    (optWDOLA_le _ _ (restrictComplOrdering π L))).trans ?_
  rw [wdolaCost_eq_sum_stretch, wdolaCost_eq_sum_stretch]
  let B_L := (backwardArcs G π).filter fun e ↦ e.1 ∈ L ∧ e.2 ∈ L
  let B_R := (backwardArcs G π).filter fun e ↦ e.1 ∉ L ∧ e.2 ∉ L
  have hL : ∑ e ∈ backwardArcs (inducedDigraph G L) (restrictOrdering π L),
        w e.1.1 e.2.1 * ((restrictOrdering π L e.1).val - (restrictOrdering π L e.2).val) ≤
      ∑ e ∈ B_L, w e.1 e.2 * ((π e.1).val - (π e.2).val) := by
    have heq : ∑ e ∈ B_L, w e.1 e.2 * ((π e.1).val - (π e.2).val) =
        ∑ e ∈ backwardArcs (inducedDigraph G L) (restrictOrdering π L),
          w e.1.1 e.2.1 * ((π e.1.1).val - (π e.2.1).val) := by
      refine (Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_)
        (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (congrArg Prod.snd h)))
        (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
      · simp only [mem_backwardArcs, Digraph.induce_adj] at he
        simp only [B_L, Finset.mem_filter, mem_backwardArcs, e.1.2, e.2.2, and_self, and_true]
        exact ⟨he.1, (restrictOrdering_lt_iff π L e.2 e.1).mp he.2⟩
      · simp only [B_L, Finset.mem_filter, mem_backwardArcs] at he
        refine ⟨(⟨e.1, he.2.1⟩, ⟨e.2, he.2.2⟩), ?_, rfl⟩
        simp only [mem_backwardArcs, Digraph.induce_adj]
        exact ⟨he.1.1, (restrictOrdering_lt_iff π L ⟨e.2, he.2.2⟩ ⟨e.1, he.2.1⟩).mpr he.1.2⟩
    rw [heq]
    refine Finset.sum_le_sum fun e he ↦ ?_
    simp only [mem_backwardArcs] at he
    exact Nat.mul_le_mul_left _
      (restrictOrdering_sub_le π L ((restrictOrdering_lt_iff π L e.2 e.1).mp he.2))
  have hR : ∑ e ∈ backwardArcs (complDigraph G L) (restrictComplOrdering π L),
        w e.1.1 e.2.1 * ((restrictComplOrdering π L e.1).val -
          (restrictComplOrdering π L e.2).val) ≤
      ∑ e ∈ B_R, w e.1 e.2 * ((π e.1).val - (π e.2).val) := by
    have heq : ∑ e ∈ B_R, w e.1 e.2 * ((π e.1).val - (π e.2).val) =
        ∑ e ∈ backwardArcs (complDigraph G L) (restrictComplOrdering π L),
          w e.1.1 e.2.1 * ((π e.1.1).val - (π e.2.1).val) := by
      refine (Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_)
        (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (congrArg Prod.snd h)))
        (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
      · simp only [mem_backwardArcs, Digraph.induce_adj] at he
        simp only [B_R, Finset.mem_filter, mem_backwardArcs, e.1.2, e.2.2, not_false_eq_true,
          and_self, and_true]
        exact ⟨he.1, (restrictComplOrdering_lt_iff π L e.2 e.1).mp he.2⟩
      · simp only [B_R, Finset.mem_filter, mem_backwardArcs] at he
        refine ⟨(⟨e.1, he.2.1⟩, ⟨e.2, he.2.2⟩), ?_, rfl⟩
        simp only [mem_backwardArcs, Digraph.induce_adj]
        exact ⟨he.1.1, (restrictComplOrdering_lt_iff π L ⟨e.2, he.2.2⟩ ⟨e.1, he.2.1⟩).mpr he.1.2⟩
    rw [heq]
    refine Finset.sum_le_sum fun e he ↦ ?_
    simp only [mem_backwardArcs] at he
    exact Nat.mul_le_mul_left _
      (restrictComplOrdering_sub_le π L ((restrictComplOrdering_lt_iff π L e.2 e.1).mp he.2))
  refine (Nat.add_le_add hL hR).trans ?_
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1)]
  exact Finset.sum_le_sum_of_subset (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))

/-- Concatenation upper bound for weighted DOLA: every backward arc crossing from `Lᶜ` to `L` has
stretch at most `n - 1`. -/
theorem wdolaCost_concatOrdering_le (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) :
    wdolaCost G w (concatOrdering L πL πR) ≤
      wdolaCost (inducedDigraph G L) (fun u v ↦ w u.1 v.1) πL +
      wdolaCost (complDigraph G L) (fun u v ↦ w u.1 v.1) πR +
      (Fintype.card V - 1) * weightedDirectedCut G w L := by
  let π := concatOrdering L πL πR
  rw [wdolaCost_eq_sum_stretch, wdolaCost_eq_sum_stretch, wdolaCost_eq_sum_stretch]
  let A_L := (backwardArcs G π).filter fun e ↦ e.1 ∈ L ∧ e.2 ∈ L
  let A_R := (backwardArcs G π).filter fun e ↦ e.1 ∉ L ∧ e.2 ∉ L
  let A_C := (backwardArcs G π).filter fun e ↦ e.1 ∉ L ∧ e.2 ∈ L
  have hpart : backwardArcs G π = A_L ∪ A_R ∪ A_C := by
    ext ⟨u, v⟩
    simp only [A_L, A_R, A_C, Finset.mem_union, Finset.mem_filter, mem_backwardArcs]
    constructor
    · intro h
      by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
      · exact Or.inl (Or.inl ⟨h, hu, hv⟩)
      · exact (lt_asymm h.2 (concatOrdering_lt_of_mem_notMem L πL πR hu hv)).elim
      · exact Or.inr ⟨h, hu, hv⟩
      · exact Or.inl (Or.inr ⟨h, hu, hv⟩)
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
  have hd1 : Disjoint A_L A_R :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
  have hd2 : Disjoint (A_L ∪ A_R) A_C := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 h2.2⟩
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
  have hL : ∑ e ∈ A_L, w e.1 e.2 * ((π e.1).val - (π e.2).val) =
      ∑ e ∈ backwardArcs (inducedDigraph G L) πL,
        w e.1.1 e.2.1 * ((πL e.1).val - (πL e.2).val) := by
    refine (Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_)
      (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))
      (fun e he ↦ ?_) (fun e _ ↦ ?_)).symm
    · simp only [mem_backwardArcs, Digraph.induce_adj] at he
      simp only [A_L, Finset.mem_filter, mem_backwardArcs, e.1.2, e.2.2, and_self, and_true]
      refine ⟨he.1, ?_⟩
      rw [Fin.lt_def, concatOrdering_val_of_mem L πL πR e.2.2,
        concatOrdering_val_of_mem L πL πR e.1.2]
      exact Fin.lt_def.mp he.2
    · simp only [A_L, Finset.mem_filter, mem_backwardArcs] at he
      refine ⟨(⟨e.1, he.2.1⟩, ⟨e.2, he.2.2⟩), ?_, rfl⟩
      simp only [mem_backwardArcs, Digraph.induce_adj]
      refine ⟨he.1.1, ?_⟩
      have hlt := Fin.lt_def.mp he.1.2
      rw [concatOrdering_val_of_mem L πL πR he.2.2,
        concatOrdering_val_of_mem L πL πR he.2.1] at hlt
      exact Fin.lt_def.mpr hlt
    · rw [concatOrdering_val_of_mem L πL πR e.1.2, concatOrdering_val_of_mem L πL πR e.2.2]
  have hR : ∑ e ∈ A_R, w e.1 e.2 * ((π e.1).val - (π e.2).val) =
      ∑ e ∈ backwardArcs (complDigraph G L) πR, w e.1.1 e.2.1 * ((πR e.1).val - (πR e.2).val) := by
    refine (Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_)
      (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))
      (fun e he ↦ ?_) (fun e _ ↦ ?_)).symm
    · simp only [mem_backwardArcs, Digraph.induce_adj] at he
      simp only [A_R, Finset.mem_filter, mem_backwardArcs, e.1.2, e.2.2, not_false_eq_true,
        and_self, and_true]
      refine ⟨he.1, ?_⟩
      rw [Fin.lt_def, concatOrdering_val_of_notMem L πL πR e.2.2,
        concatOrdering_val_of_notMem L πL πR e.1.2]
      simp only [Subtype.coe_eta]
      have := Fin.lt_def.mp he.2
      omega
    · simp only [A_R, Finset.mem_filter, mem_backwardArcs] at he
      refine ⟨(⟨e.1, he.2.1⟩, ⟨e.2, he.2.2⟩), ?_, rfl⟩
      simp only [mem_backwardArcs, Digraph.induce_adj]
      refine ⟨he.1.1, ?_⟩
      have hlt := Fin.lt_def.mp he.1.2
      rw [concatOrdering_val_of_notMem L πL πR he.2.2,
        concatOrdering_val_of_notMem L πL πR he.2.1] at hlt
      exact Fin.lt_def.mpr (by omega)
    · rw [concatOrdering_val_of_notMem L πL πR e.1.2, concatOrdering_val_of_notMem L πL πR e.2.2]
      simp only [Subtype.coe_eta]
      congr 1; omega
  have hAC : A_C = directedCutArcs G L := by
    ext ⟨u, v⟩
    simp only [A_C, Finset.mem_filter, mem_backwardArcs, mem_directedCutArcs]
    exact ⟨fun ⟨⟨hadj, _⟩, hu, hv⟩ ↦ ⟨hadj, hu, hv⟩,
      fun ⟨hadj, hu, hv⟩ ↦ ⟨⟨hadj, concatOrdering_lt_of_mem_notMem L πL πR hv hu⟩, hu, hv⟩⟩
  have hC : ∑ e ∈ A_C, w e.1 e.2 * ((π e.1).val - (π e.2).val) ≤
      (Fintype.card V - 1) * weightedDirectedCut G w L := by
    rw [hAC, weightedDirectedCut_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [mul_comm (Fintype.card V - 1)]
    have hlt := (π e.1).isLt
    exact Nat.mul_le_mul_left _ (by omega)
  rw [hL, hR]
  exact Nat.add_le_add_left hC _

/-- Pigeonhole principle for weighted DOLA cuts over any range `K ⊆ [1, n - 1]`:
if `m ≤ optWDKMC G w k` for every `k ∈ K`, then `K.card * m ≤ optWDOLA G w`. -/
theorem pigeonhole_optWDKMC_le_optWDOLA (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k ∧ k ≤ Fintype.card V - 1)
    {m : ℕ} (hm : ∀ k ∈ K, m ≤ optWDKMC G w k) :
    K.card * m ≤ optWDOLA G w := by
  by_cases hne : K.Nonempty
  · obtain ⟨k0, hk0⟩ := hne
    have hk0' := hK k0 hk0
    obtain ⟨π, hπ⟩ := exists_optWDOLA G w
    rw [← hπ, wdolaCost]
    let f : ℕ → Fin (Fintype.card V - 1) := fun k ↦
      if hk : 1 ≤ k ∧ k ≤ Fintype.card V - 1 then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩
    have hfinj : Set.InjOn f (K : Set ℕ) := by
      intro a ha b hb hab
      have ha' := hK a ha
      have hb' := hK b hb
      simp only [f, dite_eq_left ha', dite_eq_left hb', Fin.mk.injEq] at hab
      omega
    calc K.card * m
        = ∑ _k ∈ K, m := by simp
      _ ≤ ∑ k ∈ K, weightedDirectedCut G w (prefixSet π ((f k).val + 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' := hK k hk
          have hval : (f k).val + 1 = k := by simp only [f, dite_eq_left hk']; omega
          rw [hval]
          exact (hm k hk).trans (optWDKMC_le G w (card_prefixSet π (by omega)))
      _ = ∑ i ∈ K.image f, weightedDirectedCut G w (prefixSet π (i.val + 1)) := by
          rw [Finset.sum_image hfinj]
      _ ≤ ∑ i : Fin (Fintype.card V - 1), weightedDirectedCut G w (prefixSet π (i.val + 1)) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-! ### Directed Pathwidth -/

/-- The directed pathwidth boundary of a prefix `L`: vertices in `L` having an in-neighbor
outside `L`. -/
def dpwBoundary (G : Digraph V) [DecidableRel G.Adj] (L : Finset V) : Finset V :=
  L.filter fun v ↦ ∃ u ∉ L, G.Adj u v

@[simp]
theorem mem_dpwBoundary (G : Digraph V) [DecidableRel G.Adj] {L : Finset V} {v : V} :
    v ∈ dpwBoundary G L ↔ v ∈ L ∧ ∃ u ∉ L, G.Adj u v := by
  simp [dpwBoundary]

/-- Directed pathwidth of ordering `π` (`main.tex`, Section 1). -/
def dpwCost (G : Digraph V) [DecidableRel G.Adj] (π : VertexOrdering V) : ℕ :=
  Finset.univ.sup fun i : Fin (Fintype.card V - 1) ↦
    (dpwBoundary G (prefixSet π (i.val + 1))).card

theorem dpwCost_eq_sup (G : Digraph V) [DecidableRel G.Adj] (π : VertexOrdering V) :
    dpwCost G π =
      Finset.univ.sup fun i : Fin (Fintype.card V - 1) ↦
        (dpwBoundary G (prefixSet π (i.val + 1))).card := by
  simp [dpwCost]

/-- Optimal directed pathwidth of `G`. -/
noncomputable def optDPW (G : Digraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {c : ℕ | ∃ π : VertexOrdering V, dpwCost G π = c}

theorem optDPW_le (G : Digraph V) [DecidableRel G.Adj] (π : VertexOrdering V) :
    optDPW G ≤ dpwCost G π :=
  Nat.sInf_le ⟨π, rfl⟩

theorem exists_optDPW (G : Digraph V) [DecidableRel G.Adj] :
    ∃ π : VertexOrdering V, dpwCost G π = optDPW G := by
  obtain ⟨π⟩ := (Fintype.truncEquivFin V).nonempty
  exact Nat.sInf_mem (s := {c : ℕ | ∃ π : VertexOrdering V, dpwCost G π = c})
    ⟨dpwCost G π, π, rfl⟩

/-- Prefix directed-pathwidth cost of a subset `L` equipped with an ordering `πL` of `L`:
the maximum over `1 ≤ j ≤ |L|` of `|dpwBoundary G (prefixSet πL j)|` (measured in the full
graph `G`). -/
def prefDPWCost (G : Digraph V) [DecidableRel G.Adj] (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L}) : ℕ :=
  (Finset.range L.card).sup fun j ↦
    (dpwBoundary G ((prefixSet πL (j + 1)).map ⟨Subtype.val, Subtype.val_injective⟩)).card

theorem prefDPWCost_eq_sup (G : Digraph V) [DecidableRel G.Adj] (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L}) :
    prefDPWCost G L πL =
      (Finset.range L.card).sup fun j ↦
        (dpwBoundary G ((prefixSet πL (j + 1)).map ⟨Subtype.val, Subtype.val_injective⟩)).card := by
  simp [prefDPWCost]

/-- Optimal prefix directed-pathwidth cost over all subsets of size `s` and their orderings. -/
noncomputable def optPrefDPW (G : Digraph V) [DecidableRel G.Adj] (s : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ (L : Finset V) (πL : VertexOrdering {v : V // v ∈ L}),
    L.card = s ∧ prefDPWCost G L πL = c}

theorem optDPW_induced_le (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) :
    optDPW (inducedDigraph G S) ≤ optDPW G := by
  obtain ⟨π, hπ⟩ := exists_optDPW G
  rw [← hπ]
  let πS := restrictOrdering π S
  refine (optDPW_le _ πS).trans ?_
  rw [dpwCost]
  refine Finset.sup_le fun i _ ↦ ?_
  have hi_lt : i.val < Fintype.card {v : V // v ∈ S} - 1 := i.isLt
  let lastV : {v : V // v ∈ S} := πS.symm ⟨i.val, by omega⟩
  have hlast_lt : (π lastV.1).val + 1 < Fintype.card V := by
    let nextV : {v : V // v ∈ S} := πS.symm ⟨i.val + 1, by omega⟩
    have hltS : πS lastV < πS nextV := Fin.lt_def.mpr (by simp [lastV, nextV])
    have hltV : π lastV.1 < π nextV.1 := (restrictOrdering_lt_iff π S lastV nextV).mp hltS
    have := (π nextV.1).isLt
    have := Fin.lt_def.mp hltV
    omega
  let j : Fin (Fintype.card V - 1) := ⟨(π lastV.1).val, by omega⟩
  refine le_trans ?_ (Finset.le_sup (s := Finset.univ)
    (f := fun t : Fin (Fintype.card V - 1) ↦ (dpwBoundary G (prefixSet π (t.val + 1))).card)
    (Finset.mem_univ j))
  refine Finset.card_le_card_of_injOn Subtype.val (fun v hv ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h)
  simp only [Finset.mem_coe, mem_dpwBoundary, mem_prefixSet, Digraph.induce_adj] at hv ⊢
  obtain ⟨hvlt, u, hu_not, hadj⟩ := hv
  have hv_le : π v.1 ≤ π lastV.1 := by
    by_contra hlt
    have hgtS : πS lastV < πS v := (restrictOrdering_lt_iff π S lastV v).mpr (lt_of_not_ge hlt)
    have hgtS' : i.val < (πS v).val := by
      simpa [lastV, Fin.lt_def] using hgtS
    omega
  have hu_gt : π lastV.1 < π u.1 := by
    apply (restrictOrdering_lt_iff π S lastV u).mp
    change πS lastV < πS u
    exact Fin.lt_def.mpr (by simp only [lastV, Equiv.apply_symm_apply]; omega)
  refine ⟨by have := Fin.le_def.mp hv_le; simp only [j]; omega, u.1, ?_, hadj⟩
  have := Fin.lt_def.mp hu_gt; simp only [j]; omega

theorem optDPW_compl_le (G : Digraph V) [DecidableRel G.Adj] (L : Finset V) :
    optDPW (complDigraph G L) ≤ optDPW G := by
  have heq : optDPW (complDigraph G L) = optDPW (inducedDigraph G Lᶜ) := by
    let e : {v : V // v ∉ L} ≃ {v : V // v ∈ Lᶜ} := Equiv.subtypeEquivRight fun v ↦ by simp
    have hcard : Fintype.card {v : V // v ∉ L} = Fintype.card {v : V // v ∈ Lᶜ} :=
      Fintype.card_congr e
    unfold optDPW
    congr 1
    ext c
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨π, rfl⟩
      refine ⟨e.symm.trans (π.trans (finCongr hcard)), ?_⟩
      unfold dpwCost
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
      · let i' : Fin (Fintype.card {v : V // v ∉ L} - 1) := ⟨i.val, by omega⟩
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i'))
        refine Finset.card_le_card_of_injOn e.symm (fun v hv ↦ ?_)
          (fun _ _ _ _ h ↦ e.symm.injective h)
        simp only [Finset.mem_coe, mem_dpwBoundary, mem_prefixSet, Digraph.induce_adj] at hv ⊢
        obtain ⟨h1, u, h2, h3⟩ := hv
        exact ⟨by simpa [i', e] using h1, e.symm u, by simpa [i', e] using h2, h3⟩
      · let i' : Fin (Fintype.card {v : V // v ∈ Lᶜ} - 1) := ⟨i.val, by omega⟩
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i'))
        refine Finset.card_le_card_of_injOn e (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        simp only [Finset.mem_coe, mem_dpwBoundary, mem_prefixSet, Digraph.induce_adj] at hv ⊢
        obtain ⟨h1, u, h2, h3⟩ := hv
        exact ⟨by simpa [i', e] using h1, e u, by simpa [i', e] using h2, h3⟩
    · rintro ⟨π, rfl⟩
      refine ⟨e.trans (π.trans (finCongr hcard.symm)), ?_⟩
      unfold dpwCost
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
      · let i' : Fin (Fintype.card {v : V // v ∈ Lᶜ} - 1) := ⟨i.val, by omega⟩
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i'))
        refine Finset.card_le_card_of_injOn e (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        simp only [Finset.mem_coe, mem_dpwBoundary, mem_prefixSet, Digraph.induce_adj] at hv ⊢
        obtain ⟨h1, u, h2, h3⟩ := hv
        exact ⟨by simpa [i', e] using h1, e u, by simpa [i', e] using h2, h3⟩
      · let i' : Fin (Fintype.card {v : V // v ∉ L} - 1) := ⟨i.val, by omega⟩
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i'))
        refine Finset.card_le_card_of_injOn e.symm (fun v hv ↦ ?_)
          (fun _ _ _ _ h ↦ e.symm.injective h)
        simp only [Finset.mem_coe, mem_dpwBoundary, mem_prefixSet, Digraph.induce_adj] at hv ⊢
        obtain ⟨h1, u, h2, h3⟩ := hv
        exact ⟨by simpa [i', e] using h1, e.symm u, by simpa [i', e] using h2, h3⟩
  rw [heq]
  exact optDPW_induced_le G Lᶜ

/-- Every prefix of an optimal ordering has `prefDPWCost ≤ optDPW`. -/
theorem exists_prefDPWCost_le_optDPW (G : Digraph V) [DecidableRel G.Adj]
    {s : ℕ} (hs : s ≤ Fintype.card V) :
    ∃ (L : Finset V) (πL : VertexOrdering {v : V // v ∈ L}),
      L.card = s ∧ prefDPWCost G L πL ≤ optDPW G := by
  obtain ⟨π, hπ⟩ := exists_optDPW G
  let L := prefixSet π s
  let πL := restrictOrdering π L
  refine ⟨L, πL, card_prefixSet π hs, ?_⟩
  rw [← hπ, prefDPWCost]
  refine Finset.sup_le fun j hj ↦ ?_
  have hj_lt : j < s := by simpa [L, card_prefixSet π hs] using Finset.mem_range.mp hj
  have hcardL : Fintype.card {x : V // x ∈ L} = s := by
    rw [Fintype.card_coe, card_prefixSet π hs]
  by_cases hfull : j + 1 = Fintype.card V
  · -- When `j + 1 = n`, the prefix is all of `V`, so its boundary is empty.
    have huniv : (prefixSet πL (j + 1)).map ⟨Subtype.val, Subtype.val_injective⟩ = Finset.univ := by
      ext v
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_prefixSet,
        Finset.mem_univ, iff_true]
      have hvL : v ∈ L := by simp [L, mem_prefixSet]; have := (π v).isLt; omega
      refine ⟨v, hvL, ?_, rfl⟩
      have hbd := (πL ⟨v, hvL⟩).isLt
      omega
    rw [huniv]
    have hempty : dpwBoundary G (Finset.univ : Finset V) = ∅ := by
      ext v; simp [mem_dpwBoundary]
    simp [hempty]
  · have hjm : j < Fintype.card V - 1 := by omega
    have hpre_eq : (prefixSet πL (j + 1)).map ⟨Subtype.val, Subtype.val_injective⟩ =
        prefixSet π (j + 1) := by
      have hcard_eq : ((prefixSet πL (j + 1)).map ⟨Subtype.val, Subtype.val_injective⟩).card =
          (prefixSet π (j + 1)).card := by
        rw [Finset.card_map, card_prefixSet πL (by omega), card_prefixSet π (by omega)]
      refine Finset.eq_of_subset_of_card_le ?_ hcard_eq.ge
      intro v hv
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_prefixSet] at hv ⊢
      obtain ⟨w, hwL, hwlt, rfl⟩ := hv
      -- Since `πL` is order-preserving on `prefixSet π s`, the `j + 1` smallest elements of `L`
      -- are precisely the elements with `(π w).val < j + 1`.
      by_contra hge
      push Not at hge
      have hsub : prefixSet π (j + 1) ⊆
          (prefixSet πL (πL ⟨w, hwL⟩).val).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro x hx
        rw [mem_prefixSet] at hx
        have hxL : x ∈ L := by rw [mem_prefixSet]; omega
        refine Finset.mem_map.mpr ⟨⟨x, hxL⟩, ?_, rfl⟩
        rw [mem_prefixSet]
        exact Fin.lt_def.mp ((restrictOrdering_lt_iff π L ⟨x, hxL⟩ ⟨w, hwL⟩).mpr
          (Fin.lt_def.mpr (by dsimp only; omega)))
      have hcard_lt := Finset.card_le_card hsub
      rw [Finset.card_map, card_prefixSet π (by omega),
        card_prefixSet πL (le_of_lt (πL ⟨w, hwL⟩).isLt)] at hcard_lt
      omega
    rw [hpre_eq]
    have hsup := Finset.le_sup (s := Finset.univ)
      (f := fun t : Fin (Fintype.card V - 1) ↦ (dpwBoundary G (prefixSet π (t.val + 1))).card)
      (Finset.mem_univ (⟨j, hjm⟩ : Fin (Fintype.card V - 1)))
    simpa [dpwCost] using hsup

/-- Concatenation upper bound for Directed Pathwidth (Theorem 2). -/
theorem dpwCost_concatOrdering_le (G : Digraph V) [DecidableRel G.Adj] (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) :
    dpwCost G (concatOrdering L πL πR) ≤
      prefDPWCost G L πL + dpwCost (complDigraph G L) πR := by
  rw [dpwCost]
  refine Finset.sup_le fun i _ ↦ ?_
  set k := i.val + 1
  by_cases hle : k ≤ L.card
  · rw [prefixSet_concatOrdering_le L πL πR hle]
    have hmem : i.val ∈ Finset.range L.card := Finset.mem_range.mpr (by omega)
    exact (Finset.le_sup (f := fun j ↦
      (dpwBoundary G ((prefixSet πL (j + 1)).map ⟨Subtype.val, Subtype.val_injective⟩)).card)
      hmem).trans (Nat.le_add_right _ _)
  · have hgt : L.card < k := by omega
    rw [prefixSet_concatOrdering_gt L πL πR (le_of_lt hgt)]
    set P := L ∪ (prefixSet πR (k - L.card)).map ⟨Subtype.val, Subtype.val_injective⟩
    let B1 := (dpwBoundary G P).filter fun v ↦ v ∈ L
    let B2 := (dpwBoundary G P).filter fun v ↦ v ∉ L
    have hsplit : dpwBoundary G P = B1 ∪ B2 := by
      ext v
      simp only [B1, B2, Finset.mem_union, Finset.mem_filter]
      by_cases hv : v ∈ L <;> simp [hv]
    rw [hsplit]
    refine (Finset.card_union_le B1 B2).trans (Nat.add_le_add ?_ ?_)
    · -- Every `v ∈ B1` lies in `L` and has an in-neighbor outside `P ⊇ L`.
      by_cases hL0 : L.card = 0
      · have hLempty : L = ∅ := Finset.card_eq_zero.mp hL0
        have hB1 : B1 = ∅ := by ext v; simp [B1, hLempty]
        simp [hB1]
      · have hmem : L.card - 1 ∈ Finset.range L.card := Finset.mem_range.mpr (by omega)
        have hL_eq :
            (prefixSet πL (L.card - 1 + 1)).map ⟨Subtype.val, Subtype.val_injective⟩ = L := by
          ext v
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_prefixSet]
          constructor
          · rintro ⟨w, hw, _, rfl⟩; exact hw
          · intro hv
            refine ⟨v, hv, ?_, rfl⟩
            have hbd := (πL ⟨v, hv⟩).isLt
            have hcardL : Fintype.card {x : V // x ∈ L} = L.card := Fintype.card_coe L
            omega
        have hsub : B1 ⊆ dpwBoundary G L := by
          intro v hv
          simp only [B1, Finset.mem_filter, mem_dpwBoundary] at hv ⊢
          obtain ⟨⟨_, u, huP, hadj⟩, hvL⟩ := hv
          exact ⟨hvL, u, fun huL ↦ huP (Finset.mem_union_left _ huL), hadj⟩
        calc B1.card
            ≤ (dpwBoundary G L).card := Finset.card_le_card hsub
          _ = (dpwBoundary G ((prefixSet πL (L.card - 1 + 1)).map
                ⟨Subtype.val, Subtype.val_injective⟩)).card := by rw [hL_eq]
          _ ≤ prefDPWCost G L πL :=
              Finset.le_sup (f := fun j ↦
                (dpwBoundary G ((prefixSet πL (j + 1)).map
                  ⟨Subtype.val, Subtype.val_injective⟩)).card) hmem
    · -- Every `v ∈ B2` lies in `prefixSet πR (k - |L|)` with an in-neighbor outside it.
      have hcardR : Fintype.card {v : V // v ∉ L} = Fintype.card V - L.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      have hiR : k - L.card - 1 < Fintype.card {v : V // v ∉ L} - 1 := by
        have := i.isLt
        omega
      refine le_trans ?_ (Finset.le_sup (s := Finset.univ)
        (f := fun t : Fin (Fintype.card {v : V // v ∉ L} - 1) ↦
          (dpwBoundary (complDigraph G L) (prefixSet πR (t.val + 1))).card)
        (Finset.mem_univ ⟨k - L.card - 1, hiR⟩))
      have hsub : k - L.card - 1 + 1 = k - L.card := by omega
      rw [hsub]
      have hB2_sub : B2 ⊆
          (dpwBoundary (complDigraph G L) (prefixSet πR (k - L.card))).map
            ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro v hv
        simp only [B2, Finset.mem_filter, mem_dpwBoundary] at hv
        obtain ⟨⟨hvP, u, huP, hadj⟩, hvL⟩ := hv
        have hv_pre : v ∈ (prefixSet πR (k - L.card)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          rcases Finset.mem_union.mp hvP with h | h
          · exact (hvL h).elim
          · exact h
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_prefixSet]
          at hv_pre
        obtain ⟨w, hwL, hwlt, rfl⟩ := hv_pre
        refine Finset.mem_map.mpr ⟨⟨w, hwL⟩, ?_, rfl⟩
        simp only [mem_dpwBoundary, mem_prefixSet, Digraph.induce_adj]
        have huL : u ∉ L := fun h ↦ huP (Finset.mem_union_left _ h)
        refine ⟨hwlt, ⟨u, huL⟩, ?_, hadj⟩
        intro hult
        exact huP (Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨⟨u, huL⟩, by simpa using hult, rfl⟩))
      calc B2.card
          ≤ ((dpwBoundary (complDigraph G L) (prefixSet πR (k - L.card))).map
              ⟨Subtype.val, Subtype.val_injective⟩).card := Finset.card_le_card hB2_sub
        _ = (dpwBoundary (complDigraph G L) (prefixSet πR (k - L.card))).card :=
            Finset.card_map _

end DirectedObjectives

/-! ## Undirected Cuts and Optimal Linear Arrangement -/

section UndirectedProblems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bidirect an undirected `SimpleGraph` into a symmetric `Digraph`. Every undirected edge
crossing between `L` and `Lᶜ` corresponds to exactly one directed arc from `Lᶜ` to `L`. -/
def bidirect (G : SimpleGraph V) : Digraph V where
  Adj u v := G.Adj u v

omit [Fintype V] [DecidableEq V] in
theorem bidirect_adj (G : SimpleGraph V) (u v : V) :
    (bidirect G).Adj u v ↔ G.Adj u v := by
  simp [bidirect]

/-- Computable decidability of adjacency in `bidirect G`. -/
@[instance_reducible]
def decRelBidirect (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (bidirect G).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v))

/-- Local decidability instance for adjacency in `bidirect`. -/
local instance instDecidableRelBidirect (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (bidirect G).Adj :=
  decRelBidirect G

/-- Weighted undirected cut weight of `L : Finset V` for a symmetric edge-weight function `w`.
Defined as the sum over ordered pairs `(u, v)` with `G.Adj u v`, `u ∉ L`, `v ∈ L`, so each
crossing undirected edge `{u, v}` is counted exactly once. -/
def weightedUndirectedCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (L : Finset V) : ℕ :=
  weightedDirectedCut (bidirect G) w L

theorem weightedUndirectedCut_eq_directed (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (L : Finset V) :
    weightedUndirectedCut G w L = weightedDirectedCut (bidirect G) w L := by
  simp [weightedUndirectedCut]

/-- Unweighted undirected cut size of `L : Finset V`. -/
def undirectedCutCard (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) : ℕ :=
  directedCutCard (bidirect G) L

theorem weightedUndirectedCut_one (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) :
    weightedUndirectedCut G (fun _ _ ↦ 1) L = undirectedCutCard G L :=
  weightedDirectedCut_one (bidirect G) L

/-- Symmetry of undirected cuts: `weightedUndirectedCut G w Lᶜ = weightedUndirectedCut G w L`
when `w` is symmetric. -/
theorem weightedUndirectedCut_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℕ} (hw : ∀ u v, w u v = w v u) (L : Finset V) :
    weightedUndirectedCut G w Lᶜ = weightedUndirectedCut G w L := by
  unfold weightedUndirectedCut
  rw [weightedDirectedCut_eq_sum, weightedDirectedCut_eq_sum]
  refine Finset.sum_bij (fun e _ ↦ (e.2, e.1)) (fun e he ↦ ?_)
    (fun a _ b _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun e he ↦ ⟨(e.2, e.1), ?_, rfl⟩) (fun e _ ↦ hw e.1 e.2)
  · rw [mem_directedCutArcs] at he ⊢
    simp only [Finset.mem_compl, not_not] at he
    exact ⟨(G.adj_comm _ _).mp he.1, he.2.2, he.2.1⟩
  · rw [mem_directedCutArcs] at he ⊢
    simp only [Finset.mem_compl, not_not]
    exact ⟨(G.adj_comm _ _).mp he.1, he.2.2, he.2.1⟩

/-- Minimum weighted undirected `(k, n - k)`-cut value. -/
noncomputable def optWMKC (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℕ) (k : ℕ) : ℕ :=
  optWDKMC (bidirect G) w k

theorem optWMKC_eq_optWDKMC (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℕ) (k : ℕ) :
    optWMKC G w k = optWDKMC (bidirect G) w k := by
  simp [optWMKC]

/-- Minimum unweighted undirected `(k, n - k)`-cut value. -/
noncomputable def optMKC (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  optDKMC (bidirect G) k

theorem optMKC_eq_optDKMC (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    optMKC G k = optDKMC (bidirect G) k := by
  simp [optMKC]

theorem optWMKC_le (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    {L : Finset V} {k : ℕ} (hL : L.card = k) :
    optWMKC G w k ≤ weightedUndirectedCut G w L :=
  optWDKMC_le (bidirect G) w hL

theorem optWMKC_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℕ} (hw : ∀ u v, w u v = w v u) {k : ℕ} (hk : k ≤ Fintype.card V) :
    optWMKC G w (Fintype.card V - k) = optWMKC G w k := by
  have h1 : optWMKC G w (Fintype.card V - k) ≤ optWMKC G w k := by
    obtain ⟨L, hLcard, hLopt⟩ := exists_optWDKMC (bidirect G) w hk
    have hcompl_card : Lᶜ.card = Fintype.card V - k := by
      have := Finset.card_add_card_compl L; omega
    calc optWMKC G w (Fintype.card V - k)
        ≤ weightedUndirectedCut G w Lᶜ := optWMKC_le G w hcompl_card
      _ = weightedUndirectedCut G w L := weightedUndirectedCut_compl G hw L
      _ = optWMKC G w k := hLopt
  have h2 : optWMKC G w k ≤ optWMKC G w (Fintype.card V - k) := by
    obtain ⟨L, hLcard, hLopt⟩ := exists_optWDKMC (bidirect G) w (Nat.sub_le (Fintype.card V) k)
    have hcompl_card : Lᶜ.card = k := by
      have := Finset.card_add_card_compl L; omega
    calc optWMKC G w k
        ≤ weightedUndirectedCut G w Lᶜ := optWMKC_le G w hcompl_card
      _ = weightedUndirectedCut G w L := weightedUndirectedCut_compl G hw L
      _ = optWMKC G w (Fintype.card V - k) := hLopt
  exact le_antisymm h1 h2

/-- Weighted undirected Optimal Linear Arrangement cost: `∑_{i ∈ [n - 1]} w(cut_π^i)`. -/
def wolaCost (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℕ) (π : VertexOrdering V) : ℕ :=
  wdolaCost (bidirect G) w π

theorem wolaCost_eq_wdolaCost (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (π : VertexOrdering V) :
    wolaCost G w π = wdolaCost (bidirect G) w π := by
  simp [wolaCost]

/-- Unweighted undirected Optimal Linear Arrangement cost. -/
def olaCost (G : SimpleGraph V) [DecidableRel G.Adj] (π : VertexOrdering V) : ℕ :=
  dolaCost (bidirect G) π

theorem olaCost_eq_dolaCost (G : SimpleGraph V) [DecidableRel G.Adj] (π : VertexOrdering V) :
    olaCost G π = dolaCost (bidirect G) π := by
  simp [olaCost]

theorem wolaCost_one (G : SimpleGraph V) [DecidableRel G.Adj] (π : VertexOrdering V) :
    wolaCost G (fun _ _ ↦ 1) π = olaCost G π :=
  wdolaCost_one (bidirect G) π

/-- Optimal weighted undirected OLA value of `G`. -/
noncomputable def optWOLA (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℕ) : ℕ :=
  optWDOLA (bidirect G) w

theorem optWOLA_eq_optWDOLA (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    optWOLA G w = optWDOLA (bidirect G) w := by
  simp [optWOLA]

/-- Optimal unweighted undirected OLA value of `G`. -/
noncomputable def optOLA (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  optDOLA (bidirect G)

theorem optOLA_eq_optDOLA (G : SimpleGraph V) [DecidableRel G.Adj] :
    optOLA G = optDOLA (bidirect G) := by
  simp [optOLA]

theorem optWOLA_le (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (π : VertexOrdering V) : optWOLA G w ≤ wolaCost G w π :=
  optWDOLA_le (bidirect G) w π

theorem optOLA_le (G : SimpleGraph V) [DecidableRel G.Adj] (π : VertexOrdering V) :
    optOLA G ≤ olaCost G π :=
  optDOLA_le (bidirect G) π

theorem exists_optWOLA (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    ∃ π : VertexOrdering V, wolaCost G w π = optWOLA G w :=
  exists_optWDOLA (bidirect G) w

theorem exists_optOLA (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ π : VertexOrdering V, olaCost G π = optOLA G :=
  exists_optDOLA (bidirect G)

theorem optWOLA_induced_add_compl_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (L : Finset V) :
    optWDOLA (inducedDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1) +
      optWDOLA (complDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1) ≤ optWOLA G w :=
  optWDOLA_induced_add_compl_le (bidirect G) w L

theorem pigeonhole_optWMKC_le_optWOLA (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k ∧ k ≤ Fintype.card V - 1)
    {m : ℕ} (hm : ∀ k ∈ K, m ≤ optWMKC G w k) :
    K.card * m ≤ optWOLA G w :=
  pigeonhole_optWDKMC_le_optWDOLA (bidirect G) w K hK hm

/-- Reversing an ordering preserves `wdolaCost` for any symmetric digraph and symmetric weights. -/
theorem wdolaCost_reverseOrdering_of_symm (H : Digraph V) [DecidableRel H.Adj]
    (hH : ∀ u v, H.Adj u v → H.Adj v u)
    {w : V → V → ℕ} (hw : ∀ u v, w u v = w v u) (π : VertexOrdering V) :
    wdolaCost H w (reverseOrdering π) = wdolaCost H w π := by
  rw [wdolaCost_eq_sum_stretch, wdolaCost_eq_sum_stretch]
  refine Finset.sum_bij (fun e _ ↦ (e.2, e.1)) (fun e he ↦ ?_)
    (fun a _ b _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun e he ↦ ⟨(e.2, e.1), ?_, rfl⟩) (fun e he ↦ ?_)
  · rw [mem_backwardArcs] at he ⊢
    rcases he with ⟨hadj, hlt⟩
    rw [Fin.lt_def, reverseOrdering_val, reverseOrdering_val] at hlt
    have h1 := (π e.1).isLt; have h2 := (π e.2).isLt
    exact ⟨hH _ _ hadj, Fin.lt_def.mpr (by dsimp only; omega)⟩
  · rw [mem_backwardArcs] at he ⊢
    rcases he with ⟨hadj, hlt⟩
    rw [Fin.lt_def] at hlt
    have h1 := (π e.1).isLt; have h2 := (π e.2).isLt
    refine ⟨hH _ _ hadj, Fin.lt_def.mpr ?_⟩
    dsimp only
    rw [reverseOrdering_val, reverseOrdering_val]
    omega
  · rw [mem_backwardArcs] at he
    have hlt := Fin.lt_def.mp he.2
    rw [reverseOrdering_val, reverseOrdering_val] at hlt ⊢
    have h1 := (π e.1).isLt; have h2 := (π e.2).isLt
    rw [hw e.1 e.2]
    dsimp only
    congr 1; omega

/-- Reversing an ordering preserves `wolaCost` for symmetric weights `w`. -/
theorem wolaCost_reverseOrdering (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℕ} (hw : ∀ u v, w u v = w v u) (π : VertexOrdering V) :
    wolaCost G w (reverseOrdering π) = wolaCost G w π :=
  wdolaCost_reverseOrdering_of_symm (bidirect G) (fun _ _ h ↦ (G.adj_comm _ _).mp h) hw π

/-- The left-side contribution of a crossing edge `(u, v)` (`u ∉ L`, `v ∈ L`) to its stretch
under `πL` (distance from `v` to the right boundary of `L`). -/
def leftCrossStretch (L : Finset V) (πL : VertexOrdering {v : V // v ∈ L}) (v : V) : ℕ :=
  if hv : v ∈ L then L.card - 1 - (πL ⟨v, hv⟩).val else 0

/-- The right-side contribution of a crossing edge `(u, v)` (`u ∉ L`, `v ∈ L`) to its stretch
under `πR` (distance from `u` to the right boundary of `L`). -/
def rightCrossStretch (L : Finset V) (πR : VertexOrdering {v : V // v ∉ L}) (u : V) : ℕ :=
  if hu : u ∉ L then (πR ⟨u, hu⟩).val + 1 else 0

/-- Exact decomposition of `wolaCost` under `concatOrdering`: internal OLA costs of `G[L]` and
`G[Lᶜ]` plus the exact sum of left-side and right-side cross-edge stretches. -/
theorem wolaCost_concatOrdering (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) :
    wolaCost G w (concatOrdering L πL πR) =
      wdolaCost (inducedDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1) πL +
      wdolaCost (complDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1) πR +
      (∑ e ∈ directedCutArcs (bidirect G) L, w e.1 e.2 * leftCrossStretch L πL e.2) +
      (∑ e ∈ directedCutArcs (bidirect G) L, w e.1 e.2 * rightCrossStretch L πR e.1) := by
  let π := concatOrdering L πL πR
  unfold wolaCost
  rw [wdolaCost_eq_sum_stretch, wdolaCost_eq_sum_stretch, wdolaCost_eq_sum_stretch]
  let A_L := (backwardArcs (bidirect G) π).filter fun e ↦ e.1 ∈ L ∧ e.2 ∈ L
  let A_R := (backwardArcs (bidirect G) π).filter fun e ↦ e.1 ∉ L ∧ e.2 ∉ L
  let A_C := (backwardArcs (bidirect G) π).filter fun e ↦ e.1 ∉ L ∧ e.2 ∈ L
  have hpart : backwardArcs (bidirect G) π = A_L ∪ A_R ∪ A_C := by
    ext ⟨u, v⟩
    simp only [A_L, A_R, A_C, Finset.mem_union, Finset.mem_filter, mem_backwardArcs]
    constructor
    · intro h
      by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
      · exact Or.inl (Or.inl ⟨h, hu, hv⟩)
      · exact (lt_asymm h.2 (concatOrdering_lt_of_mem_notMem L πL πR hu hv)).elim
      · exact Or.inr ⟨h, hu, hv⟩
      · exact Or.inl (Or.inr ⟨h, hu, hv⟩)
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
  have hd1 : Disjoint A_L A_R :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
  have hd2 : Disjoint (A_L ∪ A_R) A_C := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 h2.2⟩
  rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
  have hL : ∑ e ∈ A_L, w e.1 e.2 * ((π e.1).val - (π e.2).val) =
      ∑ e ∈ backwardArcs (inducedDigraph (bidirect G) L) πL,
        w e.1.1 e.2.1 * ((πL e.1).val - (πL e.2).val) := by
    refine (Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_)
      (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))
      (fun e he ↦ ?_) (fun e _ ↦ ?_)).symm
    · simp only [mem_backwardArcs, Digraph.induce_adj] at he
      simp only [A_L, Finset.mem_filter, mem_backwardArcs, e.1.2, e.2.2, and_self, and_true]
      refine ⟨he.1, ?_⟩
      rw [Fin.lt_def, concatOrdering_val_of_mem L πL πR e.2.2,
        concatOrdering_val_of_mem L πL πR e.1.2]
      exact Fin.lt_def.mp he.2
    · simp only [A_L, Finset.mem_filter, mem_backwardArcs] at he
      refine ⟨(⟨e.1, he.2.1⟩, ⟨e.2, he.2.2⟩), ?_, rfl⟩
      simp only [mem_backwardArcs, Digraph.induce_adj]
      refine ⟨he.1.1, ?_⟩
      have hlt := Fin.lt_def.mp he.1.2
      rw [concatOrdering_val_of_mem L πL πR he.2.2,
        concatOrdering_val_of_mem L πL πR he.2.1] at hlt
      exact Fin.lt_def.mpr hlt
    · rw [concatOrdering_val_of_mem L πL πR e.1.2, concatOrdering_val_of_mem L πL πR e.2.2]
  have hR : ∑ e ∈ A_R, w e.1 e.2 * ((π e.1).val - (π e.2).val) =
      ∑ e ∈ backwardArcs (complDigraph (bidirect G) L) πR,
        w e.1.1 e.2.1 * ((πR e.1).val - (πR e.2).val) := by
    refine (Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_)
      (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))
      (fun e he ↦ ?_) (fun e _ ↦ ?_)).symm
    · simp only [mem_backwardArcs, Digraph.induce_adj] at he
      simp only [A_R, Finset.mem_filter, mem_backwardArcs, e.1.2, e.2.2, not_false_eq_true,
        and_self, and_true]
      refine ⟨he.1, ?_⟩
      rw [Fin.lt_def, concatOrdering_val_of_notMem L πL πR e.2.2,
        concatOrdering_val_of_notMem L πL πR e.1.2]
      simp only [Subtype.coe_eta]
      have := Fin.lt_def.mp he.2
      omega
    · simp only [A_R, Finset.mem_filter, mem_backwardArcs] at he
      refine ⟨(⟨e.1, he.2.1⟩, ⟨e.2, he.2.2⟩), ?_, rfl⟩
      simp only [mem_backwardArcs, Digraph.induce_adj]
      refine ⟨he.1.1, ?_⟩
      have hlt := Fin.lt_def.mp he.1.2
      rw [concatOrdering_val_of_notMem L πL πR he.2.2,
        concatOrdering_val_of_notMem L πL πR he.2.1] at hlt
      exact Fin.lt_def.mpr (by omega)
    · rw [concatOrdering_val_of_notMem L πL πR e.1.2, concatOrdering_val_of_notMem L πL πR e.2.2]
      simp only [Subtype.coe_eta]
      congr 1; omega
  have hAC : A_C = directedCutArcs (bidirect G) L := by
    ext ⟨u, v⟩
    simp only [A_C, Finset.mem_filter, mem_backwardArcs, mem_directedCutArcs]
    exact ⟨fun ⟨⟨hadj, _⟩, hu, hv⟩ ↦ ⟨hadj, hu, hv⟩,
      fun ⟨hadj, hu, hv⟩ ↦ ⟨⟨hadj, concatOrdering_lt_of_mem_notMem L πL πR hv hu⟩, hu, hv⟩⟩
  have hC : ∑ e ∈ A_C, w e.1 e.2 * ((π e.1).val - (π e.2).val) =
      (∑ e ∈ directedCutArcs (bidirect G) L, w e.1 e.2 * leftCrossStretch L πL e.2) +
      (∑ e ∈ directedCutArcs (bidirect G) L, w e.1 e.2 * rightCrossStretch L πR e.1) := by
    rw [hAC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp only [mem_directedCutArcs] at he
    rw [concatOrdering_val_of_notMem L πL πR he.2.1, concatOrdering_val_of_mem L πL πR he.2.2,
      leftCrossStretch, dite_eq_left he.2.2, rightCrossStretch, dite_eq_left he.2.1, ← Nat.mul_add]
    have hltL : (πL ⟨e.2, he.2.2⟩).val < L.card := by
      simpa [Fintype.card_coe] using (πL ⟨e.2, he.2.2⟩).isLt
    congr 1; omega
  rw [hL, hR, hC]
  ring

omit [Fintype V] in
/-- Reversal averaging on `L`: summing `leftCrossStretch` over `πL` and `reverseOrdering πL`
equals `(|L| - 1)` per crossing edge. -/
theorem leftCrossStretch_add_reverse (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L}) {v : V} (hv : v ∈ L) :
    leftCrossStretch L πL v + leftCrossStretch L (reverseOrdering πL) v = L.card - 1 := by
  simp only [leftCrossStretch, dite_eq_left hv, reverseOrdering_val, Fintype.card_coe]
  have hlt : (πL ⟨v, hv⟩).val < L.card := by
    simpa [Fintype.card_coe] using (πL ⟨v, hv⟩).isLt
  omega

/-- Reversal averaging on `Lᶜ`: summing `rightCrossStretch` over `πR` and `reverseOrdering πR`
equals `(|Lᶜ| + 1)` per crossing edge. -/
theorem rightCrossStretch_add_reverse (L : Finset V)
    (πR : VertexOrdering {v : V // v ∉ L}) {u : V} (hu : u ∉ L) :
    rightCrossStretch L πR u + rightCrossStretch L (reverseOrdering πR) u =
      Fintype.card V - L.card + 1 := by
  have hcardR : Fintype.card {v : V // v ∉ L} = Fintype.card V - L.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hlt : (πR ⟨u, hu⟩).val < Fintype.card V - L.card := by
    have := (πR ⟨u, hu⟩).isLt; omega
  simp only [rightCrossStretch, dite_eq_left hu, reverseOrdering_val, hcardR]
  omega

/-- Reversal-averaging bound for undirected weighted OLA (Propositions 4 & 9, `main.tex` L672):
choosing the better of `{πL, rev πL}` and `{πR, rev πR}` achieves average cross-edge stretch
at most `n / 2` (stated in division-free integer form `2 * cost ≤ 2 * (left + right) + n * cut`). -/
theorem exists_optReverse_wolaCost_concatOrdering_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℕ} (hw : ∀ u v, w u v = w v u) (L : Finset V)
    (πL : VertexOrdering {v : V // v ∈ L})
    (πR : VertexOrdering {v : V // v ∉ L}) :
    ∃ revL revR : Bool,
      2 * wolaCost G w (concatOrdering L (optReverse revL πL) (optReverse revR πR)) ≤
        2 * (wdolaCost (inducedDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1) πL +
             wdolaCost (complDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1) πR) +
        Fintype.card V * weightedUndirectedCut G w L := by
  let SL (b : Bool) :=
    ∑ e ∈ directedCutArcs (bidirect G) L, w e.1 e.2 * leftCrossStretch L (optReverse b πL) e.2
  let SR (b : Bool) :=
    ∑ e ∈ directedCutArcs (bidirect G) L, w e.1 e.2 * rightCrossStretch L (optReverse b πR) e.1
  have hSL_sum : SL false + SL true = (L.card - 1) * weightedUndirectedCut G w L := by
    simp only [SL, optReverse_false, optReverse_true, ← Finset.sum_add_distrib,
      weightedUndirectedCut, weightedDirectedCut_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [← Nat.mul_add, leftCrossStretch_add_reverse L πL ((mem_directedCutArcs _).mp he).2.2,
      mul_comm]
  have hSR_sum : SR false + SR true =
      (Fintype.card V - L.card + 1) * weightedUndirectedCut G w L := by
    simp only [SR, optReverse_false, optReverse_true, ← Finset.sum_add_distrib,
      weightedUndirectedCut, weightedDirectedCut_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [← Nat.mul_add, rightCrossStretch_add_reverse L πR ((mem_directedCutArcs _).mp he).2.1,
      mul_comm]
  let revL : Bool := decide (SL true < SL false)
  let revR : Bool := decide (SR true < SR false)
  refine ⟨revL, revR, ?_⟩
  have hSL_le : 2 * SL revL ≤ (L.card - 1) * weightedUndirectedCut G w L := by
    dsimp only [revL]
    by_cases h : SL true < SL false
    · simp only [h, decide_true]; omega
    · simp only [h, decide_false]; omega
  have hSR_le : 2 * SR revR ≤ (Fintype.card V - L.card + 1) * weightedUndirectedCut G w L := by
    dsimp only [revR]
    by_cases h : SR true < SR false
    · simp only [h, decide_true]; omega
    · simp only [h, decide_false]; omega
  have hrevL_cost : wdolaCost (inducedDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1)
      (optReverse revL πL) =
      wdolaCost (inducedDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1) πL := by
    cases revL
    · rw [optReverse_false]
    · rw [optReverse_true]
      exact wdolaCost_reverseOrdering_of_symm (inducedDigraph (bidirect G) L)
        (fun u v h ↦ by
          rw [Digraph.induce_adj] at h ⊢
          exact (G.adj_comm _ _).mp h)
        (fun u v ↦ hw u.1 v.1) πL
  have hrevR_cost : wdolaCost (complDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1)
      (optReverse revR πR) =
      wdolaCost (complDigraph (bidirect G) L) (fun u v ↦ w u.1 v.1) πR := by
    cases revR
    · rw [optReverse_false]
    · rw [optReverse_true]
      exact wdolaCost_reverseOrdering_of_symm (complDigraph (bidirect G) L)
        (fun u v h ↦ by
          rw [Digraph.induce_adj] at h ⊢
          exact (G.adj_comm _ _).mp h)
        (fun u v ↦ hw u.1 v.1) πR
  rw [wolaCost_concatOrdering, hrevL_cost, hrevR_cost]
  by_cases hL0 : L.card = 0
  · have hLempty : L = ∅ := Finset.card_eq_zero.mp hL0
    have hcut0 : weightedUndirectedCut G w L = 0 := by
      rw [hLempty, weightedUndirectedCut, weightedDirectedCut_empty]
    have hSL0 : SL revL = 0 := by simp [SL, hLempty, directedCutArcs_empty]
    have hSR0 : SR revR = 0 := by simp [SR, hLempty, directedCutArcs_empty]
    change 2 * (_ + _ + SL revL + SR revR) ≤ _
    omega
  · have hLle : L.card ≤ Fintype.card V := Finset.card_le_univ L
    have hsum_card : (L.card - 1) + (Fintype.card V - L.card + 1) = Fintype.card V := by omega
    have hcomb : 2 * (SL revL + SR revR) ≤ Fintype.card V * weightedUndirectedCut G w L := by
      calc 2 * (SL revL + SR revR)
          = 2 * SL revL + 2 * SR revR := by ring
        _ ≤ (L.card - 1) * weightedUndirectedCut G w L +
            (Fintype.card V - L.card + 1) * weightedUndirectedCut G w L :=
            Nat.add_le_add hSL_le hSR_le
        _ = ((L.card - 1) + (Fintype.card V - L.card + 1)) * weightedUndirectedCut G w L := by
            ring
        _ = Fintype.card V * weightedUndirectedCut G w L := by rw [hsum_card]
    change 2 * (_ + _ + SL revL + SR revR) ≤ _
    omega

end UndirectedProblems

end Papers.arxiv_2502_10909
