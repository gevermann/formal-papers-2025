module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Chaplick, Grzegorz Gutowski, Tomasz
   Krawczyk, "A Note on the Complexity of Defensive Domination", arXiv:2504.14390,
   https://arxiv.org/abs/2504.14390, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.35. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14390.Defs

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Classical NP-Completeness and NP-Hardness of Defensive Domination Variants

Section 1 classical complexity results of *A Note on the Complexity of Defensive Domination*
(`arXiv:2504.14390`), proved under standard Lean axioms using upstream `Cslib.Complexity` carriers
(including `Cslib.Complexity.DominatingSet_npComplete`).

## Main results

* `dominatingSetAtMost_npComplete`: `DominatingSet` (size at most `ℓ ≥ 1`) is `NP`-complete
  (`defensive_domination.tex:157`, Garey–Johnson 1979).
* `kDefensiveDominatingSet_npComplete`: `k-DefensiveDominatingSet` is `NP`-complete for every fixed
  `k ≥ 1` (`defensive_domination.tex:176`, Farley–Proskurowski 2004).
* `defensiveDominatingSet_npHard`, `defensiveDominatingMultiset_npHard`: `DefensiveDominatingSet`
  and `DefensiveDominatingMultiset` are `NP`-hard (`defensive_domination.tex:177, 192`).
* `aDefensiveDominatingMultiset_npComplete`: `A-DefensiveDominatingMultiset` is `NP`-complete
  (`defensive_domination.tex:185`, Dereniowski–Gavenčiak–Kratochvíl 2019).
-/

public section

namespace Papers.arxiv_2504_14390

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. `DominatingSet` (size at most `ℓ ≥ 1`) is `NP`-complete -/

private def domYes : DominatingSetInstance := ⟨⟨[0], []⟩, 1⟩
private def domNo : DominatingSetInstance := ⟨⟨[0, 1], []⟩, 1⟩

private theorem domYes_mem : domYes ∈ dominatingSetAtMost :=
  ⟨le_rfl, Finset.univ, by rw [Finset.card_univ, domYes.graph.card_vertexSubtype]; decide,
    SimpleGraph.isDominatingSet_iff.mpr fun v => .inl (Finset.mem_coe.mpr (Finset.mem_univ v))⟩

private theorem domNo_not_mem : domNo ∉ dominatingSetAtMost := by
  rintro ⟨_, D, hcard, hdom⟩
  have hmem : ∀ (v : ℕ) (hv : v ∈ domNo.graph.vertices), ⟨v, hv⟩ ∈ D := fun v hv =>
    (SimpleGraph.isDominatingSet_iff.mp hdom ⟨v, hv⟩).elim id fun ⟨_, _, ha⟩ => by
      rw [Graph.induced_adj] at ha; simp [domNo, Graph.toSimpleGraph_adj] at ha
  have hv0 : (0 : ℕ) ∈ domNo.graph.vertices := by decide
  have hv1 : (1 : ℕ) ∈ domNo.graph.vertices := by decide
  have hne : (⟨0, hv0⟩ : {v // v ∈ domNo.graph.vertices}) ≠ ⟨1, hv1⟩ := fun e => by
    cases Subtype.mk.inj e
  have h2 := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h ▸ hmem 0 hv0)
      fun h => (Finset.mem_singleton.mp h) ▸ hmem 1 hv1)
  change D.card ≤ 1 at hcard; omega

/-- `dominatingSetAtMost` belongs to `NP` (`defensive_domination.tex:157`). -/
theorem dominatingSetAtMost_mem_NP : dominatingSetAtMost ∈ NP encDominatingSet := by
  let check : DominatingSetInstance × List ℕ → Bool := fun p =>
    decide (1 ≤ p.1.bound) && decide (p.2.length ≤ p.1.bound) &&
      DominatingSet.isDominating p.1.graph p.2
  have hmem := mem_NP_of_subsetWitness (enc := encDominatingSet) (encγ := encNat)
    (vs := fun x => x.graph.distinctVertices) (by fun_prop)
    (check := check) (by dsimp only [check]; fun_prop)
    (P := fun x S => 1 ≤ x.bound ∧ S.card ≤ x.bound ∧
      ∀ v ∈ x.graph.vertices, v ∈ S ∨ ∃ s ∈ S, x.graph.toSimpleGraph.Adj v s)
    fun x l hnd _ => by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq,
        DominatingSet.isDominating_eq_true_iff, List.toFinset_card_of_nodup hnd,
        List.mem_toFinset, and_assoc]
  convert hmem using 1
  ext x
  simp only [mem_dominatingSetAtMost_iff, Graph.mem_distinctVertices]
  constructor
  · rintro ⟨hb, D, hcard, hdom⟩
    refine ⟨D.map (.subtype _), fun v hv => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2, hb,
      (Finset.card_map _).trans_le hcard, fun v hv =>
        (SimpleGraph.isDominatingSet_iff.mp hdom ⟨v, hv⟩).imp (Finset.mem_map_of_mem _)
          fun ⟨s, hs, ha⟩ => ⟨s.1, Finset.mem_map_of_mem (.subtype _) hs, ha⟩⟩
  · rintro ⟨S, hSV, hb, hcard, hdom⟩
    refine ⟨hb, S.subtype (· ∈ x.graph.vertices), ?_,
      SimpleGraph.isDominatingSet_iff.mpr fun v => (hdom v.1 v.2).imp
        (fun h => Finset.mem_coe.mpr (Finset.mem_subtype.mpr h))
        fun ⟨s, hs, ha⟩ => ⟨⟨s, hSV s hs⟩, Finset.mem_coe.mpr (Finset.mem_subtype.mpr hs), ha⟩⟩
    rw [← Finset.card_map (.subtype _), Finset.subtype_map, Finset.filter_eq_self.mpr hSV]
    exact hcard

/-- `dominatingSetAtMost` is `NP`-hard via reduction from upstream
`Cslib.Complexity.DominatingSet`. -/
theorem dominatingSetAtMost_npHard : NPHard encDominatingSet dominatingSetAtMost := by
  refine DominatingSet_npComplete.2.trans ?_
  let f : DominatingSetInstance → DominatingSetInstance := fun x =>
    if x.bound = 0 then
      if x.graph.vertices.length = 0 then domYes else domNo
    else if x.bound ≤ x.graph.distinctVertices.length then x
    else domNo
  have hb := ComputableInPolyTime.unary_to_binary
  have hdv : ComputableInPolyTime (fun x : DominatingSetInstance => x.graph.distinctVertices.length)
      encDominatingSet encNat := hb.comp (by fun_prop)
  refine ⟨f, by dsimp only [f]; fun_prop, fun x => ?_⟩
  dsimp only [f]
  by_cases h0 : x.bound = 0
  · simp only [h0, ↓reduceIte]
    rcases x with ⟨G, ℓ⟩
    dsimp only at h0 ⊢; subst h0
    by_cases hemp : G.vertices.length = 0
    · have hnil : G.vertices = [] := List.eq_nil_of_length_eq_zero hemp
      simp only [hemp, ↓reduceIte, domYes_mem, iff_true, mem_DominatingSet_iff]
      exact ⟨∅, by simp, by simp [hnil], rfl⟩
    · simp only [hemp, ↓reduceIte, domNo_not_mem, iff_false, mem_DominatingSet_iff]
      rintro ⟨S, _, hdom, hcard⟩
      rw [Finset.card_eq_zero.mp hcard] at hdom
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil G.vertices (fun h => hemp (by simp [h]))
      simpa using hdom v hv
  · simp only [h0, ↓reduceIte]
    have hpos : 1 ≤ x.bound := by omega
    by_cases hle : x.bound ≤ x.graph.distinctVertices.length
    · simp only [hle, ↓reduceIte]
      rw [Graph.length_distinctVertices] at hle
      exact (mem_dominatingSetAtMost_iff_mem_DominatingSet hpos hle).symm
    · simp only [hle, ↓reduceIte, domNo_not_mem, iff_false]
      rcases x with ⟨G, ℓ⟩
      rw [mem_DominatingSet_iff_exists_card_le]
      rw [Graph.length_distinctVertices] at hle
      exact fun h => hle h.1

/-- `DominatingSet` (size at most `ℓ ≥ 1`) is `NP`-complete (`defensive_domination.tex:157`). -/
theorem dominatingSetAtMost_npComplete : NPComplete encDominatingSet dominatingSetAtMost :=
  ⟨dominatingSetAtMost_mem_NP, dominatingSetAtMost_npHard⟩

/-! ### 2. `k-DefensiveDominatingSet` `NP`-completeness (`k ≥ 1`) and `NP`-hardness -/

/-- For every fixed `k`, `k-DefensiveDominatingSet` is in `NP` (`defensive_domination.tex:176`). -/
theorem kDefensiveDominatingSet_mem_NP (k : ℕ) :
    kDefensiveDominatingSet k ∈ NP encDominatingSet := by
  let check : DominatingSetInstance × List ℕ → Bool := fun p =>
    decide (1 ≤ p.1.bound) && decide (p.2.length ≤ p.1.bound) &&
      (p.1.graph.distinctVertices.listsUpTo k).all fun A =>
        decide ((dedupNat A).length ≤ (p.2.filter (inClosedNbrBool p.1.graph A)).length)
  have hlu : ComputableInPolyTime
      (fun p : DominatingSetInstance × List ℕ => p.1.graph.distinctVertices.listsUpTo k)
      (encWithEntries encDominatingSet encNat) (encList (encList encNat)) :=
    ComputableInPolyTime.listsUpTo (by fun_prop) k
  have hin : ComputableInPolyTime
      (fun q : ((DominatingSetInstance × List ℕ) × List ℕ) × ℕ =>
        inClosedNbrBool q.1.1.1.graph q.1.2 q.2)
      (encPair (encPair (encWithEntries encDominatingSet encNat) (encList encNat)) encNat)
      encBool := by
    exact anyWithInput (test := fun (q : ((DominatingSetInstance × List ℕ) × List ℕ) × ℕ) a =>
      decide (q.2 = a) || q.1.1.1.graph.adjBool a q.2) ((snd _ _).comp (fst _ _)) (by fun_prop)
  have hflt : ComputableInPolyTime
      (fun r : (DominatingSetInstance × List ℕ) × List ℕ =>
        r.1.2.filter (inClosedNbrBool r.1.1.graph r.2))
      (encPair (encWithEntries encDominatingSet encNat) (encList encNat)) (encList encNat) :=
    filterWithInput ((snd _ _).comp (fst _ _)) hin
  have hall : ComputableInPolyTime
      (fun p : DominatingSetInstance × List ℕ =>
        (p.1.graph.distinctVertices.listsUpTo k).all fun A =>
          decide ((dedupNat A).length ≤ (p.2.filter (inClosedNbrBool p.1.graph A)).length))
      (encWithEntries encDominatingSet encNat) encBool :=
    allWithInput hlu (by fun_prop)
  have hmem := mem_NP_of_subsetWitness (enc := encDominatingSet) (encγ := encNat)
    (vs := fun x => x.graph.distinctVertices) (by fun_prop)
    (check := check) (by dsimp only [check]; fun_prop)
    (P := fun x S => 1 ≤ x.bound ∧ S.card ≤ x.bound ∧
      IsDefensiveDominatingSet x.graph.induced k (S.subtype (· ∈ x.graph.vertices)))
    fun x D hDnd hDsub => by
      have hDV : ∀ d ∈ D, d ∈ x.graph.vertices := fun d hd =>
        Graph.mem_distinctVertices.mp (hDsub d hd)
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_listsUpTo, List.toFinset_card_of_nodup hDnd, Graph.mem_distinctVertices,
        isDefensiveDominatingSet_iff_hall, and_assoc]
      refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun hall A hA => ?_,
        fun h A hA => ?_⟩
      · let L : List ℕ := A.toList.map Subtype.val
        have hLA : L.toFinset.subtype (· ∈ x.graph.vertices) = A :=
          toList_map_val_toFinset_subtype A
        have hLV : ∀ a ∈ L, a ∈ x.graph.vertices := by
          intro a ha; obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha; exact u.2
        have hlen : L.length ≤ k := by simp [L, hA]
        have hstep := hall L ⟨hlen, hLV⟩
        rwa [← card_subtype_eq_length_dedup hLV,
          ← setCount_closedNbr_eq_filter_length hDnd hDV hLV, hLA] at hstep
      · have hcard : (A.toFinset.subtype (· ∈ x.graph.vertices)).card ≤ k := by
          rw [card_subtype_eq_length_dedup hA.2]
          exact ((List.toFinset_card_le A).trans hA.1).trans' (length_dedupNat A).le
        have hstep := h _ hcard
        rwa [card_subtype_eq_length_dedup hA.2,
          setCount_closedNbr_eq_filter_length hDnd hDV hA.2] at hstep
  convert hmem using 1
  ext x
  simp only [mem_kDefensiveDominatingSet_iff, Graph.mem_distinctVertices]
  constructor
  · rintro ⟨hb, D, hcard, hdef⟩
    have hmap : (D.map (.subtype _)).subtype (· ∈ x.graph.vertices) = D := subtype_map_subtype D
    exact ⟨D.map (.subtype _), fun v hv => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2,
      hb, (Finset.card_map _).trans_le hcard, hmap.symm ▸ hdef⟩
  · rintro ⟨S, hSV, hb, hcard, hdef⟩
    refine ⟨hb, S.subtype (· ∈ x.graph.vertices), ?_, hdef⟩
    rw [← Finset.card_map (.subtype _), Finset.subtype_map, Finset.filter_eq_self.mpr hSV]
    exact hcard

/-- Vertex list for the `DominatingSet → k-DefensiveDominatingSet` reduction gadget (`k ≥ 1`,
`1 ≤ ℓ < n`), tagged by `(kind, idx)` with `kind ∈ {0, 1, 2, 3}`:
* `(0, i * k + t)` for `i < n, t < k`: `k`-clique twin blowup of vertex `i` of `G`;
* `(1, j)` for `j < k - 1`: `k - 1` universal hub vertices;
* `(2, 0)`: one guard vertex joined to hubs and isolated-part vertices;
* `(3, r)` for `r < ℓ + 2 * k`: independent set joined only to hubs and `(2, 0)`. -/
private def kDefVerts (k n ℓ : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).flatMap fun i => (List.range k).map fun t => (0, i * k + t)) ++
    ((List.range (k - 1)).map fun j => (1, j)) ++
    [(2, 0)] ++
    ((List.range (ℓ + 2 * k)).map fun r => (3, r))

private def kDefAdj (k : ℕ) (G : Graph) (vs : List ℕ) (u v : ℕ × ℕ) : Bool :=
  decide (u ≠ v) &&
    if u.1 = 1 || v.1 = 1 then true
    else if u.1 = 0 && v.1 = 0 then
      let i₁ := u.2 / k; let i₂ := v.2 / k
      decide (i₁ = i₂) || G.adjBool (vs.getD i₁ 0) (vs.getD i₂ 0)
    else decide ((u.1 = 2 && v.1 = 3) || (u.1 = 3 && v.1 = 2))

private theorem kDefAdj_symm (k : ℕ) (G : Graph) (vs : List ℕ) (u v : ℕ × ℕ) :
    kDefAdj k G vs u v = kDefAdj k G vs v u := by
  unfold kDefAdj; dsimp only
  have hne : decide (u ≠ v) = decide (v ≠ u) := by simp [ne_comm]
  have h1 : (decide (u.1 = 1) || decide (v.1 = 1)) = (decide (v.1 = 1) || decide (u.1 = 1)) :=
    Bool.or_comm _ _
  have h0 : (decide (u.1 = 0) && decide (v.1 = 0)) = (decide (v.1 = 0) && decide (u.1 = 0)) :=
    Bool.and_comm _ _
  have heq : decide (u.2 / k = v.2 / k) = decide (v.2 / k = u.2 / k) := by simp [eq_comm]
  have hadj : G.adjBool (vs.getD (u.2 / k) 0) (vs.getD (v.2 / k) 0) =
      G.adjBool (vs.getD (v.2 / k) 0) (vs.getD (u.2 / k) 0) :=
    Bool.eq_iff_iff.mpr (by simp [G.toSimpleGraph.adj_comm])
  have h23 : decide ((decide (u.1 = 2) && decide (v.1 = 3) ||
        decide (u.1 = 3) && decide (v.1 = 2)) = true) =
      decide ((decide (v.1 = 2) && decide (u.1 = 3) ||
        decide (v.1 = 3) && decide (u.1 = 2)) = true) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_comm, or_comm]
  change (decide (u ≠ v) && if (decide (u.1 = 1) || decide (v.1 = 1)) = true then true
      else if (decide (u.1 = 0) && decide (v.1 = 0)) = true then
        decide (u.2 / k = v.2 / k) || G.adjBool (vs.getD (u.2 / k) 0) (vs.getD (v.2 / k) 0)
      else _) =
    (decide (v ≠ u) && if (decide (v.1 = 1) || decide (u.1 = 1)) = true then true
      else if (decide (v.1 = 0) && decide (u.1 = 0)) = true then
        decide (v.2 / k = u.2 / k) || G.adjBool (vs.getD (v.2 / k) 0) (vs.getD (u.2 / k) 0)
      else _)
  rw [hne, h1, h0, heq, hadj, h23]

private theorem kDefAdj_irrefl (k : ℕ) (G : Graph) (vs : List ℕ) (u : ℕ × ℕ) :
    kDefAdj k G vs u u = false := by
  simp [kDefAdj]

private theorem nodup_kDefVerts {k : ℕ} (hk : 1 ≤ k) (n ℓ : ℕ) :
    (kDefVerts k n ℓ).Nodup := by
  have h0 : ((List.range n).flatMap fun i => (List.range k).map fun t => (0, i * k + t)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => List.nodup_range.map fun t₁ t₂ h => by
        have := (Prod.mk.inj h).2; omega,
      List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne => ?_⟩
    rw [Function.onFun, List.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨t₂, ht₂, heq⟩ := List.mem_map.mp hp₂
    rw [List.mem_range] at ht₁ ht₂
    have hmul : i₁ * k + t₁ = i₂ * k + t₂ := (Prod.mk.inj heq).2.symm
    have hdiv₁ : (i₁ * k + t₁) / k = i₁ := by
      rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt ht₁, add_zero]
    have hdiv₂ : (i₂ * k + t₂) / k = i₂ := by
      rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt ht₂, add_zero]
    exact hne (by rw [← hdiv₁, ← hdiv₂, hmul])
  have h1 : ((List.range (k - 1)).map fun j => (1, j)).Nodup :=
    List.nodup_range.map fun _ _ h => (Prod.mk.inj h).2
  have h2 : ([(2, 0)] : List (ℕ × ℕ)).Nodup := List.nodup_singleton _
  have h3 : ((List.range (ℓ + 2 * k)).map fun r => (3, r)).Nodup :=
    List.nodup_range.map fun _ _ h => (Prod.mk.inj h).2
  have htag0 : ∀ p ∈ (List.range n).flatMap (fun i => (List.range k).map fun t => (0, i * k + t)),
      p.1 = 0 := by
    intro p hp; simp only [List.mem_flatMap, List.mem_map] at hp
    obtain ⟨_, _, _, _, rfl⟩ := hp; rfl
  have htag1 : ∀ p ∈ (List.range (k - 1)).map (fun j => (1, j)), p.1 = 1 := by
    intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  have htag3 : ∀ p ∈ (List.range (ℓ + 2 * k)).map (fun r => (3, r)), p.1 = 3 := by
    intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
  unfold kDefVerts
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h0, h1, ?_⟩, h2, ?_⟩,
    h3, ?_⟩
  · intro p hp₀ q hq₁ heq; subst heq; have := htag0 p hp₀; have := htag1 p hq₁; omega
  · intro p hp₀₁ q hq₂ heq; subst heq
    obtain rfl := List.mem_singleton.mp hq₂
    rcases List.mem_append.mp hp₀₁ with h | h
    · have := htag0 _ h; omega
    · have := htag1 _ h; omega
  · intro p hp₀₁₂ q hq₃ heq; subst heq
    have h3p := htag3 p hq₃
    rcases List.mem_append.mp hp₀₁₂ with hp₀₁ | hp₂
    · rcases List.mem_append.mp hp₀₁ with h | h
      · have := htag0 _ h; omega
      · have := htag1 _ h; omega
    · obtain rfl := List.mem_singleton.mp hp₂; simp at h3p

private def kDefReduction (k : ℕ) (x : DominatingSetInstance) : DominatingSetInstance :=
  let vs := x.graph.distinctVertices
  let n := vs.length
  if x.bound = 0 then ⟨⟨List.range (k + 1), []⟩, k⟩
  else if n ≤ x.bound then ⟨⟨[0], []⟩, 1⟩
  else ⟨Graph.ofAdj (kDefVerts k n x.bound) (kDefAdj k x.graph vs), x.bound + k⟩

private theorem kDefNo_not_mem {k : ℕ} (hk : 1 ≤ k) :
    (⟨⟨List.range (k + 1), []⟩, k⟩ : DominatingSetInstance) ∉ kDefensiveDominatingSet k := by
  let G₀ : Graph := ⟨List.range (k + 1), []⟩
  change (⟨G₀, k⟩ : DominatingSetInstance) ∉ kDefensiveDominatingSet k
  rintro ⟨_, D, hcard, hdef⟩
  dsimp only at hcard
  have huniv : (Finset.univ : Finset {v // v ∈ G₀.vertices}).card = k + 1 := by
    rw [Finset.card_univ, G₀.card_vertexSubtype]
    simp only [G₀, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  have hlt : D.card < (Finset.univ : Finset {v // v ∈ G₀.vertices}).card := by omega
  obtain ⟨u, _, huD⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨f, _, hnbr⟩ := hdef {u} (by simpa using hk)
  have hd := (f ⟨u, Finset.mem_singleton_self u⟩).2
  rcases hnbr ⟨u, Finset.mem_singleton_self u⟩ with heq | hadj
  · have hfu : (f ⟨u, Finset.mem_singleton_self u⟩).1 = u := heq
    exact huD (hfu ▸ hd)
  · simp [G₀, Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj

private theorem kDefYes_mem (k : ℕ) :
    (⟨⟨[0], []⟩, 1⟩ : DominatingSetInstance) ∈ kDefensiveDominatingSet k := by
  let G₁ : Graph := ⟨[0], []⟩
  refine ⟨le_rfl, Finset.univ, ?_, isDefensiveDominatingSet_univ G₁.induced k⟩
  rw [Finset.card_univ, G₁.card_vertexSubtype]; decide

private theorem exists_defDomSet_of_iso {V₁ V₂ : Type*}
    {G₁ : _root_.SimpleGraph V₁} {G₂ : _root_.SimpleGraph V₂} (hiso : G₁ ≃g G₂) (k b : ℕ) :
    (∃ D : Finset V₁, D.card ≤ b ∧ IsDefensiveDominatingSet G₁ k D) ↔
      ∃ D' : Finset V₂, D'.card ≤ b ∧ IsDefensiveDominatingSet G₂ k D' := by
  refine ⟨fun ⟨D, hc, hD⟩ => ⟨D.map hiso.toEquiv.toEmbedding,
    (Finset.card_map _).trans_le hc, fun A hA => ?_⟩, fun ⟨D', hc, hD'⟩ =>
    ⟨D'.map hiso.symm.toEquiv.toEmbedding, (Finset.card_map _).trans_le hc, fun A hA => ?_⟩⟩
  · have hcnt := (hD (A.map hiso.symm.toEquiv.toEmbedding)
      ((Finset.card_map _).trans_le hA)).map_iso hiso
    have hmap : (A.map hiso.symm.toEquiv.toEmbedding).map hiso.toEquiv.toEmbedding = A := by
      ext v; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨fun ⟨_, ⟨w, hw, he₁⟩, he₂⟩ => by
        rw [← he₂, ← he₁]; exact (hiso.apply_symm_apply w).symm ▸ hw,
        fun hv => ⟨hiso.symm v, ⟨v, hv, rfl⟩, hiso.apply_symm_apply v⟩⟩
    rwa [hmap] at hcnt
  · have hcnt := (hD' (A.map hiso.toEquiv.toEmbedding)
      ((Finset.card_map _).trans_le hA)).map_iso hiso.symm
    have hmap : (A.map hiso.toEquiv.toEmbedding).map hiso.symm.toEquiv.toEmbedding = A := by
      ext v; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨fun ⟨_, ⟨w, hw, he₁⟩, he₂⟩ => by
        rw [← he₂, ← he₁]; exact (hiso.symm_apply_apply w).symm ▸ hw,
        fun hv => ⟨hiso v, ⟨v, hv, rfl⟩, hiso.symm_apply_apply v⟩⟩
    rwa [hmap] at hcnt

private theorem kDefTag_cases {k n ℓ : ℕ} (u : Fin (kDefVerts k n ℓ).length) :
    let p := (kDefVerts k n ℓ)[u.1]
    (p.1 = 0 ∧ ∃ i < n, ∃ t < k, p.2 = i * k + t) ∨
      (p.1 = 1 ∧ p.2 < k - 1) ∨ p = (2, 0) ∨ p.1 = 3 := by
  intro p
  have hm : p ∈ kDefVerts k n ℓ := List.getElem_mem u.2
  simp only [kDefVerts, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_singleton] at hm
  rcases hm with ((⟨i, hi, t, ht, he⟩ | ⟨j, hj, he⟩) | he) | ⟨_, _, he⟩
  · exact .inl ⟨by rw [← he], i, hi, t, ht, by rw [← he]⟩
  · exact .inr (.inl ⟨by rw [← he], by rw [← he]; exact hj⟩)
  · exact .inr (.inr (.inl he))
  · exact .inr (.inr (.inr (by rw [← he])))

private theorem card_hub_kDefVerts {k : ℕ} (hk : 1 ≤ k) (n ℓ : ℕ) :
    let wvs := kDefVerts k n ℓ
    ((Finset.univ : Finset (Fin wvs.length)).filter fun u => wvs[u.1].1 = 1).card = k - 1 := by
  intro wvs
  have hnd := nodup_kDefVerts hk n ℓ
  have hmem : ∀ j < k - 1, (1, j) ∈ wvs := fun j hj =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
  rw [← Finset.card_range (k - 1)]
  refine Finset.card_bij (fun u _ => wvs[u.1].2) (fun u hu => ?_) (fun u₁ h₁ u₂ h₂ heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (Prod.ext
      ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) heq)))
    fun j hj => by
      have hlt := List.idxOf_lt_length_of_mem (hmem j (Finset.mem_range.mp hj))
      have hv : wvs[wvs.idxOf (1, j)] = (1, j) := List.getElem_idxOf hlt
      exact ⟨⟨wvs.idxOf (1, j), hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hv⟩, congrArg Prod.snd hv⟩
  rcases kDefTag_cases u with ⟨h0, _⟩ | ⟨_, hj⟩ | he | h3
  · rw [(Finset.mem_filter.mp hu).2] at h0; cases h0
  · exact Finset.mem_range.mpr hj
  · have h1 := (Finset.mem_filter.mp hu).2; rw [he] at h1; cases h1
  · rw [(Finset.mem_filter.mp hu).2] at h3; cases h3

private theorem kDefReduction_bwd {k : ℕ} (hk : 1 ≤ k) (x : DominatingSetInstance)
    {S : Finset {v // v ∈ x.graph.vertices}} (hScard : S.card ≤ x.bound)
    (hSdom : x.graph.induced.IsDominatingSet (S : Set {v // v ∈ x.graph.vertices})) :
    let wvs := kDefVerts k x.graph.distinctVertices.length x.bound
    let adj := kDefAdj k x.graph x.graph.distinctVertices
    let HG : _root_.SimpleGraph (Fin wvs.length) :=
      _root_.SimpleGraph.fromRel fun i j => adj wvs[i.1] wvs[j.1] = true
    ∃ D : Finset (Fin wvs.length), D.card ≤ x.bound + k ∧ IsDefensiveDominatingSet HG k D := by
  classical
  intro wvs adj HG
  set vs := x.graph.distinctVertices
  set n := vs.length
  set ℓ := x.bound
  have hnd : wvs.Nodup := nodup_kDefVerts hk n ℓ
  have hadj_iff : ∀ i j : Fin wvs.length, HG.Adj i j ↔ adj wvs[i.1] wvs[j.1] = true := fun i j => by
    simp only [HG, SimpleGraph.fromRel_adj]
    rw [show adj wvs[j.1] wvs[i.1] = adj wvs[i.1] wvs[j.1] from
      kDefAdj_symm k x.graph vs wvs[j.1] wvs[i.1], or_self]
    exact ⟨And.right, fun h => ⟨fun e => by rw [e] at h; simp [adj, kDefAdj_irrefl] at h, h⟩⟩
  have hmem_orig : ∀ i < n, ∀ t < k, (0, i * k + t) ∈ wvs := fun i hi t ht =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩)))
  have hmem_guard : (2, 0) ∈ wvs :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self (2, 0)))
  let posOf : ∀ p, p ∈ wvs → Fin wvs.length := fun p hp =>
    ⟨wvs.idxOf p, List.idxOf_lt_length_of_mem hp⟩
  have hpos_val : ∀ p (hp : p ∈ wvs), wvs[(posOf p hp).1] = p := fun p hp =>
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hp)
  let Hub : Finset (Fin wvs.length) := Finset.univ.filter fun u => wvs[u.1].1 = 1
  let gPos : Fin wvs.length := posOf (2, 0) hmem_guard
  have hgPos_val : wvs[gPos.1] = (2, 0) := hpos_val (2, 0) hmem_guard
  let HubG : Finset (Fin wvs.length) := insert gPos Hub
  have hHub_card : Hub.card = k - 1 := card_hub_kDefVerts hk n ℓ
  have hg_not_Hub : gPos ∉ Hub := by
    simp only [Hub, Finset.mem_filter, Finset.mem_univ, true_and, hgPos_val]; decide
  have hHubG_card : HubG.card = k := by
    rw [Finset.card_insert_of_notMem hg_not_Hub, hHub_card]; omega
  have hdiv_orig : ∀ i < n, ∀ t < k, (i * k + t) / k = i := fun i _ t ht => by
    rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt ht, add_zero]
  let D₀ : Finset (Fin wvs.length) := S.attach.image fun s =>
    let i := x.graph.vertexEquiv.symm s.1
    posOf (0, i.1 * k + 0) (hmem_orig i.1 i.2 0 hk)
  let D : Finset (Fin wvs.length) := D₀ ∪ HubG
  have hDcard : D.card ≤ ℓ + k := (Finset.card_union_le D₀ HubG).trans
    ((Nat.add_le_add (Finset.card_image_le.trans (by rw [Finset.card_attach])) hHubG_card.le).trans
      (Nat.add_le_add_right hScard k))
  refine ⟨D, hDcard, (isDefensiveDominatingSet_iff_hall HG k D).mpr fun A hA => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact Nat.zero_le _
  · rw [setCount_eq_card_inter]
    have hHub_in : ∀ h ∈ Hub, h ∈ D ∩ closedNbrFinset HG A := fun h hh => by
      refine Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem hh),
        mem_closedNbrFinset.mpr ⟨a, ha, ?_⟩⟩
      by_cases heq : h = a
      · exact .inl heq
      · right; rw [hadj_iff]
        have h1h : wvs[h.1].1 = 1 := (Finset.mem_filter.mp hh).2
        have hne : wvs[a.1] ≠ wvs[h.1] := fun e =>
          heq (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp e.symm))
        unfold adj kDefAdj; refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hne, ?_⟩
        rw [h1h]; simp
    rcases kDefTag_cases a with ⟨h0a, ia, hia, ta, hta, ha2⟩ | ⟨h1a, _⟩ | hea | h3a
    · have ha_lt : wvs[a.1].2 / k < n := by rw [ha2, hdiv_orig ia hia ta hta]; exact hia
      let va := x.graph.vertexEquiv ⟨wvs[a.1].2 / k, ha_lt⟩
      obtain ⟨s, hsS, hsrel⟩ : ∃ s ∈ S, s = va ∨ x.graph.induced.Adj va s :=
        (SimpleGraph.isDominatingSet_iff.mp hSdom va).elim (fun hm => ⟨va, hm, .inl rfl⟩)
          fun ⟨s, hs, hadj⟩ => ⟨s, hs, .inr hadj⟩
      let is := x.graph.vertexEquiv.symm s
      let d₀ := posOf (0, is.1 * k + 0) (hmem_orig is.1 is.2 0 hk)
      have hd₀_in : d₀ ∈ D ∩ closedNbrFinset HG A := by
        refine Finset.mem_inter.mpr ⟨Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨s, hsS⟩, Finset.mem_attach _ _, rfl⟩),
          mem_closedNbrFinset.mpr ⟨a, ha, ?_⟩⟩
        by_cases hda : d₀ = a
        · exact .inl hda
        · right; rw [hadj_iff]
          have hne : wvs[a.1] ≠ wvs[d₀.1] := fun e =>
            hda (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp e.symm))
          have hgoal : wvs[a.1].2 / k = is.1 ∨
              x.graph.toSimpleGraph.Adj (vs.getD (wvs[a.1].2 / k) 0) (vs.getD is.1 0) :=
            hsrel.imp (fun he => by subst he; simp [is, va]) fun hGadj => by
              have hvs_s : vs.getD is.1 0 = s.1 :=
                (Graph.vertexEquiv_apply x.graph is).symm.trans
                  (congrArg Subtype.val (x.graph.vertexEquiv.apply_symm_apply s))
              rw [← Graph.vertexEquiv_apply x.graph ⟨wvs[a.1].2 / k, ha_lt⟩, hvs_s]
              exact hGadj
          unfold adj kDefAdj; refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hne, ?_⟩
          rw [hpos_val (0, is.1 * k + 0) (hmem_orig is.1 is.2 0 hk), h0a]; dsimp only
          rw [hdiv_orig is.1 is.2 0 hk]
          exact Bool.or_eq_true_iff.mpr (hgoal.imp decide_eq_true
            (Graph.adjBool_eq_true_iff _ _ _).mpr)
      have hd₀_not_H : d₀ ∉ Hub := fun hm => by
        have h01 := (congrArg Prod.fst (hpos_val (0, is.1 * k + 0)
          (hmem_orig is.1 is.2 0 hk))).symm.trans (Finset.mem_filter.mp hm).2
        cases h01
      have hsub : insert d₀ Hub ⊆ D ∩ closedNbrFinset HG A := fun u hu =>
        (Finset.mem_insert.mp hu).elim (fun h => h ▸ hd₀_in) (hHub_in u)
      exact hA.trans ((show k ≤ (insert d₀ Hub).card by
        rw [Finset.card_insert_of_notMem hd₀_not_H, hHub_card]; omega).trans
        (Finset.card_le_card hsub))
    · have hg_in : gPos ∈ D ∩ closedNbrFinset HG A := by
        refine Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_insert_self gPos Hub),
          mem_closedNbrFinset.mpr ⟨a, ha, .inr ((hadj_iff a gPos).mpr ?_)⟩⟩
        have hne : wvs[a.1] ≠ wvs[gPos.1] := fun e => by
          have := congrArg Prod.fst e; rw [h1a, hgPos_val] at this; cases this
        unfold adj kDefAdj; refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hne, ?_⟩
        rw [h1a]; simp
      exact hA.trans (hHubG_card.ge.trans (Finset.card_le_card fun u hu =>
        (Finset.mem_insert.mp hu).elim (fun h => h ▸ hg_in) (hHub_in u)))
    · have hag : a = gPos :=
        Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hea.trans hgPos_val.symm))
      exact hA.trans (hHubG_card.ge.trans (Finset.card_le_card fun u hu =>
        (Finset.mem_insert.mp hu).elim (fun h => h ▸ Finset.mem_inter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_insert_self gPos Hub),
            mem_closedNbrFinset.mpr ⟨gPos, hag ▸ ha, .inl rfl⟩⟩) (hHub_in u)))
    · have hg_in : gPos ∈ D ∩ closedNbrFinset HG A := by
        refine Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_insert_self gPos Hub),
          mem_closedNbrFinset.mpr ⟨a, ha, .inr ((hadj_iff a gPos).mpr ?_)⟩⟩
        have hne : wvs[a.1] ≠ wvs[gPos.1] := fun e => by
          have := congrArg Prod.fst e; rw [h3a, hgPos_val] at this; cases this
        unfold adj kDefAdj; refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hne, ?_⟩
        rw [hgPos_val, h3a]; rfl
      exact hA.trans (hHubG_card.ge.trans (Finset.card_le_card fun u hu =>
        (Finset.mem_insert.mp hu).elim (fun h => h ▸ hg_in) (hHub_in u)))

private theorem kDefReduction_mem_iff {k : ℕ} (hk : 1 ≤ k) (x : DominatingSetInstance) :
    kDefReduction k x ∈ kDefensiveDominatingSet k ↔ x ∈ dominatingSetAtMost := by
  classical
  unfold kDefReduction
  by_cases h0 : x.bound = 0
  · simp only [h0, ↓reduceIte, kDefNo_not_mem hk, mem_dominatingSetAtMost_iff,
      false_iff, not_and]
    intro h1; omega
  · have hℓpos : 1 ≤ x.bound := by omega
    simp only [h0, ↓reduceIte]
    by_cases hge : x.graph.distinctVertices.length ≤ x.bound
    · simp only [hge, ↓reduceIte, kDefYes_mem k, true_iff, mem_dominatingSetAtMost_iff]
      refine ⟨hℓpos, Finset.univ, ?_, SimpleGraph.isDominatingSet_iff.mpr fun v =>
        Or.inl (Finset.mem_coe.mpr (Finset.mem_univ v))⟩
      rwa [Finset.card_univ, x.graph.card_vertexSubtype, ← Graph.length_distinctVertices]
    · simp only [hge, ↓reduceIte]
      set vs := x.graph.distinctVertices
      set n := vs.length
      set ℓ := x.bound
      set wvs := kDefVerts k n ℓ
      set adj := kDefAdj k x.graph vs
      have hnd : wvs.Nodup := nodup_kDefVerts hk n ℓ
      let HG : _root_.SimpleGraph (Fin wvs.length) :=
        _root_.SimpleGraph.fromRel fun i j => adj wvs[i.1] wvs[j.1] = true
      have hiso := ofAdjInducedIso wvs adj (kDefAdj_symm k x.graph vs)
      have hadj_iff : ∀ i j : Fin wvs.length, HG.Adj i j ↔ adj wvs[i.1] wvs[j.1] = true := by
        intro i j
        simp only [HG, SimpleGraph.fromRel_adj]
        rw [show adj wvs[j.1] wvs[i.1] = adj wvs[i.1] wvs[j.1] from
          kDefAdj_symm k x.graph vs wvs[j.1] wvs[i.1], or_self]
        exact ⟨And.right, fun h => ⟨fun heq => by
          rw [heq] at h; simp [adj, kDefAdj_irrefl] at h, h⟩⟩
      have hmem_orig : ∀ i < n, ∀ t < k, (0, i * k + t) ∈ wvs := fun i hi t ht =>
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
            List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩)))
      have hmem_guard : (2, 0) ∈ wvs :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self (2, 0)))
      have hmem_iso : ∀ r < ℓ + 2 * k, (3, r) ∈ wvs := fun r hr =>
        List.mem_append_right _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)
      let posOf : ∀ p, p ∈ wvs → Fin wvs.length := fun p hp =>
        ⟨wvs.idxOf p, List.idxOf_lt_length_of_mem hp⟩
      have hpos_val : ∀ p (hp : p ∈ wvs), wvs[(posOf p hp).1] = p := fun _ hp =>
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hp)
      have hpos_inj : ∀ {p₁ p₂} (h₁ : p₁ ∈ wvs) (h₂ : p₂ ∈ wvs),
          posOf p₁ h₁ = posOf p₂ h₂ → p₁ = p₂ := fun h₁ h₂ he =>
        (hpos_val _ h₁).symm.trans ((congrArg (wvs[·.1]) he).trans (hpos_val _ h₂))
      let Hub : Finset (Fin wvs.length) := Finset.univ.filter fun u => wvs[u.1].1 = 1
      let gPos : Fin wvs.length := posOf (2, 0) hmem_guard
      have hgPos_val : wvs[gPos.1] = (2, 0) := hpos_val (2, 0) hmem_guard
      let HubG : Finset (Fin wvs.length) := insert gPos Hub
      let Orig : Finset (Fin wvs.length) := Finset.univ.filter fun u => wvs[u.1].1 = 0
      have hHub_card : Hub.card = k - 1 := card_hub_kDefVerts hk n ℓ
      have hg_not_Hub : gPos ∉ Hub := fun hm => by
        have h1 := (Finset.mem_filter.mp hm).2; rw [hgPos_val] at h1; cases h1
      have hHubG_card : HubG.card = k := by
        rw [Finset.card_insert_of_notMem hg_not_Hub, hHub_card]; omega
      have hdiv_orig : ∀ i < n, ∀ t < k, (i * k + t) / k = i := fun i _ t ht => by
        rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt ht, add_zero]
      have horig_div_lt : ∀ u ∈ Orig, wvs[u.1].2 / k < n := fun u hu => by
        rcases kDefTag_cases u with ⟨_, i, hi, t, ht, he⟩ | ⟨h1, _⟩ | he | h3
        · rw [he, hdiv_orig i hi t ht]; exact hi
        · exact absurd ((Finset.mem_filter.mp hu).2.symm.trans h1) (by decide)
        · have h0 := (Finset.mem_filter.mp hu).2; rw [he] at h0; cases h0
        · exact absurd ((Finset.mem_filter.mp hu).2.symm.trans h3) (by decide)
      have htag_cases : ∀ u : Fin wvs.length,
          wvs[u.1].1 = 0 ∨ wvs[u.1].1 = 1 ∨ u = gPos ∨ wvs[u.1].1 = 3 := fun u =>
        (kDefTag_cases u).imp And.left fun h => h.imp And.left fun h => h.imp
          (fun he => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (he.trans hgPos_val.symm))) id
      simp only [mem_kDefensiveDominatingSet_iff, mem_dominatingSetAtMost_iff,
        show 1 ≤ ℓ + k by omega, true_and]
      rw [and_iff_right hℓpos, ← exists_defDomSet_of_iso hiso k (ℓ + k)]
      constructor
      · rintro ⟨D, hDcard, hDdef⟩
        have hhall := (isDefensiveDominatingSet_iff_hall HG k D).mp hDdef
        let usedIso : Finset ℕ := (Finset.range (ℓ + 2 * k)).filter fun r =>
          ∃ hr : r < ℓ + 2 * k, posOf (3, r) (hmem_iso r hr) ∈ D
        have hused_le : usedIso.card ≤ D.card := by
          refine Finset.card_le_card_of_injOn
            (fun r => if hr : r < ℓ + 2 * k then posOf (3, r) (hmem_iso r hr) else gPos)
            (fun r hr => ?_) fun r₁ h₁ r₂ h₂ heq => ?_
          · obtain ⟨_, hr', hm⟩ := Finset.mem_filter.mp hr
            simp only [hr', ↓reduceDIte]; exact hm
          · obtain ⟨_, hr₁, _⟩ := Finset.mem_filter.mp h₁
            obtain ⟨_, hr₂, _⟩ := Finset.mem_filter.mp h₂
            simp only [hr₁, hr₂, ↓reduceDIte] at heq
            exact (Prod.mk.inj (hpos_inj (hmem_iso r₁ hr₁) (hmem_iso r₂ hr₂) heq)).2
        have hfree_ge : k ≤ (Finset.range (ℓ + 2 * k) \ usedIso).card := by
          have hsub : usedIso ⊆ Finset.range (ℓ + 2 * k) := Finset.filter_subset _ _
          have hc := Finset.card_sdiff_of_subset hsub; rw [Finset.card_range] at hc; omega
        obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hfree_ge
        let A₀ : Finset (Fin wvs.length) := R.attach.image fun r =>
          posOf (3, r.1) (hmem_iso r.1 (Finset.mem_range.mp (Finset.mem_sdiff.mp (hRsub r.2)).1))
        have hA₀_card : A₀.card = k := by
          rw [Finset.card_image_of_injective, Finset.card_attach, hRcard]
          exact fun r₁ r₂ heq => Subtype.ext (Prod.mk.inj (hpos_inj
            (hmem_iso r₁.1 (Finset.mem_range.mp (Finset.mem_sdiff.mp (hRsub r₁.2)).1))
            (hmem_iso r₂.1 (Finset.mem_range.mp (Finset.mem_sdiff.mp (hRsub r₂.2)).1)) heq)).2
        have hA₀_sub : D ∩ closedNbrFinset HG A₀ ⊆ D ∩ HubG := fun u hu => by
          obtain ⟨huD, huN⟩ := Finset.mem_inter.mp hu
          refine Finset.mem_inter.mpr ⟨huD, ?_⟩
          obtain ⟨a, haA, hadj⟩ := mem_closedNbrFinset.mp huN
          obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp haA
          have hr_not : r.1 ∉ usedIso := (Finset.mem_sdiff.mp (hRsub r.2)).2
          have hrl : r.1 < ℓ + 2 * k := Finset.mem_range.mp (Finset.mem_sdiff.mp (hRsub r.2)).1
          rcases hadj with rfl | hrel
          · exfalso; exact hr_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrl, hrl, huD⟩)
          · rw [hadj_iff] at hrel
            simp only [adj, kDefAdj, hpos_val, Bool.and_eq_true, decide_eq_true_eq] at hrel
            rcases htag_cases u with h0u | h1u | rfl | h3u
            · simp [h0u] at hrel
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1u⟩)
            · exact Finset.mem_insert_self gPos Hub
            · simp [h3u] at hrel
        have hHubG_ge : k ≤ (D ∩ HubG).card := by
          have := hhall A₀ hA₀_card.le
          rw [hA₀_card, setCount_eq_card_inter] at this
          exact this.trans (Finset.card_le_card hA₀_sub)
        have hdisj_OH : Disjoint (D ∩ Orig) (D ∩ HubG) := Finset.disjoint_left.mpr fun u h₁ h₂ => by
          have h0u : wvs[u.1].1 = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp h₁).2).2
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp h₂).2 with rfl | hH
          · rw [hgPos_val] at h0u; cases h0u
          · have := (Finset.mem_filter.mp hH).2; omega
        have hOrig_le : (D ∩ Orig).card ≤ ℓ := by
          have hsub : (D ∩ Orig) ∪ (D ∩ HubG) ⊆ D :=
            Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
          have := (Finset.card_union_of_disjoint hdisj_OH).symm.trans_le (Finset.card_le_card hsub)
          omega
        let S : Finset {v // v ∈ x.graph.vertices} :=
          (D ∩ Orig).attach.image fun u =>
            x.graph.vertexEquiv ⟨wvs[u.1.1].2 / k, horig_div_lt u.1 (Finset.mem_inter.mp u.2).2⟩
        refine ⟨S, (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans hOrig_le,
          SimpleGraph.isDominatingSet_iff.mpr fun v => ?_⟩
        obtain ⟨i, hi_eq⟩ := x.graph.vertexEquiv.surjective v
        let A₁ : Finset (Fin wvs.length) := (Finset.range k).attach.image fun t =>
          posOf (0, i.1 * k + t.1) (hmem_orig i.1 i.2 t.1 (Finset.mem_range.mp t.2))
        have hA₁_card : A₁.card = k := by
          rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
          intro t₁ t₂ heq
          have := (Prod.mk.inj (hpos_inj (hmem_orig i.1 i.2 t₁.1 (Finset.mem_range.mp t₁.2))
            (hmem_orig i.1 i.2 t₂.1 (Finset.mem_range.mp t₂.2)) heq)).2
          exact Subtype.ext (by omega)
        have h1step := hhall A₁ hA₁_card.le
        rw [hA₁_card, setCount_eq_card_inter] at h1step
        have hnot_sub : ¬ (D ∩ closedNbrFinset HG A₁ ⊆ Hub) := fun hsub => by
          have := h1step.trans ((Finset.card_le_card hsub).trans hHub_card.le)
          omega
        obtain ⟨u, huI, huNotH⟩ := Finset.not_subset.mp hnot_sub
        obtain ⟨huD, huN⟩ := Finset.mem_inter.mp huI
        obtain ⟨a, haA, hadj⟩ := mem_closedNbrFinset.mp huN
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp haA
        have htl : t.1 < k := Finset.mem_range.mp t.2
        have hdiv_a : (i.1 * k + t.1) / k = i.1 := hdiv_orig i.1 i.2 t.1 htl
        rcases hadj with rfl | hrel
        · left
          let hm_it := hmem_orig i.1 i.2 t.1 htl
          have huO : posOf (0, i.1 * k + t.1) hm_it ∈ D ∩ Orig :=
            Finset.mem_inter.mpr ⟨huD, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              congrArg Prod.fst (hpos_val (0, i.1 * k + t.1) hm_it)⟩⟩
          refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨_, huO⟩, Finset.mem_attach _ _, ?_⟩)
          simp only [hpos_val, hdiv_a, hi_eq]
        · rw [hadj_iff] at hrel
          have ha_val : wvs[(posOf (0, i.1 * k + t.1) (hmem_orig i.1 i.2 t.1 htl)).1] =
              (0, i.1 * k + t.1) := hpos_val (0, i.1 * k + t.1) (hmem_orig i.1 i.2 t.1 htl)
          rcases htag_cases u with h0u | h1u | rfl | h3u
          · have huO : u ∈ D ∩ Orig :=
              Finset.mem_inter.mpr ⟨huD, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0u⟩⟩
            have hs_mem : x.graph.vertexEquiv ⟨wvs[u.1].2 / k, horig_div_lt u
                (Finset.mem_inter.mp huO).2⟩ ∈ S :=
              Finset.mem_image.mpr ⟨⟨u, huO⟩, Finset.mem_attach _ _, rfl⟩
            have hrel' : i.1 = wvs[u.1].2 / k ∨
                x.graph.toSimpleGraph.Adj (vs.getD i.1 0) (vs.getD (wvs[u.1].2 / k) 0) := by
              unfold adj kDefAdj at hrel
              rw [ha_val, h0u] at hrel
              have h2 := (Bool.and_eq_true_iff.mp hrel).2
              dsimp only at h2
              rw [hdiv_a] at h2
              simpa using h2
            rcases hrel' with hdiv_eq | hGadj
            · left
              have hfin : (⟨wvs[u.1].2 / k, horig_div_lt u (Finset.mem_inter.mp huO).2⟩ :
                  Fin x.graph.distinctVertices.length) = i := Fin.ext hdiv_eq.symm
              rw [← hi_eq, ← hfin]; exact hs_mem
            · right
              refine ⟨_, hs_mem, ?_⟩
              rw [Graph.induced_adj, ← hi_eq, Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
              exact hGadj
          · exact (huNotH (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1u⟩)).elim
          · unfold adj kDefAdj at hrel; rw [ha_val, hgPos_val] at hrel
            have h2 := (Bool.and_eq_true_iff.mp hrel).2; cases h2
          · unfold adj kDefAdj at hrel; rw [ha_val, h3u] at hrel
            have h2 := (Bool.and_eq_true_iff.mp hrel).2; cases h2
      · rintro ⟨S, hScard, hSdom⟩
        exact kDefReduction_bwd hk x hScard hSdom

private theorem computableInPolyTime_kDefReduction {k : ℕ} (hk : 1 ≤ k) :
    ComputableInPolyTime (kDefReduction k) encDominatingSet encDominatingSet := by
  have hb := ComputableInPolyTime.unary_to_binary
  let ellU : DominatingSetInstance → ℕ := fun x =>
    ((List.range x.graph.distinctVertices.length).filter fun r => decide (r < x.bound)).length
  have hellU_eq : ∀ x : DominatingSetInstance, x.bound < x.graph.distinctVertices.length →
      ellU x = x.bound := fun x hlt => by
    dsimp only [ellU]
    rw [filter_range_lt_eq_range x.graph.distinctVertices.length hlt.le, List.length_range]
  have hellU : ComputableInPolyTime ellU encDominatingSet encUnary :=
    (length_list encUnary).comp (filterWithInput (by fun_prop) (by fun_prop))
  have hwvs : ComputableInPolyTime
      (fun x : DominatingSetInstance =>
        kDefVerts k x.graph.distinctVertices.length (ellU x))
      encDominatingSet (encList (encPair encUnary encUnary)) := by
    unfold kDefVerts
    have h0 : ComputableInPolyTime
        (fun x : DominatingSetInstance =>
          (List.range x.graph.distinctVertices.length).flatMap fun i =>
            (List.range k).map fun t => (0, i * k + t))
        encDominatingSet (encList (encPair encUnary encUnary)) :=
      flatMapWithInput (range.comp ((length_list encNat).comp (by fun_prop)))
        (mapWithInput (const (List.range k))
          ((const 0).prod (unary_add.comp
            ((unary_mul.comp (((snd _ _).comp (fst _ _)).prod (const k))).prod (snd _ _)))))
    have h1 : ComputableInPolyTime
        (fun _ : DominatingSetInstance => (List.range (k - 1)).map fun j => (1, j))
        encDominatingSet (encList (encPair encUnary encUnary)) := const _
    have h2 : ComputableInPolyTime (fun _ : DominatingSetInstance => ([(2, 0)] : List (ℕ × ℕ)))
        encDominatingSet (encList (encPair encUnary encUnary)) := const _
    have h3 : ComputableInPolyTime
        (fun x : DominatingSetInstance => (List.range (ellU x + 2 * k)).map fun r => (3, r))
        encDominatingSet (encList (encPair encUnary encUnary)) :=
      mapWithInput (range.comp (unary_add.comp (hellU.prod (const (2 * k)))))
        ((const 3).prod (snd _ _))
    exact ((h0.listAppend' h1).listAppend' h2).listAppend' h3
  have hdivK : ComputableInPolyTime (fun m : ℕ => m / k) encUnary encUnary := by
    have heq : (fun m : ℕ => m / k) = fun m =>
        ((List.range m).filter fun q => decide ((q + 1) * k ≤ m)).length := by
      funext m
      have hsub : ∀ N, m / k ≤ N →
          ((List.range N).filter fun q => decide ((q + 1) * k ≤ m)) = List.range (m / k) := by
        intro N hN; induction N with
        | zero => simp [Nat.eq_zero_of_le_zero hN]
        | succ N ih =>
          rcases Nat.le_iff_lt_or_eq.mp hN with hlt | heq'
          · have hnot : ¬((N + 1) * k ≤ m) := not_le_of_gt
              ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlt))
            rw [List.range_succ, List.filter_append, ih (Nat.le_of_lt_succ hlt),
              List.filter_singleton]
            simp [hnot]
          · rw [← heq', List.filter_eq_self.mpr fun q hq => decide_eq_true
              ((Nat.mul_le_mul_right k (Nat.succ_le_of_lt (List.mem_range.mp hq))).trans
                (Nat.div_mul_le_self m k))]
      rw [hsub m (Nat.div_le_self m k), List.length_range]
    rw [heq]
    have htest : ComputableInPolyTime (fun p : ℕ × ℕ => decide ((p.2 + 1) * k ≤ p.1))
        (encPair encUnary encUnary) encBool :=
      unary_le' (unary_mul.comp ((unary_add.comp ((snd _ _).prod (const 1))).prod (const k)))
        (fst _ _)
    exact (length_list encUnary).comp (filterWithInput (range.comp id') htest)
  have hadj : ComputableInPolyTime
      (fun p : DominatingSetInstance × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        kDefAdj k p.1.graph p.1.graph.distinctVertices p.2.1 p.2.2)
      (encPair encDominatingSet (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
      encBool := by
    unfold kDefAdj
    have hi1 : ComputableInPolyTime
        (fun p : DominatingSetInstance × ((ℕ × ℕ) × (ℕ × ℕ)) => p.2.1.2 / k)
        (encPair encDominatingSet (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
        encUnary := hdivK.comp (by fun_prop)
    have hi2 : ComputableInPolyTime
        (fun p : DominatingSetInstance × ((ℕ × ℕ) × (ℕ × ℕ)) => p.2.2.2 / k)
        (encPair encDominatingSet (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
        encUnary := hdivK.comp (by fun_prop)
    have hget1 : ComputableInPolyTime
        (fun p : DominatingSetInstance × ((ℕ × ℕ) × (ℕ × ℕ)) =>
          p.1.graph.distinctVertices.getD (p.2.1.2 / k) 0)
        (encPair encDominatingSet (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
        encNat := listGetDWithInput (by fun_prop) hi1 0
    have hget2 : ComputableInPolyTime
        (fun p : DominatingSetInstance × ((ℕ × ℕ) × (ℕ × ℕ)) =>
          p.1.graph.distinctVertices.getD (p.2.2.2 / k) 0)
        (encPair encDominatingSet (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
        encNat := listGetDWithInput (by fun_prop) hi2 0
    dsimp only; fun_prop
  have hg := Graph.computableInPolyTime_ofAdj
    (adj := fun x : DominatingSetInstance => kDefAdj k x.graph x.graph.distinctVertices) hwvs hadj
  have hdv : ComputableInPolyTime (fun x : DominatingSetInstance => x.graph.distinctVertices.length)
      encDominatingSet encNat := hb.comp (by fun_prop)
  have heq : kDefReduction k = fun x : DominatingSetInstance =>
      if x.bound = 0 then ⟨⟨List.range (k + 1), []⟩, k⟩
      else if x.graph.distinctVertices.length ≤ x.bound then ⟨⟨[0], []⟩, 1⟩
      else ⟨Graph.ofAdj (kDefVerts k x.graph.distinctVertices.length (ellU x))
        (kDefAdj k x.graph x.graph.distinctVertices), x.bound + k⟩ := by
    funext x; unfold kDefReduction
    by_cases h0 : x.bound = 0
    · simp [h0]
    · by_cases hge : x.graph.distinctVertices.length ≤ x.bound
      · simp [h0, hge]
      · simp [h0, hge, hellU_eq x (Nat.lt_of_not_ge hge)]
  rw [heq]; fun_prop

/-- **Farley–Proskurowski (2004)**: for every fixed `k ≥ 1`, `k-DefensiveDominatingSet` is
`NP`-complete (`defensive_domination.tex:176`). -/
theorem kDefensiveDominatingSet_npComplete {k : ℕ} (hk : 1 ≤ k) :
    NPComplete encDominatingSet (kDefensiveDominatingSet k) :=
  ⟨kDefensiveDominatingSet_mem_NP k,
    dominatingSetAtMost_npHard.trans
      ⟨kDefReduction k, computableInPolyTime_kDefReduction hk,
        fun x => (kDefReduction_mem_iff hk x).symm⟩⟩

/-- `DefensiveDominatingSet` is `NP`-hard (`defensive_domination.tex:177`), since setting `k = 1`
recovers `DominatingSet`. -/
theorem defensiveDominatingSet_npHard : NPHard encDefensiveDom defensiveDominatingSet :=
  dominatingSetAtMost_npHard.trans
    ⟨fun x => ⟨x.graph, 1, x.bound⟩, by fun_prop, fun x => by
      simp only [mem_dominatingSetAtMost_iff, mem_defensiveDominatingSet_iff, le_refl, true_and,
        isDefensiveDominatingSet_one_iff_isDominatingSet]⟩

/-- `DefensiveDominatingMultiset` is `NP`-hard (`defensive_domination.tex:192`), since a
`1`-defensive dominating multiset's underlying vertex support is a classical dominating set of no
larger cardinality. -/
theorem defensiveDominatingMultiset_npHard :
    NPHard encDefensiveDom defensiveDominatingMultiset := by
  refine dominatingSetAtMost_npHard.trans ⟨fun x => ⟨x.graph, 1, x.bound⟩, by fun_prop, fun x => ?_⟩
  classical
  simp only [mem_dominatingSetAtMost_iff, mem_defensiveDominatingMultiset_iff, le_refl, true_and]
  refine and_congr_right fun _ => ⟨fun ⟨S, hc, hdom⟩ =>
    ⟨S.val, hc, (isDefensiveDominatingMultiset_coe_iff _ 1 S).mpr
      ((isDefensiveDominatingSet_one_iff_isDominatingSet _ S).mpr hdom)⟩, fun ⟨D, hc, hdef⟩ => ?_⟩
  refine ⟨D.toFinset, (Multiset.toFinset_card_le D).trans hc,
    SimpleGraph.isDominatingSet_iff.mpr fun v => ?_⟩
  obtain ⟨g, hg, hle⟩ := hdef {v} (by simp)
  let a : ({v} : Finset _) := ⟨v, Finset.mem_singleton_self v⟩
  have hmem : g a ∈ D.toFinset := Multiset.mem_toFinset.mpr
    (Multiset.mem_of_le hle (Multiset.mem_map.mpr ⟨a, Finset.mem_attach _ a, rfl⟩))
  rcases hg a with heq | ha
  · have hgv : g a = v := heq
    exact .inl (Finset.mem_coe.mpr (hgv ▸ hmem))
  · exact .inr ⟨g a, Finset.mem_coe.mpr hmem, ha⟩

/-! ### 3. `A-DefensiveDominatingMultiset` is `NP`-complete -/

@[local fun_prop] private theorem encADef_graph {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ADefensiveDomMultisetInstance}
    (hf : ComputableInPolyTime f encIn encADefensiveDomMultiset) :
    ComputableInPolyTime (fun x => (f x).graph) encIn encGraph :=
  (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (hf.of_enc_eq fun _ => rfl)))

@[local fun_prop] private theorem encADef_attacks {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ADefensiveDomMultisetInstance}
    (hf : ComputableInPolyTime f encIn encADefensiveDomMultiset) :
    ComputableInPolyTime (fun x => (f x).attacks) encIn (encList (encList encNat)) :=
  (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (hf.of_enc_eq fun _ => rfl)))

@[local fun_prop] private theorem encADef_lower {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ADefensiveDomMultisetInstance}
    (hf : ComputableInPolyTime f encIn encADefensiveDomMultiset) :
    ComputableInPolyTime (fun x => (f x).lowerDefense) encIn (encList encNat) :=
  (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (hf.of_enc_eq fun _ => rfl)))

@[local fun_prop] private theorem encADef_upper {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ADefensiveDomMultisetInstance}
    (hf : ComputableInPolyTime f encIn encADefensiveDomMultiset) :
    ComputableInPolyTime (fun x => (f x).upperDefense) encIn (encList encNat) :=
  (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (hf.of_enc_eq fun _ => rfl)))

@[local fun_prop] private theorem encADef_size {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ADefensiveDomMultisetInstance}
    (hf : ComputableInPolyTime f encIn encADefensiveDomMultiset) :
    ComputableInPolyTime (fun x => (f x).defenseSize) encIn encNat :=
  (snd _ _).comp (hf.of_enc_eq fun _ => rfl)

@[local fun_prop] private theorem encADef_mk {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Graph} {a : γ → List (List ℕ)} {l u : γ → List ℕ} {s : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encGraph)
    (ha : ComputableInPolyTime a encIn (encList (encList encNat)))
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hu : ComputableInPolyTime u encIn (encList encNat))
    (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime (fun x => ADefensiveDomMultisetInstance.mk (g x) (a x) (l x) (u x) (s x))
      encIn encADefensiveDomMultiset :=
  (((hg.prod ha).prod (hl.prod hu)).prod hs).of_enc_eq fun _ => rfl

/-- Flat bit-string verifier for `A-DefensiveDominatingMultiset`: the first `M = |D₂|` bits select a
sublist `sel = maskSelect D₂ (w.take M)`, and for each `r < |𝒜|`, block `r` of `N * M` bits
(`N = |distinctVertices G|`) encodes a Boolean partial-injection matrix matching `dedupNat 𝒜[r]`
into `sel` along closed neighborhoods. -/
private def aDefVerifier (p : ADefensiveDomMultisetInstance × List Bool) : Bool :=
  let x := p.1; let w := p.2
  let N := x.graph.distinctVertices.length
  let M := x.upperDefense.length
  let wf := decide (1 ≤ x.defenseSize) &&
    (x.attacks.all fun A => A.all fun a => decide (a ∈ x.graph.vertices)) &&
    (x.lowerDefense.all fun d => decide (d ∈ x.graph.vertices)) &&
    (x.upperDefense.all fun d => decide (d ∈ x.graph.vertices))
  let sel := maskSelect x.upperDefense (w.take M)
  let bnd := decide (sel.length ≤ x.defenseSize) &&
    x.lowerDefense.all fun d => decide (x.lowerDefense.count d ≤ sel.count d)
  let matchOk := x.attacks.zipIdx.all fun ar =>
    let Ad := dedupNat ar.1
    let r := ar.2
    let cell := fun i j => w.getD (M + r * (N * M) + i * M + j) false
    ((List.range Ad.length).all fun i =>
      decide (((List.range sel.length).filter fun j => cell i j).length = 1)) &&
    ((List.range sel.length).all fun j =>
      decide (((List.range Ad.length).filter fun i => cell i j).length ≤ 1)) &&
    ((List.range Ad.length).all fun i =>
      (List.range sel.length).all fun j =>
        !(cell i j) ||
          (let a := Ad.getD i 0; let d := sel.getD j 0
           decide (d = a) || x.graph.adjBool a d))
  wf && bnd && matchOk

/-- Explicit unary polynomial-time index `M + r * (N * M) + i * M + j` for `aDefVerifier`. -/
private theorem computableInPolyTime_cellIdx {γ : Type} {encIn : γ ↪ List Bool}
    {fM fN fr fi fj : γ → ℕ} (hM : ComputableInPolyTime fM encIn encUnary)
    (hN : ComputableInPolyTime fN encIn encUnary) (hr : ComputableInPolyTime fr encIn encUnary)
    (hi : ComputableInPolyTime fi encIn encUnary) (hj : ComputableInPolyTime fj encIn encUnary) :
    ComputableInPolyTime (fun x => fM x + fr x * (fN x * fM x) + fi x * fM x + fj x)
      encIn encUnary :=
  unary_add.comp ((unary_add.comp ((unary_add.comp (hM.prod
    (unary_mul.comp (hr.prod (unary_mul.comp (hN.prod hM)))))).prod
    (unary_mul.comp (hi.prod hM)))).prod hj)

private theorem computableInPolyTime_aDefVerifier :
    ComputableInPolyTime aDefVerifier (encPair encADefensiveDomMultiset encBits) encBool := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hp1 := fst encADefensiveDomMultiset encBits
  have hp2 := snd encADefensiveDomMultiset encBits
  have hM := (length_list encNat).comp (encADef_upper hp1)
  have hN := (length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp (encADef_graph hp1))
  have hsel := (computableInPolyTime_maskSelect encNat).comp
    ((encADef_upper hp1).prod (bitsTakeWithInput hp2 hM))
  have hselLen := (length_list encNat).comp hsel
  have hselLenNat := hb.comp hselLen
  have hverts : ComputableInPolyTime
      (fun p : ADefensiveDomMultisetInstance × List Bool => p.1.graph.vertices)
      (encPair encADefensiveDomMultiset encBits) (encList encNat) := by fun_prop
  have hwf : ComputableInPolyTime
      (fun p : ADefensiveDomMultisetInstance × List Bool =>
        decide (1 ≤ p.1.defenseSize) &&
          (p.1.attacks.all fun A => A.all fun a => decide (a ∈ p.1.graph.vertices)) &&
          (p.1.lowerDefense.all fun d => decide (d ∈ p.1.graph.vertices)) &&
          (p.1.upperDefense.all fun d => decide (d ∈ p.1.graph.vertices)))
      (encPair encADefensiveDomMultiset encBits) encBool := by
    have ha := allWithInput
      (test := fun (p : ADefensiveDomMultisetInstance × List Bool) (A : List ℕ) =>
        A.all fun a => decide (a ∈ p.1.graph.vertices))
      (encADef_attacks hp1)
      (allWithInput (test := fun q a => decide (a ∈ q.1.1.graph.vertices))
        (snd (encPair encADefensiveDomMultiset encBits) (encList encNat))
        (decide_mem (hverts.comp ((fst _ _).comp (fst _ _))) (snd _ _)))
    have hl := allWithInput (test := fun p d => decide (d ∈ p.1.graph.vertices))
      (encADef_lower hp1) (decide_mem (hverts.comp (fst _ _)) (snd _ _))
    have hu := allWithInput (test := fun p d => decide (d ∈ p.1.graph.vertices))
      (encADef_upper hp1) (decide_mem (hverts.comp (fst _ _)) (snd _ _))
    fun_prop
  have hcount : ∀ {α : Type} {e : α ↪ List Bool} {l : α → List ℕ} {v : α → ℕ},
      ComputableInPolyTime l e (encList encNat) → ComputableInPolyTime v e encNat →
      ComputableInPolyTime (fun z => (l z).count (v z)) e encUnary := by
    intro α e l v hl hv
    have heq : (fun z => (l z).count (v z)) =
        fun z => ((l z).filter fun y => decide (y = v z)).length :=
      funext fun z => by
        rw [List.count_eq_length_filter]
        exact congrArg List.length (List.filter_congr fun y _ =>
          Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
    rw [heq]
    exact (length_list encNat).comp
      (filterWithInput (test := fun z y => decide (y = v z)) hl
        (decide_eq' (snd e encNat) (hv.comp (fst e encNat))))
  have hbnd : ComputableInPolyTime
      (fun p : ADefensiveDomMultisetInstance × List Bool =>
        decide ((maskSelect p.1.upperDefense (p.2.take p.1.upperDefense.length)).length ≤
          p.1.defenseSize) &&
          p.1.lowerDefense.all fun d => decide (p.1.lowerDefense.count d ≤
            (maskSelect p.1.upperDefense (p.2.take p.1.upperDefense.length)).count d))
      (encPair encADefensiveDomMultiset encBits) encBool := by
    have hcnt := allWithInput
      (test := fun (p : ADefensiveDomMultisetInstance × List Bool) d =>
        decide (p.1.lowerDefense.count d ≤
          (maskSelect p.1.upperDefense (p.2.take p.1.upperDefense.length)).count d))
      (encADef_lower hp1)
      (unary_le' (hcount ((encADef_lower hp1).comp (fst _ _)) (snd _ _))
        (hcount (hsel.comp (fst _ _)) (snd _ _)))
    fun_prop
  have hzip : ComputableInPolyTime
      (fun p : ADefensiveDomMultisetInstance × List Bool => p.1.attacks.zipIdx)
      (encPair encADefensiveDomMultiset encBits) (encList (encPair (encList encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encList encNat)).comp (encADef_attacks hp1)
  let Q := (ADefensiveDomMultisetInstance × List Bool) × (List ℕ × ℕ)
  let eQ := encPair (encPair encADefensiveDomMultiset encBits) (encPair (encList encNat) encUnary)
  have hq1 := fst (encPair encADefensiveDomMultiset encBits) (encPair (encList encNat) encUnary)
  have hq2 := snd (encPair encADefensiveDomMultiset encBits) (encPair (encList encNat) encUnary)
  have hqAd := computableInPolyTime_dedupNat ((fst (encList encNat) encUnary).comp hq2)
  have hqR := (snd (encList encNat) encUnary).comp hq2
  have hselR := range.comp (hselLen.comp hq1)
  have hadR := range.comp ((length_list encNat).comp hqAd)
  have h11 := fst eQ encUnary
  have h12 := snd eQ encUnary
  have h21 := fst (encPair eQ encUnary) encUnary
  have h22 := snd (encPair eQ encUnary) encUnary
  have hq0 := h11.comp h21
  let cellFn : Q → ℕ → ℕ → Bool := fun q i j =>
    q.1.2.getD (q.1.1.upperDefense.length +
      q.2.2 * (q.1.1.graph.distinctVertices.length * q.1.1.upperDefense.length) +
      i * q.1.1.upperDefense.length + j) false
  have hcell12 := bitsGetDWithInput (hp2.comp (hq1.comp hq0))
    (computableInPolyTime_cellIdx (hM.comp (hq1.comp hq0)) (hN.comp (hq1.comp hq0))
      (hqR.comp hq0) (h12.comp h21) h22) false
  have hcell21 := bitsGetDWithInput (hp2.comp (hq1.comp hq0))
    (computableInPolyTime_cellIdx (hM.comp (hq1.comp hq0)) (hN.comp (hq1.comp hq0))
      (hqR.comp hq0) h22 (h12.comp h21)) false
  have hfltRow := filterWithInput (test := fun (r : Q × ℕ) j => cellFn r.1 r.2 j)
    (hselR.comp h11) hcell12
  have hfltCol := filterWithInput (test := fun (r : Q × ℕ) i => cellFn r.1 i r.2)
    (hadR.comp h11) hcell21
  have hrow := allWithInput
    (test := fun (q : Q) i => decide (((List.range
      (maskSelect q.1.1.upperDefense (q.1.2.take q.1.1.upperDefense.length)).length).filter
      fun j => cellFn q i j).length = 1))
    hadR (decide_eq' ((length_list encUnary).comp hfltRow) (const 1))
  have hcol := allWithInput
    (test := fun (q : Q) j => decide (((List.range (dedupNat q.2.1).length).filter
      fun i => cellFn q i j).length ≤ 1))
    hselR (unary_le' ((length_list encUnary).comp hfltCol) (const 1))
  have hga := listGetDWithInput (hqAd.comp hq0) (h12.comp h21) 0
  have hgd := listGetDWithInput (hsel.comp (hq1.comp hq0)) h22 0
  let edgeFn : Q → ℕ → ℕ → Bool := fun q i j =>
    !(cellFn q i j) ||
      (decide ((maskSelect q.1.1.upperDefense (q.1.2.take q.1.1.upperDefense.length)).getD j 0 =
          (dedupNat q.2.1).getD i 0) ||
        q.1.1.graph.adjBool ((dedupNat q.2.1).getD i 0)
          ((maskSelect q.1.1.upperDefense (q.1.2.take q.1.1.upperDefense.length)).getD j 0))
  have hedge := allWithInput
    (test := fun (q : Q) i => (List.range
      (maskSelect q.1.1.upperDefense (q.1.2.take q.1.1.upperDefense.length)).length).all
      fun j => edgeFn q i j)
    hadR (allWithInput (test := fun (r : Q × ℕ) j => edgeFn r.1 r.2 j) (hselR.comp h11)
      ((bool_not.comp hcell12).bool_or'
        ((decide_eq' hgd hga).bool_or'
          (Graph.computableInPolyTime_adjBool_comp
            ((encADef_graph hp1).comp (hq1.comp hq0)) hga hgd))))
  have hmatch := allWithInput
    (test := fun (p : ADefensiveDomMultisetInstance × List Bool) (ar : List ℕ × ℕ) =>
      ((List.range (dedupNat ar.1).length).all fun i => decide (((List.range
        (maskSelect p.1.upperDefense (p.2.take p.1.upperDefense.length)).length).filter
        fun j => cellFn (p, ar) i j).length = 1)) &&
      ((List.range (maskSelect p.1.upperDefense (p.2.take p.1.upperDefense.length)).length).all
        fun j => decide (((List.range (dedupNat ar.1).length).filter
          fun i => cellFn (p, ar) i j).length ≤ 1)) &&
      ((List.range (dedupNat ar.1).length).all fun i => (List.range
        (maskSelect p.1.upperDefense (p.2.take p.1.upperDefense.length)).length).all
        fun j => edgeFn (p, ar) i j))
    hzip ((hrow.bool_and' hcol).bool_and' hedge)
  exact (hwf.bool_and' hbnd).bool_and' hmatch

private theorem aDefensiveDominatingMultiset_mem_NP :
    aDefensiveDominatingMultiset ∈ NP encADefensiveDomMultiset := by
  refine mem_NP.mpr ⟨Polynomial.X + Polynomial.X ^ 3, aDefVerifier,
    computableInPolyTime_aDefVerifier, fun x => ?_⟩
  classical
  have hlen_bounds : x.upperDefense.length +
      x.attacks.length * (x.graph.distinctVertices.length * x.upperDefense.length) ≤
      (Polynomial.X + Polynomial.X ^ 3 : Polynomial ℕ).eval
        (encADefensiveDomMultiset x).length := by
    set L := (encADefensiveDomMultiset x).length
    have hN : x.graph.distinctVertices.length ≤ L := x.graph.length_distinctVertices_le.trans (by
      change (encGraph x.graph).length ≤ (encPair (encPair (encPair encGraph _) (encPair _ _))
        encNat (((x.graph, x.attacks), (x.lowerDefense, x.upperDefense)), x.defenseSize)).length
      enc_len)
    have hR : x.attacks.length ≤ L :=
      (length_le_length_encList (encList encNat) x.attacks).trans (by
        change (encList (encList encNat) x.attacks).length ≤
          (encPair (encPair (encPair encGraph _) (encPair _ _)) encNat
            (((x.graph, x.attacks), (x.lowerDefense, x.upperDefense)), x.defenseSize)).length
        enc_len)
    have hM : x.upperDefense.length ≤ L := (length_le_length_encList encNat _).trans (by
      change (encList encNat _).length ≤ (encPair (encPair (encPair encGraph _) (encPair _ _))
        encNat (((x.graph, x.attacks), (x.lowerDefense, x.upperDefense)), x.defenseSize)).length
      enc_len)
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
    change x.upperDefense.length +
      x.attacks.length * (x.graph.distinctVertices.length * x.upperDefense.length) ≤ L + L ^ 3
    have hp3 : L * (L * L) = L ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, one_mul, Nat.mul_assoc]
    have hRNM : x.attacks.length * (x.graph.distinctVertices.length * x.upperDefense.length) ≤
        L ^ 3 := hp3 ▸ Nat.mul_le_mul hR (Nat.mul_le_mul hN hM)
    exact Nat.add_le_add hM hRNM
  have hflat_get : ∀ {m : ℕ} (k : ℕ) (f : ℕ → List Bool)
      (hf : ∀ a < k, (f a).length = m) (a : ℕ) (ha : a < k) (b : ℕ) (hb : b < m),
      ((List.range k).flatMap f)[a * m + b]'(by
        have hfl : ((List.range k).flatMap f).length = k * m := by
          rw [List.length_flatMap, List.map_congr_left fun z hz => hf z (List.mem_range.mp hz),
            List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
        have hm := Nat.mul_le_mul_right m (Nat.succ_le_of_lt ha)
        rw [Nat.succ_mul] at hm; omega) = (f a)[b]'(by rw [hf a ha]; exact hb) := by
    intro m k f hf; induction k with
    | zero => intro _ ha; exact absurd ha (Nat.not_lt_zero _)
    | succ k ih =>
      intro a ha b hb
      have hlen_k : ((List.range k).flatMap f).length = k * m := by
        rw [List.length_flatMap,
          List.map_congr_left fun z hz => hf z ((List.mem_range.mp hz).trans (Nat.lt_succ_self k)),
          List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt' | rfl
      · have hm := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt')
        rw [Nat.succ_mul] at hm
        rw [List.getElem_append_left (by omega)]
        exact ih (fun z hz => hf z (hz.trans (Nat.lt_succ_self k))) a hlt' b hb
      · rw [List.getElem_append_right (by omega)]; congr 1; omega
  constructor
  · rintro ⟨hxwf, D, hDcard, hlow, hup, hcnt⟩
    set N := x.graph.distinctVertices.length
    set M := x.upperDefense.length
    set R := x.attacks.length
    have hDle_up : D.map Subtype.val ≤ (x.upperDefense : Multiset ℕ) :=
      Multiset.le_iff_count.mpr fun n => by
        by_cases hn : n ∈ x.graph.vertices
        · rw [Multiset.count_map_eq_count' Subtype.val D Subtype.val_injective ⟨n, hn⟩,
            Multiset.coe_count, ← count_vertexMultisetOfList x.graph x.upperDefense ⟨n, hn⟩]
          exact Multiset.count_le_of_le ⟨n, hn⟩ hup
        · rw [Multiset.count_eq_zero_of_notMem fun hm => by
            obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hm; exact hn u.2]
          exact Nat.zero_le _
    obtain ⟨w₀, hw₀_len, hsel_eq⟩ :=
      (exists_le_iff_exists_maskSelect (le_refl M)
        (fun s => s = D.map Subtype.val)).mp ⟨D.map Subtype.val, hDle_up, rfl⟩
    set sel := maskSelect x.upperDefense w₀
    have hsel_V : ∀ d ∈ sel, d ∈ x.graph.vertices := fun d hd =>
      hxwf.2.2.2 d ((maskSelect_sublist x.upperDefense w₀).subset hd)
    have hD_eq : vertexMultisetOfList x.graph sel = D := Multiset.ext.mpr fun u => by
      have hc : (sel : Multiset ℕ).count u.1 = sel.count u.1 := Multiset.coe_count u.1 sel
      rw [count_vertexMultisetOfList, ← hc, hsel_eq,
        Multiset.count_map_eq_count' Subtype.val D Subtype.val_injective u]
    have hsel_len : sel.length ≤ x.defenseSize := by
      rw [← card_vertexMultisetOfList hsel_V, hD_eq]; exact hDcard
    have hsel_le_M : sel.length ≤ M := (maskSelect_sublist x.upperDefense w₀).length_le
    have hmat : ∀ (r : ℕ) (hr : r < R),
        let Ad := dedupNat x.attacks[r]
        ∃ fn : Fin Ad.length → Fin sel.length, Function.Injective fn ∧
          ∀ i : Fin Ad.length,
            sel[(fn i).1] = Ad[i.1] ∨ x.graph.toSimpleGraph.Adj Ad[i.1] sel[(fn i).1] := by
      intro r hr Ad
      have hAr_mem : x.attacks[r] ∈ x.attacks := List.getElem_mem hr
      have hAd_V : ∀ a ∈ Ad, a ∈ x.graph.vertices := fun a ha =>
        hxwf.2.1 _ hAr_mem a (mem_dedupNat.mp ha)
      have hAd_nd : Ad.Nodup := nodup_dedupNat _
      obtain ⟨f, hf_inj, hf_nbr⟩ := (multisetCounters_iff_exists_sigma_injective
        x.graph.induced D (x.attacks[r].toFinset.subtype (· ∈ x.graph.vertices))).mp
        (hcnt _ hAr_mem)
      let posFor : ∀ u : {v // v ∈ x.graph.vertices}, Fin (D.count u) → Fin sel.length :=
        fun u k =>
          let ps := (List.range sel.length).filter fun j => decide (sel.getD j 0 = u.1)
          have hps_len : ps.length = D.count u := by
            rw [← hD_eq, count_vertexMultisetOfList]
            have : ∀ l : List ℕ,
                ((List.range l.length).filter fun j => decide (l.getD j 0 = u.1)).length =
                  l.count u.1 := by
              intro l; induction l with
              | nil => rfl
              | cons b ls ih =>
                rw [List.length_cons, List.range_succ_eq_map, List.filter_cons,
                  List.filter_map, List.count_cons]
                have hfn : ((fun j => decide ((b :: ls).getD j 0 = u.1)) ∘ Nat.succ) =
                    fun j => decide (ls.getD j 0 = u.1) := funext fun _ => rfl
                rw [hfn]
                by_cases hbu : b = u.1
                · subst hbu; simp [List.getD_eq_getElem?_getD, ← ih, add_comm]
                · simp [List.getD_eq_getElem?_getD, hbu, ← ih]
            exact this sel
          have hj_mem : ps[k.1]'(by omega) ∈ ps := List.getElem_mem (by omega)
          ⟨ps[k.1]'(by omega), List.mem_range.mp (List.mem_filter.mp hj_mem).1⟩
      have hpos_val : ∀ u k, sel[(posFor u k).1] = u.1 := fun u k => by
        let ps := (List.range sel.length).filter fun j => decide (sel.getD j 0 = u.1)
        have hmem : (posFor u k).1 ∈ ps := List.getElem_mem _
        have hdec := of_decide_eq_true (List.mem_filter.mp hmem).2
        simpa [List.getD_eq_getElem?_getD, (posFor u k).2] using hdec
      have hpos_inj : ∀ u k₁ k₂, posFor u k₁ = posFor u k₂ → k₁ = k₂ := fun u k₁ k₂ heq => by
        let ps := (List.range sel.length).filter fun j => decide (sel.getD j 0 = u.1)
        have hps_nd : ps.Nodup := List.nodup_range.filter _
        exact Fin.ext ((List.Nodup.getElem_inj_iff hps_nd).mp (congrArg Fin.val heq))
      let toAtt : Fin Ad.length → (x.attacks[r].toFinset.subtype (· ∈ x.graph.vertices)) :=
        fun i => ⟨⟨Ad[i.1], hAd_V _ (List.getElem_mem i.2)⟩,
          Finset.mem_subtype.mpr (List.mem_toFinset.mpr (mem_dedupNat.mp (List.getElem_mem i.2)))⟩
      have htoAtt_inj : Function.Injective toAtt := fun i₁ i₂ heq =>
        Fin.ext ((List.Nodup.getElem_inj_iff hAd_nd).mp (congrArg (fun z => z.1.1) heq))
      refine ⟨fun i => posFor (f (toAtt i)).1 (f (toAtt i)).2, fun i₁ i₂ heq => ?_, fun i => ?_⟩
      · dsimp only at heq
        have hsig : f (toAtt i₁) = f (toAtt i₂) := by
          rcases h1 : f (toAtt i₁) with ⟨u₁, k₁⟩
          rcases h2 : f (toAtt i₂) with ⟨u₂, k₂⟩
          rw [h1, h2] at heq
          have hu : u₁ = u₂ := Subtype.ext (by
            rw [← hpos_val u₁ k₁, ← hpos_val u₂ k₂, heq])
          subst hu
          exact congrArg (Sigma.mk u₁) (hpos_inj u₁ k₁ k₂ heq)
        exact htoAtt_inj (hf_inj hsig)
      · have hn := hf_nbr (toAtt i)
        dsimp only; rw [hpos_val]
        exact hn.imp (congrArg Subtype.val) id
    let rowBlock : ℕ → List Bool := fun r =>
      if hr : r < R then
        let Ad := dedupNat x.attacks[r]
        let fn := Classical.choose (hmat r hr)
        (List.range N).flatMap fun i => (List.range M).map fun j =>
          if hi : i < Ad.length then decide ((fn ⟨i, hi⟩).1 = j) else false
      else List.replicate (N * M) false
    have hrowBlock_len : ∀ r < R, (rowBlock r).length = N * M := fun r hr => by
      simp only [rowBlock, hr, ↓reduceDIte]
      rw [List.length_flatMap,
        List.map_congr_left fun i _ =>
          show ((List.range M).map _).length = M by rw [List.length_map, List.length_range],
        List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    let matBits : List Bool := (List.range R).flatMap rowBlock
    have hmb_len : matBits.length = R * (N * M) := by
      rw [List.length_flatMap,
        List.map_congr_left fun r hr => hrowBlock_len r (List.mem_range.mp hr),
        List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    set padLen := (Polynomial.X + Polynomial.X ^ 3 : Polynomial ℕ).eval
      (encADefensiveDomMultiset x).length - (M + R * (N * M))
    let w : List Bool := w₀ ++ matBits ++ List.replicate padLen false
    have hw_len : w.length = (Polynomial.X + Polynomial.X ^ 3 : Polynomial ℕ).eval
        (encADefensiveDomMultiset x).length := by
      simp only [w, List.length_append, hw₀_len, hmb_len, List.length_replicate]
      omega
    have hw_take : w.take M = w₀ := by
      simp only [w, List.append_assoc]
      rw [List.take_append_of_le_length hw₀_len.ge, List.take_of_length_le hw₀_len.le]
    have hcell_eq : ∀ (r : ℕ) (hr : r < R) (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < M),
        w.getD (M + r * (N * M) + i * M + j) false =
          (if hia : i < (dedupNat x.attacks[r]).length then
            decide ((Classical.choose (hmat r hr) ⟨i, hia⟩).1 = j) else false) := by
      intro r hr i hi j hj
      have hlt_ij : i * M + j < N * M := by
        have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this; omega
      have hlt_all : r * (N * M) + (i * M + j) < R * (N * M) := by
        have := Nat.mul_le_mul_right (N * M) (Nat.succ_le_of_lt hr)
        rw [Nat.succ_mul] at this; omega
      have hidx_eq : M + r * (N * M) + i * M + j = M + (r * (N * M) + (i * M + j)) := by omega
      rw [hidx_eq, List.getD_eq_getElem?_getD]
      simp only [w, List.append_assoc]
      rw [List.getElem?_append_right (by omega),
        show M + (r * (N * M) + (i * M + j)) - w₀.length = r * (N * M) + (i * M + j) by omega,
        List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some]
      have h1 := hflat_get (m := N * M) R rowBlock hrowBlock_len r hr (i * M + j) hlt_ij
      change ((List.range R).flatMap rowBlock)[r * (N * M) + (i * M + j)] = _
      rw [h1]
      simp only [rowBlock, hr, ↓reduceDIte]
      have h2 := hflat_get (m := M) N (fun i' => (List.range M).map fun j' =>
          if hi' : i' < (dedupNat x.attacks[r]).length then
            decide ((Classical.choose (hmat r hr) ⟨i', hi'⟩).1 = j') else false)
        (fun _ _ => by rw [List.length_map, List.length_range]) i hi j hj
      rw [h2, List.getElem_map, List.getElem_range]
    refine ⟨w, hw_len, ?_⟩
    unfold aDefVerifier; dsimp only
    rw [show w.take x.upperDefense.length = w₀ from hw_take]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨hxwf.1, hxwf.2.1⟩, hxwf.2.2.1⟩, hxwf.2.2.2⟩, ⟨hsel_len, fun d hd => ?_⟩⟩,
      fun ⟨A, r⟩ har => ?_⟩
    · have hdV : d ∈ x.graph.vertices := hxwf.2.2.1 d hd
      have := Multiset.count_le_of_le ⟨d, hdV⟩ hlow
      rwa [← hD_eq, count_vertexMultisetOfList, count_vertexMultisetOfList] at this
    · dsimp only
      have hget : x.attacks[r]? = some A := List.mem_zipIdx_iff_getElem?.mp har
      obtain ⟨hr, hAr⟩ := List.getElem?_eq_some_iff.mp hget
      subst hAr
      set Ad := dedupNat x.attacks[r]
      have hAd_le_N : Ad.length ≤ N := by
        rw [length_dedupNat]
        refine (Finset.card_le_card fun v hv => ?_).trans
          (by rw [← Graph.length_distinctVertices])
        exact List.mem_toFinset.mpr (hxwf.2.1 _ (List.getElem_mem hr) v (List.mem_toFinset.mp hv))
      set fn := Classical.choose (hmat r hr)
      obtain ⟨hfn_inj, hfn_nbr⟩ := Classical.choose_spec (hmat r hr)
      refine ⟨⟨fun i hi => ?_, fun j hj => ?_⟩, fun i hi j hj => ?_⟩
      · have hil : i < Ad.length := List.mem_range.mp hi
        have hcongr : ((List.range sel.length).filter fun j =>
            w.getD (M + r * (N * M) + i * M + j) false) =
            (List.range sel.length).filter fun j => decide ((fn ⟨i, hil⟩).1 = j) :=
          List.filter_congr fun j hj => by
            have hia : i < (dedupNat x.attacks[r]).length := hil
            rw [hcell_eq r hr i (hil.trans_le hAd_le_N) j
              ((List.mem_range.mp hj).trans_le hsel_le_M), dite_eq_left_of_eq_true (eq_true hia)]
        have hsing : ∀ (m a : ℕ), a < m →
            ((List.range m).filter fun j => decide (a = j)) = [a] := by
          intro m a; induction m with
          | zero => intro h; exact absurd h (Nat.not_lt_zero _)
          | succ m ih =>
            intro h; rw [List.range_succ, List.filter_append, List.filter_singleton]
            rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
            · rw [ih hlt]; simp [Nat.ne_of_lt hlt]
            · rw [List.filter_eq_nil_iff.mpr fun j hj => by
                simp [Nat.ne_of_gt (List.mem_range.mp hj)]]; simp
        rw [hcongr, hsing sel.length (fn ⟨i, hil⟩).1 (fn ⟨i, hil⟩).2]; rfl
      · have hjl : j < sel.length := List.mem_range.mp hj
        have hcongr : ((List.range Ad.length).filter fun i =>
            w.getD (M + r * (N * M) + i * M + j) false) =
            (List.range Ad.length).filter fun i =>
              if hi : i < Ad.length then decide ((fn ⟨i, hi⟩).1 = j) else false :=
          List.filter_congr fun i hi =>
            hcell_eq r hr i ((List.mem_range.mp hi).trans_le hAd_le_N) j (hjl.trans_le hsel_le_M)
        rw [hcongr, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        refine Finset.card_le_one.mpr fun i₁ h₁ i₂ h₂ => ?_
        obtain ⟨hi₁, hd₁⟩ := List.mem_filter.mp (List.mem_toFinset.mp h₁)
        obtain ⟨hi₂, hd₂⟩ := List.mem_filter.mp (List.mem_toFinset.mp h₂)
        have hl₁ := List.mem_range.mp hi₁; have hl₂ := List.mem_range.mp hi₂
        simp only [hl₁, hl₂, ↓reduceDIte, decide_eq_true_eq] at hd₁ hd₂
        exact congrArg Fin.val (hfn_inj (Fin.ext (hd₁.trans hd₂.symm)))
      · have hil : i < Ad.length := List.mem_range.mp hi
        have hjl : j < sel.length := List.mem_range.mp hj
        rw [hcell_eq r hr i (hil.trans_le hAd_le_N) j (hjl.trans_le hsel_le_M)]
        have hia : i < (dedupNat x.attacks[r]).length := hil
        rw [dite_eq_left_of_eq_true (eq_true hia)]
        change (!(decide ((fn ⟨i, hia⟩).1 = j)) ||
          (decide (sel.getD j 0 = Ad.getD i 0) ||
            x.graph.adjBool (Ad.getD i 0) (sel.getD j 0))) = true
        by_cases heq : (fn ⟨i, hia⟩).1 = j
        · refine Bool.or_eq_true_iff.mpr (.inr ?_)
          have hAd_get : Ad.getD i 0 = (dedupNat x.attacks[r])[i]'hia := by
            change Ad[i]?.getD 0 = _; rw [List.getElem?_eq_getElem hil]; rfl
          have hsel_get : sel.getD j 0 = sel[(fn ⟨i, hia⟩).1] := by
            change sel[j]?.getD 0 = _; rw [List.getElem?_eq_getElem hjl]
            simp only [Option.getD_some, heq]
          rw [hAd_get, hsel_get]
          exact Bool.or_eq_true_iff.mpr ((hfn_nbr ⟨i, hia⟩).imp decide_eq_true
            (Graph.adjBool_eq_true_iff _ _ _).mpr)
        · exact Bool.or_eq_true_iff.mpr (.inl (by simp [heq]))
  · rintro ⟨w, _, hacc⟩
    simp only [aDefVerifier, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hacc
    obtain ⟨⟨⟨⟨⟨h1, hA_wf⟩, hL_wf⟩, hU_wf⟩, ⟨hsel_len, hlow_cnt⟩⟩, hmatch⟩ := hacc
    have hwf : x.IsWellFormed := ⟨h1, hA_wf, hL_wf, hU_wf⟩
    set M := x.upperDefense.length
    set N := x.graph.distinctVertices.length
    set sel := maskSelect x.upperDefense (w.take M)
    have hsub := maskSelect_sublist x.upperDefense (w.take M)
    have hsel_V : ∀ d ∈ sel, d ∈ x.graph.vertices := fun d hd => hU_wf d (hsub.subset hd)
    let D := vertexMultisetOfList x.graph sel
    refine ⟨hwf, D, (card_vertexMultisetOfList hsel_V).trans_le hsel_len,
      Multiset.le_iff_count.mpr fun u => ?_, Multiset.le_iff_count.mpr fun u => ?_,
      fun A hA => ?_⟩
    · rw [count_vertexMultisetOfList, count_vertexMultisetOfList]
      by_cases hm : u.1 ∈ x.lowerDefense
      · exact hlow_cnt u.1 hm
      · rw [List.count_eq_zero_of_not_mem hm]; exact Nat.zero_le _
    · rw [count_vertexMultisetOfList, count_vertexMultisetOfList]
      exact hsub.count_le u.1
    · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hA
      have har : (x.attacks[r], r) ∈ x.attacks.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hr, rfl⟩)
      obtain ⟨⟨hrow, hcol⟩, hedge⟩ := hmatch _ har
      set Ad := dedupNat x.attacks[r]
      let cell : ℕ → ℕ → Bool := fun i j => w.getD (M + r * (N * M) + i * M + j) false
      have hex_j : ∀ i : Fin Ad.length, ∃ j : Fin sel.length, cell i.1 j.1 = true := fun i => by
        have hpos : 0 < ((List.range sel.length).filter fun j => cell i.1 j).length := by
          rw [hrow i.1 (List.mem_range.mpr i.2)]; omega
        obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos hpos
        obtain ⟨hjr, hc⟩ := List.mem_filter.mp hj
        exact ⟨⟨j, List.mem_range.mp hjr⟩, hc⟩
      let fn : Fin Ad.length → Fin sel.length := fun i => Classical.choose (hex_j i)
      have hfn_cell : ∀ i, cell i.1 (fn i).1 = true := fun i => Classical.choose_spec (hex_j i)
      have hfn_inj : Function.Injective fn := fun i₁ i₂ heq => by
        by_contra hne
        have hne' : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
        let flt := (List.range Ad.length).filter fun i => cell i (fn i₁).1
        have hm₁ : i₁.1 ∈ flt := List.mem_filter.mpr ⟨List.mem_range.mpr i₁.2, hfn_cell i₁⟩
        have hm₂ : i₂.1 ∈ flt :=
          List.mem_filter.mpr ⟨List.mem_range.mpr i₂.2, heq ▸ hfn_cell i₂⟩
        have hle1 : flt.toFinset.card ≤ 1 :=
          (List.toFinset_card_of_nodup (List.nodup_range.filter _)).trans_le
            (hcol (fn i₁).1 (List.mem_range.mpr (fn i₁).2))
        have h2 : 2 ≤ flt.toFinset.card := by
          rw [← Finset.card_pair hne']
          refine Finset.card_le_card fun z hz => List.mem_toFinset.mpr ?_
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hm₁
          · exact (Finset.mem_singleton.mp hz') ▸ hm₂
        omega
      let S := x.attacks[r].toFinset.subtype (· ∈ x.graph.vertices)
      let idxA : S → Fin Ad.length := fun a =>
        have hm : a.1.1 ∈ Ad := mem_dedupNat.mpr (List.mem_toFinset.mp (Finset.mem_subtype.mp a.2))
        ⟨Ad.idxOf a.1.1, List.idxOf_lt_length_of_mem hm⟩
      have hidxA_val : ∀ a : S, Ad[(idxA a).1] = a.1.1 := fun a => List.getElem_idxOf _
      have hidxA_inj : Function.Injective idxA := fun a₁ a₂ heq => by
        have := congrArg (fun i : Fin Ad.length => Ad[i.1]) heq
        rw [hidxA_val, hidxA_val] at this
        exact Subtype.ext (Subtype.ext this)
      let g : S → {v // v ∈ x.graph.vertices} := fun a =>
        ⟨sel[(fn (idxA a)).1], hsel_V _ (List.getElem_mem _)⟩
      refine ⟨g, fun a => ?_, Multiset.le_iff_count.mpr fun u => ?_⟩
      · have he := hedge (idxA a).1 (List.mem_range.mpr (idxA a).2)
          (fn (idxA a)).1 (List.mem_range.mpr (fn (idxA a)).2)
        have hc := hfn_cell (idxA a)
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          Graph.adjBool_eq_true_iff] at he
        rcases he with hf | hrel
        · change cell (idxA a).1 (fn (idxA a)).1 = false at hf; rw [hc] at hf; cases hf
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (idxA a).2,
            List.getElem?_eq_getElem (fn (idxA a)).2, Option.getD_some, hidxA_val] at hrel
          exact hrel.imp Subtype.ext id
      · rw [count_vertexMultisetOfList, count_map_attach_eq_card_subtype]
        have hcnt_sel : ∀ l : List ℕ,
            l.count u.1 = Fintype.card {j : Fin l.length // l[j.1] = u.1} := fun l => by
          rw [Fintype.card_subtype]
          induction l with
          | nil => simp
          | cons b ls ih =>
            rw [List.count_cons, ih]
            change _ = (Finset.univ.filter fun j : Fin (ls.length + 1) => (b :: ls)[j.1] = u.1).card
            rw [Fin.card_filter_univ_succ']; by_cases hbu : b = u.1 <;> simp [hbu, add_comm]
        rw [hcnt_sel sel]
        exact Fintype.card_le_of_injective
          (fun p : {a : S // g a = u} => ⟨fn (idxA p.1), congrArg Subtype.val p.2⟩)
          fun _ _ heq => Subtype.ext (hidxA_inj (hfn_inj (Subtype.mk.inj heq)))

/-- **Dereniowski–Gavenčiak–Kratochvíl (2019)**: `A-DefensiveDominatingMultiset` is `NP`-complete
(`defensive_domination.tex:185`). -/
theorem aDefensiveDominatingMultiset_npComplete :
    NPComplete encADefensiveDomMultiset aDefensiveDominatingMultiset := by
  refine ⟨aDefensiveDominatingMultiset_mem_NP, dominatingSetAtMost_npHard.trans ?_⟩
  let f : DominatingSetInstance → ADefensiveDomMultisetInstance := fun x =>
    ⟨x.graph, x.graph.distinctVertices.map (fun v => [v]), [], x.graph.distinctVertices, x.bound⟩
  refine ⟨f, encADef_mk (by fun_prop) (by polytime) (const []) (by fun_prop) (by fun_prop),
    fun x => ?_⟩
  classical
  have hwf_iff : (f x).IsWellFormed ↔ 1 ≤ x.bound := by
    refine ⟨fun h => h.1, fun hb => ⟨hb, fun A hA a ha => ?_, fun d h => (List.not_mem_nil h).elim,
      fun _ hd => Graph.mem_distinctVertices.mp hd⟩⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hA
    exact (List.mem_singleton.mp ha) ▸ Graph.mem_distinctVertices.mp hv
  have hupper_count : ∀ u : {v // v ∈ x.graph.vertices},
      (vertexMultisetOfList x.graph x.graph.distinctVertices).count u = 1 := fun u =>
    (count_vertexMultisetOfList _ _ _).trans (List.count_eq_one_of_mem
      x.graph.nodup_distinctVertices (Graph.mem_distinctVertices.mpr u.2))
  simp only [mem_dominatingSetAtMost_iff, mem_aDefensiveDominatingMultiset_iff, hwf_iff]
  refine and_congr_right fun _ => ⟨fun ⟨S, hc, hdom⟩ => ?_, fun ⟨D, hc, _, hup, hall⟩ => ?_⟩
  · refine ⟨S.val, hc, by simp only [f, vertexMultisetOfList_nil]; exact Multiset.zero_le _,
      Multiset.le_iff_count.mpr fun u => by
        dsimp only [f]; rw [hupper_count]
        exact Multiset.nodup_iff_count_le_one.mp S.nodup u, fun A hA => ?_⟩
    dsimp only [f] at hA
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hA
    rw [multisetCounters_coe_iff]
    exact ((isDefensiveDominatingSet_one_iff_isDominatingSet _ S).mpr hdom) _
      (card_subtype_toFinset_eq_length (List.nodup_singleton v) fun w hw => by
        obtain rfl := List.mem_singleton.mp hw; exact Graph.mem_distinctVertices.mp hv).le
  · dsimp only [f] at hup
    have hnd : D.Nodup := Multiset.nodup_iff_count_le_one.mpr fun u =>
      (Multiset.count_le_of_le u hup).trans (hupper_count u).le
    let S : Finset {v // v ∈ x.graph.vertices} := ⟨D, hnd⟩
    refine ⟨S, hc, (isDefensiveDominatingSet_one_iff_isDominatingSet _ S).mp fun A hA => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; exact setCounters_empty _ S
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      have hsub : ([u.1].toFinset.subtype (· ∈ x.graph.vertices)) = {u} := by
        ext w; simp [Subtype.ext_iff]
      exact (multisetCounters_coe_iff x.graph.induced S {u}).mp
        (hsub ▸ hall [u.1] (List.mem_map.mpr ⟨u.1, Graph.mem_distinctVertices.mpr u.2, rfl⟩))

end Papers.arxiv_2504_14390
