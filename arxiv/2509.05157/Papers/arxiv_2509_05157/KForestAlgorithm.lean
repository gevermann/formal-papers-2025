module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.DynamicForests
public import Papers.arxiv_2509_05157.ForestDecomp
public import CslibFrontier.DataStructure.DisjointSet.UnionFind
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Implicit `k`-Forest Decomposition Algorithm (`proposition:kforests`, Algorithm 2)

This module formalizes Section 4.1 (`proposition:kforests`, Algorithm 2, lines 409–471) of
`main.tex` unconditionally under standard Lean axioms.

## Main definitions

* `joinsPartition`: canonical `Cslib.DataStructure.DisjointSet.Partition n` induced by `Joins id E`.
* `kForestSpec`, `kForestCharge`, `kForestClient`: Algorithm 2 as a stateful client over
  `specProd (dcsSpec n) (DisjointSet.spec n)` computing a `k`-forest decomposition of the implicit
  contraction `H = G / E_con` and restoring the DCS state to `(G, ∅)`.

## Main results

* `exists_executes_of_demonicValid`: totality of any `StateTransitionImpl` on any `DemonicValid`
  client.
* `kForestClient_valid_and_post`: full demonic validity, exact `IsKForestDecomposition` correctness,
  DCS state restoration, and transcript cost bound for Algorithm 2.
* `proposition_kforests`, `proposition_kforests_amortized`: Proposition `proposition:kforests`
  (Algorithm 2 computes a `k`-forest decomposition of `H = G / E_con` in time
  `O((n + k * n_H) * U_CS + |E_con| * log n)`, both worst-case and amortized, restoring DCS).
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open Cslib.Multigraph Cslib.WeightedCut Cslib.DataStructure

/-! ### Component partition bridge and contraction-forest projection -/

section PartitionBridge

/-- Any `StateTransitionImpl` can execute any `DemonicValid` client to completion. -/
theorem exists_executes_of_demonicValid {D : StateTransitionSpec.{0, 0, 0}} {C τ α : Type}
    {exec : Execution D C τ} (R : StateTransitionImpl D exec)
    {s : D.State} {c : C} {p : D.Client α}
    (hr : R.rep s c) (hv : D.DemonicValid s p) :
    ∃ a c' ts, Executes exec p c a c' ts := by
  induction hv generalizing c with
  | pure _ a => exact ⟨a, c, [], .pure a c⟩
  | liftBind o k hvo _ ih =>
    obtain ⟨a, c₁, t, he⟩ := R.total o hr hvo
    obtain ⟨s₁, hst, hr₁⟩ := R.correct hr hvo he
    obtain ⟨b, c₂, ts, hex⟩ := ih s₁ a hst hr₁
    exact ⟨b, c₂, t :: ts, .call he hex⟩

/-- The equivalence-class partition of `Fin n` induced by graph connectivity `Joins id E`. -/
noncomputable def joinsPartition (n : ℕ) (E : Set (Sym2 (Fin n))) : DisjointSet.Partition n := by
  classical
  exact
    { rel := fun u v => decide (Joins id E u v)
      refl := fun x => decide_eq_true (Joins.refl x)
      symm := fun h => decide_eq_true (of_decide_eq_true h).symm
      trans := fun h1 h2 =>
        decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)) }

/-- Relation characterization of `joinsPartition`. -/
theorem joinsPartition_rel_eq_true {n : ℕ} (E : Set (Sym2 (Fin n))) (u v : Fin n) :
    (joinsPartition n E).rel u v = true ↔ Joins id E u v := by
  classical
  change decide (Joins id E u v) = true ↔ Joins id E u v
  exact decide_eq_true_iff

/-- Empty edge set gives the discrete partition. -/
theorem joinsPartition_empty (n : ℕ) :
    joinsPartition n (∅ : Set (Sym2 (Fin n))) = DisjointSet.Partition.discrete n := by
  ext u v
  rw [Bool.eq_iff_iff, joinsPartition_rel_eq_true, DisjointSet.Partition.rel_discrete_eq_true]
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ => obtain ⟨_, hg, _⟩ := hstep; exact False.elim hg
  · rintro rfl; exact Joins.refl u

/-- Inserting an edge `e` merges the classes of its two endpoints in `joinsPartition`. -/
theorem joinsPartition_insert {n : ℕ} (E : Set (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    joinsPartition n (Insert.insert e E) =
      (joinsPartition n E).merge (edgeEndpoints e).1 (edgeEndpoints e).2 := by
  ext u v
  rw [Bool.eq_iff_iff, joinsPartition_rel_eq_true, DisjointSet.Partition.rel_merge_eq_true,
    joinsPartition_rel_eq_true, joinsPartition_rel_eq_true, joinsPartition_rel_eq_true,
    joinsPartition_rel_eq_true, joinsPartition_rel_eq_true, joins_insert_iff]
  constructor
  · rintro (h | ⟨a, b, hab, hua, hbv⟩)
    · exact Or.inl h
    · rcases Sym2.eq_iff.mp ((edgeEndpoints_mk e).trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨hua, hbv⟩)
      · exact Or.inr (Or.inr ⟨hua, hbv⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, _, (edgeEndpoints_mk e).symm, h1, h2⟩
    · exact Or.inr ⟨_, _, (edgeEndpoints_mk e).symm.trans Sym2.eq_swap, h1, h2⟩

/-- Inserting an edge whose endpoints lie in distinct components decreases `numComponents` by `1`.
-/
theorem joinsPartition_numComponents_insert {n : ℕ} (E : Set (Sym2 (Fin n))) {e : Sym2 (Fin n)}
    (hsep : ¬Joins id E (edgeEndpoints e).1 (edgeEndpoints e).2) :
    (joinsPartition n (Insert.insert e E)).numComponents + 1 =
      (joinsPartition n E).numComponents := by
  rw [joinsPartition_insert]
  refine DisjointSet.Partition.numComponents_merge_of_not_rel ?_
  rw [Bool.eq_false_iff, ne_eq, joinsPartition_rel_eq_true]
  exact hsep

/-- Two edge sets with identical connectivity induce equal `joinsPartition`s. -/
theorem joinsPartition_eq_of_joins_iff {n : ℕ} {E₁ E₂ : Set (Sym2 (Fin n))}
    (h : ∀ u v, Joins id E₁ u v ↔ Joins id E₂ u v) :
    joinsPartition n E₁ = joinsPartition n E₂ := by
  ext u v
  rw [Bool.eq_iff_iff, joinsPartition_rel_eq_true, joinsPartition_rel_eq_true]
  exact h u v

/-- If `numComponents ≤ 1`, then every pair of vertices is joined. -/
theorem joins_of_numComponents_le_one {n : ℕ} {E : Set (Sym2 (Fin n))}
    (h : (joinsPartition n E).numComponents ≤ 1) (u v : Fin n) :
    Joins id E u v := by
  let p := joinsPartition n E
  by_contra hnot
  have hne : p.classOf u ≠ p.classOf v := fun heq =>
    hnot ((joinsPartition_rel_eq_true E u v).mp (DisjointSet.Partition.classOf_eq_iff.mp heq))
  have hsub : ({p.classOf u, p.classOf v} : Finset (Finset (Fin n))) ⊆ p.components := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact p.classOf_mem_components u
    · rw [Finset.mem_singleton.mp hc']; exact p.classOf_mem_components v
  have hcard : 2 ≤ p.numComponents := by
    calc 2 = ({p.classOf u, p.classOf v} : Finset (Finset (Fin n))).card :=
          (Finset.card_pair hne).symm
      _ ≤ p.components.card := Finset.card_le_card hsub
  dsimp only [p] at hcard
  omega

/-- `numComponents` of `joinsPartition n E` equals the number of contracted vertices
`Fintype.card (Quotient (joinsSetoid id E))`. -/
theorem joinsPartition_numComponents_eq_card_quotient {n : ℕ} (E : Set (Sym2 (Fin n)))
    [Fintype (Quotient (joinsSetoid id E))] :
    (joinsPartition n E).numComponents = Fintype.card (Quotient (joinsSetoid id E)) := by
  classical
  let p := joinsPartition n E
  have hsurj := contractMap_surjective id E
  let inv : Quotient (joinsSetoid id E) → Fin n := Function.surjInv hsurj
  have hinv : ∀ q, contractMap id E (inv q) = q := Function.surjInv_eq hsurj
  let f : Quotient (joinsSetoid id E) → { c : Finset (Fin n) // c ∈ p.components } :=
    fun q => ⟨p.classOf (inv q), p.classOf_mem_components (inv q)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hcl : p.classOf (inv x) = p.classOf (inv y) := congrArg Subtype.val hxy
      have hj : Joins id E (inv x) (inv y) :=
        (joinsPartition_rel_eq_true E _ _).mp (DisjointSet.Partition.classOf_eq_iff.mp hcl)
      rw [← hinv x, ← hinv y]
      exact (contractMap_eq_iff id E).mpr hj
    · rintro ⟨c, hc⟩
      obtain ⟨v, rfl⟩ := DisjointSet.Partition.mem_components.mp hc
      refine ⟨contractMap id E v, Subtype.ext ?_⟩
      exact DisjointSet.Partition.classOf_eq_iff.mpr
        ((joinsPartition_rel_eq_true E _ _).mpr
          ((contractMap_eq_iff id E).mp (hinv (contractMap id E v))))
  have hcard := Fintype.card_congr (Equiv.ofBijective f hbij)
  rw [Fintype.card_coe] at hcard
  exact hcard.symm

/-- Choosing one representative vertex per connected component of `E_con`. -/
theorem exists_componentReps {n : ℕ} (E_con : Set (Sym2 (Fin n))) :
    ∃ reps : List (Fin n),
      reps.Nodup ∧
      reps.length = (joinsPartition n E_con).numComponents ∧
      (∀ v : Fin n, ∃ r ∈ reps, Joins id E_con r v) := by
  classical
  have hsurj := contractMap_surjective id E_con
  let inv : Quotient (joinsSetoid id E_con) → Fin n := Function.surjInv hsurj
  have hinv_eq : ∀ q, contractMap id E_con (inv q) = q := Function.surjInv_eq hsurj
  have hinv_inj : Function.Injective inv := Function.injective_surjInv hsurj
  let qs := (Finset.univ : Finset (Quotient (joinsSetoid id E_con))).toList
  refine ⟨qs.map inv, (Finset.nodup_toList _).map hinv_inj, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, Finset.card_univ,
      joinsPartition_numComponents_eq_card_quotient]
  · intro v
    refine ⟨inv (contractMap id E_con v),
      List.mem_map.mpr ⟨contractMap id E_con v, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
      (contractMap_eq_iff id E_con).mp (hinv_eq (contractMap id E_con v))⟩

/-- Connectivity in the contracted graph `(Quotient (joinsSetoid id E_con), L)` matches connectivity
in `(Fin n, F₀ ∪ L)` whenever `F₀` has the same connected components as `E_con`. -/
theorem joins_map_contractMap_iff {n : ℕ} {E_con : Set (Sym2 (Fin n))}
    {F₀ L : Set (Sym2 (Fin n))}
    (hF₀ : ∀ u v, Joins id F₀ u v ↔ Joins id E_con u v) (u v : Fin n) :
    Joins (Sym2.map (contractMap id E_con)) L
        (contractMap id E_con u) (contractMap id E_con v) ↔
      Joins id (F₀ ∪ L) u v := by
  constructor
  · intro hj
    suffices ∀ x y : Quotient (joinsSetoid id E_con),
        Joins (Sym2.map (contractMap id E_con)) L x y →
        ∀ a b : Fin n, contractMap id E_con a = x → contractMap id E_con b = y →
        Joins id (F₀ ∪ L) a b from this _ _ hj u v rfl rfl
    intro x y hj'
    induction hj' with
    | refl =>
      intro a b ha hb
      have hab : Joins id E_con a b := (contractMap_eq_iff id E_con).mp (ha.trans hb.symm)
      exact ((hF₀ a b).mpr hab).mono Set.subset_union_left
    | @tail y z _ hstep ih =>
      intro a b ha hb
      obtain ⟨e, heL, heyz⟩ := hstep
      let p := (edgeEndpoints e).1
      let q := (edgeEndpoints e).2
      have hpq : e = s(p, q) := (edgeEndpoints_mk e).symm
      rw [hpq, Sym2.map_mk, Sym2.eq_iff] at heyz
      rcases heyz with ⟨hpy, hqz⟩ | ⟨hpz, hqy⟩
      · have h_ap : Joins id (F₀ ∪ L) a p := ih a p ha hpy
        have h_pq : Joins id (F₀ ∪ L) p q := Joins.of_mem (Set.mem_union_right F₀ heL) hpq
        have h_qb : Joins id (F₀ ∪ L) q b :=
          ((hF₀ q b).mpr ((contractMap_eq_iff id E_con).mp (hqz.trans hb.symm))).mono
            Set.subset_union_left
        exact h_ap.trans (h_pq.trans h_qb)
      · have h_aq : Joins id (F₀ ∪ L) a q := ih a q ha hqy
        have h_qp : Joins id (F₀ ∪ L) q p :=
          Joins.of_mem (Set.mem_union_right F₀ heL) (hpq.trans Sym2.eq_swap)
        have h_pb : Joins id (F₀ ∪ L) p b :=
          ((hF₀ p b).mpr ((contractMap_eq_iff id E_con).mp (hpz.trans hb.symm))).mono
            Set.subset_union_left
        exact h_aq.trans (h_qp.trans h_pb)
  · intro hj
    induction hj with
    | refl => exact Joins.refl _
    | @tail a b _ hstep ih =>
      obtain ⟨e, he, hab⟩ := hstep
      rcases he with heF₀ | heL
      · have heq : contractMap id E_con a = contractMap id E_con b :=
          (contractMap_eq_iff id E_con).mpr ((hF₀ a b).mp (Joins.of_mem heF₀ hab))
        exact heq ▸ ih
      · dsimp only [id_eq] at hab
        exact ih.trans (Joins.of_mem heL (by rw [hab, Sym2.map_mk]))

/-- If `F₀ ∪ L` is acyclic (with `F₀` and `L` disjoint) and `F₀` spans `E_con`, then `L` is acyclic
in the contracted graph `G / E_con`. -/
theorem isAcyclic_map_contractMap_of_union {n : ℕ} {E_con : Set (Sym2 (Fin n))}
    {F₀ L : Set (Sym2 (Fin n))} (hdisj : Disjoint F₀ L)
    (hF₀ : ∀ u v, Joins id F₀ u v ↔ Joins id E_con u v)
    (hacyc : IsAcyclic id (F₀ ∪ L)) :
    IsAcyclic (Sym2.map (contractMap id E_con)) L := by
  rw [isAcyclic_iff]
  intro e heL x y hxy hj
  let a := (edgeEndpoints e).1
  let b := (edgeEndpoints e).2
  have hab : e = s(a, b) := (edgeEndpoints_mk e).symm
  have hxy' : s(contractMap id E_con a, contractMap id E_con b) = s(x, y) := by
    rw [← Sym2.map_mk, ← hab, hxy]
  have hj_ab :
      Joins (Sym2.map (contractMap id E_con)) (L \ {e})
        (contractMap id E_con a) (contractMap id E_con b) := by
    rcases Sym2.eq_iff.mp hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [h1, h2]
    · exact (h1 ▸ h2 ▸ hj).symm
  have hj_union : Joins id (F₀ ∪ (L \ {e})) a b :=
    (joins_map_contractMap_iff hF₀ a b).mp hj_ab
  have hsub : F₀ ∪ (L \ {e}) ⊆ (F₀ ∪ L) \ {e} := by
    rintro g (hgF₀ | ⟨hgL, hne⟩)
    · exact ⟨Or.inl hgF₀, fun heq => Set.disjoint_left.mp hdisj (heq ▸ hgF₀) heL⟩
    · exact ⟨Or.inr hgL, hne⟩
  exact (isAcyclic_iff.mp hacyc) e (Or.inr heL) a b hab (hj_union.mono hsub)

/-- Any acyclic edge set `F` on `Fin n` has at most `n` edges. -/
theorem card_le_n_of_isAcyclic {n : ℕ} {F : Finset (Sym2 (Fin n))}
    (hacyc : IsAcyclic id (F : Set (Sym2 (Fin n)))) : F.card ≤ n := by
  have h := hacyc.card_le (X := (Finset.univ : Finset (Fin n))) (fun _ _ _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Any acyclic edge set `F` on `Fin n` has at most `n - 1` edges. -/
theorem card_le_sub_one_of_isAcyclic {n : ℕ} {F : Finset (Sym2 (Fin n))}
    (hacyc : IsAcyclic id (F : Set (Sym2 (Fin n)))) : F.card ≤ n - 1 := by
  have h := hacyc.card_le (X := (Finset.univ : Finset (Fin n))) (fun _ _ _ _ => Finset.mem_univ _)
  simpa only [Finset.card_univ, Fintype.card_fin] using h

end PartitionBridge

/-! ### Section 4.1: Algorithm 2 and Proposition `proposition:kforests` -/

section KForestAlgorithm

/-- Combined stateful interface for Algorithm 2: DCS paired with `DisjointSet.spec n`. -/
@[expose] def kForestSpec (n : ℕ) : StateTransitionSpec.{0, 0, 0} :=
  specProd (dcsSpec n) (DisjointSet.spec n)

/-- Additive charge on `kForestSpec n` assigning `U_CS` per DCS op and `U_DSU` per DSU op. -/
@[expose] def kForestCharge (n U_CS U_DSU : ℕ) :
    (kForestSpec n).State → (kForestSpec n).Op → ℕ :=
  sumCharge (fun _ _ => U_CS) (fun _ _ => U_DSU)

private theorem kForestCharge_inl {n U_CS U_DSU : ℕ} (st : (kForestSpec n).State) (o : DCSOp n) :
    kForestCharge n U_CS U_DSU st (.inl o) = U_CS := rfl

private theorem kForestCharge_inr {n U_CS U_DSU : ℕ} (st : (kForestSpec n).State)
    (o : (DisjointSet.spec n).Op) :
    kForestCharge n U_CS U_DSU st (.inr o) = U_DSU := rfl

private theorem kfTotalCost_nil (n : ℕ)
    (ch : (kForestSpec n).State → (kForestSpec n).Op → ℕ) (st : (kForestSpec n).State) :
    (kForestSpec n).totalCostTranscript ch st [] = 0 :=
  StateTransitionSpec.totalCostTranscript_nil _ _ _

private theorem kfTotalCost_cons (n : ℕ)
    (ch : (kForestSpec n).State → (kForestSpec n).Op → ℕ)
    (st : (kForestSpec n).State) (step) (tr : (kForestSpec n).Transcript) :
    (kForestSpec n).totalCostTranscript ch st (step :: tr) =
      ch st step.op + (kForestSpec n).totalCostTranscript ch step.nextState tr :=
  StateTransitionSpec.totalCostTranscript_cons _ _ _ _ _

private theorem kfClientRun_call_bind {n : ℕ} {β : Type} {st st' : (kForestSpec n).State}
    {o : (kForestSpec n).Op} {k : (kForestSpec n).Result o → (kForestSpec n).Client β}
    {b : β} {tr : (kForestSpec n).Transcript}
    (h : (kForestSpec n).ClientRun st ((kForestSpec n).call o >>= k) b st' tr) :
    ∃ a st₁ tr₁, (kForestSpec n).step st o st₁ a ∧
      (kForestSpec n).ClientRun st₁ (k a) b st' tr₁ ∧
      tr = ⟨o, a, st₁⟩ :: tr₁ := by
  obtain ⟨a, st₁, tr₀, tr₁, hc, hk, rfl⟩ := StateTransitionSpec.clientRun_bind_iff.mp h
  cases hc with
  | liftBind _ _ _ _ hst hnil =>
    cases hnil
    exact ⟨a, st₁, tr₁, hst, hk, rfl⟩

/-- Phase 1 of Algorithm 2 (lines 422–427): scan `E_con`, testing connectivity in DSU and inserting
spanning-forest edges into DCS forest `F`. -/
@[expose] def phase1SpanningForest {n : ℕ} :
    List (Sym2 (Fin n)) → List (Sym2 (Fin n)) →
    (kForestSpec n).Client (List (Sym2 (Fin n)))
  | [], acc => pure acc
  | e :: es, acc => do
      let p := edgeEndpoints e
      let merged : Bool ← (kForestSpec n).call (.inr (.union p.1 p.2))
      if merged then
        let _ ← (kForestSpec n).call (.inl (.insertF e))
        phase1SpanningForest es (e :: acc)
      else
        phase1SpanningForest es acc

/-- Inner `while` loop of Algorithm 2 (lines 434–439): repeatedly extract cut edges leaving `v`'s
tree in `F` and insert them into `F` and `L`. -/
@[expose] def growTree {n : ℕ} (v : Fin n) :
    ℕ → List (Sym2 (Fin n)) → (kForestSpec n).Client (ℕ × List (Sym2 (Fin n)))
  | 0, acc => pure (0, acc)
  | fuel + 1, acc => do
      let e? : Option (Sym2 (Fin n)) ← (kForestSpec n).call (.inl (.findCutEdge v))
      match e? with
      | none => pure (fuel + 1, acc)
      | some e =>
          let _ ← (kForestSpec n).call (.inl (.insertF e))
          growTree v fuel (e :: acc)

/-- One round of Algorithm 2 (lines 432–440): grow a spanning forest of `H` over all
representatives `reps`. -/
@[expose] def growRound {n : ℕ} :
    List (Fin n) → ℕ → List (Sym2 (Fin n)) →
    (kForestSpec n).Client (ℕ × List (Sym2 (Fin n)))
  | [], fuel, acc => pure (fuel, acc)
  | v :: vs, fuel, acc => do
      let res ← growTree v fuel acc
      growRound vs res.1 res.2

/-- Delete a list of edges from `G` (and `F`) in DCS (lines 441–443). -/
@[expose] def deleteGList {n : ℕ} : List (Sym2 (Fin n)) → (kForestSpec n).Client Unit
  | [] => pure ()
  | e :: es => do
      let _ ← (kForestSpec n).call (.inl (.deleteG e))
      deleteGList es

/-- Delete a list of edges from `F` in DCS (line 447). -/
@[expose] def deleteFList {n : ℕ} : List (Sym2 (Fin n)) → (kForestSpec n).Client Unit
  | [] => pure ()
  | e :: es => do
      let _ ← (kForestSpec n).call (.inl (.deleteF e))
      deleteFList es

/-- Re-insert a list of edges into `G` in DCS (lines 448–450). -/
@[expose] def insertGList {n : ℕ} : List (Sym2 (Fin n)) → (kForestSpec n).Client Unit
  | [] => pure ()
  | e :: es => do
      let _ ← (kForestSpec n).call (.inl (.insertG e))
      insertGList es

/-- `k` forest-extraction rounds of Algorithm 2 (lines 430–444), returning the `k` edge sets
`Fin k → Finset (Sym2 (Fin n))` and their concatenated list `S` for restoration. -/
@[expose] def kForestRounds {n : ℕ} (reps : List (Fin n)) (nH : ℕ) :
    (k : ℕ) → (kForestSpec n).Client ((Fin k → Finset (Sym2 (Fin n))) × List (Sym2 (Fin n)))
  | 0 => pure (Fin.elim0, [])
  | k + 1 => do
      let res ← growRound reps (nH - 1) []
      let _ ← deleteGList res.2
      let rest ← kForestRounds reps nH k
      pure (Fin.cons res.2.toFinset rest.1, res.2 ++ rest.2)

/-- **Algorithm 2 (`algorithm:kforests`, `main.tex:417–452`)**:
Given edge list `econList` of `E_con`, component representatives `reps` (`reps.length = nH`), and
forest count `k`, builds a `k`-forest decomposition of `H = G / E_con` and restores DCS to its
exact initial state `(G, ∅)`. -/
@[expose] def kForestClient {n : ℕ} (econList : List (Sym2 (Fin n))) (reps : List (Fin n))
    (nH k : ℕ) : (kForestSpec n).Client (Fin k → Finset (Sym2 (Fin n))) := do
  let F0 ← phase1SpanningForest econList []
  let res ← kForestRounds reps nH k
  let _ ← deleteFList F0
  let _ ← insertGList res.2
  pure res.1

private theorem phase1_valid_and_post {n U_CS U_DSU : ℕ} (es : List (Sym2 (Fin n))) :
    ∀ {st : (kForestSpec n).State} {acc : List (Sym2 (Fin n))},
      es.toFinset ⊆ st.1.edges →
      st.1.forest = acc.toFinset →
      acc.Nodup →
      st.2 = joinsPartition n (acc.toFinset : Set (Sym2 (Fin n))) →
      (kForestSpec n).DemonicValid st (phase1SpanningForest es acc) ∧
      ∀ {F0 st' tr}, (kForestSpec n).ClientRun st (phase1SpanningForest es acc) F0 st' tr →
        st'.1.edges = st.1.edges ∧
        st'.1.forest = F0.toFinset ∧
        F0.Nodup ∧
        acc.length ≤ F0.length ∧
        F0.toFinset ⊆ acc.toFinset ∪ es.toFinset ∧
        st'.2 = joinsPartition n (F0.toFinset : Set (Sym2 (Fin n))) ∧
        (∀ u v, Joins id (F0.toFinset : Set (Sym2 (Fin n))) u v ↔
          Joins id ((acc.toFinset ∪ es.toFinset : Finset (Sym2 (Fin n))) : Set _) u v) ∧
        (kForestSpec n).totalCostTranscript (kForestCharge n U_CS U_DSU) st tr ≤
          es.length * U_DSU + (F0.length - acc.length) * U_CS := by
  induction es with
  | nil =>
    intro st acc _ hF hnd hp
    refine ⟨.pure _ _, fun {F0 st' tr} hrun => ?_⟩
    cases hrun
    refine ⟨rfl, hF, hnd, le_rfl, by simp, hp, fun u v => by simp, ?_⟩
    rw [kfTotalCost_nil]; exact Nat.zero_le _
  | cons e es ih =>
    intro st acc hsub hF hnd hp
    have heG : e ∈ st.1.edges := hsub (by simp)
    have hesG : es.toFinset ⊆ st.1.edges := fun g hg => hsub (by simp [hg])
    constructor
    · dsimp only [phase1SpanningForest]
      refine .liftBind _ _ trivial fun st₁ merged ⟨h1D, h1P⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      rcases Prod.mk.inj h1P with ⟨h1P_st, h1P_res⟩
      cases merged with
      | false =>
        have hrel : st.2.rel (edgeEndpoints e).1 (edgeEndpoints e).2 = true := by
          simpa [Bool.not_eq_false] using h1P_res.symm
        have hst1P : st₁.2 = st.2 := h1P_st.trans (DisjointSet.Partition.merge_of_rel hrel)
        exact (ih (h1D.symm ▸ hesG) (h1D.symm ▸ hF) hnd (hst1P.trans hp)).1
      | true =>
        have hnotrel : st.2.rel (edgeEndpoints e).1 (edgeEndpoints e).2 = false := by
          simpa [Bool.not_eq_true] using h1P_res.symm
        have hsep : ¬Joins id (st.1.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2 := by
          intro hj
          have := (joinsPartition_rel_eq_true _ _ _).mpr (hF ▸ hj)
          rw [← hp, hnotrel] at this
          cases this
        have he_not_acc : e ∉ acc := fun hm =>
          hsep (Joins.of_mem (Finset.mem_coe.mpr (hF.symm ▸ List.mem_toFinset.mpr hm))
            (edgeEndpoints_mk e).symm)
        refine .liftBind _ _ (by change e ∈ st₁.1.edges; rw [h1D]; exact heG)
          fun st₂ _ ⟨h2D, h2P⟩ => ?_
        dsimp only [PFunctor.FreeM.bind]
        have h2F : st₂.1.forest = (e :: acc).toFinset := by
          have hcond : e ∈ st₁.1.edges ∧
              ¬Joins id (st₁.1.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2 :=
            ⟨h1D.symm ▸ heG, h1D.symm ▸ hsep⟩
          rw [(h2D.2.1 hcond).2, h1D, hF, List.toFinset_cons]
        have h2P_eq : st₂.2 = joinsPartition n ((e :: acc).toFinset : Set (Sym2 (Fin n))) := by
          rw [h2P, h1P_st, hp, List.toFinset_cons, Finset.coe_insert, joinsPartition_insert]
        exact (ih (by rw [h2D.1, h1D]; exact hesG) h2F (List.nodup_cons.mpr ⟨he_not_acc, hnd⟩)
          h2P_eq).1
    · intro F0 st' tr hrun
      dsimp only [phase1SpanningForest] at hrun
      obtain ⟨merged, st₁, tr₁, ⟨h1D, h1P⟩, hrun₁, rfl⟩ := kfClientRun_call_bind hrun
      rcases Prod.mk.inj h1P with ⟨h1P_st, h1P_res⟩
      cases merged with
      | false =>
        have hrel : st.2.rel (edgeEndpoints e).1 (edgeEndpoints e).2 = true := by
          simpa [Bool.not_eq_false] using h1P_res.symm
        have hj_acc : Joins id (acc.toFinset : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2 :=
          (joinsPartition_rel_eq_true _ _ _).mp (hp ▸ hrel)
        have hst1P : st₁.2 = st.2 := h1P_st.trans (DisjointSet.Partition.merge_of_rel hrel)
        obtain ⟨hE', hF', hnd', hlen', hsub', hp', hjoins', hcost'⟩ :=
          (ih (h1D.symm ▸ hesG) (h1D.symm ▸ hF) hnd (hst1P.trans hp)).2 hrun₁
        refine ⟨by rw [hE', h1D], hF', hnd', hlen',
          hsub'.trans (Finset.union_subset_union_right (by intro g hg; simp [hg])), hp',
          fun u v => ?_, ?_⟩
        · rw [hjoins' u v]
          constructor
          · intro hj
            exact hj.mono (Finset.coe_subset.mpr (Finset.union_subset_union_right
              (by intro g hg; simp [hg])))
          · intro hj
            refine hj.of_forall fun g hg a b hab => ?_
            have hg' : g ∈ acc.toFinset ∨ g = e ∨ g ∈ es.toFinset := by
              have hmem := Finset.mem_coe.mp hg
              simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hmem
              tauto
            rcases hg' with hga | rfl | hges
            · exact Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_union_left _ hga)) hab
            · have hja : Joins id (acc.toFinset : Set _) a b := by
                rcases Sym2.eq_iff.mp ((edgeEndpoints_mk g).trans hab) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact h1 ▸ h2 ▸ hj_acc
                · exact (h1 ▸ h2 ▸ hj_acc).symm
              exact hja.mono (Finset.coe_subset.mpr Finset.subset_union_left)
            · exact Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_union_right _ hges)) hab
        · rw [kfTotalCost_cons, kForestCharge_inr]
          dsimp only [List.length_cons] at hcost' ⊢
          have : (es.length + 1) * U_DSU = U_DSU + es.length * U_DSU := by ring
          omega
      | true =>
        have hnotrel : st.2.rel (edgeEndpoints e).1 (edgeEndpoints e).2 = false := by
          simpa [Bool.not_eq_true] using h1P_res.symm
        have hsep : ¬Joins id (st.1.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2 := by
          intro hj
          have := (joinsPartition_rel_eq_true _ _ _).mpr (hF ▸ hj)
          rw [← hp, hnotrel] at this
          cases this
        have he_not_acc : e ∉ acc := fun hm =>
          hsep (Joins.of_mem (Finset.mem_coe.mpr (hF.symm ▸ List.mem_toFinset.mpr hm))
            (edgeEndpoints_mk e).symm)
        obtain ⟨_, st₂, tr₂, ⟨h2D, h2P⟩, hrun₂, rfl⟩ := kfClientRun_call_bind hrun₁
        have h2F : st₂.1.forest = (e :: acc).toFinset := by
          have hcond : e ∈ st₁.1.edges ∧
              ¬Joins id (st₁.1.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2 :=
            ⟨h1D.symm ▸ heG, h1D.symm ▸ hsep⟩
          rw [(h2D.2.1 hcond).2, h1D, hF, List.toFinset_cons]
        have h2P_eq : st₂.2 = joinsPartition n ((e :: acc).toFinset : Set (Sym2 (Fin n))) := by
          rw [h2P, h1P_st, hp, List.toFinset_cons, Finset.coe_insert, joinsPartition_insert]
        obtain ⟨hE', hF', hnd', hlen', hsub', hp', hjoins', hcost'⟩ :=
          (ih (by rw [h2D.1, h1D]; exact hesG) h2F (List.nodup_cons.mpr ⟨he_not_acc, hnd⟩)
            h2P_eq).2 hrun₂
        have hunion_eq :
            (e :: acc).toFinset ∪ es.toFinset = acc.toFinset ∪ (e :: es).toFinset := by
          ext g; simp [List.toFinset_cons]
        refine ⟨by rw [hE', h2D.1, h1D], hF', hnd', by simp only [List.length_cons] at hlen'; omega,
          by rw [← hunion_eq]; exact hsub', hp',
          fun u v => by rw [hjoins' u v, hunion_eq], ?_⟩
        rw [kfTotalCost_cons, kfTotalCost_cons, kForestCharge_inr, kForestCharge_inl]
        dsimp only [List.length_cons] at hlen' hcost' ⊢
        have hmul1 : (es.length + 1) * U_DSU = U_DSU + es.length * U_DSU := by ring
        have hmul2 : (F0.length - acc.length) * U_CS =
            U_CS + (F0.length - (acc.length + 1)) * U_CS := by
          have hsub_eq : F0.length - acc.length = 1 + (F0.length - (acc.length + 1)) := by omega
          rw [hsub_eq, Nat.add_mul, one_mul]
        omega

private theorem growTree_valid_and_post {n U_CS U_DSU : ℕ} (v : Fin n)
    (G_rem F₀ : Finset (Sym2 (Fin n))) (fuel : ℕ) :
    ∀ {st : (kForestSpec n).State} {acc : List (Sym2 (Fin n))},
      st.1.edges = G_rem →
      st.1.forest = F₀ ∪ acc.toFinset →
      Disjoint F₀ acc.toFinset →
      acc.Nodup →
      acc.toFinset ⊆ G_rem →
      (joinsPartition n (st.1.forest : Set (Sym2 (Fin n)))).numComponents ≤ fuel + 1 →
      (kForestSpec n).DemonicValid st (growTree v fuel acc) ∧
      ∀ {res st' tr}, (kForestSpec n).ClientRun st (growTree v fuel acc) res st' tr →
        st'.1.edges = G_rem ∧
        st'.1.forest = F₀ ∪ res.2.toFinset ∧
        Disjoint F₀ res.2.toFinset ∧
        res.2.Nodup ∧
        res.2.toFinset ⊆ G_rem ∧
        acc.toFinset ⊆ res.2.toFinset ∧
        res.1 ≤ fuel ∧
        res.2.length = acc.length + (fuel - res.1) ∧
        (joinsPartition n (st'.1.forest : Set (Sym2 (Fin n)))).numComponents ≤ res.1 + 1 ∧
        (∀ e ∈ G_rem, ∀ a b : Fin n, e = s(a, b) →
          (Joins id (st'.1.forest : Set _) v a ↔ Joins id (st'.1.forest : Set _) v b)) ∧
        (kForestSpec n).totalCostTranscript (kForestCharge n U_CS U_DSU) st tr ≤
          (1 + 2 * (fuel - res.1)) * U_CS := by
  induction fuel with
  | zero =>
    intro st acc hE hF hdisj hnd hsub hcomp
    refine ⟨.pure _ _, fun {res st' tr} hrun => ?_⟩
    cases hrun
    refine ⟨hE, hF, hdisj, hnd, hsub, Subset.rfl, le_rfl, by simp, hcomp, ?_, ?_⟩
    · intro e _ a b _
      have h1 : Joins id (st.1.forest : Set _) v a := joins_of_numComponents_le_one hcomp v a
      have h2 : Joins id (st.1.forest : Set _) v b := joins_of_numComponents_le_one hcomp v b
      exact ⟨fun _ => h2, fun _ => h1⟩
    · rw [kfTotalCost_nil]; exact Nat.zero_le _
  | succ fuel ih =>
    intro st acc hE hF hdisj hnd hsub hcomp
    constructor
    · dsimp only [growTree]
      refine .liftBind _ _ trivial fun st₁ e? ⟨h1D, _⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      obtain ⟨h1eq, h1cut⟩ := h1D
      cases e? with
      | none => exact .pure _ _
      | some e =>
        obtain ⟨heG, a, b, hab, hva, hvb⟩ := h1cut
        have hsep0 : ¬Joins id (st.1.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2 := by
          intro hj
          rcases Sym2.eq_iff.mp ((edgeEndpoints_mk e).trans hab) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hvb (hva.trans (h1 ▸ h2 ▸ hj))
          · exact hvb (hva.trans (h1 ▸ h2 ▸ hj.symm))
        have hsep : ¬Joins id (st₁.1.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2 :=
          h1eq.symm ▸ hsep0
        have he_not_F : e ∉ st.1.forest := fun hm =>
          hsep0 (Joins.of_mem (Finset.mem_coe.mpr hm) (edgeEndpoints_mk e).symm)
        have he_not_F0 : e ∉ F₀ := fun hm => he_not_F (hF.symm ▸ Finset.mem_union_left _ hm)
        have he_not_acc : e ∉ acc := fun hm =>
          he_not_F (hF.symm ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hm))
        refine .liftBind _ _ (by change e ∈ st₁.1.edges; rw [h1eq]; exact heG)
          fun st₂ _ ⟨h2D, _⟩ => ?_
        dsimp only [PFunctor.FreeM.bind]
        have h2E : st₂.1.edges = G_rem := by rw [h2D.1, h1eq, hE]
        have h2F_ins : st₂.1.forest = Insert.insert e st.1.forest := by
          rw [(h2D.2.1 ⟨h1eq.symm ▸ heG, hsep⟩).2, h1eq]
        have h2F : st₂.1.forest = F₀ ∪ (e :: acc).toFinset := by
          rw [h2F_ins, hF, List.toFinset_cons, Finset.union_insert]
        have h2disj : Disjoint F₀ (e :: acc).toFinset := by
          rw [List.toFinset_cons, Finset.disjoint_insert_right]
          exact ⟨he_not_F0, hdisj⟩
        have h2sub : (e :: acc).toFinset ⊆ G_rem := by
          rw [List.toFinset_cons]
          exact Finset.insert_subset (hE ▸ heG) hsub
        have h2comp : (joinsPartition n (st₂.1.forest : Set _)).numComponents ≤ fuel + 1 := by
          rw [h2F_ins, Finset.coe_insert]
          have hdec := joinsPartition_numComponents_insert
            (st.1.forest : Set (Sym2 (Fin n))) hsep0
          omega
        exact (ih h2E h2F h2disj (List.nodup_cons.mpr ⟨he_not_acc, hnd⟩) h2sub h2comp).1
    · intro res st' tr hrun
      dsimp only [growTree] at hrun
      obtain ⟨e?, st₁, tr₁, ⟨⟨h1eq, h1cut⟩, _⟩, hrun₁, rfl⟩ := kfClientRun_call_bind hrun
      cases e? with
      | none =>
        cases hrun₁
        refine ⟨h1eq ▸ hE, h1eq ▸ hF, hdisj, hnd, hsub, Subset.rfl, le_rfl, by simp,
          h1eq ▸ hcomp, fun e he a b hab => h1eq ▸ h1cut e (hE.symm ▸ he) a b hab, ?_⟩
        rw [kfTotalCost_cons, kfTotalCost_nil, kForestCharge_inl]
        simp only [Nat.sub_self, mul_zero, add_zero, one_mul]
        omega
      | some e =>
        obtain ⟨heG, a, b, hab, hva, hvb⟩ := h1cut
        have hsep0 : ¬Joins id (st.1.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2 := by
          intro hj
          rcases Sym2.eq_iff.mp ((edgeEndpoints_mk e).trans hab) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hvb (hva.trans (h1 ▸ h2 ▸ hj))
          · exact hvb (hva.trans (h1 ▸ h2 ▸ hj.symm))
        have hsep : ¬Joins id (st₁.1.forest : Set _) (edgeEndpoints e).1 (edgeEndpoints e).2 :=
          h1eq.symm ▸ hsep0
        have he_not_F : e ∉ st.1.forest := fun hm =>
          hsep0 (Joins.of_mem (Finset.mem_coe.mpr hm) (edgeEndpoints_mk e).symm)
        have he_not_F0 : e ∉ F₀ := fun hm => he_not_F (hF.symm ▸ Finset.mem_union_left _ hm)
        have he_not_acc : e ∉ acc := fun hm =>
          he_not_F (hF.symm ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hm))
        obtain ⟨_, st₂, tr₂, ⟨h2D, _⟩, hrun₂, rfl⟩ := kfClientRun_call_bind hrun₁
        have h2E : st₂.1.edges = G_rem := by rw [h2D.1, h1eq, hE]
        have h2F_ins : st₂.1.forest = Insert.insert e st.1.forest := by
          rw [(h2D.2.1 ⟨h1eq.symm ▸ heG, hsep⟩).2, h1eq]
        have h2F : st₂.1.forest = F₀ ∪ (e :: acc).toFinset := by
          rw [h2F_ins, hF, List.toFinset_cons, Finset.union_insert]
        have h2disj : Disjoint F₀ (e :: acc).toFinset := by
          rw [List.toFinset_cons, Finset.disjoint_insert_right]
          exact ⟨he_not_F0, hdisj⟩
        have h2sub : (e :: acc).toFinset ⊆ G_rem := by
          rw [List.toFinset_cons]
          exact Finset.insert_subset (hE ▸ heG) hsub
        have h2comp : (joinsPartition n (st₂.1.forest : Set _)).numComponents ≤ fuel + 1 := by
          rw [h2F_ins, Finset.coe_insert]
          have hdec := joinsPartition_numComponents_insert
            (st.1.forest : Set (Sym2 (Fin n))) hsep0
          omega
        obtain ⟨hE', hF', hdisj', hnd', hsub', hacc', hle', hlen', hcomp', hcut', hcost'⟩ :=
          (ih h2E h2F h2disj (List.nodup_cons.mpr ⟨he_not_acc, hnd⟩) h2sub h2comp).2 hrun₂
        refine ⟨hE', hF', hdisj', hnd', hsub',
          (by intro g hg; exact hacc' (by simp [hg])),
          by omega, by simp only [List.length_cons] at hlen'; omega, hcomp', hcut', ?_⟩
        rw [kfTotalCost_cons, kfTotalCost_cons]
        dsimp only
        rw [kForestCharge_inl, kForestCharge_inl]
        have : (1 + 2 * (fuel - res.1)) * U_CS + 2 * U_CS =
            (1 + 2 * (fuel + 1 - res.1)) * U_CS := by
          have : fuel + 1 - res.1 = (fuel - res.1) + 1 := by omega
          rw [this]; ring
        omega

private theorem growRound_valid_and_post {n U_CS U_DSU : ℕ}
    (G_rem F₀ : Finset (Sym2 (Fin n))) (reps : List (Fin n)) :
    ∀ {st : (kForestSpec n).State} {fuel : ℕ} {acc : List (Sym2 (Fin n))},
      st.1.edges = G_rem →
      st.1.forest = F₀ ∪ acc.toFinset →
      Disjoint F₀ acc.toFinset →
      acc.Nodup →
      acc.toFinset ⊆ G_rem →
      (joinsPartition n (st.1.forest : Set (Sym2 (Fin n)))).numComponents ≤ fuel + 1 →
      (kForestSpec n).DemonicValid st (growRound reps fuel acc) ∧
      ∀ {res st' tr}, (kForestSpec n).ClientRun st (growRound reps fuel acc) res st' tr →
        st'.1.edges = G_rem ∧
        st'.1.forest = F₀ ∪ res.2.toFinset ∧
        Disjoint F₀ res.2.toFinset ∧
        res.2.Nodup ∧
        res.2.toFinset ⊆ G_rem ∧
        acc.toFinset ⊆ res.2.toFinset ∧
        res.1 ≤ fuel ∧
        res.2.length = acc.length + (fuel - res.1) ∧
        (∀ v ∈ reps, ∀ e ∈ G_rem, ∀ a b : Fin n, e = s(a, b) →
          Joins id (F₀ : Set _) v a → Joins id (st'.1.forest : Set _) a b) ∧
        (kForestSpec n).totalCostTranscript (kForestCharge n U_CS U_DSU) st tr ≤
          (reps.length + 2 * (fuel - res.1)) * U_CS := by
  induction reps with
  | nil =>
    intro st fuel acc hE hF hdisj hnd hsub _
    refine ⟨.pure _ _, fun {res st' tr} hrun => ?_⟩
    cases hrun
    refine ⟨hE, hF, hdisj, hnd, hsub, Subset.rfl, le_rfl, by simp, fun _ h => by simp at h, ?_⟩
    rw [kfTotalCost_nil]; exact Nat.zero_le _
  | cons v vs ih =>
    intro st fuel acc hE hF hdisj hnd hsub hcomp
    have hgt := growTree_valid_and_post (U_CS := U_CS) (U_DSU := U_DSU) v G_rem F₀ fuel
      hE hF hdisj hnd hsub hcomp
    constructor
    · dsimp only [growRound]
      refine StateTransitionSpec.DemonicValid.bind hgt.1 fun res₁ st₁ tr₁ hrun₁ => ?_
      obtain ⟨hE1, hF1, hdisj1, hnd1, hsub1, _, _, _, hcomp1, _, _⟩ := hgt.2 hrun₁
      exact (ih hE1 hF1 hdisj1 hnd1 hsub1 hcomp1).1
    · intro res st' tr hrun
      dsimp only [growRound] at hrun
      obtain ⟨res₁, st₁, tr₁, tr₂, hrun₁, hrun₂, rfl⟩ :=
        StateTransitionSpec.clientRun_bind_iff.mp hrun
      obtain ⟨hE1, hF1, hdisj1, hnd1, hsub1, hacc1, hle1, hlen1, hcomp1, hcut1, hcost1⟩ :=
        hgt.2 hrun₁
      obtain ⟨hE2, hF2, hdisj2, hnd2, hsub2, hacc2, hle2, hlen2, hjoin2, hcost2⟩ :=
        (ih hE1 hF1 hdisj1 hnd1 hsub1 hcomp1).2 hrun₂
      refine ⟨hE2, hF2, hdisj2, hnd2, hsub2, hacc1.trans hacc2, hle2.trans hle1,
        by omega, ?_, ?_⟩
      · intro r hr e he a b hab hra
        rcases List.mem_cons.mp hr with rfl | hvs
        · have hsubF : (st₁.1.forest : Set (Sym2 (Fin n))) ⊆
              (st'.1.forest : Set (Sym2 (Fin n))) := by
            rw [hF1, hF2]
            exact Finset.coe_subset.mpr (Finset.union_subset_union_right hacc2)
          have hsubF0 : (F₀ : Set (Sym2 (Fin n))) ⊆ (st₁.1.forest : Set (Sym2 (Fin n))) := by
            rw [hF1]; exact Finset.coe_subset.mpr Finset.subset_union_left
          have hra1 : Joins id (st₁.1.forest : Set _) r a := hra.mono hsubF0
          have hrb1 : Joins id (st₁.1.forest : Set _) r b := (hcut1 e he a b hab).mp hra1
          exact (hra1.symm.trans hrb1).mono hsubF
        · exact hjoin2 r hvs e he a b hab hra
      · rw [StateTransitionSpec.totalCostTranscript_append _ hrun₁.validTranscript _]
        have hlen_add : (v :: vs).length + 2 * (fuel - res.1) =
            (1 + 2 * (fuel - res₁.1)) + (vs.length + 2 * (res₁.1 - res.1)) := by
          simp only [List.length_cons]; omega
        rw [hlen_add, Nat.add_mul]
        exact Nat.add_le_add hcost1 hcost2

private theorem deleteGList_valid_and_post {n U_CS U_DSU : ℕ} (L : List (Sym2 (Fin n))) :
    ∀ {st : (kForestSpec n).State},
      L.Nodup →
      L.toFinset ⊆ st.1.edges →
      (kForestSpec n).DemonicValid st (deleteGList L) ∧
      ∀ {a st' tr}, (kForestSpec n).ClientRun st (deleteGList L) a st' tr →
        st'.1.edges = st.1.edges \ L.toFinset ∧
        st'.1.forest = st.1.forest \ L.toFinset ∧
        (kForestSpec n).totalCostTranscript (kForestCharge n U_CS U_DSU) st tr ≤
          L.length * U_CS := by
  induction L with
  | nil =>
    intro st _ _
    refine ⟨.pure _ _, fun hrun => ?_⟩
    cases hrun
    exact ⟨by simp, by simp, by rw [kfTotalCost_nil]; exact Nat.zero_le _⟩
  | cons e es ih =>
    intro st hnd hsub
    obtain ⟨he_not, hnd'⟩ := List.nodup_cons.mp hnd
    have heG : e ∈ st.1.edges := hsub (by simp)
    have hesG : es.toFinset ⊆ st.1.edges.erase e := fun g hg =>
      Finset.mem_erase.mpr ⟨fun h => he_not (h ▸ List.mem_toFinset.mp hg), hsub (by simp [hg])⟩
    constructor
    · dsimp only [deleteGList]
      refine .liftBind _ _ heG fun st₁ _ ⟨⟨h1E, _⟩, _⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      exact (ih hnd' (h1E.symm ▸ hesG)).1
    · intro a st' tr hrun
      dsimp only [deleteGList] at hrun
      obtain ⟨_, st₁, tr₁, ⟨⟨h1E, h1F⟩, _⟩, hrun₁, rfl⟩ := kfClientRun_call_bind hrun
      obtain ⟨hE', hF', hcost'⟩ := (ih hnd' (h1E.symm ▸ hesG)).2 hrun₁
      refine ⟨by
          rw [hE', h1E, List.toFinset_cons]
          ext g; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto,
        by
          rw [hF', h1F, List.toFinset_cons]
          ext g; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto,
        ?_⟩
      rw [kfTotalCost_cons, kForestCharge_inl]
      dsimp only [List.length_cons] at hcost' ⊢
      have : (es.length + 1) * U_CS = U_CS + es.length * U_CS := by ring
      omega

private theorem deleteFList_valid_and_post {n U_CS U_DSU : ℕ} (L : List (Sym2 (Fin n))) :
    ∀ {st : (kForestSpec n).State},
      (kForestSpec n).DemonicValid st (deleteFList L) ∧
      ∀ {a st' tr}, (kForestSpec n).ClientRun st (deleteFList L) a st' tr →
        st'.1.edges = st.1.edges ∧
        st'.1.forest = st.1.forest \ L.toFinset ∧
        (kForestSpec n).totalCostTranscript (kForestCharge n U_CS U_DSU) st tr ≤
          L.length * U_CS := by
  induction L with
  | nil =>
    intro st
    refine ⟨.pure _ _, fun hrun => ?_⟩
    cases hrun
    exact ⟨rfl, by simp, by rw [kfTotalCost_nil]; exact Nat.zero_le _⟩
  | cons e es ih =>
    intro st
    constructor
    · dsimp only [deleteFList]
      refine .liftBind _ _ trivial fun st₁ _ _ => ?_
      dsimp only [PFunctor.FreeM.bind]
      exact (ih (st := st₁)).1
    · intro a st' tr hrun
      dsimp only [deleteFList] at hrun
      obtain ⟨_, st₁, tr₁, ⟨h1D, _⟩, hrun₁, rfl⟩ := kfClientRun_call_bind hrun
      obtain ⟨hE', hF', hcost'⟩ := (ih (st := st₁)).2 hrun₁
      have h1F : st₁.1.forest = st.1.forest.erase e := by
        by_cases hm : e ∈ st.1.forest
        · exact (h1D.2.1 hm).2
        · rw [(h1D.2.2 hm).2, Finset.erase_eq_of_notMem hm]
      refine ⟨hE'.trans h1D.1,
        by
          rw [hF', h1F, List.toFinset_cons]
          ext g; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto,
        ?_⟩
      rw [kfTotalCost_cons, kForestCharge_inl]
      dsimp only [List.length_cons] at hcost' ⊢
      have : (es.length + 1) * U_CS = U_CS + es.length * U_CS := by ring
      omega

private theorem insertGList_valid_and_post {n U_CS U_DSU : ℕ} (L : List (Sym2 (Fin n))) :
    ∀ {st : (kForestSpec n).State},
      L.Nodup →
      (∀ e ∈ L, ¬e.IsDiag) →
      Disjoint L.toFinset st.1.edges →
      (kForestSpec n).DemonicValid st (insertGList L) ∧
      ∀ {a st' tr}, (kForestSpec n).ClientRun st (insertGList L) a st' tr →
        st'.1.edges = st.1.edges ∪ L.toFinset ∧
        st'.1.forest = st.1.forest ∧
        (kForestSpec n).totalCostTranscript (kForestCharge n U_CS U_DSU) st tr ≤
          L.length * U_CS := by
  induction L with
  | nil =>
    intro st _ _ _
    refine ⟨.pure _ _, fun hrun => ?_⟩
    cases hrun
    exact ⟨by simp, rfl, by rw [kfTotalCost_nil]; exact Nat.zero_le _⟩
  | cons e es ih =>
    intro st hnd hloopless hdisj
    obtain ⟨he_not, hnd'⟩ := List.nodup_cons.mp hnd
    have he_nd : ¬e.IsDiag := hloopless e List.mem_cons_self
    have he_not_E : e ∉ st.1.edges := Finset.disjoint_left.mp hdisj (by simp)
    have hes_disj : Disjoint es.toFinset (Insert.insert e st.1.edges) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨fun hm => he_not (List.mem_toFinset.mp hm),
        hdisj.mono_left (by intro g hg; simp [hg])⟩
    constructor
    · dsimp only [insertGList]
      refine .liftBind _ _ ⟨he_nd, he_not_E⟩ fun st₁ _ ⟨⟨h1E, _⟩, _⟩ => ?_
      dsimp only [PFunctor.FreeM.bind]
      exact (ih hnd' (fun g hg => hloopless g (List.mem_cons_of_mem e hg)) (h1E.symm ▸ hes_disj)).1
    · intro a st' tr hrun
      dsimp only [insertGList] at hrun
      obtain ⟨_, st₁, tr₁, ⟨⟨h1E, h1F⟩, _⟩, hrun₁, rfl⟩ := kfClientRun_call_bind hrun
      obtain ⟨hE', hF', hcost'⟩ := (ih hnd'
        (fun g hg => hloopless g (List.mem_cons_of_mem e hg)) (h1E.symm ▸ hes_disj)).2 hrun₁
      refine ⟨by rw [hE', h1E, List.toFinset_cons]; ext g; simp,
        hF'.trans h1F, ?_⟩
      rw [kfTotalCost_cons, kForestCharge_inl]
      dsimp only [List.length_cons] at hcost' ⊢
      have : (es.length + 1) * U_CS = U_CS + es.length * U_CS := by ring
      omega

private theorem kForestRounds_valid_and_post {n U_CS U_DSU : ℕ}
    {E_con : Set (Sym2 (Fin n))} (reps : List (Fin n)) (nH : ℕ)
    (hreps_len : reps.length = nH)
    (hreps_cov : ∀ v : Fin n, ∃ r ∈ reps, Joins id E_con r v)
    (F₀ : Finset (Sym2 (Fin n)))
    (hF₀_joins : ∀ u v, Joins id (F₀ : Set _) u v ↔ Joins id E_con u v)
    (hF₀_comp : (joinsPartition n (F₀ : Set _)).numComponents = nH)
    (k : ℕ) :
    ∀ {st : (kForestSpec n).State},
      st.1.forest = F₀ →
      (kForestSpec n).DemonicValid st (kForestRounds reps nH k) ∧
      ∀ {res st' tr}, (kForestSpec n).ClientRun st (kForestRounds reps nH k) res st' tr →
        st'.1.forest = F₀ ∧
        st'.1.edges = st.1.edges \ res.2.toFinset ∧
        res.2.Nodup ∧
        res.2.toFinset ⊆ st.1.edges ∧
        res.2.length ≤ k * nH ∧
        res.2.toFinset = forestUnion res.1 ∧
        IsKForestDecomposition (Sym2.map (contractMap id E_con)) st.1.edges k res.1 ∧
        (kForestSpec n).totalCostTranscript (kForestCharge n U_CS U_DSU) st tr ≤
          4 * k * nH * U_CS := by
  induction k with
  | zero =>
    intro st hF
    refine ⟨.pure _ _, fun {res st' tr} hrun => ?_⟩
    cases hrun
    refine ⟨hF, by simp, List.nodup_nil, Finset.empty_subset _, Nat.zero_le _, by
      ext e; simp [mem_forestUnion_iff],
      isKForestDecomposition_iff.mpr (fun i => Fin.elim0 i), ?_⟩
    rw [kfTotalCost_nil]; exact Nat.zero_le _
  | succ k ih =>
    intro st hF
    have hcomp_le : (joinsPartition n (st.1.forest : Set _)).numComponents ≤ (nH - 1) + 1 := by
      rw [hF, hF₀_comp]; omega
    have hgr := growRound_valid_and_post (U_CS := U_CS) (U_DSU := U_DSU) st.1.edges F₀ reps
      rfl (by rw [hF]; simp) (by simp) List.nodup_nil (by simp) hcomp_le
    constructor
    · dsimp only [kForestRounds]
      refine StateTransitionSpec.DemonicValid.bind hgr.1 fun res₁ st₁ tr₁ hrun₁ => ?_
      obtain ⟨hE1, hF1, hdisj1, hnd1, hsub1, _, _, _, _, _⟩ := hgr.2 hrun₁
      have hdel := deleteGList_valid_and_post (U_CS := U_CS) (U_DSU := U_DSU) res₁.2
        (st := st₁) hnd1 (hE1.symm ▸ hsub1)
      refine StateTransitionSpec.DemonicValid.bind hdel.1 fun _ st₂ tr₂ hrun₂ => ?_
      obtain ⟨_, hF2, _⟩ := hdel.2 hrun₂
      have hF2_eq : st₂.1.forest = F₀ := by
        rw [hF2, hF1, Finset.union_sdiff_cancel_right hdisj1]
      exact StateTransitionSpec.DemonicValid.bind (ih hF2_eq).1 fun _ _ _ _ => .pure _ _
    · intro res st' tr hrun
      dsimp only [kForestRounds] at hrun
      obtain ⟨res₁, st₁, tr₁, trRest₁, hrun₁, hrunRest₁, rfl⟩ :=
        StateTransitionSpec.clientRun_bind_iff.mp hrun
      obtain ⟨_, st₂, tr₂, trRest₂, hrun₂, hrunRest₂, rfl⟩ :=
        StateTransitionSpec.clientRun_bind_iff.mp hrunRest₁
      obtain ⟨rest, st₃, tr₃, tr₄, hrun₃, hrun₄, rfl⟩ :=
        StateTransitionSpec.clientRun_bind_iff.mp hrunRest₂
      cases hrun₄
      obtain ⟨hE1, hF1, hdisj1, hnd1, hsub1, _, hle1, hlen1, hjoin1, hcost1⟩ := hgr.2 hrun₁
      have hdel := deleteGList_valid_and_post (U_CS := U_CS) (U_DSU := U_DSU) res₁.2
        (st := st₁) hnd1 (hE1.symm ▸ hsub1)
      obtain ⟨hE2, hF2, hcost2⟩ := hdel.2 hrun₂
      have hF2_eq : st₂.1.forest = F₀ := by
        rw [hF2, hF1, Finset.union_sdiff_cancel_right hdisj1]
      have hE2_eq : st₂.1.edges = st.1.edges \ res₁.2.toFinset := by rw [hE2, hE1]
      obtain ⟨hF3, hE3, hnd3, hsub3, hlen3, hunion3, hdecomp3, hcost3⟩ := (ih hF2_eq).2 hrun₃
      have hdisj_13 : Disjoint res₁.2.toFinset rest.2.toFinset := by
        rw [Finset.disjoint_left]
        intro e he1 he3
        have := hE2_eq ▸ hsub3 he3
        exact (Finset.mem_sdiff.mp this).2 he1
      have hnd_all : (res₁.2 ++ rest.2).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd1, hnd3, fun e he1 e' he3 heq =>
          Finset.disjoint_left.mp hdisj_13 (List.mem_toFinset.mpr he1)
            (List.mem_toFinset.mpr (heq ▸ he3))⟩
      have hsub_all : (res₁.2 ++ rest.2).toFinset ⊆ st.1.edges := by
        rw [List.toFinset_append]
        exact Finset.union_subset hsub1 (hsub3.trans (hE2_eq ▸ Finset.sdiff_subset))
      have hlen1_le : res₁.2.length ≤ nH := by simp at hlen1; omega
      have hspan0 : IsSpanningForest (Sym2.map (contractMap id E_con)) st.1.edges
          res₁.2.toFinset := by
        refine ⟨hsub1, ?_, ?_⟩
        · exact isAcyclic_map_contractMap_of_union (Finset.disjoint_coe.mpr hdisj1) hF₀_joins
            (by rw [← Finset.coe_union, ← hF1]; exact st₁.1.acyclic)
        · intro e he x y hxy
          let a := (edgeEndpoints e).1
          let b := (edgeEndpoints e).2
          have hab : e = s(a, b) := (edgeEndpoints_mk e).symm
          obtain ⟨r, hr, hra⟩ := hreps_cov a
          have hab_F1 : Joins id (st₁.1.forest : Set _) a b :=
            hjoin1 r hr e he a b hab ((hF₀_joins r a).mpr hra)
          have hmap_ab : Joins (Sym2.map (contractMap id E_con)) (res₁.2.toFinset : Set _)
              (contractMap id E_con a) (contractMap id E_con b) :=
            (joins_map_contractMap_iff hF₀_joins a b).mpr (by
              rw [← Finset.coe_union, ← hF1]; exact hab_F1)
          have hxy' : s(contractMap id E_con a, contractMap id E_con b) = s(x, y) := by
            rw [← Sym2.map_mk, ← hab, hxy]
          rcases Sym2.eq_iff.mp hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rwa [← h1, ← h2]
          · exact (h1 ▸ h2 ▸ hmap_ab).symm
      refine ⟨hF3, ?_, hnd_all, hsub_all, ?_, ?_, ?_, ?_⟩
      · rw [hE3, hE2_eq, List.toFinset_append]
        ext e; simp [Finset.mem_sdiff]; tauto
      · rw [List.length_append]
        have : (k + 1) * nH = nH + k * nH := by ring
        omega
      · ext e
        rw [List.toFinset_append, Finset.mem_union, hunion3, mem_forestUnion_iff,
          mem_forestUnion_iff]
        constructor
        · rintro (h | ⟨i, hi⟩)
          · exact ⟨0, h⟩
          · exact ⟨i.succ, hi⟩
        · rintro ⟨i, hi⟩
          refine Fin.cases ?_ ?_ i hi
          · intro h; exact Or.inl h
          · intro j hj; exact Or.inr ⟨j, hj⟩
      · rw [isKForestDecomposition_iff]
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa [Fin.cons_zero] using hspan0
        · intro j
          have hsp := (isKForestDecomposition_iff.mp hdecomp3) j
          rw [hE2_eq] at hsp
          have hsdiff_eq :
              (st.1.edges \ res₁.2.toFinset) \
                (Finset.univ.filter (· < j)).biUnion rest.1 =
              st.1.edges \
                (Finset.univ.filter (· < j.succ)).biUnion (Fin.cons res₁.2.toFinset rest.1) := by
            ext e
            simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
              true_and, not_exists, not_and]
            constructor
            · rintro ⟨⟨heG, he1⟩, hprev⟩
              refine ⟨heG, fun m hm => ?_⟩
              refine Fin.cases ?_ ?_ m hm
              · intro _; exact he1
              · intro m' hm'; exact hprev m' (Fin.succ_lt_succ_iff.mp hm')
            · rintro ⟨heG, hall⟩
              exact ⟨⟨heG, hall 0 (Fin.succ_pos j)⟩,
                fun m hm => hall m.succ (Fin.succ_lt_succ_iff.mpr hm)⟩
          simpa only [Fin.cons_succ, hsdiff_eq] using hsp
      · rw [StateTransitionSpec.totalCostTranscript_append _ hrun₁.validTranscript _,
          StateTransitionSpec.totalCostTranscript_append _ hrun₂.validTranscript _,
          StateTransitionSpec.totalCostTranscript_append _ hrun₃.validTranscript _,
          kfTotalCost_nil]
        have hc1 : (reps.length + 2 * (nH - 1 - res₁.1)) * U_CS ≤ 3 * nH * U_CS := by
          rw [hreps_len]
          exact Nat.mul_le_mul_right U_CS (by omega)
        have hc2 : res₁.2.length * U_CS ≤ nH * U_CS := Nat.mul_le_mul_right U_CS hlen1_le
        have htot : 3 * nH * U_CS + nH * U_CS + 4 * k * nH * U_CS =
            4 * (k + 1) * nH * U_CS := by ring
        omega

/-- Core demonic-validity, correctness, restoration, and cost theorem for Algorithm 2
(`kForestClient`). -/
theorem kForestClient_valid_and_post {n U_CS U_DSU : ℕ}
    {s₀ : DCSState n} (hFempty : s₀.forest = ∅)
    {E_con : Finset (Sym2 (Fin n))} (hEcon : E_con ⊆ s₀.edges)
    {econList : List (Sym2 (Fin n))} (hecon_nd : econList.Nodup)
    (hecon_eq : econList.toFinset = E_con)
    {reps : List (Fin n)} {nH : ℕ}
    (hreps_len : reps.length = nH)
    (hreps_cov : ∀ v : Fin n, ∃ r ∈ reps, Joins id (E_con : Set (Sym2 (Fin n))) r v)
    (hnH : (joinsPartition n (E_con : Set (Sym2 (Fin n)))).numComponents = nH)
    (k : ℕ) :
    let st₀ : (kForestSpec n).State := (s₀, DisjointSet.Partition.discrete n)
    (kForestSpec n).DemonicValid st₀ (kForestClient econList reps nH k) ∧
    ∀ {F st' tr}, (kForestSpec n).ClientRun st₀ (kForestClient econList reps nH k) F st' tr →
      st'.1.edges = s₀.edges ∧
      st'.1.forest = ∅ ∧
      IsKForestDecomposition (Sym2.map (contractMap id (E_con : Set (Sym2 (Fin n)))))
        s₀.edges k F ∧
      (kForestSpec n).totalCostTranscript (kForestCharge n U_CS U_DSU) st₀ tr ≤
        (2 * n + 5 * k * nH) * U_CS + E_con.card * U_DSU := by
  intro st₀
  have hp1 := phase1_valid_and_post (U_CS := U_CS) (U_DSU := U_DSU) econList (st := st₀)
    (acc := []) (by rw [hecon_eq]; exact hEcon) (by simpa using hFempty) List.nodup_nil
    (by simp [st₀, joinsPartition_empty])
  have hecon_len : econList.length = E_con.card := by
    rw [← hecon_eq, List.toFinset_card_of_nodup hecon_nd]
  constructor
  · dsimp only [kForestClient]
    refine StateTransitionSpec.DemonicValid.bind hp1.1 fun F0 st₁ tr₁ hrun₁ => ?_
    obtain ⟨h1E, h1F, h1nd, _, _, _, h1joins, _⟩ := hp1.2 hrun₁
    have hF0_joins : ∀ u v, Joins id (F0.toFinset : Set (Sym2 (Fin n))) u v ↔
        Joins id (E_con : Set (Sym2 (Fin n))) u v := by
      intro u v; simpa [hecon_eq] using h1joins u v
    have hF0_comp : (joinsPartition n (F0.toFinset : Set _)).numComponents = nH := by
      rw [joinsPartition_eq_of_joins_iff hF0_joins, hnH]
    have hkr := kForestRounds_valid_and_post (U_CS := U_CS) (U_DSU := U_DSU)
      reps nH hreps_len hreps_cov F0.toFinset hF0_joins hF0_comp k h1F
    refine StateTransitionSpec.DemonicValid.bind hkr.1 fun res st₂ tr₂ hrun₂ => ?_
    obtain ⟨h2F, h2E, h2nd, h2sub, _, _, _, _⟩ := hkr.2 hrun₂
    have hdf := deleteFList_valid_and_post (U_CS := U_CS) (U_DSU := U_DSU) F0 (st := st₂)
    refine StateTransitionSpec.DemonicValid.bind hdf.1 fun _ st₃ tr₃ hrun₃ => ?_
    obtain ⟨h3E, _, _⟩ := hdf.2 hrun₃
    have hloopless_res : ∀ e ∈ res.2, ¬e.IsDiag := fun e he =>
      s₀.loopless e (h1E ▸ h2sub (List.mem_toFinset.mpr he))
    have hdisj_res : Disjoint res.2.toFinset st₃.1.edges := by
      rw [h3E, h2E]
      exact Finset.disjoint_sdiff
    have hig := insertGList_valid_and_post (U_CS := U_CS) (U_DSU := U_DSU) res.2
      (st := st₃) h2nd hloopless_res hdisj_res
    exact StateTransitionSpec.DemonicValid.bind hig.1 fun _ _ _ _ => .pure _ _
  · intro F st' tr hrun
    dsimp only [kForestClient] at hrun
    obtain ⟨F0, st₁, tr₁, trR₁, hrun₁, hrunR₁, rfl⟩ :=
      StateTransitionSpec.clientRun_bind_iff.mp hrun
    obtain ⟨res, st₂, tr₂, trR₂, hrun₂, hrunR₂, rfl⟩ :=
      StateTransitionSpec.clientRun_bind_iff.mp hrunR₁
    obtain ⟨_, st₃, tr₃, trR₃, hrun₃, hrunR₃, rfl⟩ :=
      StateTransitionSpec.clientRun_bind_iff.mp hrunR₂
    obtain ⟨_, st₄, tr₄, tr₅, hrun₄, hrun₅, rfl⟩ :=
      StateTransitionSpec.clientRun_bind_iff.mp hrunR₃
    cases hrun₅
    obtain ⟨h1E, h1F, h1nd, _, _, _, h1joins, hcost1⟩ := hp1.2 hrun₁
    have hF0_joins : ∀ u v, Joins id (F0.toFinset : Set (Sym2 (Fin n))) u v ↔
        Joins id (E_con : Set (Sym2 (Fin n))) u v := by
      intro u v; simpa [hecon_eq] using h1joins u v
    have hF0_comp : (joinsPartition n (F0.toFinset : Set _)).numComponents = nH := by
      rw [joinsPartition_eq_of_joins_iff hF0_joins, hnH]
    have hF0_len : F0.length ≤ n := by
      rw [← List.toFinset_card_of_nodup h1nd, ← h1F]
      exact card_le_n_of_isAcyclic st₁.1.acyclic
    have hkr := kForestRounds_valid_and_post (U_CS := U_CS) (U_DSU := U_DSU)
      reps nH hreps_len hreps_cov F0.toFinset hF0_joins hF0_comp k h1F
    obtain ⟨h2F, h2E, h2nd, h2sub, h2len, _, h2decomp, hcost2⟩ := hkr.2 hrun₂
    have hdf := deleteFList_valid_and_post (U_CS := U_CS) (U_DSU := U_DSU) F0 (st := st₂)
    obtain ⟨h3E, h3F, hcost3⟩ := hdf.2 hrun₃
    have hloopless_res : ∀ e ∈ res.2, ¬e.IsDiag := fun e he =>
      s₀.loopless e (h1E ▸ h2sub (List.mem_toFinset.mpr he))
    have hdisj_res : Disjoint res.2.toFinset st₃.1.edges := by
      rw [h3E, h2E]
      exact Finset.disjoint_sdiff
    have hig := insertGList_valid_and_post (U_CS := U_CS) (U_DSU := U_DSU) res.2
      (st := st₃) h2nd hloopless_res hdisj_res
    obtain ⟨h4E, h4F, hcost4⟩ := hig.2 hrun₄
    refine ⟨?_, ?_, h1E ▸ h2decomp, ?_⟩
    · rw [h4E, h3E, h2E, Finset.sdiff_union_of_subset h2sub, h1E]
    · rw [h4F, h3F, h2F, Finset.sdiff_self]
    · rw [StateTransitionSpec.totalCostTranscript_append _ hrun₁.validTranscript _,
        StateTransitionSpec.totalCostTranscript_append _ hrun₂.validTranscript _,
        StateTransitionSpec.totalCostTranscript_append _ hrun₃.validTranscript _,
        StateTransitionSpec.totalCostTranscript_append _ hrun₄.validTranscript _,
        kfTotalCost_nil]
      have h1' : econList.length * U_DSU + (F0.length - 0) * U_CS ≤
          E_con.card * U_DSU + n * U_CS := by
        rw [hecon_len, Nat.sub_zero]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right U_CS hF0_len) _
      have h3' : F0.length * U_CS ≤ n * U_CS := Nat.mul_le_mul_right U_CS hF0_len
      have h4' : res.2.length * U_CS ≤ k * nH * U_CS := Nat.mul_le_mul_right U_CS h2len
      have hsum :
          (E_con.card * U_DSU + n * U_CS) + 4 * k * nH * U_CS + n * U_CS + k * nH * U_CS =
            (2 * n + 5 * k * nH) * U_CS + E_con.card * U_DSU := by ring
      simp only [List.length_nil] at hcost1
      omega

/-- **Proposition `proposition:kforests` (Worst-Case, `main.tex`,
lines 409–471)**:
Given any worst-case `U_CS` realization `R_CS` of `dcsSpec n` at state `(G, ∅)`, Algorithm 2 paired
with `Cslib.DataStructure.DisjointSet.UnionFind.impl n` computes a `k`-forest decomposition of the
implicit contraction `H = G / E_con` (with `n_H` vertices) and restores DCS to `(G, ∅)` in total
cost at most `(2 * n + 5 * k * n_H) * U_CS + |E_con| * (2 * log₂ n + 3)`. -/
theorem proposition_kforests {n U_CS : ℕ} {C τ : Type}
    {exec_CS : Execution (dcsSpec n) C τ}
    (R_CS : StateTransitionImpl (dcsSpec n) exec_CS) {w_CS : τ → ℕ}
    (B_CS : Bound R_CS w_CS (fun _ _ => U_CS))
    {s₀ : DCSState n} {c₀ : C} (hr₀ : R_CS.rep s₀ c₀) (hFempty : s₀.forest = ∅)
    {E_con : Finset (Sym2 (Fin n))} (hEcon : E_con ⊆ s₀.edges)
    (k : ℕ) [Fintype (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n)))))] :
    let nH := Fintype.card (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n)))))
    ∃ (F : Fin k → Finset (Sym2 (Fin n))) (s' : DCSState n) (c' : C) (cost : ℕ),
      s'.edges = s₀.edges ∧ s'.forest = ∅ ∧ R_CS.rep s' c' ∧
      IsKForestDecomposition (Sym2.map (contractMap id (E_con : Set (Sym2 (Fin n)))))
        s₀.edges k F ∧
      cost ≤ (2 * n + 5 * k * nH) * U_CS + E_con.card * (2 * Nat.log 2 n + 3) := by
  classical
  intro nH
  obtain ⟨reps, _, hreps_len, hreps_cov⟩ := exists_componentReps (E_con : Set (Sym2 (Fin n)))
  have hnH_eq : (joinsPartition n (E_con : Set (Sym2 (Fin n)))).numComponents = nH :=
    joinsPartition_numComponents_eq_card_quotient _
  rw [hnH_eq] at hreps_len
  have hvp := kForestClient_valid_and_post (U_CS := U_CS) (U_DSU := 2 * Nat.log 2 n + 3)
    hFempty hEcon (Finset.nodup_toList E_con) (Finset.toList_toFinset E_con)
    hreps_len hreps_cov hnH_eq k
  let R_prod := implProd R_CS (DisjointSet.UnionFind.impl n)
  have B_prod : Bound R_prod (sumWeight w_CS id)
      (kForestCharge n U_CS (2 * Nat.log 2 n + 3)) :=
    boundProd B_CS (DisjointSet.UnionFind.uniformStepBound n)
  have hr_prod : R_prod.rep (s₀, DisjointSet.Partition.discrete n)
      (c₀, DisjointSet.UnionFind.init n) :=
    (implProd_rep_iff R_CS (DisjointSet.UnionFind.impl n) _ _).mpr
      ⟨hr₀, by rw [DisjointSet.UnionFind.impl_rep]; exact DisjointSet.UnionFind.rep_init n⟩
  obtain ⟨F, c_end, ts, hexec⟩ := exists_executes_of_demonicValid R_prod hr_prod hvp.1
  obtain ⟨st', tr, hrun, hr', _, hcost⟩ := B_prod.demonic hr_prod hvp.1 hexec
  obtain ⟨hE', hF', hdecomp, hbud⟩ := hvp.2 hrun
  exact ⟨F, st'.1, c_end.1, total (sumWeight w_CS id) ts, hE', hF',
    ((implProd_rep_iff R_CS (DisjointSet.UnionFind.impl n) _ _).mp hr').1, hdecomp,
    hcost.trans hbud⟩

/-- **Proposition `proposition:kforests` (Amortized, `main.tex`,
lines 409–471)**:
Amortized counterpart for any amortized `U_CS` realization `(R_CS, Φ_CS)` of `dcsSpec n`. -/
theorem proposition_kforests_amortized {n U_CS : ℕ} {C τ : Type}
    {exec_CS : Execution (dcsSpec n) C τ}
    (R_CS : StateTransitionImpl (dcsSpec n) exec_CS) {w_CS : τ → ℕ}
    {Φ_CS : DCSState n → C → ℕ}
    (A_CS : Amortized R_CS w_CS Φ_CS (fun _ _ => U_CS))
    {s₀ : DCSState n} {c₀ : C} (hr₀ : R_CS.rep s₀ c₀) (hFempty : s₀.forest = ∅)
    {E_con : Finset (Sym2 (Fin n))} (hEcon : E_con ⊆ s₀.edges)
    (k : ℕ) [Fintype (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n)))))] :
    let nH := Fintype.card (Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n)))))
    ∃ (F : Fin k → Finset (Sym2 (Fin n))) (s' : DCSState n) (c' : C) (cost : ℕ),
      s'.edges = s₀.edges ∧ s'.forest = ∅ ∧ R_CS.rep s' c' ∧
      IsKForestDecomposition (Sym2.map (contractMap id (E_con : Set (Sym2 (Fin n)))))
        s₀.edges k F ∧
      cost + Φ_CS s' c' ≤
        (2 * n + 5 * k * nH) * U_CS + E_con.card * (2 * Nat.log 2 n + 3) + Φ_CS s₀ c₀ := by
  classical
  intro nH
  obtain ⟨reps, _, hreps_len, hreps_cov⟩ := exists_componentReps (E_con : Set (Sym2 (Fin n)))
  have hnH_eq : (joinsPartition n (E_con : Set (Sym2 (Fin n)))).numComponents = nH :=
    joinsPartition_numComponents_eq_card_quotient _
  rw [hnH_eq] at hreps_len
  have hvp := kForestClient_valid_and_post (U_CS := U_CS) (U_DSU := 2 * Nat.log 2 n + 3)
    hFempty hEcon (Finset.nodup_toList E_con) (Finset.toList_toFinset E_con)
    hreps_len hreps_cov hnH_eq k
  let R_prod := implProd R_CS (DisjointSet.UnionFind.impl n)
  have A_dsu : Amortized (DisjointSet.UnionFind.impl n) id (fun _ _ => 0)
      (fun _ _ => 2 * Nat.log 2 n + 3) :=
    { step := fun hr hv he => by
        obtain ⟨s', hst, hr'⟩ := (DisjointSet.UnionFind.impl n).correct hr hv he
        exact ⟨s', hst, hr', by simpa using DisjointSet.UnionFind.uniformStepBound n hr hv he⟩ }
  have A_prod := amortizedProd A_CS A_dsu
  have hr_prod : R_prod.rep (s₀, DisjointSet.Partition.discrete n)
      (c₀, DisjointSet.UnionFind.init n) :=
    (implProd_rep_iff R_CS (DisjointSet.UnionFind.impl n) _ _).mpr
      ⟨hr₀, by rw [DisjointSet.UnionFind.impl_rep]; exact DisjointSet.UnionFind.rep_init n⟩
  obtain ⟨F, c_end, ts, hexec⟩ := exists_executes_of_demonicValid R_prod hr_prod hvp.1
  obtain ⟨st', tr, hrun, hr', _, hpot⟩ := A_prod.demonic hr_prod hvp.1 hexec
  obtain ⟨hE', hF', hdecomp, hbud⟩ := hvp.2 hrun
  have hbud' : (specProd (dcsSpec n) (DisjointSet.spec n)).totalCostTranscript
      (sumCharge (fun _ _ => U_CS) (fun _ _ => 2 * Nat.log 2 n + 3))
      (s₀, DisjointSet.Partition.discrete n) tr ≤
      (2 * n + 5 * k * nH) * U_CS + E_con.card * (2 * Nat.log 2 n + 3) := hbud
  exact ⟨F, st'.1, c_end.1, total (sumWeight w_CS id) ts, hE', hF',
    ((implProd_rep_iff R_CS (DisjointSet.UnionFind.impl n) _ _).mp hr').1, hdecomp, by
    dsimp only at hpot
    exact hpot.trans (Nat.add_le_add_right hbud' _)⟩

end KForestAlgorithm

end Papers.arxiv_2509_05157
