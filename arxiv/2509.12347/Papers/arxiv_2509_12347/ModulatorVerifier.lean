module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import CslibFrontier.Computability.Complexity.Problems.ChromaticNumber
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_2509_12347.GraphGuarantees
public import Papers.arxiv_2509_12347.ModulatorEval
public import Papers.arxiv_2509_12347.ModulatorPoly

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modulator Instance Carriers and Single-Type Polynomial Verifier

This module defines the `ModulatorInstance` carrier, the modulator-parameterized promise problems
(`K3FreeModulatorCliqueCover`, `CoK3FreeModulatorColoring`, `CoK2FreeModulatorColoring`), the LSB
bit-value bijection between `Finset (Fin p)` and `Fin (2 ^ p)`, and the flat-table single-type
modulator polynomial evaluator `evalModType` with both exact algebraic correctness
(`evalModType_eq_decide`) and `O((|allVals| + 2^p) · poly)` multi-tape complexity
(`computableInO_evalModType`).
-/

public section

namespace Papers.arxiv_2509_12347

open Cslib.Complexity Cslib.Circuits SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Final-Entry Extraction (`lastEntry`) -/

/-- Read the final (`2^p - 1`) entry of a `2^p` table. -/
@[expose] def lastEntry (twoPow : ℕ) (L : List ℕ) : ℕ :=
  (sliceList (twoPow - 1) 1 L).headD 0

lemma lastEntry_toTable (q p : ℕ) (a : SubsetConvRing (Fin p) (ZMod q)) :
    lastEntry (2 ^ p) (toTable q p a) = (a.toFun Finset.univ).val := by
  rw [lastEntry, sliceList_eq]
  have hlen : (toTable q p a).length = 2 ^ p := length_tabulateLSB p _
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  have hget : ((toTable q p a).drop (2 ^ p - 1)).take 1 =
      [(toTable q p a)[2 ^ p - 1]'(by rw [hlen]; omega)] := by
    rw [List.drop_eq_getElem_cons (by rw [hlen]; omega), List.take_succ_cons, List.take_zero]
  rw [hget, List.headD_cons]
  have hlast : (toTable q p a).getLast? =
      some ((toTable q p a)[2 ^ p - 1]'(by rw [hlen]; omega)) := by
    rw [List.getLast?_eq_getElem?]
    have hidx : (toTable q p a).length - 1 = 2 ^ p - 1 := by rw [hlen]
    rw [hidx, List.getElem?_eq_getElem (by rw [hlen]; omega)]
  have htab : (toTable q p a).getLast? = some (a.toFun Finset.univ).val := by
    rw [toTable_eq_tabulateLSB, getLast?_tabulateLSB, setOfBits_replicate_true]
  exact Option.some.inj (hlast.symm.trans htab)

theorem computableInO_lastEntry :
    ∃ d, ComputableInO (fun x : ℕ × List ℕ => lastEntry x.1 x.2)
      (encPair encNat (encList encNat)) encNat
      (fun x => (x.2.length + 1) *
        ((encNat x.1).length + (encNat x.2.length).length +
          listMax (fun n => (encNat n).length) x.2 + 1) ^ d)
      (fun x => (x.2.length + 1) *
        ((encNat x.1).length + (encNat x.2.length).length +
          listMax (fun n => (encNat n).length) x.2 + 1) ^ d) := by
  have hsub_p : ComputableInPolyTime (fun n : ℕ => (n - 1, 1)) encNat (encPair encNat encNat) :=
    (ComputableInPolyTime.binary_sub' (by fun_prop) (const 1)).pair (const (encOut := encNat) 1)
  obtain ⟨da, _, hda⟩ := hsub_p.exists_degree
  obtain ⟨ds, hslice⟩ := computableInO_sliceList
  obtain ⟨dh, _, hdh⟩ :=
    (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).exists_degree
  have harg := (hda.inO.comp (ComputableInO.fst encNat (encList encNat))).prod
    (ComputableInO.snd encNat (encList encNat))
  have hfull := hdh.inO.comp (hslice.comp harg)
  let D := da + ds + dh + 2
  have hD_pos : D ≠ 0 := Nat.succ_ne_zero _
  refine ⟨D, mono_same hfull (64 * 8 ^ D + 64) fun x => ?_⟩
  dsimp only [Function.comp_def]
  set M := (encNat x.1).length + (encNat x.2.length).length +
    listMax (fun n => (encNat n).length) x.2 + 1
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hL1 : 1 ≤ x.2.length + 1 := Nat.succ_pos _
  have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
  have h8D : 1 ≤ 8 ^ D := Nat.one_le_pow D 8 (by decide)
  have hin_le : (encPair encNat (encList encNat) x).length ≤
      2 * M + 2 * ((x.2.length + 1) * M) + 1 := by
    rw [length_encPair]
    have ha : (encNat x.1).length ≤ M := by dsimp only [M]; omega
    have hmx : listMax (fun n => (encNat n).length) x.2 + 1 ≤ M := by dsimp only [M]; omega
    have hL := (length_encList_le_listMax encNat x.2).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hmx))
    omega
  have hM_big : M ≤ (x.2.length + 1) * M ^ D :=
    (Nat.le_self_pow hD_pos _).trans (Nat.le_mul_of_pos_left _ hL1)
  have hLM_big : (x.2.length + 1) * M ≤ (x.2.length + 1) * M ^ D :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow hD_pos _)
  have h1_big : 1 ≤ (x.2.length + 1) * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
  have hda_big : ((encNat x.1).length + 1) ^ da ≤ (x.2.length + 1) * M ^ D :=
    ((Nat.pow_le_pow_left (by dsimp only [M]; omega) da).trans
      (hpowM da (by dsimp only [D]; omega))).trans (Nat.le_mul_of_pos_left _ hL1)
  have hsub_len : (encNat (x.1 - 1)).length ≤ (encNat x.1).length :=
    length_encNat_mono (Nat.sub_le x.1 1)
  have h1_len : (encNat 1).length = 1 := rfl
  have hslice_big : (x.2.length + 1) *
      ((encNat (x.1 - 1)).length + (encNat 1).length + (encNat x.2.length).length +
        listMax (fun n => (encNat n).length) x.2 + 1) ^ ds ≤
      8 ^ D * ((x.2.length + 1) * M ^ D) := by
    have hbase : (encNat (x.1 - 1)).length + (encNat 1).length + (encNat x.2.length).length +
        listMax (fun n => (encNat n).length) x.2 + 1 ≤ 2 * M := by
      rw [h1_len]; dsimp only [M]; omega
    have hp : _ ^ ds ≤ 8 ^ D * M ^ D :=
      (Nat.pow_le_pow_left hbase ds).trans
        ((Nat.mul_pow 2 M ds).symm ▸ Nat.mul_le_mul
          ((Nat.pow_le_pow_left (by decide) ds).trans
            (Nat.pow_le_pow_right (by decide) (by dsimp only [D]; omega)))
          (hpowM ds (by dsimp only [D]; omega)))
    calc _ ≤ (x.2.length + 1) * (8 ^ D * M ^ D) := Nat.mul_le_mul_left _ hp
      _ = 8 ^ D * ((x.2.length + 1) * M ^ D) := by ring
  have hres_enc : (encList encNat (sliceList (x.1 - 1) 1 x.2)).length + 1 ≤ 4 * M := by
    rw [sliceList_eq]
    have hle := length_encList_le encNat ((x.2.drop (x.1 - 1)).take 1)
      (b := listMax (fun n => (encNat n).length) x.2)
      (fun y hy => le_listMax (f := fun n => (encNat n).length)
        (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
    have hl1 : ((x.2.drop (x.1 - 1)).take 1).length ≤ 1 := List.length_take_le 1 _
    have hm := Nat.mul_le_mul_right (2 * listMax (fun n => (encNat n).length) x.2 + 1) hl1
    dsimp only [M]; omega
  have hdh_big : ((encList encNat (sliceList (x.1 - 1) 1 x.2)).length + 1) ^ dh ≤
      8 ^ D * ((x.2.length + 1) * M ^ D) := by
    calc _ ≤ (4 * M) ^ dh := Nat.pow_le_pow_left hres_enc dh
      _ = 4 ^ dh * M ^ dh := Nat.mul_pow 4 M dh
      _ ≤ 8 ^ D * M ^ D := Nat.mul_le_mul
          ((Nat.pow_le_pow_left (by decide) dh).trans
            (Nat.pow_le_pow_right (by decide) (by dsimp only [D]; omega)))
          (hpowM dh (by dsimp only [D]; omega))
      _ ≤ 8 ^ D * ((x.2.length + 1) * M ^ D) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL1)
  have hrhs : (64 * 8 ^ D + 64) * ((x.2.length + 1) * M ^ D + 1) =
      64 * (8 ^ D * ((x.2.length + 1) * M ^ D)) + 64 * 8 ^ D +
        64 * ((x.2.length + 1) * M ^ D) + 64 := by ring
  rw [hrhs]
  omega

/-! ### 2. `ModulatorInstance` Carrier and Promise Problems -/

/-- An instance `(graph, colors, modulator)` of modulator-parameterized Coloring or Clique Cover. -/
@[ext]
structure ModulatorInstance where
  /-- The input graph `G`. -/
  graph : Graph
  /-- The target number of colors (or cliques in a clique cover). -/
  colors : ℕ
  /-- The list of modulator vertices `S`. -/
  modulator : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Alias for `encList encNat` used in `enc_structure` declarations. -/
abbrev encNatList : List ℕ ↪ List Bool := encList encNat

/-- Canonical binary encoding of `ModulatorInstance`. -/
enc_structure encModulatorInstance : ModulatorInstance where
  graph : encGraph,
  colors : encNat,
  modulator : encNatList

attribute [local fun_prop] encModulatorInstance_graph_polyTime encModulatorInstance_colors_polyTime
  encModulatorInstance_modulator_polyTime encModulatorInstance_mk_polyTime

/-- The subset of declared vertices of `x.graph` belonging to `x.modulator`. -/
@[expose] def modSet (x : ModulatorInstance) : Set {v // v ∈ x.graph.vertices} :=
  {v | v.val ∈ x.modulator}

lemma mem_modSet_iff {x : ModulatorInstance} {v : {u // u ∈ x.graph.vertices}} :
    v ∈ modSet x ↔ v.val ∈ x.modulator := Iff.rfl

/-- The finite subset of declared vertices of `G` belonging to `S`. -/
@[expose] def modFinset (G : Graph) (S : List ℕ) : Finset {v // v ∈ G.vertices} :=
  Finset.univ.filter fun v => v.val ∈ S

lemma mem_modFinset_iff {G : Graph} {S : List ℕ} {v : {u // u ∈ G.vertices}} :
    v ∈ modFinset G S ↔ v.val ∈ S := by
  simp [modFinset]

lemma coe_modFinset (x : ModulatorInstance) :
    (modFinset x.graph x.modulator : Set {v // v ∈ x.graph.vertices}) = modSet x := by
  ext v; simp [modFinset, modSet]

/-- Promise problem for **`k`-Clique Cover given a `K₃`-free modulator `S`** (`main.tex:535`). -/
@[expose] def K3FreeModulatorCliqueCover : PromiseProblem ModulatorInstance where
  yes := {x | IsK3FreeModulator x.graph.induced (modSet x) ∧
    IsCliqueCoverable x.graph.induced x.colors}
  no := {x | IsK3FreeModulator x.graph.induced (modSet x) ∧
    ¬IsCliqueCoverable x.graph.induced x.colors}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2

/-- Promise problem for **`k`-Coloring given a `K₃ᶜ`-free (co-triangle) modulator `S`**
(`lemma:main`, `main.tex:330-333`). -/
@[expose] def CoK3FreeModulatorColoring : PromiseProblem ModulatorInstance where
  yes := {x | IsCoK3FreeModulator x.graph.induced (modSet x) ∧
    x.graph.induced.Colorable x.colors}
  no := {x | IsCoK3FreeModulator x.graph.induced (modSet x) ∧
    ¬x.graph.induced.Colorable x.colors}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2

/-- Promise problem for **`k`-Coloring given a `K₂ᶜ`-free (clique) modulator `S`**
(`prop:modulator`, `main.tex:293-297`). -/
@[expose] def CoK2FreeModulatorColoring : PromiseProblem ModulatorInstance where
  yes := {x | IsCoK2FreeModulator x.graph.induced (modSet x) ∧
    x.graph.induced.Colorable x.colors}
  no := {x | IsCoK2FreeModulator x.graph.induced (modSet x) ∧
    ¬x.graph.induced.Colorable x.colors}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2

/-- Boolean membership test in a `List ℕ`. -/
@[expose] def memNatList (S : List ℕ) (v : ℕ) : Bool :=
  S.any fun u => decide (u = v)

lemma memNatList_eq_true_iff (S : List ℕ) (v : ℕ) :
    memNatList S v = true ↔ v ∈ S := by
  simp only [memNatList, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩

/-- Deduplicated modulator vertices lying in `G.vertices`. -/
@[expose] def modVerts (G : Graph) (S : List ℕ) : List ℕ :=
  G.distinctVertices.filter fun v => memNatList S v

/-- Deduplicated non-modulator vertices lying in `G.vertices`. -/
@[expose] def remVerts (G : Graph) (S : List ℕ) : List ℕ :=
  G.distinctVertices.filter fun v => !memNatList S v

lemma nodup_modVerts (G : Graph) (S : List ℕ) : (modVerts G S).Nodup :=
  G.nodup_distinctVertices.filter _

lemma nodup_remVerts (G : Graph) (S : List ℕ) : (remVerts G S).Nodup :=
  G.nodup_distinctVertices.filter _

lemma mem_modVerts_iff (G : Graph) (S : List ℕ) (v : ℕ) :
    v ∈ modVerts G S ↔ v ∈ G.vertices ∧ v ∈ S := by
  simp [modVerts, Graph.mem_distinctVertices, memNatList_eq_true_iff]

lemma mem_remVerts_iff (G : Graph) (S : List ℕ) (v : ℕ) :
    v ∈ remVerts G S ↔ v ∈ G.vertices ∧ v ∉ S := by
  simp only [remVerts, List.mem_filter, Graph.mem_distinctVertices, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, memNatList_eq_true_iff]

lemma length_modVerts_le_modulator (G : Graph) (S : List ℕ) :
    (modVerts G S).length ≤ S.length := by
  have hsub : (modVerts G S).toFinset ⊆ S.toFinset := by
    intro v hv
    rw [List.mem_toFinset] at hv ⊢
    exact ((mem_modVerts_iff G S v).mp hv).2
  calc (modVerts G S).length = (modVerts G S).toFinset.card :=
        (List.toFinset_card_of_nodup (nodup_modVerts G S)).symm
    _ ≤ S.toFinset.card := Finset.card_le_card hsub
    _ ≤ S.length := List.toFinset_card_le S

lemma length_modVerts_add_remVerts (G : Graph) (S : List ℕ) :
    (modVerts G S).length + (remVerts G S).length = G.distinctVertices.length := by
  have h : ∀ (L : List ℕ) (f : ℕ → Bool),
      (L.filter f).length + (L.filter fun v => !f v).length = L.length := by
    intro L f
    induction L with
    | nil => rfl
    | cons a t ih =>
      cases hfa : f a <;> simp [hfa] <;> omega
  exact h G.distinctVertices (memNatList S)

lemma polyTime_natEq_bin :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) (encPair encNat encNat) encBool := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (encPair encNat encNat) encBool := ComputableInPolyTime.binary_lt
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1))
      (encPair encNat encNat) encBool :=
    ComputableInPolyTime.binary_lt.comp ((snd encNat encNat).pair (fst encNat encNat))
  have h3 : ComputableInPolyTime (fun p : ℕ × ℕ => !(decide (p.1 < p.2) || decide (p.2 < p.1)))
      (encPair encNat encNat) encBool := by fun_prop
  convert h3 using 1
  funext ⟨a, b⟩
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, ne_of_lt h]
  · simp
  · simp [h, not_lt_of_gt h, ne_of_gt h]

lemma polyTime_memNatList :
    ComputableInPolyTime (fun p : List ℕ × ℕ => memNatList p.1 p.2)
      (encPair (encList encNat) encNat) encBool := by
  have htest : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => decide (q.2 = q.1.2))
      (encPair (encPair (encList encNat) encNat) encNat) encBool :=
    polyTime_natEq_bin.comp ((snd _ _).pair ((snd _ _).comp (fst _ _)))
  exact ComputableInPolyTime.anyWithInput (fst _ _) htest

lemma polyTime_modVerts :
    ComputableInPolyTime (fun p : Graph × List ℕ => modVerts p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  have hdv : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.distinctVertices)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (fst _ _)
  have htest : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => memNatList q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
    polyTime_memNatList.comp (((snd _ _).comp (fst _ _)).pair (snd _ _))
  exact ComputableInPolyTime.filterWithInput hdv htest

lemma polyTime_remVerts :
    ComputableInPolyTime (fun p : Graph × List ℕ => remVerts p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  have hdv : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.distinctVertices)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (fst _ _)
  have htest : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => !memNatList q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
    have hm : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => memNatList q.1.2 q.2)
        (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
      polyTime_memNatList.comp (((snd _ _).comp (fst _ _)).pair (snd _ _))
    fun_prop
  exact ComputableInPolyTime.filterWithInput hdv htest

/-- Explicit bijection `Fin (modVerts G S).length ≃ modFinset G S`. -/
noncomputable def modVertsEquiv (G : Graph) (S : List ℕ) :
    Fin (modVerts G S).length ≃ ↥(modFinset G S) := by
  let f : Fin (modVerts G S).length → ↥(modFinset G S) := fun i =>
    have hm := (mem_modVerts_iff G S (modVerts G S)[i.val]).mp (List.getElem_mem i.isLt)
    ⟨⟨(modVerts G S)[i.val], hm.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩⟩
  have hf_inj : Function.Injective f := fun i j hij => by
    have hval : (modVerts G S)[i.val] = (modVerts G S)[j.val] :=
      congrArg (fun x : ↥(modFinset G S) => x.1.1) hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_modVerts G S)).mp hval)
  have hf_surj : Function.Surjective f := fun ⟨⟨v, hv⟩, hvf⟩ => by
    have hvS : v ∈ S := (Finset.mem_filter.mp hvf).2
    have hmem : v ∈ modVerts G S := (mem_modVerts_iff G S v).mpr ⟨hv, hvS⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, hi⟩, rfl⟩
  exact Equiv.ofBijective f ⟨hf_inj, hf_surj⟩

/-- Explicit bijection `Fin (remVerts G S).length ≃ {v // v ∉ modFinset G S}`. -/
noncomputable def remVertsEquiv (G : Graph) (S : List ℕ) :
    Fin (remVerts G S).length ≃ {v : {u // u ∈ G.vertices} // v ∉ modFinset G S} := by
  let f : Fin (remVerts G S).length → {v : {u // u ∈ G.vertices} // v ∉ modFinset G S} := fun i =>
    have hm := (mem_remVerts_iff G S (remVerts G S)[i.val]).mp (List.getElem_mem i.isLt)
    ⟨⟨(remVerts G S)[i.val], hm.1⟩, fun h => hm.2 (Finset.mem_filter.mp h).2⟩
  have hf_inj : Function.Injective f := fun i j hij => by
    have hval : (remVerts G S)[i.val] = (remVerts G S)[j.val] :=
      congrArg (fun x : {v : {u // u ∈ G.vertices} // v ∉ modFinset G S} => x.1.1) hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_remVerts G S)).mp hval)
  have hf_surj : Function.Surjective f := fun ⟨⟨v, hv⟩, hvn⟩ => by
    have hvS : v ∉ S := fun h => hvn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hmem : v ∈ remVerts G S := (mem_remVerts_iff G S v).mpr ⟨hv, hvS⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, hi⟩, rfl⟩
  exact Equiv.ofBijective f ⟨hf_inj, hf_surj⟩

lemma modVertsEquiv_val (G : Graph) (S : List ℕ) (i : Fin (modVerts G S).length) :
    ((modVertsEquiv G S i).1 : ℕ) = (modVerts G S)[i.val] := by rfl

lemma remVertsEquiv_val (G : Graph) (S : List ℕ) (i : Fin (remVerts G S).length) :
    ((remVertsEquiv G S i).1 : ℕ) = (remVerts G S)[i.val] := by rfl

/-! ### 3. LSB Bit-Value Bijection and `SubsetConvRing` Transport -/

/-- Little-endian (LSB-first) natural value of a bit list. -/
@[expose] def bitsValLSB : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsValLSB bs

lemma bitsValLSB_append_false (bs : List Bool) :
    bitsValLSB (bs ++ [false]) = bitsValLSB bs := by
  induction bs with
  | nil => rfl
  | cons b t ih => simp [bitsValLSB, ih]

lemma bitsValLSB_append_true (bs : List Bool) :
    bitsValLSB (bs ++ [true]) = bitsValLSB bs + 2 ^ bs.length := by
  induction bs with
  | nil => rfl
  | cons b t ih => simp only [List.cons_append, bitsValLSB, ih, List.length_cons, pow_succ]; omega

lemma bitsValLSB_lt {bs : List Bool} {p : ℕ} (hbs : bs.length = p) :
    bitsValLSB bs < 2 ^ p := by
  induction bs generalizing p with
  | nil => cases hbs; simp [bitsValLSB]
  | cons b t ih =>
    cases p with
    | zero => simp at hbs
    | succ p =>
      have ht := ih (by simpa using hbs)
      simp only [bitsValLSB, pow_succ]; cases b <;> simp <;> omega

lemma tabulateLSB_eq_ofFn_bitsValLSB {α : Type*} (p : ℕ) (f : ℕ → α) :
    tabulateLSB p (fun bs => f (bitsValLSB bs)) = List.ofFn fun j : Fin (2 ^ p) => f j.val := by
  induction p generalizing f with
  | zero => simp [tabulateLSB_zero, bitsValLSB]
  | succ p ih =>
    rw [← tabulateLSB_append_eq]
    have hL : tabulateLSB p (fun bs => f (bitsValLSB (bs ++ [false]))) =
        List.ofFn fun j : Fin (2 ^ p) => f j.val := by
      simpa only [bitsValLSB_append_false] using ih f
    have hR : tabulateLSB p (fun bs => f (bitsValLSB (bs ++ [true]))) =
        List.ofFn fun j : Fin (2 ^ p) => f (j.val + 2 ^ p) := by
      have hcongr : tabulateLSB p (fun bs => f (bitsValLSB (bs ++ [true]))) =
          tabulateLSB p (fun bs => f (bitsValLSB bs + 2 ^ p)) :=
        tabulateLSB_congr fun bs hbs => by rw [bitsValLSB_append_true, hbs]
      rw [hcongr]
      exact ih (fun k => f (k + 2 ^ p))
    rw [hL, hR]
    refine List.ext_getElem (by simp [pow_succ]; omega) fun i hi1 hi2 => ?_
    simp only [List.getElem_ofFn]
    by_cases h : i < 2 ^ p
    · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      simp only [List.length_ofFn]; congr 1; omega

/-- Bit-vector representation of `C : Finset (Fin p)`. -/
@[expose] def bitsOfFinset (p : ℕ) (C : Finset (Fin p)) : List Bool :=
  List.ofFn fun i : Fin p => decide (i ∈ C)

lemma length_bitsOfFinset (p : ℕ) (C : Finset (Fin p)) :
    (bitsOfFinset p C).length = p := List.length_ofFn

lemma setOfBits_bitsOfFinset (p : ℕ) (C : Finset (Fin p)) :
    setOfBits p (bitsOfFinset p C) = C := by
  ext i
  simp [mem_setOfBits_iff, bitsOfFinset, List.getD_eq_getElem?_getD]

lemma bitsOfFinset_setOfBits {p : ℕ} {bs : List Bool} (hbs : bs.length = p) :
    bitsOfFinset p (setOfBits p bs) = bs := by
  refine List.ext_getElem (by simp [length_bitsOfFinset, hbs]) fun i hi1 hi2 => ?_
  simp only [bitsOfFinset, List.getElem_ofFn, mem_setOfBits_iff,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  cases bs[i] <;> rfl

/-- LSB-first `p`-bit list of a natural number `j`. -/
@[expose] def bitsOfNatLSB (p j : ℕ) : List Bool :=
  List.ofFn fun i : Fin p => j.testBit i.val

lemma bitsValLSB_bitsOfNatLSB (p j : ℕ) (hj : j < 2 ^ p) :
    bitsValLSB (bitsOfNatLSB p j) = j := by
  induction p generalizing j with
  | zero => simp [bitsOfNatLSB, bitsValLSB]; omega
  | succ p ih =>
    have hcons : bitsOfNatLSB (p + 1) j = j.testBit 0 :: bitsOfNatLSB p (j / 2) := by
      simp only [bitsOfNatLSB, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
    rw [hcons, bitsValLSB, ih (j / 2) (by rw [pow_succ'] at hj; omega)]
    have h0 : (if j.testBit 0 then 1 else 0) = j % 2 := by
      rw [Nat.testBit_zero]; cases h : decide (j % 2 = 1) <;> simp_all
    rw [h0]; omega

lemma bitsOfNatLSB_bitsValLSB {p : ℕ} {bs : List Bool} (hbs : bs.length = p) :
    bitsOfNatLSB p (bitsValLSB bs) = bs := by
  induction bs generalizing p with
  | nil => cases hbs; rfl
  | cons b t ih =>
    cases p with
    | zero => simp at hbs
    | succ p =>
      have hcons : bitsOfNatLSB (p + 1) (bitsValLSB (b :: t)) =
          (bitsValLSB (b :: t)).testBit 0 :: bitsOfNatLSB p (bitsValLSB (b :: t) / 2) := by
        simp only [bitsOfNatLSB, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
      rw [hcons]
      have h0 : (bitsValLSB (b :: t)).testBit 0 = b := by
        rw [bitsValLSB, Nat.testBit_zero]; cases b <;> simp
      have hdiv : bitsValLSB (b :: t) / 2 = bitsValLSB t := by
        rw [bitsValLSB]; cases b <;> simp; omega
      rw [h0, hdiv, ih (by simpa using hbs)]

/-- Explicit LSB bijection `Finset (Fin p) ≃ Fin (2 ^ p)`. -/
def finsetToFinLSB (p : ℕ) : Finset (Fin p) ≃ Fin (2 ^ p) where
  toFun C := ⟨bitsValLSB (bitsOfFinset p C), bitsValLSB_lt (length_bitsOfFinset p C)⟩
  invFun j := setOfBits p (bitsOfNatLSB p j.val)
  left_inv C := by
    dsimp only
    rw [bitsOfNatLSB_bitsValLSB (length_bitsOfFinset p C), setOfBits_bitsOfFinset]
  right_inv j := by
    apply Fin.ext; dsimp only
    rw [bitsOfFinset_setOfBits (by simp [bitsOfNatLSB]), bitsValLSB_bitsOfNatLSB p j.val j.isLt]

lemma finsetToFinLSB_setOfBits {p : ℕ} {bs : List Bool} (hbs : bs.length = p) :
    (finsetToFinLSB p (setOfBits p bs)).val = bitsValLSB bs := by
  simp only [finsetToFinLSB, Equiv.coe_fn_mk, bitsOfFinset_setOfBits hbs]

/-- Ring isomorphism `SubsetConvRing α R ≃+* SubsetConvRing β R` induced by a bijection `α ≃ β`. -/
noncomputable def subsetConvRingEquivOfEquiv {α β R : Type*}
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (e : α ≃ β) : SubsetConvRing α R ≃+* SubsetConvRing β R where
  toFun a := ⟨fun D => a.toFun (D.map e.symm.toEmbedding)⟩
  invFun b := ⟨fun C => b.toFun (C.map e.toEmbedding)⟩
  left_inv a := by
    ext C; simp [Finset.map_map]
  right_inv b := by
    ext D; simp [Finset.map_map]
  map_add' a b := by ext D; rfl
  map_mul' a b := by
    ext D
    simp only [SubsetConvRing.mul_toFun]
    let emb : Finset β ≃ Finset α :=
      { toFun := fun X => X.map e.symm.toEmbedding
        invFun := fun Y => Y.map e.toEmbedding
        left_inv := fun X => by simp [Finset.map_map]
        right_inv := fun Y => by simp [Finset.map_map] }
    symm
    refine Finset.sum_equiv emb ?_ ?_
    · intro X
      simp only [Finset.mem_powerset, emb, Equiv.coe_fn_mk]
      exact ⟨fun h => Finset.map_subset_map.mpr h, fun h => by
        have h' := Finset.map_subset_map (f := e.toEmbedding).mpr h
        simpa [Finset.map_map] using h'⟩
    · intro X _
      simp only [emb, Equiv.coe_fn_mk, Finset.map_sdiff]

lemma subsetConvRingEquivOfEquiv_toFun_univ {α β R : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommRing R]
    (e : α ≃ β) (a : SubsetConvRing α R) :
    (subsetConvRingEquivOfEquiv e a).toFun Finset.univ = a.toFun Finset.univ := by
  change a.toFun (Finset.univ.map e.symm.toEmbedding) = a.toFun Finset.univ
  congr 1; ext x
  simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
  exact ⟨e x, e.symm_apply_apply x⟩

lemma subsetConvRingEquivOfEquiv_symm_toFun {α β R : Type*}
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (e : α ≃ β) (b : SubsetConvRing β R) (C : Finset α) :
    ((subsetConvRingEquivOfEquiv e).symm b).toFun C = b.toFun (C.map e.toEmbedding) := by rfl

/-! ### 4. Variable Indexing into the Flattened Seed Array -/

/-- Injective slot index of `(idx, C) : ModVar N t₀ (Fin p)` inside `Fin ((4 * n * n + n) * 2 ^ p)`
whenever `N ≤ 2 * n` and `t₀ ≤ n`. -/
def modVarSlot {n p N t₀ : ℕ} (hN : N ≤ 2 * n) (ht₀ : t₀ ≤ n) :
    ModVar N t₀ (Fin p) ↪ Fin ((4 * n * n + n) * 2 ^ p) where
  toFun var :=
    let blk : ℕ := match var.1 with
      | .inl (u, v) => u.val * N + v.val
      | .inr i => 4 * n * n + i.val
    have hblk : blk < 4 * n * n + n := by
      rcases var with ⟨idx, C⟩
      rcases idx with ⟨u, v⟩ | i
      · dsimp only [blk]
        have h1 : u.val * N + v.val < N * N := by
          have : u.val + 1 ≤ N := u.isLt
          have hmul : (u.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N this
          rw [Nat.add_mul, Nat.one_mul] at hmul
          have := v.isLt; omega
        have h2 : N * N ≤ 4 * n * n := by
          calc N * N ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hN hN
            _ = 4 * n * n := by ring
        omega
      · dsimp only [blk]; have := i.isLt; omega
    have hj : (finsetToFinLSB p var.2).val < 2 ^ p := (finsetToFinLSB p var.2).isLt
    have hlt : blk * 2 ^ p + (finsetToFinLSB p var.2).val < (4 * n * n + n) * 2 ^ p := by
      have h1 : (blk + 1) * 2 ^ p ≤ (4 * n * n + n) * 2 ^ p := Nat.mul_le_mul_right _ hblk
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    ⟨blk * 2 ^ p + (finsetToFinLSB p var.2).val, hlt⟩
  inj' := by
    intro ⟨idx1, C1⟩ ⟨idx2, C2⟩ heq
    let blkOf : Fin N × Fin N ⊕ Fin t₀ → ℕ := fun x =>
      match x with | .inl (u, v) => u.val * N + v.val | .inr i => 4 * n * n + i.val
    let b1 : ℕ := blkOf idx1
    let b2 : ℕ := blkOf idx2
    have hval : b1 * 2 ^ p + (finsetToFinLSB p C1).val =
        b2 * 2 ^ p + (finsetToFinLSB p C2).val := congrArg Fin.val heq
    have hj1 : (finsetToFinLSB p C1).val < 2 ^ p := (finsetToFinLSB p C1).isLt
    have hj2 : (finsetToFinLSB p C2).val < 2 ^ p := (finsetToFinLSB p C2).isLt
    have h2p : 0 < 2 ^ p := Nat.two_pow_pos p
    have hdiv : b1 = b2 := by
      have h1 := congrArg (· / 2 ^ p) hval
      rw [Nat.mul_comm b1 (2 ^ p), Nat.mul_comm b2 (2 ^ p), Nat.mul_add_div h2p,
        Nat.mul_add_div h2p, Nat.div_eq_of_lt hj1, Nat.div_eq_of_lt hj2,
        Nat.add_zero, Nat.add_zero] at h1
      exact h1
    have hrem : (finsetToFinLSB p C1).val = (finsetToFinLSB p C2).val := by
      rw [hdiv] at hval; omega
    have hC : C1 = C2 := (finsetToFinLSB p).injective (Fin.ext hrem)
    have hidx : idx1 = idx2 := by
      rcases idx1 with ⟨u1, v1⟩ | i1 <;> rcases idx2 with ⟨u2, v2⟩ | i2
      · dsimp only [b1, b2, blkOf] at hdiv
        have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) u1.isLt
        have hu : u1.val = u2.val := by
          have hd := congrArg (· / N) hdiv
          rw [Nat.mul_comm u1.val N, Nat.mul_comm u2.val N, Nat.mul_add_div hNpos,
            Nat.mul_add_div hNpos, Nat.div_eq_of_lt v1.isLt, Nat.div_eq_of_lt v2.isLt,
            Nat.add_zero, Nat.add_zero] at hd
          exact hd
        have hv : v1.val = v2.val := by rw [hu] at hdiv; omega
        rw [Fin.ext hu, Fin.ext hv]
      · dsimp only [b1, b2, blkOf] at hdiv
        have h1 : u1.val * N + v1.val < N * N := by
          have hmul : (u1.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N u1.isLt
          rw [Nat.add_mul, Nat.one_mul] at hmul; have := v1.isLt; omega
        have h2 : N * N ≤ 4 * n * n := by
          calc N * N ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hN hN
            _ = 4 * n * n := by ring
        omega
      · dsimp only [b1, b2, blkOf] at hdiv
        have h1 : u2.val * N + v2.val < N * N := by
          have hmul : (u2.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N u2.isLt
          rw [Nat.add_mul, Nat.one_mul] at hmul; have := v2.isLt; omega
        have h2 : N * N ≤ 4 * n * n := by
          calc N * N ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hN hN
            _ = 4 * n * n := by ring
        omega
      · dsimp only [b1, b2, blkOf] at hdiv
        exact congrArg Sum.inr (Fin.ext (by omega))
    exact Prod.ext hidx hC

/-- Variable slot embedding from `ModVar N t₀ (modFinset G S)` into
`Fin ((4 * n * n + n) * 2 ^ (modVerts G S).length)`. -/
noncomputable def modVarSlotFinset {G : Graph} {S : List ℕ} {N t₀ : ℕ}
    (hN : N ≤ 2 * G.distinctVertices.length) (ht₀ : t₀ ≤ G.distinctVertices.length) :
    ModVar N t₀ (modFinset G S) ↪
      Fin ((4 * G.distinctVertices.length * G.distinctVertices.length +
        G.distinctVertices.length) * 2 ^ (modVerts G S).length) :=
  let eS := modVertsEquiv G S
  let mapVar : ModVar N t₀ (modFinset G S) ↪ ModVar N t₀ (Fin (modVerts G S).length) :=
    { toFun := fun ⟨idx, D⟩ => (idx, D.map eS.symm.toEmbedding)
      inj' := fun ⟨i1, D1⟩ ⟨i2, D2⟩ h => by
        obtain ⟨rfl, hD⟩ := Prod.mk.inj h
        congr 1
        have h' := congrArg (fun X => X.map eS.toEmbedding) hD
        simpa [Finset.map_map] using h' }
  mapVar.trans (modVarSlot hN ht₀)

/-! ### 5. Single-Type Flat-Table Modulator Evaluator (`evalModType`) -/

/-- Boolean auxiliary adjacency matching `auxAdj` (`ModulatorPoly.lean`). -/
@[expose] def auxAdjBool (G : Graph) (Vbar : List ℕ) (u v : ℕ) : Bool :=
  if u < Vbar.length then
    if v < Vbar.length then G.adjBool (Vbar.getD u 0) (Vbar.getD v 0) else true
  else decide (v < Vbar.length)

/-- Boolean target common-neighbor mask on `S` matching `auxTarget` (`ModulatorPoly.lean`). -/
@[expose] def auxTargetMask (G : Graph) (S Vbar : List ℕ) (u v : ℕ) : List Bool :=
  S.map fun s =>
    if u < Vbar.length then
      if v < Vbar.length then
        G.adjBool (Vbar.getD u 0) s && G.adjBool (Vbar.getD v 0) s
      else G.adjBool (Vbar.getD u 0) s
    else
      if v < Vbar.length then G.adjBool (Vbar.getD v 0) s else false

/-- Build the `2^p` table for matrix entry `(u, v)` of the evaluated modulator matrix. -/
@[expose] def buildModEntry (G : Graph) (S Vbar : List ℕ) (q p twoPow N : ℕ)
    (clTab allVals : List ℕ) (u v : ℕ) : List ℕ :=
  if u < v then
    if auxAdjBool G Vbar u v then
      let masked := zipTab (fun a b => a * b) p clTab (maskTable (auxTargetMask G S Vbar u v))
      zipTab (fun a b => (a * b) % q) p masked
        (sliceList ((u * N + v) * twoPow) twoPow allVals)
    else sqZero p
  else if v < u then
    if auxAdjBool G Vbar v u then
      let masked := zipTab (fun a b => a * b) p clTab (maskTable (auxTargetMask G S Vbar v u))
      sqNeg q (zipTab (fun a b => (a * b) % q) p masked
        (sliceList ((v * N + u) * twoPow) twoPow allVals))
    else sqZero p
  else sqZero p

/-- Input bundle for building the flattened `N × N` modulator matrix table. -/
abbrev MatBuildIn :=
  (((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (List ℕ × List ℕ))

/-- One step appending entry `(idx / N, idx % N)` to the flattened `N × N` matrix table. -/
@[expose] def buildModMatrixStep (st : MatBuildIn × (ℕ × List ℕ)) :
    MatBuildIn × (ℕ × List ℕ) :=
  let G := st.1.1.1.1
  let S := st.1.1.1.2.1
  let Vbar := st.1.1.1.2.2
  let q := st.1.1.2.1.1
  let p := st.1.1.2.1.2
  let twoPow := st.1.1.2.2.1
  let N := st.1.1.2.2.2
  let clTab := st.1.2.1
  let allVals := st.1.2.2
  let idx := st.2.1
  let u := idx / N
  let v := idx % N
  (st.1, (idx + 1, st.2.2 ++ buildModEntry G S Vbar q p twoPow N clTab allVals u v))

/-- Build the flattened `N × N` matrix table of `2^p`-tables in row-major order. -/
@[expose] def buildModMatrixFlat (G : Graph) (S Vbar : List ℕ) (q p twoPow N : ℕ)
    (clTab allVals : List ℕ) : List ℕ :=
  (buildModMatrixStep^[N * N]
    ((((G, (S, Vbar)), ((q, p), (twoPow, N))), (clTab, allVals)), (0, []))).2.2

/-- Input bundle for multiplying `t₀` pure-`S` factors in `SubsetConvRing`. -/
abbrev PureMulIn := ((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ)

/-- One step multiplying `accTab` by the `i`-th pure-`S` factor in `SubsetConvRing`. -/
@[expose] def mulPureStep (st : PureMulIn × (ℕ × List ℕ)) : PureMulIn × (ℕ × List ℕ) :=
  let q := st.1.1.1.1
  let p := st.1.1.1.2
  let twoPow := st.1.1.2.1
  let n := st.1.1.2.2
  let clTab := st.1.2.1
  let allVals := st.1.2.2
  let i := st.2.1
  let fac := zipTab (fun a b => (a * b) % q) p clTab
    (sliceList ((4 * n * n + i) * twoPow) twoPow allVals)
  (st.1, (i + 1, sqMul q p st.2.2 fac))

/-- Multiply `initTab` by the `t₀` pure-`S` factors (`i = 0, ..., t₀ - 1`). -/
@[expose] def mulPureFactors (q p twoPow n t₀ : ℕ) (clTab allVals initTab : List ℕ) : List ℕ :=
  (mulPureStep^[t₀] ((((q, p), (twoPow, n)), (clTab, allVals)), (0, initTab))).2.2

/-- Evaluate the modulator polynomial for one type `(t₀, t₁)` modulo `q` on the flattened seed
values `allVals`, returning `true` iff the `Finset.univ` coefficient is nonzero. -/
@[expose] def evalModType (G : Graph) (S Vbar : List ℕ) (q n t₀ t₁ : ℕ) (allVals : List ℕ) : Bool :=
  if q == 0 then false
  else
    let p := S.length
    let twoPow := 2 ^ p
    let N := Vbar.length + t₁
    let clTab := isCliqueTable G S
    let flatMat := buildModMatrixFlat G S Vbar q p twoPow N clTab allVals
    let pfTab := evalPfaffianTables q p N flatMat
    let prodTab := mulPureFactors q p twoPow n t₀ clTab allVals pfTab
    decide (lastEntry twoPow prodTab ≠ 0)

/-! ### 6. Exact Algebraic Correctness (`evalModType_eq_decide`) -/

private lemma sliceList_bitsToNatsMod_tabulateLSB {q w p m blk : ℕ} (hw : 1 ≤ w)
    {seed : List Bool} (hseed : seed.length = m * w)
    (hblk : (blk + 1) * 2 ^ p ≤ m) :
    sliceList (blk * 2 ^ p) (2 ^ p) (bitsToNatsMod q w seed) =
      tabulateLSB p fun bs =>
        if h : blk * 2 ^ p + bitsValLSB bs < m then
          (bitsChunkEquiv m w ⟨seed, hseed⟩ ⟨blk * 2 ^ p + bitsValLSB bs, h⟩).val % q
        else 0 := by
  rw [bitsToNatsMod_eq_ofFn hw seed hseed, sliceList_eq,
    tabulateLSB_eq_ofFn_bitsValLSB p (fun j =>
      if h : blk * 2 ^ p + j < m then
        (bitsChunkEquiv m w ⟨seed, hseed⟩ ⟨blk * 2 ^ p + j, h⟩).val % q
      else 0)]
  refine List.ext_getElem ?_ fun j hj1 hj2 => ?_
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    have : blk * 2 ^ p + 2 ^ p ≤ m := by rw [Nat.add_mul, Nat.one_mul] at hblk; exact hblk
    omega
  · simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    have hj : j < 2 ^ p := by simpa using hj2
    have hlt : blk * 2 ^ p + j < m := by
      rw [Nat.add_mul, Nat.one_mul] at hblk; omega
    simp [hlt]

private lemma isCliqueTable_eq_isSubClique (G : Graph) (S_in : List ℕ) :
    isCliqueTable G (modVerts G S_in) =
      tabulateLSB (modVerts G S_in).length fun bs =>
        @ite _ (IsSubClique G.induced ((setOfBits (modVerts G S_in).length bs).map
            (modVertsEquiv G S_in).toEmbedding)) (Classical.propDecidable _) 1 0 := by
  classical
  rw [isCliqueTable_eq_tabulateLSB]
  refine tabulateLSB_congr fun bs _ => ?_
  congr 1; apply propext
  simp only [isSubClique_iff, Finset.map_map, SimpleGraph.IsClique, Set.Pairwise, Finset.coe_map,
    Set.mem_image, Finset.mem_coe, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Function.Embedding.coe_subtype]
  constructor
  · rintro h u ⟨i, hi, rfl⟩ v ⟨j, hj, rfl⟩ hne
    have hij : i ≠ j := fun h => hne (congrArg (fun k => (modVertsEquiv G S_in k).1) h)
    have hadj := h i j hi hj hij
    rw [Graph.adjBool_eq_true_iff] at hadj
    exact hadj
  · intro h i j hi hj hij
    have hne : (modVertsEquiv G S_in i).1 ≠ (modVertsEquiv G S_in j).1 :=
      fun heq => hij ((modVertsEquiv G S_in).injective (Subtype.ext heq))
    have hadj := h ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ hne
    exact (Graph.adjBool_eq_true_iff G _ _).mpr hadj

private lemma auxAdjBool_iff (G : Graph) (S_in : List ℕ) (t₁ : ℕ)
    (u v : Fin ((remVerts G S_in).length + t₁)) :
    auxAdjBool G (remVerts G S_in) u.val v.val = true ↔
      auxAdj G.induced (remVertsEquiv G S_in) t₁ u v := by
  unfold auxAdjBool
  rw [auxAdj_iff]
  by_cases hu : u.val < (remVerts G S_in).length <;>
    by_cases hv : v.val < (remVerts G S_in).length
  · simp only [hu, hv, ↓reduceIte, ↓reduceDIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv, Option.getD_some,
      Graph.adjBool_eq_true_iff, Graph.induced_adj, remVertsEquiv_val]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

private lemma maskTable_auxTargetMask_eq (G : Graph) (S_in : List ℕ) (t₁ : ℕ)
    (u v : Fin ((remVerts G S_in).length + t₁)) :
    maskTable (auxTargetMask G (modVerts G S_in) (remVerts G S_in) u.val v.val) =
      tabulateLSB (modVerts G S_in).length fun bs =>
        @ite _ ((setOfBits (modVerts G S_in).length bs).map (modVertsEquiv G S_in).toEmbedding ⊆
            auxTarget G.induced (modFinset G S_in) (remVertsEquiv G S_in) t₁ u v)
          (Classical.propDecidable _) 1 0 := by
  classical
  have hlen : (auxTargetMask G (modVerts G S_in) (remVerts G S_in) u.val v.val).length =
      (modVerts G S_in).length := List.length_map _
  have hmt : ∀ (m : List Bool) (k : ℕ), m.length = k →
      maskTable m = tabulateLSB k fun bs =>
        if ∀ i : Fin k, i ∈ setOfBits k bs → m.getD i.val false = true then 1 else 0 := by
    rintro m _ rfl
    rw [maskTable_eq_tabulateLSB m]
    refine tabulateLSB_congr fun bs _ => ?_
    congr 1; apply propext; constructor <;> intro h i hi
    · simpa [List.getD_eq_getElem?_getD, i.isLt] using h i hi
    · simpa [List.getD_eq_getElem?_getD, i.isLt] using h i hi
  rw [hmt _ _ hlen]
  refine tabulateLSB_congr fun bs _ => ?_
  congr 1; apply propext
  have hmem : ∀ i : Fin (modVerts G S_in).length,
      (auxTargetMask G (modVerts G S_in) (remVerts G S_in) u.val v.val).getD i.val false = true ↔
      modVertsEquiv G S_in i ∈
        auxTarget G.induced (modFinset G S_in) (remVertsEquiv G S_in) t₁ u v := by
    intro i
    rw [mem_auxTarget_iff]
    simp only [auxTargetMask, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some]
    by_cases hu : u.val < (remVerts G S_in).length <;>
      by_cases hv : v.val < (remVerts G S_in).length
    · simp only [hu, hv, ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, List.getElem?_eq_getElem hu,
        List.getElem?_eq_getElem hv, Option.getD_some, Graph.adjBool_eq_true_iff,
        Graph.induced_adj, remVertsEquiv_val, modVertsEquiv_val]
    · simp only [hu, hv, ↓reduceIte, ↓reduceDIte, List.getElem?_eq_getElem hu, Option.getD_some,
        Graph.adjBool_eq_true_iff, Graph.induced_adj, remVertsEquiv_val, modVertsEquiv_val]
    · simp only [hu, hv, ↓reduceIte, ↓reduceDIte, List.getElem?_eq_getElem hv, Option.getD_some,
        Graph.adjBool_eq_true_iff, Graph.induced_adj, remVertsEquiv_val, modVertsEquiv_val]
    · simp [hu, hv]
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    exact (hmem i).mp (h i hi)
  · intro h i hi
    exact (hmem i).mpr (h (Finset.mem_map.mpr ⟨i, hi, rfl⟩))

private lemma buildModEntry_eq_toTable {G : Graph} {S_in : List ℕ} {q w t₀ t₁ : ℕ} [NeZero q]
    (hw : 1 ≤ w) (ht₀ : t₀ ≤ G.distinctVertices.length)
    (hN : (remVerts G S_in).length + t₁ ≤ 2 * G.distinctVertices.length)
    {seed : List Bool}
    (hseed : seed.length =
      ((4 * G.distinctVertices.length * G.distinctVertices.length + G.distinctVertices.length) *
        2 ^ (modVerts G S_in).length) * w)
    (u v : Fin ((remVerts G S_in).length + t₁)) :
    let S_list := modVerts G S_in
    let Vbar := remVerts G S_in
    let p := S_list.length
    let N := Vbar.length + t₁
    let K := 4 * G.distinctVertices.length * G.distinctVertices.length + G.distinctVertices.length
    let ξ : ModVar N t₀ (modFinset G S_in) → ZMod q := fun var =>
      ((bitsChunkEquiv (K * 2 ^ p) w ⟨seed, hseed⟩
        (modVarSlotFinset hN ht₀ var)).val : ZMod q)
    buildModEntry G S_list Vbar q p (2 ^ p) N (isCliqueTable G S_list)
        (bitsToNatsMod q w seed) u.val v.val =
      toTable q p ((subsetConvRingEquivOfEquiv (modVertsEquiv G S_in)).symm
        (SubsetConvRing.mapRingHom (MvPolynomial.eval ξ)
          (modMatrix G.induced (modFinset G S_in) (remVertsEquiv G S_in) t₀ t₁ (ZMod q) u v))) := by
  classical
  intro S_list Vbar p N K ξ
  have hblk_lt : ∀ a b : Fin N, (a.val * N + b.val + 1) * 2 ^ p ≤ K * 2 ^ p := fun a b => by
    apply Nat.mul_le_mul_right
    have h1 : a.val * N + b.val < N * N := by
      have hmul : (a.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N a.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul; have := b.isLt; omega
    have h2 : N * N ≤ 4 * G.distinctVertices.length * G.distinctVertices.length := by
      calc N * N ≤ (2 * G.distinctVertices.length) * (2 * G.distinctVertices.length) :=
            Nat.mul_le_mul hN hN
        _ = 4 * G.distinctVertices.length * G.distinctVertices.length := by ring
    dsimp only [K]; omega
  have hpos_entry : ∀ (a b : Fin N),
      zipTab (fun x y => (x * y) % q) p
        (zipTab (fun x y => x * y) p (isCliqueTable G S_list)
          (maskTable (auxTargetMask G S_list Vbar a.val b.val)))
        (sliceList ((a.val * N + b.val) * 2 ^ p) (2 ^ p) (bitsToNatsMod q w seed)) =
      toTable q p ((subsetConvRingEquivOfEquiv (modVertsEquiv G S_in)).symm
        (SubsetConvRing.mapRingHom (MvPolynomial.eval ξ)
          (phiPoly G.induced (modFinset G S_in) N t₀ (ZMod q) (Sum.inl (a, b))
            (auxTarget G.induced (modFinset G S_in) (remVertsEquiv G S_in) t₁ a b)))) := by
    intro a b
    rw [isCliqueTable_eq_isSubClique, maskTable_auxTargetMask_eq,
      sliceList_bitsToNatsMod_tabulateLSB hw hseed (hblk_lt a b),
      zipTab_tabulateLSB, zipTab_tabulateLSB, toTable_eq_tabulateLSB]
    refine tabulateLSB_congr fun bs hbs => ?_
    rw [subsetConvRingEquivOfEquiv_symm_toFun, phiPoly_eval_toFun]
    have hlt_m : (a.val * N + b.val) * 2 ^ p + bitsValLSB bs < K * 2 ^ p := by
      have h1 := hblk_lt a b
      have h2 := bitsValLSB_lt hbs
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [dite_eq_left hlt_m]
    have hslot : modVarSlotFinset hN ht₀ (Sum.inl (a, b),
        (setOfBits p bs).map (modVertsEquiv G S_in).toEmbedding) =
        ⟨(a.val * N + b.val) * 2 ^ p + bitsValLSB bs, hlt_m⟩ := by
      apply Fin.ext
      have hmap : ((setOfBits p bs).map (modVertsEquiv G S_in).toEmbedding).map
          (modVertsEquiv G S_in).symm.toEmbedding = setOfBits p bs := by
        ext x; simp
      change (modVarSlot hN ht₀ (Sum.inl (a, b),
        ((setOfBits p bs).map (modVertsEquiv G S_in).toEmbedding).map
          (modVertsEquiv G S_in).symm.toEmbedding)).val = _
      rw [hmap]
      change (a.val * N + b.val) * 2 ^ p + (finsetToFinLSB p (setOfBits p bs)).val = _
      rw [finsetToFinLSB_setOfBits hbs]
    by_cases hsub : (setOfBits p bs).map (modVertsEquiv G S_in).toEmbedding ⊆
        auxTarget G.induced (modFinset G S_in) (remVertsEquiv G S_in) t₁ a b
    · by_cases hcl : IsSubClique G.induced ((setOfBits p bs).map (modVertsEquiv G S_in).toEmbedding)
      · rw [ite_eq_left hcl, ite_eq_left hsub, ite_eq_left ⟨hsub, hcl⟩, mul_one, one_mul]
        dsimp only [ξ]
        rw [hslot, ZMod.val_natCast, Nat.mod_mod]
      · rw [ite_eq_right hcl, ite_eq_left hsub, zero_mul, zero_mul, Nat.zero_mod,
          ite_eq_right (fun h => hcl h.2), ZMod.val_zero]
    · rw [ite_eq_right hsub, mul_zero, zero_mul, Nat.zero_mod,
        ite_eq_right (fun h => hsub h.1), ZMod.val_zero]
  unfold buildModEntry
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hlt : u.val < v.val := huv
    rw [ite_eq_left hlt, modMatrix_lt_eq _ _ _ _ _ _ huv]
    by_cases hadj : auxAdj G.induced (remVertsEquiv G S_in) t₁ u v
    · rw [ite_eq_left ((auxAdjBool_iff G S_in t₁ u v).mpr hadj), ite_eq_left hadj]
      exact hpos_entry u v
    · rw [ite_eq_right (fun h => hadj ((auxAdjBool_iff G S_in t₁ u v).mp h)), ite_eq_right hadj,
        map_zero, map_zero]
      exact sqZero_eq_toTable q p
  · have hnl : ¬(u.val < u.val) := lt_irrefl _
    rw [ite_eq_right hnl, ite_eq_right hnl, modMatrix_diag_eq, map_zero, map_zero]
    exact sqZero_eq_toTable q p
  · have hnl : ¬(u.val < v.val) := not_lt_of_gt hvu
    have hlt : v.val < u.val := hvu
    rw [ite_eq_right hnl, ite_eq_left hlt, modMatrix_gt_eq _ _ _ _ _ _ hvu]
    by_cases hadj : auxAdj G.induced (remVertsEquiv G S_in) t₁ v u
    · have hadj' : auxAdj G.induced (remVertsEquiv G S_in) t₁ u v := auxAdj_symm hadj
      rw [ite_eq_left ((auxAdjBool_iff G S_in t₁ v u).mpr hadj), ite_eq_left hadj',
        map_neg, map_neg, ← sqNeg_eq_toTable]
      dsimp only
      congr 1
      exact hpos_entry v u
    · have hadj' : ¬auxAdj G.induced (remVertsEquiv G S_in) t₁ u v :=
        fun h => hadj (auxAdj_symm h)
      rw [ite_eq_right (fun h => hadj ((auxAdjBool_iff G S_in t₁ v u).mp h)), ite_eq_right hadj',
        map_zero, map_zero]
      exact sqZero_eq_toTable q p

/-- **Exact algebraic correctness of `evalModType`**: on `modVerts G S_in` and `remVerts G S_in`,
`evalModType` returns `true` iff `modulatorPoly` evaluated at `ξ` has nonzero `Finset.univ`
coefficient in `ZMod q`. -/
theorem evalModType_eq_decide {G : Graph} {S_in : List ℕ} {q w t₀ t₁ : ℕ} [NeZero q]
    (hw : 1 ≤ w) (ht₀ : t₀ ≤ G.distinctVertices.length)
    (hN : (remVerts G S_in).length + t₁ ≤ 2 * G.distinctVertices.length)
    {seed : List Bool}
    (hseed : seed.length =
      ((4 * G.distinctVertices.length * G.distinctVertices.length + G.distinctVertices.length) *
        2 ^ (modVerts G S_in).length) * w) :
    let S_list := modVerts G S_in
    let Vbar := remVerts G S_in
    let p := S_list.length
    let n := G.distinctVertices.length
    let N := Vbar.length + t₁
    let K := 4 * n * n + n
    let ξ : ModVar N t₀ (modFinset G S_in) → ZMod q := fun var =>
      ((bitsChunkEquiv (K * 2 ^ p) w ⟨seed, hseed⟩
        (modVarSlotFinset hN ht₀ var)).val : ZMod q)
    evalModType G S_list Vbar q n t₀ t₁ (bitsToNatsMod q w seed) =
      decide (MvPolynomial.eval ξ
        ((modulatorPoly G.induced (modFinset G S_in) (remVertsEquiv G S_in) t₀ t₁
          (ZMod q)).toFun Finset.univ) ≠ 0) := by
  classical
  intro S_list Vbar p n N K ξ
  have hq0 : (q == 0) = false := beq_false_of_ne (NeZero.ne q)
  rw [evalModType, ite_eq_right (by simp [hq0])]
  dsimp only
  let eS := modVertsEquiv G S_in
  let φ : SubsetConvRing (modFinset G S_in) (MvPolynomial (ModVar N t₀ (modFinset G S_in)) (ZMod q))
      →+* SubsetConvRing (Fin p) (ZMod q) :=
    ((subsetConvRingEquivOfEquiv eS).symm.toRingHom).comp
      (SubsetConvRing.mapRingHom (MvPolynomial.eval ξ))
  let A_Fin : Matrix (Fin N) (Fin N) (SubsetConvRing (Fin p) (ZMod q)) :=
    (modMatrix G.induced (modFinset G S_in) (remVertsEquiv G S_in) t₀ t₁ (ZMod q)).map φ
  have hA_alt : IsAlternating A_Fin := by
    have h0 := isAlternating_modMatrix G.induced (modFinset G S_in) (remVertsEquiv G S_in) t₀ t₁
      (ZMod q)
    exact ⟨fun i => by simp [A_Fin, h0.1 i], fun i j => by simp [A_Fin, h0.2 i j]⟩
  -- Step 1: `buildModMatrixFlat` produces the row-major flattened table of `A_Fin`.
  have hmat : buildModMatrixFlat G S_list Vbar q p (2 ^ p) N (isCliqueTable G S_list)
      (bitsToNatsMod q w seed) =
      (List.ofFn fun idx : Fin (N * N) =>
        A_Fin (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).flatMap (toTable q p) := by
    have hstep_inv : ∀ k ≤ N * N,
        buildModMatrixStep^[k]
          ((((G, (S_list, Vbar)), ((q, p), (2 ^ p, N))),
            (isCliqueTable G S_list, bitsToNatsMod q w seed)), (0, [])) =
          ((((G, (S_list, Vbar)), ((q, p), (2 ^ p, N))),
            (isCliqueTable G S_list, bitsToNatsMod q w seed)),
            (k, ((List.ofFn fun idx : Fin (N * N) =>
              A_Fin (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).take k).flatMap
              (toTable q p))) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', ih (by omega), buildModMatrixStep]
        dsimp only
        congr 1; congr 1
        have hlt : k < N * N := hk
        have hNpos : 0 < N := by
          by_contra hN0; push Not at hN0; have h0 : N = 0 := by omega
          rw [h0] at hlt; simp at hlt
        have hu : k / N < N := Nat.div_lt_of_lt_mul hlt
        have hv : k % N < N := Nat.mod_lt k hNpos
        have hsymm : finProdFinEquiv.symm ⟨k, hlt⟩ = (⟨k / N, hu⟩, ⟨k % N, hv⟩) :=
          Prod.ext (Fin.ext rfl) (Fin.ext rfl)
        have htake : (List.ofFn fun idx : Fin (N * N) =>
              A_Fin (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).take (k + 1) =
            (List.ofFn fun idx : Fin (N * N) =>
              A_Fin (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).take k ++
            [A_Fin ⟨k / N, hu⟩ ⟨k % N, hv⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hlt]), List.getElem_ofFn, hsymm]
        rw [htake, List.flatMap_append, List.flatMap_singleton]
        congr 1
        exact buildModEntry_eq_toTable hw ht₀ hN hseed ⟨k / N, hu⟩ ⟨k % N, hv⟩
    rw [buildModMatrixFlat, hstep_inv (N * N) le_rfl]
    dsimp only
    rw [List.take_of_length_le (by simp)]
  -- Step 2: `evalPfaffianTables` evaluates `pfaffian A_Fin`.
  have hpf : evalPfaffianTables q p N
      (buildModMatrixFlat G S_list Vbar q p (2 ^ p) N (isCliqueTable G S_list)
        (bitsToNatsMod q w seed)) = toTable q p (pfaffian A_Fin) := by
    rw [hmat, evalPfaffianTables_eq_toTable A_Fin hA_alt]
  -- Step 3: `mulPureFactors` multiplies by `∏ i : Fin t₀, φ (phiPoly ... (Sum.inr i) univ)`.
  have hpure : ∀ (i : Fin t₀),
      zipTab (fun x y => (x * y) % q) p (isCliqueTable G S_list)
        (sliceList ((4 * n * n + i.val) * 2 ^ p) (2 ^ p) (bitsToNatsMod q w seed)) =
      toTable q p (φ (phiPoly G.induced (modFinset G S_in) N t₀ (ZMod q) (Sum.inr i)
        Finset.univ)) := by
    intro i
    have hblk : (4 * n * n + i.val + 1) * 2 ^ p ≤ K * 2 ^ p :=
      Nat.mul_le_mul_right _ (by dsimp only [K]; have := i.isLt; omega)
    rw [isCliqueTable_eq_isSubClique, sliceList_bitsToNatsMod_tabulateLSB hw hseed hblk,
      zipTab_tabulateLSB, toTable_eq_tabulateLSB]
    refine tabulateLSB_congr fun bs hbs => ?_
    change _ = (((subsetConvRingEquivOfEquiv eS).symm
      (SubsetConvRing.mapRingHom (MvPolynomial.eval ξ)
        (phiPoly G.induced (modFinset G S_in) N t₀ (ZMod q) (Sum.inr i) Finset.univ))).toFun
      (setOfBits p bs)).val
    rw [subsetConvRingEquivOfEquiv_symm_toFun, phiPoly_eval_toFun]
    have hlt_m : (4 * n * n + i.val) * 2 ^ p + bitsValLSB bs < K * 2 ^ p := by
      have h2 := bitsValLSB_lt hbs
      rw [Nat.add_mul, Nat.one_mul] at hblk; omega
    rw [dite_eq_left hlt_m]
    have hslot : modVarSlotFinset hN ht₀ (Sum.inr i,
        (setOfBits p bs).map eS.toEmbedding) =
        ⟨(4 * n * n + i.val) * 2 ^ p + bitsValLSB bs, hlt_m⟩ := by
      apply Fin.ext
      have hmap : ((setOfBits p bs).map eS.toEmbedding).map eS.symm.toEmbedding =
          setOfBits p bs := by ext x; simp
      change (modVarSlot hN ht₀ (Sum.inr i,
        ((setOfBits p bs).map eS.toEmbedding).map eS.symm.toEmbedding)).val = _
      rw [hmap]
      change (4 * n * n + i.val) * 2 ^ p + (finsetToFinLSB p (setOfBits p bs)).val = _
      rw [finsetToFinLSB_setOfBits hbs]
    by_cases hcl : IsSubClique G.induced ((setOfBits p bs).map eS.toEmbedding)
    · rw [ite_eq_left hcl, ite_eq_left ⟨Finset.subset_univ _, hcl⟩, one_mul]
      dsimp only [ξ]
      rw [hslot, ZMod.val_natCast, Nat.mod_mod]
    · rw [ite_eq_right hcl, ite_eq_right (fun h => hcl h.2), zero_mul, Nat.zero_mod, ZMod.val_zero]
  have hmul_inv : ∀ k (hk : k ≤ t₀),
      mulPureStep^[k] ((((q, p), (2 ^ p, n)),
          (isCliqueTable G S_list, bitsToNatsMod q w seed)), (0, toTable q p (pfaffian A_Fin))) =
        ((((q, p), (2 ^ p, n)),
          (isCliqueTable G S_list, bitsToNatsMod q w seed)),
          (k, toTable q p (pfaffian A_Fin * ∏ i : Fin k,
            φ (phiPoly G.induced (modFinset G S_in) N t₀ (ZMod q)
              (Sum.inr ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) Finset.univ)))) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega), mulPureStep]
      dsimp only
      congr 1; congr 1
      rw [hpure ⟨k, hk⟩, sqMul_eq_toTable, Fin.prod_univ_castSucc, mul_assoc]
      rfl
  rw [hpf, mulPureFactors, hmul_inv t₀ le_rfl]
  dsimp only
  rw [lastEntry_toTable]
  have hval_eq :
      (pfaffian A_Fin * ∏ i : Fin t₀,
        φ (phiPoly G.induced (modFinset G S_in) N t₀ (ZMod q) (Sum.inr i)
          Finset.univ)).toFun Finset.univ =
      MvPolynomial.eval ξ
        ((modulatorPoly G.induced (modFinset G S_in) (remVertsEquiv G S_in) t₀ t₁
          (ZMod q)).toFun Finset.univ) := by
    rw [modulatorPoly_eval]
    have hring : pfaffian A_Fin * ∏ i : Fin t₀,
          φ (phiPoly G.induced (modFinset G S_in) N t₀ (ZMod q) (Sum.inr i) Finset.univ) =
        (subsetConvRingEquivOfEquiv eS).symm
          (pfaffian ((modMatrix G.induced (modFinset G S_in) (remVertsEquiv G S_in) t₀ t₁
            (ZMod q)).map (SubsetConvRing.mapRingHom (MvPolynomial.eval ξ))) *
            ∏ i : Fin t₀, SubsetConvRing.mapRingHom (MvPolynomial.eval ξ)
              (phiPoly G.induced (modFinset G S_in) N t₀ (ZMod q) (Sum.inr i) Finset.univ)) := by
      change _ = (subsetConvRingEquivOfEquiv (R := ZMod q) eS).symm.toRingHom _
      rw [map_mul, map_prod, pfaffian_map]
      congr 1
    rw [hring]
    have huniv := subsetConvRingEquivOfEquiv_toFun_univ eS.symm
      (pfaffian ((modMatrix G.induced (modFinset G S_in) (remVertsEquiv G S_in) t₀ t₁
        (ZMod q)).map (SubsetConvRing.mapRingHom (MvPolynomial.eval ξ))) *
        ∏ i : Fin t₀, SubsetConvRing.mapRingHom (MvPolynomial.eval ξ)
          (phiPoly G.induced (modFinset G S_in) N t₀ (ZMod q) (Sum.inr i) Finset.univ))
    exact huniv
  rw [hval_eq]
  congr 1; apply propext
  exact not_congr (ZMod.val_eq_zero _)

/-! ### 7. Table Size/Value Bounds and Polytime Helpers for `ModulatorVerifierTime` -/

lemma mem_unshuffle_iter {α : Type*} (k : ℕ) (L : List α) {x : α}
    (hx : x ∈ unshuffle^[k] L) : x ∈ L :=
  mem_iterate_unshuffle_imp hx

lemma mem_zipTab_mem {α β : Type*} {f : α → α → β} {p : ℕ} {a b : List α} {y : β}
    (hy : y ∈ zipTab f p a b) : ∃ u ∈ a ++ b, ∃ v ∈ a ++ b, f u v = y := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_zipTab_imp hy
  exact ⟨u, hu, v, hv, rfl⟩

lemma length_sqMul_le_twoPow (q p : ℕ) (a b : List ℕ)
    (ha : a.length ≤ 2 ^ p) (hb : b.length ≤ 2 ^ p) :
    (sqMul q p a b).length ≤ 2 ^ p :=
  length_sqMul_le_of_le q p a b ha hb

lemma mem_sqMul_lt {q p : ℕ} (hq : 0 < q) (a b : List ℕ) :
    ∀ y ∈ sqMul q p a b, y < q := by
  intro y hy
  obtain ⟨u, v, rfl⟩ := mem_zipTab_exists hy
  exact Nat.mod_lt _ hq

lemma buildModEntry_bounds {G : Graph} {S Vbar : List ℕ} {q p N : ℕ}
    (hq : 0 < q) (hp : S.length = p) {clTab allVals : List ℕ} (hcl : clTab.length ≤ 2 ^ p)
    (u v : ℕ) :
    (buildModEntry G S Vbar q p (2 ^ p) N clTab allVals u v).length ≤ 2 ^ p ∧
      ∀ y ∈ buildModEntry G S Vbar q p (2 ^ p) N clTab allVals u v, y < q := by
  have hzero : (sqZero p).length = 2 ^ p ∧ ∀ y ∈ sqZero p, y < q := by
    have hlen : ∀ k : ℕ, ((fun L : List ℕ => L ++ L)^[k] [0]).length = 2 ^ k ∧
        ∀ y ∈ ((fun L : List ℕ => L ++ L)^[k] [0]), y = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', List.length_append, ih.1, pow_succ, Nat.mul_two]
        refine ⟨rfl, fun y hy => ?_⟩
        rcases List.mem_append.mp hy with hy | hy <;> exact ih.2 y hy
    exact ⟨(hlen p).1, fun y hy => by rw [(hlen p).2 y hy]; exact hq⟩
  have hzip_bd : ∀ (a b : ℕ),
      let z := zipTab (fun x y => (x * y) % q) p
        (zipTab (fun x y => x * y) p clTab (maskTable (auxTargetMask G S Vbar a b)))
        (sliceList ((a * N + b) * 2 ^ p) (2 ^ p) allVals)
      z.length ≤ 2 ^ p ∧ ∀ y ∈ z, y < q := fun a b => by
    have hm_len : (maskTable (auxTargetMask G S Vbar a b)).length = 2 ^ p := by
      rw [length_maskTable, auxTargetMask, List.length_map, hp]
    have hsl_len : (sliceList ((a * N + b) * 2 ^ p) (2 ^ p) allVals).length ≤ 2 ^ p := by
      rw [sliceList_eq]; exact List.length_take_le _ _
    refine ⟨by rw [length_zipTab, length_zipTab, hm_len]; omega, fun y hy => ?_⟩
    obtain ⟨r, s, rfl⟩ := mem_zipTab_exists hy
    exact Nat.mod_lt _ hq
  unfold buildModEntry
  split_ifs
  · exact hzip_bd u v
  · exact ⟨hzero.1.le, hzero.2⟩
  · have hz := hzip_bd v u
    refine ⟨by rw [length_sqNeg]; exact hz.1, fun y hy => ?_⟩
    rw [sqNeg_eq_map] at hy
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hy
    exact Nat.mod_lt _ hq
  · exact ⟨hzero.1.le, hzero.2⟩
  · exact ⟨hzero.1.le, hzero.2⟩

lemma polyTime_auxAdjBool :
    ComputableInPolyTime
      (fun x : (Graph × List ℕ) × (ℕ × ℕ) => auxAdjBool x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encUnary encUnary)) encBool := by
  let encIn := encPair (encPair encGraph (encList encNat)) (encPair encUnary encUnary)
  have hG : ComputableInPolyTime (fun x : (Graph × List ℕ) × (ℕ × ℕ) => x.1.1) encIn encGraph :=
    (fst _ _).comp (fst _ _)
  have hV : ComputableInPolyTime (fun x : (Graph × List ℕ) × (ℕ × ℕ) => x.1.2)
      encIn (encList encNat) := (snd _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun x : (Graph × List ℕ) × (ℕ × ℕ) => x.2.1) encIn encUnary :=
    (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun x : (Graph × List ℕ) × (ℕ × ℕ) => x.2.2) encIn encUnary :=
    (snd _ _).comp (snd _ _)
  have hlen : ComputableInPolyTime (fun x : (Graph × List ℕ) × (ℕ × ℕ) => x.1.2.length)
      encIn encUnary := (ComputableInPolyTime.length (enc := encNat)).comp hV
  have hult : ComputableInPolyTime
      (fun x : (Graph × List ℕ) × (ℕ × ℕ) => decide (x.2.1 < x.1.2.length))
      encIn encBool := ComputableInPolyTime.unary_lt.comp (hu.pair hlen)
  have hvlt : ComputableInPolyTime
      (fun x : (Graph × List ℕ) × (ℕ × ℕ) => decide (x.2.2 < x.1.2.length))
      encIn encBool := ComputableInPolyTime.unary_lt.comp (hv.pair hlen)
  have hgu : ComputableInPolyTime (fun x : (Graph × List ℕ) × (ℕ × ℕ) => x.1.2.getD x.2.1 0)
      encIn encNat := ComputableInPolyTime.listGetDWithInput hV hu 0
  have hgv : ComputableInPolyTime (fun x : (Graph × List ℕ) × (ℕ × ℕ) => x.1.2.getD x.2.2 0)
      encIn encNat := ComputableInPolyTime.listGetDWithInput hV hv 0
  have hadj : ComputableInPolyTime
      (fun x : (Graph × List ℕ) × (ℕ × ℕ) => x.1.1.adjBool (x.1.2.getD x.2.1 0)
        (x.1.2.getD x.2.2 0))
      encIn encBool := Graph.computableInPolyTime_adjBool_comp hG hgu hgv
  have hite := ComputableInPolyTime.ite hult (ComputableInPolyTime.ite hvlt hadj (const true)) hvlt
  convert hite using 1
  funext x; simp [auxAdjBool]

lemma polyTime_auxTargetMask :
    ComputableInPolyTime
      (fun x : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        auxTargetMask x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
      (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
        (encPair encUnary encUnary))
      (encList encBool) := by
  let encIn := encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair encUnary encUnary)
  let encQ := encPair encIn encNat
  have hS : ComputableInPolyTime
      (fun x : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) => x.1.2.1) encIn (encList encNat) :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hG : ComputableInPolyTime (fun q : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ => q.1.1.1)
      encQ encGraph := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hV : ComputableInPolyTime (fun q : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ => q.1.1.2.2)
      encQ (encList encNat) := (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hu : ComputableInPolyTime (fun q : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ => q.1.2.1)
      encQ encUnary := (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hv : ComputableInPolyTime (fun q : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ => q.1.2.2)
      encQ encUnary := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hs : ComputableInPolyTime (fun q : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ => q.2)
      encQ encNat := snd _ _
  have hlen : ComputableInPolyTime
      (fun q : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ => q.1.1.2.2.length) encQ encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp hV
  have hult : ComputableInPolyTime
      (fun q : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ => decide (q.1.2.1 < q.1.1.2.2.length))
      encQ encBool := ComputableInPolyTime.unary_lt.comp (hu.pair hlen)
  have hvlt : ComputableInPolyTime
      (fun q : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ => decide (q.1.2.2 < q.1.1.2.2.length))
      encQ encBool := ComputableInPolyTime.unary_lt.comp (hv.pair hlen)
  have hgu : ComputableInPolyTime
      (fun q : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ => q.1.1.2.2.getD q.1.2.1 0)
      encQ encNat := ComputableInPolyTime.listGetDWithInput hV hu 0
  have hgv : ComputableInPolyTime
      (fun q : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ => q.1.1.2.2.getD q.1.2.2 0)
      encQ encNat := ComputableInPolyTime.listGetDWithInput hV hv 0
  have hau : ComputableInPolyTime
      (fun q : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ =>
        q.1.1.1.adjBool (q.1.1.2.2.getD q.1.2.1 0) q.2) encQ encBool :=
    Graph.computableInPolyTime_adjBool_comp hG hgu hs
  have hav : ComputableInPolyTime
      (fun q : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ =>
        q.1.1.1.adjBool (q.1.1.2.2.getD q.1.2.2 0) q.2) encQ encBool :=
    Graph.computableInPolyTime_adjBool_comp hG hgv hs
  have hboth : ComputableInPolyTime
      (fun q : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ =>
        q.1.1.1.adjBool (q.1.1.2.2.getD q.1.2.1 0) q.2 &&
          q.1.1.1.adjBool (q.1.1.2.2.getD q.1.2.2 0) q.2) encQ encBool := by fun_prop
  have htest : ComputableInPolyTime
      (fun p : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × ℕ =>
        if decide (p.1.2.1 < p.1.1.2.2.length) then
          if decide (p.1.2.2 < p.1.1.2.2.length) then
            p.1.1.1.adjBool (p.1.1.2.2.getD p.1.2.1 0) p.2 &&
              p.1.1.1.adjBool (p.1.1.2.2.getD p.1.2.2 0) p.2
          else p.1.1.1.adjBool (p.1.1.2.2.getD p.1.2.1 0) p.2
        else if decide (p.1.2.2 < p.1.1.2.2.length) then
          p.1.1.1.adjBool (p.1.1.2.2.getD p.1.2.2 0) p.2
        else false)
      (encPair encIn encNat) encBool :=
    ComputableInPolyTime.ite hult
      (ComputableInPolyTime.ite hvlt hboth hau)
      (ComputableInPolyTime.ite hvlt hav (const false))
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (a : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) (s : ℕ) =>
      if decide (a.2.1 < a.1.2.2.length) then
        if decide (a.2.2 < a.1.2.2.length) then
          a.1.1.adjBool (a.1.2.2.getD a.2.1 0) s &&
            a.1.1.adjBool (a.1.2.2.getD a.2.2 0) s
        else a.1.1.adjBool (a.1.2.2.getD a.2.1 0) s
      else if decide (a.2.2 < a.1.2.2.length) then
        a.1.1.adjBool (a.1.2.2.getD a.2.2 0) s
      else false) hS htest
  convert hmap using 1
  funext x; simp [auxTargetMask]

/-! ### Semantic API lemmas for matrix building, pure-factor multiplication, and `evalModType` -/

lemma lastEntry_eq_headD (twoPow : ℕ) (L : List ℕ) :
    lastEntry twoPow L = (sliceList (twoPow - 1) 1 L).headD 0 := rfl

lemma length_auxTargetMask (G : Graph) (S Vbar : List ℕ) (u v : ℕ) :
    (auxTargetMask G S Vbar u v).length = S.length := List.length_map _

lemma buildModEntry_eq_ite (G : Graph) (S Vbar : List ℕ) (q p twoPow N : ℕ)
    (clTab allVals : List ℕ) (u v : ℕ) :
    buildModEntry G S Vbar q p twoPow N clTab allVals u v =
      if u < v then
        if auxAdjBool G Vbar u v then
          zipTab (fun a b => (a * b) % q) p
            (zipTab (fun a b => a * b) p clTab (maskTable (auxTargetMask G S Vbar u v)))
            (sliceList ((u * N + v) * twoPow) twoPow allVals)
        else sqZero p
      else if v < u then
        if auxAdjBool G Vbar v u then
          sqNeg q (zipTab (fun a b => (a * b) % q) p
            (zipTab (fun a b => a * b) p clTab (maskTable (auxTargetMask G S Vbar v u)))
            (sliceList ((v * N + u) * twoPow) twoPow allVals))
        else sqZero p
      else sqZero p := rfl

lemma buildModMatrixStep_eq (st : MatBuildIn × (ℕ × List ℕ)) :
    buildModMatrixStep st =
      (st.1, (st.2.1 + 1, st.2.2 ++
        buildModEntry st.1.1.1.1 st.1.1.1.2.1 st.1.1.1.2.2 st.1.1.2.1.1 st.1.1.2.1.2
          st.1.1.2.2.1 st.1.1.2.2.2 st.1.2.1 st.1.2.2
          (st.2.1 / st.1.1.2.2.2) (st.2.1 % st.1.1.2.2.2))) := rfl

lemma buildModMatrixFlat_eq (G : Graph) (S Vbar : List ℕ) (q p twoPow N : ℕ)
    (clTab allVals : List ℕ) :
    buildModMatrixFlat G S Vbar q p twoPow N clTab allVals =
      (buildModMatrixStep^[N * N]
        ((((G, (S, Vbar)), ((q, p), (twoPow, N))), (clTab, allVals)), (0, []))).2.2 := rfl

lemma mulPureStep_eq (st : PureMulIn × (ℕ × List ℕ)) :
    mulPureStep st =
      (st.1, (st.2.1 + 1,
        sqMul st.1.1.1.1 st.1.1.1.2 st.2.2
          (zipTab (fun a b => (a * b) % st.1.1.1.1) st.1.1.1.2 st.1.2.1
            (sliceList ((4 * st.1.1.2.2 * st.1.1.2.2 + st.2.1) * st.1.1.2.1)
              st.1.1.2.1 st.1.2.2)))) := rfl

lemma mulPureFactors_eq (q p twoPow n t₀ : ℕ) (clTab allVals initTab : List ℕ) :
    mulPureFactors q p twoPow n t₀ clTab allVals initTab =
      (mulPureStep^[t₀] ((((q, p), (twoPow, n)), (clTab, allVals)), (0, initTab))).2.2 := rfl

lemma evalModType_eq (G : Graph) (S Vbar : List ℕ) (q n t₀ t₁ : ℕ) (allVals : List ℕ) :
    evalModType G S Vbar q n t₀ t₁ allVals =
      if q == 0 then false
      else
        decide (lastEntry (2 ^ S.length)
          (mulPureFactors q S.length (2 ^ S.length) n t₀ (isCliqueTable G S) allVals
            (evalPfaffianTables q S.length (Vbar.length + t₁)
              (buildModMatrixFlat G S Vbar q S.length (2 ^ S.length) (Vbar.length + t₁)
                (isCliqueTable G S) allVals))) ≠ 0) := rfl

end Papers.arxiv_2509_12347
