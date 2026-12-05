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
public import Papers.arxiv_2509_12347.ModulatorVerifierTime
public import Papers.arxiv_2509_12347.PolynomialIdentity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized `O*(2^p)` Algorithms Given a Co-Triangle or Clique Modulator

This module formalizes the core randomized modulator algorithms of Shyan Akmal and Tomohiro Koana,
"Graph Coloring Below Guarantees via Co-Triangle Packing" (`arXiv:2509.12347`):

* `lemma_main_cliqueCover`: `k`-Clique Cover parameterized by the size `p` of a given `K₃`-free
  modulator is solved in one-sided `RP` randomized time `O*(2^p)` with false-negative error at most
  `1 / 3` and zero false positives (`main.tex:520-760`).
* **`lemma_main` (`lemma:main`, `main.tex:330-333`)**: `k`-Coloring parameterized by the size `p`
  of a given `K₃ᶜ`-free (co-triangle) modulator is solved in one-sided `RP` randomized time
  `O*(2^p)` (`SolvesWithErrorInExpTime` at rate `δ = 1`, plus native `MultiTapePTM` compilation
  `lemma_main_ptm`).
* **`prop_modulator` (`prop:modulator`, `main.tex:293-297`)**: `k`-Coloring parameterized by the
  size `p` of a given `K₂ᶜ`-free (clique) modulator is solved in one-sided `RP` randomized time
  `O*(2^p)` (`SolvesWithErrorInExpTime` at rate `δ = 1`, plus `prop_modulator_ptm`).
-/

public section

namespace Papers.arxiv_2509_12347

open Cslib Cslib.Complexity SimpleGraph Turing Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Random Seed Length (`modulatorCoinLen`) and `O*(2^p)` Unary Preparation -/

/-- Number of random coins required for a `ModulatorInstance`:
`((4 * n * n + n) * 2 ^ p) * w` where `n = |V(G)|`, `p = |S ∩ V(G)|`, and `w = bitWidth (6*(n+1))`.
-/
@[expose] def modulatorCoinLen (x : ModulatorInstance) : ℕ :=
  let n := x.graph.distinctVertices.length
  let p := (modVerts x.graph x.modulator).length
  let w := bitWidth (6 * (n + 1))
  ((4 * n * n + n) * 2 ^ p) * w

private lemma length_distinctVertices_le (G : Graph) :
    G.distinctVertices.length ≤ G.vertices.length := by
  rw [← List.toFinset_card_of_nodup G.nodup_distinctVertices]
  exact (Finset.card_le_card fun v hv =>
    List.mem_toFinset.mpr (Graph.mem_distinctVertices.mp (List.mem_toFinset.mp hv))).trans
      (List.toFinset_card_le _)

private lemma polyTime_modInstance_n :
    ComputableInPolyTime (fun x : ModulatorInstance => x.graph.distinctVertices.length)
      encModulatorInstance encUnary :=
  (ComputableInPolyTime.length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp
      (encModulatorInstance_graph_polyTime ComputableInPolyTime.id'))

private lemma polyTime_modInstance_S :
    ComputableInPolyTime (fun x : ModulatorInstance => modVerts x.graph x.modulator)
      encModulatorInstance (encList encNat) :=
  polyTime_modVerts.comp
    ((encModulatorInstance_graph_polyTime ComputableInPolyTime.id').pair
      (encModulatorInstance_modulator_polyTime ComputableInPolyTime.id'))

private lemma polyTime_modInstance_Vbar :
    ComputableInPolyTime (fun x : ModulatorInstance => remVerts x.graph x.modulator)
      encModulatorInstance (encList encNat) :=
  polyTime_remVerts.comp
    ((encModulatorInstance_graph_polyTime ComputableInPolyTime.id').pair
      (encModulatorInstance_modulator_polyTime ComputableInPolyTime.id'))

private lemma polyTime_modInstance_p :
    ComputableInPolyTime (fun x : ModulatorInstance => (modVerts x.graph x.modulator).length)
      encModulatorInstance encUnary :=
  (ComputableInPolyTime.length_list encNat).comp polyTime_modInstance_S

private lemma polyTime_modInstance_sixN1 :
    ComputableInPolyTime (fun x : ModulatorInstance => 6 * (x.graph.distinctVertices.length + 1))
      encModulatorInstance encUnary :=
  ComputableInPolyTime.unary_mul' (const (encOut := encUnary) 6)
    (ComputableInPolyTime.unary_add' polyTime_modInstance_n (const (encOut := encUnary) 1))

private lemma computableInO_modulatorCoinLen :
    ∃ d, ComputableInO modulatorCoinLen encModulatorInstance encUnary
      (fun x => 2 ^ (modVerts x.graph x.modulator).length *
        ((encModulatorInstance x).length + 1) ^ d)
      (fun x => 2 ^ (modVerts x.graph x.modulator).length *
        ((encModulatorInstance x).length + 1) ^ d) := by
  have hbase_len : ComputableInPolyTime
      (fun x : ModulatorInstance =>
        let n := x.graph.distinctVertices.length
        (4 * n * n + n) * bitWidth (6 * (n + 1)))
      encModulatorInstance encUnary := by
    have hn := polyTime_modInstance_n
    have hw := polyTime_bitWidth.comp polyTime_modInstance_sixN1
    have h4nn := ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (const (encOut := encUnary) 4) hn) hn
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' h4nn hn) hw
  have hinit_p : ComputableInPolyTime
      (fun x : ModulatorInstance =>
        let n := x.graph.distinctVertices.length
        List.replicate ((4 * n * n + n) * bitWidth (6 * (n + 1))) true)
      encModulatorInstance encBits :=
    (ComputableInPolyTime.bitsReplicate true).comp hbase_len
  have hp_bin : ComputableInPolyTime
      (fun x : ModulatorInstance => (modVerts x.graph x.modulator).length)
      encModulatorInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp polyTime_modInstance_p
  obtain ⟨di, _, hdi⟩ := hinit_p.exists_degree
  obtain ⟨dp, _, hdp⟩ := hp_bin.exists_degree
  have hdbl : ComputableInO (fun L : List Bool => L ++ L) encBits encBits
      (fun L => L.length) (fun L => L.length) :=
    mono_same (ComputableInO.bitsAppend' (ComputableInO.id' (encMid := encBits))
      (ComputableInO.id' (encMid := encBits))) 2 fun L => by
      simp [encBits_apply]; omega
  have hinv : ∀ (x : ModulatorInstance) (k : ℕ),
      (fun L : List Bool => L ++ L)^[k]
          (List.replicate
            ((4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
              x.graph.distinctVertices.length) *
              bitWidth (6 * (x.graph.distinctVertices.length + 1))) true) =
        List.replicate
          (2 ^ k * ((4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
            x.graph.distinctVertices.length) *
            bitWidth (6 * (x.graph.distinctVertices.length + 1)))) true := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ← List.replicate_add]
      congr 1; rw [pow_succ]; ring
  let Mf : ModulatorInstance → ℕ := fun x => (encModulatorInstance x).length + 1
  let B : ModulatorInstance → ℕ := fun x =>
    64 * 2 ^ (modVerts x.graph x.modulator).length * (Mf x) ^ 3
  have hn_le_M : ∀ x : ModulatorInstance, x.graph.distinctVertices.length ≤ Mf x := fun x => by
    have h1 : x.graph.distinctVertices.length ≤ x.graph.vertices.length :=
      length_distinctVertices_le x.graph
    have h2 : x.graph.vertices.length ≤ (encList encNat x.graph.vertices).length :=
      length_le_length_encList encNat x.graph.vertices
    have h3 : (encList encNat x.graph.vertices).length ≤ (encGraph x.graph).length := by
      rw [encGraph_apply, length_encPair]; dsimp only; omega
    have h4 : (encGraph x.graph).length ≤ (encModulatorInstance x).length := by
      change (encGraph x.graph).length ≤
        (encPair encGraph (encPair encNat (encList encNat))
          (x.graph, (x.colors, x.modulator))).length
      rw [length_encPair]; dsimp only; omega
    dsimp only [Mf]; omega
  have hbase_le : ∀ x : ModulatorInstance,
      (4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
        x.graph.distinctVertices.length) *
        bitWidth (6 * (x.graph.distinctVertices.length + 1)) ≤ 64 * (Mf x) ^ 3 := fun x => by
    have hn := hn_le_M x
    have hw : bitWidth (6 * (x.graph.distinctVertices.length + 1)) ≤ 12 * Mf x :=
      (bitWidth_spec _).2.trans (by dsimp only [Mf] at hn ⊢; omega)
    have h1 : 4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
        x.graph.distinctVertices.length ≤ 5 * (Mf x) ^ 2 := by
      have hM1 : 1 ≤ Mf x := Nat.succ_pos _
      have hsq : x.graph.distinctVertices.length * x.graph.distinctVertices.length ≤
          (Mf x) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hn hn
      have h4 : 4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length =
          4 * (x.graph.distinctVertices.length * x.graph.distinctVertices.length) :=
        Nat.mul_assoc 4 _ _
      have hMsq : Mf x ≤ (Mf x) ^ 2 := Nat.le_self_pow (by decide) _
      rw [h4]; omega
    calc _ ≤ (5 * (Mf x) ^ 2) * (12 * Mf x) := Nat.mul_le_mul h1 hw
      _ = 60 * (Mf x) ^ 3 := by ring
      _ ≤ 64 * (Mf x) ^ 3 := Nat.mul_le_mul_right _ (by decide)
  have hiter := ComputableInO.iterate (γ := ModulatorInstance) (β := List Bool)
    (n := fun x => (modVerts x.graph x.modulator).length)
    (init := fun x => List.replicate
      ((4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
        x.graph.distinctVertices.length) *
        bitWidth (6 * (x.graph.distinctVertices.length + 1))) true)
    (step := fun L => L ++ L) (R := B) (Q := B) (B := B)
    hdp.inO hdi.inO hdbl
    (fun x k hk => by
      rw [hinv, List.length_replicate]
      dsimp only [B]
      calc 2 ^ k * _ ≤ 2 ^ (modVerts x.graph x.modulator).length * (64 * (Mf x) ^ 3) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) (hbase_le x)
        _ = 64 * 2 ^ (modVerts x.graph x.modulator).length * (Mf x) ^ 3 := by ring)
    (fun x k hk => by
      rw [hinv, List.length_replicate]
      dsimp only [B]
      calc 2 ^ k * _ ≤ 2 ^ (modVerts x.graph x.modulator).length * (64 * (Mf x) ^ 3) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) (hbase_le x)
        _ = 64 * 2 ^ (modVerts x.graph x.modulator).length * (Mf x) ^ 3 := by ring)
    (fun x k hk => by
      rw [encBits_apply, hinv, List.length_replicate]
      dsimp only [B]
      calc 2 ^ k * _ ≤ 2 ^ (modVerts x.graph x.modulator).length * (64 * (Mf x) ^ 3) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) (hbase_le x)
        _ = 64 * 2 ^ (modVerts x.graph x.modulator).length * (Mf x) ^ 3 := by ring)
  let D := dp + di + 6
  refine ⟨D, (mono_of_space_le hiter (fun x => ?_) 512 fun x => ?_).of_enc_eq fun x => by
    rw [hinv, encBits_apply, encUnary_apply]
    congr 1; dsimp only [modulatorCoinLen]; ring⟩
  · have hmul : ∀ a b : ℕ, b ≤ (a + 1) * b := fun a b => Nat.le_mul_of_pos_left b (Nat.succ_pos a)
    have hsq : ∀ n : ℕ, n ≤ (n + 1) ^ 2 := fun n =>
      (Nat.le_add_right n 1).trans (Nat.le_self_pow (by decide) _)
    have h1 := hmul (modVerts x.graph x.modulator).length
      (B x + B x + ((encNat (modVerts x.graph x.modulator).length).length + 1) ^ 2)
    have h2 := hsq (encNat (modVerts x.graph x.modulator).length).length
    omega
  · dsimp only [B, Mf]
    set M := (encModulatorInstance x).length + 1
    set P2 := 2 ^ (modVerts x.graph x.modulator).length
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hP2 : 1 ≤ P2 := Nat.one_le_two_pow
    have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
    have hp_le : (modVerts x.graph x.modulator).length ≤ M := by
      have := length_modVerts_add_remVerts x.graph x.modulator
      have hn := hn_le_M x; dsimp only [Mf] at hn; omega
    have h1 : M ^ dp ≤ P2 * M ^ D :=
      (hpowM dp (by dsimp only [D]; omega)).trans (Nat.le_mul_of_pos_left _ hP2)
    have h2 : M ^ di ≤ P2 * M ^ D :=
      (hpowM di (by dsimp only [D]; omega)).trans (Nat.le_mul_of_pos_left _ hP2)
    have h3 : ((modVerts x.graph x.modulator).length + 1) * (64 * P2 * M ^ 3) ≤
        128 * (P2 * M ^ D) := by
      calc _ ≤ (2 * M) * (64 * P2 * M ^ 3) := Nat.mul_le_mul (by omega) le_rfl
        _ = 128 * (P2 * M ^ 4) :=
            (fun m p : ℕ => by ring : ∀ m p : ℕ, (2 * m) * (64 * p * m ^ 3) = 128 * (p * m ^ 4))
              M P2
        _ ≤ 128 * (P2 * M ^ D) :=
            Nat.mul_le_mul_left 128 (Nat.mul_le_mul_left P2 (hpowM 4 (by dsimp only [D]; omega)))
    have h4 : ((modVerts x.graph x.modulator).length + 1) *
        ((encNat (modVerts x.graph x.modulator).length).length + 1) ^ 2 ≤ 8 * (P2 * M ^ D) := by
      have hnl : (encNat (modVerts x.graph x.modulator).length).length + 1 ≤ 2 * M :=
        (Nat.add_le_add_right (length_encNat_le_self _) 1).trans (by omega)
      calc _ ≤ (2 * M) * (2 * M) ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hnl 2)
        _ = 8 * M ^ 3 :=
            (fun m : ℕ => by ring : ∀ m : ℕ, (2 * m) * (2 * m) ^ 2 = 8 * m ^ 3) M
        _ ≤ 8 * (P2 * M ^ D) :=
            Nat.mul_le_mul_left 8 ((hpowM 3 (by dsimp only [D]; omega)).trans
              (Nat.le_mul_of_pos_left _ hP2))
    have hsum : ((modVerts x.graph x.modulator).length + 1) *
        (64 * P2 * M ^ 3 + 64 * P2 * M ^ 3 +
          ((encNat (modVerts x.graph x.modulator).length).length + 1) ^ 2) =
        ((modVerts x.graph x.modulator).length + 1) * (64 * P2 * M ^ 3) +
        ((modVerts x.graph x.modulator).length + 1) * (64 * P2 * M ^ 3) +
        ((modVerts x.graph x.modulator).length + 1) *
          ((encNat (modVerts x.graph x.modulator).length).length + 1) ^ 2 := by
      rw [Nat.mul_add, Nat.mul_add]
    have hM_b : M ≤ P2 * M ^ D :=
      (Nat.le_self_pow (by dsimp only [D]; omega) _).trans (Nat.le_mul_of_pos_left _ hP2)
    have hM_def : M = (encModulatorInstance x).length + 1 := rfl
    linarith only [h1, h2, h3, h4, hsum, hM_b, hM_def]

/-! ### 2. Type-Search Verifier (`modulatorCliqueCoverVerifier`) and Multi-Tape Complexity -/

/-- Configuration tuple for the `(t₀, t₁)` type-search loop:
`(((G, (S_list, Vbar)), ((q, n), (k, base))), allVals)`. -/
abbrev TypeLoopIn :=
  (((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × List ℕ)

/-- One step of the `(t₀, t₁)` type-search loop, testing type `(idx / base, idx % base)`. -/
@[expose] def typeLoopStep (st : TypeLoopIn × (ℕ × Bool)) : TypeLoopIn × (ℕ × Bool) :=
  let G := st.1.1.1.1
  let S := st.1.1.1.2.1
  let Vbar := st.1.1.1.2.2
  let q := st.1.1.2.1.1
  let n := st.1.1.2.1.2
  let k := st.1.1.2.2.1
  let base := st.1.1.2.2.2
  let allVals := st.1.2
  let idx := st.2.1
  let acc := st.2.2
  let t₀ := idx / base
  let t₁ := idx % base
  let elig := ((Vbar.length + t₁) % 2 == 0) && decide (t₀ + (Vbar.length + t₁) / 2 ≤ k)
  let acc' := if acc then true else if elig then evalModType G S Vbar q n t₀ t₁ allVals else false
  (st.1, (idx + 1, acc'))

/-- Seeded randomized verifier for `K3FreeModulatorCliqueCover`: returns `true` immediately when
`n ≤ x.colors`, and otherwise evaluates `evalModType` across all valid clique-cover types
`(t₀, t₁)` with `t₀ ≤ |S ∩ V|`, `t₁ ≤ |V \ S|`, `2 ∣ (|V \ S| + t₁)`, and
`t₀ + (|V \ S| + t₁) / 2 ≤ x.colors`. -/
@[expose] def modulatorCliqueCoverVerifier (inp : ModulatorInstance × List Bool) : Bool :=
  let x := inp.1
  let seed := inp.2
  let G := x.graph
  let n := G.distinctVertices.length
  if n ≤ x.colors then true
  else
    let S_list := modVerts G x.modulator
    let Vbar := remVerts G x.modulator
    let q := findPrime (6 * (n + 1))
    let w := bitWidth (6 * (n + 1))
    let allVals := bitsToNatsMod q w seed
    let steps := (S_list.length + 1) * (Vbar.length + 1)
    (typeLoopStep^[steps]
      ((((G, (S_list, Vbar)), ((q, n), (x.colors, Vbar.length + 1))), allVals), (0, false))).2.2

private lemma typeLoopStep_iterate_fst (cfg : TypeLoopIn) (m : ℕ) :
    (typeLoopStep^[m] (cfg, (0, false))).1 = cfg ∧
      (typeLoopStep^[m] (cfg, (0, false))).2.1 = m := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply', typeLoopStep, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private lemma typeLoopStep_iterate_eq_true_iff (cfg : TypeLoopIn) (m : ℕ) :
    (typeLoopStep^[m] (cfg, (0, false))).2.2 = true ↔
      ∃ idx < m,
        let t₀ := idx / cfg.1.2.2.2
        let t₁ := idx % cfg.1.2.2.2
        (cfg.1.1.2.2.length + t₁) % 2 = 0 ∧
        t₀ + (cfg.1.1.2.2.length + t₁) / 2 ≤ cfg.1.2.2.1 ∧
        evalModType cfg.1.1.1 cfg.1.1.2.1 cfg.1.1.2.2 cfg.1.2.1.1 cfg.1.2.1.2 t₀ t₁ cfg.2 =
          true := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hst := typeLoopStep_iterate_fst cfg m
    dsimp only [typeLoopStep]
    rw [hst.1, hst.2]
    cases hprev : (typeLoopStep^[m] (cfg, (0, false))).2.2
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h
        split_ifs at h with hel
        exact ⟨m, Nat.lt_succ_self m, hel.1, hel.2, h⟩
      · rintro ⟨idx, hidx, hpar, hle, hev⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · have ht := ih.mpr ⟨idx, hlt, hpar, hle, hev⟩
          rw [hprev] at ht; cases ht
        · rw [ite_eq_left ⟨hpar, hle⟩]; exact hev
    · simp only [↓reduceIte, true_iff]
      obtain ⟨idx, hlt, hpar, hle, hev⟩ := ih.mp hprev
      exact ⟨idx, Nat.lt_succ_of_lt hlt, hpar, hle, hev⟩

private lemma computableInO_typeLoopStep :
    ∃ d, ComputableInO typeLoopStep
      (encPair
        (encPair
          (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
          (encList encNat))
        (encPair encUnary encBool))
      (encPair
        (encPair
          (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
          (encList encNat))
        (encPair encUnary encBool))
      (fun st => (st.1.2.length + 2 ^ st.1.1.1.2.1.length + 1) *
        ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)) st.1.1).length +
          st.2.1 + (encNat st.1.2.length).length +
          listMax (fun n => (encNat n).length) st.1.2 + 1) ^ d)
      (fun st => (st.1.2.length + 2 ^ st.1.1.1.2.1.length + 1) *
        ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)) st.1.1).length +
          st.2.1 + (encNat st.1.2.length).length +
          listMax (fun n => (encNat n).length) st.1.2 + 1) ^ d) := by
  let encCfg := encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair (encPair encNat encUnary) (encPair encNat encUnary))
  let encTL := encPair encCfg (encList encNat)
  let encSt := encPair encTL (encPair encUnary encBool)
  let encSmall := encPair encCfg (encPair encUnary encBool)
  have hTL := ComputableInO.fst encTL (encPair encUnary encBool)
  have hall : ComputableInO (fun st : TypeLoopIn × (ℕ × Bool) => st.1.2) encSt (encList encNat)
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    mono_same ((ComputableInO.snd encCfg (encList encNat)).comp hTL) 4 fun st => by
      dsimp only [Function.comp_def, encSt, encTL]; rw [length_encPair]; omega
  have hsmall : ComputableInO (fun st : TypeLoopIn × (ℕ × Bool) => (st.1.1, st.2)) encSt encSmall
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    mono_same (((ComputableInO.fst encCfg (encList encNat)).comp hTL).prod
      (ComputableInO.snd encTL (encPair encUnary encBool))) 8 fun st => by
      dsimp only [Function.comp_def, encSt, encTL]; rw [length_encPair]; omega
  -- Polytime computations on `encSmall = (cfg, (idx, acc))`.
  have hidx_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) => s.2.1)
      encSmall encUnary := (fst _ _).comp (snd _ _)
  have hacc_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) => s.2.2)
      encSmall encBool := (snd _ _).comp (snd _ _)
  have hbase_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) => s.1.2.2.2)
      encSmall encUnary := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have ht0_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) =>
        s.2.1 / s.1.2.2.2) encSmall encUnary :=
    ComputableInPolyTime.unary_div' hidx_p hbase_p
  have ht1_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) =>
        s.2.1 % s.1.2.2.2) encSmall encUnary :=
    ComputableInPolyTime.unary_mod.comp (hidx_p.pair hbase_p)
  have hVlen_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) =>
        s.1.1.2.2.length) encSmall encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
  have hsum_p := ComputableInPolyTime.unary_add' hVlen_p ht1_p
  have hpar_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) =>
        (s.1.1.2.2.length + s.2.1 % s.1.2.2.2) % 2 == 0) encSmall encBool :=
    ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.unary_mod.comp (hsum_p.pair (const (encOut := encUnary) 2)))
      (const (encOut := encUnary) 0)
  have hcnt_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) =>
        s.2.1 / s.1.2.2.2 + (s.1.1.2.2.length + s.2.1 % s.1.2.2.2) / 2) encSmall encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ht0_p
        ((ComputableInPolyTime.unary_div_const 2).comp hsum_p))
  have hk_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) => s.1.2.2.1)
      encSmall encNat := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have hle_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) =>
        decide (s.2.1 / s.1.2.2.2 + (s.1.1.2.2.length + s.2.1 % s.1.2.2.2) / 2 ≤ s.1.2.2.1))
      encSmall encBool := by
    have hnot := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_lt' hk_p hcnt_p)
    convert hnot using 1
    funext s
    by_cases h : s.2.1 / s.1.2.2.2 + (s.1.1.2.2.length + s.2.1 % s.1.2.2.2) / 2 ≤ s.1.2.2.1
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]
  have helig_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) =>
        ((s.1.1.2.2.length + s.2.1 % s.1.2.2.2) % 2 == 0) &&
          decide (s.2.1 / s.1.2.2.2 + (s.1.1.2.2.length + s.2.1 % s.1.2.2.2) / 2 ≤ s.1.2.2.1))
      encSmall encBool :=
    ComputableInPolyTime.bool_and.comp (hpar_p.pair hle_p)
  have hinc_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) => s.2.1 + 1)
      encSmall encUnary :=
    ComputableInPolyTime.unary_add' hidx_p (const (encOut := encUnary) 1)
  have hevCfg_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) =>
        (s.1.1, (s.1.2.1, (s.2.1 / s.1.2.2.2, s.2.1 % s.1.2.2.2))))
      encSmall
      (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
        (encPair (encPair encNat encUnary) (encPair encUnary encUnary))) := by
    have h1 : ComputableInPolyTime
        (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) => s.1.1)
        encSmall (encPair encGraph (encPair (encList encNat) (encList encNat))) :=
      (fst _ _).comp (fst _ _)
    have h2 : ComputableInPolyTime
        (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) => s.1.2.1)
        encSmall (encPair encNat encUnary) :=
      (fst _ _).comp ((snd _ _).comp (fst _ _))
    have ht : ComputableInPolyTime
        (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) =>
          (s.2.1 / s.1.2.2.2, s.2.1 % s.1.2.2.2))
        encSmall (encPair encUnary encUnary) := ht0_p.pair ht1_p
    have hr : ComputableInPolyTime
        (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × Bool) =>
          (s.1.2.1, (s.2.1 / s.1.2.2.2, s.2.1 % s.1.2.2.2)))
        encSmall (encPair (encPair encNat encUnary) (encPair encUnary encUnary)) := h2.pair ht
    exact h1.pair hr
  obtain ⟨da, _, hda⟩ := hacc_p.exists_degree
  obtain ⟨de, _, hde⟩ := helig_p.exists_degree
  obtain ⟨di, _, hdi⟩ := hinc_p.exists_degree
  obtain ⟨dc, _, hdc⟩ := hevCfg_p.exists_degree
  obtain ⟨dev, hev⟩ := computableInO_evalModType
  have hev_o := hev.comp ((hdc.inO.comp hsmall).prod hall)
  have hacc' := (hda.inO.comp hsmall).ite (ComputableInO.const (encIn := encSt) true)
    ((hde.inO.comp hsmall).ite hev_o (ComputableInO.const (encIn := encSt) false))
  have hfull := hTL.prod ((hdi.inO.comp hsmall).prod hacc')
  let D := da + de + di + dc + dev + 4
  have hD_pos : D ≠ 0 := Nat.succ_ne_zero _
  refine ⟨D, (mono_same hfull (128 * 16 ^ D + 128) fun st => ?_).of_enc_eq fun st =>
    congrArg encSt (by simp [typeLoopStep])⟩
  dsimp only [Function.comp_def, encSt, encTL, encCfg, encSmall]
  set M := (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair (encPair encNat encUnary) (encPair encNat encUnary)) st.1.1).length +
    st.2.1 + (encNat st.1.2.length).length +
    listMax (fun n => (encNat n).length) st.1.2 + 1
  set L := st.1.2.length + 2 ^ st.1.1.1.2.1.length + 1
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have h2p0 : 0 < 2 ^ st.1.1.1.2.1.length := Nat.pow_pos (by decide)
  have h16D : 1 ≤ 16 ^ D := Nat.one_le_pow D 16 (by decide)
  have h1MD : 1 ≤ L * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
  have h16_big : L * M ^ D ≤ 16 ^ D * (L * M ^ D) := Nat.le_mul_of_pos_left _ h16D
  have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
  have hpow16 : ∀ (X e : ℕ), X ≤ 16 * M → e ≤ D → X ^ e ≤ 16 ^ D * M ^ D := fun X e hX he =>
    calc X ^ e ≤ (16 * M) ^ e := Nat.pow_le_pow_left hX e
      _ = 16 ^ e * M ^ e := Nat.mul_pow 16 M e
      _ ≤ 16 ^ D * M ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (hpowM e he)
  have hsmall_le : (encPair (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
      (encPair encUnary encBool) (st.1.1, st.2)).length + 1 ≤ 8 * M := by
    rw [length_encPair (st.1.1, st.2)]; dsimp only
    rw [length_encPair st.2, encUnary_apply, List.length_replicate, encBool_apply,
      List.length_singleton]
    dsimp only [M]; omega
  have hsm_pow : ∀ e ≤ D, ((encPair (encPair (encPair encGraph
      (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
      (encPair encUnary encBool) (st.1.1, st.2)).length + 1) ^ e ≤ 16 ^ D * (L * M ^ D) :=
    fun e he => (hpow16 _ e (by omega) he).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL1))
  have hst_big : (encPair (encPair (encPair (encPair encGraph
      (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
      (encList encNat)) (encPair encUnary encBool) st).length ≤ 16 * (L * M ^ D) := by
    have hl : (encList encNat st.1.2).length ≤ 2 * (L * M) :=
      (length_encList_le_listMax encNat st.1.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
          (show st.1.2.length + 1 ≤ L by dsimp only [L]; omega)
          (show listMax (fun n => (encNat n).length) st.1.2 + 1 ≤ M by dsimp only [M]; omega)))
    have hM_b : M ≤ L * M ^ D := (Nat.le_self_pow hD_pos _).trans (Nat.le_mul_of_pos_left _ hL1)
    have hLM_b : L * M ≤ L * M ^ D := Nat.mul_le_mul_left L (Nat.le_self_pow hD_pos _)
    rw [length_encPair st, length_encPair st.1, length_encPair st.2, encUnary_apply,
      List.length_replicate, encBool_apply, List.length_singleton]
    have hM_def : M = (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat encUnary) (encPair encNat encUnary)) st.1.1).length +
      st.2.1 + (encNat st.1.2.length).length +
      listMax (fun n => (encNat n).length) st.1.2 + 1 := rfl
    linarith only [hl, hM_b, hLM_b, h1MD, hM_def]
  have hev_big : L * ((encGraph st.1.1.1.1).length + (encList encNat st.1.1.1.2.1).length +
      (encList encNat st.1.1.1.2.2).length + (encNat st.1.1.2.1.1).length + st.1.1.2.1.2 +
      st.2.1 / st.1.1.2.2.2 + st.2.1 % st.1.1.2.2.2 + (encNat st.1.2.length).length +
      listMax (fun n => (encNat n).length) st.1.2 + 1) ^ dev ≤ 16 ^ D * (L * M ^ D) := by
    have hcfg_parts : (encGraph st.1.1.1.1).length + (encList encNat st.1.1.1.2.1).length +
        (encList encNat st.1.1.1.2.2).length + (encNat st.1.1.2.1.1).length + st.1.1.2.1.2 ≤
        (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
          (encPair (encPair encNat encUnary) (encPair encNat encUnary)) st.1.1).length := by
      rw [length_encPair, length_encPair, length_encPair, length_encPair, length_encPair,
        encUnary_apply, List.length_replicate]
      omega
    have hdiv : st.2.1 / st.1.1.2.2.2 ≤ st.2.1 := Nat.div_le_self _ _
    have hmod : st.2.1 % st.1.1.2.2.2 ≤ st.2.1 := Nat.mod_le _ _
    have hp := hpow16 ((encGraph st.1.1.1.1).length + (encList encNat st.1.1.1.2.1).length +
      (encList encNat st.1.1.1.2.2).length + (encNat st.1.1.2.1.1).length + st.1.1.2.1.2 +
      st.2.1 / st.1.1.2.2.2 + st.2.1 % st.1.1.2.2.2 + (encNat st.1.2.length).length +
      listMax (fun n => (encNat n).length) st.1.2 + 1) dev
      (by dsimp only [M]; omega) (by dsimp only [D]; omega)
    calc _ ≤ L * (16 ^ D * M ^ D) := Nat.mul_le_mul_left L hp
      _ = 16 ^ D * (L * M ^ D) := Nat.mul_left_comm L (16 ^ D) (M ^ D)
  have hrhs : (128 * 16 ^ D + 128) * (L * M ^ D + 1) =
      128 * (16 ^ D * (L * M ^ D)) + 128 * 16 ^ D + 128 * (L * M ^ D) + 128 :=
    (fun a b c d : ℕ => by ring : ∀ a b c d : ℕ, (a * b + c) * (d + 1) =
      a * (b * d) + a * b + c * d + c) 128 (16 ^ D) 128 (L * M ^ D)
  rw [hrhs]
  have h1 := hsm_pow da (by dsimp only [D]; omega)
  have h2 := hsm_pow de (by dsimp only [D]; omega)
  have h3 := hsm_pow di (by dsimp only [D]; omega)
  have h4 := hsm_pow dc (by dsimp only [D]; omega)
  by_cases ha : st.2.2 = true
  · rw [ite_eq_left ha]
    linarith only [h16D, h1MD, h16_big, hst_big, h1, h3]
  · rw [ite_eq_right ha]
    by_cases hel : (((st.1.1.1.2.2.length + st.2.1 % st.1.1.2.2.2) % 2 == 0) &&
        decide (st.2.1 / st.1.1.2.2.2 + (st.1.1.1.2.2.length + st.2.1 % st.1.1.2.2.2) / 2 ≤
          st.1.1.2.2.1)) = true
    · rw [ite_eq_left hel]
      linarith only [h16D, h1MD, h16_big, hst_big, hev_big, h1, h2, h3, h4]
    · rw [ite_eq_right hel]
      linarith only [h16D, h1MD, h16_big, hst_big, h1, h2, h3]

private lemma computableInO_modulatorCliqueCoverVerifier :
    ∃ d, ComputableInO modulatorCliqueCoverVerifier
      (encPair encModulatorInstance encBits) encBool
      (fun inp => (inp.2.length + 2 ^ (modVerts inp.1.graph inp.1.modulator).length + 1) *
        ((encModulatorInstance inp.1).length + (encNat inp.2.length).length + 1) ^ d)
      (fun inp => (inp.2.length + 2 ^ (modVerts inp.1.graph inp.1.modulator).length + 1) *
        ((encModulatorInstance inp.1).length + (encNat inp.2.length).length + 1) ^ d) := by
  let encIn := encPair encModulatorInstance encBits
  let encCfg := encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair (encPair encNat encUnary) (encPair encNat encUnary))
  let encTL := encPair encCfg (encList encNat)
  let encSt := encPair encTL (encPair encUnary encBool)
  have htriv_p : ComputableInPolyTime
      (fun x : ModulatorInstance => decide (x.graph.distinctVertices.length ≤ x.colors))
      encModulatorInstance encBool := by
    have hnot := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_lt'
        (encModulatorInstance_colors_polyTime ComputableInPolyTime.id')
        (ComputableInPolyTime.unary_to_binary.comp polyTime_modInstance_n))
    convert hnot using 1
    funext x
    by_cases h : x.graph.distinctVertices.length ≤ x.colors
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]
  have hq_p : ComputableInPolyTime
      (fun x : ModulatorInstance => findPrime (6 * (x.graph.distinctVertices.length + 1)))
      encModulatorInstance encNat := polyTime_findPrime.comp polyTime_modInstance_sixN1
  have hw_p : ComputableInPolyTime
      (fun x : ModulatorInstance => bitWidth (6 * (x.graph.distinctVertices.length + 1)))
      encModulatorInstance encUnary := polyTime_bitWidth.comp polyTime_modInstance_sixN1
  have hsteps_p : ComputableInPolyTime
      (fun x : ModulatorInstance =>
        ((modVerts x.graph x.modulator).length + 1) * ((remVerts x.graph x.modulator).length + 1))
      encModulatorInstance encNat := by
    have h1 := ComputableInPolyTime.unary_add' polyTime_modInstance_p (const (encOut := encUnary) 1)
    have h2 := ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list encNat).comp polyTime_modInstance_Vbar)
      (const (encOut := encUnary) 1)
    exact ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_mul' h1 h2)
  have hcfg_p : ComputableInPolyTime
      (fun x : ModulatorInstance =>
        ((x.graph, (modVerts x.graph x.modulator, remVerts x.graph x.modulator)),
          ((findPrime (6 * (x.graph.distinctVertices.length + 1)),
            x.graph.distinctVertices.length),
            (x.colors, (remVerts x.graph x.modulator).length + 1))))
      encModulatorInstance encCfg := by
    have hbase := ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list encNat).comp polyTime_modInstance_Vbar)
      (const (encOut := encUnary) 1)
    dsimp only [encCfg]
    have hG := encModulatorInstance_graph_polyTime ComputableInPolyTime.id'
    have hC := encModulatorInstance_colors_polyTime ComputableInPolyTime.id'
    have hSV : ComputableInPolyTime
        (fun x : ModulatorInstance =>
          (modVerts x.graph x.modulator, remVerts x.graph x.modulator))
        encModulatorInstance (encPair (encList encNat) (encList encNat)) :=
      polyTime_modInstance_S.pair polyTime_modInstance_Vbar
    have h1 : ComputableInPolyTime
        (fun x : ModulatorInstance =>
          (x.graph, (modVerts x.graph x.modulator, remVerts x.graph x.modulator)))
        encModulatorInstance (encPair encGraph (encPair (encList encNat) (encList encNat))) :=
      hG.pair hSV
    have h2 : ComputableInPolyTime
        (fun x : ModulatorInstance =>
          (findPrime (6 * (x.graph.distinctVertices.length + 1)),
            x.graph.distinctVertices.length))
        encModulatorInstance (encPair encNat encUnary) := hq_p.pair polyTime_modInstance_n
    have h3 : ComputableInPolyTime
        (fun x : ModulatorInstance => (x.colors, (remVerts x.graph x.modulator).length + 1))
        encModulatorInstance (encPair encNat encUnary) := hC.pair hbase
    have h23 : ComputableInPolyTime
        (fun x : ModulatorInstance =>
          ((findPrime (6 * (x.graph.distinctVertices.length + 1)),
            x.graph.distinctVertices.length),
            (x.colors, (remVerts x.graph x.modulator).length + 1)))
        encModulatorInstance (encPair (encPair encNat encUnary) (encPair encNat encUnary)) :=
      h2.pair h3
    exact h1.pair h23
  have hqw_p : ComputableInPolyTime
      (fun x : ModulatorInstance =>
        (findPrime (6 * (x.graph.distinctVertices.length + 1)),
          bitWidth (6 * (x.graph.distinctVertices.length + 1))))
      encModulatorInstance (encPair encNat encUnary) := hq_p.pair hw_p
  obtain ⟨dtr, _, hdtr⟩ := htriv_p.exists_degree
  obtain ⟨dqw, _, hdqw⟩ := hqw_p.exists_degree
  obtain ⟨dst, _, hdst⟩ := hsteps_p.exists_degree
  obtain ⟨dcf, _, hdcf⟩ := hcfg_p.exists_degree
  obtain ⟨dbn, hbn⟩ := computableInO_bitsToNatsMod
  obtain ⟨ds, hstep⟩ := computableInO_typeLoopStep
  have hx := ComputableInO.fst encModulatorInstance encBits
  have hseed := ComputableInO.snd encModulatorInstance encBits
  have hall := hbn.comp ((hdqw.inO.comp hx).prod hseed)
  have hinit := ((hdcf.inO.comp hx).prod hall).prod
    (ComputableInO.const (encIn := encIn) (encMid := encPair encUnary encBool) (0, false))
  obtain ⟨cCfg, dCfg, hCfg_len⟩ : ∃ c d, ∀ x : ModulatorInstance,
      (encCfg ((x.graph, (modVerts x.graph x.modulator, remVerts x.graph x.modulator)),
        ((findPrime (6 * (x.graph.distinctVertices.length + 1)),
          x.graph.distinctVertices.length),
          (x.colors, (remVerts x.graph x.modulator).length + 1)))).length ≤
        c * ((encModulatorInstance x).length + 1) ^ d := by
    obtain ⟨c, h⟩ := hdcf.inO.length_le_time
    refine ⟨2 * c + 1, dcf, fun x => ?_⟩
    have h1 := h x
    have h2 : 1 ≤ ((encModulatorInstance x).length + 1) ^ dcf :=
      Nat.one_le_pow dcf _ (Nat.succ_pos _)
    nlinarith
  let Mf : ModulatorInstance × List Bool → ℕ := fun inp =>
    (encModulatorInstance inp.1).length + (encNat inp.2.length).length + 1
  let Lf : ModulatorInstance × List Bool → ℕ := fun inp =>
    inp.2.length + 2 ^ (modVerts inp.1.graph inp.1.modulator).length + 1
  let R : ModulatorInstance × List Bool → ℕ := fun inp =>
    Lf inp * ((4 * cCfg + 128) * (Mf inp) ^ (dCfg + 2)) ^ ds
  let B : ModulatorInstance × List Bool → ℕ := fun inp =>
    (4 * cCfg + 128) * (Mf inp) ^ (dCfg + 2) * Lf inp
  have hn_le_M : ∀ inp : ModulatorInstance × List Bool,
      inp.1.graph.distinctVertices.length ≤ Mf inp := fun inp => by
    have h1 : inp.1.graph.distinctVertices.length ≤ inp.1.graph.vertices.length :=
      length_distinctVertices_le inp.1.graph
    have h2 : inp.1.graph.vertices.length ≤ (encList encNat inp.1.graph.vertices).length :=
      length_le_length_encList encNat inp.1.graph.vertices
    have h3 : (encList encNat inp.1.graph.vertices).length ≤ (encGraph inp.1.graph).length := by
      rw [encGraph_apply, length_encPair]; dsimp only; omega
    have h4 : (encGraph inp.1.graph).length ≤ (encModulatorInstance inp.1).length := by
      change (encGraph inp.1.graph).length ≤
        (encPair encGraph (encPair encNat (encList encNat))
          (inp.1.graph, (inp.1.colors, inp.1.modulator))).length
      rw [length_encPair]; dsimp only; omega
    dsimp only [Mf]; omega
  have hq_len : ∀ inp : ModulatorInstance × List Bool,
      (encNat (findPrime (6 * (inp.1.graph.distinctVertices.length + 1)))).length ≤
        24 * Mf inp := fun inp => by
    have hpr := findPrime_spec (m := 6 * (inp.1.graph.distinctVertices.length + 1)) (by omega)
    have hn := hn_le_M inp
    have hle := hpr.2.2
    exact (length_encNat_le_self _).trans (by dsimp only [Mf] at hn ⊢; omega)
  have hbd_step : ∀ (inp : ModulatorInstance × List Bool) (k : ℕ),
      k ≤ ((modVerts inp.1.graph inp.1.modulator).length + 1) *
            ((remVerts inp.1.graph inp.1.modulator).length + 1) →
      let cfg : TypeLoopIn :=
        (((inp.1.graph, (modVerts inp.1.graph inp.1.modulator,
            remVerts inp.1.graph inp.1.modulator)),
          ((findPrime (6 * (inp.1.graph.distinctVertices.length + 1)),
            inp.1.graph.distinctVertices.length),
            (inp.1.colors, (remVerts inp.1.graph inp.1.modulator).length + 1))),
          bitsToNatsMod (findPrime (6 * (inp.1.graph.distinctVertices.length + 1)))
            (bitWidth (6 * (inp.1.graph.distinctVertices.length + 1))) inp.2)
      let st := typeLoopStep^[k] (cfg, (0, false))
      (st.1.2.length + 2 ^ st.1.1.1.2.1.length + 1) *
        ((encCfg st.1.1).length + st.2.1 + (encNat st.1.2.length).length +
          listMax (fun n => (encNat n).length) st.1.2 + 1) ^ ds ≤ R inp ∧
        (encSt st).length ≤ B inp := fun inp k hk => by
    intro cfg st
    have hst := typeLoopStep_iterate_fst cfg k
    have hM1 : 1 ≤ Mf inp := Nat.succ_pos _
    have hL1 : 1 ≤ Lf inp := Nat.succ_pos _
    have hn := hn_le_M inp
    have hpr := findPrime_spec (m := 6 * (inp.1.graph.distinctVertices.length + 1)) (by omega)
    have hall_len : cfg.2.length ≤ inp.2.length := length_bitsToNatsMod_le _ _ _
    have hall_max : listMax (fun n => (encNat n).length) cfg.2 ≤ 24 * Mf inp :=
      (listMax_le fun y hy => length_encNat_mono (mem_bitsToNatsMod_lt hpr.1.pos _ _ y hy).le).trans
        (hq_len inp)
    have hcfg_b : (encCfg cfg.1).length ≤ cCfg * (Mf inp) ^ dCfg :=
      (hCfg_len inp.1).trans
        (Nat.mul_le_mul_left cCfg (Nat.pow_le_pow_left (by dsimp only [Mf]; omega) dCfg))
    have hk_le : k ≤ 4 * (Mf inp) ^ 2 := by
      have hsum := length_modVerts_add_remVerts inp.1.graph inp.1.modulator
      have h1 : (modVerts inp.1.graph inp.1.modulator).length + 1 ≤ 2 * Mf inp := by
        dsimp only [Mf] at hn ⊢; omega
      have h2 : (remVerts inp.1.graph inp.1.modulator).length + 1 ≤ 2 * Mf inp := by
        dsimp only [Mf] at hn ⊢; omega
      calc k ≤ _ := hk
        _ ≤ (2 * Mf inp) * (2 * Mf inp) := Nat.mul_le_mul h1 h2
        _ = 4 * (Mf inp) ^ 2 := by ring
    have hpow_d : (Mf inp) ^ dCfg ≤ (Mf inp) ^ (dCfg + 2) :=
      Nat.pow_le_pow_right hM1 (by omega)
    have hpow_2 : (Mf inp) ^ 2 ≤ (Mf inp) ^ (dCfg + 2) :=
      Nat.pow_le_pow_right hM1 (by omega)
    have hpow_1 : Mf inp ≤ (Mf inp) ^ (dCfg + 2) := Nat.le_self_pow (by omega) _
    have h1_pow : 1 ≤ (Mf inp) ^ (dCfg + 2) := Nat.one_le_pow _ _ hM1
    have hbits_all : (encNat cfg.2.length).length ≤ Mf inp :=
      (length_encNat_mono hall_len).trans (by dsimp only [Mf]; omega)
    have hbase : (encCfg st.1.1).length + st.2.1 + (encNat st.1.2.length).length +
        listMax (fun n => (encNat n).length) st.1.2 + 1 ≤
        (4 * cCfg + 128) * (Mf inp) ^ (dCfg + 2) := by
      rw [hst.1, hst.2]
      have hc : cCfg * (Mf inp) ^ dCfg ≤ cCfg * (Mf inp) ^ (dCfg + 2) :=
        Nat.mul_le_mul_left cCfg hpow_d
      have hmul : (4 * cCfg + 128) * (Mf inp) ^ (dCfg + 2) =
          4 * (cCfg * (Mf inp) ^ (dCfg + 2)) + 128 * (Mf inp) ^ (dCfg + 2) :=
        (fun a b : ℕ => by ring : ∀ a b : ℕ, (4 * a + 128) * b = 4 * (a * b) + 128 * b)
          cCfg ((Mf inp) ^ (dCfg + 2))
      rw [hmul]; linarith only [hcfg_b, hc, hk_le, hbits_all, hall_max, hpow_2, hpow_1, h1_pow]
    have h2p0 : 0 < 2 ^ (modVerts inp.1.graph inp.1.modulator).length := Nat.pow_pos (by decide)
    refine ⟨?_, ?_⟩
    · have hl : st.1.2.length + 2 ^ st.1.1.1.2.1.length + 1 ≤ Lf inp := by
        rw [hst.1]; exact Nat.add_le_add_right (Nat.add_le_add_right hall_len _) 1
      exact Nat.mul_le_mul hl (Nat.pow_le_pow_left hbase ds)
    · dsimp only [encSt, encTL, B]
      rw [length_encPair st, length_encPair st.1, length_encPair st.2, hst.1, hst.2,
        encUnary_apply, List.length_replicate, encBool_apply, List.length_singleton]
      have hall_enc : (encList encNat cfg.2).length ≤ 50 * (Mf inp * Lf inp) := by
        have h1 : cfg.2.length + 1 ≤ Lf inp := by
          exact (Nat.add_le_add_right hall_len 1).trans (by dsimp only [Lf]; omega)
        have h2 : listMax (fun n => (encNat n).length) cfg.2 + 1 ≤ 25 * Mf inp := by omega
        calc (encList encNat cfg.2).length
            ≤ 2 * ((cfg.2.length + 1) * (listMax (fun n => (encNat n).length) cfg.2 + 1)) :=
              length_encList_le_listMax encNat cfg.2
          _ ≤ 2 * (Lf inp * (25 * Mf inp)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
          _ = 50 * (Mf inp * Lf inp) :=
              (fun m l : ℕ => by ring : ∀ m l : ℕ, 2 * (l * (25 * m)) = 50 * (m * l))
                (Mf inp) (Lf inp)
      have hM_big : Mf inp * Lf inp ≤ (Mf inp) ^ (dCfg + 2) * Lf inp :=
        Nat.mul_le_mul_right _ hpow_1
      have h2_big : (Mf inp) ^ 2 ≤ (Mf inp) ^ (dCfg + 2) * Lf inp :=
        hpow_2.trans (Nat.le_mul_of_pos_right _ hL1)
      have hc_big : cCfg * (Mf inp) ^ dCfg ≤ cCfg * ((Mf inp) ^ (dCfg + 2) * Lf inp) :=
        (Nat.mul_le_mul_left cCfg hpow_d).trans
          (Nat.mul_le_mul_left cCfg (Nat.le_mul_of_pos_right _ hL1))
      have h1_big : 1 ≤ (Mf inp) ^ (dCfg + 2) * Lf inp := Nat.mul_pos h1_pow hL1
      have hdist : (4 * cCfg + 128) * (Mf inp) ^ (dCfg + 2) * Lf inp =
          4 * (cCfg * ((Mf inp) ^ (dCfg + 2) * Lf inp)) + 128 * ((Mf inp) ^ (dCfg + 2) * Lf inp) :=
        (fun a b c : ℕ => by ring : ∀ a b c : ℕ,
          (4 * a + 128) * b * c = 4 * (a * (b * c)) + 128 * (b * c))
          cCfg ((Mf inp) ^ (dCfg + 2)) (Lf inp)
      rw [hdist]
      linarith only [hcfg_b, hc_big, hall_enc, hM_big, hk_le, h2_big, h1_big]
  have hiter := ComputableInO.iterate (γ := ModulatorInstance × List Bool)
    (β := TypeLoopIn × (ℕ × Bool))
    (n := fun inp => ((modVerts inp.1.graph inp.1.modulator).length + 1) *
      ((remVerts inp.1.graph inp.1.modulator).length + 1))
    (init := fun inp =>
      ((((inp.1.graph, (modVerts inp.1.graph inp.1.modulator,
          remVerts inp.1.graph inp.1.modulator)),
        ((findPrime (6 * (inp.1.graph.distinctVertices.length + 1)),
          inp.1.graph.distinctVertices.length),
          (inp.1.colors, (remVerts inp.1.graph inp.1.modulator).length + 1))),
        bitsToNatsMod (findPrime (6 * (inp.1.graph.distinctVertices.length + 1)))
          (bitWidth (6 * (inp.1.graph.distinctVertices.length + 1))) inp.2), (0, false)))
    (step := typeLoopStep) (R := R) (Q := R) (B := B)
    (hdst.inO.comp hx) hinit hstep
    (fun inp k hk => (hbd_step inp k hk).1) (fun inp k hk => (hbd_step inp k hk).1)
    (fun inp k hk => (hbd_step inp k hk).2)
  have hproj := (ComputableInO.snd encUnary encBool).comp
    ((ComputableInO.snd encTL (encPair encUnary encBool)).comp hiter)
  have hfull := (hdtr.inO.comp hx).ite
    (ComputableInO.const (encIn := encIn) (encMid := encBool) true) hproj
  let D := dtr + dqw + dst + dcf + dbn + (dCfg + 2) * ds + dCfg + 10
  have hD_pos : D ≠ 0 := Nat.succ_ne_zero _
  let Kbig := (4 * cCfg + 128) ^ (ds + 1) * 48 ^ dbn + 1
  refine ⟨D, (mono_of_space_le hfull (fun inp => ?_) (1024 * Kbig + 1024) fun inp => ?_).of_enc_eq
    fun inp => congrArg encBool (by
      simp only [modulatorCliqueCoverVerifier, Function.comp_def, decide_eq_true_eq])⟩
  · dsimp only [Function.comp_def]
    have hite_le : ∀ {P : Prop} [Decidable P] {a b c : ℕ}, b ≤ c →
        (if P then a else b) ≤ (if P then a else c) := fun h => by
      split_ifs
      · exact le_rfl
      · exact h
    refine Nat.add_le_add_left (hite_le ?_) _
    set m := ((modVerts inp.1.graph inp.1.modulator).length + 1) *
      ((remVerts inp.1.graph inp.1.modulator).length + 1)
    have h1 : R inp + B inp + ((encNat m).length + 1) ^ 2 ≤
        (m + 1) * (R inp + B inp + ((encNat m).length + 1) ^ 2) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
    have h2 : (encNat m).length ≤ ((encNat m).length + 1) ^ 2 :=
      (Nat.le_add_right _ 1).trans (Nat.le_self_pow (by decide) _)
    linarith only [h1, h2]
  · dsimp only [Function.comp_def, encIn, R, B, Mf, Lf]
    set M := (encModulatorInstance inp.1).length + (encNat inp.2.length).length + 1
    set L := inp.2.length + 2 ^ (modVerts inp.1.graph inp.1.modulator).length + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have h2p0 : 0 < 2 ^ (modVerts inp.1.graph inp.1.modulator).length := Nat.pow_pos (by decide)
    have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
    have h1MD : 1 ≤ L * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
    have h1K : 1 ≤ Kbig := Nat.succ_pos _
    have hbase_K : L * M ^ D ≤ Kbig * (L * M ^ D) := Nat.le_mul_of_pos_left _ h1K
    have hin_big : (encPair encModulatorInstance encBits inp).length ≤ 4 * (L * M ^ D) := by
      rw [length_encPair, encBits_apply]
      have hM_b : M ≤ L * M ^ D := (Nat.le_self_pow hD_pos _).trans (Nat.le_mul_of_pos_left _ hL1)
      have hL_b : L ≤ L * M ^ D := Nat.le_mul_of_pos_right L (Nat.one_le_pow D _ hM1)
      dsimp only [M, L] at hM_b hL_b ⊢; omega
    have hx_K : ∀ e ≤ D, ((encModulatorInstance inp.1).length + 1) ^ e ≤ Kbig * (L * M ^ D) :=
      fun e he => (((Nat.pow_le_pow_left (by dsimp only [M]; omega) e).trans
        (hpowM e he)).trans (Nat.le_mul_of_pos_left _ hL1)).trans hbase_K
    have hbn_K : (inp.2.length + 1) *
        ((encNat (findPrime (6 * (inp.1.graph.distinctVertices.length + 1)))).length +
          bitWidth (6 * (inp.1.graph.distinctVertices.length + 1)) + 1) ^ dbn ≤
        Kbig * (L * M ^ D) := by
      have hql := hq_len inp
      have hwl : bitWidth (6 * (inp.1.graph.distinctVertices.length + 1)) ≤ 12 * M :=
        (bitWidth_spec _).2.trans (by have := hn_le_M inp; dsimp only [Mf, M] at this ⊢; omega)
      have hb : (encNat (findPrime (6 * (inp.1.graph.distinctVertices.length + 1)))).length +
          bitWidth (6 * (inp.1.graph.distinctVertices.length + 1)) + 1 ≤ 48 * M := by
        dsimp only [Mf, M] at hql hwl ⊢; omega
      have h48K : 48 ^ dbn ≤ Kbig :=
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))).trans (Nat.le_add_right _ 1)
      calc _ ≤ L * (48 * M) ^ dbn :=
              Nat.mul_le_mul (show inp.2.length + 1 ≤ L by dsimp only [L]; omega)
                (Nat.pow_le_pow_left hb dbn)
        _ = 48 ^ dbn * (L * M ^ dbn) := by
              rw [Nat.mul_pow]; exact Nat.mul_left_comm L (48 ^ dbn) (M ^ dbn)
        _ ≤ Kbig * (L * M ^ D) :=
              Nat.mul_le_mul h48K (Nat.mul_le_mul_left L (hpowM dbn (by dsimp only [D]; omega)))
    set nSt := ((modVerts inp.1.graph inp.1.modulator).length + 1) *
      ((remVerts inp.1.graph inp.1.modulator).length + 1)
    have hnSt : nSt ≤ 4 * M ^ 2 := by
      have hsum := length_modVerts_add_remVerts inp.1.graph inp.1.modulator
      have hn := hn_le_M inp; dsimp only [Mf] at hn
      calc nSt ≤ (2 * M) * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * M ^ 2 := (fun m : ℕ => by ring : ∀ m : ℕ, (2 * m) * (2 * m) = 4 * m ^ 2) M
    have hnSt1 : nSt + 1 ≤ 5 * M ^ 2 := by have : 1 ≤ M ^ 2 := Nat.one_le_pow 2 _ hM1; omega
    have hR_prod : (nSt + 1) * (L * ((4 * cCfg + 128) * M ^ (dCfg + 2)) ^ ds) ≤
        5 * (Kbig * (L * M ^ D)) := by
      have hcK : (4 * cCfg + 128) ^ ds ≤ Kbig := by
        have h1 : (4 * cCfg + 128) ^ ds ≤ (4 * cCfg + 128) ^ (ds + 1) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_succ ds)
        exact (h1.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))).trans
          (Nat.le_add_right _ 1)
      calc _ ≤ (5 * M ^ 2) * (L * ((4 * cCfg + 128) ^ ds * M ^ ((dCfg + 2) * ds))) := by
              rw [Nat.mul_pow, ← pow_mul]; exact Nat.mul_le_mul_right _ hnSt1
        _ = 5 * ((4 * cCfg + 128) ^ ds * (L * M ^ (2 + (dCfg + 2) * ds))) := by
              rw [pow_add]
              exact (fun m l k p : ℕ => by ring : ∀ m l k p : ℕ,
                (5 * m) * (l * (k * p)) = 5 * (k * (l * (m * p))))
                (M ^ 2) L ((4 * cCfg + 128) ^ ds) (M ^ ((dCfg + 2) * ds))
        _ ≤ 5 * (Kbig * (L * M ^ D)) :=
              Nat.mul_le_mul_left 5 (Nat.mul_le_mul hcK
                (Nat.mul_le_mul_left L (hpowM (2 + (dCfg + 2) * ds) (by dsimp only [D]; omega))))
    have hB_prod : (nSt + 1) * ((4 * cCfg + 128) * M ^ (dCfg + 2) * L) ≤
        5 * (Kbig * (L * M ^ D)) := by
      have hcK : 4 * cCfg + 128 ≤ Kbig := by
        have h1 : 4 * cCfg + 128 ≤ (4 * cCfg + 128) ^ (ds + 1) :=
          Nat.le_self_pow (Nat.succ_ne_zero _) _
        exact (h1.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))).trans
          (Nat.le_add_right _ 1)
      calc _ ≤ (5 * M ^ 2) * ((4 * cCfg + 128) * M ^ (dCfg + 2) * L) :=
              Nat.mul_le_mul_right _ hnSt1
        _ = 5 * ((4 * cCfg + 128) * (L * M ^ (dCfg + 4))) := by
              have : M ^ 2 * M ^ (dCfg + 2) = M ^ (dCfg + 4) := by
                rw [← pow_add]; congr 1; omega
              calc _ = 5 * ((4 * cCfg + 128) * (L * (M ^ 2 * M ^ (dCfg + 2)))) :=
                    (fun a b c d : ℕ => by ring : ∀ a b c d : ℕ,
                      (5 * a) * (b * c * d) = 5 * (b * (d * (a * c))))
                      (M ^ 2) (4 * cCfg + 128) (M ^ (dCfg + 2)) L
                _ = _ := by rw [this]
        _ ≤ 5 * (Kbig * (L * M ^ D)) :=
              Nat.mul_le_mul_left 5 (Nat.mul_le_mul hcK
                (Nat.mul_le_mul_left L (hpowM (dCfg + 4) (by dsimp only [D]; omega))))
    have hsq_prod : (nSt + 1) * ((encNat nSt).length + 1) ^ 2 ≤ 125 * (Kbig * (L * M ^ D)) := by
      have hnat : (encNat nSt).length + 1 ≤ 5 * M ^ 2 :=
        (Nat.add_le_add_right (length_encNat_le_self nSt) 1).trans hnSt1
      calc _ ≤ (5 * M ^ 2) * (5 * M ^ 2) ^ 2 := Nat.mul_le_mul hnSt1 (Nat.pow_le_pow_left hnat 2)
        _ = 125 * M ^ 6 :=
            (fun m : ℕ => by ring : ∀ m : ℕ, (5 * m ^ 2) * (5 * m ^ 2) ^ 2 = 125 * m ^ 6) M
        _ ≤ 125 * (L * M ^ D) :=
            Nat.mul_le_mul_left 125 ((hpowM 6 (by dsimp only [D]; omega)).trans
              (Nat.le_mul_of_pos_left _ hL1))
        _ ≤ 125 * (Kbig * (L * M ^ D)) := Nat.mul_le_mul_left 125 hbase_K
    set stEnd := typeLoopStep^[nSt]
      ((((inp.1.graph, (modVerts inp.1.graph inp.1.modulator,
          remVerts inp.1.graph inp.1.modulator)),
        ((findPrime (6 * (inp.1.graph.distinctVertices.length + 1)),
          inp.1.graph.distinctVertices.length),
          (inp.1.colors, (remVerts inp.1.graph inp.1.modulator).length + 1))),
        bitsToNatsMod (findPrime (6 * (inp.1.graph.distinctVertices.length + 1)))
          (bitWidth (6 * (inp.1.graph.distinctVertices.length + 1))) inp.2), (0, false))
    have hEnd_K : (encSt stEnd).length ≤ 5 * (Kbig * (L * M ^ D)) :=
      ((hbd_step inp nSt le_rfl).2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans hB_prod
    have hEnd2_K : (encPair encUnary encBool stEnd.2).length ≤ 5 * (Kbig * (L * M ^ D)) := by
      dsimp only [encSt] at hEnd_K; rw [length_encPair] at hEnd_K; omega
    have hsum_iter :
        (nSt + 1) * (L * ((4 * cCfg + 128) * M ^ (dCfg + 2)) ^ ds +
          (4 * cCfg + 128) * M ^ (dCfg + 2) * L + ((encNat nSt).length + 1) ^ 2) =
        (nSt + 1) * (L * ((4 * cCfg + 128) * M ^ (dCfg + 2)) ^ ds) +
        (nSt + 1) * ((4 * cCfg + 128) * M ^ (dCfg + 2) * L) +
        (nSt + 1) * ((encNat nSt).length + 1) ^ 2 := by
      rw [Nat.mul_add, Nat.mul_add]
    have hite_tr : ∀ u v : ℕ,
        (if decide (inp.1.graph.distinctVertices.length ≤ inp.1.colors) = true then u else v) ≤
        u + v := by
      cases decide (inp.1.graph.distinctVertices.length ≤ inp.1.colors) <;> intro u v
      · exact Nat.le_add_left v u
      · exact Nat.le_add_right u v
    have hrhs : (1024 * Kbig + 1024) * (L * M ^ D + 1) =
        1024 * (Kbig * (L * M ^ D)) + 1024 * Kbig + 1024 * (L * M ^ D) + 1024 :=
      (fun a b c d : ℕ => by ring : ∀ a b c d : ℕ, (a * b + c) * (d + 1) =
        a * (b * d) + a * b + c * d + c) 1024 Kbig 1024 (L * M ^ D)
    rw [hrhs]
    refine (Nat.add_le_add_left (hite_tr _ _) _).trans ?_
    have h1 := hx_K dtr (by dsimp only [D]; omega)
    have h2 := hx_K dqw (by dsimp only [D]; omega)
    have h3 := hx_K dst (by dsimp only [D]; omega)
    have h4 := hx_K dcf (by dsimp only [D]; omega)
    rw [hsum_iter]
    linarith only [hin_big, hbase_K, h1MD, h1K, hbn_K, hR_prod, hB_prod, hsq_prod, hEnd_K,
      hEnd2_K, h1, h2, h3, h4]

/-! ### 3. Error Analysis and Main Theorems (`lemma:main` and `prop:modulator`) -/

private lemma card_vertices_eq_distinctVertices (G : Graph) (S : List ℕ) :
    Fintype.card {v // v ∈ G.vertices} = G.distinctVertices.length := by
  classical
  have h1 : (modFinset G S).card = (modVerts G S).length := by
    rw [← Fintype.card_coe, ← Fintype.card_congr (modVertsEquiv G S), Fintype.card_fin]
  have h2 : (modFinset G S)ᶜ.card = (remVerts G S).length := by
    have heq : Fintype.card {v // v ∉ modFinset G S} = (modFinset G S)ᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp)
    rw [← heq, ← Fintype.card_congr (remVertsEquiv G S), Fintype.card_fin]
  have hsum := Finset.card_add_card_compl (modFinset G S)
  rw [h1, h2, length_modVerts_add_remVerts] at hsum
  exact hsum.symm

private lemma isCliqueCoverable_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V ≤ k) : IsCliqueCoverable G k := by
  rw [isCliqueCoverable_iff_compl_colorable]
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => ⟨(Fintype.equivFin V v).val, lt_of_lt_of_le (Fintype.equivFin V v).isLt hk⟩)
    fun {u v} huv hEq => ?_⟩
  exact huv.ne ((Fintype.equivFin V).injective (Fin.ext (Fin.mk.inj hEq)))

private lemma acceptCount_verifier_no {x : ModulatorInstance}
    (hx : x ∈ K3FreeModulatorCliqueCover.no) :
    acceptCount modulatorCliqueCoverVerifier x (modulatorCoinLen x) = 0 := by
  classical
  obtain ⟨hmod, hnotcov⟩ := hx
  have hmod' : IsK3FreeModulator x.graph.induced (modFinset x.graph x.modulator : Set _) := by
    rwa [coe_modFinset]
  have hlt_n : ¬ x.graph.distinctVertices.length ≤ x.colors := fun hle =>
    hnotcov (isCliqueCoverable_of_card_le x.graph.induced
      ((card_vertices_eq_distinctVertices x.graph x.modulator).le.trans hle))
  rw [acceptCount_eq_zero_iff]
  intro bs
  set n := x.graph.distinctVertices.length
  set S_list := modVerts x.graph x.modulator
  set Vbar := remVerts x.graph x.modulator
  set q := findPrime (6 * (n + 1))
  set w := bitWidth (6 * (n + 1))
  have hpr := findPrime_spec (m := 6 * (n + 1)) (by omega)
  have : Fact (Nat.Prime q) := ⟨hpr.1⟩
  have hseed : (List.ofFn bs).length = ((4 * n * n + n) * 2 ^ S_list.length) * w := List.length_ofFn
  dsimp only [modulatorCliqueCoverVerifier]
  rw [ite_eq_right hlt_n]
  by_contra htrue
  have ht : (typeLoopStep^[((S_list.length + 1) * (Vbar.length + 1))]
      ((((x.graph, (S_list, Vbar)), ((q, n), (x.colors, Vbar.length + 1))),
        bitsToNatsMod q w (List.ofFn bs)), (0, false))).2.2 = true :=
    Bool.eq_true_of_not_eq_false htrue
  rw [typeLoopStep_iterate_eq_true_iff] at ht
  obtain ⟨idx, hidx, hpar, hkle, hev⟩ := ht
  dsimp only at hpar hkle hev
  set t₀ := idx / (Vbar.length + 1)
  set t₁ := idx % (Vbar.length + 1)
  have ht₀_le_p : t₀ ≤ S_list.length := by
    have : idx / (Vbar.length + 1) < S_list.length + 1 :=
      Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    omega
  have ht₁_le_nBar : t₁ ≤ Vbar.length := by
    have : t₁ < Vbar.length + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    omega
  have hsum_v : S_list.length + Vbar.length = n := length_modVerts_add_remVerts x.graph x.modulator
  have ht₀_n : t₀ ≤ n := by omega
  have hN_le : Vbar.length + t₁ ≤ 2 * n := by omega
  have h2dvd : 2 ∣ (Vbar.length - t₁) := by omega
  have hev_eq := evalModType_eq_decide (G := x.graph) (S_in := x.modulator)
    (q := q) (w := w) (t₀ := t₀) (t₁ := t₁) (bitWidth_pos (by omega)) ht₀_n hN_le hseed
  dsimp only at hev_eq
  rw [hev_eq, decide_eq_true_eq] at hev
  have hpoly_ne : (modulatorPoly x.graph.induced (modFinset x.graph x.modulator)
      (remVertsEquiv x.graph x.modulator) t₀ t₁ (ZMod q)).toFun Finset.univ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hev; exact hev rfl
  have htype := (claim_poly_char x.graph.induced (modFinset x.graph x.modulator)
    (remVertsEquiv x.graph x.modulator) t₀ t₁ (ZMod q) ht₁_le_nBar h2dvd).mp hpoly_ne
  have hScard : (modFinset x.graph x.modulator).card = S_list.length := by
    rw [← Fintype.card_coe, ← Fintype.card_congr (modVertsEquiv x.graph x.modulator),
      Fintype.card_fin]
  have hSccard : (modFinset x.graph x.modulator)ᶜ.card = Vbar.length := by
    have heq : Fintype.card {v // v ∉ modFinset x.graph x.modulator} =
        (modFinset x.graph x.modulator)ᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp)
    rw [← heq, ← Fintype.card_congr (remVertsEquiv x.graph x.modulator), Fintype.card_fin]
  have hcov : IsCliqueCoverable x.graph.induced x.colors :=
    (isCliqueCoverable_iff_exists_type hmod' x.colors).mpr
      ⟨t₀, t₁, by omega, by omega, by omega,
        by rw [hSccard, Nat.add_comm t₁ Vbar.length]; exact hkle, htype⟩
  exact hnotcov hcov

private lemma acceptCount_verifier_yes_le {x : ModulatorInstance}
    (hx : x ∈ K3FreeModulatorCliqueCover.yes) :
    3 * acceptCount (fun p => !modulatorCliqueCoverVerifier p) x (modulatorCoinLen x) ≤
      2 ^ modulatorCoinLen x := by
  classical
  obtain ⟨hmod, hcov⟩ := hx
  have hmod' : IsK3FreeModulator x.graph.induced (modFinset x.graph x.modulator : Set _) := by
    rwa [coe_modFinset]
  set n := x.graph.distinctVertices.length
  set S_list := modVerts x.graph x.modulator
  set Vbar := remVerts x.graph x.modulator
  by_cases htriv : n ≤ x.colors
  · have hzero :
        acceptCount (fun p => !modulatorCliqueCoverVerifier p) x (modulatorCoinLen x) = 0 := by
      rw [acceptCount_eq_zero_iff]
      intro bs
      dsimp only [n] at htriv
      simp [modulatorCliqueCoverVerifier, htriv]
    rw [hzero]; simp
  · have hScard : (modFinset x.graph x.modulator).card = S_list.length := by
      rw [← Fintype.card_coe, ← Fintype.card_congr (modVertsEquiv x.graph x.modulator),
        Fintype.card_fin]
    have hSccard : (modFinset x.graph x.modulator)ᶜ.card = Vbar.length := by
      have heq : Fintype.card {v // v ∉ modFinset x.graph x.modulator} =
          (modFinset x.graph x.modulator)ᶜ.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp)
      rw [← heq, ← Fintype.card_congr (remVertsEquiv x.graph x.modulator), Fintype.card_fin]
    obtain ⟨t₀, t₁, ht₀, ht₁, h2dvd, hkle, htype⟩ :=
      (isCliqueCoverable_iff_exists_type hmod' x.colors).mp hcov
    rw [hScard] at ht₀; rw [hSccard] at ht₁ h2dvd hkle
    set q := findPrime (6 * (n + 1))
    set w := bitWidth (6 * (n + 1))
    have hpr := findPrime_spec (m := 6 * (n + 1)) (by omega)
    have hbw := bitWidth_spec (6 * (n + 1))
    have : Fact (Nat.Prime q) := ⟨hpr.1⟩
    have hsum_v : S_list.length + Vbar.length = n :=
      length_modVerts_add_remVerts x.graph x.modulator
    have ht₀_n : t₀ ≤ n := by omega
    have hN_le : Vbar.length + t₁ ≤ 2 * n := by omega
    set P := (modulatorPoly x.graph.induced (modFinset x.graph x.modulator)
      (remVertsEquiv x.graph x.modulator) t₀ t₁ (ZMod q)).toFun Finset.univ
    have hP_ne : P ≠ 0 :=
      (claim_poly_char x.graph.induced (modFinset x.graph x.modulator)
        (remVertsEquiv x.graph x.modulator) t₀ t₁ (ZMod q) ht₁ h2dvd).mpr htype
    have hP_deg : P.totalDegree ≤ n + 1 :=
      (modulatorPoly_totalDegree_le x.graph.induced (modFinset x.graph x.modulator)
        (remVertsEquiv x.graph x.modulator) t₀ t₁ (ZMod q)).trans
        (by dsimp only [Vbar, S_list, n] at hsum_v ht₀ ht₁ ⊢; omega)
    set m := (4 * n * n + n) * 2 ^ S_list.length
    let eSlot := modVarSlotFinset (G := x.graph) (S := x.modulator) hN_le ht₀_n
    let P' : MvPolynomial (Fin m) (ZMod q) := MvPolynomial.rename eSlot P
    have hP'_ne : P' ≠ 0 := fun h0 => hP_ne (MvPolynomial.rename_injective eSlot eSlot.injective
      (by simpa [P'] using h0))
    have hP'_deg : P'.totalDegree ≤ n + 1 :=
      (MvPolynomial.totalDegree_rename_le eSlot P).trans hP_deg
    have hsz := modPowTwo_schwartz_zippel_zero_le (q := q) (n := m) (w := w) (d := n + 1)
      (by omega) hpr.2.1 hbw.1 hP'_ne hP'_deg
    -- Bijection between `Fin (m * w) → Bool` and `Fin m → Fin (2 ^ w)`.
    let ofFnEquiv : (Fin (m * w) → Bool) ≃ {L : List Bool // L.length = m * w} :=
      { toFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
        invFun := fun L i => L.1[i.val]'(by rw [L.2]; exact i.isLt)
        left_inv := fun f => by funext i; simp
        right_inv := fun L => by
          apply Subtype.ext
          apply List.ext_getElem (by simp [L.2])
          intro i h1 h2; simp }
    let eBits : (Fin (m * w) → Bool) ≃ (Fin m → Fin (2 ^ w)) :=
      ofFnEquiv.trans (bitsChunkEquiv m w)
    have hcard_le : acceptCount (fun p => !modulatorCliqueCoverVerifier p) x (m * w) ≤
        (Finset.univ.filter fun v : Fin m → Fin (2 ^ w) =>
          MvPolynomial.eval (fun i => ((v i).val : ZMod q)) P' = 0).card := by
      refine Finset.card_le_card_of_injOn eBits (fun bs hbs => ?_)
        (fun _ _ _ _ h => eBits.injective h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hbs ⊢
      have hbs' : modulatorCliqueCoverVerifier (x, List.ofFn bs) = false := by
        simpa using hbs
      dsimp only [modulatorCliqueCoverVerifier] at hbs'
      have htriv' : ¬x.graph.distinctVertices.length ≤ x.colors := htriv
      rw [ite_eq_right htriv'] at hbs'
      have hidx_lt : t₀ * (Vbar.length + 1) + t₁ < (S_list.length + 1) * (Vbar.length + 1) := by
        have h1 : (t₀ + 1) * (Vbar.length + 1) ≤ (S_list.length + 1) * (Vbar.length + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hdiv : (t₀ * (Vbar.length + 1) + t₁) / (Vbar.length + 1) = t₀ := by
        rw [Nat.mul_comm t₀ _, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (by omega),
          add_zero]
      have hmod_eq : (t₀ * (Vbar.length + 1) + t₁) % (Vbar.length + 1) = t₁ := by
        rw [Nat.mul_comm t₀ _, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hev_false : evalModType x.graph S_list Vbar q n t₀ t₁
          (bitsToNatsMod q w (List.ofFn bs)) = false := by
        by_contra ht
        have hev_t := Bool.eq_true_of_not_eq_false ht
        have hloop : (typeLoopStep^[((S_list.length + 1) * (Vbar.length + 1))]
            ((((x.graph, (S_list, Vbar)), ((q, n), (x.colors, Vbar.length + 1))),
              bitsToNatsMod q w (List.ofFn bs)), (0, false))).2.2 = true :=
          (typeLoopStep_iterate_eq_true_iff _ _).mpr
            ⟨t₀ * (Vbar.length + 1) + t₁, hidx_lt, by dsimp only; rw [hmod_eq]; omega,
              by dsimp only; rw [hdiv, hmod_eq, Nat.add_comm Vbar.length t₁]; exact hkle,
              by dsimp only; rw [hdiv, hmod_eq]; exact hev_t⟩
        rw [hloop] at hbs'; cases hbs'
      have hev_eq := evalModType_eq_decide (G := x.graph) (S_in := x.modulator)
        (q := q) (w := w) (t₀ := t₀) (t₁ := t₁) (bitWidth_pos (by omega)) ht₀_n hN_le
        (seed := List.ofFn bs) List.length_ofFn
      dsimp only at hev_eq
      rw [hev_eq, decide_eq_false_iff_not, not_not] at hev_false
      dsimp only [P']
      rw [MvPolynomial.eval_rename]
      exact hev_false
    have hpow_eq : (2 ^ w) ^ m = 2 ^ (m * w) := by rw [← pow_mul, Nat.mul_comm]
    have hmul := Nat.mul_le_mul_left 3 hcard_le
    exact hmul.trans (hsz.trans hpow_eq.le)

/-- **`k`-Clique Cover parameterized by a `K₃`-free modulator (`main.tex:520-760`)**:
solvable in one-sided `RP` randomized time `O*(2^p)` with false-negative error at most `1 / 3`
and zero false positives. -/
theorem lemma_main_cliqueCover :
    SolvesWithErrorInExpTime K3FreeModulatorCliqueCover encModulatorInstance
      (ErrorModel.oneSidedRP (1 / 3) (by norm_num) (by norm_num))
      (fun x => x.modulator.length) 1 := by
  obtain ⟨dℓ, hℓ⟩ := computableInO_modulatorCoinLen
  obtain ⟨dv, hv⟩ := computableInO_modulatorCliqueCoverVerifier
  let e : ℕ := max dℓ dv + 4
  let C : ℕ := 64 * 12 ^ dv + 16
  refine ⟨e, modulatorCoinLen, modulatorCliqueCoverVerifier, _, _, _, _, C, hℓ, hv,
    fun x seed hseed => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · set M : ℕ := (encModulatorInstance x).length + 1
    set p : ℕ := (modVerts x.graph x.modulator).length
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hp_le_mod : p ≤ x.modulator.length := length_modVerts_le_modulator x.graph x.modulator
    have h2p_le : 2 ^ p ≤ 2 ^ x.modulator.length := Nat.pow_le_pow_right (by decide) hp_le_mod
    have hn_le_M : x.graph.distinctVertices.length ≤ M := by
      have h1 : x.graph.distinctVertices.length ≤ x.graph.vertices.length :=
        length_distinctVertices_le x.graph
      have h2 : x.graph.vertices.length ≤ (encList encNat x.graph.vertices).length :=
        length_le_length_encList encNat x.graph.vertices
      have h3 : (encList encNat x.graph.vertices).length ≤ (encGraph x.graph).length := by
        rw [encGraph_apply, length_encPair]; dsimp only; omega
      have h4 : (encGraph x.graph).length ≤ (encModulatorInstance x).length := by
        change (encGraph x.graph).length ≤
          (encPair encGraph (encPair encNat (encList encNat))
            (x.graph, (x.colors, x.modulator))).length
        rw [length_encPair]; dsimp only; omega
      dsimp only [M]; omega
    have hp_le_M : p ≤ M := by
      have := length_modVerts_add_remVerts x.graph x.modulator; omega
    have hseed_le : seed.length ≤ 60 * M ^ 3 * 2 ^ p := by
      rw [hseed, modulatorCoinLen]
      have hw : bitWidth (6 * (x.graph.distinctVertices.length + 1)) ≤ 12 * M :=
        (bitWidth_spec _).2.trans (by dsimp only [M] at hn_le_M ⊢; omega)
      have h1 : 4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
          x.graph.distinctVertices.length ≤ 5 * M ^ 2 := by
        have hsq : x.graph.distinctVertices.length * x.graph.distinctVertices.length ≤ M ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul hn_le_M hn_le_M
        have h4 : 4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length =
            4 * (x.graph.distinctVertices.length * x.graph.distinctVertices.length) :=
          Nat.mul_assoc 4 _ _
        have hMsq : M ≤ M ^ 2 := Nat.le_self_pow (by decide) _
        rw [h4]; omega
      calc _ = (4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
              x.graph.distinctVertices.length) *
              bitWidth (6 * (x.graph.distinctVertices.length + 1)) * 2 ^ p :=
            (fun a b c : ℕ => by ring : ∀ a b c : ℕ, (a * b) * c = a * c * b)
              (4 * x.graph.distinctVertices.length * x.graph.distinctVertices.length +
                x.graph.distinctVertices.length)
              (2 ^ p) (bitWidth (6 * (x.graph.distinctVertices.length + 1)))
        _ ≤ (5 * M ^ 2) * (12 * M) * 2 ^ p :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 hw)
        _ = 60 * M ^ 3 * 2 ^ p :=
            (fun m q : ℕ => by ring : ∀ m q : ℕ, (5 * m ^ 2) * (12 * m) * q = 60 * m ^ 3 * q)
              M (2 ^ p)
    have hseed_bits : (encNat seed.length).length ≤ 11 * M := by
      have h1 := (length_encNat_mono hseed_le).trans
        (length_encNat_mul_le (60 * M ^ 3) (2 ^ p))
      rw [length_encNat_two_pow] at h1
      have hM3 : (encNat (M ^ 3)).length ≤ 3 * M := by
        have h3 : M ^ 3 = M * (M * M) :=
          (fun m : ℕ => by ring : ∀ m : ℕ, m ^ 3 = m * (m * m)) M
        rw [h3]
        have ha := length_encNat_mul_le M (M * M)
        have hb := length_encNat_mul_le M M
        have hc := length_encNat_le_self M
        omega
      have h60 : (encNat 60).length ≤ 6 := by decide
      have h2 := length_encNat_mul_le 60 (M ^ 3)
      omega
    have hT_nat : (encModulatorInstance x).length + 2 ^ p * M ^ dℓ +
        (seed.length + 2 ^ p + 1) * ((encModulatorInstance x).length +
          (encNat seed.length).length + 1) ^ dv ≤ C * (2 ^ x.modulator.length * M ^ e) + C := by
      have h1 : (encModulatorInstance x).length ≤ 2 ^ x.modulator.length * M ^ e :=
        ((show (encModulatorInstance x).length ≤ M by dsimp only [M]; omega).trans
          (Nat.le_self_pow (by dsimp only [e]; omega) _)).trans
          (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
      have h2 : 2 ^ p * M ^ dℓ ≤ 2 ^ x.modulator.length * M ^ e :=
        Nat.mul_le_mul h2p_le (Nat.pow_le_pow_right hM1 (by dsimp only [e]; omega))
      have h3 : (seed.length + 2 ^ p + 1) * ((encModulatorInstance x).length +
          (encNat seed.length).length + 1) ^ dv ≤
          62 * 12 ^ dv * (2 ^ x.modulator.length * M ^ e) := by
        have hlen : seed.length + 2 ^ p + 1 ≤ 62 * (2 ^ p * M ^ 3) := by
          have hM3 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 _ hM1
          have h2p1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
          have h2pM3 : 2 ^ p ≤ 2 ^ p * M ^ 3 := Nat.le_mul_of_pos_right _ hM3
          have h1M3 : 1 ≤ 2 ^ p * M ^ 3 := Nat.mul_pos h2p1 hM3
          have h60 : 60 * M ^ 3 * 2 ^ p = 60 * (2 ^ p * M ^ 3) :=
            (fun a b : ℕ => by ring : ∀ a b : ℕ, 60 * a * b = 60 * (b * a)) (M ^ 3) (2 ^ p)
          rw [h60] at hseed_le; omega
        have hb : (encModulatorInstance x).length + (encNat seed.length).length + 1 ≤ 12 * M := by
          dsimp only [M]; omega
        calc _ ≤ (62 * (2 ^ p * M ^ 3)) * (12 * M) ^ dv :=
                Nat.mul_le_mul hlen (Nat.pow_le_pow_left hb dv)
          _ = 62 * 12 ^ dv * (2 ^ p * M ^ (dv + 3)) := by
                rw [Nat.mul_pow, pow_add]
                exact (fun a b c d : ℕ => by ring : ∀ a b c d : ℕ,
                  (62 * (a * b)) * (c * d) = 62 * c * (a * (d * b)))
                  (2 ^ p) (M ^ 3) (12 ^ dv) (M ^ dv)
          _ ≤ 62 * 12 ^ dv * (2 ^ x.modulator.length * M ^ e) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul h2p_le
                  (Nat.pow_le_pow_right hM1 (by dsimp only [e]; omega)))
      have h12dv : 1 ≤ 12 ^ dv := Nat.one_le_pow dv 12 (by decide)
      have hC_ge : 62 * 12 ^ dv + 2 ≤ C := by dsimp only [C]; omega
      have htot : (encModulatorInstance x).length + 2 ^ p * M ^ dℓ +
          (seed.length + 2 ^ p + 1) * ((encModulatorInstance x).length +
            (encNat seed.length).length + 1) ^ dv ≤
          (62 * 12 ^ dv + 2) * (2 ^ x.modulator.length * M ^ e) := by
        rw [Nat.add_mul]; linarith only [h1, h2, h3]
      exact (htot.trans (Nat.mul_le_mul_right _ hC_ge)).trans (Nat.le_add_right _ C)
    dsimp only
    rw [one_mul, Real.rpow_natCast]
    exact_mod_cast hT_nat
  · have h3 := acceptCount_verifier_yes_le hx
    have h3r : (3 : ℝ) * (acceptCount (fun p => !modulatorCliqueCoverVerifier p) x
        (modulatorCoinLen x) : ℝ) ≤ (2 : ℝ) ^ modulatorCoinLen x := by exact_mod_cast h3
    dsimp only [ErrorModel.oneSidedRP]
    linarith
  · rw [acceptCount_verifier_no hx]
    simp [ErrorModel.oneSidedRP]

/-- **Main Technical Lemma (`lemma:main`, `main.tex:330-333`)**:
given a graph `G`, a `K₃ᶜ`-free (co-triangle) modulator `S` of size `p`, and any integer `k`,
the `k`-Coloring problem can be solved in one-sided `RP` randomized time `O*(2^p)` (zero false
positives and false-negative probability at most `1 / 3`). -/
theorem lemma_main :
    SolvesWithErrorInExpTime CoK3FreeModulatorColoring encModulatorInstance
      (ErrorModel.oneSidedRP (1 / 3) (by norm_num) (by norm_num))
      (fun x => x.modulator.length) 1 := by
  let r : ModulatorInstance → ModulatorInstance := fun x => ⟨x.graph.compl, x.colors, x.modulator⟩
  have hr : ComputableInPolyTime r encModulatorInstance encModulatorInstance :=
    encModulatorInstance_mk_polyTime
      (Graph.computableInPolyTime_compl.comp
        (encModulatorInstance_graph_polyTime ComputableInPolyTime.id'))
      (encModulatorInstance_colors_polyTime ComputableInPolyTime.id')
      (encModulatorInstance_modulator_polyTime ComputableInPolyTime.id')
  have hmod_iff : ∀ x : ModulatorInstance,
      IsK3FreeModulator (r x).graph.induced (modSet (r x)) ↔
        IsCoK3FreeModulator x.graph.induced (modSet x) := fun x => by
    have hcomp : (x.graph.compl.induced : SimpleGraph {v // v ∈ x.graph.vertices}) =
        x.graph.inducedᶜ := Graph.induced_compl x.graph
    change ((x.graph.compl.induced).induce (modSet x)ᶜ).CliqueFree 3 ↔
      (x.graph.inducedᶜ.induce (modSet x)ᶜ).CliqueFree 3
    rw [hcomp]
  have hcov_iff : ∀ x : ModulatorInstance,
      IsCliqueCoverable (r x).graph.induced (r x).colors ↔
        x.graph.induced.Colorable x.colors := fun x => by
    have hcomp : x.graph.compl.induced = x.graph.inducedᶜ := Graph.induced_compl x.graph
    have heq : IsCliqueCoverable (r x).graph.induced (r x).colors =
        IsCliqueCoverable x.graph.inducedᶜ x.colors := by
      dsimp only [r]
      exact congrArg (fun H : SimpleGraph {v // v ∈ x.graph.vertices} =>
        IsCliqueCoverable H x.colors) hcomp
    rw [heq, ← colorable_iff_compl_isCliqueCoverable]
  have h := lemma_main_cliqueCover.of_promiseReduction (X := CoK3FreeModulatorColoring)
    (Y := K3FreeModulatorCliqueCover) (μA := fun x => x.modulator.length) hr
    (fun x hx => ⟨(hmod_iff x).mpr hx.1, (hcov_iff x).mpr hx.2⟩)
    (fun x hx => ⟨(hmod_iff x).mpr hx.1, fun h => hx.2 ((hcov_iff x).mp h)⟩)
    (c := 1) (fun x => by simp [r]) (by norm_num)
  simpa using h

/-- **Proposition (`prop:modulator`, `main.tex:293-297`, Clique Modulator)**:
given a graph `G`, a `K₂ᶜ`-free (clique) modulator `S` of size `p`, and any integer `k`,
the `k`-Coloring problem can be solved in one-sided `RP` randomized time `O*(2^p)`. -/
theorem prop_modulator :
    SolvesWithErrorInExpTime CoK2FreeModulatorColoring encModulatorInstance
      (ErrorModel.oneSidedRP (1 / 3) (by norm_num) (by norm_num))
      (fun x => x.modulator.length) 1 := by
  have h := lemma_main.of_promiseReduction (X := CoK2FreeModulatorColoring)
    (Y := CoK3FreeModulatorColoring) (μA := fun x => x.modulator.length) (r := id)
    ComputableInPolyTime.id'
    (fun _ hx => ⟨hx.1.isCoK3FreeModulator, hx.2⟩)
    (fun _ hx => ⟨hx.1.isCoK3FreeModulator, hx.2⟩)
    (c := 1) (fun _ => by simp) (by norm_num)
  simpa using h

/-- Native fair-coin `MultiTapePTM` compilation of `lemma_main` (`lemma:main`, `main.tex:330-333`).
-/
theorem lemma_main_ptm :
    ∃ (e c : ℕ) (clock : ModulatorInstance → ℕ) (k : ℕ) (State : Type) (_ : Finite State)
      (machine : MultiTapePTM k Bool State),
      (∀ x, (clock x : ℝ) ≤ c * (2 ^ ((1 : ℝ) * x.modulator.length) *
        ((encModulatorInstance x).length + 1) ^ e) + c) ∧
      (∀ x, ∀ final ∈ (ProbComp.eval
          (machine.runClosedConfigFrom (clock x)
            (machine.initialConfig (encModulatorInstance x)))).support,
          final.tapes.state = none) ∧
      (∀ x ∈ CoK3FreeModulatorColoring.yes,
        2 / 3 ≤ ((ProbComp.eval (machine.runClosed (clock x)
            (encModulatorInstance x))) [true]).toReal ∧
        ((ProbComp.eval (machine.runClosed (clock x)
            (encModulatorInstance x))) [false]).toReal ≤ 1 / 3) ∧
      ∀ x ∈ CoK3FreeModulatorColoring.no,
        ((ProbComp.eval (machine.runClosed (clock x)
            (encModulatorInstance x))) [true]).toReal ≤ 0 := by
  obtain ⟨e, he⟩ := lemma_main
  obtain ⟨c, clock, k, State, hfin, machine, hclk, hhalt, hyes, hno⟩ :=
    exists_ptm_of_solvesWithErrorInTimeO (fun _ => by positivity) he
  refine ⟨e, c, clock, k, State, hfin, machine, hclk, hhalt, fun x hx => ?_, fun x hx => ?_⟩
  · have h := hyes x hx; dsimp only [ErrorModel.oneSidedRP] at h; constructor <;> linarith
  · simpa [ErrorModel.oneSidedRP] using hno x hx

/-- Native fair-coin `MultiTapePTM` compilation of `prop_modulator` (`prop:modulator`,
`main.tex:293-297`). -/
theorem prop_modulator_ptm :
    ∃ (e c : ℕ) (clock : ModulatorInstance → ℕ) (k : ℕ) (State : Type) (_ : Finite State)
      (machine : MultiTapePTM k Bool State),
      (∀ x, (clock x : ℝ) ≤ c * (2 ^ ((1 : ℝ) * x.modulator.length) *
        ((encModulatorInstance x).length + 1) ^ e) + c) ∧
      (∀ x, ∀ final ∈ (ProbComp.eval
          (machine.runClosedConfigFrom (clock x)
            (machine.initialConfig (encModulatorInstance x)))).support,
          final.tapes.state = none) ∧
      (∀ x ∈ CoK2FreeModulatorColoring.yes,
        2 / 3 ≤ ((ProbComp.eval (machine.runClosed (clock x)
            (encModulatorInstance x))) [true]).toReal ∧
        ((ProbComp.eval (machine.runClosed (clock x)
            (encModulatorInstance x))) [false]).toReal ≤ 1 / 3) ∧
      ∀ x ∈ CoK2FreeModulatorColoring.no,
        ((ProbComp.eval (machine.runClosed (clock x)
            (encModulatorInstance x))) [true]).toReal ≤ 0 := by
  obtain ⟨e, he⟩ := prop_modulator
  obtain ⟨c, clock, k, State, hfin, machine, hclk, hhalt, hyes, hno⟩ :=
    exists_ptm_of_solvesWithErrorInTimeO (fun _ => by positivity) he
  refine ⟨e, c, clock, k, State, hfin, machine, hclk, hhalt, fun x hx => ?_, fun x hx => ?_⟩
  · have h := hyes x hx; dsimp only [ErrorModel.oneSidedRP] at h; constructor <;> linarith
  · simpa [ErrorModel.oneSidedRP] using hno x hx

end Papers.arxiv_2509_12347
