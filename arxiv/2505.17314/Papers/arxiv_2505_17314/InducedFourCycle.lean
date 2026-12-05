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

public import Papers.arxiv_2505_17314.DVWBlocks
public import Papers.arxiv_2505_17314.Regularization

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Induced `4`-Cycle Hardness from `3`-Uniform `4`-Hyperclique (Section 5)

Formalizes **Theorem 5.1** (`article.tex:962–1007`) of `arXiv:2505.17314` under standard Lean
axioms:

- `dvwReduceCode` and `exec_dvwReduceCode`: deterministic `O(n^3)` `Cslib.WordRAM` reduction
  computing `encodeSimpleGraph (dvwFinGraph G)` from `encodePartiteHypergraph n G`.
- `RegularGraphInstance`, `RegularSqrtGraphInstance`, `RegularInducedFourCycleAtRate`,
  `RegularSqrtInducedFourCycleAtRate`, and `no_subquadratic_regular_inducedFourCycle`
  (**Theorem 5.1**): assuming `PartiteHypercliqueConjecture 3 4`, for every `C_deg ≥ 3 / 2` and
  every `ε > 0`, no `O(N^{2 - ε})`-time Word-RAM algorithm detects an induced `4`-cycle in an
  `N`-node regular graph (even restricted to degree `≤ C_deg * √N`).
- `dvw_witness_k4_n2`: non-degenerate concrete witness on `K_{2,2,2,2}^{(3)}` (`16` vertices,
  `5`-regular, containing an induced `4`-cycle).
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib SimpleGraph

private def dvwVBody : Code .standard 26 :=
  .seq (.op (.bin .div 13 9 4)) <|
  .seq (.op (.bin .mod 17 9 4)) <|
  .seq (.op (.bin .div 14 17 3)) <|
  .seq (.op (.bin .mod 15 17 3)) <|
  .seq (.branch (.eq 13 21) dvwBlockACode (.op (.copy 0 0))) <|
  .seq (.branch (.lt 11 13) dvwBlockBCode (.op (.copy 0 0))) <|
  .seq dvwBlockCCode <|
  .op (.bin .add 9 9 10)

/-- Complete deterministic `O(n^3)` Word-RAM DVW reduction leaving
`encodeSimpleGraph (dvwFinGraph G)` at register `6` and dirty-memory upper bound at register `19`.
-/
noncomputable def dvwReduceCode : Code .standard 26 :=
  let zeroBranch : Code .standard 26 :=
    .seq (.op (.const 10 1)) <|
    .seq (.op (.const 11 0)) <|
    .seq (.op (.const 6 10)) <|
    .seq (.op (.const 17 2)) <|
    .seq (.op (.store 6 17)) <|
    .seq (.op (.bin .add 7 6 10)) <|
    .seq (.op (.store 7 11)) <|
    .seq (.op (.bin .add 7 7 10)) <|
    .seq (.op (.store 7 11)) <|
    .op (.const 19 14)
  let posBranch : Code .standard 26 :=
    .seq (.op (.const 11 0)) <|
    .seq (adjTableLoadCode 3) <|
    .seq (.op (.const 21 3)) <|
    .seq (.op (.const 22 4)) <|
    .seq (.op (.bin .div 3 0 22)) <|
    .seq (.op (.bin .mul 4 3 3)) <|
    .seq (.op (.bin .mul 5 22 4)) <|
    .seq (.op (.bin .add 7 6 21)) <|
    .seq (.op (.const 8 0)) <|
    .seq (.op (.const 9 0)) <|
    .seq (.loop (.lt 9 5) dvwVBody) <|
    .seq (.op (.bin .add 17 6 10)) <|
    .seq (.op (.store 17 5)) <|
    .seq (.op (.bin .add 17 17 10)) <|
    .seq (.op (.store 17 8)) <|
    .seq (.op (.const 18 2)) <|
    .seq (.op (.bin .mul 17 18 8)) <|
    .seq (.op (.bin .add 17 18 17)) <|
    .seq (.op (.store 6 17)) <|
    .op (.bin .add 19 7 18)
  .seq (.op (.const 10 1)) <|
  .seq (.op (.load 11 10)) <|
  .seq (.op (.const 10 0)) <|
  .branch (.eq 11 10) zeroBranch posBranch

private lemma dvw_per_vertex_block {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n))
    (v : Fin (4 * (n * n))) :
    let N_out := 4 * (n * n)
    let p := (dvwVertexEquiv n).symm v
    let j := p.1; let xp := p.2.1; let yp := p.2.2
    let blkA := if j = 3 then
      ((List.finRange n).filter fun z ↦
        ({(3, xp), (0, yp), (1, z)} : Finset _) ∈ G.edges).map fun z ↦
          (yp.val * n + z.val) + N_out * v.val else []
    let blkB := if 1 ≤ j.val then
      ((List.finRange n).filter fun w' ↦
        ({(j - 1, w'), (j, xp), (j + 1, yp)} : Finset _) ∈ G.edges).map fun w' ↦
          ((j.val - 1) * (n * n) + (w'.val * n + xp.val)) + N_out * v.val else []
    let blkC := ((List.finRange n).filter fun x' ↦ x'.val < xp.val).map fun x' ↦
      (j.val * (n * n) + (x'.val * n + yp.val)) + N_out * v.val
    (blkA ++ blkB ++ blkC).length ≤ 3 * n := by
  intro N_out p j xp yp blkA blkB blkC
  have hA : blkA.length ≤ n := by
    dsimp only [blkA]; split_ifs
    · simpa using List.length_filter_le _ (List.finRange n)
    · simp
  have hB : blkB.length ≤ n := by
    dsimp only [blkB]; split_ifs
    · simpa using List.length_filter_le _ (List.finRange n)
    · simp
  have hC : blkC.length ≤ n := by
    dsimp only [blkC]; simpa using List.length_filter_le _ (List.finRange n)
  simp only [List.length_append]
  omega

private def dvwVChunk {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n)) (v : Fin (4 * (n * n))) :
    List ℕ :=
  let N_out := 4 * (n * n)
  let p := (dvwVertexEquiv n).symm v
  let j := p.1; let xp := p.2.1; let yp := p.2.2
  (if j = 3 then
    ((List.finRange n).filter fun z ↦
      ({(3, xp), (0, yp), (1, z)} : Finset _) ∈ G.edges).map fun z ↦
        (yp.val * n + z.val) + N_out * v.val else []) ++
  (if 1 ≤ j.val then
    ((List.finRange n).filter fun w' ↦
      ({(j - 1, w'), (j, xp), (j + 1, yp)} : Finset _) ∈ G.edges).map fun w' ↦
        ((j.val - 1) * (n * n) + (w'.val * n + xp.val)) + N_out * v.val else []) ++
  (((List.finRange n).filter fun x' ↦ x'.val < xp.val).map fun x' ↦
    (j.val * (n * n) + (x'.val * n + yp.val)) + N_out * v.val)

private def dvwPrefEdges {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n)) (k : ℕ) : List ℕ :=
  ((List.finRange (4 * (n * n))).take k).flatMap (dvwVChunk G)

private lemma dvwPrefEdges_length_le {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n)) :
    ∀ k ≤ 4 * (n * n), (dvwPrefEdges G k).length ≤ 3 * n * k := by
  intro k
  induction k with
  | zero => intro _; simp [dvwPrefEdges]
  | succ k ih =>
    intro hk
    have hk_lt : k < 4 * (n * n) := Nat.lt_of_succ_le hk
    dsimp only [dvwPrefEdges]
    rw [finRange_take_succ hk_lt, List.flatMap_append, List.length_append]
    have hsing : List.flatMap (dvwVChunk G) [⟨k, hk_lt⟩] = dvwVChunk G ⟨k, hk_lt⟩ := by simp
    rw [hsing]
    have h1 := ih hk_lt.le
    have h2 : (dvwVChunk G ⟨k, hk_lt⟩).length ≤ 3 * n := dvw_per_vertex_block G ⟨k, hk_lt⟩
    calc (List.flatMap (dvwVChunk G) ((List.finRange (4 * (n * n))).take k)).length +
          (dvwVChunk G ⟨k, hk_lt⟩).length
        ≤ 3 * n * k + 3 * n := Nat.add_le_add h1 h2
      _ = 3 * n * (k + 1) := by ring

private def dvwVInv {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n))
    (baseTbl outBase : ℕ) (refMem : ℕ → ℕ) (k : ℕ) (y : Data 26) : Prop :=
  let N_out := 4 * (n * n)
  k ≤ N_out ∧
  y.regs 0 = 4 * n ∧ y.regs 2 = baseTbl ∧ y.regs 3 = n ∧ y.regs 4 = n * n ∧
  y.regs 5 = N_out ∧ y.regs 6 = outBase ∧
  y.regs 7 = outBase + 3 + 2 * (dvwPrefEdges G k).length ∧
  y.regs 8 = (dvwPrefEdges G k).length ∧
  y.regs 9 = k ∧ y.regs 10 = 1 ∧ y.regs 11 = 0 ∧ y.regs 21 = 3 ∧ y.regs 22 = 4 ∧
  writeListAt y.mem (outBase + 3) ((dvwPrefEdges G k).flatMap (decodeBaseList N_out 2)) ∧
  (∀ a < outBase + 3, y.mem a = refMem a) ∧
  ∀ a ≥ outBase + 3 + 2 * (dvwPrefEdges G k).length, y.mem a = 0

private lemma exec_dvwVBody {n w baseTbl outBase : ℕ} (hn : 1 ≤ n)
    (G : PartiteHypergraph 3 4 (Fin n)) (refMem : ℕ → ℕ)
    (houtBase_le : outBase ≤ 256 * n ^ 3 + 10)
    (hbt_ob : baseTbl + (4 * n) ^ 3 ≤ outBase)
    (h4nn_ob : 4 * (n * n) ≤ outBase)
    (href_adj : ∀ u : Fin 3 → Fin (4 * n),
      refMem (baseTbl + listBaseCode (4 * n) (List.ofFn fun r : Fin 3 ↦ (u r).val)) =
        if (Finset.univ.image u) ∈ (toFinUniform G).edges then 1 else 0)
    (hbd : ∀ v ≤ 350 * n ^ 3 + 30, Fits w v)
    (y : Data 26) (hy : dvwVInv G baseTbl outBase refMem (y.regs 9) y)
    (hv_lt : y.regs 9 < 4 * (n * n)) :
    ∃ z : Data 26,
      ExecWithin w dvwVBody y z (80 * n + 25) ∧
      dvwVInv G baseTbl outBase refMem (y.regs 9 + 1) z ∧
      z.regs 9 = y.regs 9 + 1 := by
  have h4n_pos : 0 < 4 * n := by omega
  let N_out := 4 * (n * n)
  obtain ⟨_, hy0, hy2, hy3, hy4, hy5, hy6, hy7, hy8, _, hy10, hy11, hy21, hy22,
    hyws, hym_lt, hym_zero⟩ := hy
  set kv := y.regs 9
  let vFin : Fin N_out := ⟨kv, hv_lt⟩
  let p := (dvwVertexEquiv n).symm vFin
  let j := p.1; let xp := p.2.1; let yp := p.2.2
  have hj_eq : kv / (n * n) = j.val := rfl
  have hxp_eq : (kv % (n * n)) / n = xp.val := rfl
  have hyp_eq : (kv % (n * n)) % n = yp.val := rfl
  have h3n_le : 3 * n ≤ 12 * n ^ 3 := by
    have h1 : n ≤ n ^ 3 := Nat.le_self_pow (by decide) n
    omega
  have hpref_k_le : (dvwPrefEdges G kv).length ≤ 12 * n ^ 3 - 3 * n := by
    have h1 := dvwPrefEdges_length_le G kv hv_lt.le
    have h2 : kv + 1 ≤ 4 * (n * n) := hv_lt
    have h3 : 3 * n * kv + 3 * n ≤ 12 * n ^ 3 := by
      calc 3 * n * kv + 3 * n = 3 * n * (kv + 1) := by ring
        _ ≤ 3 * n * (4 * (n * n)) := Nat.mul_le_mul_left (3 * n) h2
        _ = 12 * n ^ 3 := by ring
    omega
  let d1 := y.set 13 j.val
  let d2 := d1.set 17 (kv % (n * n))
  let d3 := d2.set 14 xp.val
  let d4 := d3.set 15 yp.val
  have hmod_nn : kv % (n * n) < n * n := Nat.mod_lt kv (Nat.mul_pos hn hn)
  have hN_out_le : N_out ≤ 4 * n ^ 3 := by
    dsimp only [N_out]
    calc 4 * (n * n) ≤ 4 * (n * n) * n := Nat.le_mul_of_pos_right _ hn
      _ = 4 * n ^ 3 := by ring
  have hnn_le_Nout : n * n ≤ N_out := by dsimp only [N_out]; omega
  have eDec : ∀ {tail : Code .standard 26} {z : Data 26} {tm : ℕ},
      ExecWithin w tail d4 z tm →
      ExecWithin w
        (.seq (.op (.bin .div 13 9 4)) <|
         .seq (.op (.bin .mod 17 9 4)) <|
         .seq (.op (.bin .div 14 17 3)) <|
         .seq (.op (.bin .mod 15 17 3)) tail) y z (4 + tm) := by
    have e1 : ExecWithin w (.op (.bin .div 13 9 4)) y d1 1 := by
      simpa [d1, BinOp.eval, kv, hy4, hj_eq] using
        ExecWithin.bin (f := .div) (d := 13) (i := 9) (j := 4) (x := y)
          (by simpa [BinOp.eval, kv, hy4, hj_eq] using (hbd j.val (by have := j.isLt; omega)))
    have e2 : ExecWithin w (.op (.bin .mod 17 9 4)) d1 d2 1 := by
      simpa [d2, d1, BinOp.eval, kv, hy4] using
        ExecWithin.bin (f := .mod) (d := 17) (i := 9) (j := 4) (x := d1)
          (by simpa [d1, BinOp.eval, kv, hy4] using (hbd (kv % (n * n)) (by omega)))
    have e3 : ExecWithin w (.op (.bin .div 14 17 3)) d2 d3 1 := by
      simpa [d3, d2, d1, BinOp.eval, hy3, hxp_eq] using
        ExecWithin.bin (f := .div) (d := 14) (i := 17) (j := 3) (x := d2)
          (by simpa [d2, d1, BinOp.eval, hy3, hxp_eq] using
            (hbd xp.val (by have := xp.isLt; omega)))
    have e4 : ExecWithin w (.op (.bin .mod 15 17 3)) d3 d4 1 := by
      simpa [d4, d3, d2, d1, BinOp.eval, hy3, hyp_eq] using
        ExecWithin.bin (f := .mod) (d := 15) (i := 17) (j := 3) (x := d3)
          (by simpa [d3, d2, d1, BinOp.eval, hy3, hyp_eq] using
            (hbd yp.val (by have := yp.isLt; omega)))
    intro _ _ _ htail
    exact (e1.seq (e2.seq (e3.seq (e4.seq htail)))).mono (by omega)
  have hd4_adj : ∀ u : Fin 3 → Fin (4 * n),
      d4.mem (baseTbl + listBaseCode (4 * n) (List.ofFn fun r : Fin 3 ↦ (u r).val)) =
        if (Finset.univ.image u) ∈ (toFinUniform G).edges then 1 else 0 := fun u ↦ by
    have hg_lt : listBaseCode (4 * n) (List.ofFn fun r : Fin 3 ↦ (u r).val) < (4 * n) ^ 3 := by
      have hlen : (List.ofFn fun r : Fin 3 ↦ (u r).val).length = 3 := List.length_ofFn
      conv => rhs; rw [← hlen]
      refine listBaseCode_lt_pow h4n_pos fun v' hv' ↦ ?_
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv'; exact (u r).isLt
    change y.mem _ = _
    rw [hym_lt _ (by omega)]
    exact href_adj u
  let blkA : List ℕ :=
    if j = 3 then
      ((List.finRange n).filter fun z ↦
        ({(3, xp), (0, yp), (1, z)} : Finset _) ∈ G.edges).map fun z ↦
          (yp.val * n + z.val) + N_out * vFin.val
    else []
  have hblkA_len : blkA.length ≤ n := by
    dsimp only [blkA]; split_ifs
    · rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
    · simp
  obtain ⟨sA, eBrA, hsA_7, hsA_8, hsA_ws, hsA_lt, hsA_zero, hsA_f⟩ :
      ∃ sA : Data 26,
        ExecWithin w (.branch (.eq 13 21) dvwBlockACode (.op (.copy 0 0))) d4 sA (25 * n + 5) ∧
        sA.regs 7 = outBase + 3 + 2 * (dvwPrefEdges G kv ++ blkA).length ∧
        sA.regs 8 = (dvwPrefEdges G kv ++ blkA).length ∧
        writeListAt sA.mem (outBase + 3)
          ((dvwPrefEdges G kv ++ blkA).flatMap (decodeBaseList N_out 2)) ∧
        (∀ a < outBase + 3, sA.mem a = refMem a) ∧
        (∀ a ≥ outBase + 3 + 2 * (dvwPrefEdges G kv ++ blkA).length, sA.mem a = 0) ∧
        ∀ r : Fin 26, r ≠ 7 → r ≠ 8 → r ≠ 12 → r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 20 →
          r ≠ 23 → r ≠ 24 → r ≠ 25 → sA.regs r = d4.regs r := by
    by_cases hj3 : j = 3
    · have hj3_val : j.val = 3 := by rw [hj3]; rfl
      have hc : Cond.Holds (.eq 13 21) d4 := by
        simp [Cond.holds_eq, d4, d3, d2, d1, hy21, hj3_val]
      obtain ⟨sA, ⟨nA, hnA, heA⟩, ⟨h7, h8, hwsA, hltA, hgeA⟩, hfA⟩ :=
        exec_dvwBlockA (w := w) hn G vFin xp yp (dvwPrefEdges G kv) d4 hbt_ob
          ⟨by simp [d4, d3, d2, d1, hy0], by simp [d4, d3, d2, d1, hy2],
           by simp [d4, d3, d2, d1, hy3], by simp [d4, d3, d2, d1, hy4],
           by simp [d4, d3, d2, d1, hy5], by simp [d4, d3, d2, d1, hy6],
           by simp [d4, d3, d2, d1, hy7], by simp [d4, d3, d2, d1, hy8],
           by simp [d4, d3, d2, d1, vFin, kv], by simp [d4, d3, d2, d1, hy10],
           by simp [d4, d3, d2, d1, hy11], by simp [d4, d3, d2, d1, hj3_val],
           by simp [d4, d3, d2], by simp [d4],
           by simp [d4, d3, d2, d1, hy21], by simp [d4, d3, d2, d1, hy22]⟩
          hd4_adj (by simpa [d4, d3, d2, d1] using hyws)
          (hbd _ (by omega))
      have hblkA_eq : blkA = ((List.finRange n).filter fun z ↦
          ({(3, xp), (0, yp), (1, z)} : Finset _) ∈ G.edges).map fun z ↦
            (yp.val * n + z.val) + N_out * vFin.val := by simp [blkA, hj3]
      rw [← hblkA_eq] at h7 h8 hwsA hgeA
      refine ⟨sA, ⟨nA + 1, by omega, .branch_pos hc heA⟩, h7, h8, hwsA,
        fun a ha ↦ (hltA a ha).trans (hym_lt a ha),
        fun a ha ↦ (hgeA a ha).trans (hym_zero a (by rw [List.length_append] at ha; omega)),
        hfA⟩
    · have hj3_ne : j.val ≠ 3 := fun h ↦ hj3 (Fin.ext h)
      have hc : ¬Cond.Holds (.eq 13 21) d4 := by
        simp [Cond.holds_eq, d4, d3, d2, d1, hy21, hj3_ne]
      have hblkA_eq : blkA = [] := by simp [blkA, hj3]
      let sA := d4.set 0 (d4.regs 0)
      refine ⟨sA, ⟨1 + 2, by omega, .branch_neg hc Exec.copy⟩,
        by simp [sA, d4, d3, d2, d1, hblkA_eq, hy7],
        by simp [sA, d4, d3, d2, d1, hblkA_eq, hy8],
        by simpa [sA, d4, d3, d2, d1, hblkA_eq] using hyws,
        fun a ha ↦ hym_lt a ha,
        fun a ha ↦ by rw [hblkA_eq, List.append_nil] at ha; exact hym_zero a ha,
        fun r _ _ _ _ _ _ _ _ _ _ ↦ by by_cases h0 : r = 0 <;> simp [sA, h0]⟩
  let blkB : List ℕ :=
    if 1 ≤ j.val then
      ((List.finRange n).filter fun w' ↦
        ({(j - 1, w'), (j, xp), (j + 1, yp)} : Finset _) ∈ G.edges).map fun w' ↦
          ((j.val - 1) * (n * n) + (w'.val * n + xp.val)) + N_out * vFin.val
    else []
  have hblkB_len : blkB.length ≤ n := by
    dsimp only [blkB]; split_ifs
    · rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
    · simp
  have hsA_adj : ∀ u : Fin 3 → Fin (4 * n),
      sA.mem (baseTbl + listBaseCode (4 * n) (List.ofFn fun r : Fin 3 ↦ (u r).val)) =
        if (Finset.univ.image u) ∈ (toFinUniform G).edges then 1 else 0 := fun u ↦ by
    have hg_lt : listBaseCode (4 * n) (List.ofFn fun r : Fin 3 ↦ (u r).val) < (4 * n) ^ 3 := by
      have hlen : (List.ofFn fun r : Fin 3 ↦ (u r).val).length = 3 := List.length_ofFn
      conv => rhs; rw [← hlen]
      refine listBaseCode_lt_pow h4n_pos fun v' hv' ↦ ?_
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv'; exact (u r).isLt
    rw [hsA_lt _ (by omega)]
    exact href_adj u
  obtain ⟨sB, eBrB, hsB_7, hsB_8, hsB_ws, hsB_lt, hsB_zero, hsB_f⟩ :
      ∃ sB : Data 26,
        ExecWithin w (.branch (.lt 11 13) dvwBlockBCode (.op (.copy 0 0))) sA sB (35 * n + 5) ∧
        sB.regs 7 = outBase + 3 + 2 * (dvwPrefEdges G kv ++ blkA ++ blkB).length ∧
        sB.regs 8 = (dvwPrefEdges G kv ++ blkA ++ blkB).length ∧
        writeListAt sB.mem (outBase + 3)
          ((dvwPrefEdges G kv ++ blkA ++ blkB).flatMap (decodeBaseList N_out 2)) ∧
        (∀ a < outBase + 3, sB.mem a = refMem a) ∧
        (∀ a ≥ outBase + 3 + 2 * (dvwPrefEdges G kv ++ blkA ++ blkB).length, sB.mem a = 0) ∧
        ∀ r : Fin 26, r ≠ 7 → r ≠ 8 → r ≠ 12 → r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 20 →
          r ≠ 23 → r ≠ 24 → r ≠ 25 → sB.regs r = d4.regs r := by
    have hsA_11 : sA.regs 11 = 0 :=
      (hsA_f 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy11])
    have hsA_13 : sA.regs 13 = j.val :=
      (hsA_f 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1])
    by_cases hj1 : 1 ≤ j.val
    · have hc : Cond.Holds (.lt 11 13) sA := by
        simp [Cond.holds_lt, hsA_11, hsA_13]; omega
      obtain ⟨sB, ⟨nB, hnB, heB⟩, ⟨h7, h8, hwsB, hltB, hgeB⟩, hfB⟩ :=
        exec_dvwBlockB (w := w) hn G vFin j hj1 xp yp (dvwPrefEdges G kv ++ blkA) sA hbt_ob
          ⟨(hsA_f 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy0]),
           (hsA_f 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy2]),
           (hsA_f 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy3]),
           (hsA_f 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy4]),
           (hsA_f 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy5]),
           (hsA_f 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy6]),
           hsA_7, hsA_8,
           (hsA_f 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans
              (by simp [d4, d3, d2, d1, vFin, kv]),
           (hsA_f 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy10]),
           hsA_11, hsA_13,
           (hsA_f 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2]),
           (hsA_f 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4]),
           (hsA_f 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy21]),
           (hsA_f 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy22])⟩
          hsA_adj hsA_ws
          (hbd _ (by rw [List.length_append]; omega))
      have hblkB_eq : blkB = ((List.finRange n).filter fun w' ↦
          ({(j - 1, w'), (j, xp), (j + 1, yp)} : Finset _) ∈ G.edges).map fun w' ↦
            ((j.val - 1) * (n * n) + (w'.val * n + xp.val)) + N_out * vFin.val := by
        simp [blkB, hj1]
      rw [← hblkB_eq] at h7 h8 hwsB hgeB
      refine ⟨sB, ⟨nB + 1, by omega, .branch_pos hc heB⟩, h7, h8, hwsB,
        fun a ha ↦ (hltB a ha).trans (hsA_lt a ha),
        fun a ha ↦ (hgeB a ha).trans (hsA_zero a (by rw [List.length_append] at ha; omega)),
        fun r h7' h8' h12 h16 h17 h18 h20 h23 h24 h25 ↦
          (hfB r h7' h8' h12 h16 h17 h18 h20 h23 h24 h25).trans
            (hsA_f r h7' h8' h12 h16 h17 h18 h20 h23 h24 h25)⟩
    · have hc : ¬Cond.Holds (.lt 11 13) sA := by
        simp [Cond.holds_lt, hsA_11, hsA_13]; omega
      have hblkB_eq : blkB = [] := by simp [blkB, hj1]
      let sB := sA.set 0 (sA.regs 0)
      refine ⟨sB, ⟨1 + 2, by omega, .branch_neg hc Exec.copy⟩,
        by simp [sB, hblkB_eq, hsA_7], by simp [sB, hblkB_eq, hsA_8],
        by simpa [sB, hblkB_eq] using hsA_ws,
        fun a ha ↦ hsA_lt a ha,
        fun a ha ↦ by rw [hblkB_eq, List.append_nil] at ha; exact hsA_zero a ha,
        fun r h7' h8' h12 h16 h17 h18 h20 h23 h24 h25 ↦ by
          have : sB.regs r = sA.regs r := by by_cases h0 : r = 0 <;> simp [sB, h0]
          rw [this]; exact hsA_f r h7' h8' h12 h16 h17 h18 h20 h23 h24 h25⟩
  obtain ⟨sC, eBlkC, ⟨hsC_7, hsC_8, hsC_ws, hsC_lt, hsC_ge⟩, hsC_f⟩ :=
    exec_dvwBlockC (w := w) hn vFin j xp yp (dvwPrefEdges G kv ++ blkA ++ blkB) sB h4nn_ob
      ⟨(hsB_f 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy3]),
       (hsB_f 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy4]),
       hsB_7, hsB_8,
       (hsB_f 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, vFin, kv]),
       (hsB_f 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy10]),
       (hsB_f 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1]),
       (hsB_f 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2]),
       (hsB_f 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4])⟩
      hsB_ws
      (hbd _ (by rw [List.length_append, List.length_append]; omega))
  have hsC_9 : sC.regs 9 = kv :=
    (hsC_f 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hsB_f 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, kv]))
  have hsC_10 : sC.regs 10 = 1 :=
    (hsC_f 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((hsB_f 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans (by simp [d4, d3, d2, d1, hy10]))
  let z := sC.set 9 (kv + 1)
  have eIncV : ExecWithin w (.op (.bin .add 9 9 10)) sC z 1 := by
    simpa [z, BinOp.eval, hsC_9, hsC_10] using
      ExecWithin.bin (f := .add) (d := 9) (i := 9) (j := 10) (x := sC)
        (by simpa [BinOp.eval, hsC_9, hsC_10] using (hbd (kv + 1) (by omega)))
  have hpref_succ : dvwPrefEdges G (kv + 1) =
      dvwPrefEdges G kv ++ blkA ++ blkB ++
        (((List.finRange n).filter fun x' ↦ x'.val < xp.val).map fun x' ↦
          (j.val * (n * n) + (x'.val * n + yp.val)) + N_out * vFin.val) := by
    dsimp only [dvwPrefEdges]
    rw [finRange_take_succ hv_lt, List.flatMap_append, List.flatMap_singleton]
    dsimp only [dvwVChunk, blkA, blkB, p, j, xp, yp, N_out, vFin]
    simp only [List.append_assoc]
  have hz_keep : ∀ r : Fin 26, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 →
      r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 20 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
      z.regs r = y.regs r := fun r h7 h8 h9 h12 h13 h14 h15 h16 h17 h18 h20 h23 h24 h25 ↦ by
    simp only [z, Data.set_regs, Function.update_of_ne h9]
    rw [hsC_f r h7 h8 h17 h18 h20, hsB_f r h7 h8 h12 h16 h17 h18 h20 h23 h24 h25]
    simp [d4, d3, d2, d1, Function.update_of_ne h15, Function.update_of_ne h14,
      Function.update_of_ne h17, Function.update_of_ne h13]
  refine ⟨z, (eDec (eBrA.seq (eBrB.seq (eBlkC.seq eIncV)))).mono (by omega),
    ⟨Nat.succ_le_of_lt hv_lt,
      (hz_keep 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hy0,
      (hz_keep 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hy2,
      (hz_keep 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hy3,
      (hz_keep 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hy4,
      (hz_keep 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hy5,
      (hz_keep 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hy6,
      by simp [z, hpref_succ, hsC_7],
      by simp [z, hpref_succ, hsC_8],
      by simp [z],
      (hz_keep 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hy10,
      (hz_keep 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hy11,
      (hz_keep 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hy21,
      (hz_keep 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hy22,
      by simpa [z, hpref_succ] using hsC_ws,
      fun a ha ↦ (hsC_lt a ha).trans (hsB_lt a ha),
      fun a ha ↦ by
        simp only [z, Data.set_mem]
        rw [hpref_succ] at ha
        exact (hsC_ge a ha).trans (hsB_zero a (by rw [List.length_append] at ha; omega))⟩,
    by simp [z]⟩

private lemma exec_dvwReduceCode_zero {w : ℕ} (G : PartiteHypergraph 3 4 (Fin 0))
    (hfit : Fits w (350 * 0 ^ 3 + 30)) :
    let out := encodeSimpleGraph (dvwFinGraph G)
    ∃ y : Data 26,
      ExecWithin w dvwReduceCode (.init (encodePartiteHypergraph 0 G)) y
        (6000 * 0 ^ 3 + 200) ∧
      outputList y.mem (y.regs 6) = out ∧
      y.regs 6 + out.length + 1 ≤ y.regs 19 ∧
      y.regs 19 ≤ 350 * 0 ^ 3 + 30 ∧
      ∀ a, y.regs 19 ≤ a → y.mem a = 0 := by
  intro out
  let inp := encodePartiteHypergraph 0 G
  have hbd : ∀ v ≤ 350 * 0 ^ 3 + 30, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hf1 : Fits w 1 := hbd 1 (by omega)
  have hf2 : Fits w 2 := hbd 2 (by omega)
  let x0 : Data 26 := .init inp
  have hx0_m1 : x0.mem 1 = 0 := init_mem_encodePartiteHypergraph_one 0 G
  let p1 := x0.set 10 1
  let p2 := p1.set 11 0
  let p3 := p2.set 10 0
  have ePre : ∀ {tail : Code .standard 26} {z : Data 26} {tm : ℕ},
      ExecWithin w tail p3 z tm →
      ExecWithin w
        (.seq (.op (.const 10 1)) <|
         .seq (.op (.load 11 10)) <|
         .seq (.op (.const 10 0)) tail) x0 z (3 + tm) := by
    have e1 : ExecWithin (B := .standard) w (.op (.const 10 1)) x0 p1 1 := ExecWithin.const hf1
    have e2 : ExecWithin (B := .standard) w (.op (.load 11 10)) p1 p2 1 := by
      simpa [p2, p1, hx0_m1] using ExecWithin.load (B := .standard) (d := 11) (a := 10) (x := p1)
    have e3 : ExecWithin (B := .standard) w (.op (.const 10 0)) p2 p3 1 :=
      ExecWithin.const (fits_zero w)
    intro _ _ _ htail
    exact (e1.seq (e2.seq (e3.seq htail))).mono (by omega)
  have hm_in0 : (toFinUniform G).edges.card = 0 := by
    have := card_edges_le_pow (toFinUniform G); simpa using this
  have hinp_len0 : inp.length = 2 := by
    rw [show inp = encodeUniformHypergraph 0 (toFinUniform G) from rfl,
      length_encodeUniformHypergraph (by decide) 0 (toFinUniform G), hm_in0]
  have hx0_zero : ∀ a ≥ 4, x0.mem a = 0 := fun a ha ↦ by
    cases a with
    | zero => omega
    | succ a' =>
      change (Data.init inp : Data 26).mem (a' + 1) = 0
      simp [Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [hinp_len0]; omega : inp.length ≤ a')]
  have hm_out0 : (simpleGraphToUniform2 (dvwFinGraph G)).edges = ∅ := by
    ext e; simp only [Finset.notMem_empty, iff_false]; intro he
    have hc := (simpleGraphToUniform2 (dvwFinGraph G)).edge_card e he
    have : e = ∅ := Finset.eq_empty_of_forall_notMem fun v _ ↦ Fin.elim0 v
    rw [this] at hc; simp at hc
  have hout_eq : out = [0, 0] := by
    dsimp only [out]; rw [encodeSimpleGraph_eq, encodeUniformHypergraph_empty _ _ hm_out0]
  have hc_pos : Cond.Holds (.eq 11 10) p3 := by simp [Cond.holds_eq, p3, p2]
  let z0a := p3.set 10 1
  let z0b := z0a.set 11 0
  let z1 := z0b.set 6 10
  let z2 := z1.set 17 2
  let z3 := z2.write 10 2
  let z4 := z3.set 7 11
  let z5 := z4.write 11 0
  let z6 := z5.set 7 12
  let z7 := z6.write 12 0
  let y := z7.set 19 14
  have ez0a : ExecWithin (B := .standard) w (.op (.const 10 1)) p3 z0a 1 := ExecWithin.const hf1
  have ez0b : ExecWithin (B := .standard) w (.op (.const 11 0)) z0a z0b 1 :=
    ExecWithin.const (fits_zero w)
  have ez1 : ExecWithin (B := .standard) w (.op (.const 6 10)) z0b z1 1 :=
    ExecWithin.const (hbd 10 (by omega))
  have ez2 : ExecWithin (B := .standard) w (.op (.const 17 2)) z1 z2 1 := ExecWithin.const hf2
  have ez3 : ExecWithin (B := .standard) w (.op (.store 6 17)) z2 z3 1 := ExecWithin.store
  have ez4 : ExecWithin w (.op (.bin .add 7 6 10)) z3 z4 1 :=
    ExecWithin.bin (f := .add) (hbd 11 (by omega))
  have ez5 : ExecWithin (B := .standard) w (.op (.store 7 11)) z4 z5 1 := ExecWithin.store
  have ez6 : ExecWithin w (.op (.bin .add 7 7 10)) z5 z6 1 :=
    ExecWithin.bin (f := .add) (hbd 12 (by omega))
  have ez7 : ExecWithin (B := .standard) w (.op (.store 7 11)) z6 z7 1 := ExecWithin.store
  have ez8 : ExecWithin (B := .standard) w (.op (.const 19 14)) z7 y 1 :=
    ExecWithin.const (hbd 14 (by omega))
  obtain ⟨nZ, hnZ, heZ⟩ :=
    ez0a.seq (ez0b.seq (ez1.seq (ez2.seq (ez3.seq (ez4.seq (ez5.seq (ez6.seq
      (ez7.seq ez8))))))))
  refine ⟨y, (ePre ⟨nZ + 1, le_rfl, .branch_pos hc_pos heZ⟩).mono (by omega), ?_, ?_, ?_,
    fun a ha ↦ ?_⟩
  · rw [hout_eq]
    refine outputList_eq_iff.mpr ⟨by simp [y, z7, z6, z5, z4, z3, z2, z1], fun i ↦ ?_⟩
    fin_cases i <;> simp [Block.read, y, z7, z6, z5, z4, z3, z2, z1]
  · simp [y, z7, z6, z5, z4, z3, z2, z1, hout_eq]
  · simp [y]
  · simp only [y, Data.set_regs, Function.update_self] at ha
    simp only [y, z7, z6, z5, z4, z3, z2, z1, z0b, z0a, p3, p2, p1, Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hx0_zero a (by omega)

/-- Execution certificate for `dvwReduceCode`: maps `encodePartiteHypergraph n G` to
`encodeSimpleGraph (dvwFinGraph G)` in `O(n^3)` instructions and `O(n^3)` memory. -/
theorem exec_dvwReduceCode {n w : ℕ} (G : PartiteHypergraph 3 4 (Fin n))
    (hfit : Fits w (350 * n ^ 3 + 30)) :
    let out := encodeSimpleGraph (dvwFinGraph G)
    ∃ y : Data 26,
      ExecWithin w dvwReduceCode (.init (encodePartiteHypergraph n G)) y
        (6000 * n ^ 3 + 200) ∧
      outputList y.mem (y.regs 6) = out ∧
      y.regs 6 + out.length + 1 ≤ y.regs 19 ∧
      y.regs 19 ≤ 350 * n ^ 3 + 30 ∧
      ∀ a, y.regs 19 ≤ a → y.mem a = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; exact exec_dvwReduceCode_zero G hfit
  · intro out
    let inp := encodePartiteHypergraph n G
    have hbd : ∀ v ≤ 350 * n ^ 3 + 30, Fits w v := fun _ hv ↦ hfit.of_le hv
    have hf1 : Fits w 1 := hbd 1 (by omega)
    have hf2 : Fits w 2 := hbd 2 (by omega)
    have hf3 : Fits w 3 := hbd 3 (by omega)
    have hf4 : Fits w 4 := hbd 4 (by omega)
    let x0 : Data 26 := .init inp
    have hx0_m1 : x0.mem 1 = 4 * n := init_mem_encodePartiteHypergraph_one n G
    let p1 := x0.set 10 1
    let p2 := p1.set 11 (4 * n)
    let p3 := p2.set 10 0
    have ePre : ∀ {tail : Code .standard 26} {z : Data 26} {tm : ℕ},
        ExecWithin w tail p3 z tm →
        ExecWithin w
          (.seq (.op (.const 10 1)) <|
           .seq (.op (.load 11 10)) <|
           .seq (.op (.const 10 0)) tail) x0 z (3 + tm) := by
      have e1 : ExecWithin (B := .standard) w (.op (.const 10 1)) x0 p1 1 := ExecWithin.const hf1
      have e2 : ExecWithin (B := .standard) w (.op (.load 11 10)) p1 p2 1 := by
        simpa [p2, p1, hx0_m1] using ExecWithin.load (B := .standard) (d := 11) (a := 10) (x := p1)
      have e3 : ExecWithin (B := .standard) w (.op (.const 10 0)) p2 p3 1 :=
        ExecWithin.const (fits_zero w)
      intro _ _ _ htail
      exact (e1.seq (e2.seq (e3.seq htail))).mono (by omega)
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have h4n_pos : 0 < 4 * n := by omega
    have hc_neg : ¬Cond.Holds (.eq 11 10) p3 := by simp [Cond.holds_eq, p3, p2, hn0]
    let m_in := (toFinUniform G).edges.card
    have hm_in_le : m_in ≤ 64 * n ^ 3 := by
      calc m_in ≤ (4 * n) ^ 3 := card_edges_le_pow (toFinUniform G)
        _ = 64 * n ^ 3 := by ring
    let baseTbl := 6 + 3 * m_in
    let outBase := baseTbl + (4 * n) ^ 3 + 4
    have houtBase_le : outBase ≤ 256 * n ^ 3 + 10 := by
      have : (4 * n) ^ 3 = 64 * n ^ 3 := by ring
      dsimp only [outBase, baseTbl]; omega
    have hbt_ob : baseTbl + (4 * n) ^ 3 ≤ outBase := by dsimp only [outBase]; omega
    have h4nn_ob : 4 * (n * n) ≤ outBase := by
      have h1 : 4 * (n * n) ≤ 4 * (n * n) * n := Nat.le_mul_of_pos_right _ hn
      have h2 : 4 * (n * n) * n ≤ (4 * n) ^ 3 := by
        have : (4 * n) ^ 3 = 64 * (n * n * n) := by ring
        have : 4 * (n * n) * n = 4 * (n * n * n) := by ring
        omega
      dsimp only [outBase]; omega
    have hp3_clr : p3.set 11 0 = x0 := by
      ext r
      · dsimp only [p3, p2, p1, Data.set_regs]
        by_cases h11 : r = 11
        · subst h11; simp [x0]
        · by_cases h10 : r = 10
          · subst h10; simp [x0]
          · simp [Function.update_of_ne h11, Function.update_of_ne h10]
      · rfl
    have eClr11 : ExecWithin (B := .standard) w (.op (.const 11 0)) p3 x0 1 := by
      rw [← hp3_clr]; exact ExecWithin.const (fits_zero w)
    obtain ⟨q0, heLoadX0, hq0_0, _, hq0_2, _, hq0_6, hq0_10, hq0_11, hq0_zero, hq0_adj⟩ :=
      exec_adjTableLoadCode (h := 3) (N := 4 * n) (w := w) (by decide) h4n_pos (toFinUniform G)
        (hbd _ (by have : (4 * n) ^ 3 = 64 * n ^ 3 := by ring
                   omega))
    let q0_26 : Data 26 := q0
    have hq0_0' : q0_26.regs 0 = 4 * n := hq0_0
    have hq0_2' : q0_26.regs 2 = baseTbl := hq0_2
    have hq0_6' : q0_26.regs 6 = outBase := hq0_6
    have hq0_10' : q0_26.regs 10 = 1 := hq0_10
    have hq0_11' : q0_26.regs 11 = 0 := hq0_11
    let N_out := 4 * (n * n)
    have hnn_le_Nout : n * n ≤ N_out := by dsimp only [N_out]; omega
    have hn_le_nn : n ≤ n * n := Nat.le_mul_of_pos_right n hn
    have hN_out_le : N_out ≤ 4 * n ^ 3 := by
      dsimp only [N_out]
      calc 4 * (n * n) ≤ 4 * (n * n) * n := Nat.le_mul_of_pos_right _ hn
        _ = 4 * n ^ 3 := by ring
    obtain ⟨q8, eP2Set, hq8_0, hq8_2, hq8_3, hq8_4, hq8_5, hq8_6, hq8_7, hq8_8, hq8_9, hq8_10,
      hq8_11, hq8_21, hq8_22, hq8_mem⟩ :
        ∃ q8 : Data 26,
          (∀ {tail : Code .standard 26} {z : Data 26} {tm : ℕ},
            ExecWithin w tail q8 z tm →
            ExecWithin w
              (.seq (.op (.const 21 3)) <|
               .seq (.op (.const 22 4)) <|
               .seq (.op (.bin .div 3 0 22)) <|
               .seq (.op (.bin .mul 4 3 3)) <|
               .seq (.op (.bin .mul 5 22 4)) <|
               .seq (.op (.bin .add 7 6 21)) <|
               .seq (.op (.const 8 0)) <|
               .seq (.op (.const 9 0)) tail) q0_26 z (8 + tm)) ∧
          q8.regs 0 = 4 * n ∧ q8.regs 2 = baseTbl ∧ q8.regs 3 = n ∧ q8.regs 4 = n * n ∧
          q8.regs 5 = N_out ∧ q8.regs 6 = outBase ∧ q8.regs 7 = outBase + 3 ∧
          q8.regs 8 = 0 ∧ q8.regs 9 = 0 ∧ q8.regs 10 = 1 ∧ q8.regs 11 = 0 ∧
          q8.regs 21 = 3 ∧ q8.regs 22 = 4 ∧ q8.mem = q0_26.mem := by
      let a1 := q0_26.set 21 3
      let a2 := a1.set 22 4
      let a3 := a2.set 3 n
      let a4 := a3.set 4 (n * n)
      let a5 := a4.set 5 N_out
      let a6 := a5.set 7 (outBase + 3)
      let a7 := a6.set 8 0
      let a8 := a7.set 9 0
      have e1 : ExecWithin (B := .standard) w (.op (.const 21 3)) q0_26 a1 1 := ExecWithin.const hf3
      have e2 : ExecWithin (B := .standard) w (.op (.const 22 4)) a1 a2 1 := ExecWithin.const hf4
      have hdiv4 : (4 * n) / 4 = n := Nat.mul_div_right n (by decide)
      have e3 : ExecWithin w (.op (.bin .div 3 0 22)) a2 a3 1 := by
        have hev : BinOp.div.eval (a2.regs 0) (a2.regs 22) = n := by
          simp [a2, a1, BinOp.eval, hq0_0', hdiv4]
        have hf : Fits w (BinOp.div.eval (a2.regs 0) (a2.regs 22)) := by
          rw [hev]; exact hbd n (by omega)
        simpa only [a3, hev] using (ExecWithin.bin hf : ExecWithin w _ a2 _ 1)
      have e4 : ExecWithin w (.op (.bin .mul 4 3 3)) a3 a4 1 := by
        simpa [a4, a3, BinOp.eval] using
          ExecWithin.bin (f := .mul) (d := 4) (i := 3) (j := 3) (x := a3)
            (by simpa [a3, BinOp.eval] using (hbd (n * n) (by omega)))
      have e5 : ExecWithin w (.op (.bin .mul 5 22 4)) a4 a5 1 := by
        simpa [a5, a4, a3, a2, BinOp.eval, N_out] using
          ExecWithin.bin (f := .mul) (d := 5) (i := 22) (j := 4) (x := a4)
            (by simpa [a4, a3, a2, BinOp.eval] using (hbd N_out (by omega)))
      have e6 : ExecWithin w (.op (.bin .add 7 6 21)) a5 a6 1 := by
        have hev : BinOp.add.eval (a5.regs 6) (a5.regs 21) = outBase + 3 := by
          simp [a5, a4, a3, a2, a1, BinOp.eval, hq0_6']
        have hf : Fits w (BinOp.add.eval (a5.regs 6) (a5.regs 21)) := by
          rw [hev]; exact hbd (outBase + 3) (by omega)
        simpa only [a6, hev] using (ExecWithin.bin hf : ExecWithin w _ a5 _ 1)
      have e7 : ExecWithin (B := .standard) w (.op (.const 8 0)) a6 a7 1 :=
        ExecWithin.const (fits_zero w)
      have e8 : ExecWithin (B := .standard) w (.op (.const 9 0)) a7 a8 1 :=
        ExecWithin.const (fits_zero w)
      refine ⟨a8,
        fun htail ↦
          (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq htail)))))))).mono
            (by omega),
        by dsimp only [a8, a7, a6, a5, a4, a3, a2, a1, Data.set_regs]; simp [hq0_0'],
        by dsimp only [a8, a7, a6, a5, a4, a3, a2, a1, Data.set_regs]; simp [hq0_2'],
        by dsimp only [a8, a7, a6, a5, a4, a3, Data.set_regs]; simp,
        by dsimp only [a8, a7, a6, a5, a4, Data.set_regs]; simp,
        by dsimp only [a8, a7, a6, a5, Data.set_regs]; simp,
        by dsimp only [a8, a7, a6, a5, a4, a3, a2, a1, Data.set_regs]; simp [hq0_6'],
        by dsimp only [a8, a7, a6, Data.set_regs]; simp,
        by dsimp only [a8, a7, Data.set_regs]; simp,
        rfl,
        by dsimp only [a8, a7, a6, a5, a4, a3, a2, a1, Data.set_regs]; simp [hq0_10'],
        by dsimp only [a8, a7, a6, a5, a4, a3, a2, a1, Data.set_regs]; simp [hq0_11'],
        by dsimp only [a8, a7, a6, a5, a4, a3, a2, a1, Data.set_regs]; simp,
        by dsimp only [a8, a7, a6, a5, a4, a3, a2, Data.set_regs]; simp,
        rfl⟩
    have hVInit : dvwVInv G baseTbl outBase q0_26.mem 0 q8 := by
      have hp0 : dvwPrefEdges G 0 = [] := by simp [dvwPrefEdges]
      refine ⟨Nat.zero_le _, hq8_0, hq8_2, hq8_3, hq8_4, hq8_5, hq8_6,
        by simp [hp0, hq8_7], by simp [hp0, hq8_8], hq8_9, hq8_10, hq8_11, hq8_21, hq8_22,
        fun idx ↦ Fin.elim0 (idx.cast (by rw [hp0]; rfl)),
        fun _ _ ↦ hq8_mem ▸ rfl, fun a ha ↦ ?_⟩
      rw [hq8_mem]
      exact hq0_zero a (by omega)
    obtain ⟨vEnd, eVLoop, hVEnd, _⟩ := ExecWithin.loop_count (dvwVInv G baseTbl outBase q0_26.mem)
      (fun _ hy ↦ hy.2.2.2.2.2.1)
      (exec_dvwVBody hn G q0_26.mem houtBase_le hbt_ob h4nn_ob hq0_adj hbd)
      (by rw [hq8_9]; exact Nat.zero_le _) (hq8_9.symm ▸ hVInit)
    have hpref_all : dvwPrefEdges G N_out = dvwCandidateEdges n G := by
      dsimp only [dvwPrefEdges, N_out]
      rw [List.take_of_length_le (by simp)]
      rfl
    dsimp only [dvwVInv] at hVEnd
    rw [hpref_all] at hVEnd
    obtain ⟨_, _, _, _, _, hv5, hv6, hv7, hv8, _, hv10, _, _, _, hvws, _, hv_zero⟩ := hVEnd
    obtain ⟨m_out, hm_out_def⟩ : ∃ m_out, (dvwCandidateEdges n G).length = m_out := ⟨_, rfl⟩
    have hm_out_le : m_out ≤ 12 * n ^ 3 := by
      rw [← hm_out_def, ← hpref_all]
      exact (dvwPrefEdges_length_le G N_out le_rfl).trans_eq (by dsimp only [N_out]; ring)
    obtain ⟨y, eFin, hy6, hy19, hym⟩ :
        ∃ y : Data 26,
          ExecWithin w
            (.seq (.op (.bin .add 17 6 10)) <|
             .seq (.op (.store 17 5)) <|
             .seq (.op (.bin .add 17 17 10)) <|
             .seq (.op (.store 17 8)) <|
             .seq (.op (.const 18 2)) <|
             .seq (.op (.bin .mul 17 18 8)) <|
             .seq (.op (.bin .add 17 18 17)) <|
             .seq (.op (.store 6 17)) <|
             .op (.bin .add 19 7 18)) vEnd y 9 ∧
          y.regs 6 = outBase ∧
          y.regs 19 = outBase + 3 + 2 * m_out + 2 ∧
          y.mem =
            Function.update
              (Function.update (Function.update vEnd.mem (outBase + 1) N_out) (outBase + 2) m_out)
              outBase (2 + 2 * m_out) := by
      let f1 := vEnd.set 17 (outBase + 1)
      let f2 := f1.write (outBase + 1) N_out
      let f3 := f2.set 17 (outBase + 2)
      let f4 := f3.write (outBase + 2) m_out
      let f5 := f4.set 18 2
      let f6 := f5.set 17 (2 * m_out)
      let f7 := f6.set 17 (2 + 2 * m_out)
      let f8 := f7.write outBase (2 + 2 * m_out)
      let y0 := f8.set 19 (outBase + 3 + 2 * m_out + 2)
      have ef1 : ExecWithin w (.op (.bin .add 17 6 10)) vEnd f1 1 := by
        have hev : BinOp.add.eval (vEnd.regs 6) (vEnd.regs 10) = outBase + 1 := by
          rw [BinOp.eval, hv6, hv10]
        have hf : Fits w (BinOp.add.eval (vEnd.regs 6) (vEnd.regs 10)) := by
          rw [hev]; exact hbd (outBase + 1) (by omega)
        simpa only [f1, hev] using (ExecWithin.bin hf : ExecWithin w _ vEnd _ 1)
      have ef2 : ExecWithin (B := .standard) w (.op (.store 17 5)) f1 f2 1 := by
        have h17 : f1.regs 17 = outBase + 1 := by simp [f1]
        have h5 : f1.regs 5 = N_out := by simp [f1, hv5, N_out]
        rw [show f2 = f1.write (f1.regs 17) (f1.regs 5) by rw [h17, h5]]
        exact ExecWithin.store
      have ef3 : ExecWithin w (.op (.bin .add 17 17 10)) f2 f3 1 := by
        have hev : BinOp.add.eval (f2.regs 17) (f2.regs 10) = outBase + 2 := by
          dsimp only [f2, f1, Data.write_regs, Data.set_regs]; simp [hv10]
        have hf : Fits w (BinOp.add.eval (f2.regs 17) (f2.regs 10)) := by
          rw [hev]; exact hbd (outBase + 2) (by omega)
        simpa only [f3, hev] using (ExecWithin.bin hf : ExecWithin w _ f2 _ 1)
      have ef4 : ExecWithin (B := .standard) w (.op (.store 17 8)) f3 f4 1 := by
        have h17 : f3.regs 17 = outBase + 2 := by simp [f3]
        have h8 : f3.regs 8 = m_out := by
          dsimp only [f3, f2, f1, Data.write_regs, Data.set_regs]; simp [hv8, hm_out_def]
        rw [show f4 = f3.write (f3.regs 17) (f3.regs 8) by rw [h17, h8]]
        exact ExecWithin.store
      have ef5 : ExecWithin (B := .standard) w (.op (.const 18 2)) f4 f5 1 := ExecWithin.const hf2
      have ef6 : ExecWithin w (.op (.bin .mul 17 18 8)) f5 f6 1 := by
        have hev : BinOp.mul.eval (f5.regs 18) (f5.regs 8) = 2 * m_out := by
          dsimp only [f5, f4, f3, f2, f1, Data.write_regs, Data.set_regs]; simp [hv8, hm_out_def]
        have hf : Fits w (BinOp.mul.eval (f5.regs 18) (f5.regs 8)) := by
          rw [hev]; exact hbd (2 * m_out) (by omega)
        simpa only [f6, hev] using (ExecWithin.bin hf : ExecWithin w _ f5 _ 1)
      have ef7 : ExecWithin w (.op (.bin .add 17 18 17)) f6 f7 1 := by
        have hev : BinOp.add.eval (f6.regs 18) (f6.regs 17) = 2 + 2 * m_out := by
          dsimp only [f6, f5, Data.set_regs]; simp
        have hf : Fits w (BinOp.add.eval (f6.regs 18) (f6.regs 17)) := by
          rw [hev]; exact hbd (2 + 2 * m_out) (by omega)
        simpa only [f7, hev] using (ExecWithin.bin hf : ExecWithin w _ f6 _ 1)
      have ef8 : ExecWithin (B := .standard) w (.op (.store 6 17)) f7 f8 1 := by
        have h6 : f7.regs 6 = outBase := by
          dsimp only [f7, f6, f5, f4, f3, f2, f1, Data.write_regs, Data.set_regs]; simp [hv6]
        have h17 : f7.regs 17 = 2 + 2 * m_out := by simp [f7]
        rw [show f8 = f7.write (f7.regs 6) (f7.regs 17) by rw [h6, h17]]
        exact ExecWithin.store
      have ef9 : ExecWithin w (.op (.bin .add 19 7 18)) f8 y0 1 := by
        have hev : BinOp.add.eval (f8.regs 7) (f8.regs 18) = outBase + 3 + 2 * m_out + 2 := by
          dsimp only [f8, f7, f6, f5, f4, f3, f2, f1, Data.write_regs, Data.set_regs]
          simp [hv7, hm_out_def]
        have hf : Fits w (BinOp.add.eval (f8.regs 7) (f8.regs 18)) := by
          rw [hev]; exact hbd (outBase + 3 + 2 * m_out + 2) (by omega)
        simpa only [y0, hev] using (ExecWithin.bin hf : ExecWithin w _ f8 _ 1)
      exact ⟨y0,
        (ef1.seq (ef2.seq (ef3.seq (ef4.seq (ef5.seq (ef6.seq (ef7.seq (ef8.seq ef9)))))))).mono
          (by decide),
        by dsimp only [y0, f8, f7, f6, f5, f4, f3, f2, f1, Data.write_regs, Data.set_regs]
           simp [hv6],
        by simp [y0],
        by dsimp only [y0, f8, f7, f6, f5, f4, f3, f2, f1, Data.set_mem, Data.write_mem]⟩
    obtain ⟨nPos, hnPos, hePos⟩ := eClr11.seq (heLoadX0.seq (eP2Set (eVLoop.seq eFin)))
    have htime_tot : 3 + (nPos + 2) ≤ 6000 * n ^ 3 + 200 := by
      have h1 : (12 + 3 * 3 + (2 * 3 + 4) * Nat.factorial 3) = 81 := by decide
      rw [h1, hq8_9] at hnPos
      have h2 : 81 * (m_in + 1) ≤ 81 * (64 * n ^ 3 + 1) :=
        Nat.mul_le_mul_left 81 (by omega)
      have hn2_le : n * n ≤ n ^ 3 := by
        calc n * n = n ^ 2 := (sq n).symm
          _ ≤ n ^ 3 := Nat.pow_le_pow_right hn (by decide)
      have h3 : (4 * (n * n) - 0) * (80 * n + 25 + 2) ≤ 428 * n ^ 3 := by
        rw [Nat.sub_zero]
        calc 4 * (n * n) * (80 * n + 25 + 2)
            = 320 * n ^ 3 + 108 * (n * n) := by ring
          _ ≤ 320 * n ^ 3 + 108 * n ^ 3 := Nat.add_le_add_left (Nat.mul_le_mul_left 108 hn2_le) _
          _ = 428 * n ^ 3 := by ring
      dsimp only [m_in] at h2
      omega
    have hcodes_eq :
        (((simpleGraphToUniform2 (dvwFinGraph G)).edges.image fun e ↦
          listBaseCode N_out (edgeSortedList e)).sort (· ≤ ·)) =
        dvwCandidateEdges n G := sortedCodes_dvwFinGraph_eq n G
    have hm_out_card : (simpleGraphToUniform2 (dvwFinGraph G)).edges.card = m_out := by
      have hlen := congrArg List.length hcodes_eq
      rw [Finset.length_sort,
        card_image_edgeCode (by decide : 1 ≤ 2) N_out (simpleGraphToUniform2 (dvwFinGraph G)),
        hm_out_def] at hlen
      exact hlen
    have hout_eq : out =
        [N_out, m_out] ++ (dvwCandidateEdges n G).flatMap (decodeBaseList N_out 2) := by
      dsimp only [out]; rw [encodeSimpleGraph_eq, encodeUniformHypergraph_eq]
      rw [hm_out_card, hcodes_eq]
    have hout_len : out.length = 2 + 2 * m_out := by
      rw [hout_eq, List.length_append, List.length_cons, List.length_cons, List.length_nil,
        flatMap_decode2_length, hm_out_def]
    obtain ⟨ob, hob⟩ : ∃ ob, outBase = ob := ⟨_, rfl⟩
    rw [hob] at hy6 hy19 hym hvws hv_zero houtBase_le
    refine ⟨y, (ePre ⟨nPos + 2, le_rfl, .branch_neg hc_neg hePos⟩).mono htime_tot,
      ?_, ?_, ?_, fun a ha ↦ ?_⟩
    · rw [hy6]
      refine outputList_eq_iff.mpr ⟨by rw [hym, Function.update_self, hout_len], fun i ↦ ?_⟩
      have hi_lt : i.val < 2 + 2 * m_out := by rw [← hout_len]; exact i.isLt
      change y.mem (ob + 1 + i.val) = out[i.val]
      by_cases hi0 : i.val = 0
      · have haddr : ob + 1 + i.val = ob + 1 := by omega
        rw [haddr, hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
        simp [hout_eq, hi0]
      · by_cases hi1 : i.val = 1
        · have haddr : ob + 1 + i.val = ob + 2 := by omega
          rw [haddr, hym, Function.update_of_ne (by omega), Function.update_self]
          simp [hout_eq, hi1]
        · have hi_ge2 : 2 ≤ i.val := by omega
          let k := i.val - 2
          have hk_lt : k < ((dvwCandidateEdges n G).flatMap (decodeBaseList N_out 2)).length := by
            rw [flatMap_decode2_length, hm_out_def]; omega
          have haddr : ob + 1 + i.val = ob + 3 + k := by omega
          rw [haddr, hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), hvws ⟨k, hk_lt⟩]
          simp only [hout_eq]
          rw [List.getElem_append_right (by simp; omega)]
          simp [k, N_out]
    · rw [hy6, hy19, hout_len]; omega
    · rw [hy19]; omega
    · rw [hy19] at ha
      have ha_gt : ob + 2 < a := by omega
      have hne1 : a ≠ ob := Nat.ne_of_gt (by omega)
      have hne2 : a ≠ ob + 2 := Nat.ne_of_gt ha_gt
      have hne3 : a ≠ ob + 1 := Nat.ne_of_gt (by omega)
      rw [hym, Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_of_ne hne3]
      rw [hm_out_def] at hv_zero
      exact hv_zero a (Nat.le_of_succ_le (by omega))

/-! ### 2. Regular Graph Instances and Theorem 5.1 (`article.tex:972–1007`) -/

/-- Bundled regular simple graph instance `(N, deg, G, decAdj, isRegular)`. -/
structure RegularGraphInstance where
  /-- Number of vertices `N`. -/
  N : ℕ
  /-- Regularity degree `d`. -/
  deg : ℕ
  /-- Simple graph on `Fin N`. -/
  graph : SimpleGraph (Fin N)
  /-- Decidable adjacency relation on `graph`. -/
  decAdj : DecidableRel graph.Adj
  /-- Proof that `graph` is `deg`-regular. -/
  isRegular : @SimpleGraph.IsRegularOfDegree _ graph _ deg

/-- Bundled regular simple graph instance of degree `≤ C_deg * √N` (`article.tex:975`). -/
structure RegularSqrtGraphInstance (C_deg : ℝ) where
  /-- Number of vertices `N`. -/
  N : ℕ
  /-- Regularity degree `d`. -/
  deg : ℕ
  /-- Simple graph on `Fin N`. -/
  graph : SimpleGraph (Fin N)
  /-- Decidable adjacency relation on `graph`. -/
  decAdj : DecidableRel graph.Adj
  /-- Proof that `graph` is `deg`-regular. -/
  isRegular : @SimpleGraph.IsRegularOfDegree _ graph _ deg
  /-- Upper bound `d ≤ C_deg * √N`. -/
  deg_le_sqrt : (deg : ℝ) ≤ C_deg * Real.sqrt (N : ℝ)

/-- Induced `4`-cycle detection in regular `N`-node graphs on `Cslib.WordRAM` at rate `γ`. -/
def RegularInducedFourCycleAtRate (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R)
    (time : RegularGraphInstance → ℕ → ℕ) (K : ℕ),
    0 < kW ∧ 0 < K ∧
    p.DecidesInTime (fun _ x ↦ @encodeSimpleGraph x.N x.graph x.decAdj)
      {x | x.graph.HasInducedCycle 4} time
      (fun x w ↦ logWidth kW (x.N + 3) ≤ w) ∧
    ∀ (x : RegularGraphInstance) (w : ℕ),
      1 ≤ x.N → logWidth kW (x.N + 3) ≤ w →
      (time x w : ℝ) ≤ (K : ℝ) * (x.N : ℝ) ^ γ

/-- Induced `4`-cycle detection in regular `N`-node graphs of degree `≤ C_deg * √N` on
`Cslib.WordRAM` at rate `γ`. -/
def RegularSqrtInducedFourCycleAtRate (C_deg : ℝ) (γ : ℝ) : Prop :=
  ∃ (kW R : ℕ) (p : Program .standard R)
    (time : RegularSqrtGraphInstance C_deg → ℕ → ℕ) (K : ℕ),
    0 < kW ∧ 0 < K ∧
    p.DecidesInTime (fun _ x ↦ @encodeSimpleGraph x.N x.graph x.decAdj)
      {x | x.graph.HasInducedCycle 4} time
      (fun x w ↦ logWidth kW (x.N + 3) ≤ w) ∧
    ∀ (x : RegularSqrtGraphInstance C_deg) (w : ℕ),
      1 ≤ x.N → logWidth kW (x.N + 3) ≤ w →
      (time x w : ℝ) ≤ (K : ℝ) * (x.N : ℝ) ^ γ

/-- Monotonicity of `RegularSqrtInducedFourCycleAtRate` in `γ`. -/
theorem RegularSqrtInducedFourCycleAtRate.mono {C_deg γ₁ γ₂ : ℝ}
    (H : RegularSqrtInducedFourCycleAtRate C_deg γ₁) (hle : γ₁ ≤ γ₂) :
    RegularSqrtInducedFourCycleAtRate C_deg γ₂ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := H
  refine ⟨kW, R, p, time, K, hkW, hK, hp, fun x w hN hw ↦ (hb x w hN hw).trans ?_⟩
  gcongr; exact_mod_cast hN

/-- Every `RegularInducedFourCycleAtRate γ` solver restricts directly to
`RegularSqrtInducedFourCycleAtRate C_deg γ`. -/
theorem RegularInducedFourCycleAtRate.toSqrt (C_deg : ℝ) {γ : ℝ}
    (H : RegularInducedFourCycleAtRate γ) :
    RegularSqrtInducedFourCycleAtRate C_deg γ := by
  obtain ⟨kW, R, p, time, K, hkW, hK, hp, hb⟩ := H
  let forget (x : RegularSqrtGraphInstance C_deg) : RegularGraphInstance :=
    ⟨x.N, x.deg, x.graph, x.decAdj, x.isRegular⟩
  refine ⟨kW, R, p, fun x w ↦ time (forget x) w, K, hkW, hK,
    fun x w hw hfit ↦ hp (forget x) w hw hfit,
    fun x w hN hw ↦ hb (forget x) w hN hw⟩

/-- Core Word-RAM DVW reduction: for `(3 / 2 : ℝ) ≤ C_deg` and `(3 / 2 : ℝ) ≤ γ`, an `O(N^γ)`
solver for `RegularSqrtInducedFourCycleAtRate C_deg γ` yields an `O(n^{2 * γ})` solver for
`RegularPartiteHypercliqueAtRate 3 4 (2 * γ)`. -/
theorem RegularSqrtInducedFourCycleAtRate.toRegularPartiteHyperclique {C_deg γ : ℝ}
    (hC : (3 / 2 : ℝ) ≤ C_deg) (hγ : (3 / 2 : ℝ) ≤ γ)
    (H : RegularSqrtInducedFourCycleAtRate C_deg γ) :
    RegularPartiteHypercliqueAtRate 3 4 (2 * γ) := by
  obtain ⟨kW_sub, r_sub, p_sub, time_sub, K_sub, hkW_sub, hK_sub, hp_sub, hb_sub⟩ := H
  let R := max 26 r_sub
  have hR7 : 7 ≤ R := by dsimp [R]; omega
  have hr_le : r_sub ≤ R := le_max_right _ _
  have h26_le : 26 ≤ R := le_max_left _ _
  let red : Code .standard R := dvwReduceCode.rename (Fin.castLE h26_le)
  let fullProg := composeCleanProg hR7 hr_le red ⟨6, by omega⟩ ⟨19, by omega⟩ p_sub
  let dvwInst (x : RegularPartiteHypercliqueInstance 3 4) : RegularSqrtGraphInstance C_deg :=
    { N := 4 * (x.n * x.n)
      deg := if x.n = 0 then 0 else (x.n - 1) + x.lam
      graph := dvwFinGraph x.graph
      decAdj := instDecidableRelDvwFinGraphAdj x.graph
      isRegular := by
        split_ifs with h0
        · intro v; rw [h0] at v; exact Fin.elim0 v
        · exact dvwFinGraph_isRegularOfDegree (Nat.pos_of_ne_zero h0) x.isRegular
      deg_le_sqrt := by
        split_ifs with h0
        · simp [h0]
        · exact dvwFinGraph_degree_le_sqrt (Nat.pos_of_ne_zero h0) x.isRegular hC }
  have hdvw_encode : ∀ x : RegularPartiteHypercliqueInstance 3 4,
      @encodeSimpleGraph (dvwInst x).N (dvwInst x).graph (dvwInst x).decAdj =
        encodeSimpleGraph (dvwFinGraph x.graph) := fun _ ↦ rfl
  have hdvw_cycle_iff : ∀ x : RegularPartiteHypercliqueInstance 3 4,
      (dvwInst x).graph.HasInducedCycle 4 ↔ x.graph.HasPartiteClique :=
    fun x ↦ hasInducedCycle_four_dvwFinGraph_iff x.graph
  let kW := max 10 (2 * kW_sub + 4)
  have hkW_pos : 0 < kW := by dsimp [kW]; omega
  let totalTime (x : RegularPartiteHypercliqueInstance 3 4) (w : ℕ) : ℕ :=
    (6000 * x.n ^ 3 + 200) + 12 * (350 * x.n ^ 3 + 30) + R + 13 + time_sub (dvwInst x) w
  have hexec_pipe : ∀ (x : RegularPartiteHypercliqueInstance 3 4) (w v : ℕ),
      logWidth kW (4 * x.n + 3) ≤ w →
      (∃ ns, Executes w p_sub
        (.init (@encodeSimpleGraph (dvwInst x).N (dvwInst x).graph (dvwInst x).decAdj))
        v ns ∧ ns ≤ time_sub (dvwInst x) w) →
      ∃ n, Executes w fullProg (.init (encodePartiteHypergraph x.n x.graph)) v n ∧
        n ≤ totalTime x w := by
    intro x w v hw ⟨ns, hexec_s, hns_le⟩
    rw [hdvw_encode x] at hexec_s
    have hfit_red : Fits w (350 * x.n ^ 3 + 30) := by
      have hw10 : logWidth 10 (4 * x.n + 3) ≤ w :=
        le_trans (logWidth_mono (le_max_left _ _) le_rfl) hw
      refine (fits_of_lt_pow (k := 10) (n := 4 * x.n + 3) ?_).mono hw10
      have h1 : 351 ≤ (4 * x.n + 3 + 1) ^ 7 := by
        calc 351 ≤ 4 ^ 7 := by decide
          _ ≤ (4 * x.n + 3 + 1) ^ 7 := Nat.pow_le_pow_left (by omega) 7
      have h2 : x.n ^ 3 ≤ (4 * x.n + 3 + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h64 : 64 ≤ (4 * x.n + 3 + 1) ^ 3 := by
        calc 64 = 4 ^ 3 := by decide
          _ ≤ (4 * x.n + 3 + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      calc 350 * x.n ^ 3 + 30
          ≤ 350 * (4 * x.n + 3 + 1) ^ 3 + 30 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) 30
        _ < 350 * (4 * x.n + 3 + 1) ^ 3 + (4 * x.n + 3 + 1) ^ 3 := by omega
        _ = 351 * (4 * x.n + 3 + 1) ^ 3 := by ring
        _ ≤ (4 * x.n + 3 + 1) ^ 7 * (4 * x.n + 3 + 1) ^ 3 := Nat.mul_le_mul_right _ h1
        _ = (4 * x.n + 3 + 1) ^ 10 := by ring
    obtain ⟨y0, ⟨n0, hn0, ey0⟩, hy0_out, hy0_len, hy0_bnd, hy0_zero⟩ :=
      exec_dvwReduceCode x.graph hfit_red
    have hinj := Fin.castLE_injective h26_le
    let inp0 := encodePartiteHypergraph x.n x.graph
    have ey_wide : Exec w red (.init inp0)
        (y0.extend (Fin.castLE h26_le) (.init inp0)) n0 :=
      (ey0 : Exec w dvwReduceCode
        ((Data.init inp0 : Data R).comap (Fin.castLE h26_le)) y0 n0).rename hinj
    let yR := y0.extend (Fin.castLE h26_le) (.init (encodePartiteHypergraph x.n x.graph))
    have hyR_mem : yR.mem = y0.mem := rfl
    have hyR_6 : yR.regs ⟨6, by omega⟩ = y0.regs ⟨6, by omega⟩ :=
      congrFun (congrArg Data.regs (Data.comap_extend hinj y0 _)) ⟨6, by omega⟩
    have hyR_19 : yR.regs ⟨19, by omega⟩ = y0.regs ⟨19, by omega⟩ :=
      congrFun (congrArg Data.regs (Data.comap_extend hinj y0 _)) ⟨19, by omega⟩
    obtain ⟨n_tot, hexec_tot, htot_le⟩ :=
      executes_cleanReduction hR7 hr_le red ⟨6, by omega⟩ ⟨19, by omega⟩ p_sub
        (encodePartiteHypergraph x.n x.graph)
        (encodeSimpleGraph (dvwFinGraph x.graph))
        ⟨yR, ⟨n0, hn0, ey_wide⟩, by rw [hyR_mem, hyR_6]; exact hy0_out,
         by rw [hyR_6, hyR_19]; exact hy0_len,
         by rw [hyR_19]; exact hy0_bnd,
         by intro a ha; rw [hyR_19] at ha; rw [hyR_mem]; exact hy0_zero a ha⟩
        hfit_red hexec_s
    exact ⟨n_tot, hexec_tot, htot_le.trans (by dsimp only [totalTime]; omega)⟩
  have hw_sub_ok : ∀ (x : RegularPartiteHypercliqueInstance 3 4) (w : ℕ),
      logWidth kW (4 * x.n + 3) ≤ w →
      logWidth kW_sub ((dvwInst x).N + 3) ≤ w ∧
      InputFits w (@encodeSimpleGraph (dvwInst x).N (dvwInst x).graph (dvwInst x).decAdj) := by
    intro x w hw
    have hN_eq : (dvwInst x).N = 4 * (x.n * x.n) := rfl
    have hlt_pow : 4 * (x.n * x.n) + 3 < 2 ^ (2 * (Nat.log 2 (4 * x.n + 3) + 1)) := by
      have hp1 : 4 * x.n + 3 + 1 ≤ 2 ^ (Nat.log 2 (4 * x.n + 3) + 1) :=
        Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4 * x.n + 3))
      calc 4 * (x.n * x.n) + 3
          < (4 * x.n + 3 + 1) * (4 * x.n + 3 + 1) := by nlinarith
        _ ≤ 2 ^ (Nat.log 2 (4 * x.n + 3) + 1) * 2 ^ (Nat.log 2 (4 * x.n + 3) + 1) :=
            Nat.mul_le_mul hp1 hp1
        _ = 2 ^ (2 * (Nat.log 2 (4 * x.n + 3) + 1)) := by rw [← pow_add, two_mul]
    have hlog_le : Nat.log 2 (4 * (x.n * x.n) + 3) + 1 ≤ 2 * (Nat.log 2 (4 * x.n + 3) + 1) :=
      Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega) hlt_pow)
    have hw1 : logWidth kW_sub ((dvwInst x).N + 3) ≤ w := by
      rw [hN_eq]
      have hw_r : logWidth (2 * kW_sub + 4) (4 * x.n + 3) ≤ w :=
        le_trans (logWidth_mono (le_max_right _ _) le_rfl) hw
      dsimp only [logWidth] at hw_r ⊢
      calc kW_sub * (Nat.log 2 (4 * (x.n * x.n) + 3) + 1)
          ≤ kW_sub * (2 * (Nat.log 2 (4 * x.n + 3) + 1)) := Nat.mul_le_mul_left kW_sub hlog_le
        _ ≤ (2 * kW_sub + 4) * (Nat.log 2 (4 * x.n + 3) + 1) := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ w := hw_r
    have hw2 : logWidth 4 (4 * (x.n * x.n) + 2) ≤ w := by
      have hw10 : logWidth 10 (4 * x.n + 3) ≤ w :=
        le_trans (logWidth_mono (le_max_left _ _) le_rfl) hw
      have hl2 : Nat.log 2 (4 * (x.n * x.n) + 2) + 1 ≤ 2 * (Nat.log 2 (4 * x.n + 3) + 1) :=
        (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1).trans hlog_le
      dsimp only [logWidth] at hw10 ⊢
      calc 4 * (Nat.log 2 (4 * (x.n * x.n) + 2) + 1)
          ≤ 4 * (2 * (Nat.log 2 (4 * x.n + 3) + 1)) := Nat.mul_le_mul_left 4 hl2
        _ ≤ 10 * (Nat.log 2 (4 * x.n + 3) + 1) := by
            rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
        _ ≤ w := hw10
    rw [hdvw_encode x]
    exact ⟨hw1, (inputFits_encodeUniformHypergraph (by decide : 1 ≤ 2) (4 * (x.n * x.n))
      (simpleGraphToUniform2 (dvwFinGraph x.graph))).mono hw2⟩
  obtain ⟨C_4γ, hC4γ⟩ := exists_nat_gt ((4 : ℝ) ^ γ)
  let K_tot := 10200 + 573 + R + K_sub * max C_4γ 1
  refine ⟨kW, R, fullProg, totalTime, K_tot, hkW_pos, by dsimp [K_tot]; positivity,
    fun x w hw _ ↦ ?_,
    fun x w hn hw ↦ ?_⟩
  · obtain ⟨hw1, hf1⟩ := hw_sub_ok x w hw
    obtain ⟨v, ns, hexec_s, hns_le, hv_le, hv_iff⟩ := hp_sub (dvwInst x) w hw1 hf1
    obtain ⟨n_tot, hexec_tot, htot_le⟩ := hexec_pipe x w v hw ⟨ns, hexec_s, hns_le⟩
    exact ⟨v, n_tot, hexec_tot, htot_le, hv_le, hv_iff.trans (hdvw_cycle_iff x)⟩
  · obtain ⟨hw1, _⟩ := hw_sub_ok x w hw
    have hN_eq : (dvwInst x).N = 4 * (x.n * x.n) := rfl
    have hN_ge1 : 1 ≤ (dvwInst x).N := by rw [hN_eq]; nlinarith
    have hsub_t := hb_sub (dvwInst x) w hN_ge1 hw1
    rw [hN_eq] at hsub_t
    have hxn_ge1 : (1 : ℝ) ≤ (x.n : ℝ) := by exact_mod_cast hn
    have hxn3_le : ((x.n ^ 3 : ℕ) : ℝ) ≤ (x.n : ℝ) ^ (2 * γ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hxn_ge1 (by norm_num; linarith)
    have h1_le : (1 : ℝ) ≤ (x.n : ℝ) ^ (2 * γ) := by
      rw [← Real.rpow_zero (x.n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hxn_ge1 (by linarith)
    have h4n2_rpow : ((4 * (x.n * x.n) : ℕ) : ℝ) ^ γ = (4 : ℝ) ^ γ * (x.n : ℝ) ^ (2 * γ) := by
      have hcast : ((4 * (x.n * x.n) : ℕ) : ℝ) = 4 * ((x.n : ℝ) ^ (2 : ℝ)) := by
        norm_num [Nat.cast_mul, sq]
      rw [hcast, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (Nat.cast_nonneg x.n)]
    have h4γ_le : (4 : ℝ) ^ γ ≤ ((max C_4γ 1 : ℕ) : ℝ) :=
      hC4γ.le.trans (by exact_mod_cast le_max_left C_4γ 1)
    have hsub_bound : (time_sub (dvwInst x) w : ℝ) ≤
        ((K_sub * max C_4γ 1 : ℕ) : ℝ) * (x.n : ℝ) ^ (2 * γ) := by
      calc (time_sub (dvwInst x) w : ℝ)
          ≤ (K_sub : ℝ) * ((4 * (x.n * x.n) : ℕ) : ℝ) ^ γ := hsub_t
        _ = (K_sub : ℝ) * (4 : ℝ) ^ γ * (x.n : ℝ) ^ (2 * γ) := by rw [h4n2_rpow]; ring
        _ ≤ (K_sub : ℝ) * ((max C_4γ 1 : ℕ) : ℝ) * (x.n : ℝ) ^ (2 * γ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h4γ_le (Nat.cast_nonneg K_sub))
              (Real.rpow_nonneg (Nat.cast_nonneg x.n) _)
        _ = ((K_sub * max C_4γ 1 : ℕ) : ℝ) * (x.n : ℝ) ^ (2 * γ) := by push_cast; ring
    have htot_cast : (totalTime x w : ℝ) =
        10200 * ((x.n ^ 3 : ℕ) : ℝ) + (573 + (R : ℝ)) * 1 + (time_sub (dvwInst x) w : ℝ) := by
      dsimp only [totalTime]; push_cast; ring
    have hmid_le : (573 + (R : ℝ)) * 1 ≤ (573 + (R : ℝ)) * (x.n : ℝ) ^ (2 * γ) :=
      mul_le_mul_of_nonneg_left h1_le (by positivity)
    calc (totalTime x w : ℝ)
        = 10200 * ((x.n ^ 3 : ℕ) : ℝ) + (573 + (R : ℝ)) * 1 + (time_sub (dvwInst x) w : ℝ) :=
          htot_cast
      _ ≤ 10200 * (x.n : ℝ) ^ (2 * γ) + (573 + (R : ℝ)) * (x.n : ℝ) ^ (2 * γ) +
          ((K_sub * max C_4γ 1 : ℕ) : ℝ) * (x.n : ℝ) ^ (2 * γ) := by
          linarith
      _ = (K_tot : ℝ) * (x.n : ℝ) ^ (2 * γ) := by
          simp only [K_tot, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          ring

/-- **Theorem 5.1** (`article.tex:972–975`): assuming the `3`-Uniform `4`-Hyperclique Hypothesis
(`PartiteHypercliqueConjecture 3 4`), for every `C_deg ≥ 3 / 2` and every `ε > 0`, there is no
`O(N^{2 - ε})`-time Word-RAM algorithm for detecting an induced `4`-cycle in an `N`-node regular
graph, even when the degree is bounded by `C_deg * √N`. -/
theorem no_subquadratic_regular_inducedFourCycle
    (hHyp : PartiteHypercliqueConjecture 3 4)
    {C_deg : ℝ} (hC : (3 / 2 : ℝ) ≤ C_deg)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ RegularSqrtInducedFourCycleAtRate C_deg (2 - ε) ∧
    ¬ RegularInducedFourCycleAtRate (2 - ε) := by
  have hRegHyp : RegularPartiteHypercliqueConjecture 3 4 :=
    (partiteHypercliqueConjecture_iff_regular (by decide : 2 ≤ 3) (by decide : 3 < 4)).mp hHyp
  have hnot_sqrt : ¬ RegularSqrtInducedFourCycleAtRate C_deg (2 - ε) := by
    intro hAlg
    let ε' := min ε (1 / 4 : ℝ)
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    have hε'_le_ε : ε' ≤ ε := min_le_left _ _
    have hε'_le_q : ε' ≤ 1 / 4 := min_le_right _ _
    have hAlg' : RegularSqrtInducedFourCycleAtRate C_deg (2 - ε') :=
      hAlg.mono (by linarith)
    have hClique : RegularPartiteHypercliqueAtRate 3 4 (2 * (2 - ε')) :=
      hAlg'.toRegularPartiteHyperclique hC (by linarith)
    have htarget : hypercliqueTargetExp 3 4 - 2 * ε' = 2 * (2 - ε') := by
      rw [hypercliqueTargetExp_of_ne_two (by decide)]
      norm_num
      ring
    rw [← htarget] at hClique
    exact hRegHyp (2 * ε') (by linarith) hClique
  exact ⟨hnot_sqrt, fun hFull ↦ hnot_sqrt (hFull.toSqrt C_deg)⟩

/-! ### 3. Non-Degenerate Domain Witness (`K_{2,2,2,2}^{(3)}`, `N = 16`, `5`-regular) -/

/-- Complete `4`-partite `3`-uniform hypergraph on `Fin 4 × Fin 2` (`32` hyperedges,
`(2, 4)`-regular with a `4`-partite clique), whose DVW graph on `16` vertices is `5`-regular with
`5 ≤ (3 / 2) * √16` and contains an induced `4`-cycle. -/
theorem dvw_witness_k4_n2 :
    ∃ G : PartiteHypergraph 3 4 (Fin 2),
      G.IsRegular 4 ∧
      G.HasPartiteClique ∧
      (dvwFinGraph G).IsRegularOfDegree 5 ∧
      (5 : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt ((4 * (2 * 2) : ℕ) : ℝ) ∧
      (dvwFinGraph G).HasInducedCycle 4 := by
  let G : PartiteHypergraph 3 4 (Fin 2) :=
    { edges := (Finset.univ.powersetCard 3).filter IsPartiteSubset
      edge_card := fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
      partite := fun _ he ↦ (Finset.mem_filter.mp he).2 }
  have hReg : G.IsRegular 4 := by
    intro S hScard hSpart
    rw [TauCeti.UniformHypergraph.codegree_def]
    let remParts : Finset (Fin 4) := Finset.univ.filter fun i ↦ ∀ p ∈ S, p.1 ≠ i
    have himg_card : (S.image Prod.fst).card = 2 := by
      rw [Finset.card_image_of_injOn fun u hu v hv h1 ↦ hSpart u hu v hv h1, hScard]
    have hrem_eq : remParts = Finset.univ \ (S.image Prod.fst) := by
      ext i
      simp only [remParts, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_image]
      exact ⟨fun h ⟨p, hp, hEq⟩ ↦ h p hp hEq, fun h p hp hEq ↦ h ⟨p, hp, hEq⟩⟩
    have hrem_card : remParts.card = 2 := by
      rw [hrem_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, himg_card]
    let U : Finset (Fin 4 × Fin 2) := remParts ×ˢ Finset.univ
    have hbij : G.edges.filter (S ⊆ ·) = U.image (fun p ↦ insert p S) := by
      ext e
      simp only [G, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_image, U, Finset.mem_product, Finset.mem_univ, and_true, remParts]
      constructor
      · rintro ⟨⟨he3, hpart⟩, hSe⟩
        have hd1 : (e \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hSe, he3, hScard]
        obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hd1
        have hp_mem : p ∈ e \ S := hp_eq ▸ Finset.mem_singleton_self p
        obtain ⟨hpe, hpnotS⟩ := Finset.mem_sdiff.mp hp_mem
        refine ⟨p, fun q hqS h1 ↦ hpnotS (hpart p hpe q (hSe hqS) h1.symm ▸ hqS), ?_⟩
        calc insert p S = {p} ∪ S := rfl
          _ = (e \ S) ∪ S := by rw [hp_eq]
          _ = e := Finset.sdiff_union_of_subset hSe
      · rintro ⟨p, hp_disj, rfl⟩
        have hpnotS : p ∉ S := fun hm ↦ hp_disj p hm rfl
        refine ⟨⟨by rw [Finset.card_insert_of_notMem hpnotS, hScard], fun u hu v hv h1 ↦ ?_⟩,
          Finset.subset_insert p S⟩
        rcases Finset.mem_insert.mp hu with rfl | huS <;>
          rcases Finset.mem_insert.mp hv with rfl | hvS
        · rfl
        · exact absurd h1.symm (hp_disj v hvS)
        · exact absurd h1 (hp_disj u huS)
        · exact hSpart u huS v hvS h1
    rw [hbij, Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq ↦ by
      have h1not : p₁ ∉ S :=
        fun hm ↦ (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2 p₁ hm rfl
      have h2not : p₂ ∉ S :=
        fun hm ↦ (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2 p₂ hm rfl
      have hsub := congrArg (· \ S) hEq
      rw [Finset.insert_sdiff_of_notMem _ h1not, Finset.insert_sdiff_of_notMem _ h2not,
        Finset.sdiff_self] at hsub
      simpa using congrArg (p₁ ∈ ·) hsub]
    simp [U, hrem_card]
  have hClq : G.HasPartiteClique := by
    let S : Finset (Fin 4 × Fin 2) := Finset.univ.image (fun i : Fin 4 ↦ (i, (0 : Fin 2)))
    have hS_part : IsPartiteSubset S := fun u hu v hv h1 ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      dsimp only at h1; subst h1; rfl
    have hS_card : S.card = 4 := by
      rw [Finset.card_image_of_injective _ fun i j h ↦ (Prod.mk.inj h).1]
      simp
    refine ⟨S, hS_part, hS_card, fun e he_sub he3 ↦ ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he3⟩,
      fun u hu v hv h1 ↦ hS_part u (he_sub hu) v (he_sub hv) h1⟩
  refine ⟨G, hReg, hClq, dvwFinGraph_isRegularOfDegree (by decide : 1 ≤ 2) hReg,
    dvwFinGraph_degree_le_sqrt (by decide : 1 ≤ 2) hReg (le_refl (3 / 2 : ℝ)),
    (hasInducedCycle_four_dvwFinGraph_iff G).mpr hClq⟩

end Papers.arxiv_2505_17314

end
