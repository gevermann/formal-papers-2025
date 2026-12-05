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

public import Papers.arxiv_2505_17314.AdjTable
public import Papers.arxiv_2505_17314.DVWGraph

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Induced `4`-Cycle Hardness from `3`-Uniform `4`-Hyperclique (Section 5)

Formalizes Section 5 (**Theorem 5.1**, `article.tex:962–1007`) of `arXiv:2505.17314` under standard
Lean axioms:

- `regular_codegree_le_two_mul_n` and `dvwFinGraph_degree_le_sqrt`: every `(2, lam)`-regular
  `4`-partite `3`-uniform hypergraph on `4 × n` vertices (`1 ≤ n`) satisfies `lam ≤ 2 * n`, so its
  Dudek–Vassilevska Williams–Williams graph `dvwFinGraph G` on `N = 4 n^2` vertices is regular of
  degree `(n - 1) + lam ≤ (3 / 2) * √N`.
- `dvwReduceCode` and `exec_dvwReduceCode`: deterministic `O(n^3)` `Cslib.WordRAM` reduction
  computing `encodeSimpleGraph (dvwFinGraph G)` from `encodePartiteHypergraph n G`.
- `RegularGraphInstance`, `RegularSqrtGraphInstance`, `RegularInducedFourCycleAtRate`,
  `RegularSqrtInducedFourCycleAtRate`, and `no_subquadratic_regular_inducedFourCycle`
  (**Theorem 5.1**): assuming `PartiteHypercliqueConjecture 3 4`, for every `C_deg ≥ 3 / 2` and
  every `ε > 0`, there is no `O(N^{2 - ε})`-time Word-RAM algorithm detecting an induced `4`-cycle
  in a regular `N`-node graph (even restricted to degree `≤ C_deg * √N`).
- `dvw_witness_k4_n2`: non-degenerate concrete witness on `K_{2,2,2,2}^{(3)}` (`16` vertices,
  `5`-regular, containing an induced `4`-cycle).
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib

/-! ### 1. Degree `O(√N)` Bound and Memory-Segment Helper Lemmas -/

/-- Every `(2, lam)`-regular `4`-partite `3`-uniform hypergraph on `Fin 4 × Fin n` (`1 ≤ n`) has
codegree `lam ≤ 2 * n`. -/
theorem regular_codegree_le_two_mul_n {n lam : ℕ} (hn : 1 ≤ n)
    {G : PartiteHypergraph 3 4 (Fin n)} (hG : G.IsRegular lam) :
    lam ≤ 2 * n := by
  let x₀ : Fin n := ⟨0, by omega⟩
  let S : Finset (Fin 4 × Fin n) := {(0, x₀), (1, x₀)}
  have hScard : S.card = 2 :=
    Finset.card_pair (fun h ↦ by
      have h1 := congrArg Prod.fst h
      dsimp at h1
      exact absurd h1 (by decide))
  have hSpart : IsPartiteSubset S := by
    intro u hu v hv h1
    rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
    · rfl
    · rw [Finset.mem_singleton.mp hv'] at h1; dsimp at h1; exact absurd h1 (by decide)
    · rw [Finset.mem_singleton.mp hu'] at h1; dsimp at h1; exact absurd h1 (by decide)
    · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv']
  have hcod : #(G.edges.filter (S ⊆ ·)) = lam := by
    simpa [TauCeti.UniformHypergraph.codegree_def] using hG S hScard hSpart
  let U23 : Finset (Fin 4 × Fin n) := ({2, 3} : Finset (Fin 4)) ×ˢ Finset.univ
  have hsub : G.edges.filter (S ⊆ ·) ⊆ U23.image (fun p ↦ insert p S) := by
    intro e he
    obtain ⟨heG, hSe⟩ := Finset.mem_filter.mp he
    have hdiff_card : (e \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset hSe, G.edge_card e heG, hScard]
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hp_mem : p ∈ e \ S := hp_eq ▸ Finset.mem_singleton_self p
    obtain ⟨hpe, hpnotS⟩ := Finset.mem_sdiff.mp hp_mem
    have hp0 : p.1 ≠ 0 := fun h0 ↦ hpnotS (by
      have := G.partite e heG p hpe (0, x₀) (hSe (by simp [S])) h0
      simp [S, this])
    have hp1 : p.1 ≠ 1 := fun h1 ↦ hpnotS (by
      have := G.partite e heG p hpe (1, x₀) (hSe (by simp [S])) h1
      simp [S, this])
    have hp23 : p.1 ∈ ({2, 3} : Finset (Fin 4)) := by
      rcases p with ⟨i, _⟩
      dsimp only at hp0 hp1 ⊢
      fin_cases i <;> simp_all
    refine Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨hp23, Finset.mem_univ _⟩, ?_⟩
    calc insert p S = {p} ∪ S := rfl
      _ = (e \ S) ∪ S := by rw [hp_eq]
      _ = e := Finset.sdiff_union_of_subset hSe
  calc lam = #(G.edges.filter (S ⊆ ·)) := hcod.symm
    _ ≤ #(U23.image (fun p ↦ insert p S)) := Finset.card_le_card hsub
    _ ≤ U23.card := Finset.card_image_le
    _ = 2 * n := by simp [U23]

/-- For `1 ≤ n`, `G.IsRegular lam`, and `(3 / 2 : ℝ) ≤ C_deg`, the regularity degree
`(n - 1) + lam` of `dvwFinGraph G` satisfies `((n - 1) + lam : ℝ) ≤ C_deg * √(4 n^2)`. -/
theorem dvwFinGraph_degree_le_sqrt {n lam : ℕ} (hn : 1 ≤ n)
    {G : PartiteHypergraph 3 4 (Fin n)} (hG : G.IsRegular lam)
    {C_deg : ℝ} (hC : (3 / 2 : ℝ) ≤ C_deg) :
    (((n - 1) + lam : ℕ) : ℝ) ≤ C_deg * Real.sqrt ((4 * (n * n) : ℕ) : ℝ) := by
  have hlam := regular_codegree_le_two_mul_n hn hG
  have hdeg_nat : (n - 1) + lam ≤ 3 * n := by omega
  have hdeg_real : (((n - 1) + lam : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hdeg_nat
  have hsq : ((4 * (n * n) : ℕ) : ℝ) = (2 * (n : ℝ)) ^ 2 := by push_cast; ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  nlinarith

/-- Memory predicate asserting that `mem[base .. base + ws.length - 1]` stores `ws`. -/
@[expose] def writeListAt (mem : ℕ → ℕ) (base : ℕ) (ws : List ℕ) : Prop :=
  ∀ k : Fin ws.length, mem (base + k.val) = ws[k]

/-- Appending one element updates `writeListAt` at `base + ws.length`. -/
lemma writeListAt_snoc {mem : ℕ → ℕ} {base : ℕ} {ws : List ℕ} (h : writeListAt mem base ws)
    (v : ℕ) :
    writeListAt (Function.update mem (base + ws.length) v) base (ws ++ [v]) := by
  intro ⟨k, hk⟩
  change Function.update mem (base + ws.length) v (base + k) = (ws ++ [v])[k]
  by_cases hlt : k < ws.length
  · rw [Function.update_of_ne (by omega), List.getElem_append_left hlt]
    exact h ⟨k, hlt⟩
  · have hk_eq : k = ws.length := by simp at hk; omega
    subst hk_eq
    simp

/-- Two-digit base-`B` decoding of `u + B * v` (`u, v < B`). -/
lemma decodeBaseList_two_pair {B u v : ℕ} (hB : 0 < B) (hu : u < B) (hv : v < B) :
    decodeBaseList B 2 (u + B * v) = [u, v] := by
  simp only [decodeBaseList_succ, decodeBaseList_zero]
  have hm1 : (u + B * v) % B = u := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hd1 : (u + B * v) / B = v := by
    rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hu, zero_add]
  rw [hm1, hd1, Nat.mod_eq_of_lt hv]

/-- Prefix `(List.finRange M).take (k + 1)` splits as `take k ++ [⟨k, hk⟩]`. -/
lemma finRange_take_succ {M k : ℕ} (hk : k < M) :
    (List.finRange M).take (k + 1) = (List.finRange M).take k ++ [⟨k, hk⟩] := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  have hik : i < k + 1 := by simp at hi1; omega
  by_cases hlt : i < k
  · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
  · have hi_eq : i = k := by omega
    subst hi_eq
    rw [List.getElem_take, List.getElem_finRange]
    simp

/-- Membership of a 3-element image in `(toFinUniform G).edges`. -/
lemma mem_toFinUniform_triple_iff {n : ℕ} (G : PartiteHypergraph 3 4 (Fin n))
    (p₀ p₁ p₂ : Fin 4 × Fin n) :
    (Finset.univ.image
      ![partiteVertexEquiv 4 n p₀, partiteVertexEquiv 4 n p₁, partiteVertexEquiv 4 n p₂]) ∈
        (toFinUniform G).edges ↔
      ({p₀, p₁, p₂} : Finset (Fin 4 × Fin n)) ∈ G.edges := by
  let u : Fin 3 → Fin (4 * n) :=
    ![partiteVertexEquiv 4 n p₀, partiteVertexEquiv 4 n p₁, partiteVertexEquiv 4 n p₂]
  let emb := (partiteVertexEquiv 4 n).toEmbedding
  have himg : Finset.univ.image u = ({p₀, p₁, p₂} : Finset (Fin 4 × Fin n)).map emb := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      fin_cases r
      · exact ⟨p₀, Or.inl rfl, rfl⟩
      · exact ⟨p₁, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨p₂, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  change Finset.univ.image u ∈ _ ↔ _
  rw [himg]
  simp only [toFinUniform_edges, Finset.mem_image]
  exact ⟨fun ⟨e, he, hEq⟩ ↦ (Finset.map_injective emb hEq) ▸ he,
    fun he ↦ ⟨{p₀, p₁, p₂}, he, rfl⟩⟩

/-- `flatMap (decodeBaseList N_out 2)` doubles list length. -/
lemma flatMap_decode2_length {N_out : ℕ} (l : List ℕ) :
    (l.flatMap (decodeBaseList N_out 2)).length = 2 * l.length := by
  rw [List.length_flatMap]
  simp [List.map_const', smul_eq_mul, Nat.mul_comm]

/-! ### 2. Deterministic `O(n^3)` Word-RAM DVW Reduction (`dvwReduceCode`) -/

/-- Append the undirected edge `{r20, r9}` to the flat output buffer at `r7` and increment edge
counter `r8` by `r10 = 1`. -/
def dvwEmitPairCode : Code .standard 26 :=
  .seq (.op (.store 7 20)) <|
  .seq (.op (.bin .add 7 7 10)) <|
  .seq (.op (.store 7 9)) <|
  .seq (.op (.bin .add 7 7 10)) <|
  .op (.bin .add 8 8 10)

/-- Execution certificate for `dvwEmitPairCode`. -/
theorem exec_dvwEmitPairCode {w outBase N_out u_val v_val : ℕ} {emitted : List ℕ}
    {x : Data 26}
    (hN_out : 0 < N_out) (hu : u_val < N_out) (hv : v_val < N_out)
    (hr7 : x.regs 7 = outBase + 3 + 2 * emitted.length)
    (hr8 : x.regs 8 = emitted.length)
    (hr9 : x.regs 9 = v_val)
    (hr10 : x.regs 10 = 1)
    (hr20 : x.regs 20 = u_val)
    (hws : writeListAt x.mem (outBase + 3) (emitted.flatMap (decodeBaseList N_out 2)))
    (hfit : Fits w (outBase + 3 + 2 * emitted.length + 2)) :
    ∃ y : Data 26,
      ExecWithin w dvwEmitPairCode x y 5 ∧
      y.regs 7 = outBase + 3 + 2 * (emitted ++ [u_val + N_out * v_val]).length ∧
      y.regs 8 = (emitted ++ [u_val + N_out * v_val]).length ∧
      writeListAt y.mem (outBase + 3)
        ((emitted ++ [u_val + N_out * v_val]).flatMap (decodeBaseList N_out 2)) ∧
      (∀ a, ¬(outBase + 3 + 2 * emitted.length ≤ a ∧
        a < outBase + 3 + 2 * emitted.length + 2) → y.mem a = x.mem a) ∧
      ∀ r : Fin 26, r ≠ 7 → r ≠ 8 → y.regs r = x.regs r := by
  have hlen_flat := flatMap_decode2_length (N_out := N_out) emitted
  let z1 := x.write (x.regs 7) (x.regs 20)
  let z2 := z1.set 7 (outBase + 3 + 2 * emitted.length + 1)
  let z3 := z2.write (z2.regs 7) (z2.regs 9)
  let z4 := z3.set 7 (outBase + 3 + 2 * emitted.length + 2)
  let y := z4.set 8 (emitted.length + 1)
  have e1 : ExecWithin (B := .standard) w (.op (.store 7 20)) x z1 1 := ExecWithin.store
  have e2 : ExecWithin w (.op (.bin .add 7 7 10)) z1 z2 1 := by
    simpa [z2, z1, BinOp.eval, hr7, hr10] using
      ExecWithin.bin (f := .add) (d := 7) (i := 7) (j := 10) (x := z1)
        (by simpa [z1, BinOp.eval, hr7, hr10] using (hfit.of_le (by omega)))
  have e3 : ExecWithin (B := .standard) w (.op (.store 7 9)) z2 z3 1 := ExecWithin.store
  have e4 : ExecWithin w (.op (.bin .add 7 7 10)) z3 z4 1 := by
    simpa [z4, z3, z2, z1, BinOp.eval, hr10] using
      ExecWithin.bin (f := .add) (d := 7) (i := 7) (j := 10) (x := z3)
        (by simpa [z3, z2, z1, BinOp.eval, hr10] using hfit)
  have e5 : ExecWithin w (.op (.bin .add 8 8 10)) z4 y 1 := by
    simpa [y, z4, z3, z2, z1, BinOp.eval, hr8, hr10] using
      ExecWithin.bin (f := .add) (d := 8) (i := 8) (j := 10) (x := z4)
        (by simpa [z4, z3, z2, z1, BinOp.eval, hr8, hr10] using (hfit.of_le (by omega)))
  refine ⟨y, (e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono (by omega),
    by simp [y, z4]; omega, by simp [y], ?_, fun a ha ↦ ?_, fun r h7 h8 ↦ ?_⟩
  · rw [List.flatMap_append, List.flatMap_singleton, decodeBaseList_two_pair hN_out hu hv,
      show [u_val, v_val] = [u_val] ++ [v_val] from rfl, ← List.append_assoc]
    have hm1 : z1.mem =
        Function.update x.mem (outBase + 3 + (emitted.flatMap (decodeBaseList N_out 2)).length)
          u_val := by
      simp [z1, Data.write_mem, hr7, hr20, hlen_flat]
    have hw1 := writeListAt_snoc hws u_val
    rw [← hm1] at hw1
    have hm3 : y.mem =
        Function.update z1.mem
          (outBase + 3 + ((emitted.flatMap (decodeBaseList N_out 2)) ++ [u_val]).length)
          v_val := by
      simp [y, z4, z3, z2, z1, Data.write_mem, hr9, hlen_flat, Nat.add_assoc]
    rw [hm3]
    exact writeListAt_snoc hw1 v_val
  · simp only [y, z4, z3, z2, z1, Data.set_mem, Data.write_mem, hr7, Data.set_regs,
      Function.update_self]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · simp [y, z4, z3, z2, z1, Function.update_of_ne h7, Function.update_of_ne h8]

/-- Block A (`j = 3`) edge-emission loop for `dvwReduceCode`: emits cross-part `(V_0, V_3)` edges
corresponding to hyperedges `{(3, x'), (0, y'), (1, z)} ∈ G.edges`. -/
def dvwBlockACode : Code .standard 26 :=
  .seq (.op (.const 18 0)) <|
  .loop (.lt 18 3) (
    .seq (.op (.bin .mul 23 21 3)) <|
    .seq (.op (.bin .add 23 23 14)) <|
    .seq (.op (.copy 24 15)) <|
    .seq (.op (.bin .add 25 3 18)) <|
    .seq (adjTableQueryCode 3) <|
    .seq (.branch (.eq 16 10)
      (.seq (.op (.bin .mul 20 15 3)) <|
       .seq (.op (.bin .add 20 20 18)) <|
       dvwEmitPairCode)
      (.op (.copy 0 0))) <|
    .op (.bin .add 18 18 10))

/-- Block B (`1 ≤ j`) edge-emission loop for `dvwReduceCode`: emits adjacent-part `(V_{j-1}, V_j)`
edges corresponding to hyperedges `{(j - 1, w'), (j, x'), (j + 1, y')} ∈ G.edges`. -/
def dvwBlockBCode : Code .standard 26 :=
  .seq (.op (.const 18 0)) <|
  .loop (.lt 18 3) (
    .seq (.op (.bin .sub 17 13 10)) <|
    .seq (.op (.bin .mul 23 17 3)) <|
    .seq (.op (.bin .add 23 23 18)) <|
    .seq (.op (.bin .mul 24 13 3)) <|
    .seq (.op (.bin .add 24 24 14)) <|
    .seq (.op (.bin .add 17 13 10)) <|
    .seq (.op (.bin .mod 17 17 22)) <|
    .seq (.op (.bin .mul 25 17 3)) <|
    .seq (.op (.bin .add 25 25 15)) <|
    .seq (adjTableQueryCode 3) <|
    .seq (.branch (.eq 16 10)
      (.seq (.op (.bin .sub 20 13 10)) <|
       .seq (.op (.bin .mul 20 20 4)) <|
       .seq (.op (.bin .mul 17 18 3)) <|
       .seq (.op (.bin .add 17 17 14)) <|
       .seq (.op (.bin .add 20 20 17)) <|
       dvwEmitPairCode)
      (.op (.copy 0 0))) <|
    .op (.bin .add 18 18 10))

/-- Block C intra-part clique edge-emission loop for `dvwReduceCode`: emits edges
`{(j, x, y'), (j, x', y')}` for `x < x'`. -/
def dvwBlockCCode : Code .standard 26 :=
  .seq (.op (.const 18 0)) <|
  .loop (.lt 18 3) (
    .seq (.branch (.lt 18 14)
      (.seq (.op (.bin .mul 20 13 4)) <|
       .seq (.op (.bin .mul 17 18 3)) <|
       .seq (.op (.bin .add 17 17 15)) <|
       .seq (.op (.bin .add 20 20 17)) <|
       dvwEmitPairCode)
      (.op (.copy 0 0))) <|
    .op (.bin .add 18 18 10))

/-- Shared output-buffer postcondition for the three DVW edge-emission blocks: registers `7` and
`8` track the updated write pointer and count, the flat-encoded edge list `cur` is stored at
`outBase + 3`, and memory outside `[outBase + 3, outBase + 3 + 2 * cur.length)` is preserved. -/
abbrev dvwBlockOutPost (N_out outBase : ℕ) (cur : List ℕ) (x y : Data 26) : Prop :=
  y.regs 7 = outBase + 3 + 2 * cur.length ∧
  y.regs 8 = cur.length ∧
  writeListAt y.mem (outBase + 3) (cur.flatMap (decodeBaseList N_out 2)) ∧
  (∀ a < outBase + 3, y.mem a = x.mem a) ∧
  (∀ a ≥ outBase + 3 + 2 * cur.length, y.mem a = x.mem a)

private lemma length_map_filter_take_finRange_le {α : Type*} {n k : ℕ}
    (p : Fin n → Bool) (f : Fin n → α) :
    ((((List.finRange n).take k).filter p).map f).length ≤ k := by
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- Execution certificate for `dvwBlockACode`. -/
theorem exec_dvwBlockA {w n baseTbl outBase : ℕ} (hn : 1 ≤ n)
    (G : PartiteHypergraph 3 4 (Fin n)) (v : Fin (4 * (n * n))) (xp yp : Fin n)
    (prev : List ℕ) (x : Data 26)
    (hbt : baseTbl + (4 * n) ^ 3 ≤ outBase)
    (hr : x.regs 0 = 4 * n ∧ x.regs 2 = baseTbl ∧ x.regs 3 = n ∧ x.regs 4 = n * n ∧
      x.regs 5 = 4 * (n * n) ∧ x.regs 6 = outBase ∧
      x.regs 7 = outBase + 3 + 2 * prev.length ∧ x.regs 8 = prev.length ∧
      x.regs 9 = v.val ∧ x.regs 10 = 1 ∧ x.regs 11 = 0 ∧ x.regs 13 = 3 ∧
      x.regs 14 = xp.val ∧ x.regs 15 = yp.val ∧ x.regs 21 = 3 ∧ x.regs 22 = 4)
    (hadj : ∀ u : Fin 3 → Fin (4 * n),
      x.mem (baseTbl + listBaseCode (4 * n) (List.ofFn fun r : Fin 3 ↦ (u r).val)) =
        if (Finset.univ.image u) ∈ (toFinUniform G).edges then 1 else 0)
    (hws : writeListAt x.mem (outBase + 3) (prev.flatMap (decodeBaseList (4 * (n * n)) 2)))
    (hfit : Fits w (outBase + 3 + 2 * (prev.length + n) + 4)) :
    let N_out := 4 * (n * n)
    let blk := ((List.finRange n).filter fun z ↦
      ({(3, xp), (0, yp), (1, z)} : Finset (Fin 4 × Fin n)) ∈ G.edges).map fun z ↦
        (yp.val * n + z.val) + N_out * v.val
    ∃ y : Data 26,
      ExecWithin w dvwBlockACode x y (25 * n + 4) ∧
      dvwBlockOutPost N_out outBase (prev ++ blk) x y ∧
      ∀ r : Fin 26, r ≠ 7 → r ≠ 8 → r ≠ 12 → r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 20 →
        r ≠ 23 → r ≠ 24 → r ≠ 25 → y.regs r = x.regs r := by
  intro N_out blk
  have hN_in : 0 < 4 * n := by omega
  have hN_out : 0 < N_out := by dsimp [N_out]; nlinarith
  have hbd : ∀ val ≤ outBase + 3 + 2 * (prev.length + n) + 4, Fits w val :=
    fun _ hv ↦ hfit.of_le hv
  let subBlk (k : ℕ) : List ℕ :=
    (((List.finRange n).take k).filter fun z ↦
      ({(3, xp), (0, yp), (1, z)} : Finset (Fin 4 × Fin n)) ∈ G.edges).map fun z ↦
        (yp.val * n + z.val) + N_out * v.val
  have hsub_len : ∀ k, (subBlk k).length ≤ k := fun k ↦ by
    dsimp only [subBlk]
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  let Inv (k : ℕ) (y : Data 26) : Prop :=
    k ≤ n ∧ y.regs 18 = k ∧
    y.regs 7 = outBase + 3 + 2 * (prev ++ subBlk k).length ∧
    y.regs 8 = (prev ++ subBlk k).length ∧
    writeListAt y.mem (outBase + 3) ((prev ++ subBlk k).flatMap (decodeBaseList N_out 2)) ∧
    (∀ a < outBase + 3, y.mem a = x.mem a) ∧
    (∀ a ≥ outBase + 3 + 2 * (prev ++ subBlk k).length, y.mem a = x.mem a) ∧
    ∀ r : Fin 26, r ≠ 7 → r ≠ 8 → r ≠ 12 → r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 20 →
      r ≠ 23 → r ≠ 24 → r ≠ 25 → y.regs r = x.regs r
  let x0 := x.set 18 0
  have hInit : Inv 0 x0 := by
    have hb0 : subBlk 0 = [] := by simp [subBlk]
    refine ⟨Nat.zero_le n, rfl, by simp [x0, hb0, hr.2.2.2.2.2.2.1],
      by simp [x0, hb0, hr.2.2.2.2.2.2.2.1], by simpa [x0, hb0] using hws,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun r _ _ _ _ _ h18 _ _ _ _ ↦ by simp [x0, Function.update_of_ne h18]⟩
  have hStep : ∀ y : Data 26, Inv (y.regs 18) y → y.regs 18 < n →
      ∃ z : Data 26, ExecWithin w
        (.seq (.op (.bin .mul 23 21 3)) <|
         .seq (.op (.bin .add 23 23 14)) <|
         .seq (.op (.copy 24 15)) <|
         .seq (.op (.bin .add 25 3 18)) <|
         .seq (adjTableQueryCode 3) <|
         .seq (.branch (.eq 16 10)
           (.seq (.op (.bin .mul 20 15 3)) <|
            .seq (.op (.bin .add 20 20 18)) <|
            dvwEmitPairCode)
           (.op (.copy 0 0))) <|
         .op (.bin .add 18 18 10)) y z 23 ∧
        Inv (y.regs 18 + 1) z ∧ z.regs 18 = y.regs 18 + 1 := by
    intro y ⟨_, hy18, hy7, hy8, hyws, hym_lt, hym_ge, hyf⟩ hk
    set k := y.regs 18
    let zFin : Fin n := ⟨k, hk⟩
    have hy0 : y.regs 0 = 4 * n := (hyf 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.1
    have hy2 : y.regs 2 = baseTbl := (hyf 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.2.1
    have hy3 : y.regs 3 = n := (hyf 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.2.2.1
    have hy9 : y.regs 9 = v.val := (hyf 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hr.2.2.2.2.2.2.2.2.1
    have hy10 : y.regs 10 = 1 := (hyf 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hr.2.2.2.2.2.2.2.2.2.1
    have hy14 : y.regs 14 = xp.val := (hyf 14 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hr.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hy15 : y.regs 15 = yp.val := (hyf 15 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hy21 : y.regs 21 = 3 := (hyf 21 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h4n_le : 4 * n ≤ outBase := by
      have : 4 * n ≤ (4 * n) ^ 3 := Nat.le_self_pow (by decide) _
      omega
    let s1 := y.set 23 (3 * n)
    let s2 := s1.set 23 (3 * n + xp.val)
    let s3 := s2.set 24 yp.val
    let s4 := s3.set 25 (n + k)
    have hxp_lt := xp.isLt; have hyp_lt := yp.isLt
    have e1 : ExecWithin w (.op (.bin .mul 23 21 3)) y s1 1 := by
      simpa [s1, BinOp.eval, hy21, hy3] using
        ExecWithin.bin (f := .mul) (d := 23) (i := 21) (j := 3) (x := y)
          (by simpa [BinOp.eval, hy21, hy3] using (hbd (3 * n) (by omega)))
    have e2 : ExecWithin w (.op (.bin .add 23 23 14)) s1 s2 1 := by
      simpa [s2, s1, Data.set_set, BinOp.eval, hy14] using
        ExecWithin.bin (f := .add) (d := 23) (i := 23) (j := 14) (x := s1)
          (by simpa [s1, BinOp.eval, hy14] using (hbd (3 * n + xp.val) (by omega)))
    have e3 : ExecWithin (B := .standard) w (.op (.copy 24 15)) s2 s3 1 := by
      simpa [s3, s2, s1, hy15] using
        ExecWithin.copy (B := .standard) (d := 24) (s := 15) (x := s2)
    have e4 : ExecWithin w (.op (.bin .add 25 3 18)) s3 s4 1 := by
      simpa [s4, s3, s2, s1, BinOp.eval, hy3, k] using
        ExecWithin.bin (f := .add) (d := 25) (i := 3) (j := 18) (x := s3)
          (by simpa [s3, s2, s1, BinOp.eval, hy3, k] using (hbd (n + k) (by omega)))
    let uVec : Fin 3 → Fin (4 * n) :=
      ![partiteVertexEquiv 4 n (3, xp), partiteVertexEquiv 4 n (0, yp),
        partiteVertexEquiv 4 n (1, zFin)]
    have hs4_adj : ∀ u : Fin 3 → Fin (4 * n),
        s4.mem (baseTbl + listBaseCode (4 * n) (List.ofFn fun r : Fin 3 ↦ (u r).val)) =
          if (Finset.univ.image u) ∈ (toFinUniform G).edges then 1 else 0 := fun u ↦ by
      have hg_lt : listBaseCode (4 * n) (List.ofFn fun r : Fin 3 ↦ (u r).val) < (4 * n) ^ 3 := by
        have hlen : (List.ofFn fun r : Fin 3 ↦ (u r).val).length = 3 := List.length_ofFn
        conv => rhs; rw [← hlen]
        refine listBaseCode_lt_pow hN_in fun v' hv' ↦ ?_
        obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv'; exact (u r).isLt
      change y.mem _ = _
      rw [hym_lt _ (by omega)]
      exact hadj u
    obtain ⟨s5, eQuery, hs5_mem, hs5_16, hs5_f⟩ :=
      exec_adjTableQueryCode (w := w) (baseTbl := baseTbl) hN_in (toFinUniform G) uVec s4
        (by simp [s4, s3, s2, s1, hy0])
        (by simp [s4, s3, s2, s1, hy2])
        (fun r ↦ by
          fin_cases r
          · simp [s4, s3, s2, uVec]
          · simp [s4, s3, uVec]
          · simp [s4, uVec, zFin])
        hs4_adj
        (hbd _ (by omega))
    simp only [uVec, mem_toFinUniform_triple_iff] at hs5_16
    change s5.regs 16 = _ at hs5_16
    have hs5_reg : ∀ r : Fin 26, r ≠ 12 → r ≠ 16 → r ≠ 17 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        s5.regs r = y.regs r := fun r h12 h16 h17 h23 h24 h25 ↦ by
      rw [hs5_f r h12 h16 h17]
      simp [s4, s3, s2, s1, Function.update_of_ne h23, Function.update_of_ne h24,
        Function.update_of_ne h25]
    have hs5_10 : s5.regs 10 = 1 :=
      (hs5_reg 10 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hy10
    have hs5_18 : s5.regs 18 = k :=
      hs5_reg 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hcur_len : (prev ++ subBlk k).length ≤ prev.length + k := by
      rw [List.length_append]; have := hsub_len k; omega
    have hsub_succ : subBlk (k + 1) =
        if ({(3, xp), (0, yp), (1, zFin)} : Finset (Fin 4 × Fin n)) ∈ G.edges
        then subBlk k ++ [(yp.val * n + k) + N_out * v.val]
        else subBlk k := by
      dsimp only [subBlk]
      rw [finRange_take_succ hk, List.filter_append, List.filter_singleton, List.map_append]
      by_cases hmem : ({(3, xp), (0, yp), (1, zFin)} : Finset (Fin 4 × Fin n)) ∈ G.edges <;>
        simp [hmem, zFin]
    by_cases hmem : ({(3, xp), (0, yp), (1, zFin)} : Finset (Fin 4 × Fin n)) ∈ G.edges
    · have hc_pos : Cond.Holds (.eq 16 10) s5 := by
        simp [Cond.holds_eq, hs5_16, hs5_10, hmem]
      have hs5_3 : s5.regs 3 = n :=
        (hs5_reg 3 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hy3
      have hs5_15 : s5.regs 15 = yp.val :=
        (hs5_reg 15 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hy15
      have hu_lt_nn : yp.val * n + k < n * n := by
        calc yp.val * n + k < yp.val * n + n := Nat.add_lt_add_left hk _
          _ = (yp.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hyp_lt)
      have hu_lt_N : yp.val * n + k < N_out := by dsimp [N_out]; omega
      have hnn_le_out : n * n ≤ outBase := by
        have h1 : n * n ≤ (4 * n) * (4 * n) := Nat.mul_le_mul (by omega) (by omega)
        have h2 : (4 * n) * (4 * n) = (4 * n) ^ 2 := (sq _).symm
        have h3 : (4 * n) ^ 2 ≤ (4 * n) ^ 3 := Nat.pow_le_pow_right hN_in (by decide)
        omega
      let t1 := s5.set 20 (yp.val * n)
      let t2 := t1.set 20 (yp.val * n + k)
      have et1 : ExecWithin w (.op (.bin .mul 20 15 3)) s5 t1 1 := by
        simpa [t1, BinOp.eval, hs5_15, hs5_3] using
          ExecWithin.bin (f := .mul) (d := 20) (i := 15) (j := 3) (x := s5)
            (by simpa [BinOp.eval, hs5_15, hs5_3] using (hbd (yp.val * n) (by omega)))
      have et2 : ExecWithin w (.op (.bin .add 20 20 18)) t1 t2 1 := by
        simpa [t2, t1, Data.set_set, BinOp.eval, hs5_18] using
          ExecWithin.bin (f := .add) (d := 20) (i := 20) (j := 18) (x := t1)
            (by simpa [t1, BinOp.eval, hs5_18] using (hbd (yp.val * n + k) (by omega)))
      obtain ⟨t3, eEmit, ht3_7, ht3_8, ht3_ws, ht3_mem, ht3_f⟩ :=
        exec_dvwEmitPairCode (w := w) (outBase := outBase) hN_out hu_lt_N v.isLt
          (emitted := prev ++ subBlk k) (x := t2)
          (by simp [t2, t1, hs5_reg 7 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hy7])
          (by simp [t2, t1, hs5_reg 8 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hy8])
          (by simp [t2, t1, hs5_reg 9 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hy9])
          (by simp [t2, t1, hs5_10])
          rfl
          (by simpa [t2, t1, hs5_mem, s4, s3, s2, s1] using hyws)
          (hbd _ (by omega))
      obtain ⟨n1, hn1, heT⟩ := (et1.seq (et2.seq eEmit))
      have eBr : ExecWithin w (.branch (.eq 16 10)
          (.seq (.op (.bin .mul 20 15 3)) <|
           .seq (.op (.bin .add 20 20 18)) <|
           dvwEmitPairCode)
          (.op (.copy 0 0))) s5 t3 8 :=
        ⟨n1 + 1, by omega, .branch_pos hc_pos heT⟩
      have ht3_18 : t3.regs 18 = k :=
        (ht3_f 18 (by decide) (by decide)).trans (by simp [t2, t1, hs5_18])
      have ht3_10 : t3.regs 10 = 1 :=
        (ht3_f 10 (by decide) (by decide)).trans (by simp [t2, t1, hs5_10])
      let z := t3.set 18 (k + 1)
      have eInc : ExecWithin w (.op (.bin .add 18 18 10)) t3 z 1 := by
        simpa [z, BinOp.eval, ht3_18, ht3_10] using
          ExecWithin.bin (f := .add) (d := 18) (i := 18) (j := 10) (x := t3)
            (by simpa [BinOp.eval, ht3_18, ht3_10] using (hbd (k + 1) (by omega)))
      have hcur_eq : prev ++ subBlk (k + 1) =
          (prev ++ subBlk k) ++ [(yp.val * n + k) + N_out * v.val] := by
        rw [hsub_succ, ite_eq_left hmem, List.append_assoc]
      refine ⟨z, (e1.seq (e2.seq (e3.seq (e4.seq (eQuery.seq (eBr.seq eInc)))))).mono (by omega),
        ⟨Nat.succ_le_of_lt hk, by simp [z],
          by simp [z, hcur_eq, ht3_7], by simp [z, hcur_eq, ht3_8],
          by simpa [z, hcur_eq] using ht3_ws,
          fun a ha ↦ by
            simp only [z, Data.set_mem]
            rw [ht3_mem a (by omega)]
            simpa [t2, t1, hs5_mem, s4, s3, s2, s1] using hym_lt a ha,
          fun a ha ↦ by
            simp only [z, Data.set_mem]
            rw [hcur_eq, List.length_append, List.length_singleton] at ha
            rw [ht3_mem a (by omega)]
            simpa [t2, t1, hs5_mem, s4, s3, s2, s1] using hym_ge a (by omega),
          fun r h7 h8 h12 h16 h17 h18 h20 h23 h24 h25 ↦ by
            simp only [z, Data.set_regs, Function.update_of_ne h18]
            rw [ht3_f r h7 h8]
            simp only [t2, t1, Data.set_regs, Function.update_of_ne h20]
            exact (hs5_reg r h12 h16 h17 h23 h24 h25).trans
              (hyf r h7 h8 h12 h16 h17 h18 h20 h23 h24 h25)⟩,
        by simp [z]⟩
    · have hc_neg : ¬Cond.Holds (.eq 16 10) s5 := by
        simp [Cond.holds_eq, hs5_16, hs5_10, hmem]
      let t3 := s5.set 0 (s5.regs 0)
      have eBr : ExecWithin w (.branch (.eq 16 10)
          (.seq (.op (.bin .mul 20 15 3)) <|
           .seq (.op (.bin .add 20 20 18)) <|
           dvwEmitPairCode)
          (.op (.copy 0 0))) s5 t3 3 :=
        ⟨1 + 2, by omega, .branch_neg hc_neg Exec.copy⟩
      let z := t3.set 18 (k + 1)
      have eInc : ExecWithin w (.op (.bin .add 18 18 10)) t3 z 1 := by
        simpa [z, t3, BinOp.eval, hs5_18, hs5_10] using
          ExecWithin.bin (f := .add) (d := 18) (i := 18) (j := 10) (x := t3)
            (by simpa [t3, BinOp.eval, hs5_18, hs5_10] using (hbd (k + 1) (by omega)))
      have hcur_eq : prev ++ subBlk (k + 1) = prev ++ subBlk k := by
        rw [hsub_succ, ite_eq_right hmem]
      refine ⟨z, (e1.seq (e2.seq (e3.seq (e4.seq (eQuery.seq (eBr.seq eInc)))))).mono (by omega),
        ⟨Nat.succ_le_of_lt hk, by simp [z],
          by
            simp [z, t3, hcur_eq, hs5_reg 7 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide), hy7],
          by
            simp [z, t3, hcur_eq, hs5_reg 8 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide), hy8],
          by simpa [z, t3, hcur_eq, hs5_mem, s4, s3, s2, s1] using hyws,
          fun a ha ↦ by simpa [z, t3, hs5_mem, s4, s3, s2, s1] using hym_lt a ha,
          fun a ha ↦ by
            rw [hcur_eq] at ha
            simpa [z, t3, hs5_mem, s4, s3, s2, s1] using hym_ge a ha,
          fun r h7 h8 h12 h16 h17 h18 h20 h23 h24 h25 ↦ by
            have ht3_r : t3.regs r = s5.regs r := by by_cases h0 : r = 0 <;> simp [t3, h0]
            simp only [z, Data.set_regs, Function.update_of_ne h18, ht3_r]
            exact (hs5_reg r h12 h16 h17 h23 h24 h25).trans
              (hyf r h7 h8 h12 h16 h17 h18 h20 h23 h24 h25)⟩,
        by simp [z]⟩
  have hx0_18 : x0.regs 18 = 0 := rfl
  obtain ⟨yEnd, eLoop, hEnd, _⟩ := ExecWithin.loop_count Inv
    (fun _ hy ↦ (hy.2.2.2.2.2.2.2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.2.2.1)
    hStep (by rw [hx0_18]; exact Nat.zero_le n) (hx0_18.symm ▸ hInit)
  have hsub_n : subBlk n = blk := by
    dsimp only [subBlk, blk]; rw [List.take_of_length_le (by simp)]
  dsimp only [Inv] at hEnd
  rw [hsub_n] at hEnd
  exact ⟨yEnd, ((ExecWithin.const (B := .standard) (fits_zero w)).seq eLoop).mono
      (by rw [hx0_18, Nat.sub_zero]; omega),
    ⟨hEnd.2.2.1, hEnd.2.2.2.1, hEnd.2.2.2.2.1, hEnd.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.1⟩,
    hEnd.2.2.2.2.2.2.2⟩

/-- Execution certificate for `dvwBlockBCode`. -/
theorem exec_dvwBlockB {w n baseTbl outBase : ℕ} (hn : 1 ≤ n)
    (G : PartiteHypergraph 3 4 (Fin n)) (v : Fin (4 * (n * n))) (j : Fin 4) (hj1 : 1 ≤ j.val)
    (xp yp : Fin n) (prev : List ℕ) (x : Data 26)
    (hbt : baseTbl + (4 * n) ^ 3 ≤ outBase)
    (hr : x.regs 0 = 4 * n ∧ x.regs 2 = baseTbl ∧ x.regs 3 = n ∧ x.regs 4 = n * n ∧
      x.regs 5 = 4 * (n * n) ∧ x.regs 6 = outBase ∧
      x.regs 7 = outBase + 3 + 2 * prev.length ∧ x.regs 8 = prev.length ∧
      x.regs 9 = v.val ∧ x.regs 10 = 1 ∧ x.regs 11 = 0 ∧ x.regs 13 = j.val ∧
      x.regs 14 = xp.val ∧ x.regs 15 = yp.val ∧ x.regs 21 = 3 ∧ x.regs 22 = 4)
    (hadj : ∀ u : Fin 3 → Fin (4 * n),
      x.mem (baseTbl + listBaseCode (4 * n) (List.ofFn fun r : Fin 3 ↦ (u r).val)) =
        if (Finset.univ.image u) ∈ (toFinUniform G).edges then 1 else 0)
    (hws : writeListAt x.mem (outBase + 3) (prev.flatMap (decodeBaseList (4 * (n * n)) 2)))
    (hfit : Fits w (outBase + 3 + 2 * (prev.length + n) + 4)) :
    let N_out := 4 * (n * n)
    let blk := ((List.finRange n).filter fun w' ↦
      ({(j - 1, w'), (j, xp), (j + 1, yp)} : Finset (Fin 4 × Fin n)) ∈ G.edges).map fun w' ↦
        ((j.val - 1) * (n * n) + (w'.val * n + xp.val)) + N_out * v.val
    ∃ y : Data 26,
      ExecWithin w dvwBlockBCode x y (35 * n + 4) ∧
      dvwBlockOutPost N_out outBase (prev ++ blk) x y ∧
      ∀ r : Fin 26, r ≠ 7 → r ≠ 8 → r ≠ 12 → r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 20 →
        r ≠ 23 → r ≠ 24 → r ≠ 25 → y.regs r = x.regs r := by
  intro N_out blk
  have hN_in : 0 < 4 * n := by omega
  have hN_out : 0 < N_out := by dsimp [N_out]; nlinarith
  have hbd : ∀ val ≤ outBase + 3 + 2 * (prev.length + n) + 4, Fits w val :=
    fun _ hv ↦ hfit.of_le hv
  have hjm1_val : (j - 1).val = j.val - 1 := by
    revert hj1; fin_cases j <;> simp
  have hjp1_val : (j + 1).val = (j.val + 1) % 4 := by fin_cases j <;> rfl
  let subBlk (k : ℕ) : List ℕ :=
    (((List.finRange n).take k).filter fun w' ↦
      ({(j - 1, w'), (j, xp), (j + 1, yp)} : Finset (Fin 4 × Fin n)) ∈ G.edges).map fun w' ↦
        ((j.val - 1) * (n * n) + (w'.val * n + xp.val)) + N_out * v.val
  have hsub_len : ∀ k, (subBlk k).length ≤ k := fun k ↦ by
    dsimp only [subBlk]
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  let Inv (k : ℕ) (y : Data 26) : Prop :=
    k ≤ n ∧ y.regs 18 = k ∧
    y.regs 7 = outBase + 3 + 2 * (prev ++ subBlk k).length ∧
    y.regs 8 = (prev ++ subBlk k).length ∧
    writeListAt y.mem (outBase + 3) ((prev ++ subBlk k).flatMap (decodeBaseList N_out 2)) ∧
    (∀ a < outBase + 3, y.mem a = x.mem a) ∧
    (∀ a ≥ outBase + 3 + 2 * (prev ++ subBlk k).length, y.mem a = x.mem a) ∧
    ∀ r : Fin 26, r ≠ 7 → r ≠ 8 → r ≠ 12 → r ≠ 16 → r ≠ 17 → r ≠ 18 → r ≠ 20 →
      r ≠ 23 → r ≠ 24 → r ≠ 25 → y.regs r = x.regs r
  let x0 := x.set 18 0
  have hInit : Inv 0 x0 := by
    have hb0 : subBlk 0 = [] := by simp [subBlk]
    refine ⟨Nat.zero_le n, rfl, by simp [x0, hb0, hr.2.2.2.2.2.2.1],
      by simp [x0, hb0, hr.2.2.2.2.2.2.2.1], by simpa [x0, hb0] using hws,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun r _ _ _ _ _ h18 _ _ _ _ ↦ by simp [x0, Function.update_of_ne h18]⟩
  have hStep : ∀ y : Data 26, Inv (y.regs 18) y → y.regs 18 < n →
      ∃ z : Data 26, ExecWithin w
        (.seq (.op (.bin .sub 17 13 10)) <|
         .seq (.op (.bin .mul 23 17 3)) <|
         .seq (.op (.bin .add 23 23 18)) <|
         .seq (.op (.bin .mul 24 13 3)) <|
         .seq (.op (.bin .add 24 24 14)) <|
         .seq (.op (.bin .add 17 13 10)) <|
         .seq (.op (.bin .mod 17 17 22)) <|
         .seq (.op (.bin .mul 25 17 3)) <|
         .seq (.op (.bin .add 25 25 15)) <|
         .seq (adjTableQueryCode 3) <|
         .seq (.branch (.eq 16 10)
           (.seq (.op (.bin .sub 20 13 10)) <|
            .seq (.op (.bin .mul 20 20 4)) <|
            .seq (.op (.bin .mul 17 18 3)) <|
            .seq (.op (.bin .add 17 17 14)) <|
            .seq (.op (.bin .add 20 20 17)) <|
            dvwEmitPairCode)
           (.op (.copy 0 0))) <|
         .op (.bin .add 18 18 10)) y z 33 ∧
        Inv (y.regs 18 + 1) z ∧ z.regs 18 = y.regs 18 + 1 := by
    intro y ⟨_, hy18, hy7, hy8, hyws, hym_lt, hym_ge, hyf⟩ hk
    set k := y.regs 18
    let wFin : Fin n := ⟨k, hk⟩
    have hy0 : y.regs 0 = 4 * n := (hyf 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.1
    have hy2 : y.regs 2 = baseTbl := (hyf 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.2.1
    have hy3 : y.regs 3 = n := (hyf 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.2.2.1
    have hy4 : y.regs 4 = n * n := (hyf 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.2.2.2.1
    have hy9 : y.regs 9 = v.val := (hyf 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hr.2.2.2.2.2.2.2.2.1
    have hy10 : y.regs 10 = 1 := (hyf 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hr.2.2.2.2.2.2.2.2.2.1
    have hy13 : y.regs 13 = j.val := (hyf 13 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hr.2.2.2.2.2.2.2.2.2.2.2.1
    have hy14 : y.regs 14 = xp.val := (hyf 14 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hr.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hy15 : y.regs 15 = yp.val := (hyf 15 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hy22 : y.regs 22 = 4 := (hyf 22 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h64n_le : (4 * n) ^ 3 ≤ outBase := by omega
    have hj_lt := j.isLt; have hxp_lt := xp.isLt; have hyp_lt := yp.isLt
    have h4nn_le : 4 * (n * n) ≤ outBase := by
      have h1 : 4 * (n * n) ≤ (4 * n) * (4 * n) := by
        calc 4 * (n * n) = (4 * n) * n := by ring
          _ ≤ (4 * n) * (4 * n) := Nat.mul_le_mul_left (4 * n) (by omega)
      have h2 : (4 * n) * (4 * n) = (4 * n) ^ 2 := (sq _).symm
      have h3 : (4 * n) ^ 2 ≤ (4 * n) ^ 3 := Nat.pow_le_pow_right hN_in (by decide)
      omega
    have h4n_le : 4 * n ≤ outBase :=
      (Nat.le_mul_of_pos_right (4 * n) hn).trans ((by ring_nf; exact le_rfl : (4 * n) * n ≤
        4 * (n * n)).trans h4nn_le)
    have hjm1_n_le : (j.val - 1) * n + k < 4 * n := by
      calc (j.val - 1) * n + k < (j.val - 1) * n + n := Nat.add_lt_add_left hk _
        _ = (j.val - 1 + 1) * n := by ring
        _ ≤ 4 * n := Nat.mul_le_mul_right n (by omega)
    have hj_n_le : j.val * n + xp.val < 4 * n := by
      calc j.val * n + xp.val < j.val * n + n := Nat.add_lt_add_left hxp_lt _
        _ = (j.val + 1) * n := by ring
        _ ≤ 4 * n := Nat.mul_le_mul_right n (by omega)
    have hmod_lt4 : (j.val + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hjp1_n_le : ((j.val + 1) % 4) * n + yp.val < 4 * n := by
      calc ((j.val + 1) % 4) * n + yp.val < ((j.val + 1) % 4) * n + n :=
            Nat.add_lt_add_left hyp_lt _
        _ = ((j.val + 1) % 4 + 1) * n := by ring
        _ ≤ 4 * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hmod_lt4)
    obtain ⟨s4, eLoadU, hs4_mem, hs4_23, hs4_24, hs4_25, hs4_f⟩ :
        ∃ s4 : Data 26,
          (∀ {tail : Code .standard 26} {z : Data 26} {t : ℕ},
            ExecWithin w tail s4 z t →
            ExecWithin w
              (.seq (.op (.bin .sub 17 13 10)) <|
               .seq (.op (.bin .mul 23 17 3)) <|
               .seq (.op (.bin .add 23 23 18)) <|
               .seq (.op (.bin .mul 24 13 3)) <|
               .seq (.op (.bin .add 24 24 14)) <|
               .seq (.op (.bin .add 17 13 10)) <|
               .seq (.op (.bin .mod 17 17 22)) <|
               .seq (.op (.bin .mul 25 17 3)) <|
               .seq (.op (.bin .add 25 25 15)) tail) y z (9 + t)) ∧
          s4.mem = y.mem ∧
          s4.regs 23 = (j.val - 1) * n + k ∧
          s4.regs 24 = j.val * n + xp.val ∧
          s4.regs 25 = ((j.val + 1) % 4) * n + yp.val ∧
          ∀ r : Fin 26, r ≠ 17 → r ≠ 23 → r ≠ 24 → r ≠ 25 → s4.regs r = y.regs r := by
      let a1 := y.set 17 (j.val - 1)
      let a2 := a1.set 23 ((j.val - 1) * n)
      let a3 := a2.set 23 ((j.val - 1) * n + k)
      let a4 := a3.set 24 (j.val * n)
      let a5 := a4.set 24 (j.val * n + xp.val)
      let a6 := a5.set 17 (j.val + 1)
      let a7 := a6.set 17 ((j.val + 1) % 4)
      let a8 := a7.set 25 (((j.val + 1) % 4) * n)
      let a9 := a8.set 25 (((j.val + 1) % 4) * n + yp.val)
      have e1 : ExecWithin w (.op (.bin .sub 17 13 10)) y a1 1 := by
        simpa [a1, BinOp.eval, hy13, hy10] using
          ExecWithin.bin (f := .sub) (d := 17) (i := 13) (j := 10) (x := y)
            (by simpa [BinOp.eval, hy13, hy10] using (hbd (j.val - 1) (by omega)))
      have e2 : ExecWithin w (.op (.bin .mul 23 17 3)) a1 a2 1 := by
        simpa [a2, a1, BinOp.eval, hy3] using
          ExecWithin.bin (f := .mul) (d := 23) (i := 17) (j := 3) (x := a1)
            (by simpa [a1, BinOp.eval, hy3] using (hbd ((j.val - 1) * n) (by omega)))
      have e3 : ExecWithin w (.op (.bin .add 23 23 18)) a2 a3 1 := by
        simpa [a3, a2, a1, Data.set_set, BinOp.eval, k] using
          ExecWithin.bin (f := .add) (d := 23) (i := 23) (j := 18) (x := a2)
            (by simpa [a2, a1, BinOp.eval, k] using (hbd ((j.val - 1) * n + k) (by omega)))
      have e4 : ExecWithin w (.op (.bin .mul 24 13 3)) a3 a4 1 := by
        simpa [a4, a3, a2, a1, BinOp.eval, hy13, hy3] using
          ExecWithin.bin (f := .mul) (d := 24) (i := 13) (j := 3) (x := a3)
            (by simpa [a3, a2, a1, BinOp.eval, hy13, hy3] using (hbd (j.val * n) (by omega)))
      have e5 : ExecWithin w (.op (.bin .add 24 24 14)) a4 a5 1 := by
        simpa [a5, a4, a3, a2, a1, Data.set_set, BinOp.eval, hy14] using
          ExecWithin.bin (f := .add) (d := 24) (i := 24) (j := 14) (x := a4)
            (by simpa [a4, a3, a2, a1, BinOp.eval, hy14] using
              (hbd (j.val * n + xp.val) (by omega)))
      have e6 : ExecWithin w (.op (.bin .add 17 13 10)) a5 a6 1 := by
        simpa [a6, a5, a4, a3, a2, a1, BinOp.eval, hy13, hy10] using
          ExecWithin.bin (f := .add) (d := 17) (i := 13) (j := 10) (x := a5)
            (by simpa [a5, a4, a3, a2, a1, BinOp.eval, hy13, hy10] using
              (hbd (j.val + 1) (by omega)))
      have e7 : ExecWithin w (.op (.bin .mod 17 17 22)) a6 a7 1 := by
        simpa [a7, a6, a5, a4, a3, a2, a1, Data.set_set, BinOp.eval, hy22] using
          ExecWithin.bin (f := .mod) (d := 17) (i := 17) (j := 22) (x := a6)
            (by simpa [a6, a5, a4, a3, a2, a1, BinOp.eval, hy22] using
              (hbd ((j.val + 1) % 4) (by omega)))
      have e8 : ExecWithin w (.op (.bin .mul 25 17 3)) a7 a8 1 := by
        simpa [a8, a7, a6, a5, a4, a3, a2, a1, BinOp.eval, hy3] using
          ExecWithin.bin (f := .mul) (d := 25) (i := 17) (j := 3) (x := a7)
            (by simpa [a7, a6, a5, a4, a3, a2, a1, BinOp.eval, hy3] using
              (hbd (((j.val + 1) % 4) * n) (by omega)))
      have e9 : ExecWithin w (.op (.bin .add 25 25 15)) a8 a9 1 := by
        simpa [a9, a8, a7, a6, a5, a4, a3, a2, a1, Data.set_set, BinOp.eval, hy15] using
          ExecWithin.bin (f := .add) (d := 25) (i := 25) (j := 15) (x := a8)
            (by simpa [a8, a7, a6, a5, a4, a3, a2, a1, BinOp.eval, hy15] using
              (hbd (((j.val + 1) % 4) * n + yp.val) (by omega)))
      refine ⟨a9, fun htail ↦ ?_,
        rfl, by simp [a9, a8, a7, a6, a5, a4, a3], by simp [a9, a8, a7, a6, a5],
        by simp [a9], fun r h17 h23 h24 h25 ↦ ?_⟩
      · have he9 := e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq
          (e9.seq htail))))))))
        exact he9.mono (by omega)
      · simp [a9, a8, a7, a6, a5, a4, a3, a2, a1, Function.update_of_ne h17,
          Function.update_of_ne h23, Function.update_of_ne h24, Function.update_of_ne h25]
    let uVec : Fin 3 → Fin (4 * n) :=
      ![partiteVertexEquiv 4 n (j - 1, wFin), partiteVertexEquiv 4 n (j, xp),
        partiteVertexEquiv 4 n (j + 1, yp)]
    have hs4_adj : ∀ u : Fin 3 → Fin (4 * n),
        s4.mem (baseTbl + listBaseCode (4 * n) (List.ofFn fun r : Fin 3 ↦ (u r).val)) =
          if (Finset.univ.image u) ∈ (toFinUniform G).edges then 1 else 0 := fun u ↦ by
      have hg_lt : listBaseCode (4 * n) (List.ofFn fun r : Fin 3 ↦ (u r).val) < (4 * n) ^ 3 := by
        have hlen : (List.ofFn fun r : Fin 3 ↦ (u r).val).length = 3 := List.length_ofFn
        conv => rhs; rw [← hlen]
        refine listBaseCode_lt_pow hN_in fun v' hv' ↦ ?_
        obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv'; exact (u r).isLt
      rw [hs4_mem, hym_lt _ (by omega)]
      exact hadj u
    obtain ⟨s5, eQuery, hs5_mem, hs5_16, hs5_f⟩ :=
      exec_adjTableQueryCode (w := w) (baseTbl := baseTbl) hN_in (toFinUniform G) uVec s4
        ((hs4_f 0 (by decide) (by decide) (by decide) (by decide)).trans hy0)
        ((hs4_f 2 (by decide) (by decide) (by decide) (by decide)).trans hy2)
        (fun r ↦ by
          fin_cases r
          · simp [hs4_23, uVec, hjm1_val, wFin]
          · simp [hs4_24, uVec]
          · simp [hs4_25, uVec, hjp1_val])
        hs4_adj
        (hbd _ (by omega))
    simp only [uVec, mem_toFinUniform_triple_iff] at hs5_16
    change s5.regs 16 = _ at hs5_16
    have hs5_reg : ∀ r : Fin 26, r ≠ 12 → r ≠ 16 → r ≠ 17 → r ≠ 23 → r ≠ 24 → r ≠ 25 →
        s5.regs r = y.regs r := fun r h12 h16 h17 h23 h24 h25 ↦
      (hs5_f r h12 h16 h17).trans (hs4_f r h17 h23 h24 h25)
    have hs5_10 : s5.regs 10 = 1 :=
      (hs5_reg 10 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hy10
    have hs5_18 : s5.regs 18 = k :=
      hs5_reg 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hcur_len : (prev ++ subBlk k).length ≤ prev.length + k := by
      rw [List.length_append]; have := hsub_len k; omega
    have hsub_succ : subBlk (k + 1) =
        if ({(j - 1, wFin), (j, xp), (j + 1, yp)} : Finset (Fin 4 × Fin n)) ∈ G.edges
        then subBlk k ++ [((j.val - 1) * (n * n) + (k * n + xp.val)) + N_out * v.val]
        else subBlk k := by
      dsimp only [subBlk]
      rw [finRange_take_succ hk, List.filter_append, List.filter_singleton, List.map_append]
      by_cases hmem : ({(j - 1, wFin), (j, xp), (j + 1, yp)} : Finset (Fin 4 × Fin n)) ∈ G.edges <;>
        simp [hmem, wFin]
    by_cases hmem : ({(j - 1, wFin), (j, xp), (j + 1, yp)} : Finset (Fin 4 × Fin n)) ∈ G.edges
    · have hc_pos : Cond.Holds (.eq 16 10) s5 := by
        simp [Cond.holds_eq, hs5_16, hs5_10, hmem]
      have hs5_3 : s5.regs 3 = n :=
        (hs5_reg 3 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hy3
      have hs5_4 : s5.regs 4 = n * n :=
        (hs5_reg 4 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hy4
      have hs5_13 : s5.regs 13 = j.val :=
        (hs5_reg 13 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hy13
      have hs5_14 : s5.regs 14 = xp.val :=
        (hs5_reg 14 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hy14
      have hkn_lt : k * n + xp.val < n * n := by
        calc k * n + xp.val < k * n + n := Nat.add_lt_add_left hxp_lt _
          _ = (k + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
      have hu_lt_N : (j.val - 1) * (n * n) + (k * n + xp.val) < N_out := by
        dsimp only [N_out]
        calc (j.val - 1) * (n * n) + (k * n + xp.val)
            < (j.val - 1) * (n * n) + n * n := Nat.add_lt_add_left hkn_lt _
          _ = (j.val - 1 + 1) * (n * n) := by ring
          _ ≤ 4 * (n * n) := Nat.mul_le_mul_right _ (by omega)
      have hNout_le : N_out ≤ outBase := h4nn_le
      let t1 := s5.set 20 (j.val - 1)
      let t2 := t1.set 20 ((j.val - 1) * (n * n))
      let t3a := t2.set 17 (k * n)
      let t4 := t3a.set 17 (k * n + xp.val)
      let t5 := t4.set 20 ((j.val - 1) * (n * n) + (k * n + xp.val))
      have et1 : ExecWithin w (.op (.bin .sub 20 13 10)) s5 t1 1 := by
        simpa [t1, BinOp.eval, hs5_13, hs5_10] using
          ExecWithin.bin (f := .sub) (d := 20) (i := 13) (j := 10) (x := s5)
            (by simpa [BinOp.eval, hs5_13, hs5_10] using (hbd (j.val - 1) (by omega)))
      have et2 : ExecWithin w (.op (.bin .mul 20 20 4)) t1 t2 1 := by
        simpa [t2, t1, Data.set_set, BinOp.eval, hs5_4] using
          ExecWithin.bin (f := .mul) (d := 20) (i := 20) (j := 4) (x := t1)
            (by simpa [t1, BinOp.eval, hs5_4] using
              (hbd ((j.val - 1) * (n * n)) (by omega)))
      have et3 : ExecWithin w (.op (.bin .mul 17 18 3)) t2 t3a 1 := by
        simpa [t3a, t2, t1, BinOp.eval, hs5_18, hs5_3] using
          ExecWithin.bin (f := .mul) (d := 17) (i := 18) (j := 3) (x := t2)
            (by simpa [t2, t1, BinOp.eval, hs5_18, hs5_3] using (hbd (k * n) (by omega)))
      have et4 : ExecWithin w (.op (.bin .add 17 17 14)) t3a t4 1 := by
        simpa [t4, t3a, t2, t1, Data.set_set, BinOp.eval, hs5_14] using
          ExecWithin.bin (f := .add) (d := 17) (i := 17) (j := 14) (x := t3a)
            (by simpa [t3a, t2, t1, BinOp.eval, hs5_14] using
              (hbd (k * n + xp.val) (by omega)))
      have et5 : ExecWithin w (.op (.bin .add 20 20 17)) t4 t5 1 := by
        simpa [t5, t4, t3a, t2, t1, Data.set_set, BinOp.eval] using
          ExecWithin.bin (f := .add) (d := 20) (i := 20) (j := 17) (x := t4)
            (by simpa [t4, t3a, t2, t1, BinOp.eval] using
              (hbd ((j.val - 1) * (n * n) + (k * n + xp.val)) (by dsimp [N_out] at hu_lt_N; omega)))
      obtain ⟨t6, eEmit, ht6_7, ht6_8, ht6_ws, ht6_mem, ht6_f⟩ :=
        exec_dvwEmitPairCode (w := w) (outBase := outBase) hN_out hu_lt_N v.isLt
          (emitted := prev ++ subBlk k) (x := t5)
          (by simp [t5, t4, t3a, t2, t1, hs5_reg 7 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hy7])
          (by simp [t5, t4, t3a, t2, t1, hs5_reg 8 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hy8])
          (by simp [t5, t4, t3a, t2, t1, hs5_reg 9 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide), hy9])
          (by simp [t5, t4, t3a, t2, t1, hs5_10])
          rfl
          (by simpa [t5, t4, t3a, t2, t1, hs5_mem, hs4_mem] using hyws)
          (hbd _ (by omega))
      obtain ⟨n1, hn1, heT⟩ := (et1.seq (et2.seq (et3.seq (et4.seq (et5.seq eEmit)))))
      have eBr : ExecWithin w (.branch (.eq 16 10)
          (.seq (.op (.bin .sub 20 13 10)) <|
           .seq (.op (.bin .mul 20 20 4)) <|
           .seq (.op (.bin .mul 17 18 3)) <|
           .seq (.op (.bin .add 17 17 14)) <|
           .seq (.op (.bin .add 20 20 17)) <|
           dvwEmitPairCode)
          (.op (.copy 0 0))) s5 t6 11 :=
        ⟨n1 + 1, by omega, .branch_pos hc_pos heT⟩
      have ht6_18 : t6.regs 18 = k :=
        (ht6_f 18 (by decide) (by decide)).trans (by simp [t5, t4, t3a, t2, t1, hs5_18])
      have ht6_10 : t6.regs 10 = 1 :=
        (ht6_f 10 (by decide) (by decide)).trans (by simp [t5, t4, t3a, t2, t1, hs5_10])
      let z := t6.set 18 (k + 1)
      have eInc : ExecWithin w (.op (.bin .add 18 18 10)) t6 z 1 := by
        simpa [z, BinOp.eval, ht6_18, ht6_10] using
          ExecWithin.bin (f := .add) (d := 18) (i := 18) (j := 10) (x := t6)
            (by simpa [BinOp.eval, ht6_18, ht6_10] using (hbd (k + 1) (by omega)))
      have hcur_eq : prev ++ subBlk (k + 1) =
          (prev ++ subBlk k) ++ [((j.val - 1) * (n * n) + (k * n + xp.val)) + N_out * v.val] := by
        rw [hsub_succ, ite_eq_left hmem, List.append_assoc]
      refine ⟨z, (eLoadU (eQuery.seq (eBr.seq eInc))).mono (by omega),
        ⟨Nat.succ_le_of_lt hk, by simp [z],
          by simp [z, hcur_eq, ht6_7], by simp [z, hcur_eq, ht6_8],
          by simpa [z, hcur_eq] using ht6_ws,
          fun a ha ↦ by
            simp only [z, Data.set_mem]
            rw [ht6_mem a (by omega)]
            simpa [t5, t4, t3a, t2, t1, hs5_mem, hs4_mem] using hym_lt a ha,
          fun a ha ↦ by
            simp only [z, Data.set_mem]
            rw [hcur_eq, List.length_append, List.length_singleton] at ha
            rw [ht6_mem a (by omega)]
            simpa [t5, t4, t3a, t2, t1, hs5_mem, hs4_mem] using hym_ge a (by omega),
          fun r h7 h8 h12 h16 h17 h18 h20 h23 h24 h25 ↦ by
            simp only [z, Data.set_regs, Function.update_of_ne h18]
            rw [ht6_f r h7 h8]
            simp only [t5, t4, t3a, t2, t1, Data.set_regs, Function.update_of_ne h17,
              Function.update_of_ne h20]
            exact (hs5_reg r h12 h16 h17 h23 h24 h25).trans
              (hyf r h7 h8 h12 h16 h17 h18 h20 h23 h24 h25)⟩,
        by simp [z]⟩
    · have hc_neg : ¬Cond.Holds (.eq 16 10) s5 := by
        simp [Cond.holds_eq, hs5_16, hs5_10, hmem]
      let t6 := s5.set 0 (s5.regs 0)
      have eBr : ExecWithin w (.branch (.eq 16 10)
          (.seq (.op (.bin .sub 20 13 10)) <|
           .seq (.op (.bin .mul 20 20 4)) <|
           .seq (.op (.bin .mul 17 18 3)) <|
           .seq (.op (.bin .add 17 17 14)) <|
           .seq (.op (.bin .add 20 20 17)) <|
           dvwEmitPairCode)
          (.op (.copy 0 0))) s5 t6 3 :=
        ⟨1 + 2, by omega, .branch_neg hc_neg Exec.copy⟩
      let z := t6.set 18 (k + 1)
      have eInc : ExecWithin w (.op (.bin .add 18 18 10)) t6 z 1 := by
        simpa [z, t6, BinOp.eval, hs5_18, hs5_10] using
          ExecWithin.bin (f := .add) (d := 18) (i := 18) (j := 10) (x := t6)
            (by simpa [t6, BinOp.eval, hs5_18, hs5_10] using (hbd (k + 1) (by omega)))
      have hcur_eq : prev ++ subBlk (k + 1) = prev ++ subBlk k := by
        rw [hsub_succ, ite_eq_right hmem]
      refine ⟨z, (eLoadU (eQuery.seq (eBr.seq eInc))).mono (by omega),
        ⟨Nat.succ_le_of_lt hk, by simp [z],
          by
            simp [z, t6, hcur_eq, hs5_reg 7 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide), hy7],
          by
            simp [z, t6, hcur_eq, hs5_reg 8 (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide), hy8],
          by simpa [z, t6, hcur_eq, hs5_mem, hs4_mem] using hyws,
          fun a ha ↦ by simpa [z, t6, hs5_mem, hs4_mem] using hym_lt a ha,
          fun a ha ↦ by
            rw [hcur_eq] at ha
            simpa [z, t6, hs5_mem, hs4_mem] using hym_ge a ha,
          fun r h7 h8 h12 h16 h17 h18 h20 h23 h24 h25 ↦ by
            have ht6_r : t6.regs r = s5.regs r := by by_cases h0 : r = 0 <;> simp [t6, h0]
            simp only [z, Data.set_regs, Function.update_of_ne h18, ht6_r]
            exact (hs5_reg r h12 h16 h17 h23 h24 h25).trans
              (hyf r h7 h8 h12 h16 h17 h18 h20 h23 h24 h25)⟩,
        by simp [z]⟩
  have hx0_18 : x0.regs 18 = 0 := rfl
  obtain ⟨yEnd, eLoop, hEnd, _⟩ := ExecWithin.loop_count Inv
    (fun _ hy ↦ (hy.2.2.2.2.2.2.2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.2.2.1)
    hStep (by rw [hx0_18]; exact Nat.zero_le n) (hx0_18.symm ▸ hInit)
  have hsub_n : subBlk n = blk := by
    dsimp only [subBlk, blk]; rw [List.take_of_length_le (by simp)]
  dsimp only [Inv] at hEnd
  rw [hsub_n] at hEnd
  exact ⟨yEnd, ((ExecWithin.const (B := .standard) (fits_zero w)).seq eLoop).mono
      (by rw [hx0_18, Nat.sub_zero]; omega),
    ⟨hEnd.2.2.1, hEnd.2.2.2.1, hEnd.2.2.2.2.1, hEnd.2.2.2.2.2.1, hEnd.2.2.2.2.2.2.1⟩,
    hEnd.2.2.2.2.2.2.2⟩

/-- Execution certificate for `dvwBlockCCode`. -/
theorem exec_dvwBlockC {w n outBase : ℕ} (hn : 1 ≤ n)
    (v : Fin (4 * (n * n))) (j : Fin 4) (xp yp : Fin n) (prev : List ℕ) (x : Data 26)
    (h4nn : 4 * (n * n) ≤ outBase)
    (hr : x.regs 3 = n ∧ x.regs 4 = n * n ∧
      x.regs 7 = outBase + 3 + 2 * prev.length ∧ x.regs 8 = prev.length ∧
      x.regs 9 = v.val ∧ x.regs 10 = 1 ∧ x.regs 13 = j.val ∧
      x.regs 14 = xp.val ∧ x.regs 15 = yp.val)
    (hws : writeListAt x.mem (outBase + 3) (prev.flatMap (decodeBaseList (4 * (n * n)) 2)))
    (hfit : Fits w (outBase + 3 + 2 * (prev.length + n) + 4)) :
    let N_out := 4 * (n * n)
    let blk := ((List.finRange n).filter fun x' ↦ x'.val < xp.val).map fun x' ↦
      (j.val * (n * n) + (x'.val * n + yp.val)) + N_out * v.val
    ∃ y : Data 26,
      ExecWithin w dvwBlockCCode x y (15 * n + 4) ∧
      dvwBlockOutPost N_out outBase (prev ++ blk) x y ∧
      ∀ r : Fin 26, r ≠ 7 → r ≠ 8 → r ≠ 17 → r ≠ 18 → r ≠ 20 → y.regs r = x.regs r := by
  intro N_out blk
  have hN_out : 0 < N_out := by dsimp [N_out]; nlinarith
  have hbd : ∀ val ≤ outBase + 3 + 2 * (prev.length + n) + 4, Fits w val :=
    fun _ hv ↦ hfit.of_le hv
  let subBlk (k : ℕ) : List ℕ :=
    (((List.finRange n).take k).filter fun x' ↦ x'.val < xp.val).map fun x' ↦
      (j.val * (n * n) + (x'.val * n + yp.val)) + N_out * v.val
  have hsub_len : ∀ k, (subBlk k).length ≤ k := fun _ ↦
    length_map_filter_take_finRange_le _ _
  let Inv (k : ℕ) (y : Data 26) : Prop :=
    k ≤ n ∧ y.regs 18 = k ∧
    dvwBlockOutPost N_out outBase (prev ++ subBlk k) x y ∧
    ∀ r : Fin 26, r ≠ 7 → r ≠ 8 → r ≠ 17 → r ≠ 18 → r ≠ 20 → y.regs r = x.regs r
  let x0 := x.set 18 0
  have hInit : Inv 0 x0 := by
    have hb0 : subBlk 0 = [] := by simp [subBlk]
    refine ⟨Nat.zero_le n, rfl, ⟨by simp [x0, hb0, hr.2.2.1], by simp [x0, hb0, hr.2.2.2.1],
      by simpa [x0, hb0] using hws, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
      fun r _ _ _ h18 _ ↦ by simp [x0, Function.update_of_ne h18]⟩
  have hStep : ∀ y : Data 26, Inv (y.regs 18) y → y.regs 18 < n →
      ∃ z : Data 26, ExecWithin w
        (.seq (.branch (.lt 18 14)
          (.seq (.op (.bin .mul 20 13 4)) <|
           .seq (.op (.bin .mul 17 18 3)) <|
           .seq (.op (.bin .add 17 17 15)) <|
           .seq (.op (.bin .add 20 20 17)) <|
           dvwEmitPairCode)
          (.op (.copy 0 0))) <|
         .op (.bin .add 18 18 10)) y z 12 ∧
        Inv (y.regs 18 + 1) z ∧ z.regs 18 = y.regs 18 + 1 := by
    intro y ⟨_, _, ⟨hy7, hy8, hyws, hym_lt, hym_ge⟩, hyf⟩ hk
    set k := y.regs 18
    let xFin : Fin n := ⟨k, hk⟩
    have hy3 : y.regs 3 = n := (hyf 3 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.1
    have hy4 : y.regs 4 = n * n := (hyf 4 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.2.1
    have hy9 : y.regs 9 = v.val := (hyf 9 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.2.2.2.2.1
    have hy10 : y.regs 10 = 1 := (hyf 10 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.2.2.2.2.2.1
    have hy13 : y.regs 13 = j.val := (hyf 13 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.2.2.2.2.2.2.1
    have hy14 : y.regs 14 = xp.val := (hyf 14 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.2.2.2.2.2.2.2.1
    have hy15 : y.regs 15 = yp.val := (hyf 15 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.2.2.2.2.2.2.2.2
    have hcur_len : (prev ++ subBlk k).length ≤ prev.length + k := by
      rw [List.length_append]; have := hsub_len k; omega
    have hj_lt := j.isLt; have hxp_lt := xp.isLt; have hyp_lt := yp.isLt
    have hsub_succ : subBlk (k + 1) =
        if k < xp.val
        then subBlk k ++ [(j.val * (n * n) + (k * n + yp.val)) + N_out * v.val]
        else subBlk k := by
      dsimp only [subBlk]
      rw [finRange_take_succ hk, List.filter_append, List.filter_singleton, List.map_append]
      by_cases hlt : k < xp.val <;> simp [hlt]
    by_cases hlt : k < xp.val
    · have hc_pos : Cond.Holds (.lt 18 14) y := by simp [Cond.holds_lt, k, hy14, hlt]
      have hkn_lt : k * n + yp.val < n * n := by
        calc k * n + yp.val < k * n + n := Nat.add_lt_add_left hyp_lt _
          _ = (k + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
      have hu_lt_N : j.val * (n * n) + (k * n + yp.val) < N_out := by
        dsimp only [N_out]
        calc j.val * (n * n) + (k * n + yp.val)
            < j.val * (n * n) + n * n := Nat.add_lt_add_left hkn_lt _
          _ = (j.val + 1) * (n * n) := by ring
          _ ≤ 4 * (n * n) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj_lt)
      have hNout_le : N_out ≤ outBase := h4nn
      let t1 := y.set 20 (j.val * (n * n))
      let t2 := t1.set 17 (k * n)
      let t3 := t2.set 17 (k * n + yp.val)
      let t4 := t3.set 20 (j.val * (n * n) + (k * n + yp.val))
      have et1 : ExecWithin w (.op (.bin .mul 20 13 4)) y t1 1 := by
        simpa [t1, BinOp.eval, hy13, hy4] using
          ExecWithin.bin (f := .mul) (d := 20) (i := 13) (j := 4) (x := y)
            (by simpa [BinOp.eval, hy13, hy4] using (hbd (j.val * (n * n)) (by omega)))
      have et2 : ExecWithin w (.op (.bin .mul 17 18 3)) t1 t2 1 := by
        simpa [t2, t1, BinOp.eval, k, hy3] using
          ExecWithin.bin (f := .mul) (d := 17) (i := 18) (j := 3) (x := t1)
            (by simpa [t1, BinOp.eval, k, hy3] using (hbd (k * n) (by omega)))
      have et3 : ExecWithin w (.op (.bin .add 17 17 15)) t2 t3 1 := by
        simpa [t3, t2, t1, Data.set_set, BinOp.eval, hy15] using
          ExecWithin.bin (f := .add) (d := 17) (i := 17) (j := 15) (x := t2)
            (by simpa [t2, t1, BinOp.eval, hy15] using (hbd (k * n + yp.val) (by omega)))
      have et4 : ExecWithin w (.op (.bin .add 20 20 17)) t3 t4 1 := by
        simpa [t4, t3, t2, t1, Data.set_set, BinOp.eval] using
          ExecWithin.bin (f := .add) (d := 20) (i := 20) (j := 17) (x := t3)
            (by simpa [t3, t2, t1, BinOp.eval] using
              (hbd (j.val * (n * n) + (k * n + yp.val)) (by dsimp [N_out] at hu_lt_N; omega)))
      obtain ⟨t5, eEmit, ht5_7, ht5_8, ht5_ws, ht5_mem, ht5_f⟩ :=
        exec_dvwEmitPairCode (w := w) (outBase := outBase) hN_out hu_lt_N v.isLt
          (emitted := prev ++ subBlk k) (x := t4)
          (by simp [t4, t3, t2, t1, hy7])
          (by simp [t4, t3, t2, t1, hy8])
          (by simp [t4, t3, t2, t1, hy9])
          (by simp [t4, t3, t2, t1, hy10])
          rfl
          (by simpa [t4, t3, t2, t1] using hyws)
          (hbd _ (by omega))
      obtain ⟨n1, hn1, heT⟩ := (et1.seq (et2.seq (et3.seq (et4.seq eEmit))))
      have eBr : ExecWithin w (.branch (.lt 18 14)
          (.seq (.op (.bin .mul 20 13 4)) <|
           .seq (.op (.bin .mul 17 18 3)) <|
           .seq (.op (.bin .add 17 17 15)) <|
           .seq (.op (.bin .add 20 20 17)) <|
           dvwEmitPairCode)
          (.op (.copy 0 0))) y t5 10 :=
        ⟨n1 + 1, by omega, .branch_pos hc_pos heT⟩
      have ht5_18 : t5.regs 18 = k :=
        (ht5_f 18 (by decide) (by decide)).trans (by simp [t4, t3, t2, t1, k])
      have ht5_10 : t5.regs 10 = 1 :=
        (ht5_f 10 (by decide) (by decide)).trans (by simp [t4, t3, t2, t1, hy10])
      let z := t5.set 18 (k + 1)
      have eInc : ExecWithin w (.op (.bin .add 18 18 10)) t5 z 1 := by
        simpa [z, BinOp.eval, ht5_18, ht5_10] using
          ExecWithin.bin (f := .add) (d := 18) (i := 18) (j := 10) (x := t5)
            (by simpa [BinOp.eval, ht5_18, ht5_10] using (hbd (k + 1) (by omega)))
      have hcur_eq : prev ++ subBlk (k + 1) =
          (prev ++ subBlk k) ++ [(j.val * (n * n) + (k * n + yp.val)) + N_out * v.val] := by
        rw [hsub_succ, ite_eq_left hlt, List.append_assoc]
      refine ⟨z, (eBr.seq eInc).mono (by omega),
        ⟨Nat.succ_le_of_lt hk, by simp [z],
          ⟨by simp [z, hcur_eq, ht5_7], by simp [z, hcur_eq, ht5_8],
           by simpa [z, hcur_eq] using ht5_ws,
           fun a ha ↦ by
             simp only [z, Data.set_mem]; rw [ht5_mem a (by omega)]
             simpa [t4, t3, t2, t1] using hym_lt a ha,
           fun a ha ↦ by
             simp only [z, Data.set_mem]
             rw [hcur_eq, List.length_append, List.length_singleton] at ha
             rw [ht5_mem a (by omega)]
             simpa [t4, t3, t2, t1] using hym_ge a (by omega)⟩,
          fun r h7 h8 h17 h18 h20 ↦ by
            simp only [z, Data.set_regs, Function.update_of_ne h18]
            rw [ht5_f r h7 h8]
            simp only [t4, t3, t2, t1, Data.set_regs, Function.update_of_ne h17,
              Function.update_of_ne h20]
            exact hyf r h7 h8 h17 h18 h20⟩,
        by simp [z]⟩
    · have hc_neg : ¬Cond.Holds (.lt 18 14) y := by simp [Cond.holds_lt, k, hy14, hlt]
      let t5 := y.set 0 (y.regs 0)
      have eBr : ExecWithin w (.branch (.lt 18 14)
          (.seq (.op (.bin .mul 20 13 4)) <|
           .seq (.op (.bin .mul 17 18 3)) <|
           .seq (.op (.bin .add 17 17 15)) <|
           .seq (.op (.bin .add 20 20 17)) <|
           dvwEmitPairCode)
          (.op (.copy 0 0))) y t5 3 :=
        ⟨1 + 2, by omega, .branch_neg hc_neg Exec.copy⟩
      let z := t5.set 18 (k + 1)
      have eInc : ExecWithin w (.op (.bin .add 18 18 10)) t5 z 1 := by
        simpa [z, t5, BinOp.eval, k, hy10] using
          ExecWithin.bin (f := .add) (d := 18) (i := 18) (j := 10) (x := t5)
            (by simpa [t5, BinOp.eval, k, hy10] using (hbd (k + 1) (by omega)))
      have hcur_eq : prev ++ subBlk (k + 1) = prev ++ subBlk k := by
        rw [hsub_succ, ite_eq_right hlt]
      refine ⟨z, (eBr.seq eInc).mono (by omega),
        ⟨Nat.succ_le_of_lt hk, by simp [z],
          ⟨by simp [z, t5, hcur_eq, hy7], by simp [z, t5, hcur_eq, hy8],
           by simpa [z, t5, hcur_eq] using hyws,
           fun a ha ↦ by simpa [z, t5] using hym_lt a ha,
           fun a ha ↦ by rw [hcur_eq] at ha; simpa [z, t5] using hym_ge a ha⟩,
          fun r h7 h8 h17 h18 h20 ↦ by
            have ht5_r : t5.regs r = y.regs r := by by_cases h0 : r = 0 <;> simp [t5, h0]
            simp only [z, Data.set_regs, Function.update_of_ne h18, ht5_r]
            exact hyf r h7 h8 h17 h18 h20⟩,
        by simp [z]⟩
  have hx0_18 : x0.regs 18 = 0 := rfl
  obtain ⟨yEnd, eLoop, hEnd, _⟩ := ExecWithin.loop_count Inv
    (fun _ hy ↦ (hy.2.2.2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hr.1)
    hStep (hx0_18.symm ▸ Nat.zero_le n) (hx0_18.symm ▸ hInit)
  have hsub_n : subBlk n = blk :=
    congrArg (fun l : List (Fin n) ↦ (l.filter fun x' ↦ x'.val < xp.val).map fun x' ↦
      (j.val * (n * n) + (x'.val * n + yp.val)) + N_out * v.val)
      (List.take_of_length_le (by simp : (List.finRange n).length ≤ n))
  dsimp only [Inv] at hEnd
  rw [hsub_n] at hEnd
  exact ⟨yEnd, ((ExecWithin.const (B := .standard) (fits_zero w)).seq eLoop).mono
      (by rw [hx0_18, Nat.sub_zero]; omega),
    hEnd.2.2.1, hEnd.2.2.2⟩


end Papers.arxiv_2505_17314

end
