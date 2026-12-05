module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964,
   https://arxiv.org/abs/2506.16964. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16964.Toffoli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Parametric Unary to `(n, r)`-Unary Circuit Core (Lemma 7)

This module defines the block-parametric 2-step circuit `u2nrBlocksOn` underlying **Lemma 7**
(`lemma:u2nr`, `main.tex:429-439, 600-642`) and proves its elementarity, wire support, size/depth
bounds, and layer-by-layer classical actions. The end-to-end semantics and standalone Lemma 7
theorem live in `Papers.arxiv_2506_16964.U2NR`.
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

private theorem circuitSize_flatten_map_u2 {N : ℕ} {α : Type*} (L : List α)
    (f : α → Circuit N) (B : ℕ) (hB : ∀ a ∈ L, circuitSize (f a) ≤ B) :
    circuitSize (L.map f).flatten ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, circuitSize_append, List.length_cons,
      Nat.add_mul, one_mul]
    have h1 := hB a (by simp)
    have h2 := ih fun x hx => hB x (by simp [hx])
    omega

private theorem circuitSize_flatten_le_sum_u2 {N : ℕ} {α : Type*} (L : List α)
    (f : α → Circuit N) (g : α → ℕ) (hg : ∀ a ∈ L, circuitSize (f a) ≤ g a) :
    circuitSize (L.map f).flatten ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, circuitSize_append, List.sum_cons]
    have h1 := hg a (by simp)
    have h2 := ih fun x hx => hg x (by simp [hx])
    omega

private theorem flatMap_eq_flatten_map_u2 {α β : Type*} (L : List α) (f : α → List β) :
    L.flatMap f = (L.map f).flatten := by
  induction L with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

private theorem sum_filter_length_eq {α β : Type*} [DecidableEq β]
    (as : List α) (bs : List β) (hbs : bs.Nodup) (f : α → β) (hf : ∀ a ∈ as, f a ∈ bs) :
    (bs.map fun b => (as.filter fun a => decide (f a = b)).length).sum = as.length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have hfa : f a ∈ bs := hf a (by simp)
    have hrest := ih (fun x hx => hf x (by simp [hx]))
    have hadd : ∀ (l : List β), l.Nodup →
        (l.map fun b => ((a :: as).filter fun x => decide (f x = b)).length).sum =
          (if f a ∈ l then 1 else 0) +
          (l.map fun b => (as.filter fun x => decide (f x = b)).length).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons b l ihl =>
        have hnd := List.nodup_cons.mp hl
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihl hnd.2, List.filter_cons]
        by_cases hfab : f a = b
        · simp only [hfab, decide_true, ↓reduceIte, List.length_cons, List.mem_cons, true_or,
            hnd.1]
          omega
        · simp only [hfab, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, false_or]
          omega
    rw [hadd bs hbs]
    simp only [hfa, ↓reduceIte, hrest, List.length_cons]
    omega

private theorem circuitDepth_flatten_le_of_pairwise_u2 {N : ℕ} (L : List (Circuit N)) (d : ℕ)
    (hdisj : L.Pairwise DisjointWires) (hd : ∀ C ∈ L, circuitDepth C ≤ d) :
    circuitDepth L.flatten ≤ d := by
  induction L with
  | nil => simp
  | cons C Cs ih =>
    simp only [List.flatten_cons]
    have hpair := List.pairwise_cons.mp hdisj
    have hC_disj : DisjointWires C Cs.flatten := by
      rw [disjointWires_iff]
      rintro w ⟨hC, hCs⟩
      obtain ⟨D, hD, hwD⟩ := (circuitTouches_flatten Cs w).mp hCs
      exact (disjointWires_iff.mp (hpair.1 D hD)) w ⟨hC, hwD⟩
    exact le_trans (circuitDepth_append_of_disjointWires hC_disj)
      (max_le (hd C (by simp)) (ih hpair.2 fun D hD => hd D (by simp [hD])))

private theorem pairwise_flatMap_u2 {α β : Type*} {R : β → β → Prop}
    (L : List α) (f : α → List β)
    (hinner : ∀ a ∈ L, (f a).Pairwise R)
    (houter : L.Pairwise fun a1 a2 => ∀ b1 ∈ f a1, ∀ b2 ∈ f a2, R b1 b2) :
    (L.flatMap f).Pairwise R := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons]
    have hp := List.pairwise_cons.mp houter
    refine List.pairwise_append.mpr ⟨hinner a (by simp),
      ih (fun x hx => hinner x (by simp [hx])) hp.2, ?_⟩
    intro b1 hb1 b2 hb2
    obtain ⟨a2, ha2, hb2'⟩ := List.mem_flatMap.mp hb2
    exact hp.1 a2 ha2 b1 hb1 b2 hb2'

theorem copyAnc_eq_snd {N B k : ℕ} (copyAnc : Fin B → Fin k ↪ Fin N)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    {j1 j2 : Fin B} {r1 r2 : Fin k} (h : copyAnc j1 r1 = copyAnc j2 r2) : r1 = r2 := by
  have hj := hC_disj j1 j2 r1 r2 h
  subst hj
  exact (copyAnc j1).injective h

theorem regB_eq_sigma {N B : ℕ} {sz : Fin B → ℕ}
    (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (hB_disj : ∀ j1 j2 l1 l2, regB j1 l1 = regB j2 l2 → j1 = j2)
    {j1 j2 : Fin B} {l1 : Fin (sz j1)} {l2 : Fin (sz j2)} (h : regB j1 l1 = regB j2 l2) :
    (⟨j1, l1⟩ : Σ j : Fin B, Fin (sz j)) = ⟨j2, l2⟩ := by
  have hj := hB_disj j1 j2 l1 l2 h
  subst hj
  congr 1
  exact (regB j1).injective h

/-! ### Wire lists and nodup helpers for `u2nrBlocksOn` -/

/-- Column of `B` copy-ancilla wires receiving duplicates of qubit `r` of register `A`. -/
def u2CopyCol {N B k : ℕ} (copyAnc : Fin B → Fin k ↪ Fin N) (r : Fin k) : List (Fin N) :=
  (List.finRange B).map fun j => copyAnc j r

/-- Bucket of copy-ancilla wires in block `j` whose code value equals `l`. -/
def u2Bucket {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (copyAnc : Fin B → Fin k ↪ Fin N) (j : Fin B) (l : Fin (sz j)) : List (Fin N) :=
  ((List.finRange m).filter fun i => decide (code i j = l)).map fun i =>
    copyAnc j ⟨i.val, by omega⟩

/-- The `B` copy-ancilla control wires for the `i`-th multi-controlled Toffoli gate `Tof_i`. -/
def u2TofCtrls {N B k m : ℕ} (hm : m ≤ k)
    (copyAnc : Fin B → Fin k ↪ Fin N) (i : Fin m) : List (Fin N) :=
  (List.finRange B).map fun j => copyAnc j ⟨i.val, by omega⟩

theorem nodup_u2FanA {N B k : ℕ} (regA : Fin k ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (hAC : ∀ r1 j r2, regA r1 ≠ copyAnc j r2) (r : Fin k) :
    (regA r :: u2CopyCol copyAnc r).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · intro hm
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
    exact hAC r j r hj.symm
  · exact (List.nodup_finRange B).map fun j1 j2 h => hC_disj j1 j2 r r h

theorem nodup_u2Bucket {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N)
    (hBC : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r)
    (j : Fin B) (l : Fin (sz j)) :
    (regB j l :: u2Bucket hm sz code copyAnc j l).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · intro hmem
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
    exact hBC j l j ⟨i.val, by omega⟩ hi.symm
  · refine ((List.nodup_finRange m).filter _).map fun i1 i2 h => ?_
    have hfin := (copyAnc j).injective h
    exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hfin)

theorem nodup_u2Tof {N B k m : ℕ} (hm : m ≤ k)
    (regA : Fin k ↪ Fin N) (copyAnc : Fin B → Fin k ↪ Fin N) (tofAnc : Fin k ↪ Fin N)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (hAC : ∀ r1 j r2, regA r1 ≠ copyAnc j r2)
    (hAT : ∀ r1 r2, regA r1 ≠ tofAnc r2)
    (hCT : ∀ j r1 r2, copyAnc j r1 ≠ tofAnc r2) (i : Fin m) :
    (regA ⟨i.val, by omega⟩ :: tofAnc ⟨i.val, by omega⟩ ::
      u2TofCtrls hm copyAnc i).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩
  · simp only [List.mem_cons, not_or]
    refine ⟨hAT _ _, fun hmem => ?_⟩
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem
    exact hAC _ j _ hj.symm
  · intro hmem
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem
    exact hCT j _ _ hj
  · exact (List.nodup_finRange B).map fun j1 j2 h => hC_disj j1 j2 _ _ h

/-! ### Block-parametric circuit layers and `u2nrBlocksOn` -/

/-- Parallel fanout layer duplicating register `A` into the `B` copy-ancilla columns. -/
noncomputable def u2FanA {N B k : ℕ} (regA : Fin k ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (hAC : ∀ r1 j r2, regA r1 ≠ copyAnc j r2) : Circuit N :=
  ((List.finRange k).map fun r =>
    fanoutCircuit (regA r) (u2CopyCol copyAnc r) (nodup_u2FanA regA copyAnc hC_disj hAC r)).flatten

/-- Parallel parity-CNOT layer XORing each bucket of `copyAnc` into target wire `regB j l`. -/
noncomputable def u2ParXor {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N)
    (hBC : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r) : Circuit N :=
  ((List.finRange B).flatMap fun j =>
    (List.finRange (sz j)).map fun l =>
      parallelCnotCircuit (u2Bucket hm sz code copyAnc j l) (regB j l)
        (nodup_u2Bucket hm sz code regB copyAnc hBC j l)).flatten

/-- Parallel fanout layer duplicating each `regB j l` into its bucket of copy ancillas. -/
noncomputable def u2FanB {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N)
    (hBC : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r) : Circuit N :=
  ((List.finRange B).flatMap fun j =>
    (List.finRange (sz j)).map fun l =>
      fanoutCircuit (regB j l) (u2Bucket hm sz code copyAnc j l)
        (nodup_u2Bucket hm sz code regB copyAnc hBC j l)).flatten

/-- Parallel multi-controlled Toffoli layer uncomputing register `A` from `copyAnc`. -/
noncomputable def u2ParTof {N B k m : ℕ} (hm : m ≤ k)
    (regA : Fin k ↪ Fin N) (copyAnc : Fin B → Fin k ↪ Fin N) (tofAnc : Fin k ↪ Fin N)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (hAC : ∀ r1 j r2, regA r1 ≠ copyAnc j r2)
    (hAT : ∀ r1 r2, regA r1 ≠ tofAnc r2)
    (hCT : ∀ j r1 r2, copyAnc j r1 ≠ tofAnc r2) : Circuit N :=
  ((List.finRange m).map fun i =>
    toffoliOneAncillaOn (u2TofCtrls hm copyAnc i) (tofAnc ⟨i.val, by omega⟩)
      (regA ⟨i.val, by omega⟩)
      (nodup_u2Tof hm regA copyAnc tofAnc hC_disj hAC hAT hCT i)).flatten

/-- Block-parametric circuit implementing **Lemma 7** (`lemma:u2nr`, `main.tex:429-439, 600-642`):
maps `|e_i⟩_A |0⟩_B ↦ |0^k⟩_A |code(i)⟩_B` for `0 ≤ i < m ≤ k` across `B ≥ 1` unary blocks using
`B * k` copy ancillas (`copyAnc`) and `k` Toffoli ancillas (`tofAnc`). -/
noncomputable def u2nrBlocksOn {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (regA : Fin k ↪ Fin N) (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N) (tofAnc : Fin k ↪ Fin N)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (hAC : ∀ r1 j r2, regA r1 ≠ copyAnc j r2)
    (hAT : ∀ r1 r2, regA r1 ≠ tofAnc r2)
    (hBC : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r)
    (hCT : ∀ j r1 r2, copyAnc j r1 ≠ tofAnc r2) : Circuit N :=
  let fanA := u2FanA regA copyAnc hC_disj hAC
  let parXor := u2ParXor hm sz code regB copyAnc hBC
  let fanB := u2FanB hm sz code regB copyAnc hBC
  let parTof := u2ParTof hm regA copyAnc tofAnc hC_disj hAC hAT hCT
  (fanA ++ parXor ++ dagger fanA) ++ (fanB ++ parTof ++ dagger fanB)

theorem u2nrBlocksOn_eq {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (regA : Fin k ↪ Fin N) (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N) (tofAnc : Fin k ↪ Fin N)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (hAC : ∀ r1 j r2, regA r1 ≠ copyAnc j r2)
    (hAT : ∀ r1 r2, regA r1 ≠ tofAnc r2)
    (hBC : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r)
    (hCT : ∀ j r1 r2, copyAnc j r1 ≠ tofAnc r2) :
    u2nrBlocksOn hm sz code regA regB copyAnc tofAnc hC_disj hAC hAT hBC hCT =
      (u2FanA regA copyAnc hC_disj hAC ++ u2ParXor hm sz code regB copyAnc hBC ++
        dagger (u2FanA regA copyAnc hC_disj hAC)) ++
      (u2FanB hm sz code regB copyAnc hBC ++
        u2ParTof hm regA copyAnc tofAnc hC_disj hAC hAT hCT ++
        dagger (u2FanB hm sz code regB copyAnc hBC)) := by
  unfold u2nrBlocksOn; rfl

/-! ### Resource bounds and wire support of `u2nrBlocksOn` -/

private theorem u2nr_bucket_pair_disjoint {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N)
    (hB_disj : ∀ j1 j2 l1 l2, regB j1 l1 = regB j2 l2 → j1 = j2)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (hBC : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r)
    (j1 j2 : Fin B) (l1 : Fin (sz j1)) (l2 : Fin (sz j2))
    (hne : j1 ≠ j2 ∨ (∃ heq : j1 = j2, heq ▸ l1 ≠ l2)) :
    ∀ w, w ∈ regB j1 l1 :: u2Bucket hm sz code copyAnc j1 l1 →
      w ∉ regB j2 l2 :: u2Bucket hm sz code copyAnc j2 l2 := by
  intro w h1 h2
  rcases List.mem_cons.mp h1 with rfl | hb1 <;> rcases List.mem_cons.mp h2 with heq | hb2
  · have hj := hB_disj j1 j2 l1 l2 heq
    subst hj
    rcases hne with h | ⟨_, hl⟩
    · exact h rfl
    · exact hl ((regB j1).injective heq)
  · obtain ⟨i2, _, hi2⟩ := List.mem_map.mp hb2
    exact hBC j1 l1 j2 ⟨i2.val, by omega⟩ hi2.symm
  · obtain ⟨i1, _, hi1⟩ := List.mem_map.mp hb1
    exact hBC j2 l2 j1 ⟨i1.val, by omega⟩ (heq.symm.trans hi1.symm)
  · obtain ⟨i1, hfi1, hi1⟩ := List.mem_map.mp hb1
    obtain ⟨i2, hfi2, hi2⟩ := List.mem_map.mp hb2
    have hceq : copyAnc j1 ⟨i1.val, by omega⟩ = copyAnc j2 ⟨i2.val, by omega⟩ :=
      hi1.trans hi2.symm
    have hj := hC_disj j1 j2 _ _ hceq
    subst hj
    have hi_eq : i1 = i2 := Fin.ext (congrArg (Fin.val : Fin k → ℕ) ((copyAnc j1).injective hceq))
    subst hi_eq
    have hc1 : code i1 j1 = l1 := of_decide_eq_true (List.mem_filter.mp hfi1).2
    have hc2 : code i1 j1 = l2 := of_decide_eq_true (List.mem_filter.mp hfi2).2
    rcases hne with h | ⟨_, hl⟩
    · exact h rfl
    · exact hl (hc1.symm.trans hc2)

theorem u2nrBlocksOn_props {N B k m : ℕ} (hB : 1 ≤ B) (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (regA : Fin k ↪ Fin N) (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N) (tofAnc : Fin k ↪ Fin N)
    (hB_disj : ∀ j1 j2 l1 l2, regB j1 l1 = regB j2 l2 → j1 = j2)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (hAC : ∀ r1 j r2, regA r1 ≠ copyAnc j r2)
    (hAT : ∀ r1 r2, regA r1 ≠ tofAnc r2)
    (hBC : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r)
    (hCT : ∀ j r1 r2, copyAnc j r1 ≠ tofAnc r2) :
    let C := u2nrBlocksOn hm sz code regA regB copyAnc tofAnc hC_disj hAC hAT hBC hCT
    IsElementary C ∧
    (∀ w, CircuitTouches C w →
      (∃ r, regA r = w) ∨ (∃ j l, regB j l = w) ∨
      (∃ j r, copyAnc j r = w) ∨ (∃ r, tofAnc r = w)) ∧
    circuitSize C ≤ 7440 * B * k ∧
    circuitDepth C ≤ 5404 * Nat.clog 2 (B + 1) + 6 * Nat.clog 2 k + 2803 := by
  intro C
  set fanA := u2FanA regA copyAnc hC_disj hAC
  set parXor := u2ParXor hm sz code regB copyAnc hBC
  set fanB := u2FanB hm sz code regB copyAnc hBC
  set parTof := u2ParTof hm regA copyAnc tofAnc hC_disj hAC hAT hCT
  have hCdef : C = (fanA ++ parXor ++ dagger fanA) ++ (fanB ++ parTof ++ dagger fanB) := rfl
  have hfanA_el : IsElementary fanA := by
    refine isElementary_flatten.mpr fun D hD => ?_
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hD
    exact isElementary_fanoutCircuit _ _ _
  have hparXor_el : IsElementary parXor := by
    refine isElementary_flatten.mpr fun D hD => ?_
    obtain ⟨j, _, hDj⟩ := List.mem_flatMap.mp hD
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hDj
    exact isElementary_parallelCnotCircuit _ _ _
  have hfanB_el : IsElementary fanB := by
    refine isElementary_flatten.mpr fun D hD => ?_
    obtain ⟨j, _, hDj⟩ := List.mem_flatMap.mp hD
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hDj
    exact isElementary_fanoutCircuit _ _ _
  have hparTof_el : IsElementary parTof := by
    refine isElementary_flatten.mpr fun D hD => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hD
    exact (toffoliOneAncillaOn_props _ _ _ _).1
  have hfanA_t : ∀ w, CircuitTouches fanA w → (∃ r, regA r = w) ∨ (∃ j r, copyAnc j r = w) := by
    intro w hw
    obtain ⟨D, hD, hwD⟩ := (circuitTouches_flatten _ w).mp hw
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hD
    rcases List.mem_cons.mp (circuitTouches_fanoutCircuit _ _ _ w hwD) with rfl | htl
    · exact Or.inl ⟨r, rfl⟩
    · obtain ⟨j, _, hj⟩ := List.mem_map.mp htl; exact Or.inr ⟨j, r, hj⟩
  have hparXor_t : ∀ w, CircuitTouches parXor w →
      (∃ j l, regB j l = w) ∨ (∃ j r, copyAnc j r = w) := by
    intro w hw
    obtain ⟨D, hD, hwD⟩ := (circuitTouches_flatten _ w).mp hw
    obtain ⟨j, _, hDj⟩ := List.mem_flatMap.mp hD
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hDj
    rcases List.mem_cons.mp (circuitTouches_parallelCnotCircuit _ _ _ w hwD) with rfl | htl
    · exact Or.inl ⟨j, l, rfl⟩
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp htl; exact Or.inr ⟨j, ⟨i.val, by omega⟩, hi⟩
  have hfanB_t : ∀ w, CircuitTouches fanB w →
      (∃ j l, regB j l = w) ∨ (∃ j r, copyAnc j r = w) := by
    intro w hw
    obtain ⟨D, hD, hwD⟩ := (circuitTouches_flatten _ w).mp hw
    obtain ⟨j, _, hDj⟩ := List.mem_flatMap.mp hD
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hDj
    rcases List.mem_cons.mp (circuitTouches_fanoutCircuit _ _ _ w hwD) with rfl | htl
    · exact Or.inl ⟨j, l, rfl⟩
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp htl; exact Or.inr ⟨j, ⟨i.val, by omega⟩, hi⟩
  have hparTof_t : ∀ w, CircuitTouches parTof w →
      (∃ r, regA r = w) ∨ (∃ j r, copyAnc j r = w) ∨ (∃ r, tofAnc r = w) := by
    intro w hw
    obtain ⟨D, hD, hwD⟩ := (circuitTouches_flatten _ w).mp hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hD
    have hm' := (toffoliOneAncillaOn_props _ _ _ _).2.1 w hwD
    simp only [List.mem_cons, u2TofCtrls, List.mem_map] at hm'
    rcases hm' with rfl | rfl | ⟨j, _, hj⟩
    · exact Or.inl ⟨⟨i.val, by omega⟩, rfl⟩
    · exact Or.inr (Or.inr ⟨⟨i.val, by omega⟩, rfl⟩)
    · exact Or.inr (Or.inl ⟨j, ⟨i.val, by omega⟩, hj⟩)
  have hbucket_sum : ∀ j : Fin B,
      ((List.finRange (sz j)).map fun l => (u2Bucket hm sz code copyAnc j l).length).sum = m := by
    intro j
    have hmap : ((List.finRange (sz j)).map fun l => (u2Bucket hm sz code copyAnc j l).length) =
        ((List.finRange (sz j)).map fun l =>
          ((List.finRange m).filter fun i => decide (code i j = l)).length) := by
      refine List.map_congr_left fun l _ => ?_
      simp [u2Bucket]
    rw [hmap, sum_filter_length_eq (List.finRange m) (List.finRange (sz j))
      (List.nodup_finRange _) (fun i => code i j) (fun _ _ => by simp)]
    simp
  have hbucket_len : ∀ j l, (u2Bucket hm sz code copyAnc j l).length ≤ k := fun j l => by
    have h1 : (u2Bucket hm sz code copyAnc j l).length ≤ (List.finRange m).length := by
      simp only [u2Bucket, List.length_map]
      exact List.length_filter_le _ _
    simp only [List.length_finRange] at h1; omega
  have hfanA_sz : circuitSize fanA ≤ 2 * B * k := by
    have h := circuitSize_flatten_map_u2 (List.finRange k)
      (fun r => fanoutCircuit (regA r) (u2CopyCol copyAnc r)
        (nodup_u2FanA regA copyAnc hC_disj hAC r))
      (2 * B) (fun r _ => by
        have := circuitSize_fanoutCircuit_le (regA r) (u2CopyCol copyAnc r)
          (nodup_u2FanA regA copyAnc hC_disj hAC r)
        simpa [u2CopyCol] using this)
    simp only [List.length_finRange] at h
    have hcomm : k * (2 * B) = 2 * B * k := by ring
    dsimp only [fanA, u2FanA]; omega
  have hparXor_sz : circuitSize parXor ≤ 2 * B * k := by
    have hflat : parXor = ((List.finRange B).map fun j =>
        ((List.finRange (sz j)).map fun l =>
          parallelCnotCircuit (u2Bucket hm sz code copyAnc j l) (regB j l)
            (nodup_u2Bucket hm sz code regB copyAnc hBC j l)).flatten).flatten := by
      dsimp only [parXor, u2ParXor]
      rw [flatMap_eq_flatten_map_u2, List.flatten_flatten, List.map_map]
      rfl
    rw [hflat]
    have h := circuitSize_flatten_map_u2 (List.finRange B)
      (fun j => ((List.finRange (sz j)).map fun l =>
        parallelCnotCircuit (u2Bucket hm sz code copyAnc j l) (regB j l)
          (nodup_u2Bucket hm sz code regB copyAnc hBC j l)).flatten)
      (2 * k) (fun j _ => by
        have h1 := circuitSize_flatten_le_sum_u2 (List.finRange (sz j))
          (fun l => parallelCnotCircuit (u2Bucket hm sz code copyAnc j l) (regB j l)
            (nodup_u2Bucket hm sz code regB copyAnc hBC j l))
          (fun l => 2 * (u2Bucket hm sz code copyAnc j l).length)
          (fun l _ => circuitSize_parallelCnotCircuit_le _ _ _)
        have hmul : ∀ (L : List ℕ), (L.map (2 * ·)).sum = 2 * L.sum := fun L => by
          induction L with
          | nil => simp
          | cons a l ih => simp [ih]; omega
        have h2 : ((List.finRange (sz j)).map fun l =>
            2 * (u2Bucket hm sz code copyAnc j l).length).sum = 2 * m := by
          have hcomp : ((List.finRange (sz j)).map fun l =>
              2 * (u2Bucket hm sz code copyAnc j l).length) =
              ((List.finRange (sz j)).map fun l =>
                (u2Bucket hm sz code copyAnc j l).length).map (2 * ·) := by
            rw [List.map_map]; rfl
          rw [hcomp, hmul, hbucket_sum j]
        omega)
    simp only [List.length_finRange] at h
    have : B * (2 * k) = 2 * B * k := by ring
    omega
  have hfanB_sz : circuitSize fanB ≤ 2 * B * k := by
    have hflat : fanB = ((List.finRange B).map fun j =>
        ((List.finRange (sz j)).map fun l =>
          fanoutCircuit (regB j l) (u2Bucket hm sz code copyAnc j l)
            (nodup_u2Bucket hm sz code regB copyAnc hBC j l)).flatten).flatten := by
      dsimp only [fanB, u2FanB]
      rw [flatMap_eq_flatten_map_u2, List.flatten_flatten, List.map_map]
      rfl
    rw [hflat]
    have h := circuitSize_flatten_map_u2 (List.finRange B)
      (fun j => ((List.finRange (sz j)).map fun l =>
        fanoutCircuit (regB j l) (u2Bucket hm sz code copyAnc j l)
          (nodup_u2Bucket hm sz code regB copyAnc hBC j l)).flatten)
      (2 * k) (fun j _ => by
        have h1 := circuitSize_flatten_le_sum_u2 (List.finRange (sz j))
          (fun l => fanoutCircuit (regB j l) (u2Bucket hm sz code copyAnc j l)
            (nodup_u2Bucket hm sz code regB copyAnc hBC j l))
          (fun l => 2 * (u2Bucket hm sz code copyAnc j l).length)
          (fun l _ => circuitSize_fanoutCircuit_le _ _ _)
        have hmul : ∀ (L : List ℕ), (L.map (2 * ·)).sum = 2 * L.sum := fun L => by
          induction L with
          | nil => simp
          | cons a l ih => simp [ih]; omega
        have h2 : ((List.finRange (sz j)).map fun l =>
            2 * (u2Bucket hm sz code copyAnc j l).length).sum = 2 * m := by
          have hcomp : ((List.finRange (sz j)).map fun l =>
              2 * (u2Bucket hm sz code copyAnc j l).length) =
              ((List.finRange (sz j)).map fun l =>
                (u2Bucket hm sz code copyAnc j l).length).map (2 * ·) := by
            rw [List.map_map]; rfl
          rw [hcomp, hmul, hbucket_sum j]
        omega)
    simp only [List.length_finRange] at h
    have : B * (2 * k) = 2 * B * k := by ring
    omega
  have hparTof_sz : circuitSize parTof ≤ 7430 * B * k := by
    have h := circuitSize_flatten_map_u2 (List.finRange m)
      (fun i => toffoliOneAncillaOn (u2TofCtrls hm copyAnc i) (tofAnc ⟨i.val, by omega⟩)
        (regA ⟨i.val, by omega⟩)
        (nodup_u2Tof hm regA copyAnc tofAnc hC_disj hAC hAT hCT i))
      (7430 * B) (fun i _ => by
        have h1 := (toffoliOneAncillaOn_props (u2TofCtrls hm copyAnc i) (tofAnc ⟨i.val, by omega⟩)
          (regA ⟨i.val, by omega⟩)
          (nodup_u2Tof hm regA copyAnc tofAnc hC_disj hAC hAT hCT i)).2.2.1
        have hlen : (u2TofCtrls hm copyAnc i).length = B := by simp [u2TofCtrls]
        rw [hlen] at h1; omega)
    simp only [List.length_finRange] at h
    have hmk : m * (7430 * B) ≤ k * (7430 * B) := Nat.mul_le_mul_right _ hm
    have hcomm : k * (7430 * B) = 7430 * B * k := by ring
    dsimp only [parTof, u2ParTof]; omega
  have hfanA_dp : circuitDepth fanA ≤ 2 * Nat.clog 2 B + 1 := by
    refine circuitDepth_flatten_le_of_pairwise_u2 _ _ ?_ ?_
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {r1 r2} hne => ?_) (List.nodup_finRange k)
      rw [disjointWires_iff]; rintro w ⟨h1, h2⟩
      rcases List.mem_cons.mp (circuitTouches_fanoutCircuit _ _ _ w h1) with hw1 | ht1 <;>
        rcases List.mem_cons.mp (circuitTouches_fanoutCircuit _ _ _ w h2) with hw2 | ht2
      · exact hne (regA.injective (hw1.symm.trans hw2))
      · obtain ⟨j, _, hj⟩ := List.mem_map.mp ht2; exact hAC r1 j r2 (hw1.symm.trans hj.symm)
      · obtain ⟨j, _, hj⟩ := List.mem_map.mp ht1; exact hAC r2 j r1 (hw2.symm.trans hj.symm)
      · obtain ⟨j1, _, hj1⟩ := List.mem_map.mp ht1
        obtain ⟨j2, _, hj2⟩ := List.mem_map.mp ht2
        exact hne (copyAnc_eq_snd copyAnc hC_disj (hj1.trans hj2.symm))
    · intro D hD
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hD
      have := circuitDepth_fanoutCircuit_le (regA r) (u2CopyCol copyAnc r)
        (nodup_u2FanA regA copyAnc hC_disj hAC r)
      simpa [u2CopyCol] using this
  have hparXor_dp : circuitDepth parXor ≤ 2 * Nat.clog 2 k + 1 := by
    refine circuitDepth_flatten_le_of_pairwise_u2 _ _ ?_ ?_
    · refine pairwise_flatMap_u2 (List.finRange B) _ ?_ ?_
      · intro j _
        rw [List.pairwise_map]
        refine List.Pairwise.imp (fun {l1 l2} hne => ?_) (List.nodup_finRange (sz j))
        rw [disjointWires_iff]; rintro w ⟨h1, h2⟩
        exact u2nr_bucket_pair_disjoint hm sz code regB copyAnc hB_disj hC_disj hBC j j l1 l2
          (Or.inr ⟨rfl, hne⟩) w (circuitTouches_parallelCnotCircuit _ _ _ w h1)
          (circuitTouches_parallelCnotCircuit _ _ _ w h2)
      · refine List.Pairwise.imp (fun {j1 j2} hne => ?_) (List.nodup_finRange B)
        intro D1 hD1 D2 hD2
        obtain ⟨l1, _, rfl⟩ := List.mem_map.mp hD1
        obtain ⟨l2, _, rfl⟩ := List.mem_map.mp hD2
        rw [disjointWires_iff]; rintro w ⟨h1, h2⟩
        exact u2nr_bucket_pair_disjoint hm sz code regB copyAnc hB_disj hC_disj hBC j1 j2 l1 l2
          (Or.inl hne) w (circuitTouches_parallelCnotCircuit _ _ _ w h1)
          (circuitTouches_parallelCnotCircuit _ _ _ w h2)
    · intro D hD
      obtain ⟨j, _, hDj⟩ := List.mem_flatMap.mp hD
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hDj
      exact le_trans (circuitDepth_parallelCnotCircuit_le _ _ _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 (hbucket_len j l))) 1)
  have hfanB_dp : circuitDepth fanB ≤ 2 * Nat.clog 2 k + 1 := by
    refine circuitDepth_flatten_le_of_pairwise_u2 _ _ ?_ ?_
    · refine pairwise_flatMap_u2 (List.finRange B) _ ?_ ?_
      · intro j _
        rw [List.pairwise_map]
        refine List.Pairwise.imp (fun {l1 l2} hne => ?_) (List.nodup_finRange (sz j))
        rw [disjointWires_iff]; rintro w ⟨h1, h2⟩
        exact u2nr_bucket_pair_disjoint hm sz code regB copyAnc hB_disj hC_disj hBC j j l1 l2
          (Or.inr ⟨rfl, hne⟩) w (circuitTouches_fanoutCircuit _ _ _ w h1)
          (circuitTouches_fanoutCircuit _ _ _ w h2)
      · refine List.Pairwise.imp (fun {j1 j2} hne => ?_) (List.nodup_finRange B)
        intro D1 hD1 D2 hD2
        obtain ⟨l1, _, rfl⟩ := List.mem_map.mp hD1
        obtain ⟨l2, _, rfl⟩ := List.mem_map.mp hD2
        rw [disjointWires_iff]; rintro w ⟨h1, h2⟩
        exact u2nr_bucket_pair_disjoint hm sz code regB copyAnc hB_disj hC_disj hBC j1 j2 l1 l2
          (Or.inl hne) w (circuitTouches_fanoutCircuit _ _ _ w h1)
          (circuitTouches_fanoutCircuit _ _ _ w h2)
    · intro D hD
      obtain ⟨j, _, hDj⟩ := List.mem_flatMap.mp hD
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hDj
      exact le_trans (circuitDepth_fanoutCircuit_le _ _ _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 (hbucket_len j l))) 1)
  have hparTof_dp : circuitDepth parTof ≤ 5400 * Nat.clog 2 (B + 1) + 2798 := by
    refine circuitDepth_flatten_le_of_pairwise_u2 _ _ ?_ ?_
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {i1 i2} hne => ?_) (List.nodup_finRange m)
      rw [disjointWires_iff]; rintro w ⟨h1, h2⟩
      have hm1 := (toffoliOneAncillaOn_props _ _ _ _).2.1 w h1
      have hm2 := (toffoliOneAncillaOn_props _ _ _ _).2.1 w h2
      simp only [List.mem_cons, u2TofCtrls, List.mem_map] at hm1 hm2
      rcases hm1 with rfl | rfl | ⟨j1, _, hj1⟩ <;> rcases hm2 with heq | heq | ⟨j2, _, hj2⟩
      · exact hne (Fin.ext (congrArg (Fin.val : Fin k → ℕ) (regA.injective heq)))
      · exact hAT _ _ heq
      · exact hAC _ j2 _ hj2.symm
      · exact hAT _ _ heq.symm
      · exact hne (Fin.ext (congrArg (Fin.val : Fin k → ℕ) (tofAnc.injective heq)))
      · exact hCT j2 _ _ hj2
      · exact hAC _ j1 _ (heq.symm.trans hj1.symm)
      · exact hCT j1 _ _ (hj1.trans heq)
      · exact hne (Fin.ext (congrArg (Fin.val : Fin k → ℕ)
          (copyAnc_eq_snd copyAnc hC_disj (hj1.trans hj2.symm))))
    · intro D hD
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hD
      have h1 := (toffoliOneAncillaOn_props (u2TofCtrls hm copyAnc i) (tofAnc ⟨i.val, by omega⟩)
        (regA ⟨i.val, by omega⟩)
        (nodup_u2Tof hm regA copyAnc tofAnc hC_disj hAC hAT hCT i)).2.2.2
      have hlen : (u2TofCtrls hm copyAnc i).length = B := by simp [u2TofCtrls]
      rw [hlen] at h1; exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hCdef]
    exact isElementary_append.mpr
      ⟨isElementary_append.mpr ⟨isElementary_append.mpr ⟨hfanA_el, hparXor_el⟩,
          isElementary_dagger hfanA_el⟩,
       isElementary_append.mpr ⟨isElementary_append.mpr ⟨hfanB_el, hparTof_el⟩,
          isElementary_dagger hfanB_el⟩⟩
  · intro w hw
    rw [hCdef] at hw
    rcases (circuitTouches_append _ _ w).mp hw with hA | hB'
    · rcases (circuitTouches_append _ _ w).mp hA with hA1 | hA2
      · rcases (circuitTouches_append _ _ w).mp hA1 with h1 | h2
        · rcases hfanA_t w h1 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
        · rcases hparXor_t w h2 with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
      · rw [circuitTouches_dagger] at hA2
        rcases hfanA_t w hA2 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
    · rcases (circuitTouches_append _ _ w).mp hB' with hB1 | hB2
      · rcases (circuitTouches_append _ _ w).mp hB1 with h1 | h2
        · rcases hfanB_t w h1 with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · rcases hparTof_t w h2 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      · rw [circuitTouches_dagger] at hB2
        rcases hfanB_t w hB2 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
  · rw [hCdef]
    simp only [circuitSize_append, circuitSize_dagger]
    have hsum : 2 * B * k + 2 * B * k + 2 * B * k + (2 * B * k + 7430 * B * k + 2 * B * k) =
        7440 * B * k := by ring
    omega
  · rw [hCdef]
    have hclog_mono : Nat.clog 2 B ≤ Nat.clog 2 (B + 1) := Nat.clog_mono_right 2 (by omega)
    have d1 := circuitDepth_append_le (fanA ++ parXor ++ dagger fanA)
      (fanB ++ parTof ++ dagger fanB)
    have d2 := circuitDepth_append_le (fanA ++ parXor) (dagger fanA)
    have d3 := circuitDepth_append_le fanA parXor
    have d4 := circuitDepth_append_le (fanB ++ parTof) (dagger fanB)
    have d5 := circuitDepth_append_le fanB parTof
    rw [circuitDepth_dagger] at d2 d4
    omega

/-! ### Layer-by-layer classical action of `u2nrBlocksOn` -/

theorem eval_u2_fanA {N B k : ℕ} (regA : Fin k ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (hAC : ∀ r1 j r2, regA r1 ≠ copyAnc j r2) :
    ActsClassically (u2FanA regA copyAnc hC_disj hAC)
      (fun x w =>
        if h : ∃ j : Fin B, ∃ r : Fin k, copyAnc j r = w then
          x w ^^ x (regA (Classical.choose (Classical.choose_spec h)))
        else x w) := by
  rw [actsClassically_iff]; intro x
  have hgen : ∀ (rs : List (Fin k)), rs.Nodup →
      Circuit.eval (rs.map fun r =>
          fanoutCircuit (regA r) (u2CopyCol copyAnc r)
            (nodup_u2FanA regA copyAnc hC_disj hAC r)).flatten (ket x) =
        ket (fun w =>
          if h : ∃ r ∈ rs, ∃ j : Fin B, copyAnc j r = w then
            x w ^^ x (regA (Classical.choose h))
          else x w) := by
    intro rs hnd
    induction rs using List.reverseRecOn with
    | nil => simp
    | append_singleton rs r ih =>
      have hnd' := (List.nodup_append.mp hnd).1
      have hr_not : r ∉ rs := fun hm => (List.nodup_append.mp hnd).2.2 r hm r (by simp) rfl
      rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
        Circuit.eval_append, ih hnd',
        actsClassically_apply (actsClassically_fanoutCircuit _ _ _)]
      congr 1; funext w
      have hnoA : ¬∃ r' ∈ rs, ∃ j : Fin B, copyAnc j r' = regA r :=
        fun ⟨r', _, j, h⟩ => hAC r j r' h.symm
      by_cases hwc : w ∈ u2CopyCol copyAnc r
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hwc
        have hno_rs : ¬∃ r' ∈ rs, ∃ j' : Fin B, copyAnc j' r' = copyAnc j r :=
          fun ⟨r', hr', j', h⟩ => hr_not (copyAnc_eq_snd copyAnc hC_disj h ▸ hr')
        have hex : ∃ r' ∈ rs ++ [r], ∃ j' : Fin B, copyAnc j' r' = copyAnc j r :=
          ⟨r, by simp, j, rfl⟩
        have hch : Classical.choose hex = r := by
          obtain ⟨_, j', h⟩ := Classical.choose_spec hex
          exact copyAnc_eq_snd copyAnc hC_disj h
        simp only [hwc, ↓reduceIte, hno_rs, hnoA, ↓reduceDIte, hex, hch]
      · simp only [hwc, ↓reduceIte]
        have hiff : (∃ r' ∈ rs, ∃ j : Fin B, copyAnc j r' = w) ↔
            (∃ r' ∈ rs ++ [r], ∃ j : Fin B, copyAnc j r' = w) := by
          constructor
          · rintro ⟨r', hr', j, h⟩; exact ⟨r', List.mem_append_left _ hr', j, h⟩
          · rintro ⟨r', hr', j, h⟩
            rcases List.mem_append.mp hr' with h1 | h2
            · exact ⟨r', h1, j, h⟩
            · rw [List.mem_singleton] at h2; subst h2
              exact absurd (List.mem_map.mpr ⟨j, by simp, h⟩) hwc
        by_cases h1 : ∃ r' ∈ rs, ∃ j : Fin B, copyAnc j r' = w
        · have h2 := hiff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          obtain ⟨_, j1, hj1⟩ := Classical.choose_spec h1
          obtain ⟨_, j2, hj2⟩ := Classical.choose_spec h2
          rw [copyAnc_eq_snd copyAnc hC_disj (hj1.trans hj2.symm)]
        · have h2 : ¬∃ r' ∈ rs ++ [r], ∃ j : Fin B, copyAnc j r' = w := fun h => h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceDIte]
  dsimp only [u2FanA]
  rw [hgen (List.finRange k) (List.nodup_finRange k)]
  congr 1; funext w
  by_cases h1 : ∃ j : Fin B, ∃ r : Fin k, copyAnc j r = w
  · obtain ⟨j, r, rfl⟩ := h1
    have ha : ∃ r' ∈ List.finRange k, ∃ j' : Fin B, copyAnc j' r' = copyAnc j r :=
      ⟨r, by simp, j, rfl⟩
    have hb : ∃ j' : Fin B, ∃ r' : Fin k, copyAnc j' r' = copyAnc j r := ⟨j, r, rfl⟩
    simp only [ha, hb, ↓reduceDIte]
    have hc1 : Classical.choose ha = r := by
      obtain ⟨_, j', h⟩ := Classical.choose_spec ha
      exact copyAnc_eq_snd copyAnc hC_disj h
    have hc2 : Classical.choose (Classical.choose_spec hb) = r :=
      copyAnc_eq_snd copyAnc hC_disj (Classical.choose_spec (Classical.choose_spec hb))
    rw [hc1, hc2]
  · have ha : ¬∃ r' ∈ List.finRange k, ∃ j' : Fin B, copyAnc j' r' = w :=
      fun ⟨r', _, j', h⟩ => h1 ⟨j', r', h⟩
    simp only [ha, h1, ↓reduceDIte]

theorem eval_u2_parXor {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N)
    (hB_disj : ∀ j1 j2 l1 l2, regB j1 l1 = regB j2 l2 → j1 = j2)
    (hBC : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r) :
    ActsClassically (u2ParXor hm sz code regB copyAnc hBC)
      (fun x w =>
        if h : ∃ j : Fin B, ∃ l : Fin (sz j), regB j l = w then
          x w ^^ listXor (u2Bucket hm sz code copyAnc (Classical.choose h)
            (Classical.choose (Classical.choose_spec h))) x
        else x w) := by
  rw [actsClassically_iff]; intro x
  let pairs : List (Σ j : Fin B, Fin (sz j)) :=
    (List.finRange B).flatMap fun j => (List.finRange (sz j)).map fun l => ⟨j, l⟩
  have hflat : ((List.finRange B).flatMap fun j =>
      (List.finRange (sz j)).map fun l =>
        parallelCnotCircuit (u2Bucket hm sz code copyAnc j l) (regB j l)
          (nodup_u2Bucket hm sz code regB copyAnc hBC j l)) =
      pairs.map fun p => parallelCnotCircuit (u2Bucket hm sz code copyAnc p.1 p.2)
        (regB p.1 p.2) (nodup_u2Bucket hm sz code regB copyAnc hBC p.1 p.2) := by
    simp [pairs, List.map_flatMap, List.map_map]; rfl
  have hpairs_nd : pairs.Nodup := by
    refine pairwise_flatMap_u2 (List.finRange B) _ ?_ ?_
    · intro j _
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {l1 l2} hne h => hne ?_) (List.nodup_finRange (sz j))
      simpa using h
    · refine List.Pairwise.imp (fun {j1 j2} hne => ?_) (List.nodup_finRange B)
      intro p1 hp1 p2 hp2 heq
      obtain ⟨l1, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨l2, _, rfl⟩ := List.mem_map.mp hp2
      exact hne (congrArg Sigma.fst heq)
  have hregB_inj : ∀ p1 p2 : Σ j : Fin B, Fin (sz j),
      regB p1.1 p1.2 = regB p2.1 p2.2 → p1 = p2 := fun ⟨j1, l1⟩ ⟨j2, l2⟩ h =>
    regB_eq_sigma regB hB_disj h
  have hgen : ∀ (ps : List (Σ j : Fin B, Fin (sz j))), ps.Nodup →
      Circuit.eval (ps.map fun p =>
          parallelCnotCircuit (u2Bucket hm sz code copyAnc p.1 p.2)
            (regB p.1 p.2) (nodup_u2Bucket hm sz code regB copyAnc hBC p.1 p.2)).flatten (ket x) =
        ket (fun w =>
          if h : ∃ p ∈ ps, regB p.1 p.2 = w then
            x w ^^ listXor (u2Bucket hm sz code copyAnc (Classical.choose h).1
              (Classical.choose h).2) x
          else x w) := by
    intro ps hnd
    induction ps using List.reverseRecOn with
    | nil => simp
    | append_singleton ps p ih =>
      have hnd' := (List.nodup_append.mp hnd).1
      have hp_not : p ∉ ps := fun hm' => (List.nodup_append.mp hnd).2.2 p hm' p (by simp) rfl
      rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
        Circuit.eval_append, ih hnd',
        actsClassically_apply (actsClassically_parallelCnotCircuit _ _ _)]
      have hxor_eq : listXor (u2Bucket hm sz code copyAnc p.1 p.2) (fun w =>
          if h : ∃ q ∈ ps, regB q.1 q.2 = w then
            x w ^^ listXor (u2Bucket hm sz code copyAnc (Classical.choose h).1
              (Classical.choose h).2) x
          else x w) = listXor (u2Bucket hm sz code copyAnc p.1 p.2) x := by
        have hsub : ∀ l : List (Fin N),
            (∀ w ∈ l, ¬∃ q ∈ ps, regB q.1 q.2 = w) →
            listXor l (fun w =>
              if h : ∃ q ∈ ps, regB q.1 q.2 = w then
                x w ^^ listXor (u2Bucket hm sz code copyAnc (Classical.choose h).1
                  (Classical.choose h).2) x
              else x w) = listXor l x := by
          intro l hl
          induction l with
          | nil => simp [listXor_nil]
          | cons a l ihl =>
            rw [listXor_cons, listXor_cons, ihl (fun w hw => hl w (by simp [hw]))]
            have ha := hl a (by simp)
            simp only [ha, ↓reduceDIte]
        refine hsub _ fun w hw ⟨q, _, hq⟩ => ?_
        obtain ⟨i, _, hi⟩ := List.mem_map.mp hw
        exact hBC q.1 q.2 p.1 ⟨i.val, by omega⟩ (hq.trans hi.symm)
      rw [hxor_eq]
      congr 1; funext w
      by_cases hwp : w = regB p.1 p.2
      · subst hwp
        have hno_ps : ¬∃ q ∈ ps, regB q.1 q.2 = regB p.1 p.2 :=
          fun ⟨q, hq, h⟩ => hp_not (hregB_inj q p h ▸ hq)
        have hex : ∃ q ∈ ps ++ [p], regB q.1 q.2 = regB p.1 p.2 := ⟨p, by simp, rfl⟩
        have hch : Classical.choose hex = p := hregB_inj _ p (Classical.choose_spec hex).2
        simp only [Function.update_self, hno_ps, ↓reduceDIte, hex]
        rw [hch]
      · rw [Function.update_of_ne hwp]
        have hiff : (∃ q ∈ ps, regB q.1 q.2 = w) ↔ (∃ q ∈ ps ++ [p], regB q.1 q.2 = w) := by
          constructor
          · rintro ⟨q, hq, h⟩; exact ⟨q, List.mem_append_left _ hq, h⟩
          · rintro ⟨q, hq, h⟩
            rcases List.mem_append.mp hq with h1 | h2
            · exact ⟨q, h1, h⟩
            · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hwp
        by_cases h1 : ∃ q ∈ ps, regB q.1 q.2 = w
        · have h2 := hiff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          have heq : Classical.choose h1 = Classical.choose h2 :=
            hregB_inj _ _ ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm)
          rw [heq]
        · have h2 : ¬∃ q ∈ ps ++ [p], regB q.1 q.2 = w := fun h => h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceDIte]
  dsimp only [u2ParXor]
  rw [hflat, hgen pairs hpairs_nd]
  congr 1; funext w
  by_cases h1 : ∃ j : Fin B, ∃ l : Fin (sz j), regB j l = w
  · obtain ⟨j, l, rfl⟩ := h1
    have ha : ∃ p ∈ pairs, regB p.1 p.2 = regB j l :=
      ⟨⟨j, l⟩, List.mem_flatMap.mpr ⟨j, by simp, List.mem_map.mpr ⟨l, by simp, rfl⟩⟩, rfl⟩
    have hb : ∃ j' : Fin B, ∃ l' : Fin (sz j'), regB j' l' = regB j l := ⟨j, l, rfl⟩
    simp only [ha, hb, ↓reduceDIte]
    have hc1 : Classical.choose ha = ⟨j, l⟩ := hregB_inj _ ⟨j, l⟩ (Classical.choose_spec ha).2
    have hsig : (⟨Classical.choose hb, Classical.choose (Classical.choose_spec hb)⟩ :
        Σ j : Fin B, Fin (sz j)) = ⟨j, l⟩ :=
      regB_eq_sigma regB hB_disj (Classical.choose_spec (Classical.choose_spec hb))
    have hbuck : u2Bucket hm sz code copyAnc (Classical.choose ha).1 (Classical.choose ha).2 =
        u2Bucket hm sz code copyAnc (Classical.choose hb)
          (Classical.choose (Classical.choose_spec hb)) := by
      have hL : (⟨(Classical.choose ha).1, (Classical.choose ha).2⟩ : Σ j : Fin B, Fin (sz j)) =
          ⟨Classical.choose hb, Classical.choose (Classical.choose_spec hb)⟩ := by
        rw [Sigma.eta, hc1, hsig]
      exact congrArg (fun p : Σ j : Fin B, Fin (sz j) => u2Bucket hm sz code copyAnc p.1 p.2) hL
    rw [hbuck]
  · have ha : ¬∃ p ∈ pairs, regB p.1 p.2 = w := fun ⟨p, _, h⟩ => h1 ⟨p.1, p.2, h⟩
    simp only [ha, h1, ↓reduceDIte]

theorem eval_u2_fanB {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (hBC : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r) :
    ActsClassically (u2FanB hm sz code regB copyAnc hBC)
      (fun x w =>
        if h : ∃ j : Fin B, ∃ i : Fin m, copyAnc j ⟨i.val, by omega⟩ = w then
          x w ^^ x (regB (Classical.choose h)
            (code (Classical.choose (Classical.choose_spec h)) (Classical.choose h)))
        else x w) := by
  rw [actsClassically_iff]; intro x
  let pairs : List (Σ j : Fin B, Fin (sz j)) :=
    (List.finRange B).flatMap fun j => (List.finRange (sz j)).map fun l => ⟨j, l⟩
  have hflat : ((List.finRange B).flatMap fun j =>
      (List.finRange (sz j)).map fun l =>
        fanoutCircuit (regB j l) (u2Bucket hm sz code copyAnc j l)
          (nodup_u2Bucket hm sz code regB copyAnc hBC j l)) =
      pairs.map fun p => fanoutCircuit (regB p.1 p.2) (u2Bucket hm sz code copyAnc p.1 p.2)
        (nodup_u2Bucket hm sz code regB copyAnc hBC p.1 p.2) := by
    simp [pairs, List.map_flatMap, List.map_map]; rfl
  have hpairs_nd : pairs.Nodup := by
    refine pairwise_flatMap_u2 (List.finRange B) _ ?_ ?_
    · intro j _
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {l1 l2} hne h => hne ?_) (List.nodup_finRange (sz j))
      simpa using h
    · refine List.Pairwise.imp (fun {j1 j2} hne => ?_) (List.nodup_finRange B)
      intro p1 hp1 p2 hp2 heq
      obtain ⟨l1, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨l2, _, rfl⟩ := List.mem_map.mp hp2
      exact hne (congrArg Sigma.fst heq)
  have hbuck_mem : ∀ (p : Σ j : Fin B, Fin (sz j)) (w : Fin N),
      w ∈ u2Bucket hm sz code copyAnc p.1 p.2 ↔
        ∃ i : Fin m, code i p.1 = p.2 ∧ copyAnc p.1 ⟨i.val, by omega⟩ = w := fun p w => by
    simp only [u2Bucket, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
  have hbuck_uniq : ∀ (p1 p2 : Σ j : Fin B, Fin (sz j)) (w : Fin N),
      w ∈ u2Bucket hm sz code copyAnc p1.1 p1.2 →
      w ∈ u2Bucket hm sz code copyAnc p2.1 p2.2 → p1 = p2 := fun ⟨j1, l1⟩ ⟨j2, l2⟩ w h1 h2 => by
    obtain ⟨i1, hc1, hi1⟩ := (hbuck_mem ⟨j1, l1⟩ w).mp h1
    obtain ⟨i2, hc2, hi2⟩ := (hbuck_mem ⟨j2, l2⟩ w).mp h2
    have hceq := hi1.trans hi2.symm
    have hj := hC_disj j1 j2 _ _ hceq; subst hj
    have hi : i1 = i2 := Fin.ext (congrArg (Fin.val : Fin k → ℕ) ((copyAnc j1).injective hceq))
    subst hi
    have hl : l1 = l2 := hc1.symm.trans hc2; subst hl; rfl
  have hgen : ∀ (ps : List (Σ j : Fin B, Fin (sz j))), ps.Nodup →
      Circuit.eval (ps.map fun p =>
          fanoutCircuit (regB p.1 p.2) (u2Bucket hm sz code copyAnc p.1 p.2)
            (nodup_u2Bucket hm sz code regB copyAnc hBC p.1 p.2)).flatten (ket x) =
        ket (fun w =>
          if h : ∃ p ∈ ps, w ∈ u2Bucket hm sz code copyAnc p.1 p.2 then
            x w ^^ x (regB (Classical.choose h).1 (Classical.choose h).2)
          else x w) := by
    intro ps hnd
    induction ps using List.reverseRecOn with
    | nil => simp
    | append_singleton ps p ih =>
      have hnd' := (List.nodup_append.mp hnd).1
      have hp_not : p ∉ ps := fun hm' => (List.nodup_append.mp hnd).2.2 p hm' p (by simp) rfl
      rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
        Circuit.eval_append, ih hnd',
        actsClassically_apply (actsClassically_fanoutCircuit _ _ _)]
      congr 1; funext w
      have hnoB : ¬∃ q ∈ ps, regB p.1 p.2 ∈ u2Bucket hm sz code copyAnc q.1 q.2 :=
        fun ⟨q, _, hq⟩ => by
          obtain ⟨i, _, hi⟩ := (hbuck_mem q _).mp hq
          exact hBC p.1 p.2 q.1 ⟨i.val, by omega⟩ hi.symm
      by_cases hwp : w ∈ u2Bucket hm sz code copyAnc p.1 p.2
      · have hno_ps : ¬∃ q ∈ ps, w ∈ u2Bucket hm sz code copyAnc q.1 q.2 :=
          fun ⟨q, hq, hwq⟩ => hp_not (hbuck_uniq q p w hwq hwp ▸ hq)
        have hex : ∃ q ∈ ps ++ [p], w ∈ u2Bucket hm sz code copyAnc q.1 q.2 := ⟨p, by simp, hwp⟩
        have hch : Classical.choose hex = p :=
          hbuck_uniq _ p w (Classical.choose_spec hex).2 hwp
        simp only [hwp, ↓reduceIte, hno_ps, hnoB, ↓reduceDIte, hex]
        rw [hch]
      · simp only [hwp, ↓reduceIte]
        have hiff : (∃ q ∈ ps, w ∈ u2Bucket hm sz code copyAnc q.1 q.2) ↔
            (∃ q ∈ ps ++ [p], w ∈ u2Bucket hm sz code copyAnc q.1 q.2) := by
          constructor
          · rintro ⟨q, hq, hwq⟩; exact ⟨q, List.mem_append_left _ hq, hwq⟩
          · rintro ⟨q, hq, hwq⟩
            rcases List.mem_append.mp hq with h1 | h2
            · exact ⟨q, h1, hwq⟩
            · rw [List.mem_singleton] at h2; subst h2; exact absurd hwq hwp
        by_cases h1 : ∃ q ∈ ps, w ∈ u2Bucket hm sz code copyAnc q.1 q.2
        · have h2 := hiff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          have heq := hbuck_uniq _ _ w (Classical.choose_spec h1).2 (Classical.choose_spec h2).2
          rw [heq]
        · have h2 : ¬∃ q ∈ ps ++ [p], w ∈ u2Bucket hm sz code copyAnc q.1 q.2 :=
            fun h => h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceDIte]
  dsimp only [u2FanB]
  rw [hflat, hgen pairs hpairs_nd]
  congr 1; funext w
  by_cases h1 : ∃ j : Fin B, ∃ i : Fin m, copyAnc j ⟨i.val, by omega⟩ = w
  · obtain ⟨j, i, rfl⟩ := h1
    let p0 : Σ j : Fin B, Fin (sz j) := ⟨j, code i j⟩
    have hp0_mem : p0 ∈ pairs :=
      List.mem_flatMap.mpr ⟨j, by simp, List.mem_map.mpr ⟨code i j, by simp, rfl⟩⟩
    have hp0_b : copyAnc j ⟨i.val, by omega⟩ ∈ u2Bucket hm sz code copyAnc p0.1 p0.2 :=
      (hbuck_mem p0 _).mpr ⟨i, rfl, rfl⟩
    have ha : ∃ p ∈ pairs, copyAnc j ⟨i.val, by omega⟩ ∈ u2Bucket hm sz code copyAnc p.1 p.2 :=
      ⟨p0, hp0_mem, hp0_b⟩
    have hb : ∃ j' : Fin B, ∃ i' : Fin m, copyAnc j' ⟨i'.val, by omega⟩ =
        copyAnc j ⟨i.val, by omega⟩ := ⟨j, i, rfl⟩
    simp only [ha, hb, ↓reduceDIte]
    have hc1 : Classical.choose ha = p0 := hbuck_uniq _ p0 _ (Classical.choose_spec ha).2 hp0_b
    have hsp := Classical.choose_spec (Classical.choose_spec hb)
    have hj_eq : Classical.choose hb = j := hC_disj _ j _ _ hsp
    have hi_eq : Classical.choose (Classical.choose_spec hb) = i :=
      Fin.ext (congrArg (Fin.val : Fin k → ℕ) (copyAnc_eq_snd copyAnc hC_disj hsp))
    have hreg : regB (Classical.choose ha).1 (Classical.choose ha).2 =
        regB (Classical.choose hb)
          (code (Classical.choose (Classical.choose_spec hb)) (Classical.choose hb)) := by
      rw [hc1, hi_eq, hj_eq]
    rw [hreg]
  · have ha : ¬∃ p ∈ pairs, w ∈ u2Bucket hm sz code copyAnc p.1 p.2 := fun ⟨p, _, hw⟩ => by
      obtain ⟨i, _, hi⟩ := (hbuck_mem p w).mp hw; exact h1 ⟨p.1, i, hi⟩
    simp only [ha, h1, ↓reduceDIte]

theorem eval_u2_parTof {N B k m : ℕ} (hm : m ≤ k)
    (regA : Fin k ↪ Fin N) (copyAnc : Fin B → Fin k ↪ Fin N) (tofAnc : Fin k ↪ Fin N)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (hAC : ∀ r1 j r2, regA r1 ≠ copyAnc j r2)
    (hAT : ∀ r1 r2, regA r1 ≠ tofAnc r2)
    (hCT : ∀ j r1 r2, copyAnc j r1 ≠ tofAnc r2)
    (x : Fin N → Bool) (htof : ∀ i : Fin m, x (tofAnc ⟨i.val, by omega⟩) = false) :
    Circuit.eval (u2ParTof hm regA copyAnc tofAnc hC_disj hAC hAT hCT) (ket x) =
      ket (fun w =>
        if h : ∃ i : Fin m, regA ⟨i.val, by omega⟩ = w then
          x w ^^ decide (∀ j : Fin B, x (copyAnc j ⟨(Classical.choose h).val, by omega⟩) = true)
        else x w) := by
  have hgen : ∀ (is : List (Fin m)), is.Nodup →
      Circuit.eval (is.map fun i =>
          toffoliOneAncillaOn (u2TofCtrls hm copyAnc i) (tofAnc ⟨i.val, by omega⟩)
            (regA ⟨i.val, by omega⟩)
            (nodup_u2Tof hm regA copyAnc tofAnc hC_disj hAC hAT hCT i)).flatten (ket x) =
        ket (fun w =>
          if h : ∃ i ∈ is, regA ⟨i.val, by omega⟩ = w then
            x w ^^ decide (∀ j : Fin B, x (copyAnc j ⟨(Classical.choose h).val, by omega⟩) = true)
          else x w) := by
    intro is hnd
    induction is using List.reverseRecOn with
    | nil => simp
    | append_singleton is i ih =>
      have hnd' := (List.nodup_append.mp hnd).1
      have hi_not : i ∉ is := fun hm' => (List.nodup_append.mp hnd).2.2 i hm' i (by simp) rfl
      rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
        Circuit.eval_append, ih hnd']
      have hnoT : ¬∃ i' ∈ is, regA ⟨i'.val, by omega⟩ = tofAnc ⟨i.val, by omega⟩ :=
        fun ⟨i', _, h⟩ => hAT _ _ h
      have htof_cur : (if h : ∃ i' ∈ is, regA ⟨i'.val, by omega⟩ = tofAnc ⟨i.val, by omega⟩ then
          x (tofAnc ⟨i.val, by omega⟩) ^^
            decide (∀ j : Fin B, x (copyAnc j ⟨(Classical.choose h).val, by omega⟩) = true)
          else x (tofAnc ⟨i.val, by omega⟩)) = false := by
        simp only [hnoT, ↓reduceDIte, htof i]
      rw [eval_toffoliOneAncillaOn _ _ _ _ _ htof_cur]
      have hall_eq : (u2TofCtrls hm copyAnc i).all (fun w =>
          if h : ∃ i' ∈ is, regA ⟨i'.val, by omega⟩ = w then
            x w ^^ decide (∀ j : Fin B, x (copyAnc j ⟨(Classical.choose h).val, by omega⟩) = true)
          else x w) = decide (∀ j : Fin B, x (copyAnc j ⟨i.val, by omega⟩) = true) := by
        apply Bool.eq_iff_iff.mpr
        simp only [u2TofCtrls, List.all_eq_true, List.mem_map, List.mem_finRange, true_and,
          forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq]
        refine forall_congr' fun j => ?_
        have hnoC : ¬∃ i' ∈ is, regA ⟨i'.val, by omega⟩ = copyAnc j ⟨i.val, by omega⟩ :=
          fun ⟨i', _, h⟩ => hAC _ j _ h
        simp only [hnoC, ↓reduceDIte]
      rw [hall_eq]
      congr 1; funext w
      by_cases hwi : w = regA ⟨i.val, by omega⟩
      · subst hwi
        have hno_is : ¬∃ i' ∈ is, regA ⟨i'.val, by omega⟩ = regA ⟨i.val, by omega⟩ :=
          fun ⟨i', hi', h⟩ => by
            have heq : i' = i := Fin.ext (congrArg (Fin.val : Fin k → ℕ) (regA.injective h))
            exact hi_not (heq ▸ hi')
        have hex : ∃ i' ∈ is ++ [i], regA ⟨i'.val, by omega⟩ = regA ⟨i.val, by omega⟩ :=
          ⟨i, by simp, rfl⟩
        have hch : Classical.choose hex = i :=
          Fin.ext (congrArg (Fin.val : Fin k → ℕ) (regA.injective (Classical.choose_spec hex).2))
        simp only [Function.update_self, hno_is, ↓reduceDIte, hex, hch]
      · rw [Function.update_of_ne hwi]
        have hiff : (∃ i' ∈ is, regA ⟨i'.val, by omega⟩ = w) ↔
            (∃ i' ∈ is ++ [i], regA ⟨i'.val, by omega⟩ = w) := by
          constructor
          · rintro ⟨i', hi', h⟩; exact ⟨i', List.mem_append_left _ hi', h⟩
          · rintro ⟨i', hi', h⟩
            rcases List.mem_append.mp hi' with h1 | h2
            · exact ⟨i', h1, h⟩
            · rw [List.mem_singleton] at h2; subst h2; exact absurd h.symm hwi
        by_cases h1 : ∃ i' ∈ is, regA ⟨i'.val, by omega⟩ = w
        · have h2 := hiff.mp h1
          simp only [h1, h2, ↓reduceDIte]
          have heq : Classical.choose h1 = Classical.choose h2 :=
            Fin.ext (congrArg (Fin.val : Fin k → ℕ) (regA.injective
              ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm)))
          have hval : (Classical.choose h1).val = (Classical.choose h2).val := congrArg Fin.val heq
          simp only [hval]
        · have h2 : ¬∃ i' ∈ is ++ [i], regA ⟨i'.val, by omega⟩ = w := fun h => h1 (hiff.mpr h)
          simp only [h1, h2, ↓reduceDIte]
  dsimp only [u2ParTof]
  rw [hgen (List.finRange m) (List.nodup_finRange m)]
  congr 1; funext w
  by_cases h1 : ∃ i : Fin m, regA ⟨i.val, by omega⟩ = w
  · obtain ⟨i, rfl⟩ := h1
    have ha : ∃ i' ∈ List.finRange m, regA ⟨i'.val, by omega⟩ = regA ⟨i.val, by omega⟩ :=
      ⟨i, by simp, rfl⟩
    have hb : ∃ i' : Fin m, regA ⟨i'.val, by omega⟩ = regA ⟨i.val, by omega⟩ := ⟨i, rfl⟩
    simp only [ha, hb, ↓reduceDIte]
    have hc1 : (Classical.choose ha).val = i.val :=
      congrArg (Fin.val : Fin k → ℕ) (regA.injective (Classical.choose_spec ha).2)
    have hc2 : (Classical.choose hb).val = i.val :=
      congrArg (Fin.val : Fin k → ℕ) (regA.injective (Classical.choose_spec hb))
    simp only [hc1, hc2]
  · have ha : ¬∃ i' ∈ List.finRange m, regA ⟨i'.val, by omega⟩ = w :=
      fun ⟨i', _, h⟩ => h1 ⟨i', h⟩
    simp only [ha, h1, ↓reduceDIte]

theorem u2_fanA_invol {N B k : ℕ} (regA : Fin k ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N)
    (hAC : ∀ r1 j r2, regA r1 ≠ copyAnc j r2) :
    Function.Involutive (fun (x : Fin N → Bool) w =>
      if h : ∃ j : Fin B, ∃ r : Fin k, copyAnc j r = w then
        x w ^^ x (regA (Classical.choose (Classical.choose_spec h)))
      else x w) := fun x => by
  funext w
  by_cases h : ∃ j : Fin B, ∃ r : Fin k, copyAnc j r = w
  · have hno : ∀ r, ¬∃ j : Fin B, ∃ r' : Fin k, copyAnc j r' = regA r :=
      fun r ⟨j, r', heq⟩ => hAC r j r' heq.symm
    simp only [h, ↓reduceDIte, hno, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [h, ↓reduceDIte]

theorem u2_fanB_invol {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N)
    (hBC : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r) :
    Function.Involutive (fun (x : Fin N → Bool) w =>
      if h : ∃ j : Fin B, ∃ i : Fin m, copyAnc j ⟨i.val, by omega⟩ = w then
        x w ^^ x (regB (Classical.choose h)
          (code (Classical.choose (Classical.choose_spec h)) (Classical.choose h)))
      else x w) := fun x => by
  funext w
  by_cases h : ∃ j : Fin B, ∃ i : Fin m, copyAnc j ⟨i.val, by omega⟩ = w
  · have hno : ∀ j l, ¬∃ j' : Fin B, ∃ i' : Fin m, copyAnc j' ⟨i'.val, by omega⟩ = regB j l :=
      fun j l ⟨j', i', heq⟩ => hBC j l j' ⟨i'.val, by omega⟩ heq.symm
    simp only [h, ↓reduceDIte, hno, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [h, ↓reduceDIte]

theorem listXor_u2Bucket_singleton {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (copyAnc : Fin B → Fin k ↪ Fin N)
    (j : Fin B) (l : Fin (sz j)) (i : Fin m) (y : Fin N → Bool)
    (hy : ∀ i' : Fin m, y (copyAnc j ⟨i'.val, by omega⟩) = decide (i' = i)) :
    listXor (u2Bucket hm sz code copyAnc j l) y = decide (code i j = l) := by
  have hgen : ∀ (is : List (Fin m)), is.Nodup →
      listXor ((is.filter fun i' => decide (code i' j = l)).map fun i' =>
        copyAnc j ⟨i'.val, by omega⟩) y = decide (i ∈ is ∧ code i j = l) := by
    intro is hnd
    induction is with
    | nil => simp [listXor_nil]
    | cons a is ih =>
      have hnd' := List.nodup_cons.mp hnd
      rw [List.filter_cons]
      by_cases hca : code a j = l
      · simp only [hca, decide_true, ↓reduceIte, List.map_cons, listXor_cons, hy a, ih hnd'.2]
        by_cases hai : a = i
        · subst hai; simp [hnd'.1, hca]
        · have hia : i ≠ a := Ne.symm hai
          simp [hai, hia]
      · simp only [hca, decide_false, Bool.false_eq_true, ↓reduceIte, ih hnd'.2]
        by_cases hai : a = i
        · subst hai; simp [hnd'.1, hca]
        · have hia : i ≠ a := Ne.symm hai
          simp [hia]
  simpa [u2Bucket] using hgen (List.finRange m) (List.nodup_finRange m)

theorem listXor_u2Bucket_false {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (copyAnc : Fin B → Fin k ↪ Fin N)
    (j : Fin B) (l : Fin (sz j)) (y : Fin N → Bool)
    (hy : ∀ i' : Fin m, y (copyAnc j ⟨i'.val, by omega⟩) = false) :
    listXor (u2Bucket hm sz code copyAnc j l) y = false := by
  have hgen : ∀ (is : List (Fin m)),
      listXor (is.map fun i' => copyAnc j ⟨i'.val, by omega⟩) y = false := fun is => by
    induction is with
    | nil => simp [listXor_nil]
    | cons a is ih => rw [List.map_cons, listXor_cons, hy a, ih]; rfl
  exact hgen _

end Papers.arxiv_2506_16964
