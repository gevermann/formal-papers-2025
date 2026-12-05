module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21729.StreamingComponents
public import Papers.arxiv_2509_21729.BaseAlgorithm
public import CslibFrontier.Computability.Streaming.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 2): Deterministic Single-Pass Semi-Streaming Algorithm (Theorem 5.2 & Result 2)

This module constructs a genuine deterministic single-pass semi-streaming algorithm
(`Cslib.Streaming.Algorithm` from `CslibFrontier.Computability.Streaming.Basic`) achieving an
exact `O(log n)`-approximation of the directed densest subgraph using `O(n log^3 n)` bits
(`O(n log^2 n)` machine words of `O(log n)` bits), proving Theorem 5.2, Result 2, and the undirected
specialization remark (`main.tex:912-913`).

## Main definitions

* `Papers.arxiv_2509_21729.SemiStreamState`, `semiStreamingAlg`: combined deterministic
  single-pass `Cslib.Streaming.Algorithm` with explicit bit budget `semiStreamBits`.
* `Papers.arxiv_2509_21729.undirectedSemiStreamingAlg`: `z = 1` specialization for undirected
  simple graphs using `O(n log^2 n)` bits (`O(n log n)` words).

## Main results

* `Papers.arxiv_2509_21729.semiStreamingAlg_spaceLE`: `semiStreamingAlg` uses at most
  `semiStreamBits |V| = O(|V| log^3 |V|)` bits on every stream.
* `theorem_semi_streaming`: Theorem 5.2, deterministic `128 log_2 (2 |V|)`-approximation on every
  edge stream of every directed graph `G`.
* `Papers.arxiv_2509_21729.result_semi_streaming`: Result 2, packaged both
  deterministically and as a zero-error `Cslib.Streaming.Randomized` algorithm.
* `Papers.arxiv_2509_21729.theorem_semi_streaming_undirected`: undirected specialization remark
  (`main.tex:912-913`), deterministic `256 log_2 (2 |V|)`-approximation in `O(|V| log^2 |V|)` bits.
-/

public section

namespace Papers.arxiv_2509_21729

open Finset

section Helpers

/-- Pick a candidate `(S, T, lb)` of maximum certified lower bound `lb`. -/
noncomputable def pickBestCandidate {V : Type*} (init : Finset V × Finset V × ℝ) :
    List (Finset V × Finset V × ℝ) → Finset V × Finset V × ℝ
  | [] => init
  | c :: cs =>
    let best := pickBestCandidate init cs
    let _ : Decidable (best.2.2 ≤ c.2.2) := Classical.dec _
    if best.2.2 ≤ c.2.2 then c else best

private theorem pickBestCandidate_mem {V : Type*} (init : Finset V × Finset V × ℝ) :
    ∀ cs : List (Finset V × Finset V × ℝ),
      pickBestCandidate init cs = init ∨ pickBestCandidate init cs ∈ cs
  | [] => Or.inl rfl
  | c :: cs => by
      dsimp only [pickBestCandidate]
      split_ifs
      · exact Or.inr (List.mem_cons_self ..)
      · rcases pickBestCandidate_mem init cs with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem c h)

private theorem pickBestCandidate_ge_init {V : Type*} (init : Finset V × Finset V × ℝ) :
    ∀ cs : List (Finset V × Finset V × ℝ),
      init.2.2 ≤ (pickBestCandidate init cs).2.2
  | [] => le_rfl
  | c :: cs => by
      dsimp only [pickBestCandidate]
      split_ifs with h
      · exact (pickBestCandidate_ge_init init cs).trans h
      · exact pickBestCandidate_ge_init init cs

private theorem pickBestCandidate_ge_of_mem {V : Type*} (init : Finset V × Finset V × ℝ) :
    ∀ {cs : List (Finset V × Finset V × ℝ)} {c : Finset V × Finset V × ℝ},
      c ∈ cs → c.2.2 ≤ (pickBestCandidate init cs).2.2
  | [], _, hc => (List.not_mem_nil hc).elim
  | a :: cs, c, hc => by
      dsimp only [pickBestCandidate]
      rcases List.mem_cons.mp hc with rfl | hmem
      · split_ifs with h
        · exact le_rfl
        · exact le_of_not_ge h
      · split_ifs with h
        · exact (pickBestCandidate_ge_of_mem init hmem).trans h
        · exact pickBestCandidate_ge_of_mem init hmem

private theorem exists_pow_two_grid {x : ℝ} {N : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ (N : ℝ)) :
    ∃ j : Fin (streamGridSize N), x / 2 ≤ (2 : ℝ) ^ j.val ∧ (2 : ℝ) ^ j.val ≤ x := by
  have hfl_ge1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
  have hfl_leN : ⌊x⌋₊ ≤ N := Nat.floor_le_of_le hxN
  have hk_le : Nat.log 2 ⌊x⌋₊ ≤ Nat.log 2 N := Nat.log_mono_right hfl_leN
  refine ⟨⟨Nat.log 2 ⌊x⌋₊, by rw [streamGridSize_eq]; omega⟩, ?_, ?_⟩
  · have hlt : ⌊x⌋₊ < 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) :=
      Nat.lt_pow_succ_log_self (by decide) ⌊x⌋₊
    have hx_lt : x < (2 ^ (Nat.log 2 ⌊x⌋₊ + 1) : ℕ) := by
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ ((2 ^ (Nat.log 2 ⌊x⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast hlt
      linarith
    push_cast at hx_lt
    rw [pow_succ] at hx_lt
    linarith
  · have hle : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have hcast : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_le.mpr hle
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    push_cast at hcast
    linarith

private theorem exists_pow_two_ratio_grid {V : Type*} {S T : Finset V} [Fintype V]
    (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ j : Fin (streamGridSize (Fintype.card V)),
      ratio S T / 2 ≤ (2 : ℝ) ^ j.val / Real.sqrt (Fintype.card V : ℝ) ∧
      (2 : ℝ) ^ j.val / Real.sqrt (Fintype.card V : ℝ) ≤ ratio S T := by
  set N := Fintype.card V
  have hN_pos : 0 < N := hS.card_pos.trans_le (Finset.card_le_univ S)
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos)
  have hlow := inv_sqrt_card_le_ratio hS hT
  have hhigh := ratio_le_sqrt_card (S := S) hT
  have hx1 : 1 ≤ ratio S T * Real.sqrt (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hlow hsq_pos.le
    rw [one_div_mul_cancel hsq_pos.ne'] at h1
    exact h1
  have hxN : ratio S T * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hhigh hsq_pos.le
    rwa [Real.mul_self_sqrt (Nat.cast_nonneg N)] at h1
  obtain ⟨j, hj1, hj2⟩ := exists_pow_two_grid hx1 hxN
  refine ⟨j, ?_, ?_⟩
  · rw [le_div_iff₀ hsq_pos]
    linarith
  · rw [div_le_iff₀ hsq_pos]
    exact hj2

end Helpers

section SemiStreamingAlgorithm

variable {V : Type*}

/-- Complete state of the deterministic single-pass semi-streaming algorithm for directed
densest subgraph (`O(|V| log^3 |V|)` bits = `O(|V| log^2 |V|)` words). -/
@[ext]
structure SemiStreamState (V : Type*) [Fintype V] where
  /-- First observed edge in the stream, if any. -/
  firstEdge : Option (V × V)
  /-- Out-degree star tracker on `(u, v)`. -/
  outStar : StarTrackerState V
  /-- In-degree star tracker on reversed edges `(v, u)`. -/
  inStar : StarTrackerState V
  /-- Parallel grid of bounded Algorithm 3 states indexed by `(jD, jz)`. -/
  levels : Fin (streamGridSize (Fintype.card V)) →
    Fin (streamGridSize (Fintype.card V)) → BoundedLevelState V

/-- Initial state of `SemiStreamState`. -/
def SemiStreamState.init [Fintype V] : SemiStreamState V where
  firstEdge := none
  outStar := StarTrackerState.init
  inStar := StarTrackerState.init
  levels := fun _ _ ↦ BoundedLevelState.init

/-- Grid guess `D = 2^jD`. -/
noncomputable def streamGridD (jD : ℕ) : ℝ := (2 : ℝ) ^ jD

/-- Grid guess `z = 2^jz / √N`. -/
noncomputable def streamGridZ (N jz : ℕ) : ℝ := (2 : ℝ) ^ jz / Real.sqrt (N : ℝ)

/-- Single-edge update of the combined deterministic single-pass semi-streaming algorithm. -/
noncomputable def semiStreamUpdate [Fintype V] [DecidableEq V]
    (st : SemiStreamState V) (e : V × V) : SemiStreamState V where
  firstEdge := st.firstEdge.or (some e)
  outStar := starTrackerStep st.outStar e
  inStar := starTrackerStep st.inStar e.swap
  levels := fun jD jz ↦
    let D := streamGridD jD.val
    let z := streamGridZ (Fintype.card V) jz.val
    let kS := D / (2 * z)
    let kT := D * z / 2
    let _ : Decidable (1 ≤ kS ∧ 1 ≤ kT) := Classical.dec _
    if 1 ≤ kS ∧ 1 ≤ kT then
      boundedAlgStreamStep kS kT (st.levels jD jz) e
    else st.levels jD jz

/-- Certified candidates extracted purely from a `SemiStreamState`. -/
noncomputable def semiStreamCandidates [Fintype V] [DecidableEq V]
    (st : SemiStreamState V) : List (Finset V × Finset V × ℝ) :=
  let N := Fintype.card V
  let cFirst : List (Finset V × Finset V × ℝ) :=
    match st.firstEdge with
    | none => []
    | some (u, v) => [({u}, {v}, 1)]
  let js : List (Fin (streamGridSize N)) := List.finRange (streamGridSize N)
  let cOutHigh : List (Finset V × Finset V × ℝ) :=
    js.filterMap fun j ↦
      let U := starHighDegSet st.outStar j
      if N ≤ U.card * 2 ^ j.val then some (U, Finset.univ, Real.sqrt ((2 ^ j.val : ℕ) : ℝ))
      else none
  let cOutStar : List (Finset V × Finset V × ℝ) :=
    js.filterMap fun j ↦
      let winners := Finset.univ.filter fun u : V ↦ (st.outStar.vertSaved j u).val = 2 ^ j.val
      match winners.toList with
      | [] => none
      | u :: _ =>
        some ({u}, starSavedNeighbors st.outStar j u, Real.sqrt ((2 ^ j.val : ℕ) : ℝ))
  let cInHigh : List (Finset V × Finset V × ℝ) :=
    js.filterMap fun j ↦
      let W := starHighDegSet st.inStar j
      if N ≤ W.card * 2 ^ j.val then some (Finset.univ, W, Real.sqrt ((2 ^ j.val : ℕ) : ℝ))
      else none
  let cInStar : List (Finset V × Finset V × ℝ) :=
    js.filterMap fun j ↦
      let winners := Finset.univ.filter fun v : V ↦ (st.inStar.vertSaved j v).val = 2 ^ j.val
      match winners.toList with
      | [] => none
      | v :: _ =>
        some (starSavedNeighbors st.inStar j v, {v}, Real.sqrt ((2 ^ j.val : ℕ) : ℝ))
  let M := streamMaxLevel (2 * N) 1
  let cAlg3 : List (Finset V × Finset V × ℝ) :=
    (js.flatMap fun jD ↦ js.map fun jz ↦ (jD, jz)).filterMap fun p ↦
      let D := streamGridD p.1.val
      let z := streamGridZ N p.2.val
      let _ : Decidable (1 ≤ D / (2 * z) ∧ 1 ≤ D * z / 2) := Classical.dec _
      if 1 ≤ D / (2 * z) ∧ 1 ≤ D * z / 2 then
        match algStreamPost (st.levels p.1 p.2).toLevelState M 1 z with
        | none => none
        | some (S, T) => some (S, T, D / 4)
      else none
  cFirst ++ cOutHigh ++ cOutStar ++ cInHigh ++ cInStar ++ cAlg3

/-- Output function of `semiStreamingAlg`: returns the vertex-subset pair of maximum certified
density lower bound. -/
noncomputable def semiStreamOutput [Fintype V] [DecidableEq V]
    (st : SemiStreamState V) : Finset V × Finset V :=
  let best := pickBestCandidate (Finset.univ, Finset.univ, 0) (semiStreamCandidates st)
  (best.1, best.2.1)

/-- The deterministic single-pass semi-streaming algorithm for directed densest subgraph, packaged
as a genuine `Cslib.Streaming.Algorithm`. -/
noncomputable def semiStreamingAlg (V : Type*) [Fintype V] [DecidableEq V] :
    Cslib.Streaming.Algorithm (SemiStreamState V) (V × V) (Finset V × Finset V) where
  init := SemiStreamState.init
  update := semiStreamUpdate
  output := semiStreamOutput

/-- Explicit bit-space budget `O(N log^3 N)` bits (`O(N log^2 N)` machine words of `O(log N)`
bits) for `semiStreamingAlg` on an `N`-vertex graph. -/
def semiStreamBits (N : ℕ) : ℕ :=
  let K := streamGridSize N
  let w := Nat.clog 2 (N + 1)
  (2 + 2 * N + 2 * K * (3 * N + 1) + 4 * K ^ 2 * N) * w

private def semiStreamEquiv [Fintype V] :
    SemiStreamState V ≃
      Option (V × V) × StarTrackerState V × StarTrackerState V ×
      (Fin (streamGridSize (Fintype.card V)) →
        Fin (streamGridSize (Fintype.card V)) → BoundedLevelState V) where
  toFun st := (st.firstEdge, st.outStar, st.inStar, st.levels)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFintypeSemiStreamState [Fintype V] [DecidableEq V] :
    Fintype (SemiStreamState V) :=
  Fintype.ofEquiv _ semiStreamEquiv.symm

/-- Space bound: `semiStreamingAlg V` uses at most `semiStreamBits |V| = O(|V| log^3 |V|)` bits
(`O(|V| log^2 |V|)` words) on streams of arbitrary length `m`. -/
theorem semiStreamingAlg_spaceLE (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) :
    (semiStreamingAlg V).SpaceLE m (semiStreamBits (Fintype.card V)) := by
  apply Cslib.Streaming.Algorithm.spaceLE_of_card_le
  set N := Fintype.card V
  set K := streamGridSize N
  set w := Nat.clog 2 (N + 1)
  have h1 : N + 1 ≤ 2 ^ w := Nat.le_pow_clog (by decide) (N + 1)
  have h2 : N ^ 2 + 1 ≤ 2 ^ (2 * w) := by
    have hsq : N ^ 2 + 1 ≤ (N + 1) ^ 2 := by nlinarith
    calc N ^ 2 + 1 ≤ (N + 1) ^ 2 := hsq
      _ ≤ (2 ^ w) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 2 ^ (2 * w) := by rw [← pow_mul, mul_comm]
  have hstar : Fintype.card (StarTrackerState V) ≤ 2 ^ ((N + K * (3 * N + 1)) * w) := by
    rw [card_starTrackerState]
    have ha : (N + 1) ^ N ≤ 2 ^ (N * w) := by
      calc (N + 1) ^ N ≤ (2 ^ w) ^ N := Nat.pow_le_pow_left h1 N
        _ = 2 ^ (N * w) := by rw [← pow_mul, mul_comm]
    have hb : (N ^ 2 + 1) ^ N * (N + 1) * (N + 1) ^ N ≤ 2 ^ ((3 * N + 1) * w) := by
      have h1' : (N ^ 2 + 1) ^ N ≤ 2 ^ (2 * N * w) := by
        calc (N ^ 2 + 1) ^ N ≤ (2 ^ (2 * w)) ^ N := Nat.pow_le_pow_left h2 N
          _ = 2 ^ (2 * N * w) := by rw [← pow_mul]; congr 1; ring
      calc (N ^ 2 + 1) ^ N * (N + 1) * (N + 1) ^ N
          ≤ 2 ^ (2 * N * w) * 2 ^ w * 2 ^ (N * w) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1' h1) ha
        _ = 2 ^ (2 * N * w + w + N * w) := by rw [← pow_add, ← pow_add]
        _ = 2 ^ ((3 * N + 1) * w) := by congr 1; ring
    have hc : ((N ^ 2 + 1) ^ N * (N + 1) * (N + 1) ^ N) ^ K ≤ 2 ^ (K * (3 * N + 1) * w) := by
      calc ((N ^ 2 + 1) ^ N * (N + 1) * (N + 1) ^ N) ^ K
          ≤ (2 ^ ((3 * N + 1) * w)) ^ K := Nat.pow_le_pow_left hb K
        _ = 2 ^ (K * (3 * N + 1) * w) := by rw [← pow_mul]; congr 1; ring
    calc (N + 1) ^ N * ((N ^ 2 + 1) ^ N * (N + 1) * (N + 1) ^ N) ^ K
        ≤ 2 ^ (N * w) * 2 ^ (K * (3 * N + 1) * w) := Nat.mul_le_mul ha hc
      _ = 2 ^ (N * w + K * (3 * N + 1) * w) := by rw [← pow_add]
      _ = 2 ^ ((N + K * (3 * N + 1)) * w) := by congr 1; ring
  have hlev : Fintype.card (Fin K → Fin K → BoundedLevelState V) ≤ 2 ^ (4 * K ^ 2 * N * w) := by
    simp only [Fintype.card_fun, Fintype.card_fin, card_boundedLevelState]
    calc (((N + 1) ^ (4 * N)) ^ K) ^ K
        ≤ (((2 ^ w) ^ (4 * N)) ^ K) ^ K :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left h1 _) _) _
      _ = 2 ^ (4 * K ^ 2 * N * w) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  rw [Fintype.card_congr semiStreamEquiv]
  simp only [Fintype.card_prod, Fintype.card_option]
  have hopt : N * N + 1 ≤ 2 ^ (2 * w) := by simpa [sq] using h2
  calc (N * N + 1) * (Fintype.card (StarTrackerState V) *
        (Fintype.card (StarTrackerState V) *
          Fintype.card (Fin K → Fin K → BoundedLevelState V)))
      ≤ 2 ^ (2 * w) * (2 ^ ((N + K * (3 * N + 1)) * w) *
        (2 ^ ((N + K * (3 * N + 1)) * w) * 2 ^ (4 * K ^ 2 * N * w))) :=
        Nat.mul_le_mul hopt (Nat.mul_le_mul hstar (Nat.mul_le_mul hstar hlev))
    _ = 2 ^ semiStreamBits N := by
        rw [← pow_add, ← pow_add, ← pow_add]
        dsimp only [semiStreamBits, K, w]
        congr 1; ring

/-- Explicit asymptotic form of `semiStreamBits`: bounded by `O(N log^3 N)` bits
(`≤ 16 N (log_2 N + 1)^2 ⌈log_2(N + 1)⌉` for all `N ≥ 1`). -/
theorem semiStreamBits_le (N : ℕ) (hN : 1 ≤ N) :
    semiStreamBits N ≤ 16 * N * (Nat.log 2 N + 1) ^ 2 * Nat.clog 2 (N + 1) := by
  dsimp only [semiStreamBits]
  rw [streamGridSize_eq]
  set k := Nat.log 2 N + 1
  set w := Nat.clog 2 (N + 1)
  have hk : 1 ≤ k := by omega
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have h1 : 1 ≤ N * k ^ 2 := by nlinarith
  have h2 : N ≤ N * k ^ 2 := by nlinarith
  have h3 : k ≤ N * k ^ 2 := by nlinarith
  have h4 : k * N ≤ N * k ^ 2 := by nlinarith
  have hcoef : 2 + 2 * N + 2 * k * (3 * N + 1) + 4 * k ^ 2 * N ≤ 16 * N * k ^ 2 := by
    have hexp : 2 + 2 * N + 2 * k * (3 * N + 1) + 4 * k ^ 2 * N =
        2 + 2 * N + 6 * (k * N) + 2 * k + 4 * (N * k ^ 2) := by ring
    rw [hexp, show 16 * N * k ^ 2 = 16 * (N * k ^ 2) by ring]
    omega
  calc (2 + 2 * N + 2 * k * (3 * N + 1) + 4 * k ^ 2 * N) * w
      ≤ (16 * N * k ^ 2) * w := Nat.mul_le_mul_right w hcoef
    _ = 16 * N * k ^ 2 * w := by ring

private theorem semiStream_state_projections [Fintype V] [DecidableEq V] (s : List (V × V)) :
    ((semiStreamingAlg V).state s).outStar = starTrackerExec s ∧
    ((semiStreamingAlg V).state s).inStar = starTrackerExec (s.map Prod.swap) ∧
    (∀ e, ((semiStreamingAlg V).state s).firstEdge = some e → e ∈ s) ∧
    (s ≠ [] → ((semiStreamingAlg V).state s).firstEdge.isSome = true) ∧
    (∀ jD jz,
      let D := streamGridD jD.val
      let z := streamGridZ (Fintype.card V) jz.val
      1 ≤ D / (2 * z) → 1 ≤ D * z / 2 →
      ((semiStreamingAlg V).state s).levels jD jz =
        s.foldl (boundedAlgStreamStep (D / (2 * z)) (D * z / 2)) BoundedLevelState.init) := by
  have hgen : ∀ (l : List (V × V)) (st : SemiStreamState V),
      (l.foldl semiStreamUpdate st).outStar = l.foldl starTrackerStep st.outStar ∧
      (l.foldl semiStreamUpdate st).inStar =
        (l.map Prod.swap).foldl starTrackerStep st.inStar ∧
      (∀ e, (l.foldl semiStreamUpdate st).firstEdge = some e →
        st.firstEdge = some e ∨ e ∈ l) ∧
      (st.firstEdge.isSome = true ∨ l ≠ [] →
        (l.foldl semiStreamUpdate st).firstEdge.isSome = true) ∧
      (∀ jD jz,
        let D := streamGridD jD.val
        let z := streamGridZ (Fintype.card V) jz.val
        1 ≤ D / (2 * z) → 1 ≤ D * z / 2 →
        (l.foldl semiStreamUpdate st).levels jD jz =
          l.foldl (boundedAlgStreamStep (D / (2 * z)) (D * z / 2)) (st.levels jD jz)) := by
    intro l
    induction l with
    | nil =>
      intro st
      refine ⟨rfl, rfl, fun _ h ↦ Or.inl h, fun h ↦ h.resolve_right (by simp),
        fun _ _ _ _ ↦ rfl⟩
    | cons a l ih =>
      intro st
      simp only [List.foldl_cons, List.map_cons]
      have hih := ih (semiStreamUpdate st a)
      refine ⟨hih.1, hih.2.1, ?_, ?_, ?_⟩
      · intro e he
        rcases hih.2.2.1 e he with h1 | h2
        · dsimp only [semiStreamUpdate] at h1
          cases hst : st.firstEdge with
          | none =>
            rw [hst] at h1
            simp only [Option.or, Option.some.injEq] at h1
            exact Or.inr (h1 ▸ List.mem_cons_self ..)
          | some x =>
            rw [hst] at h1
            simp only [Option.or, Option.some.injEq] at h1
            exact Or.inl (h1 ▸ rfl)
        · exact Or.inr (List.mem_cons_of_mem a h2)
      · intro _
        apply hih.2.2.2.1
        left
        dsimp only [semiStreamUpdate]
        cases st.firstEdge <;> simp [Option.or]
      · intro jD jz h1 h2
        have hstep : (semiStreamUpdate st a).levels jD jz =
            boundedAlgStreamStep (streamGridD jD.val / (2 * streamGridZ (Fintype.card V) jz.val))
              (streamGridD jD.val * streamGridZ (Fintype.card V) jz.val / 2)
              (st.levels jD jz) a := by
          dsimp only [semiStreamUpdate]
          exact ite_eq_left ⟨h1, h2⟩
        rw [hih.2.2.2.2 jD jz h1 h2, hstep]
  have h := hgen s SemiStreamState.init
  refine ⟨by rw [starTrackerExec_eq_foldl]; exact h.1,
    by rw [starTrackerExec_eq_foldl]; exact h.2.1,
    fun e he ↦ ?_, fun hne ↦ h.2.2.2.1 (Or.inr hne), h.2.2.2.2⟩
  rcases h.2.2.1 e he with hinit | hmem
  · simp [SemiStreamState.init] at hinit
  · exact hmem

private theorem reverseDigraph_isEdgeStream {G : Digraph V} {s : List (V × V)}
    (hs : IsEdgeStream G s) :
    IsEdgeStream (⟨fun u v ↦ G.Adj v u⟩ : Digraph V) (s.map Prod.swap) := by
  refine ⟨hs.nodup.map Prod.swap_injective, fun e ↦ ?_⟩
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hs.mem_iff x).mp hx
  · intro hadj
    exact ⟨e.swap, (hs.mem_iff e.swap).mpr hadj, Prod.swap_swap e⟩

private theorem density_reverseDigraph (G : Digraph V) (A B : Finset V) :
    density (⟨fun u v ↦ G.Adj v u⟩ : Digraph V) A B = density G B A := by
  rw [density_eq, density_eq, mul_comm (A.card : ℝ)]
  congr 1
  norm_cast
  refine Finset.card_bij (fun e _ ↦ e.swap)
    (fun e he ↦ by
      obtain ⟨h1, h2, hadj⟩ := mem_edgesBetween.mp he
      exact mem_edgesBetween.mpr ⟨h2, h1, hadj⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun e he ↦ by
      obtain ⟨h1, h2, hadj⟩ := mem_edgesBetween.mp he
      exact ⟨e.swap, mem_edgesBetween.mpr ⟨h2, h1, hadj⟩, Prod.swap_swap e⟩)

private theorem semiStreamCandidates_sound [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {s : List (V × V)} (hs : IsEdgeStream G s)
    {c : Finset V × Finset V × ℝ} (hc : c ∈ semiStreamCandidates ((semiStreamingAlg V).state s)) :
    c.1.Nonempty ∧ c.2.1.Nonempty ∧ c.2.2 ≤ density G c.1 c.2.1 := by
  set st := (semiStreamingAlg V).state s
  obtain ⟨hout, hin, hfirst, _, hlev⟩ := semiStream_state_projections s
  have hrev : IsEdgeStream (⟨fun u v ↦ G.Adj v u⟩ : Digraph V) (s.map Prod.swap) :=
    reverseDigraph_isEdgeStream hs
  dsimp only [semiStreamCandidates] at hc
  simp only [List.mem_append] at hc
  rcases hc with ((((hc1 | hc2) | hc3) | hc4) | hc5) | hc6
  · cases hfe : st.firstEdge with
    | none => simp [hfe] at hc1
    | some e =>
      rw [hfe] at hc1
      simp only [List.mem_singleton] at hc1
      subst hc1
      have hadj : G.Adj e.1 e.2 := (hs.mem_iff e).mp (hfirst e hfe)
      refine ⟨singleton_nonempty e.1, singleton_nonempty e.2, ?_⟩
      rw [density_singleton_of_adj hadj]
  · simp only [List.mem_filterMap, List.mem_finRange, true_and] at hc2
    obtain ⟨j, hj⟩ := hc2
    split_ifs at hj with hcard
    · rcases Option.some.inj hj with rfl
      rw [hout] at hcard ⊢
      obtain ⟨hU, hden⟩ := starHighDegSet_density_ge hs j hcard
      exact ⟨hU, Finset.univ_nonempty, hden⟩
  · simp only [List.mem_filterMap, List.mem_finRange, true_and] at hc3
    obtain ⟨j, hj⟩ := hc3
    generalize hwl : (Finset.univ.filter fun u : V ↦
      (st.outStar.vertSaved j u).val = 2 ^ j.val).toList = wl at hj
    cases wl with
    | nil => simp at hj
    | cons u rest =>
      rcases Option.some.inj hj with rfl
      have hu : u ∈ Finset.univ.filter fun u : V ↦
          (st.outStar.vertSaved j u).val = 2 ^ j.val := by
        rw [← Finset.mem_toList, hwl]; exact List.mem_cons_self ..
      have hfull : (st.outStar.vertSaved j u).val = 2 ^ j.val := (mem_filter.mp hu).2
      rw [hout] at hfull ⊢
      obtain ⟨hT, hden⟩ := starSavedNeighbors_density_ge hs j u hfull
      exact ⟨singleton_nonempty u, hT, hden⟩
  · simp only [List.mem_filterMap, List.mem_finRange, true_and] at hc4
    obtain ⟨j, hj⟩ := hc4
    split_ifs at hj with hcard
    · rcases Option.some.inj hj with rfl
      rw [hin] at hcard ⊢
      obtain ⟨hW, hden⟩ := starHighDegSet_density_ge hrev j hcard
      rw [density_reverseDigraph] at hden
      exact ⟨Finset.univ_nonempty, hW, hden⟩
  · simp only [List.mem_filterMap, List.mem_finRange, true_and] at hc5
    obtain ⟨j, hj⟩ := hc5
    generalize hwl : (Finset.univ.filter fun v : V ↦
      (st.inStar.vertSaved j v).val = 2 ^ j.val).toList = wl at hj
    cases wl with
    | nil => simp at hj
    | cons v rest =>
      rcases Option.some.inj hj with rfl
      have hv : v ∈ Finset.univ.filter fun v : V ↦
          (st.inStar.vertSaved j v).val = 2 ^ j.val := by
        rw [← Finset.mem_toList, hwl]; exact List.mem_cons_self ..
      have hfull : (st.inStar.vertSaved j v).val = 2 ^ j.val := (mem_filter.mp hv).2
      rw [hin] at hfull ⊢
      obtain ⟨hS, hden⟩ := starSavedNeighbors_density_ge hrev j v hfull
      rw [density_reverseDigraph] at hden
      exact ⟨hS, singleton_nonempty v, hden⟩
  · simp only [List.mem_filterMap] at hc6
    obtain ⟨⟨jD, jz⟩, _, hp⟩ := hc6
    split_ifs at hp with hks
    · set D := streamGridD jD.val
      set z := streamGridZ (Fintype.card V) jz.val
      have hD_pos : 0 < D := by dsimp only [D, streamGridD]; positivity
      have hz_pos : 0 < z := by
        dsimp only [z, streamGridZ]
        have hN : 0 < Fintype.card V := Fintype.card_pos
        positivity
      have hst_eq : (st.levels jD jz).toLevelState =
          algStreamExec (D / (2 * z)) (D * z / 2) s := by
        rw [hlev jD jz hks.1 hks.2, boundedAlgStreamStep_foldl_eq hks.1 hks.2 s hs.nodup]
      rw [hst_eq] at hp
      cases hpost : algStreamPost (algStreamExec (D / (2 * z)) (D * z / 2) s)
          (streamMaxLevel (2 * Fintype.card V) 1) 1 z with
      | none => rw [hpost] at hp; simp at hp
      | some ST =>
        rw [hpost] at hp
        rcases Option.some.inj hp with rfl
        obtain ⟨hS, hT, hden⟩ := algStreamPost_density_ge hs (by norm_num) hD_pos hz_pos hpost
        refine ⟨hS, hT, ?_⟩
        have h4 : D / (2 * (1 + (1 : ℝ))) = D / 4 := by ring
        rwa [h4] at hden

/-- **Theorem 5.2**: `semiStreamingAlg` is a deterministic
single-pass semi-streaming algorithm using `O(|V| log^3 |V|)` bits (`O(|V| log^2 |V|)` words)
that outputs a `128 log_2 (2 |V|)`-approximate directed densest subgraph on every edge stream
`s` of every directed graph `G`. -/
theorem theorem_semi_streaming [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    {s : List (V × V)} (hs : IsEdgeStream G s) :
    IsApproxDensestSubgraph G
      (128 * Real.logb 2 ((2 * Fintype.card V : ℕ) : ℝ))
      ((semiStreamingAlg V).run s).1 ((semiStreamingAlg V).run s).2 := by
  set N := Fintype.card V
  set L := Real.logb 2 ((2 * N : ℕ) : ℝ)
  set st := (semiStreamingAlg V).state s
  set cands := semiStreamCandidates st
  set best := pickBestCandidate (Finset.univ, Finset.univ, 0) cands
  have hN_pos : 1 ≤ N := Fintype.card_pos
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    have : (2 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N)
    exact this
  have hbest_sound :
      best.1.Nonempty ∧ best.2.1.Nonempty ∧ best.2.2 ≤ density G best.1 best.2.1 := by
    rcases pickBestCandidate_mem (Finset.univ, Finset.univ, 0) cands with hinit | hmem
    · change (pickBestCandidate (Finset.univ, Finset.univ, 0) cands).1.Nonempty ∧
        (pickBestCandidate (Finset.univ, Finset.univ, 0) cands).2.1.Nonempty ∧
        (pickBestCandidate (Finset.univ, Finset.univ, 0) cands).2.2 ≤
          density G (pickBestCandidate (Finset.univ, Finset.univ, 0) cands).1
            (pickBestCandidate (Finset.univ, Finset.univ, 0) cands).2.1
      rw [hinit]
      exact ⟨Finset.univ_nonempty, Finset.univ_nonempty, density_nonneg G _ _⟩
    · exact semiStreamCandidates_sound hs hmem
  have hrun_eq : (semiStreamingAlg V).run s = (best.1, best.2.1) := rfl
  rw [hrun_eq]
  obtain ⟨Sstar, Tstar, hstar⟩ := exists_isDensestSubgraph G
  refine ⟨hbest_sound.1, hbest_sound.2.1, fun A B ↦ ?_⟩
  have hAB : density G A B ≤ density G Sstar Tstar := hstar.le_density A B
  by_cases hedge : ∃ u v, G.Adj u v
  · set Dstar := density G Sstar Tstar
    set zstar := ratio Sstar Tstar
    have hDstar_ge1 : 1 ≤ Dstar := one_le_density_of_isDensestSubgraph hstar hedge
    have hDstar_leN : Dstar ≤ (N : ℝ) := density_le_card G Sstar Tstar
    have hzstar_pos : 0 < zstar := ratio_pos hstar.left_nonempty hstar.right_nonempty
    suffices hlb : Dstar / (128 * L) ≤ best.2.2 by
      have h1 : Dstar / (128 * L) ≤ density G best.1 best.2.1 := hlb.trans hbest_sound.2.2
      have h128 : 0 < 128 * L := by positivity
      have h2 : Dstar ≤ density G best.1 best.2.1 * (128 * L) := (div_le_iff₀ h128).mp h1
      linarith
    obtain ⟨hout, hin, hfirst, hfirst_some, hlev⟩ := semiStream_state_projections s
    by_cases hcaseA : 64 * L ≤ Dstar / (2 * zstar) ∧ 64 * L ≤ Dstar * zstar / 2
    · -- Case A: both thresholds ≥ 64 L, so Algorithm 3 on the (D, z) grid succeeds with kS, kT ≥ 1
      have hDstar_sq : (64 * L) ^ 2 ≤ Dstar ^ 2 / 4 := by
        have hmul : (64 * L) * (64 * L) ≤ (Dstar / (2 * zstar)) * (Dstar * zstar / 2) :=
          mul_le_mul hcaseA.1 hcaseA.2 (by positivity) (by positivity)
        have hid : (Dstar / (2 * zstar)) * (Dstar * zstar / 2) = Dstar ^ 2 / 4 := by
          field_simp; ring
        linarith
      have hDstar_ge : 128 * L ≤ Dstar := by nlinarith
      have hx1 : 1 ≤ Dstar / (16 * L) := by
        rw [one_le_div (by positivity)]; linarith
      have hxN : Dstar / (16 * L) ≤ (N : ℝ) := by
        calc Dstar / (16 * L) ≤ Dstar := div_le_self (by linarith) (by linarith)
          _ ≤ (N : ℝ) := hDstar_leN
      obtain ⟨jD, hjD1, hjD2⟩ := exists_pow_two_grid hx1 hxN
      obtain ⟨jz, hjz1, hjz2⟩ :=
        exists_pow_two_ratio_grid hstar.left_nonempty hstar.right_nonempty
      set D := streamGridD jD.val
      set z := streamGridZ N jz.val
      have hD_low : Dstar / (32 * L) ≤ D := by
        have hdiv : Dstar / (16 * L) / 2 = Dstar / (32 * L) := by ring
        dsimp only [D, streamGridD]; linarith
      have hD_high : D ≤ Dstar / (16 * L) := hjD2
      have hz_low : zstar / 2 ≤ z := hjz1
      have hz_high : z ≤ zstar := hjz2
      have hD_pos : 0 < D := by dsimp only [D, streamGridD]; positivity
      have hz_pos : 0 < z := by dsimp only [z, streamGridZ]; positivity
      have hkS1 : 1 ≤ D / (2 * z) := by
        have h1 : Dstar / (32 * L) / (2 * zstar) ≤ D / (2 * z) :=
          div_le_div₀ (by positivity) hD_low (by positivity) (by linarith)
        have h2 : Dstar / (32 * L) / (2 * zstar) = (Dstar / (2 * zstar)) / (32 * L) := by
          field_simp
        rw [h2] at h1
        have h3 : (1 : ℝ) ≤ (Dstar / (2 * zstar)) / (32 * L) := by
          rw [one_le_div (by positivity)]; linarith
        linarith
      have hkT1 : 1 ≤ D * z / 2 := by
        have h1 : (Dstar / (32 * L)) * (zstar / 2) / 2 ≤ D * z / 2 := by
          have hm := mul_le_mul hD_low hz_low (by positivity) (by positivity)
          linarith
        have h2 : (Dstar / (32 * L)) * (zstar / 2) / 2 = (Dstar * zstar / 2) / (64 * L) := by
          field_simp; ring
        rw [h2] at h1
        have h3 : (1 : ℝ) ≤ (Dstar * zstar / 2) / (64 * L) := by
          rw [one_le_div (by positivity)]; linarith
        linarith
      set M := streamMaxLevel (2 * N) 1
      have hM_props := card_sq_le_pow_streamMaxLevel hN_pos (by norm_num : (0 : ℝ) < 1) le_rfl
      have hM_le : (M : ℝ) ≤ 2 * Real.logb (1 + (1 : ℝ)) ((2 * N : ℕ) : ℝ) := by
        dsimp only [M]
        rw [streamMaxLevel_eq]
        exact Nat.floor_le (by
          rw [show (1 + (1 : ℝ)) = 2 by norm_num]; linarith)
      have hnonemp := lemma_stream_nonempty hstar hs (by norm_num : (0 : ℝ) < 1) hD_pos hz_pos
        (n := 2 * N) (by rw [show (1 + (1 : ℝ)) = 2 by norm_num]; linarith)
        (by rw [show (1 + (1 : ℝ)) = 2 by norm_num]; linarith)
        (by rw [show (1 + (1 : ℝ)) = 2 by norm_num]; exact hz_low)
        hz_high hkS1 hkT1 hM_le
      obtain ⟨S, T, hpost⟩ := algStreamPost_exists_of_nonempty
        (algStreamExec (D / (2 * z)) (D * z / 2) s) (by norm_num : (0 : ℝ) < 1)
        hM_props.1 hM_props.2 hnonemp.1 hnonemp.2
      have hcand_mem : (S, T, D / 4) ∈ cands := by
        dsimp only [cands, semiStreamCandidates]
        simp only [List.mem_append]
        right
        simp only [List.mem_filterMap]
        refine ⟨(jD, jz), ?_, ?_⟩
        · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact ⟨jD, jz, rfl⟩
        · rw [ite_eq_left ⟨hkS1, hkT1⟩]
          have hst_eq : (st.levels jD jz).toLevelState =
              algStreamExec (D / (2 * z)) (D * z / 2) s := by
            rw [hlev jD jz hkS1 hkT1, boundedAlgStreamStep_foldl_eq hkS1 hkT1 s hs.nodup]
          rw [hst_eq, hpost]
      have hge : D / 4 ≤ best.2.2 :=
        pickBestCandidate_ge_of_mem (Finset.univ, Finset.univ, 0) hcand_mem
      have hdiv : Dstar / (32 * L) / 4 = Dstar / (128 * L) := by ring
      linarith
    · -- Case B: at least one threshold is < 64 L, so the out-star or in-star tracker succeeds
      have hB : Dstar / (2 * zstar) < 64 * L ∨ Dstar * zstar / 2 < 64 * L := by
        by_contra hnot
        push Not at hnot
        exact hcaseA hnot
      have hfirst_cand : (1 : ℝ) ≤ best.2.2 := by
        obtain ⟨u₀, v₀, hadj₀⟩ := hedge
        have hs_ne : s ≠ [] := fun hnil ↦ by
          have := (hs.mem_iff (u₀, v₀)).mpr hadj₀
          rw [hnil] at this; exact List.not_mem_nil this
        have hsome := hfirst_some hs_ne
        cases hfe : st.firstEdge with
        | none => rw [hfe] at hsome; cases hsome
        | some e =>
          have hmem : ({e.1}, {e.2}, (1 : ℝ)) ∈ cands := by
            dsimp only [cands, semiStreamCandidates]
            rw [hfe]
            simp
          exact pickBestCandidate_ge_of_mem (Finset.univ, Finset.univ, 0) hmem
      rcases hB with hB_in | hB_out
      · -- Subcase B2: large in-degree in T*
        obtain ⟨v₀, hv₀⟩ := hstar.right_nonempty
        have hdeg_in : Dstar * zstar / 2 ≤ (degRight G Finset.univ v₀ : ℝ) := by
          have h1 := (lemma_existence_self G hstar).2 v₀ hv₀
          have h2 : degRight G Sstar v₀ ≤ degRight G Finset.univ v₀ :=
            degRight_mono (Finset.subset_univ Sstar) v₀
          exact h1.trans (Nat.cast_le.mpr h2)
        have hrev : IsEdgeStream (⟨fun u v ↦ G.Adj v u⟩ : Digraph V) (s.map Prod.swap) :=
          reverseDigraph_isEdgeStream hs
        have hdeg_eq : degLeft (⟨fun u v ↦ G.Adj v u⟩ : Digraph V) Finset.univ v₀ =
            degRight G Finset.univ v₀ := by
          classical
          rw [degLeft_eq_card_filter, degRight_eq_card_filter]
        by_cases hd2 : 2 ≤ degRight G Finset.univ v₀
        · obtain ⟨j, hj_lb, hj_case⟩ := starTracker_exists_good hrev (by rwa [hdeg_eq])
          rw [hdeg_eq] at hj_lb
          have hcand_lb : Real.sqrt ((2 ^ j.val : ℕ) : ℝ) ≤ best.2.2 := by
            rcases hj_case with hhigh | hstar_v
            · have hmem : (Finset.univ, starHighDegSet st.inStar j,
                  Real.sqrt ((2 ^ j.val : ℕ) : ℝ)) ∈ cands := by
                dsimp only [cands, semiStreamCandidates]
                simp only [List.mem_append]
                refine Or.inl (Or.inl (Or.inr ?_))
                simp only [List.mem_filterMap, List.mem_finRange, true_and]
                exact ⟨j, by rw [hin, ite_eq_left hhigh]⟩
              exact pickBestCandidate_ge_of_mem (Finset.univ, Finset.univ, 0) hmem
            · have hwin_ne : (Finset.univ.filter fun v : V ↦
                  (st.inStar.vertSaved j v).val = 2 ^ j.val).Nonempty :=
                ⟨v₀, mem_filter.mpr ⟨mem_univ _, by rw [hin]; exact hstar_v⟩⟩
              have hlist_ne : (Finset.univ.filter fun v : V ↦
                  (st.inStar.vertSaved j v).val = 2 ^ j.val).toList ≠ [] := by
                intro hnil
                obtain ⟨x, hx⟩ := hwin_ne
                have := (Finset.mem_toList).mpr hx
                rw [hnil] at this; exact List.not_mem_nil this
              cases hwl : (Finset.univ.filter fun v : V ↦
                  (st.inStar.vertSaved j v).val = 2 ^ j.val).toList with
              | nil => exact (hlist_ne hwl).elim
              | cons v rest =>
                have hmem : (starSavedNeighbors st.inStar j v, {v},
                    Real.sqrt ((2 ^ j.val : ℕ) : ℝ)) ∈ cands := by
                  dsimp only [cands, semiStreamCandidates]
                  simp only [List.mem_append]
                  refine Or.inl (Or.inr ?_)
                  simp only [List.mem_filterMap, List.mem_finRange, true_and]
                  exact ⟨j, by simp [hwl]⟩
                exact pickBestCandidate_ge_of_mem (Finset.univ, Finset.univ, 0) hmem
          have hDsq : Dstar ^ 2 / 4 ≤ (64 * L) * (degRight G Finset.univ v₀ : ℝ) := by
            have hid : Dstar ^ 2 / 4 = (Dstar / (2 * zstar)) * (Dstar * zstar / 2) := by
              field_simp; ring
            rw [hid]
            exact mul_le_mul hB_in.le hdeg_in (by positivity) (by positivity)
          have hsq : Dstar / 2 ≤ Real.sqrt (64 * L) *
              Real.sqrt (degRight G Finset.univ v₀ : ℝ) := by
            rw [← Real.sqrt_mul (by positivity)]
            calc Dstar / 2 = Real.sqrt ((Dstar / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
              _ = Real.sqrt (Dstar ^ 2 / 4) := by congr 1; ring
              _ ≤ Real.sqrt (64 * L * (degRight G Finset.univ v₀ : ℝ)) := Real.sqrt_le_sqrt hDsq
          have hsqrt64 : Real.sqrt (64 * L) ≤ 8 * L := by
            have h1 : 64 * L ≤ (8 * L) ^ 2 := by nlinarith
            calc Real.sqrt (64 * L) ≤ Real.sqrt ((8 * L) ^ 2) := Real.sqrt_le_sqrt h1
              _ = 8 * L := Real.sqrt_sq (by positivity)
          have hstep : Dstar / 2 ≤ (8 * L) * Real.sqrt (degRight G Finset.univ v₀ : ℝ) :=
            hsq.trans (mul_le_mul_of_nonneg_right hsqrt64 (Real.sqrt_nonneg _))
          have hbound : Dstar / (128 * L) ≤ Real.sqrt (degRight G Finset.univ v₀ : ℝ) / 2 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          exact hbound.trans (hj_lb.trans hcand_lb)
        · have hd1 : (degRight G Finset.univ v₀ : ℝ) ≤ 1 := by exact_mod_cast (by omega : _ ≤ 1)
          have hDsq : Dstar ^ 2 / 4 ≤ 64 * L := by
            have hid : Dstar ^ 2 / 4 = (Dstar / (2 * zstar)) * (Dstar * zstar / 2) := by
              field_simp; ring
            rw [hid]
            have := mul_le_mul hB_in.le (hdeg_in.trans hd1) (by positivity) (by positivity)
            linarith
          have hD_le : Dstar ≤ 128 * L := by nlinarith
          have hbound : Dstar / (128 * L) ≤ 1 := (div_le_one (by positivity)).mpr hD_le
          exact hbound.trans hfirst_cand
      · -- Subcase B1: large out-degree in S*
        obtain ⟨u₀, hu₀⟩ := hstar.left_nonempty
        have hdeg_out : Dstar / (2 * zstar) ≤ (degLeft G Finset.univ u₀ : ℝ) := by
          have h1 := (lemma_existence_self G hstar).1 u₀ hu₀
          have h2 : degLeft G Tstar u₀ ≤ degLeft G Finset.univ u₀ :=
            degLeft_mono (Finset.subset_univ Tstar) u₀
          exact h1.trans (Nat.cast_le.mpr h2)
        by_cases hd2 : 2 ≤ degLeft G Finset.univ u₀
        · obtain ⟨j, hj_lb, hj_case⟩ := starTracker_exists_good hs hd2
          have hcand_lb : Real.sqrt ((2 ^ j.val : ℕ) : ℝ) ≤ best.2.2 := by
            rcases hj_case with hhigh | hstar_u
            · have hmem : (starHighDegSet st.outStar j, Finset.univ,
                  Real.sqrt ((2 ^ j.val : ℕ) : ℝ)) ∈ cands := by
                dsimp only [cands, semiStreamCandidates]
                simp only [List.mem_append]
                refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
                simp only [List.mem_filterMap, List.mem_finRange, true_and]
                exact ⟨j, by rw [hout, ite_eq_left hhigh]⟩
              exact pickBestCandidate_ge_of_mem (Finset.univ, Finset.univ, 0) hmem
            · have hwin_ne : (Finset.univ.filter fun u : V ↦
                  (st.outStar.vertSaved j u).val = 2 ^ j.val).Nonempty :=
                ⟨u₀, mem_filter.mpr ⟨mem_univ _, by rw [hout]; exact hstar_u⟩⟩
              have hlist_ne : (Finset.univ.filter fun u : V ↦
                  (st.outStar.vertSaved j u).val = 2 ^ j.val).toList ≠ [] := by
                intro hnil
                obtain ⟨x, hx⟩ := hwin_ne
                have := (Finset.mem_toList).mpr hx
                rw [hnil] at this; exact List.not_mem_nil this
              cases hwl : (Finset.univ.filter fun u : V ↦
                  (st.outStar.vertSaved j u).val = 2 ^ j.val).toList with
              | nil => exact (hlist_ne hwl).elim
              | cons u rest =>
                have hmem : ({u}, starSavedNeighbors st.outStar j u,
                    Real.sqrt ((2 ^ j.val : ℕ) : ℝ)) ∈ cands := by
                  dsimp only [cands, semiStreamCandidates]
                  simp only [List.mem_append]
                  refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
                  simp only [List.mem_filterMap, List.mem_finRange, true_and]
                  exact ⟨j, by simp [hwl]⟩
                exact pickBestCandidate_ge_of_mem (Finset.univ, Finset.univ, 0) hmem
          have hDsq : Dstar ^ 2 / 4 ≤ (64 * L) * (degLeft G Finset.univ u₀ : ℝ) := by
            have hid : Dstar ^ 2 / 4 = (Dstar * zstar / 2) * (Dstar / (2 * zstar)) := by
              field_simp; ring
            rw [hid]
            exact mul_le_mul hB_out.le hdeg_out (by positivity) (by positivity)
          have hsq : Dstar / 2 ≤ Real.sqrt (64 * L) *
              Real.sqrt (degLeft G Finset.univ u₀ : ℝ) := by
            rw [← Real.sqrt_mul (by positivity)]
            calc Dstar / 2 = Real.sqrt ((Dstar / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
              _ = Real.sqrt (Dstar ^ 2 / 4) := by congr 1; ring
              _ ≤ Real.sqrt (64 * L * (degLeft G Finset.univ u₀ : ℝ)) := Real.sqrt_le_sqrt hDsq
          have hsqrt64 : Real.sqrt (64 * L) ≤ 8 * L := by
            have h1 : 64 * L ≤ (8 * L) ^ 2 := by nlinarith
            calc Real.sqrt (64 * L) ≤ Real.sqrt ((8 * L) ^ 2) := Real.sqrt_le_sqrt h1
              _ = 8 * L := Real.sqrt_sq (by positivity)
          have hstep : Dstar / 2 ≤ (8 * L) * Real.sqrt (degLeft G Finset.univ u₀ : ℝ) :=
            hsq.trans (mul_le_mul_of_nonneg_right hsqrt64 (Real.sqrt_nonneg _))
          have hbound : Dstar / (128 * L) ≤ Real.sqrt (degLeft G Finset.univ u₀ : ℝ) / 2 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          exact hbound.trans (hj_lb.trans hcand_lb)
        · have hd1 : (degLeft G Finset.univ u₀ : ℝ) ≤ 1 := by exact_mod_cast (by omega : _ ≤ 1)
          have hDsq : Dstar ^ 2 / 4 ≤ 64 * L := by
            have hid : Dstar ^ 2 / 4 = (Dstar * zstar / 2) * (Dstar / (2 * zstar)) := by
              field_simp; ring
            rw [hid]
            have := mul_le_mul hB_out.le (hdeg_out.trans hd1) (by positivity) (by positivity)
            linarith
          have hD_le : Dstar ≤ 128 * L := by nlinarith
          have hbound : Dstar / (128 * L) ≤ 1 := (div_le_one (by positivity)).mpr hD_le
          exact hbound.trans hfirst_cand
  · have hE0 : edgesBetween G Sstar Tstar = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      exact hedge ⟨e.1, e.2, (mem_edgesBetween.mp he).2.2⟩
    have hD0 : density G Sstar Tstar = 0 := by
      rw [density_eq, hE0, card_empty, Nat.cast_zero, zero_div]
    rw [hD0] at hAB
    have hnn : 0 ≤ (128 * L) * density G best.1 best.2.1 :=
      mul_nonneg (by positivity) (density_nonneg G _ _)
    exact hAB.trans hnn

/-- **Result 2**: for every finite nonempty vertex type `V`, there exists a
deterministic single-pass semi-streaming algorithm (`Cslib.Streaming.Algorithm`) using
`O(|V| log^3 |V|)` bits (`O(|V| log^2 |V|)` words) that outputs an `O(log |V|)`-approximate
directed densest subgraph on every edge stream of every directed graph `G` (and hence also gives
a zero-error `Cslib.Streaming.Randomized` semi-streaming algorithm). -/
theorem result_semi_streaming :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V],
        let A := semiStreamingAlg V
        (∀ m, A.SpaceLE m (semiStreamBits (Fintype.card V))) ∧
        (semiStreamBits (Fintype.card V) ≤
          16 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) ^ 2 *
            Nat.clog 2 (Fintype.card V + 1)) ∧
        (∀ (G : Digraph V) (s : List (V × V)), IsEdgeStream G s →
          IsApproxDensestSubgraph G
            (C * Real.logb 2 ((2 * Fintype.card V : ℕ) : ℝ))
            (A.run s).1 (A.run s).2) ∧
        (∀ (G : Digraph V),
          Cslib.Streaming.Randomized.Solves (PMF.pure A) 0
            (fun s out ↦ IsEdgeStream G s →
              IsApproxDensestSubgraph G
                (C * Real.logb 2 ((2 * Fintype.card V : ℕ) : ℝ)) out.1 out.2)
            (Fintype.card V ^ 2) ∧
          Cslib.Streaming.Randomized.SpaceLE (PMF.pure A)
            (Fintype.card V ^ 2) (semiStreamBits (Fintype.card V))) := by
  refine ⟨128, by norm_num, fun V _ _ _ ↦ ?_⟩
  refine ⟨fun m ↦ semiStreamingAlg_spaceLE V m,
    semiStreamBits_le (Fintype.card V) Fintype.card_pos,
    fun G s hs ↦ theorem_semi_streaming G hs,
    fun G ↦ ⟨Cslib.Streaming.Randomized.solves_pure (semiStreamingAlg V)
      (fun s _ hs ↦ theorem_semi_streaming G hs),
      Cslib.Streaming.Randomized.spaceLE_pure
        (semiStreamingAlg_spaceLE V (Fintype.card V ^ 2))⟩⟩

end SemiStreamingAlgorithm

section UndirectedRemark

variable {V : Type*}

/-- View an undirected `SimpleGraph V` as a symmetric `Digraph V`. -/
def undirectedDigraph (H : SimpleGraph V) : Digraph V where
  Adj := H.Adj

/-- Undirected subgraph density `|E(U, U)| / |U|` (twice the undirected edge-to-vertex ratio,
matching the bipartite density `ρ(U, U)` of `H`). -/
noncomputable def undirectedDensity (H : SimpleGraph V) (U : Finset V) : ℝ :=
  density (undirectedDigraph H) U U

/-- `z = 1` specialization state for undirected graphs (`O(|V| log^2 |V|)` bits =
`O(|V| log |V|)` words; Section 5 Remark, `main.tex:912-915`). -/
@[ext]
structure UndirectedSemiStreamState (V : Type*) [Fintype V] where
  /-- First observed edge in the stream, if any. -/
  firstEdge : Option (V × V)
  /-- Parallel `D`-grid of bounded Algorithm 3 states with fixed `z = 1`. -/
  levels : Fin (streamGridSize (Fintype.card V)) → BoundedLevelState V

/-- Initial state for the undirected specialization. -/
def UndirectedSemiStreamState.init [Fintype V] : UndirectedSemiStreamState V where
  firstEdge := none
  levels := fun _ ↦ BoundedLevelState.init

/-- Single-edge update for the undirected `z = 1` specialization. -/
noncomputable def undirectedSemiStreamUpdate [Fintype V] [DecidableEq V]
    (st : UndirectedSemiStreamState V) (e : V × V) : UndirectedSemiStreamState V where
  firstEdge := st.firstEdge.or (some e)
  levels := fun jD ↦
    let D := streamGridD jD.val
    let _ : Decidable (1 ≤ D / 2) := Classical.dec _
    if 1 ≤ D / 2 then boundedAlgStreamStep (D / 2) (D / 2) (st.levels jD) e
    else st.levels jD

/-- Certified undirected candidates `(U, lb)` extracted from `UndirectedSemiStreamState`. -/
noncomputable def undirectedCandidates [Fintype V] [DecidableEq V]
    (st : UndirectedSemiStreamState V) : List (Finset V × Finset V × ℝ) :=
  let N := Fintype.card V
  let cFirst : List (Finset V × Finset V × ℝ) :=
    match st.firstEdge with
    | none => []
    | some (u, v) => [({u, v}, {u, v}, 1)]
  let M := streamMaxLevel (2 * N) 1
  let cAlg3 : List (Finset V × Finset V × ℝ) :=
    (List.finRange (streamGridSize N)).filterMap fun jD ↦
      let D := streamGridD jD.val
      let _ : Decidable (1 ≤ D / 2) := Classical.dec _
      if 1 ≤ D / 2 then
        match algStreamPost (st.levels jD).toLevelState M 1 1 with
        | none => none
        | some (S, T) => some (S ∪ T, S ∪ T, D / 8)
      else none
  cFirst ++ cAlg3

/-- Output subset `U` of the undirected single-pass semi-streaming algorithm. -/
noncomputable def undirectedSemiStreamOutput [Fintype V] [DecidableEq V]
    (st : UndirectedSemiStreamState V) : Finset V :=
  (pickBestCandidate (Finset.univ, Finset.univ, 0) (undirectedCandidates st)).1

/-- Deterministic single-pass semi-streaming algorithm for undirected densest subgraph
(`z = 1` specialization, `main.tex:912-915`). -/
noncomputable def undirectedSemiStreamingAlg (V : Type*) [Fintype V] [DecidableEq V] :
    Cslib.Streaming.Algorithm (UndirectedSemiStreamState V) (V × V) (Finset V) where
  init := UndirectedSemiStreamState.init
  update := undirectedSemiStreamUpdate
  output := undirectedSemiStreamOutput

/-- Explicit `O(N log^2 N)`-bit (`O(N log N)`-word) space budget for `undirectedSemiStreamingAlg`.
-/
def undirectedSemiStreamBits (N : ℕ) : ℕ :=
  (2 + 4 * streamGridSize N * N) * Nat.clog 2 (N + 1)

private def undirectedEquiv [Fintype V] :
    UndirectedSemiStreamState V ≃
      Option (V × V) × (Fin (streamGridSize (Fintype.card V)) → BoundedLevelState V) where
  toFun st := (st.firstEdge, st.levels)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFintypeUndirectedSemiStreamState [Fintype V] [DecidableEq V] :
    Fintype (UndirectedSemiStreamState V) :=
  Fintype.ofEquiv _ undirectedEquiv.symm

/-- Space bound: `undirectedSemiStreamingAlg` uses `O(|V| log^2 |V|)` bits (`O(|V| log |V|)`
words), saving a `log |V|` factor over the directed case (`main.tex:912-915`). -/
theorem undirectedSemiStreamingAlg_spaceLE (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) :
    (undirectedSemiStreamingAlg V).SpaceLE m (undirectedSemiStreamBits (Fintype.card V)) := by
  apply Cslib.Streaming.Algorithm.spaceLE_of_card_le
  set N := Fintype.card V
  set K := streamGridSize N
  set w := Nat.clog 2 (N + 1)
  have h1 : N + 1 ≤ 2 ^ w := Nat.le_pow_clog (by decide) (N + 1)
  have h2 : N * N + 1 ≤ 2 ^ (2 * w) := by
    have hsq : N * N + 1 ≤ (N + 1) ^ 2 := by nlinarith
    calc N * N + 1 ≤ (N + 1) ^ 2 := hsq
      _ ≤ (2 ^ w) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 2 ^ (2 * w) := by rw [← pow_mul, mul_comm]
  rw [Fintype.card_congr undirectedEquiv]
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin,
    card_boundedLevelState]
  have hlev : ((N + 1) ^ (4 * N)) ^ K ≤ 2 ^ (4 * K * N * w) := by
    calc ((N + 1) ^ (4 * N)) ^ K ≤ ((2 ^ w) ^ (4 * N)) ^ K :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left h1 _) _
      _ = 2 ^ (4 * K * N * w) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  calc (N * N + 1) * ((N + 1) ^ (4 * N)) ^ K
      ≤ 2 ^ (2 * w) * 2 ^ (4 * K * N * w) := Nat.mul_le_mul h2 hlev
    _ = 2 ^ undirectedSemiStreamBits N := by
        rw [← pow_add]; dsimp only [undirectedSemiStreamBits, K, w]; congr 1; ring

private theorem undirected_state_projections [Fintype V] [DecidableEq V] (s : List (V × V)) :
    (∀ e, ((undirectedSemiStreamingAlg V).state s).firstEdge = some e → e ∈ s) ∧
    (s ≠ [] → ((undirectedSemiStreamingAlg V).state s).firstEdge.isSome = true) ∧
    (∀ jD,
      let D := streamGridD jD.val
      1 ≤ D / 2 →
      ((undirectedSemiStreamingAlg V).state s).levels jD =
        s.foldl (boundedAlgStreamStep (D / 2) (D / 2)) BoundedLevelState.init) := by
  have hgen : ∀ (l : List (V × V)) (st : UndirectedSemiStreamState V),
      (∀ e, (l.foldl undirectedSemiStreamUpdate st).firstEdge = some e →
        st.firstEdge = some e ∨ e ∈ l) ∧
      (st.firstEdge.isSome = true ∨ l ≠ [] →
        (l.foldl undirectedSemiStreamUpdate st).firstEdge.isSome = true) ∧
      (∀ jD,
        let D := streamGridD jD.val
        1 ≤ D / 2 →
        (l.foldl undirectedSemiStreamUpdate st).levels jD =
          l.foldl (boundedAlgStreamStep (D / 2) (D / 2)) (st.levels jD)) := by
    intro l
    induction l with
    | nil =>
      intro st
      exact ⟨fun _ h ↦ Or.inl h, fun h ↦ h.resolve_right (by simp), fun _ _ ↦ rfl⟩
    | cons a l ih =>
      intro st
      simp only [List.foldl_cons]
      have hih := ih (undirectedSemiStreamUpdate st a)
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases hih.1 e he with h1 | h2
        · dsimp only [undirectedSemiStreamUpdate] at h1
          cases hst : st.firstEdge with
          | none =>
            rw [hst] at h1
            simp only [Option.or, Option.some.injEq] at h1
            exact Or.inr (h1 ▸ List.mem_cons_self ..)
          | some x =>
            rw [hst] at h1
            simp only [Option.or, Option.some.injEq] at h1
            exact Or.inl (h1 ▸ rfl)
        · exact Or.inr (List.mem_cons_of_mem a h2)
      · intro _
        apply hih.2.1
        left
        dsimp only [undirectedSemiStreamUpdate]
        cases st.firstEdge <;> simp [Option.or]
      · intro jD h1
        have hstep : (undirectedSemiStreamUpdate st a).levels jD =
            boundedAlgStreamStep (streamGridD jD.val / 2) (streamGridD jD.val / 2)
              (st.levels jD) a := by
          dsimp only [undirectedSemiStreamUpdate]
          exact ite_eq_left h1
        rw [hih.2.2 jD h1, hstep]
  have h := hgen s UndirectedSemiStreamState.init
  refine ⟨fun e he ↦ ?_, fun hne ↦ h.2.1 (Or.inr hne), h.2.2⟩
  rcases h.1 e he with hinit | hmem
  · simp [UndirectedSemiStreamState.init] at hinit
  · exact hmem

private theorem undirectedDensity_pair_ge_one [DecidableEq V] {H : SimpleGraph V}
    {u v : V} (hadj : H.Adj u v) : (1 : ℝ) ≤ undirectedDensity H {u, v} := by
  have hne : u ≠ v := H.ne_of_adj hadj
  have hcard : ({u, v} : Finset V).card = 2 := card_pair hne
  have hE : 2 ≤ (edgesBetween (undirectedDigraph H) {u, v} {u, v}).card := by
    have hsub : ({(u, v), (v, u)} : Finset (V × V)) ⊆
        edgesBetween (undirectedDigraph H) {u, v} {u, v} := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_edgesBetween.mpr ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _),
          hadj⟩
      · exact mem_edgesBetween.mpr ⟨mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _,
          hadj.symm⟩
    have h2 : ({(u, v), (v, u)} : Finset (V × V)).card = 2 :=
      card_pair fun h ↦ hne (Prod.mk.inj h).1
    exact h2 ▸ card_le_card hsub
  rw [undirectedDensity, density_eq, hcard]
  have hsq : Real.sqrt (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 2 := by
    rw [Real.sqrt_mul_self (by norm_num)]; norm_num
  rw [hsq, one_le_div (by norm_num)]
  exact_mod_cast hE

/-- **Undirected Specialization Remark (`main.tex:912-915`)**: setting `z = 1` removes the `z`-grid,
reducing space to `O(|V| log^2 |V|)` bits (`O(|V| log |V|)` words) while deterministically
outputting a nonempty subset `U` achieving a `256 log_2 (2 |V|)`-approximation of the undirected
densest subgraph on every symmetric edge stream of `H`. -/
theorem theorem_semi_streaming_undirected [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) {s : List (V × V)} (hs : IsEdgeStream (undirectedDigraph H) s) :
    let U := (undirectedSemiStreamingAlg V).run s
    U.Nonempty ∧
    ∀ A : Finset V,
      undirectedDensity H A ≤
        (256 * Real.logb 2 ((2 * Fintype.card V : ℕ) : ℝ)) * undirectedDensity H U := by
  set N := Fintype.card V
  set L := Real.logb 2 ((2 * N : ℕ) : ℝ)
  set st := (undirectedSemiStreamingAlg V).state s
  set cands := undirectedCandidates st
  set best := pickBestCandidate (Finset.univ, Finset.univ, 0) cands
  have hN_pos : 1 ≤ N := Fintype.card_pos
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact_mod_cast (by omega : 2 ≤ 2 * N)
  obtain ⟨hfirst, hfirst_some, hlev⟩ := undirected_state_projections s
  have hcand_sound : ∀ c ∈ cands, c.1.Nonempty ∧ c.2.2 ≤ undirectedDensity H c.1 := by
    intro c hc
    dsimp only [cands, undirectedCandidates] at hc
    rw [List.mem_append] at hc
    rcases hc with hc1 | hc2
    · cases hfe : st.firstEdge with
      | none => simp [hfe] at hc1
      | some e =>
        rw [hfe] at hc1
        simp only [List.mem_singleton] at hc1
        subst hc1
        have hadj : H.Adj e.1 e.2 := (hs.mem_iff e).mp (hfirst e hfe)
        exact ⟨insert_nonempty _ _, undirectedDensity_pair_ge_one hadj⟩
    · simp only [List.mem_filterMap, List.mem_finRange, true_and] at hc2
      obtain ⟨jD, hjD⟩ := hc2
      split_ifs at hjD with hD2
      · set D := streamGridD jD.val
        have hD_pos : 0 < D := by dsimp only [D, streamGridD]; positivity
        have hst_eq : (st.levels jD).toLevelState = algStreamExec (D / 2) (D / 2) s := by
          rw [hlev jD hD2, boundedAlgStreamStep_foldl_eq hD2 hD2 s hs.nodup]
        rw [hst_eq] at hjD
        cases hpost : algStreamPost (algStreamExec (D / 2) (D / 2) s)
            (streamMaxLevel (2 * N) 1) 1 1 with
        | none => rw [hpost] at hjD; simp at hjD
        | some ST =>
          rw [hpost] at hjD
          rcases Option.some.inj hjD with rfl
          have hpost' : algStreamPost (algStreamExec (D / (2 * 1)) (D * 1 / 2) s)
              (streamMaxLevel (2 * N) 1) 1 1 = some ST := by
            simpa [mul_one] using hpost
          obtain ⟨hU, hden⟩ := algStreamPost_union_density_ge hs (by norm_num) hD_pos hpost'
          have h8 : D / (4 * (1 + (1 : ℝ))) = D / 8 := by ring
          rw [h8] at hden
          exact ⟨hU, hden⟩
  have hbest_sound : best.1.Nonempty ∧ best.2.2 ≤ undirectedDensity H best.1 := by
    rcases pickBestCandidate_mem (Finset.univ, Finset.univ, 0) cands with hinit | hmem
    · change (pickBestCandidate (Finset.univ, Finset.univ, 0) cands).1.Nonempty ∧
        (pickBestCandidate (Finset.univ, Finset.univ, 0) cands).2.2 ≤
          undirectedDensity H (pickBestCandidate (Finset.univ, Finset.univ, 0) cands).1
      rw [hinit]
      exact ⟨Finset.univ_nonempty, density_nonneg _ _ _⟩
    · exact hcand_sound best hmem
  refine ⟨hbest_sound.1, fun A ↦ ?_⟩
  change undirectedDensity H A ≤ (256 * L) * undirectedDensity H best.1
  by_cases hA : A.Nonempty
  · by_cases hbig : 64 * L ≤ undirectedDensity H A
    · have hA_leN : undirectedDensity H A ≤ (N : ℝ) := density_le_card _ A A
      have hx1 : 1 ≤ undirectedDensity H A / (16 * L) := by
        rw [one_le_div (by positivity)]; linarith
      have hxN : undirectedDensity H A / (16 * L) ≤ (N : ℝ) :=
        (div_le_self (by linarith) (by linarith)).trans hA_leN
      obtain ⟨jD, hjD1, hjD2⟩ := exists_pow_two_grid hx1 hxN
      set D := streamGridD jD.val
      have hD_low : undirectedDensity H A / (32 * L) ≤ D := by
        have hdiv : undirectedDensity H A / (16 * L) / 2 = undirectedDensity H A / (32 * L) := by
          ring
        dsimp only [D, streamGridD]; linarith
      have hD_pos : 0 < D := by dsimp only [D, streamGridD]; positivity
      have hD2 : 1 ≤ D / 2 := by
        have h2 : (2 : ℝ) ≤ undirectedDensity H A / (32 * L) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      have hratA : ratio A A = 1 := by
        rw [ratio_eq, div_self (Nat.cast_ne_zero.mpr hA.card_pos.ne'), Real.sqrt_one]
      set M := streamMaxLevel (2 * N) 1
      have hM_props := card_sq_le_pow_streamMaxLevel hN_pos (by norm_num : (0 : ℝ) < 1) le_rfl
      have hM_le : (M : ℝ) ≤ 2 * Real.logb (1 + (1 : ℝ)) ((2 * N : ℕ) : ℝ) := by
        dsimp only [M]
        rw [streamMaxLevel_eq]
        exact Nat.floor_le (by rw [show (1 + (1 : ℝ)) = 2 by norm_num]; linarith)
      have hnonemp := lemma_stream_nonempty_of_pair hA hA hs (by norm_num : (0 : ℝ) < 1) hD_pos
        one_pos (n := 2 * N) (by rw [show (1 + (1 : ℝ)) = 2 by norm_num]; linarith)
        (by
          rw [show (1 + (1 : ℝ)) = 2 by norm_num,
            show 8 * (2 : ℝ) * Real.logb 2 ((2 * N : ℕ) : ℝ) = 16 * L by ring]
          exact hjD2)
        (by rw [hratA]; norm_num) (by rw [hratA])
        (by simpa [mul_one] using hD2) (by simpa [mul_one] using hD2) hM_le
      obtain ⟨S, T, hpost⟩ := algStreamPost_exists_of_nonempty
        (algStreamExec (D / (2 * 1)) (D * 1 / 2) s) (by norm_num : (0 : ℝ) < 1)
        hM_props.1 hM_props.2 hnonemp.1 hnonemp.2
      have hpost' : algStreamPost (algStreamExec (D / 2) (D / 2) s) M 1 1 = some (S, T) := by
        simpa [mul_one] using hpost
      have hcand_mem : (S ∪ T, S ∪ T, D / 8) ∈ cands := by
        dsimp only [cands, undirectedCandidates]
        rw [List.mem_append]; right
        simp only [List.mem_filterMap, List.mem_finRange, true_and]
        refine ⟨jD, ?_⟩
        rw [ite_eq_left hD2]
        have hst_eq : (st.levels jD).toLevelState = algStreamExec (D / 2) (D / 2) s := by
          rw [hlev jD hD2, boundedAlgStreamStep_foldl_eq hD2 hD2 s hs.nodup]
        rw [hst_eq, hpost']
      have hge := pickBestCandidate_ge_of_mem (Finset.univ, Finset.univ, 0) hcand_mem
      have hden : D / 8 ≤ undirectedDensity H best.1 := hge.trans hbest_sound.2
      have h32 : undirectedDensity H A / (256 * L) ≤ undirectedDensity H best.1 := by
        have : undirectedDensity H A / (256 * L) ≤ D / 8 := by
          have h1 : undirectedDensity H A / (256 * L) =
              (undirectedDensity H A / (32 * L)) / 8 := by ring
          linarith
        exact this.trans hden
      exact (div_le_iff₀ (by positivity)).mp h32 |>.trans (by rw [mul_comm])
    · push Not at hbig
      by_cases hedge : ∃ u v, H.Adj u v
      · obtain ⟨u₀, v₀, hadj₀⟩ := hedge
        have hs_ne : s ≠ [] := fun hnil ↦ by
          have := (hs.mem_iff (u₀, v₀)).mpr hadj₀
          rw [hnil] at this; exact List.not_mem_nil this
        have hsome := hfirst_some hs_ne
        cases hfe : st.firstEdge with
        | none => rw [hfe] at hsome; cases hsome
        | some e =>
          have hmem : ({e.1, e.2}, {e.1, e.2}, (1 : ℝ)) ∈ cands := by
            dsimp only [cands, undirectedCandidates]
            rw [hfe]; simp
          have h1 : (1 : ℝ) ≤ undirectedDensity H best.1 :=
            (pickBestCandidate_ge_of_mem (Finset.univ, Finset.univ, 0) hmem).trans hbest_sound.2
          nlinarith
      · have hE0 : edgesBetween (undirectedDigraph H) A A = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          exact hedge ⟨e.1, e.2, (mem_edgesBetween.mp he).2.2⟩
        have hD0 : undirectedDensity H A = 0 := by
          rw [undirectedDensity, density_eq, hE0, card_empty, Nat.cast_zero, zero_div]
        rw [hD0]
        exact mul_nonneg (by positivity) (density_nonneg _ _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, undirectedDensity, density_empty_left]
    exact mul_nonneg (by positivity) (density_nonneg _ _ _)

end UndirectedRemark

end Papers.arxiv_2509_21729
