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

public import Papers.arxiv_2509_21729.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Section 5 (Part 1): Algorithm 3, Level-Degree Invariants, and Lemma 5.1

This module formalizes Algorithm 3, Lemma 5.1, and the level-degree invariants of
Mitrović–Pan–Qaempanah–Raeisi (`arXiv:2509.21729`, Section 5).

## Main definitions

* `Papers.arxiv_2509_21729.IsEdgeStream`: a duplicate-free list containing exactly the directed
  edges of `G`.
* `Papers.arxiv_2509_21729.StreamLevelState`, `algStreamStep`, `algStreamExec`: exact state and
  single-pass edge update of Algorithm 3 (`main.tex:790-815`).
* `Papers.arxiv_2509_21729.streamLevelLeft`, `streamLevelRight`: level sets `S_i`, `T_i`
  (`main.tex:816-817`).
* `Papers.arxiv_2509_21729.algStreamLiteralPost`: literal post-processing loop of Algorithm 3
  (`main.tex:818-825`), which returns `(S_i, T_i)`.
* `Papers.arxiv_2509_21729.algStreamPost`: repaired post-processing loop, which checks
  `|S_{i-1}|` vs `z^2 |T_{i-1}|` and returns `(S_{i-1}, T_{i-1})`.

## Main results

* `lemma_stream_nonempty`: repaired Lemma 5.1 under the sharp integrality guard `1 ≤ D / (2 *
  z)` and
  `1 ≤ D * z / 2`.
* `Papers.arxiv_2509_21729.algStreamPost_density_ge`: every pair returned by `algStreamPost` has
  density at least `D / (2 * (1 + ε))`.
* `Papers.arxiv_2509_21729.algStreamPost_exists_of_nonempty`: when `S_M` and `T_M` are nonempty
  and `(|V| : ℝ)^2 ≤ (1 + ε)^M` with `1 ≤ M`, `algStreamPost` returns `some (S, T)`.
-/

public section

namespace Papers.arxiv_2509_21729

open Finset

section EdgeStream

variable {V : Type*}

/-- A list `s` is an edge stream of `G` if it has no duplicates and contains exactly the directed
edges of `G`. -/
structure IsEdgeStream (G : Digraph V) (s : List (V × V)) : Prop where
  /-- No edge appears more than once in the stream. -/
  nodup : s.Nodup
  /-- The stream contains exactly the directed edges of `G`. -/
  mem_iff : ∀ e : V × V, e ∈ s ↔ G.Adj e.1 e.2

/-- Every finite directed graph admits an edge stream. -/
theorem exists_isEdgeStream [Finite V] (G : Digraph V) : ∃ s, IsEdgeStream G s := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨(edgesBetween G Finset.univ Finset.univ).toList,
    Finset.nodup_toList _, fun e ↦ ?_⟩
  simp only [Finset.mem_toList, mem_edgesBetween, Finset.mem_univ, true_and]

/-- The length of an edge stream is at most `|V|^2`. -/
theorem IsEdgeStream.length_le [Fintype V] {G : Digraph V} {s : List (V × V)}
    (hs : IsEdgeStream G s) : s.length ≤ Fintype.card V ^ 2 := by
  classical
  have hlen : s.length = s.toFinset.card := (List.toFinset_card_of_nodup hs.nodup).symm
  rw [hlen]
  calc s.toFinset.card
      ≤ Fintype.card (V × V) := Finset.card_le_univ _
    _ = Fintype.card V ^ 2 := by rw [Fintype.card_prod, sq]

/-- The `toFinset` of an edge stream equals `edgesBetween G univ univ`. -/
theorem IsEdgeStream.toFinset_eq [Fintype V] [DecidableEq V] {G : Digraph V} {s : List (V × V)}
    (hs : IsEdgeStream G s) : s.toFinset = edgesBetween G Finset.univ Finset.univ := by
  ext e
  simp only [List.mem_toFinset, mem_edgesBetween, Finset.mem_univ, true_and]
  exact hs.mem_iff e

end EdgeStream

section Algorithm3

variable {V : Type*}

/-- Per-vertex level and current-level degree state maintained by Algorithm 3 (`main.tex:796-798`).
-/
@[ext]
structure StreamLevelState (V : Type*) where
  /-- Current level `l_S(u)` of each left vertex `u`. -/
  lS : V → ℕ
  /-- Current level `l_T(v)` of each right vertex `v`. -/
  lT : V → ℕ
  /-- Current-level degree counter `d_S(u)` of each left vertex `u`. -/
  dS : V → ℕ
  /-- Current-level degree counter `d_T(v)` of each right vertex `v`. -/
  dT : V → ℕ

/-- Initial all-zero state of Algorithm 3 (`main.tex:796-797`). -/
def StreamLevelState.init : StreamLevelState V where
  lS := fun _ ↦ 0
  lT := fun _ ↦ 0
  dS := fun _ ↦ 0
  dT := fun _ ↦ 0

/-- Single-edge update of Algorithm 3 (`main.tex:800-814`). -/
noncomputable def algStreamStep [DecidableEq V] (kS kT : ℝ)
    (st : StreamLevelState V) (e : V × V) : StreamLevelState V :=
  let u := e.1
  let v := e.2
  let dS_inc := if st.lS u ≤ st.lT v then st.dS u + 1 else st.dS u
  let dT_inc := if st.lT v ≤ st.lS u then st.dT v + 1 else st.dT v
  let advS := (kS ≤ (dS_inc : ℝ))
  let advT := (kT ≤ (dT_inc : ℝ))
  let _ : Decidable advS := Classical.dec _
  let _ : Decidable advT := Classical.dec _
  { lS := Function.update st.lS u (if advS then st.lS u + 1 else st.lS u)
    lT := Function.update st.lT v (if advT then st.lT v + 1 else st.lT v)
    dS := Function.update st.dS u (if advS then 0 else dS_inc)
    dT := Function.update st.dT v (if advT then 0 else dT_inc) }

/-- Final state of Algorithm 3 after processing an edge stream `s` (`main.tex:799-815`). -/
noncomputable def algStreamExec [DecidableEq V] (kS kT : ℝ) (s : List (V × V)) :
    StreamLevelState V :=
  s.foldl (algStreamStep kS kT) StreamLevelState.init

/-- `algStreamExec` equals `List.foldl` of `algStreamStep` from `StreamLevelState.init`. -/
theorem algStreamExec_eq_foldl [DecidableEq V] (kS kT : ℝ) (s : List (V × V)) :
    algStreamExec kS kT s = s.foldl (algStreamStep kS kT) StreamLevelState.init := by
  rfl

/-- Initial left level is `0`. -/
@[simp]
theorem StreamLevelState.init_lS (u : V) :
    (StreamLevelState.init : StreamLevelState V).lS u = 0 := by
  rfl

/-- Initial right level is `0`. -/
@[simp]
theorem StreamLevelState.init_lT (v : V) :
    (StreamLevelState.init : StreamLevelState V).lT v = 0 := by
  rfl

/-- Initial left degree counter is `0`. -/
@[simp]
theorem StreamLevelState.init_dS (u : V) :
    (StreamLevelState.init : StreamLevelState V).dS u = 0 := by
  rfl

/-- Initial right degree counter is `0`. -/
@[simp]
theorem StreamLevelState.init_dT (v : V) :
    (StreamLevelState.init : StreamLevelState V).dT v = 0 := by
  rfl

/-- Left-level update formula for `algStreamStep`. -/
theorem algStreamStep_lS [DecidableEq V] (kS kT : ℝ) (st : StreamLevelState V)
    (e : V × V) (x : V) :
    (algStreamStep kS kT st e).lS x =
      let dS_inc := if st.lS e.1 ≤ st.lT e.2 then st.dS e.1 + 1 else st.dS e.1
      let _ : Decidable (kS ≤ (dS_inc : ℝ)) := Classical.dec _
      Function.update st.lS e.1 (if kS ≤ (dS_inc : ℝ) then st.lS e.1 + 1 else st.lS e.1) x := by
  rfl

/-- Right-level update formula for `algStreamStep`. -/
theorem algStreamStep_lT [DecidableEq V] (kS kT : ℝ) (st : StreamLevelState V)
    (e : V × V) (y : V) :
    (algStreamStep kS kT st e).lT y =
      let dT_inc := if st.lT e.2 ≤ st.lS e.1 then st.dT e.2 + 1 else st.dT e.2
      let _ : Decidable (kT ≤ (dT_inc : ℝ)) := Classical.dec _
      Function.update st.lT e.2 (if kT ≤ (dT_inc : ℝ) then st.lT e.2 + 1 else st.lT e.2) y := by
  rfl

/-- Left-degree update formula for `algStreamStep`. -/
theorem algStreamStep_dS [DecidableEq V] (kS kT : ℝ) (st : StreamLevelState V)
    (e : V × V) (x : V) :
    (algStreamStep kS kT st e).dS x =
      let dS_inc := if st.lS e.1 ≤ st.lT e.2 then st.dS e.1 + 1 else st.dS e.1
      let _ : Decidable (kS ≤ (dS_inc : ℝ)) := Classical.dec _
      Function.update st.dS e.1 (if kS ≤ (dS_inc : ℝ) then 0 else dS_inc) x := by
  rfl

/-- Right-degree update formula for `algStreamStep`. -/
theorem algStreamStep_dT [DecidableEq V] (kS kT : ℝ) (st : StreamLevelState V)
    (e : V × V) (y : V) :
    (algStreamStep kS kT st e).dT y =
      let dT_inc := if st.lT e.2 ≤ st.lS e.1 then st.dT e.2 + 1 else st.dT e.2
      let _ : Decidable (kT ≤ (dT_inc : ℝ)) := Classical.dec _
      Function.update st.dT e.2 (if kT ≤ (dT_inc : ℝ) then 0 else dT_inc) y := by
  rfl

/-- Level set `S_i = {u ∈ V : l_S(u) ≥ i}` (`main.tex:816`). -/
def streamLevelLeft [Fintype V] (st : StreamLevelState V) (i : ℕ) : Finset V :=
  Finset.univ.filter fun u ↦ i ≤ st.lS u

/-- Level set `T_i = {v ∈ V : l_T(v) ≥ i}` (`main.tex:817`). -/
def streamLevelRight [Fintype V] (st : StreamLevelState V) (i : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ i ≤ st.lT v

/-- Maximum level index `M = ⌊2 log_{1+ε} n⌋` (`main.tex:816-818`). -/
noncomputable def streamMaxLevel (n : ℕ) (ε : ℝ) : ℕ :=
  ⌊2 * Real.logb (1 + ε) (n : ℝ)⌋₊

/-- Formula for `streamMaxLevel`. -/
theorem streamMaxLevel_eq (n : ℕ) (ε : ℝ) :
    streamMaxLevel n ε = ⌊2 * Real.logb (1 + ε) (n : ℝ)⌋₊ := by
  rfl

/-- Membership in `streamLevelLeft`. -/
theorem mem_streamLevelLeft [Fintype V] {st : StreamLevelState V} {i : ℕ} {u : V} :
    u ∈ streamLevelLeft st i ↔ i ≤ st.lS u := by
  simp [streamLevelLeft]

/-- Membership in `streamLevelRight`. -/
theorem mem_streamLevelRight [Fintype V] {st : StreamLevelState V} {i : ℕ} {v : V} :
    v ∈ streamLevelRight st i ↔ i ≤ st.lT v := by
  simp [streamLevelRight]

/-- `S_0 = univ`. -/
theorem streamLevelLeft_zero [Fintype V] (st : StreamLevelState V) :
    streamLevelLeft st 0 = Finset.univ := by
  ext u
  simp [mem_streamLevelLeft]

/-- `T_0 = univ`. -/
theorem streamLevelRight_zero [Fintype V] (st : StreamLevelState V) :
    streamLevelRight st 0 = Finset.univ := by
  ext v
  simp [mem_streamLevelRight]

/-- Level sets `S_i` are antitone in `i`. -/
theorem streamLevelLeft_anti [Fintype V] (st : StreamLevelState V) {i j : ℕ} (h : i ≤ j) :
    streamLevelLeft st j ⊆ streamLevelLeft st i := by
  intro u hu
  exact mem_streamLevelLeft.mpr (h.trans (mem_streamLevelLeft.mp hu))

/-- Level sets `T_i` are antitone in `i`. -/
theorem streamLevelRight_anti [Fintype V] (st : StreamLevelState V) {i j : ℕ} (h : i ≤ j) :
    streamLevelRight st j ⊆ streamLevelRight st i := by
  intro v hv
  exact mem_streamLevelRight.mpr (h.trans (mem_streamLevelRight.mp hv))

/-- Literal Algorithm 3 post-processing loop (`main.tex:818-825`) checking indices `i = 1, ..., M`
and returning `(S_i, T_i)`. -/
noncomputable def algStreamLiteralPostAux [Fintype V] (st : StreamLevelState V)
    (ε z : ℝ) : ℕ → ℕ → Option (Finset V × Finset V)
  | _, 0 => none
  | i, k + 1 =>
    let Si := streamLevelLeft st i
    let Ti := streamLevelRight st i
    let Sp := streamLevelLeft st (i - 1)
    let Tp := streamLevelRight st (i - 1)
    let condS := (Si.card : ℝ) ≥ z ^ 2 * (Ti.card : ℝ) ∧
      (Si.card : ℝ) ≥ (Sp.card : ℝ) / (1 + ε)
    let condT := (Si.card : ℝ) ≤ z ^ 2 * (Ti.card : ℝ) ∧
      (Ti.card : ℝ) ≥ (Tp.card : ℝ) / (1 + ε)
    let _ : Decidable condS := Classical.dec _
    let _ : Decidable condT := Classical.dec _
    if condS then some (Si, Ti)
    else if condT then some (Si, Ti)
    else algStreamLiteralPostAux st ε z (i + 1) k

/-- Literal Algorithm 3 post-processing loop over `i = 1, ..., M` (`main.tex:818-825`). -/
noncomputable def algStreamLiteralPost [Fintype V] (st : StreamLevelState V)
    (M : ℕ) (ε z : ℝ) : Option (Finset V × Finset V) :=
  algStreamLiteralPostAux st ε z 1 M

/-- First-step reduction of `algStreamLiteralPost` when the `i = 1` left branch fires. -/
theorem algStreamLiteralPost_eq_some_of_first_left [Fintype V] (st : StreamLevelState V)
    {M' : ℕ} {ε z : ℝ}
    (hcond : ((streamLevelLeft st 1).card : ℝ) ≥ z ^ 2 * ((streamLevelRight st 1).card : ℝ) ∧
      ((streamLevelLeft st 1).card : ℝ) ≥ ((streamLevelLeft st 0).card : ℝ) / (1 + ε)) :
    algStreamLiteralPost st (M' + 1) ε z =
      some (streamLevelLeft st 1, streamLevelRight st 1) := by
  unfold algStreamLiteralPost algStreamLiteralPostAux
  dsimp only
  exact ite_eq_left hcond

/-- Repaired Algorithm 3 post-processing loop checking `S_{i-1}, T_{i-1}` nonempty, comparing
`|S_{i-1}|` vs `z^2 |T_{i-1}|`, and returning `(S_{i-1}, T_{i-1})`. -/
noncomputable def algStreamPostAux [Fintype V] (st : StreamLevelState V)
    (ε z : ℝ) : ℕ → ℕ → Option (Finset V × Finset V)
  | _, 0 => none
  | i, k + 1 =>
    let Si := streamLevelLeft st i
    let Ti := streamLevelRight st i
    let Sp := streamLevelLeft st (i - 1)
    let Tp := streamLevelRight st (i - 1)
    let condS := Sp.Nonempty ∧ Tp.Nonempty ∧
      (Sp.card : ℝ) ≥ z ^ 2 * (Tp.card : ℝ) ∧
      (Si.card : ℝ) ≥ (Sp.card : ℝ) / (1 + ε)
    let condT := Sp.Nonempty ∧ Tp.Nonempty ∧
      (Sp.card : ℝ) ≤ z ^ 2 * (Tp.card : ℝ) ∧
      (Ti.card : ℝ) ≥ (Tp.card : ℝ) / (1 + ε)
    let _ : Decidable condS := Classical.dec _
    let _ : Decidable condT := Classical.dec _
    if condS then some (Sp, Tp)
    else if condT then some (Sp, Tp)
    else algStreamPostAux st ε z (i + 1) k

/-- Repaired Algorithm 3 post-processing loop over `i = 1, ..., M`. -/
noncomputable def algStreamPost [Fintype V] (st : StreamLevelState V)
    (M : ℕ) (ε z : ℝ) : Option (Finset V × Finset V) :=
  algStreamPostAux st ε z 1 M

end Algorithm3

section Invariants

variable {V : Type*}

/-- Core inductive invariant linking the processed edge set `seen` to the Algorithm 3 state `st`. -/
private structure StreamInv [DecidableEq V] (G : Digraph V) (kS kT : ℝ)
    (seen : Finset (V × V)) (st : StreamLevelState V) : Prop where
  adj : ∀ e ∈ seen, G.Adj e.1 e.2
  dS_lt : ∀ u, (st.dS u : ℝ) < kS
  dT_lt : ∀ v, (st.dT v : ℝ) < kT
  dS_le : ∀ u, st.dS u ≤ (seen.filter fun e ↦ e.1 = u ∧ st.lS u ≤ st.lT e.2).card
  dT_le : ∀ v, st.dT v ≤ (seen.filter fun e ↦ e.2 = v ∧ st.lT v ≤ st.lS e.1).card
  lS_deg : ∀ u i, 1 ≤ i → i ≤ st.lS u →
    kS ≤ ((seen.filter fun e ↦ e.1 = u ∧ i - 1 ≤ st.lT e.2).card : ℝ)
  lT_deg : ∀ v i, 1 ≤ i → i ≤ st.lT v →
    kT ≤ ((seen.filter fun e ↦ e.2 = v ∧ i - 1 ≤ st.lS e.1).card : ℝ)
  total_ge : ∀ (A B : Finset V),
    (seen.filter fun e ↦ e.1 ∈ A ∧ e.2 ∈ B).card ≤
      ∑ u ∈ A, (st.lS u * Nat.ceil kS + st.dS u) +
      ∑ v ∈ B, (st.lT v * Nat.ceil kT + st.dT v)
  left_le : ∀ u, st.lS u * Nat.ceil kS + st.dS u ≤ (seen.filter fun e ↦ e.1 = u).card
  right_le : ∀ v, st.lT v * Nat.ceil kT + st.dT v ≤ (seen.filter fun e ↦ e.2 = v).card

private theorem streamInv_init [DecidableEq V] (G : Digraph V) {kS kT : ℝ}
    (hkS : 0 < kS) (hkT : 0 < kT) :
    StreamInv G kS kT ∅ StreamLevelState.init := by
  refine ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; simpa [StreamLevelState.init] using hkS
  · intro _; simpa [StreamLevelState.init] using hkT
  · intro _; simp [StreamLevelState.init]
  · intro _; simp [StreamLevelState.init]
  · intro _ i hi hle; simp [StreamLevelState.init] at hle; omega
  · intro _ i hi hle; simp [StreamLevelState.init] at hle; omega
  · intro A B; simp [StreamLevelState.init]
  · intro _; simp [StreamLevelState.init]
  · intro _; simp [StreamLevelState.init]

private theorem streamInv_step [DecidableEq V] {G : Digraph V} {kS kT : ℝ}
    (hkS : 0 < kS) (hkT : 0 < kT)
    {seen : Finset (V × V)} {st : StreamLevelState V}
    (hinv : StreamInv G kS kT seen st) {e : V × V}
    (hnot : e ∉ seen) (hadj : G.Adj e.1 e.2) :
    StreamInv G kS kT (insert e seen) (algStreamStep kS kT st e) := by
  rcases e with ⟨u₀, v₀⟩
  set st' := algStreamStep kS kT st (u₀, v₀)
  set dS_inc := if st.lS u₀ ≤ st.lT v₀ then st.dS u₀ + 1 else st.dS u₀
  set dT_inc := if st.lT v₀ ≤ st.lS u₀ then st.dT v₀ + 1 else st.dT v₀
  set advS := (kS ≤ (dS_inc : ℝ))
  set advT := (kT ≤ (dT_inc : ℝ))
  have hlS_mono : ∀ x, st.lS x ≤ st'.lS x := by
    intro x
    change st.lS x ≤ Function.update st.lS u₀ (if advS then st.lS u₀ + 1 else st.lS u₀) x
    by_cases hx : x = u₀
    · subst hx; simp only [Function.update_self]; split_ifs <;> omega
    · simp only [Function.update_of_ne hx]; exact le_rfl
  have hlT_mono : ∀ y, st.lT y ≤ st'.lT y := by
    intro y
    change st.lT y ≤ Function.update st.lT v₀ (if advT then st.lT v₀ + 1 else st.lT v₀) y
    by_cases hy : y = v₀
    · subst hy; simp only [Function.update_self]; split_ifs <;> omega
    · simp only [Function.update_of_ne hy]; exact le_rfl
  have hdS_lt_ceil : st.dS u₀ < Nat.ceil kS := Nat.lt_ceil.mpr (hinv.dS_lt u₀)
  have hdT_lt_ceil : st.dT v₀ < Nat.ceil kT := Nat.lt_ceil.mpr (hinv.dT_lt v₀)
  have hIS_u₀ : st'.lS u₀ * Nat.ceil kS + st'.dS u₀ =
      st.lS u₀ * Nat.ceil kS + dS_inc := by
    change (Function.update st.lS u₀ (if advS then st.lS u₀ + 1 else st.lS u₀) u₀) * Nat.ceil kS +
      (Function.update st.dS u₀ (if advS then 0 else dS_inc) u₀) = _
    simp only [Function.update_self]
    by_cases h : advS
    · rw [ite_eq_left h, ite_eq_left h, add_zero]
      have hceil_le : Nat.ceil kS ≤ dS_inc := Nat.ceil_le.mpr h
      have hdS_eq : dS_inc = Nat.ceil kS := by
        dsimp only [dS_inc] at hceil_le ⊢
        split_ifs at hceil_le ⊢ <;> omega
      rw [hdS_eq]; ring
    · rw [ite_eq_right h, ite_eq_right h]
  have hIT_v₀ : st'.lT v₀ * Nat.ceil kT + st'.dT v₀ =
      st.lT v₀ * Nat.ceil kT + dT_inc := by
    change (Function.update st.lT v₀ (if advT then st.lT v₀ + 1 else st.lT v₀) v₀) * Nat.ceil kT +
      (Function.update st.dT v₀ (if advT then 0 else dT_inc) v₀) = _
    simp only [Function.update_self]
    by_cases h : advT
    · rw [ite_eq_left h, ite_eq_left h, add_zero]
      have hceil_le : Nat.ceil kT ≤ dT_inc := Nat.ceil_le.mpr h
      have hdT_eq : dT_inc = Nat.ceil kT := by
        dsimp only [dT_inc] at hceil_le ⊢
        split_ifs at hceil_le ⊢ <;> omega
      rw [hdT_eq]; ring
    · rw [ite_eq_right h, ite_eq_right h]
  have hIS_ne : ∀ x, x ≠ u₀ →
      st'.lS x * Nat.ceil kS + st'.dS x = st.lS x * Nat.ceil kS + st.dS x := by
    intro x hx
    change (Function.update st.lS u₀ _ x) * Nat.ceil kS + (Function.update st.dS u₀ _ x) = _
    simp [Function.update_of_ne hx]
  have hIT_ne : ∀ y, y ≠ v₀ →
      st'.lT y * Nat.ceil kT + st'.dT y = st.lT y * Nat.ceil kT + st.dT y := by
    intro y hy
    change (Function.update st.lT v₀ _ y) * Nat.ceil kT + (Function.update st.dT v₀ _ y) = _
    simp [Function.update_of_ne hy]
  have hIS_mono : ∀ x, st.lS x * Nat.ceil kS + st.dS x ≤ st'.lS x * Nat.ceil kS + st'.dS x := by
    intro x
    by_cases hx : x = u₀
    · subst hx; rw [hIS_u₀]; dsimp only [dS_inc]; split_ifs <;> omega
    · rw [hIS_ne x hx]
  have hIT_mono : ∀ y, st.lT y * Nat.ceil kT + st.dT y ≤ st'.lT y * Nat.ceil kT + st'.dT y := by
    intro y
    by_cases hy : y = v₀
    · subst hy; rw [hIT_v₀]; dsimp only [dT_inc]; split_ifs <;> omega
    · rw [hIT_ne y hy]
  have hfiltS_inc : ∀ u, st.lS u ≤ st.lT v₀ → u = u₀ →
      (seen.filter fun e ↦ e.1 = u ∧ st.lS u ≤ st.lT e.2).card + 1 ≤
        ((insert (u₀, v₀) seen).filter fun e ↦ e.1 = u ∧ st.lS u ≤ st'.lT e.2).card := by
    intro u hle hu
    subst hu
    have hsub : insert (u, v₀) (seen.filter fun e ↦ e.1 = u ∧ st.lS u ≤ st.lT e.2) ⊆
        (insert (u, v₀) seen).filter fun e ↦ e.1 = u ∧ st.lS u ≤ st'.lT e.2 := by
      intro x hx
      rw [mem_insert] at hx
      rw [mem_filter, mem_insert]
      rcases hx with rfl | hx
      · exact ⟨Or.inl rfl, rfl, hle.trans (hlT_mono v₀)⟩
      · obtain ⟨hxs, hx1, hx2⟩ := mem_filter.mp hx
        exact ⟨Or.inr hxs, hx1, hx2.trans (hlT_mono x.2)⟩
    have hnot' : (u, v₀) ∉ seen.filter fun e ↦ e.1 = u ∧ st.lS u ≤ st.lT e.2 := fun h ↦
      hnot (mem_filter.mp h).1
    calc (seen.filter fun e ↦ e.1 = u ∧ st.lS u ≤ st.lT e.2).card + 1
        = (insert (u, v₀) (seen.filter fun e ↦ e.1 = u ∧ st.lS u ≤ st.lT e.2)).card := by
          rw [card_insert_of_notMem hnot']
      _ ≤ ((insert (u, v₀) seen).filter fun e ↦ e.1 = u ∧ st.lS u ≤ st'.lT e.2).card :=
          card_le_card hsub
  have hfiltT_inc : ∀ v, st.lT v ≤ st.lS u₀ → v = v₀ →
      (seen.filter fun e ↦ e.2 = v ∧ st.lT v ≤ st.lS e.1).card + 1 ≤
        ((insert (u₀, v₀) seen).filter fun e ↦ e.2 = v ∧ st.lT v ≤ st'.lS e.1).card := by
    intro v hle hv
    subst hv
    have hsub : insert (u₀, v) (seen.filter fun e ↦ e.2 = v ∧ st.lT v ≤ st.lS e.1) ⊆
        (insert (u₀, v) seen).filter fun e ↦ e.2 = v ∧ st.lT v ≤ st'.lS e.1 := by
      intro x hx
      rw [mem_insert] at hx
      rw [mem_filter, mem_insert]
      rcases hx with rfl | hx
      · exact ⟨Or.inl rfl, rfl, hle.trans (hlS_mono u₀)⟩
      · obtain ⟨hxs, hx1, hx2⟩ := mem_filter.mp hx
        exact ⟨Or.inr hxs, hx1, hx2.trans (hlS_mono x.1)⟩
    have hnot' : (u₀, v) ∉ seen.filter fun e ↦ e.2 = v ∧ st.lT v ≤ st.lS e.1 := fun h ↦
      hnot (mem_filter.mp h).1
    calc (seen.filter fun e ↦ e.2 = v ∧ st.lT v ≤ st.lS e.1).card + 1
        = (insert (u₀, v) (seen.filter fun e ↦ e.2 = v ∧ st.lT v ≤ st.lS e.1)).card := by
          rw [card_insert_of_notMem hnot']
      _ ≤ ((insert (u₀, v) seen).filter fun e ↦ e.2 = v ∧ st.lT v ≤ st'.lS e.1).card :=
          card_le_card hsub
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hadj
    · exact hinv.adj x hx
  · intro u
    change ((Function.update st.dS u₀ (if advS then 0 else dS_inc) u : ℕ) : ℝ) < kS
    by_cases hu : u = u₀
    · subst hu
      simp only [Function.update_self]
      by_cases h : advS
      · rw [ite_eq_left h, Nat.cast_zero]; exact hkS
      · rw [ite_eq_right h]; exact lt_of_not_ge h
    · simp only [Function.update_of_ne hu]; exact hinv.dS_lt u
  · intro v
    change ((Function.update st.dT v₀ (if advT then 0 else dT_inc) v : ℕ) : ℝ) < kT
    by_cases hv : v = v₀
    · subst hv
      simp only [Function.update_self]
      by_cases h : advT
      · rw [ite_eq_left h, Nat.cast_zero]; exact hkT
      · rw [ite_eq_right h]; exact lt_of_not_ge h
    · simp only [Function.update_of_ne hv]; exact hinv.dT_lt v
  · intro u
    by_cases hu : u = u₀
    · subst hu
      by_cases h : advS
      · have hd0 : st'.dS u = 0 := by
          change Function.update st.dS u (if advS then 0 else dS_inc) u = 0
          simp [h]
        rw [hd0]; exact Nat.zero_le _
      · have hl_eq : st'.lS u = st.lS u := by
          change Function.update st.lS u (if advS then st.lS u + 1 else st.lS u) u = st.lS u
          simp [h]
        have hd_eq : st'.dS u = dS_inc := by
          change Function.update st.dS u (if advS then 0 else dS_inc) u = dS_inc
          simp [h]
        rw [hl_eq, hd_eq]
        dsimp only [dS_inc]
        split_ifs with hle
        · exact (Nat.add_le_add_right (hinv.dS_le u) 1).trans (hfiltS_inc u hle rfl)
        · refine (hinv.dS_le u).trans (card_le_card fun x hx ↦ ?_)
          obtain ⟨hxs, hx1, hx2⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨mem_insert_of_mem hxs, hx1, hx2.trans (hlT_mono x.2)⟩
    · have hl_eq : st'.lS u = st.lS u := by
        change Function.update st.lS u₀ _ u = st.lS u
        exact Function.update_of_ne hu _ _
      have hd_eq : st'.dS u = st.dS u := by
        change Function.update st.dS u₀ _ u = st.dS u
        exact Function.update_of_ne hu _ _
      rw [hl_eq, hd_eq]
      refine (hinv.dS_le u).trans (card_le_card fun x hx ↦ ?_)
      obtain ⟨hxs, hx1, hx2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_insert_of_mem hxs, hx1, hx2.trans (hlT_mono x.2)⟩
  · intro v
    by_cases hv : v = v₀
    · subst hv
      by_cases h : advT
      · have hd0 : st'.dT v = 0 := by
          change Function.update st.dT v (if advT then 0 else dT_inc) v = 0
          simp [h]
        rw [hd0]; exact Nat.zero_le _
      · have hl_eq : st'.lT v = st.lT v := by
          change Function.update st.lT v (if advT then st.lT v + 1 else st.lT v) v = st.lT v
          simp [h]
        have hd_eq : st'.dT v = dT_inc := by
          change Function.update st.dT v (if advT then 0 else dT_inc) v = dT_inc
          simp [h]
        rw [hl_eq, hd_eq]
        dsimp only [dT_inc]
        split_ifs with hle
        · exact (Nat.add_le_add_right (hinv.dT_le v) 1).trans (hfiltT_inc v hle rfl)
        · refine (hinv.dT_le v).trans (card_le_card fun x hx ↦ ?_)
          obtain ⟨hxs, hx1, hx2⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨mem_insert_of_mem hxs, hx1, hx2.trans (hlS_mono x.1)⟩
    · have hl_eq : st'.lT v = st.lT v := by
        change Function.update st.lT v₀ _ v = st.lT v
        exact Function.update_of_ne hv _ _
      have hd_eq : st'.dT v = st.dT v := by
        change Function.update st.dT v₀ _ v = st.dT v
        exact Function.update_of_ne hv _ _
      rw [hl_eq, hd_eq]
      refine (hinv.dT_le v).trans (card_le_card fun x hx ↦ ?_)
      obtain ⟨hxs, hx1, hx2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_insert_of_mem hxs, hx1, hx2.trans (hlS_mono x.1)⟩
  · intro u i hi hle
    by_cases hold : i ≤ st.lS u
    · refine (hinv.lS_deg u i hi hold).trans (Nat.cast_le.mpr (card_le_card fun x hx ↦ ?_))
      obtain ⟨hxs, hx1, hx2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_insert_of_mem hxs, hx1, hx2.trans (hlT_mono x.2)⟩
    · have hu : u = u₀ := by
        by_contra hne
        have hl_eq : st'.lS u = st.lS u := by
          change Function.update st.lS u₀ _ u = st.lS u
          exact Function.update_of_ne hne _ _
        omega
      subst hu
      have hadv : advS := by
        by_contra hnot_adv
        have hl_eq : st'.lS u = st.lS u := by
          change Function.update st.lS u (if advS then st.lS u + 1 else st.lS u) u = st.lS u
          simp [hnot_adv]
        omega
      have hl_eq : st'.lS u = st.lS u + 1 := by
        change Function.update st.lS u (if advS then st.lS u + 1 else st.lS u) u = st.lS u + 1
        simp [hadv]
      have hi_eq : i - 1 = st.lS u := by omega
      rw [hi_eq]
      have hle_uv : st.lS u ≤ st.lT v₀ := by
        by_contra hnot_le
        have hd_eq : dS_inc = st.dS u := ite_eq_right hnot_le
        have hlt := hinv.dS_lt u
        have hge : kS ≤ (dS_inc : ℝ) := hadv
        rw [hd_eq] at hge
        linarith
      have hd_eq : dS_inc = st.dS u + 1 := ite_eq_left hle_uv
      have hge : kS ≤ ((st.dS u + 1 : ℕ) : ℝ) := by
        have h' : kS ≤ (dS_inc : ℝ) := hadv
        rwa [hd_eq] at h'
      exact hge.trans (Nat.cast_le.mpr
        ((Nat.add_le_add_right (hinv.dS_le u) 1).trans (hfiltS_inc u hle_uv rfl)))
  · intro v i hi hle
    by_cases hold : i ≤ st.lT v
    · refine (hinv.lT_deg v i hi hold).trans (Nat.cast_le.mpr (card_le_card fun x hx ↦ ?_))
      obtain ⟨hxs, hx1, hx2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_insert_of_mem hxs, hx1, hx2.trans (hlS_mono x.1)⟩
    · have hv : v = v₀ := by
        by_contra hne
        have hl_eq : st'.lT v = st.lT v := by
          change Function.update st.lT v₀ _ v = st.lT v
          exact Function.update_of_ne hne _ _
        omega
      subst hv
      have hadv : advT := by
        by_contra hnot_adv
        have hl_eq : st'.lT v = st.lT v := by
          change Function.update st.lT v (if advT then st.lT v + 1 else st.lT v) v = st.lT v
          simp [hnot_adv]
        omega
      have hl_eq : st'.lT v = st.lT v + 1 := by
        change Function.update st.lT v (if advT then st.lT v + 1 else st.lT v) v = st.lT v + 1
        simp [hadv]
      have hi_eq : i - 1 = st.lT v := by omega
      rw [hi_eq]
      have hle_vu : st.lT v ≤ st.lS u₀ := by
        by_contra hnot_le
        have hd_eq : dT_inc = st.dT v := ite_eq_right hnot_le
        have hlt := hinv.dT_lt v
        have hge : kT ≤ (dT_inc : ℝ) := hadv
        rw [hd_eq] at hge
        linarith
      have hd_eq : dT_inc = st.dT v + 1 := ite_eq_left hle_vu
      have hge : kT ≤ ((st.dT v + 1 : ℕ) : ℝ) := by
        have h' : kT ≤ (dT_inc : ℝ) := hadv
        rwa [hd_eq] at h'
      exact hge.trans (Nat.cast_le.mpr
        ((Nat.add_le_add_right (hinv.dT_le v) 1).trans (hfiltT_inc v hle_vu rfl)))
  · intro A B
    have hsumS_le : ∑ u ∈ A, (st.lS u * Nat.ceil kS + st.dS u) ≤
        ∑ u ∈ A, (st'.lS u * Nat.ceil kS + st'.dS u) :=
      Finset.sum_le_sum fun u _ ↦ hIS_mono u
    have hsumT_le : ∑ v ∈ B, (st.lT v * Nat.ceil kT + st.dT v) ≤
        ∑ v ∈ B, (st'.lT v * Nat.ceil kT + st'.dT v) :=
      Finset.sum_le_sum fun v _ ↦ hIT_mono v
    by_cases hmem : u₀ ∈ A ∧ v₀ ∈ B
    · have hcard : ((insert (u₀, v₀) seen).filter fun e ↦ e.1 ∈ A ∧ e.2 ∈ B).card =
          (seen.filter fun e ↦ e.1 ∈ A ∧ e.2 ∈ B).card + 1 := by
        rw [Finset.filter_insert, ite_eq_left hmem,
          card_insert_of_notMem (fun h ↦ hnot (mem_filter.mp h).1)]
      rw [hcard]
      rcases le_total (st.lS u₀) (st.lT v₀) with hle | hle
      · have hincS : ∑ u ∈ A, (st.lS u * Nat.ceil kS + st.dS u) + 1 ≤
            ∑ u ∈ A, (st'.lS u * Nat.ceil kS + st'.dS u) := by
          rw [← Finset.add_sum_erase _ _ hmem.1, ← Finset.add_sum_erase _ _ hmem.1]
          have h1 : st.lS u₀ * Nat.ceil kS + st.dS u₀ + 1 =
              st'.lS u₀ * Nat.ceil kS + st'.dS u₀ := by
            rw [hIS_u₀]; dsimp only [dS_inc]; rw [ite_eq_left hle]; ring
          have h2 : ∑ u ∈ A.erase u₀, (st.lS u * Nat.ceil kS + st.dS u) ≤
              ∑ u ∈ A.erase u₀, (st'.lS u * Nat.ceil kS + st'.dS u) :=
            Finset.sum_le_sum fun u _ ↦ hIS_mono u
          omega
        have hbase := hinv.total_ge A B
        omega
      · have hincT : ∑ v ∈ B, (st.lT v * Nat.ceil kT + st.dT v) + 1 ≤
            ∑ v ∈ B, (st'.lT v * Nat.ceil kT + st'.dT v) := by
          rw [← Finset.add_sum_erase _ _ hmem.2, ← Finset.add_sum_erase _ _ hmem.2]
          have h1 : st.lT v₀ * Nat.ceil kT + st.dT v₀ + 1 =
              st'.lT v₀ * Nat.ceil kT + st'.dT v₀ := by
            rw [hIT_v₀]; dsimp only [dT_inc]; rw [ite_eq_left hle]; ring
          have h2 : ∑ v ∈ B.erase v₀, (st.lT v * Nat.ceil kT + st.dT v) ≤
              ∑ v ∈ B.erase v₀, (st'.lT v * Nat.ceil kT + st'.dT v) :=
            Finset.sum_le_sum fun v _ ↦ hIT_mono v
          omega
        have hbase := hinv.total_ge A B
        omega
    · have hcard : ((insert (u₀, v₀) seen).filter fun e ↦ e.1 ∈ A ∧ e.2 ∈ B).card =
          (seen.filter fun e ↦ e.1 ∈ A ∧ e.2 ∈ B).card := by
        rw [Finset.filter_insert, ite_eq_right hmem]
      rw [hcard]
      exact (hinv.total_ge A B).trans (Nat.add_le_add hsumS_le hsumT_le)
  · intro u
    by_cases hu : u = u₀
    · subst hu
      rw [hIS_u₀, Finset.filter_insert, ite_eq_left rfl,
        card_insert_of_notMem (fun h ↦ hnot (mem_filter.mp h).1)]
      have hbase := hinv.left_le u
      dsimp only [dS_inc]
      split_ifs <;> omega
    · rw [hIS_ne u hu, Finset.filter_insert, ite_eq_right (Ne.symm hu)]
      exact hinv.left_le u
  · intro v
    by_cases hv : v = v₀
    · subst hv
      rw [hIT_v₀, Finset.filter_insert, ite_eq_left rfl,
        card_insert_of_notMem (fun h ↦ hnot (mem_filter.mp h).1)]
      have hbase := hinv.right_le v
      dsimp only [dT_inc]
      split_ifs <;> omega
    · rw [hIT_ne v hv, Finset.filter_insert, ite_eq_right (Ne.symm hv)]
      exact hinv.right_le v

private theorem streamInv_foldl [DecidableEq V] {G : Digraph V} {kS kT : ℝ}
    (hkS : 0 < kS) (hkT : 0 < kT) :
    ∀ (s : List (V × V)) (seen : Finset (V × V)) (st : StreamLevelState V),
      StreamInv G kS kT seen st →
      s.Nodup →
      (∀ e ∈ s, e ∉ seen) →
      (∀ e ∈ s, G.Adj e.1 e.2) →
      StreamInv G kS kT (seen ∪ s.toFinset) (s.foldl (algStreamStep kS kT) st)
  | [], seen, st, hinv, _, _, _ => by
      simpa using hinv
  | e :: s, seen, st, hinv, hnd, hdisj, hadj => by
      rw [List.nodup_cons] at hnd
      have he_not : e ∉ seen := hdisj e (List.mem_cons_self ..)
      have he_adj : G.Adj e.1 e.2 := hadj e (List.mem_cons_self ..)
      have hstep := streamInv_step hkS hkT hinv he_not he_adj
      have hih := streamInv_foldl hkS hkT s (insert e seen) (algStreamStep kS kT st e) hstep hnd.2
        (fun x hx hmem ↦ by
          rcases mem_insert.mp hmem with rfl | hmem
          · exact hnd.1 hx
          · exact hdisj x (List.mem_cons_of_mem e hx) hmem)
        (fun x hx ↦ hadj x (List.mem_cons_of_mem e hx))
      have hunion : insert e seen ∪ s.toFinset = seen ∪ (e :: s).toFinset := by
        ext x
        simp only [mem_union, mem_insert, List.mem_toFinset, List.mem_cons]
        tauto
      rw [hunion] at hih
      exact hih

private theorem streamInv_exec [Fintype V] [DecidableEq V] {G : Digraph V} {s : List (V × V)}
    (hs : IsEdgeStream G s) (kS kT : ℝ) (hkS : 0 < kS) (hkT : 0 < kT) :
    StreamInv G kS kT (edgesBetween G Finset.univ Finset.univ) (algStreamExec kS kT s) := by
  have h := streamInv_foldl hkS hkT s ∅ StreamLevelState.init
    (streamInv_init G hkS hkT) hs.nodup (fun _ _ ↦ Finset.notMem_empty _)
    (fun e he ↦ (hs.mem_iff e).mp he)
  rw [Finset.empty_union, hs.toFinset_eq] at h
  exact h

/-- Current-level left degree counter is strictly below `kS`. -/
theorem algStreamExec_dS_lt [Finite V] [DecidableEq V] {G : Digraph V} {s : List (V × V)}
    (hs : IsEdgeStream G s) {kS kT : ℝ} (hkS : 0 < kS) (hkT : 0 < kT) (u : V) :
    ((algStreamExec kS kT s).dS u : ℝ) < kS := by
  let _ : Fintype V := Fintype.ofFinite V
  exact (streamInv_exec hs kS kT hkS hkT).dS_lt u

/-- Current-level right degree counter is strictly below `kT`. -/
theorem algStreamExec_dT_lt [Finite V] [DecidableEq V] {G : Digraph V} {s : List (V × V)}
    (hs : IsEdgeStream G s) {kS kT : ℝ} (hkS : 0 < kS) (hkT : 0 < kT) (v : V) :
    ((algStreamExec kS kT s).dT v : ℝ) < kT := by
  let _ : Fintype V := Fintype.ofFinite V
  exact (streamInv_exec hs kS kT hkS hkT).dT_lt v

/-- Total left increments `lS u * ⌈kS⌉ + dS u` are bounded by the out-degree of `u`. -/
theorem algStreamExec_left_total_le [Fintype V] [DecidableEq V] {G : Digraph V} {s : List (V × V)}
    (hs : IsEdgeStream G s) {kS kT : ℝ} (hkS : 0 < kS) (hkT : 0 < kT) (u : V) :
    (algStreamExec kS kT s).lS u * Nat.ceil kS + (algStreamExec kS kT s).dS u ≤
      ((edgesBetween G Finset.univ Finset.univ).filter fun e ↦ e.1 = u).card :=
  (streamInv_exec hs kS kT hkS hkT).left_le u

/-- Total right increments `lT v * ⌈kT⌉ + dT v` are bounded by the in-degree of `v`. -/
theorem algStreamExec_right_total_le [Fintype V] [DecidableEq V] {G : Digraph V} {s : List (V × V)}
    (hs : IsEdgeStream G s) {kS kT : ℝ} (hkS : 0 < kS) (hkT : 0 < kT) (v : V) :
    (algStreamExec kS kT s).lT v * Nat.ceil kT + (algStreamExec kS kT s).dT v ≤
      ((edgesBetween G Finset.univ Finset.univ).filter fun e ↦ e.2 = v).card :=
  (streamInv_exec hs kS kT hkS hkT).right_le v

/-- Every vertex `u ∈ S_i` (`i ≥ 1`) has at least `kS` out-neighbors in `T_{i-1}` in `G`. -/
theorem degLeft_streamLevelRight_ge [Fintype V] [DecidableEq V] {G : Digraph V} {s : List (V × V)}
    (hs : IsEdgeStream G s) {kS kT : ℝ} (hkS : 0 < kS) (hkT : 0 < kT)
    {i : ℕ} (hi : 1 ≤ i) {u : V} (hu : u ∈ streamLevelLeft (algStreamExec kS kT s) i) :
    kS ≤ (degLeft G (streamLevelRight (algStreamExec kS kT s) (i - 1)) u : ℝ) := by
  have hinv := streamInv_exec hs kS kT hkS hkT
  have hdeg := hinv.lS_deg u i hi (mem_streamLevelLeft.mp hu)
  refine hdeg.trans (Nat.cast_le.mpr ?_)
  classical
  rw [degLeft_eq_card_filter]
  have hinj : ∀ e ∈ (edgesBetween G Finset.univ Finset.univ).filter
      (fun e ↦ e.1 = u ∧ i - 1 ≤ (algStreamExec kS kT s).lT e.2),
      e.2 ∈ (streamLevelRight (algStreamExec kS kT s) (i - 1)).filter (fun v ↦ G.Adj u v) := by
    intro e he
    obtain ⟨heE, he1, he2⟩ := mem_filter.mp he
    have hadj := (mem_edgesBetween.mp heE).2.2
    rw [he1] at hadj
    exact mem_filter.mpr ⟨mem_streamLevelRight.mpr he2, hadj⟩
  refine Finset.card_le_card_of_injOn Prod.snd hinj ?_
  intro e₁ he₁ e₂ he₂ heq
  have h1 := (mem_filter.mp he₁).2.1
  have h2 := (mem_filter.mp he₂).2.1
  exact Prod.ext (h1.trans h2.symm) heq

/-- Every vertex `v ∈ T_i` (`i ≥ 1`) has at least `kT` in-neighbors in `S_{i-1}` in `G`. -/
theorem degRight_streamLevelLeft_ge [Fintype V] [DecidableEq V] {G : Digraph V} {s : List (V × V)}
    (hs : IsEdgeStream G s) {kS kT : ℝ} (hkS : 0 < kS) (hkT : 0 < kT)
    {i : ℕ} (hi : 1 ≤ i) {v : V} (hv : v ∈ streamLevelRight (algStreamExec kS kT s) i) :
    kT ≤ (degRight G (streamLevelLeft (algStreamExec kS kT s) (i - 1)) v : ℝ) := by
  have hinv := streamInv_exec hs kS kT hkS hkT
  have hdeg := hinv.lT_deg v i hi (mem_streamLevelRight.mp hv)
  refine hdeg.trans (Nat.cast_le.mpr ?_)
  classical
  rw [degRight_eq_card_filter]
  have hinj : ∀ e ∈ (edgesBetween G Finset.univ Finset.univ).filter
      (fun e ↦ e.2 = v ∧ i - 1 ≤ (algStreamExec kS kT s).lS e.1),
      e.1 ∈ (streamLevelLeft (algStreamExec kS kT s) (i - 1)).filter (fun u ↦ G.Adj u v) := by
    intro e he
    obtain ⟨heE, he1, he2⟩ := mem_filter.mp he
    have hadj := (mem_edgesBetween.mp heE).2.2
    rw [he1] at hadj
    exact mem_filter.mpr ⟨mem_streamLevelLeft.mpr he2, hadj⟩
  refine Finset.card_le_card_of_injOn Prod.fst hinj ?_
  intro e₁ he₁ e₂ he₂ heq
  have h1 := (mem_filter.mp he₁).2.1
  have h2 := (mem_filter.mp he₂).2.1
  exact Prod.ext heq (h1.trans h2.symm)

/-- On any duplicate-free list `s` of edges, `lS u + dS u` is bounded by the number of edges in `s`
leaving `u` when `1 ≤ kS`. -/
theorem algStreamExec_nodup_left_bound [DecidableEq V] {s : List (V × V)} (hnd : s.Nodup)
    {kS kT : ℝ} (hkS : 1 ≤ kS) (hkT : 0 < kT) (u : V) :
    (algStreamExec kS kT s).lS u + (algStreamExec kS kT s).dS u ≤
      (s.toFinset.filter fun e ↦ e.1 = u).card := by
  let G_top : Digraph V := ⟨fun _ _ ↦ True⟩
  have hinv := streamInv_foldl (G := G_top) (by linarith : 0 < kS) hkT s ∅ StreamLevelState.init
    (streamInv_init G_top (by linarith) hkT) hnd (fun _ _ ↦ Finset.notMem_empty _)
    (fun _ _ ↦ trivial)
  rw [Finset.empty_union] at hinv
  have hcS : 1 ≤ Nat.ceil kS := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have h1 : (algStreamExec kS kT s).lS u + (algStreamExec kS kT s).dS u ≤
      (algStreamExec kS kT s).lS u * Nat.ceil kS + (algStreamExec kS kT s).dS u :=
    Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hcS) _
  exact h1.trans (hinv.left_le u)

/-- On any duplicate-free list `s` of edges, `lT v + dT v` is bounded by the number of edges in `s`
entering `v` when `1 ≤ kT`. -/
theorem algStreamExec_nodup_right_bound [DecidableEq V] {s : List (V × V)} (hnd : s.Nodup)
    {kS kT : ℝ} (hkS : 0 < kS) (hkT : 1 ≤ kT) (v : V) :
    (algStreamExec kS kT s).lT v + (algStreamExec kS kT s).dT v ≤
      (s.toFinset.filter fun e ↦ e.2 = v).card := by
  let G_top : Digraph V := ⟨fun _ _ ↦ True⟩
  have hinv := streamInv_foldl (G := G_top) hkS (by linarith : 0 < kT) s ∅ StreamLevelState.init
    (streamInv_init G_top hkS (by linarith)) hnd (fun _ _ ↦ Finset.notMem_empty _)
    (fun _ _ ↦ trivial)
  rw [Finset.empty_union] at hinv
  have hcT : 1 ≤ Nat.ceil kT := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have h1 : (algStreamExec kS kT s).lT v + (algStreamExec kS kT s).dT v ≤
      (algStreamExec kS kT s).lT v * Nat.ceil kT + (algStreamExec kS kT s).dT v :=
    Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hcT) _
  exact h1.trans (hinv.right_le v)

/-- Total-increment upper bound on `lS u + dS u` for every `u` on a duplicate-free edge stream
when `1 ≤ kS` (used to show `Fin (|V| + 1)` counters never overflow). -/
theorem algStreamExec_left_bound [Fintype V] [DecidableEq V] {G : Digraph V} {s : List (V × V)}
    (hs : IsEdgeStream G s) {kS kT : ℝ} (hkS : 1 ≤ kS) (hkT : 0 < kT) (u : V) :
    (algStreamExec kS kT s).lS u + (algStreamExec kS kT s).dS u ≤ Fintype.card V := by
  have h1 := algStreamExec_nodup_left_bound hs.nodup hkS hkT u
  have h3 : (s.toFinset.filter fun e ↦ e.1 = u).card ≤ Fintype.card V := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) ?_
    intro e₁ he₁ e₂ he₂ heq
    exact Prod.ext ((mem_filter.mp he₁).2.trans (mem_filter.mp he₂).2.symm) heq
  exact h1.trans h3

/-- Total-increment upper bound on `lT v + dT v` for every `v` on a duplicate-free edge stream
when `1 ≤ kT`. -/
theorem algStreamExec_right_bound [Fintype V] [DecidableEq V] {G : Digraph V} {s : List (V × V)}
    (hs : IsEdgeStream G s) {kS kT : ℝ} (hkS : 0 < kS) (hkT : 1 ≤ kT) (v : V) :
    (algStreamExec kS kT s).lT v + (algStreamExec kS kT s).dT v ≤ Fintype.card V := by
  have h1 := algStreamExec_nodup_right_bound hs.nodup hkS hkT v
  have h3 : (s.toFinset.filter fun e ↦ e.2 = v).card ≤ Fintype.card V := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) ?_
    intro e₁ he₁ e₂ he₂ heq
    exact Prod.ext heq ((mem_filter.mp he₁).2.trans (mem_filter.mp he₂).2.symm)
  exact h1.trans h3

end Invariants

section Lemma51

variable {V : Type*}

/-- Pair-general form of repaired Lemma 5.1: applies to any nonempty reference pair `(Sstar, Tstar)`
(not only a global directed densest subgraph), used for both directed Theorem 5.2 and the
undirected specialization remark (`main.tex:912-913`). -/
theorem lemma_stream_nonempty_of_pair [Fintype V] [DecidableEq V] {G : Digraph V}
    {Sstar Tstar : Finset V} (hSstar : Sstar.Nonempty) (hTstar : Tstar.Nonempty)
    {s : List (V × V)} (hs : IsEdgeStream G s)
    {ε D z : ℝ} (hε : 0 < ε) (hD : 0 < D) (hz : 0 < z)
    {n : ℕ} (hn_log : 0 < Real.logb (1 + ε) (n : ℝ))
    (hD_le : D ≤ density G Sstar Tstar / (8 * (1 + ε) * Real.logb (1 + ε) (n : ℝ)))
    (hz_low : ratio Sstar Tstar / (1 + ε) ≤ z) (hz_high : z ≤ ratio Sstar Tstar)
    (hkS1 : 1 ≤ D / (2 * z)) (hkT1 : 1 ≤ D * z / 2)
    {i : ℕ} (hi_le : (i : ℝ) ≤ 2 * Real.logb (1 + ε) (n : ℝ)) :
    (streamLevelLeft (algStreamExec (D / (2 * z)) (D * z / 2) s) i).Nonempty ∧
    (streamLevelRight (algStreamExec (D / (2 * z)) (D * z / 2) s) i).Nonempty := by
  set kS := D / (2 * z)
  set kT := D * z / 2
  set L := Real.logb (1 + ε) (n : ℝ)
  set st := algStreamExec kS kT s
  have hSpos : (0 : ℝ) < Sstar.card := Nat.cast_pos.mpr hSstar.card_pos
  have hTpos : (0 : ℝ) < Tstar.card := Nat.cast_pos.mpr hTstar.card_pos
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · rw [streamLevelLeft_zero, streamLevelRight_zero]
    exact ⟨hSstar.mono (Finset.subset_univ _), hTstar.mono (Finset.subset_univ _)⟩
  have hinv := streamInv_exec hs kS kT (by linarith) (by linarith)
  have h1ε : 0 < 1 + ε := by linarith
  have hkS_pos : 0 < kS := by linarith
  have hkT_pos : 0 < kT := by linarith
  have hden_ge : 8 * (1 + ε) * L * D ≤ density G Sstar Tstar := by
    have hdenom : 0 < 8 * (1 + ε) * L := by positivity
    rwa [le_div_iff₀ hdenom, mul_comm] at hD_le
  have hsq_pos : 0 < Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hSpos hTpos)
  have hE_eq : ((edgesBetween G Sstar Tstar).card : ℝ) =
      density G Sstar Tstar * Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ)) := by
    rw [density_eq, div_mul_cancel₀ _ hsq_pos.ne']
  have h1εz : Real.sqrt ((Sstar.card : ℝ) / (Tstar.card : ℝ)) ≤ (1 + ε) * z := by
    rw [ratio_eq, div_le_iff₀ h1ε] at hz_low
    linarith
  have hmul_sq : Real.sqrt ((Sstar.card : ℝ) / (Tstar.card : ℝ)) *
      Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ)) = (Sstar.card : ℝ) := by
    have hcancel : (Sstar.card : ℝ) / (Tstar.card : ℝ) * ((Sstar.card : ℝ) * (Tstar.card : ℝ)) =
        (Sstar.card : ℝ) * (Sstar.card : ℝ) := by field_simp
    rw [← Real.sqrt_mul (by positivity), hcancel, Real.sqrt_mul_self hSpos.le]
  have hE_ge : 8 * (i : ℝ) * kS * (Sstar.card : ℝ) ≤ ((edgesBetween G Sstar Tstar).card : ℝ) := by
    have h16 : 16 * L * kS * (Sstar.card : ℝ) ≤ ((edgesBetween G Sstar Tstar).card : ℝ) := by
      have hstep1 : 16 * L * kS * (Sstar.card : ℝ) ≤
          16 * L * kS * ((1 + ε) * z * Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ))) := by
        have hfac : (Sstar.card : ℝ) ≤
            (1 + ε) * z * Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ)) := by
          calc (Sstar.card : ℝ)
              = Real.sqrt ((Sstar.card : ℝ) / (Tstar.card : ℝ)) *
                  Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ)) := hmul_sq.symm
            _ ≤ (1 + ε) * z * Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ)) :=
                mul_le_mul_of_nonneg_right h1εz hsq_pos.le
        exact mul_le_mul_of_nonneg_left hfac (by positivity)
      have hid : 16 * L * kS * ((1 + ε) * z * Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ))) =
          8 * (1 + ε) * L * D * Real.sqrt ((Sstar.card : ℝ) * (Tstar.card : ℝ)) := by
        dsimp only [kS]; field_simp; ring
      rw [hid] at hstep1
      rw [hE_eq]
      exact hstep1.trans (mul_le_mul_of_nonneg_right hden_ge hsq_pos.le)
    have hi_mul : 8 * (i : ℝ) * kS * (Sstar.card : ℝ) ≤ 16 * L * kS * (Sstar.card : ℝ) := by
      have h1 : 8 * (i : ℝ) ≤ 16 * L := by linarith
      have h2 : 0 ≤ kS * (Sstar.card : ℝ) := by positivity
      nlinarith
    exact hi_mul.trans h16
  have hkT_le_kS : kT * (Tstar.card : ℝ) ≤ kS * (Sstar.card : ℝ) := by
    rw [ratio_eq] at hz_high
    have hz2 : z ^ 2 ≤ (Sstar.card : ℝ) / (Tstar.card : ℝ) := by
      calc z ^ 2 ≤ (Real.sqrt ((Sstar.card : ℝ) / (Tstar.card : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hz.le hz_high 2
        _ = (Sstar.card : ℝ) / (Tstar.card : ℝ) := Real.sq_sqrt (by positivity)
    have hz2T : z ^ 2 * (Tstar.card : ℝ) ≤ (Sstar.card : ℝ) := (le_div_iff₀ hTpos).mp hz2
    have hid : kT * (Tstar.card : ℝ) = kS * (z ^ 2 * (Tstar.card : ℝ)) := by
      dsimp only [kS, kT]; field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_left hz2T hkS_pos.le
  have hfilt_eq : (edgesBetween G Finset.univ Finset.univ).filter
      (fun e ↦ e.1 ∈ Sstar ∧ e.2 ∈ Tstar) = edgesBetween G Sstar Tstar := by
    ext e
    simp only [mem_filter, mem_edgesBetween, mem_univ, true_and]
    tauto
  have htotal : ((edgesBetween G Sstar Tstar).card : ℝ) ≤
      (∑ u ∈ Sstar, ((st.lS u * Nat.ceil kS + st.dS u : ℕ) : ℝ)) +
      (∑ v ∈ Tstar, ((st.lT v * Nat.ceil kT + st.dT v : ℕ) : ℝ)) := by
    have hnat := hinv.total_ge Sstar Tstar
    rw [hfilt_eq] at hnat
    have hcast : ((edgesBetween G Sstar Tstar).card : ℝ) ≤
        (((∑ u ∈ Sstar, (st.lS u * Nat.ceil kS + st.dS u)) +
          ∑ v ∈ Tstar, (st.lT v * Nat.ceil kT + st.dT v) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa [Nat.cast_add, Nat.cast_sum] using hcast
  have hcS_lt : (Nat.ceil kS : ℝ) < 2 * kS := by
    have hlt := Nat.ceil_lt_add_one hkS_pos.le
    linarith
  have hcT_lt : (Nat.ceil kT : ℝ) < 2 * kT := by
    have hlt := Nat.ceil_lt_add_one hkT_pos.le
    linarith
  have htermS_lt : ∀ u (B : ℕ), st.lS u ≤ B →
      ((st.lS u * Nat.ceil kS + st.dS u : ℕ) : ℝ) < ((B : ℝ) + 1) * (2 * kS) := by
    intro u B hle
    push_cast
    have hd := hinv.dS_lt u
    have hlB : (st.lS u : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hle
    have hmul : (st.lS u : ℝ) * (Nat.ceil kS : ℝ) ≤ (B : ℝ) * (2 * kS) := by
      have h1 : (st.lS u : ℝ) * (Nat.ceil kS : ℝ) ≤ (B : ℝ) * (Nat.ceil kS : ℝ) :=
        mul_le_mul_of_nonneg_right hlB (Nat.cast_nonneg _)
      have h2 : (B : ℝ) * (Nat.ceil kS : ℝ) ≤ (B : ℝ) * (2 * kS) :=
        mul_le_mul_of_nonneg_left hcS_lt.le (Nat.cast_nonneg _)
      exact h1.trans h2
    linarith
  have htermT_lt : ∀ v (B : ℕ), st.lT v ≤ B →
      ((st.lT v * Nat.ceil kT + st.dT v : ℕ) : ℝ) < ((B : ℝ) + 1) * (2 * kT) := by
    intro v B hle
    push_cast
    have hd := hinv.dT_lt v
    have hlB : (st.lT v : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hle
    have hmul : (st.lT v : ℝ) * (Nat.ceil kT : ℝ) ≤ (B : ℝ) * (2 * kT) := by
      have h1 : (st.lT v : ℝ) * (Nat.ceil kT : ℝ) ≤ (B : ℝ) * (Nat.ceil kT : ℝ) :=
        mul_le_mul_of_nonneg_right hlB (Nat.cast_nonneg _)
      have h2 : (B : ℝ) * (Nat.ceil kT : ℝ) ≤ (B : ℝ) * (2 * kT) :=
        mul_le_mul_of_nonneg_left hcT_lt.le (Nat.cast_nonneg _)
      exact h1.trans h2
    linarith
  have hlS_gap : ∀ u, 1 ≤ st.lS u → ∃ v, st.lS u - 1 ≤ st.lT v := by
    intro u hu
    have hpos : 0 < ((edgesBetween G Finset.univ Finset.univ).filter
        fun e ↦ e.1 = u ∧ st.lS u - 1 ≤ st.lT e.2).card := by
      have hdeg := hinv.lS_deg u (st.lS u) hu le_rfl
      have hreal : (0 : ℝ) < (((edgesBetween G Finset.univ Finset.univ).filter
          fun e ↦ e.1 = u ∧ st.lS u - 1 ≤ st.lT e.2).card : ℝ) := by linarith
      exact Nat.cast_pos.mp hreal
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact ⟨e.2, (mem_filter.mp he).2.2⟩
  have hlT_gap : ∀ v, 1 ≤ st.lT v → ∃ u, st.lT v - 1 ≤ st.lS u := by
    intro v hv
    have hpos : 0 < ((edgesBetween G Finset.univ Finset.univ).filter
        fun e ↦ e.2 = v ∧ st.lT v - 1 ≤ st.lS e.1).card := by
      have hdeg := hinv.lT_deg v (st.lT v) hv le_rfl
      have hreal : (0 : ℝ) < (((edgesBetween G Finset.univ Finset.univ).filter
          fun e ↦ e.2 = v ∧ st.lT v - 1 ≤ st.lS e.1).card : ℝ) := by linarith
      exact Nat.cast_pos.mp hreal
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact ⟨e.1, (mem_filter.mp he).2.2⟩
  have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi_pos
  constructor
  · by_contra hempty
    have hlS_le : ∀ u, st.lS u ≤ i - 1 := by
      intro u
      have hnot : u ∉ streamLevelLeft st i := fun h ↦ hempty ⟨u, h⟩
      rw [mem_streamLevelLeft] at hnot
      omega
    have hlT_le : ∀ v, st.lT v ≤ i := by
      intro v
      rcases Nat.eq_zero_or_pos (st.lT v) with h0 | hv_pos
      · omega
      · obtain ⟨u, hu⟩ := hlT_gap v hv_pos
        have := hlS_le u
        omega
    have hsumS : ∑ u ∈ Sstar, ((st.lS u * Nat.ceil kS + st.dS u : ℕ) : ℝ) <
        (Sstar.card : ℝ) * (((i - 1 : ℕ) : ℝ) + 1) * (2 * kS) := by
      calc ∑ u ∈ Sstar, ((st.lS u * Nat.ceil kS + st.dS u : ℕ) : ℝ)
          < ∑ _u ∈ Sstar, ((((i - 1 : ℕ) : ℝ) + 1) * (2 * kS)) :=
            Finset.sum_lt_sum_of_nonempty hSstar fun u _ ↦
              htermS_lt u (i - 1) (hlS_le u)
        _ = (Sstar.card : ℝ) * (((i - 1 : ℕ) : ℝ) + 1) * (2 * kS) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsumT : ∑ v ∈ Tstar, ((st.lT v * Nat.ceil kT + st.dT v : ℕ) : ℝ) <
        (Tstar.card : ℝ) * ((i : ℝ) + 1) * (2 * kT) := by
      calc ∑ v ∈ Tstar, ((st.lT v * Nat.ceil kT + st.dT v : ℕ) : ℝ)
          < ∑ _v ∈ Tstar, (((i : ℝ) + 1) * (2 * kT)) :=
            Finset.sum_lt_sum_of_nonempty hTstar fun v _ ↦
              htermT_lt v i (hlT_le v)
        _ = (Tstar.card : ℝ) * ((i : ℝ) + 1) * (2 * kT) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hi_sub : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
      rw [Nat.cast_sub hi_pos, Nat.cast_one]; ring
    rw [hi_sub] at hsumS
    have hboundT : (Tstar.card : ℝ) * ((i : ℝ) + 1) * (2 * kT) ≤
        4 * (i : ℝ) * kS * (Sstar.card : ℝ) := by
      have hi2 : (i : ℝ) + 1 ≤ 2 * (i : ℝ) := by linarith
      calc (Tstar.card : ℝ) * ((i : ℝ) + 1) * (2 * kT)
          = 2 * ((i : ℝ) + 1) * (kT * (Tstar.card : ℝ)) := by ring
        _ ≤ 2 * (2 * (i : ℝ)) * (kS * (Sstar.card : ℝ)) := by
            exact mul_le_mul (by linarith) hkT_le_kS (by positivity) (by positivity)
        _ = 4 * (i : ℝ) * kS * (Sstar.card : ℝ) := by ring
    have hboundS : (Sstar.card : ℝ) * (i : ℝ) * (2 * kS) =
        2 * (i : ℝ) * kS * (Sstar.card : ℝ) := by ring
    linarith
  · by_contra hempty
    have hlT_le : ∀ v, st.lT v ≤ i - 1 := by
      intro v
      have hnot : v ∉ streamLevelRight st i := fun h ↦ hempty ⟨v, h⟩
      rw [mem_streamLevelRight] at hnot
      omega
    have hlS_le : ∀ u, st.lS u ≤ i := by
      intro u
      rcases Nat.eq_zero_or_pos (st.lS u) with h0 | hu_pos
      · omega
      · obtain ⟨v, hv⟩ := hlS_gap u hu_pos
        have := hlT_le v
        omega
    have hsumS : ∑ u ∈ Sstar, ((st.lS u * Nat.ceil kS + st.dS u : ℕ) : ℝ) <
        (Sstar.card : ℝ) * ((i : ℝ) + 1) * (2 * kS) := by
      calc ∑ u ∈ Sstar, ((st.lS u * Nat.ceil kS + st.dS u : ℕ) : ℝ)
          < ∑ _u ∈ Sstar, (((i : ℝ) + 1) * (2 * kS)) :=
            Finset.sum_lt_sum_of_nonempty hSstar fun u _ ↦
              htermS_lt u i (hlS_le u)
        _ = (Sstar.card : ℝ) * ((i : ℝ) + 1) * (2 * kS) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsumT : ∑ v ∈ Tstar, ((st.lT v * Nat.ceil kT + st.dT v : ℕ) : ℝ) <
        (Tstar.card : ℝ) * (((i - 1 : ℕ) : ℝ) + 1) * (2 * kT) := by
      calc ∑ v ∈ Tstar, ((st.lT v * Nat.ceil kT + st.dT v : ℕ) : ℝ)
          < ∑ _v ∈ Tstar, ((((i - 1 : ℕ) : ℝ) + 1) * (2 * kT)) :=
            Finset.sum_lt_sum_of_nonempty hTstar fun v _ ↦
              htermT_lt v (i - 1) (hlT_le v)
        _ = (Tstar.card : ℝ) * (((i - 1 : ℕ) : ℝ) + 1) * (2 * kT) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hi_sub : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by
      rw [Nat.cast_sub hi_pos, Nat.cast_one]; ring
    rw [hi_sub] at hsumT
    have hboundS : (Sstar.card : ℝ) * ((i : ℝ) + 1) * (2 * kS) ≤
        4 * (i : ℝ) * kS * (Sstar.card : ℝ) := by
      have hi2 : (i : ℝ) + 1 ≤ 2 * (i : ℝ) := by linarith
      nlinarith [mul_pos hkS_pos hSpos]
    have hboundT : (Tstar.card : ℝ) * (i : ℝ) * (2 * kT) ≤
        2 * (i : ℝ) * kS * (Sstar.card : ℝ) := by
      calc (Tstar.card : ℝ) * (i : ℝ) * (2 * kT)
          = 2 * (i : ℝ) * (kT * (Tstar.card : ℝ)) := by ring
        _ ≤ 2 * (i : ℝ) * (kS * (Sstar.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hkT_le_kS (by positivity)
        _ = 2 * (i : ℝ) * kS * (Sstar.card : ℝ) := by ring
    linarith

/-- **Lemma 5.1 (repaired)**: under the exact hypotheses of
Lemma 5.1 (`main.tex:854-857`) together with the integrality guard `1 ≤ D / (2 * z)` and
`1 ≤ D * z / 2` (shown necessary by `lemma_stream_nonempty_small_k_counterexample`), every level
set `(S_i, T_i)` for `0 ≤ i ≤ 2 log_{1+ε} n` is nonempty on every edge stream `s` of `G`. -/
theorem lemma_stream_nonempty [Fintype V] [DecidableEq V] {G : Digraph V}
    {Sstar Tstar : Finset V} (hstar : IsDensestSubgraph G Sstar Tstar)
    {s : List (V × V)} (hs : IsEdgeStream G s)
    {ε D z : ℝ} (hε : 0 < ε) (hD : 0 < D) (hz : 0 < z)
    {n : ℕ} (hn_log : 0 < Real.logb (1 + ε) (n : ℝ))
    (hD_le : D ≤ density G Sstar Tstar / (8 * (1 + ε) * Real.logb (1 + ε) (n : ℝ)))
    (hz_low : ratio Sstar Tstar / (1 + ε) ≤ z) (hz_high : z ≤ ratio Sstar Tstar)
    (hkS1 : 1 ≤ D / (2 * z)) (hkT1 : 1 ≤ D * z / 2)
    {i : ℕ} (hi_le : (i : ℝ) ≤ 2 * Real.logb (1 + ε) (n : ℝ)) :
    (streamLevelLeft (algStreamExec (D / (2 * z)) (D * z / 2) s) i).Nonempty ∧
    (streamLevelRight (algStreamExec (D / (2 * z)) (D * z / 2) s) i).Nonempty :=
  lemma_stream_nonempty_of_pair hstar.left_nonempty hstar.right_nonempty hs hε hD hz hn_log
    hD_le hz_low hz_high hkS1 hkT1 hi_le

end Lemma51

section PostProcessing

variable {V : Type*}

private theorem algStreamPostAux_density_ge [Fintype V] [DecidableEq V] {G : Digraph V}
    {s : List (V × V)} (hs : IsEdgeStream G s)
    {ε D z : ℝ} (hε : 0 < ε) (hD : 0 < D) (hz : 0 < z) :
    ∀ (k i : ℕ) (_hi : 1 ≤ i) {S T : Finset V},
      algStreamPostAux (algStreamExec (D / (2 * z)) (D * z / 2) s) ε z i k = some (S, T) →
      S.Nonempty ∧ T.Nonempty ∧ D / (2 * (1 + ε)) ≤ density G S T ∧
        (z = 1 → D / (4 * (1 + ε)) ≤ density G (S ∪ T) (S ∪ T))
  | 0, _, _, _, _, h => by simp [algStreamPostAux] at h
  | k + 1, i, hi, S, T, h => by
      set kS := D / (2 * z)
      set kT := D * z / 2
      set st := algStreamExec kS kT s
      have hkS : 0 < kS := by positivity
      have hkT : 0 < kT := by positivity
      have h1ε : 0 < 1 + ε := by linarith
      unfold algStreamPostAux at h
      dsimp only at h
      split_ifs at h with hS hT
      · rcases Option.some.inj h with hpair
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        rcases hS with ⟨hSp, hTp, hrat, hkeep⟩
        have hSpos : (0 : ℝ) < (streamLevelLeft st (i - 1)).card :=
          Nat.cast_pos.mpr hSp.card_pos
        have hTpos : (0 : ℝ) < (streamLevelRight st (i - 1)).card :=
          Nat.cast_pos.mpr hTp.card_pos
        have hsub : streamLevelLeft st i ⊆ streamLevelLeft st (i - 1) :=
          streamLevelLeft_anti st (Nat.sub_le i 1)
        have hE : ((edgesBetween G (streamLevelLeft st (i - 1))
            (streamLevelRight st (i - 1))).card : ℝ) ≥
            ((streamLevelLeft st i).card : ℝ) * kS := by
          rw [← sum_degLeft_eq_card_edgesBetween]
          push_cast
          calc ((streamLevelLeft st i).card : ℝ) * kS
              = ∑ _u ∈ streamLevelLeft st i, kS := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ u ∈ streamLevelLeft st i,
                  (degLeft G (streamLevelRight st (i - 1)) u : ℝ) :=
                Finset.sum_le_sum fun u hu ↦ degLeft_streamLevelRight_ge hs hkS hkT hi hu
            _ ≤ ∑ u ∈ streamLevelLeft st (i - 1),
                  (degLeft G (streamLevelRight st (i - 1)) u : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
        refine ⟨hSp, hTp, ?_, ?_⟩
        · have hsq : Real.sqrt (((streamLevelLeft st (i - 1)).card : ℝ) *
              ((streamLevelRight st (i - 1)).card : ℝ)) ≤
              ((streamLevelLeft st (i - 1)).card : ℝ) / z := by
            have hz_sq : ((streamLevelLeft st (i - 1)).card : ℝ) *
                ((streamLevelRight st (i - 1)).card : ℝ) ≤
                (((streamLevelLeft st (i - 1)).card : ℝ) / z) ^ 2 := by
              rw [div_pow, le_div_iff₀ (pow_pos hz 2)]
              nlinarith
            calc Real.sqrt (((streamLevelLeft st (i - 1)).card : ℝ) *
                    ((streamLevelRight st (i - 1)).card : ℝ))
                ≤ Real.sqrt ((((streamLevelLeft st (i - 1)).card : ℝ) / z) ^ 2) :=
                  Real.sqrt_le_sqrt hz_sq
              _ = ((streamLevelLeft st (i - 1)).card : ℝ) / z :=
                  Real.sqrt_sq (by positivity)
          have hsq_pos : 0 < Real.sqrt (((streamLevelLeft st (i - 1)).card : ℝ) *
              ((streamLevelRight st (i - 1)).card : ℝ)) :=
            Real.sqrt_pos.mpr (mul_pos hSpos hTpos)
          rw [density_eq, le_div_iff₀ hsq_pos]
          have hmul : D / (2 * (1 + ε)) * (((streamLevelLeft st (i - 1)).card : ℝ) / z) =
              ((streamLevelLeft st (i - 1)).card : ℝ) / (1 + ε) * kS := by
            dsimp only [kS]; field_simp
          calc D / (2 * (1 + ε)) * Real.sqrt (((streamLevelLeft st (i - 1)).card : ℝ) *
                  ((streamLevelRight st (i - 1)).card : ℝ))
              ≤ D / (2 * (1 + ε)) * (((streamLevelLeft st (i - 1)).card : ℝ) / z) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = ((streamLevelLeft st (i - 1)).card : ℝ) / (1 + ε) * kS := hmul
            _ ≤ ((streamLevelLeft st i).card : ℝ) * kS :=
                mul_le_mul_of_nonneg_right hkeep hkS.le
            _ ≤ ((edgesBetween G (streamLevelLeft st (i - 1))
                  (streamLevelRight st (i - 1))).card : ℝ) := hE
        · intro hz1
          set U := streamLevelLeft st (i - 1) ∪ streamLevelRight st (i - 1)
          have hU_ne : U.Nonempty := hSp.mono Finset.subset_union_left
          have hU_pos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU_ne.card_pos
          have hU_le : (U.card : ℝ) ≤ 2 * ((streamLevelLeft st (i - 1)).card : ℝ) := by
            have h1 : (U.card : ℝ) ≤ ((streamLevelLeft st (i - 1)).card : ℝ) +
                ((streamLevelRight st (i - 1)).card : ℝ) := by
              exact_mod_cast Finset.card_union_le _ _
            rw [hz1, one_pow, one_mul] at hrat; linarith
          have hEU : ((edgesBetween G (streamLevelLeft st (i - 1))
              (streamLevelRight st (i - 1))).card : ℝ) ≤ ((edgesBetween G U U).card : ℝ) :=
            Nat.cast_le.mpr (card_le_card (edgesBetween_mono Finset.subset_union_left
              Finset.subset_union_right))
          rw [density_eq, Real.sqrt_mul_self (Nat.cast_nonneg _), le_div_iff₀ hU_pos]
          have hmul : D / (4 * (1 + ε)) * (2 * ((streamLevelLeft st (i - 1)).card : ℝ)) =
              ((streamLevelLeft st (i - 1)).card : ℝ) / (1 + ε) * kS := by
            dsimp only [kS]; rw [hz1]; field_simp; ring
          calc D / (4 * (1 + ε)) * (U.card : ℝ)
              ≤ D / (4 * (1 + ε)) * (2 * ((streamLevelLeft st (i - 1)).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hU_le (by positivity)
            _ = ((streamLevelLeft st (i - 1)).card : ℝ) / (1 + ε) * kS := hmul
            _ ≤ ((streamLevelLeft st i).card : ℝ) * kS :=
                mul_le_mul_of_nonneg_right hkeep hkS.le
            _ ≤ ((edgesBetween G U U).card : ℝ) := hE.trans hEU
      · rcases Option.some.inj h with hpair
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        rcases hT with ⟨hSp, hTp, hrat, hkeep⟩
        have hSpos : (0 : ℝ) < (streamLevelLeft st (i - 1)).card :=
          Nat.cast_pos.mpr hSp.card_pos
        have hTpos : (0 : ℝ) < (streamLevelRight st (i - 1)).card :=
          Nat.cast_pos.mpr hTp.card_pos
        have hsub : streamLevelRight st i ⊆ streamLevelRight st (i - 1) :=
          streamLevelRight_anti st (Nat.sub_le i 1)
        have hE : ((edgesBetween G (streamLevelLeft st (i - 1))
            (streamLevelRight st (i - 1))).card : ℝ) ≥
            ((streamLevelRight st i).card : ℝ) * kT := by
          rw [← sum_degRight_eq_card_edgesBetween]
          push_cast
          calc ((streamLevelRight st i).card : ℝ) * kT
              = ∑ _v ∈ streamLevelRight st i, kT := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ v ∈ streamLevelRight st i,
                  (degRight G (streamLevelLeft st (i - 1)) v : ℝ) :=
                Finset.sum_le_sum fun v hv ↦ degRight_streamLevelLeft_ge hs hkS hkT hi hv
            _ ≤ ∑ v ∈ streamLevelRight st (i - 1),
                  (degRight G (streamLevelLeft st (i - 1)) v : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
        refine ⟨hSp, hTp, ?_, ?_⟩
        · have hsq : Real.sqrt (((streamLevelLeft st (i - 1)).card : ℝ) *
              ((streamLevelRight st (i - 1)).card : ℝ)) ≤
              z * ((streamLevelRight st (i - 1)).card : ℝ) := by
            have hz_sq : ((streamLevelLeft st (i - 1)).card : ℝ) *
                ((streamLevelRight st (i - 1)).card : ℝ) ≤
                (z * ((streamLevelRight st (i - 1)).card : ℝ)) ^ 2 := by
              nlinarith
            calc Real.sqrt (((streamLevelLeft st (i - 1)).card : ℝ) *
                    ((streamLevelRight st (i - 1)).card : ℝ))
                ≤ Real.sqrt ((z * ((streamLevelRight st (i - 1)).card : ℝ)) ^ 2) :=
                  Real.sqrt_le_sqrt hz_sq
              _ = z * ((streamLevelRight st (i - 1)).card : ℝ) :=
                  Real.sqrt_sq (by positivity)
          have hsq_pos : 0 < Real.sqrt (((streamLevelLeft st (i - 1)).card : ℝ) *
              ((streamLevelRight st (i - 1)).card : ℝ)) :=
            Real.sqrt_pos.mpr (mul_pos hSpos hTpos)
          rw [density_eq, le_div_iff₀ hsq_pos]
          have hmul : D / (2 * (1 + ε)) * (z * ((streamLevelRight st (i - 1)).card : ℝ)) =
              ((streamLevelRight st (i - 1)).card : ℝ) / (1 + ε) * kT := by
            dsimp only [kT]; field_simp
          calc D / (2 * (1 + ε)) * Real.sqrt (((streamLevelLeft st (i - 1)).card : ℝ) *
                  ((streamLevelRight st (i - 1)).card : ℝ))
              ≤ D / (2 * (1 + ε)) * (z * ((streamLevelRight st (i - 1)).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = ((streamLevelRight st (i - 1)).card : ℝ) / (1 + ε) * kT := hmul
            _ ≤ ((streamLevelRight st i).card : ℝ) * kT :=
                mul_le_mul_of_nonneg_right hkeep hkT.le
            _ ≤ ((edgesBetween G (streamLevelLeft st (i - 1))
                  (streamLevelRight st (i - 1))).card : ℝ) := hE
        · intro hz1
          set U := streamLevelLeft st (i - 1) ∪ streamLevelRight st (i - 1)
          have hU_ne : U.Nonempty := hTp.mono Finset.subset_union_right
          have hU_pos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU_ne.card_pos
          have hU_le : (U.card : ℝ) ≤ 2 * ((streamLevelRight st (i - 1)).card : ℝ) := by
            have h1 : (U.card : ℝ) ≤ ((streamLevelLeft st (i - 1)).card : ℝ) +
                ((streamLevelRight st (i - 1)).card : ℝ) := by
              exact_mod_cast Finset.card_union_le _ _
            rw [hz1, one_pow, one_mul] at hrat; linarith
          have hEU : ((edgesBetween G (streamLevelLeft st (i - 1))
              (streamLevelRight st (i - 1))).card : ℝ) ≤ ((edgesBetween G U U).card : ℝ) :=
            Nat.cast_le.mpr (card_le_card (edgesBetween_mono Finset.subset_union_left
              Finset.subset_union_right))
          rw [density_eq, Real.sqrt_mul_self (Nat.cast_nonneg _), le_div_iff₀ hU_pos]
          have hmul : D / (4 * (1 + ε)) * (2 * ((streamLevelRight st (i - 1)).card : ℝ)) =
              ((streamLevelRight st (i - 1)).card : ℝ) / (1 + ε) * kT := by
            dsimp only [kT]; rw [hz1]; field_simp; ring
          calc D / (4 * (1 + ε)) * (U.card : ℝ)
              ≤ D / (4 * (1 + ε)) * (2 * ((streamLevelRight st (i - 1)).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hU_le (by positivity)
            _ = ((streamLevelRight st (i - 1)).card : ℝ) / (1 + ε) * kT := hmul
            _ ≤ ((streamLevelRight st i).card : ℝ) * kT :=
                mul_le_mul_of_nonneg_right hkeep hkT.le
            _ ≤ ((edgesBetween G U U).card : ℝ) := hE.trans hEU
      · exact algStreamPostAux_density_ge hs hε hD hz k (i + 1) (by omega) h

/-- Every pair `(S, T)` returned by the repaired post-processing `algStreamPost` is nonempty on
both sides and has density at least `D / (2 * (1 + ε))`. -/
theorem algStreamPost_density_ge [Fintype V] [DecidableEq V] {G : Digraph V}
    {s : List (V × V)} (hs : IsEdgeStream G s)
    {M : ℕ} {ε D z : ℝ} (hε : 0 < ε) (hD : 0 < D) (hz : 0 < z)
    {S T : Finset V}
    (h : algStreamPost (algStreamExec (D / (2 * z)) (D * z / 2) s) M ε z = some (S, T)) :
    S.Nonempty ∧ T.Nonempty ∧ D / (2 * (1 + ε)) ≤ density G S T :=
  let ⟨h1, h2, h3, _⟩ := algStreamPostAux_density_ge hs hε hD hz M 1 le_rfl h
  ⟨h1, h2, h3⟩

/-- For `z = 1`, the union `S ∪ T` of any pair returned by `algStreamPost` has symmetric density
`density G (S ∪ T) (S ∪ T) ≥ D / (4 * (1 + ε))`. -/
theorem algStreamPost_union_density_ge [Fintype V] [DecidableEq V] {G : Digraph V}
    {s : List (V × V)} (hs : IsEdgeStream G s)
    {M : ℕ} {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D)
    {S T : Finset V}
    (h : algStreamPost (algStreamExec (D / (2 * 1)) (D * 1 / 2) s) M ε 1 = some (S, T)) :
    (S ∪ T).Nonempty ∧ D / (4 * (1 + ε)) ≤ density G (S ∪ T) (S ∪ T) :=
  let ⟨h1, _, _, h4⟩ := algStreamPostAux_density_ge hs hε hD one_pos M 1 le_rfl h
  ⟨h1.mono Finset.subset_union_left, h4 rfl⟩

private theorem algStreamPostAux_none_prod_lt [Fintype V] (st : StreamLevelState V)
    {ε z : ℝ} (hε : 0 < ε) :
    ∀ (k i : ℕ) (_hi : 1 ≤ i) (_hk : 1 ≤ k),
      (streamLevelLeft st (i + k - 1)).Nonempty →
      (streamLevelRight st (i + k - 1)).Nonempty →
      algStreamPostAux st ε z i k = none →
      ((streamLevelLeft st (i + k - 1)).card : ℝ) *
        ((streamLevelRight st (i + k - 1)).card : ℝ) <
      ((streamLevelLeft st (i - 1)).card : ℝ) *
        ((streamLevelRight st (i - 1)).card : ℝ) / (1 + ε) ^ k
  | 0, _, _, hk, _, _, _ => by omega
  | k + 1, i, hi, _, hSk, hTk, hnone => by
      have h1ε : 0 < 1 + ε := by linarith
      have hSi : (streamLevelLeft st i).Nonempty :=
        hSk.mono (streamLevelLeft_anti st (by omega))
      have hTi : (streamLevelRight st i).Nonempty :=
        hTk.mono (streamLevelRight_anti st (by omega))
      have hSp : (streamLevelLeft st (i - 1)).Nonempty :=
        hSi.mono (streamLevelLeft_anti st (by omega))
      have hTp : (streamLevelRight st (i - 1)).Nonempty :=
        hTi.mono (streamLevelRight_anti st (by omega))
      unfold algStreamPostAux at hnone
      dsimp only at hnone
      split_ifs at hnone with hS hT
      have hstep : ((streamLevelLeft st i).card : ℝ) * ((streamLevelRight st i).card : ℝ) <
          ((streamLevelLeft st (i - 1)).card : ℝ) *
            ((streamLevelRight st (i - 1)).card : ℝ) / (1 + ε) := by
          have hSle : ((streamLevelLeft st i).card : ℝ) ≤
              ((streamLevelLeft st (i - 1)).card : ℝ) :=
            Nat.cast_le.mpr (card_le_card (streamLevelLeft_anti st (by omega)))
          have hTle : ((streamLevelRight st i).card : ℝ) ≤
              ((streamLevelRight st (i - 1)).card : ℝ) :=
            Nat.cast_le.mpr (card_le_card (streamLevelRight_anti st (by omega)))
          have hSipos : (0 : ℝ) < (streamLevelLeft st i).card := Nat.cast_pos.mpr hSi.card_pos
          have hTipos : (0 : ℝ) < (streamLevelRight st i).card := Nat.cast_pos.mpr hTi.card_pos
          rcases le_or_gt (z ^ 2 * ((streamLevelRight st (i - 1)).card : ℝ))
              ((streamLevelLeft st (i - 1)).card : ℝ) with hge | hlt
          · have hltS : ((streamLevelLeft st i).card : ℝ) <
                ((streamLevelLeft st (i - 1)).card : ℝ) / (1 + ε) := by
              by_contra hnot
              exact hS ⟨hSp, hTp, hge, not_lt.mp hnot⟩
            calc ((streamLevelLeft st i).card : ℝ) * ((streamLevelRight st i).card : ℝ)
                < (((streamLevelLeft st (i - 1)).card : ℝ) / (1 + ε)) *
                    ((streamLevelRight st i).card : ℝ) :=
                  mul_lt_mul_of_pos_right hltS hTipos
              _ ≤ (((streamLevelLeft st (i - 1)).card : ℝ) / (1 + ε)) *
                    ((streamLevelRight st (i - 1)).card : ℝ) :=
                  mul_le_mul_of_nonneg_left hTle (by positivity)
              _ = ((streamLevelLeft st (i - 1)).card : ℝ) *
                    ((streamLevelRight st (i - 1)).card : ℝ) / (1 + ε) := by ring
          · have hltT : ((streamLevelRight st i).card : ℝ) <
                ((streamLevelRight st (i - 1)).card : ℝ) / (1 + ε) := by
              by_contra hnot
              exact hT ⟨hSp, hTp, hlt.le, not_lt.mp hnot⟩
            calc ((streamLevelLeft st i).card : ℝ) * ((streamLevelRight st i).card : ℝ)
                < ((streamLevelLeft st i).card : ℝ) *
                    (((streamLevelRight st (i - 1)).card : ℝ) / (1 + ε)) :=
                  mul_lt_mul_of_pos_left hltT hSipos
              _ ≤ ((streamLevelLeft st (i - 1)).card : ℝ) *
                    (((streamLevelRight st (i - 1)).card : ℝ) / (1 + ε)) :=
                  mul_le_mul_of_nonneg_right hSle (by positivity)
              _ = ((streamLevelLeft st (i - 1)).card : ℝ) *
                    ((streamLevelRight st (i - 1)).card : ℝ) / (1 + ε) := by ring
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simpa [pow_one] using hstep
      · have hidx : i + 1 + k - 1 = i + (k + 1) - 1 := by omega
        have hsub : i + 1 - 1 = i := by omega
        have hih := algStreamPostAux_none_prod_lt st hε k (i + 1) (by omega) hk_pos
          (hidx ▸ hSk) (hidx ▸ hTk) hnone
        rw [hidx, hsub] at hih
        calc ((streamLevelLeft st (i + (k + 1) - 1)).card : ℝ) *
                ((streamLevelRight st (i + (k + 1) - 1)).card : ℝ)
            < ((streamLevelLeft st i).card : ℝ) *
                ((streamLevelRight st i).card : ℝ) / (1 + ε) ^ k := hih
          _ < (((streamLevelLeft st (i - 1)).card : ℝ) *
                ((streamLevelRight st (i - 1)).card : ℝ) / (1 + ε)) / (1 + ε) ^ k :=
              div_lt_div_of_pos_right hstep (pow_pos h1ε k)
          _ = ((streamLevelLeft st (i - 1)).card : ℝ) *
                ((streamLevelRight st (i - 1)).card : ℝ) / (1 + ε) ^ (k + 1) := by
              rw [div_div, ← pow_succ']

/-- If `S_M` and `T_M` are nonempty for `M ≥ 1` with `|V|^2 ≤ (1 + ε)^M`, then `algStreamPost`
returns `some (S, T)`. -/
theorem algStreamPost_exists_of_nonempty [Fintype V] (st : StreamLevelState V)
    {M : ℕ} {ε z : ℝ} (hε : 0 < ε) (hM : 1 ≤ M)
    (hpow : (Fintype.card V : ℝ) ^ 2 ≤ (1 + ε) ^ M)
    (hSM : (streamLevelLeft st M).Nonempty)
    (hTM : (streamLevelRight st M).Nonempty) :
    ∃ S T, algStreamPost st M ε z = some (S, T) := by
  rcases hopt : algStreamPost st M ε z with _ | ⟨S, T⟩
  · exfalso
    have hlt := algStreamPostAux_none_prod_lt st hε M 1 le_rfl hM
      (by simpa using hSM) (by simpa using hTM) hopt
    simp only [Nat.add_sub_cancel_left, Nat.sub_self, streamLevelLeft_zero, streamLevelRight_zero,
      Finset.card_univ] at hlt
    have h1 : (1 : ℝ) ≤ ((streamLevelLeft st M).card : ℝ) * ((streamLevelRight st M).card : ℝ) := by
      have h1S : (1 : ℝ) ≤ (streamLevelLeft st M).card := Nat.one_le_cast.mpr hSM.card_pos
      have h1T : (1 : ℝ) ≤ (streamLevelRight st M).card := Nat.one_le_cast.mpr hTM.card_pos
      nlinarith
    have h1ε : 0 < (1 + ε) ^ M := pow_pos (by linarith) M
    have hle1 : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) / (1 + ε) ^ M ≤ 1 := by
      rw [← sq, div_le_one h1ε]
      exact hpow
    linarith
  · exact ⟨S, T, rfl⟩

/-- For `0 < ε ≤ 1` and `|V| ≥ 1`, `M = ⌊2 log_{1+ε} (2 |V|)⌋` satisfies `1 ≤ M` and
`|V|^2 ≤ (1 + ε)^M`. -/
theorem card_sq_le_pow_streamMaxLevel {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ streamMaxLevel (2 * m) ε ∧ (m : ℝ) ^ 2 ≤ (1 + ε) ^ streamMaxLevel (2 * m) ε := by
  have h1ε : 1 < 1 + ε := by linarith
  have h1ε_le2 : 1 + ε ≤ 2 := by linarith
  have hlog2 : (1 : ℝ) ≤ Real.logb (1 + ε) 2 := by
    rw [Real.le_logb_iff_rpow_le h1ε (by norm_num), Real.rpow_one]
    exact h1ε_le2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have hlog_add : Real.logb (1 + ε) ((2 * m : ℕ) : ℝ) =
      Real.logb (1 + ε) 2 + Real.logb (1 + ε) (m : ℝ) := by
    rw [h2m_cast, Real.logb_mul (by norm_num) hm_pos.ne']
  have hlogm_nn : 0 ≤ Real.logb (1 + ε) (m : ℝ) :=
    Real.logb_nonneg h1ε (Nat.one_le_cast.mpr hm)
  have h2log_ge2 : 2 ≤ 2 * Real.logb (1 + ε) ((2 * m : ℕ) : ℝ) := by
    rw [hlog_add]; linarith
  have hM_ge2 : 2 ≤ streamMaxLevel (2 * m) ε := by
    rw [streamMaxLevel_eq]
    exact Nat.le_floor h2log_ge2
  have hM_gt : 2 * Real.logb (1 + ε) (m : ℝ) ≤ (streamMaxLevel (2 * m) ε : ℝ) := by
    rw [streamMaxLevel_eq]
    have hlt := Nat.lt_floor_add_one (2 * Real.logb (1 + ε) ((2 * m : ℕ) : ℝ))
    rw [hlog_add] at hlt ⊢
    linarith
  refine ⟨by omega, ?_⟩
  have hrpow : (m : ℝ) ^ 2 = (1 + ε) ^ (2 * Real.logb (1 + ε) (m : ℝ)) := by
    rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) h1ε.ne' hm_pos,
      Real.rpow_two]
  rw [hrpow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h1ε.le hM_gt

end PostProcessing

end Papers.arxiv_2509_21729
