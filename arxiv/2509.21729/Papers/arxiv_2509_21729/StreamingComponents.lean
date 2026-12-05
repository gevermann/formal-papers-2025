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

public import Papers.arxiv_2509_21729.StreamingBase
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Section 5 Components: Bounded Algorithm 3 State and Deterministic Star Tracker

This module provides the two finite-state building blocks used in `Streaming.lean`:

* `Papers.arxiv_2509_21729.BoundedLevelState`: `Fin (|V| + 1)`-bounded state matching
  `algStreamExec` exactly on every duplicate-free edge stream when `k_S, k_T ≥ 1`.
* `Papers.arxiv_2509_21729.StarTrackerState`: deterministic single-pass `O(|V| log^2 |V|)`-bit
  degree-threshold and star-edge tracker covering regimes where `k_S < 1` or `k_T < 1`.

## Main results

* `Papers.arxiv_2509_21729.boundedAlgStreamStep_foldl_eq`: exact equivalence between bounded
  `Fin (|V| + 1)` counters and unbounded `algStreamExec` on duplicate-free streams.
* `Papers.arxiv_2509_21729.starHighDegSet_density_ge`,
  `Papers.arxiv_2509_21729.starSavedNeighbors_density_ge`,
  `Papers.arxiv_2509_21729.starTracker_exists_good`: soundness and `√Δ / 2` density guarantee.
-/

public section

namespace Papers.arxiv_2509_21729

open Finset

section Helpers

/-- Saturating increment on `Fin (n + 1)`. -/
def satInc {n : ℕ} (x : Fin (n + 1)) : Fin (n + 1) :=
  if h : x.val < n then ⟨x.val + 1, by omega⟩ else x

private theorem satInc_val_of_lt {n : ℕ} {x : Fin (n + 1)} (h : x.val < n) :
    (satInc x).val = x.val + 1 := by
  simp [satInc, h]

/-- Number of powers-of-two grid levels `⌊log_2 N⌋ + 1`. -/
def streamGridSize (N : ℕ) : ℕ :=
  Nat.log 2 N + 1

/-- Formula for `streamGridSize`. -/
theorem streamGridSize_eq (N : ℕ) : streamGridSize N = Nat.log 2 N + 1 := by
  rfl

end Helpers

section BoundedAlg3

variable {V : Type*}

/-- `Fin (|V| + 1)`-bounded state for one `(D, z)` instance of Algorithm 3. -/
@[ext]
structure BoundedLevelState (V : Type*) [Fintype V] where
  /-- Left level counters in `{0, ..., |V|}`. -/
  lS : V → Fin (Fintype.card V + 1)
  /-- Right level counters in `{0, ..., |V|}`. -/
  lT : V → Fin (Fintype.card V + 1)
  /-- Left current-level degree counters in `{0, ..., |V|}`. -/
  dS : V → Fin (Fintype.card V + 1)
  /-- Right current-level degree counters in `{0, ..., |V|}`. -/
  dT : V → Fin (Fintype.card V + 1)

/-- Initial all-zero bounded Algorithm 3 state. -/
def BoundedLevelState.init [Fintype V] : BoundedLevelState V where
  lS := fun _ ↦ 0
  lT := fun _ ↦ 0
  dS := fun _ ↦ 0
  dT := fun _ ↦ 0

/-- Embed a bounded level state into `StreamLevelState`. -/
def BoundedLevelState.toLevelState [Fintype V] (st : BoundedLevelState V) :
    StreamLevelState V where
  lS := fun u ↦ (st.lS u).val
  lT := fun v ↦ (st.lT v).val
  dS := fun u ↦ (st.dS u).val
  dT := fun v ↦ (st.dT v).val

/-- Single-edge update of `BoundedLevelState` matching Algorithm 3 (`main.tex:800-814`). -/
noncomputable def boundedAlgStreamStep [Fintype V] [DecidableEq V] (kS kT : ℝ)
    (st : BoundedLevelState V) (e : V × V) : BoundedLevelState V :=
  let u := e.1
  let v := e.2
  let dS_inc := if (st.lS u).val ≤ (st.lT v).val then satInc (st.dS u) else st.dS u
  let dT_inc := if (st.lT v).val ≤ (st.lS u).val then satInc (st.dT v) else st.dT v
  let advS := (kS ≤ (dS_inc.val : ℝ))
  let advT := (kT ≤ (dT_inc.val : ℝ))
  let _ : Decidable advS := Classical.dec _
  let _ : Decidable advT := Classical.dec _
  { lS := Function.update st.lS u (if advS then satInc (st.lS u) else st.lS u)
    lT := Function.update st.lT v (if advT then satInc (st.lT v) else st.lT v)
    dS := Function.update st.dS u (if advS then 0 else dS_inc)
    dT := Function.update st.dT v (if advT then 0 else dT_inc) }

/-- Equivalence between `BoundedLevelState V` and a 4-tuple of functions into `Fin (|V| + 1)`. -/
def boundedLevelEquiv [Fintype V] :
    BoundedLevelState V ≃
      (V → Fin (Fintype.card V + 1)) × (V → Fin (Fintype.card V + 1)) ×
      (V → Fin (Fintype.card V + 1)) × (V → Fin (Fintype.card V + 1)) where
  toFun st := (st.lS, st.lT, st.dS, st.dT)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` structure on `BoundedLevelState V`. -/
noncomputable instance instFintypeBoundedLevelState [Fintype V] [DecidableEq V] :
    Fintype (BoundedLevelState V) :=
  Fintype.ofEquiv _ boundedLevelEquiv.symm

/-- Exact cardinality of `BoundedLevelState V`: `(|V| + 1)^(4 |V|)`. -/
theorem card_boundedLevelState [Fintype V] [DecidableEq V] :
    Fintype.card (BoundedLevelState V) = (Fintype.card V + 1) ^ (4 * Fintype.card V) := by
  rw [Fintype.card_congr boundedLevelEquiv]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h4 : 4 * Fintype.card V =
      Fintype.card V + (Fintype.card V + (Fintype.card V + Fintype.card V)) := by omega
  rw [h4, pow_add, pow_add, pow_add]

/-- On every duplicate-free list `s` of edges, the bounded `Fin (|V| + 1)` state matches the
unbounded `algStreamExec` exactly whenever `1 ≤ kS` and `1 ≤ kT`. -/
theorem boundedAlgStreamStep_foldl_eq [Fintype V] [DecidableEq V]
    {kS kT : ℝ} (hkS : 1 ≤ kS) (hkT : 1 ≤ kT) :
    ∀ s : List (V × V), s.Nodup →
      (s.foldl (boundedAlgStreamStep kS kT) BoundedLevelState.init).toLevelState =
        algStreamExec kS kT s := by
  intro s
  refine List.reverseRecOn s (fun _ ↦ by
    ext x <;> simp [BoundedLevelState.toLevelState, BoundedLevelState.init,
      algStreamExec_eq_foldl]) fun l e ih hnd ↦ ?_
  have hnd_l : l.Nodup := (List.nodup_append.mp hnd).1
  have he_not : e ∉ l := fun he ↦
    (List.nodup_append.mp hnd).2.2 e he e (List.mem_singleton_self e) rfl
  have hih := ih hnd_l
  rw [algStreamExec_eq_foldl, List.foldl_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil, List.foldl_cons, List.foldl_nil, ← algStreamExec_eq_foldl]
  set b := l.foldl (boundedAlgStreamStep kS kT) BoundedLevelState.init
  set st := algStreamExec kS kT l
  have hbst : b.toLevelState = st := hih
  have hL_lt : st.lS e.1 + st.dS e.1 < Fintype.card V := by
    have hbd : st.lS e.1 + st.dS e.1 ≤ (l.toFinset.filter fun x ↦ x.1 = e.1).card :=
      algStreamExec_nodup_left_bound hnd_l hkS (by linarith) e.1
    have hcard_lt : (l.toFinset.filter fun x ↦ x.1 = e.1).card < Fintype.card V := by
      have hsub : (l.toFinset.filter fun x ↦ x.1 = e.1).image Prod.snd ⊆
          Finset.univ.erase e.2 := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hxl, hx1⟩ := mem_filter.mp hx
        refine Finset.mem_erase.mpr ⟨fun hve ↦ ?_, Finset.mem_univ _⟩
        have hxe : x = e := Prod.ext hx1 hve
        exact he_not (hxe ▸ List.mem_toFinset.mp hxl)
      have hinj : (l.toFinset.filter fun x ↦ x.1 = e.1).card =
          ((l.toFinset.filter fun x ↦ x.1 = e.1).image Prod.snd).card := by
        symm
        refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
        exact Prod.ext ((mem_filter.mp hx₁).2.trans (mem_filter.mp hx₂).2.symm) heq
      rw [hinj]
      calc ((l.toFinset.filter fun x ↦ x.1 = e.1).image Prod.snd).card
          ≤ (Finset.univ.erase e.2).card := Finset.card_le_card hsub
        _ < (Finset.univ : Finset V).card := Finset.card_erase_lt_of_mem (Finset.mem_univ _)
        _ = Fintype.card V := Finset.card_univ
    omega
  have hR_lt : st.lT e.2 + st.dT e.2 < Fintype.card V := by
    have hbd : st.lT e.2 + st.dT e.2 ≤ (l.toFinset.filter fun x ↦ x.2 = e.2).card :=
      algStreamExec_nodup_right_bound hnd_l (kS := kS) (by linarith) hkT e.2
    have hcard_lt : (l.toFinset.filter fun x ↦ x.2 = e.2).card < Fintype.card V := by
      have hsub : (l.toFinset.filter fun x ↦ x.2 = e.2).image Prod.fst ⊆
          Finset.univ.erase e.1 := by
        intro u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨hxl, hx2⟩ := mem_filter.mp hx
        refine Finset.mem_erase.mpr ⟨fun hue ↦ ?_, Finset.mem_univ _⟩
        have hxe : x = e := Prod.ext hue hx2
        exact he_not (hxe ▸ List.mem_toFinset.mp hxl)
      have hinj : (l.toFinset.filter fun x ↦ x.2 = e.2).card =
          ((l.toFinset.filter fun x ↦ x.2 = e.2).image Prod.fst).card := by
        symm
        refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
        exact Prod.ext heq ((mem_filter.mp hx₁).2.trans (mem_filter.mp hx₂).2.symm)
      rw [hinj]
      calc ((l.toFinset.filter fun x ↦ x.2 = e.2).image Prod.fst).card
          ≤ (Finset.univ.erase e.1).card := Finset.card_le_card hsub
        _ < (Finset.univ : Finset V).card := Finset.card_erase_lt_of_mem (Finset.mem_univ _)
        _ = Fintype.card V := Finset.card_univ
    omega
  have hb_lS : ∀ x, (b.lS x).val = st.lS x := fun x ↦ congrFun (congrArg StreamLevelState.lS hbst) x
  have hb_lT : ∀ y, (b.lT y).val = st.lT y := fun y ↦ congrFun (congrArg StreamLevelState.lT hbst) y
  have hb_dS : ∀ x, (b.dS x).val = st.dS x := fun x ↦ congrFun (congrArg StreamLevelState.dS hbst) x
  have hb_dT : ∀ y, (b.dT y).val = st.dT y := fun y ↦ congrFun (congrArg StreamLevelState.dT hbst) y
  have hdS_inc_eq : (if (b.lS e.1).val ≤ (b.lT e.2).val then satInc (b.dS e.1) else b.dS e.1).val =
      if st.lS e.1 ≤ st.lT e.2 then st.dS e.1 + 1 else st.dS e.1 := by
    rw [hb_lS, hb_lT]
    split_ifs
    · rw [satInc_val_of_lt (by rw [hb_dS]; omega), hb_dS]
    · exact hb_dS e.1
  have hdT_inc_eq : (if (b.lT e.2).val ≤ (b.lS e.1).val then satInc (b.dT e.2) else b.dT e.2).val =
      if st.lT e.2 ≤ st.lS e.1 then st.dT e.2 + 1 else st.dT e.2 := by
    rw [hb_lS, hb_lT]
    split_ifs
    · rw [satInc_val_of_lt (by rw [hb_dT]; omega), hb_dT]
    · exact hb_dT e.2
  ext x
  · simp only [BoundedLevelState.toLevelState, boundedAlgStreamStep, algStreamStep_lS]
    by_cases hx : x = e.1
    · subst hx
      simp only [Function.update_self, hdS_inc_eq]
      by_cases h : kS ≤ ((if st.lS e.1 ≤ st.lT e.2 then st.dS e.1 + 1 else st.dS e.1 : ℕ) : ℝ)
      · rw [ite_eq_left h, ite_eq_left h, satInc_val_of_lt (by rw [hb_lS]; omega), hb_lS]
      · rw [ite_eq_right h, ite_eq_right h, hb_lS]
    · simp only [Function.update_of_ne hx]; exact hb_lS x
  · simp only [BoundedLevelState.toLevelState, boundedAlgStreamStep, algStreamStep_lT]
    by_cases hx : x = e.2
    · subst hx
      simp only [Function.update_self, hdT_inc_eq]
      by_cases h : kT ≤ ((if st.lT e.2 ≤ st.lS e.1 then st.dT e.2 + 1 else st.dT e.2 : ℕ) : ℝ)
      · rw [ite_eq_left h, ite_eq_left h, satInc_val_of_lt (by rw [hb_lT]; omega), hb_lT]
      · rw [ite_eq_right h, ite_eq_right h, hb_lT]
    · simp only [Function.update_of_ne hx]; exact hb_lT x
  · simp only [BoundedLevelState.toLevelState, boundedAlgStreamStep, algStreamStep_dS]
    by_cases hx : x = e.1
    · subst hx
      simp only [Function.update_self, hdS_inc_eq]
      by_cases h : kS ≤ ((if st.lS e.1 ≤ st.lT e.2 then st.dS e.1 + 1 else st.dS e.1 : ℕ) : ℝ)
      · rw [ite_eq_left h, ite_eq_left h]; rfl
      · rw [ite_eq_right h, ite_eq_right h, hdS_inc_eq]
    · simp only [Function.update_of_ne hx]; exact hb_dS x
  · simp only [BoundedLevelState.toLevelState, boundedAlgStreamStep, algStreamStep_dT]
    by_cases hx : x = e.2
    · subst hx
      simp only [Function.update_self, hdT_inc_eq]
      by_cases h : kT ≤ ((if st.lT e.2 ≤ st.lS e.1 then st.dT e.2 + 1 else st.dT e.2 : ℕ) : ℝ)
      · rw [ite_eq_left h, ite_eq_left h]; rfl
      · rw [ite_eq_right h, ite_eq_right h, hdT_inc_eq]
    · simp only [Function.update_of_ne hx]; exact hb_dT x

end BoundedAlg3

section StarTracker

variable {V : Type*}

/-- Deterministic single-pass degree-threshold and star-edge tracker (`O(|V| log^2 |V|)` bits). -/
@[ext]
structure StarTrackerState (V : Type*) [Fintype V] where
  /-- Exact out-degree counter per vertex (capped at `|V|`). -/
  deg : V → Fin (Fintype.card V + 1)
  /-- Saved edge buffer of capacity `|V|` for each power-of-two threshold `j`. -/
  buf : Fin (streamGridSize (Fintype.card V)) → Fin (Fintype.card V) → Option (V × V)
  /-- Number of edges currently stored in buffer `j`. -/
  bufLen : Fin (streamGridSize (Fintype.card V)) → Fin (Fintype.card V + 1)
  /-- Number of edges saved for vertex `u` in buffer `j`. -/
  vertSaved : Fin (streamGridSize (Fintype.card V)) → V → Fin (Fintype.card V + 1)

/-- Initial empty state of `StarTrackerState`. -/
def StarTrackerState.init [Fintype V] : StarTrackerState V where
  deg := fun _ ↦ 0
  buf := fun _ _ ↦ none
  bufLen := fun _ ↦ 0
  vertSaved := fun _ _ ↦ 0

/-- Single-edge update of `StarTrackerState` on directed edge `e = (u, v)`. -/
def starTrackerStep [Fintype V] [DecidableEq V]
    (st : StarTrackerState V) (e : V × V) : StarTrackerState V :=
  let u := e.1
  let dNow := (satInc (st.deg u)).val
  { deg := Function.update st.deg u (satInc (st.deg u))
    buf := fun j ↦
      if h : 2 ^ j.val < dNow ∧ (st.vertSaved j u).val < 2 ^ j.val ∧
          (st.bufLen j).val < Fintype.card V then
        Function.update (st.buf j) ⟨(st.bufLen j).val, h.2.2⟩ (some e)
      else st.buf j
    bufLen := fun j ↦
      if h : 2 ^ j.val < dNow ∧ (st.vertSaved j u).val < 2 ^ j.val ∧
          (st.bufLen j).val < Fintype.card V then
        ⟨(st.bufLen j).val + 1, by omega⟩
      else st.bufLen j
    vertSaved := fun j ↦
      if 2 ^ j.val < dNow ∧ (st.vertSaved j u).val < 2 ^ j.val ∧
          (st.bufLen j).val < Fintype.card V then
        Function.update (st.vertSaved j) u (satInc (st.vertSaved j u))
      else st.vertSaved j }

/-- Execution of `starTrackerStep` along an edge stream `s`. -/
def starTrackerExec [Fintype V] [DecidableEq V] (s : List (V × V)) : StarTrackerState V :=
  s.foldl starTrackerStep StarTrackerState.init

/-- `starTrackerExec` equals `List.foldl` of `starTrackerStep` from `StarTrackerState.init`. -/
theorem starTrackerExec_eq_foldl [Fintype V] [DecidableEq V] (s : List (V × V)) :
    starTrackerExec s = s.foldl starTrackerStep StarTrackerState.init := by
  rfl

/-- Equivalence between `StarTrackerState V` and a product of finite function spaces. -/
def starTrackerEquiv [Fintype V] :
    StarTrackerState V ≃
      (V → Fin (Fintype.card V + 1)) ×
      (Fin (streamGridSize (Fintype.card V)) →
        (Fin (Fintype.card V) → Option (V × V)) ×
        Fin (Fintype.card V + 1) ×
        (V → Fin (Fintype.card V + 1))) where
  toFun st := (st.deg, fun j ↦ (st.buf j, st.bufLen j, st.vertSaved j))
  invFun p := ⟨p.1, fun j ↦ (p.2 j).1, fun j ↦ (p.2 j).2.1, fun j ↦ (p.2 j).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` structure on `StarTrackerState V`. -/
noncomputable instance instFintypeStarTrackerState [Fintype V] [DecidableEq V] :
    Fintype (StarTrackerState V) :=
  Fintype.ofEquiv _ starTrackerEquiv.symm

/-- Exact cardinality of `StarTrackerState V`. -/
theorem card_starTrackerState [Fintype V] [DecidableEq V] :
    Fintype.card (StarTrackerState V) =
      (Fintype.card V + 1) ^ Fintype.card V *
        ((Fintype.card V ^ 2 + 1) ^ Fintype.card V * (Fintype.card V + 1) *
          (Fintype.card V + 1) ^ Fintype.card V) ^ streamGridSize (Fintype.card V) := by
  rw [Fintype.card_congr starTrackerEquiv]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, sq]
  ring

/-- Vertices with tracked out-degree strictly exceeding `2^j`. -/
def starHighDegSet [Fintype V] (st : StarTrackerState V)
    (j : Fin (streamGridSize (Fintype.card V))) : Finset V :=
  Finset.univ.filter fun u ↦ 2 ^ j.val < (st.deg u).val

/-- Saved out-neighbors of `u` stored in buffer `j`. -/
def starSavedNeighbors [Fintype V] [DecidableEq V] (st : StarTrackerState V)
    (j : Fin (streamGridSize (Fintype.card V))) (u : V) : Finset V :=
  Finset.univ.filter fun v ↦
    ∃ idx : Fin (Fintype.card V), idx.val < (st.bufLen j).val ∧ st.buf j idx = some (u, v)

private structure StarInv [Fintype V] [DecidableEq V] (G : Digraph V)
    (seen : Finset (V × V)) (st : StarTrackerState V) : Prop where
  adj : ∀ e ∈ seen, G.Adj e.1 e.2
  deg_eq : ∀ u, (st.deg u).val = (seen.filter fun e ↦ e.1 = u).card
  buf_mem : ∀ j (idx : Fin (Fintype.card V)), idx.val < (st.bufLen j).val →
    ∃ e ∈ seen, st.buf j idx = some e
  buf_inj : ∀ j (i₁ i₂ : Fin (Fintype.card V)),
    i₁.val < (st.bufLen j).val → i₂.val < (st.bufLen j).val →
    st.buf j i₁ = st.buf j i₂ → i₁ = i₂
  vertSaved_eq : ∀ j u, (st.vertSaved j u).val =
    (Finset.univ.filter fun idx : Fin (Fintype.card V) ↦
      idx.val < (st.bufLen j).val ∧ ∃ v, st.buf j idx = some (u, v)).card
  vertSaved_le : ∀ j u, (st.vertSaved j u).val ≤ 2 ^ j.val
  vertSaved_pos_deg : ∀ j u, 0 < (st.vertSaved j u).val → 2 ^ j.val < (st.deg u).val
  bufLen_eq_sum : ∀ j, (st.bufLen j).val = ∑ u : V, (st.vertSaved j u).val
  no_overflow : ∀ j, (st.bufLen j).val < Fintype.card V → ∀ u,
    min ((st.deg u).val - 2 ^ j.val) (2 ^ j.val) ≤ (st.vertSaved j u).val

private theorem starInv_init [Fintype V] [DecidableEq V] (G : Digraph V) :
    StarInv G ∅ StarTrackerState.init := by
  refine ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; simp [StarTrackerState.init]
  · intro _ _ h; simp [StarTrackerState.init] at h
  · intro _ _ _ h; simp [StarTrackerState.init] at h
  · intro _ _; simp [StarTrackerState.init]
  · intro _ _; simp [StarTrackerState.init]
  · intro _ _ h; simp [StarTrackerState.init] at h
  · intro _; simp [StarTrackerState.init]
  · intro _ _ _; simp [StarTrackerState.init]

private theorem starInv_step [Fintype V] [DecidableEq V] {G : Digraph V}
    {seen : Finset (V × V)} {st : StarTrackerState V}
    (hinv : StarInv G seen st) {e : V × V} (hnot : e ∉ seen) (hadj : G.Adj e.1 e.2) :
    StarInv G (insert e seen) (starTrackerStep st e) := by
  rcases e with ⟨u₀, v₀⟩
  set N := Fintype.card V
  set st' := starTrackerStep st (u₀, v₀)
  have hdeg_ltN : (st.deg u₀).val < N := by
    rw [hinv.deg_eq u₀]
    have hsub : (seen.filter fun x ↦ x.1 = u₀).image Prod.snd ⊆ Finset.univ.erase v₀ := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hxs, hx1⟩ := mem_filter.mp hx
      refine Finset.mem_erase.mpr ⟨fun hvv ↦ ?_, Finset.mem_univ _⟩
      have hxe : x = (u₀, v₀) := Prod.ext hx1 hvv
      exact hnot (hxe ▸ hxs)
    have hinj : (seen.filter fun x ↦ x.1 = u₀).card =
        ((seen.filter fun x ↦ x.1 = u₀).image Prod.snd).card := by
      symm
      refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
      exact Prod.ext ((mem_filter.mp hx₁).2.trans (mem_filter.mp hx₂).2.symm) heq
    rw [hinj]
    calc ((seen.filter fun x ↦ x.1 = u₀).image Prod.snd).card
        ≤ (Finset.univ.erase v₀).card := Finset.card_le_card hsub
      _ < (Finset.univ : Finset V).card := Finset.card_erase_lt_of_mem (Finset.mem_univ _)
      _ = N := Finset.card_univ
  have hN_pos : 0 < N := by omega
  have hdNow : (satInc (st.deg u₀)).val = (st.deg u₀).val + 1 := satInc_val_of_lt hdeg_ltN
  have hdeg'_u₀ : (st'.deg u₀).val = (st.deg u₀).val + 1 := by
    simp [st', starTrackerStep, hdNow]
  have hdeg'_ne : ∀ u, u ≠ u₀ → (st'.deg u).val = (st.deg u).val := by
    intro u hu; simp [st', starTrackerStep, Function.update_of_ne hu]
  have hpow_leN : ∀ j : Fin (streamGridSize N), 2 ^ j.val ≤ N := by
    intro j
    have hlt : j.val < Nat.log 2 N + 1 := j.isLt
    have hj : j.val ≤ Nat.log 2 N := by omega
    exact (Nat.pow_le_pow_right (by decide) hj).trans (Nat.pow_log_le_self 2 (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hadj
    · exact hinv.adj x hx
  · intro u
    by_cases hu : u = u₀
    · subst hu
      rw [hdeg'_u₀, hinv.deg_eq u, Finset.filter_insert, ite_eq_left rfl,
        card_insert_of_notMem (fun h ↦ hnot (mem_filter.mp h).1)]
    · rw [hdeg'_ne u hu, hinv.deg_eq u, Finset.filter_insert, ite_eq_right (Ne.symm hu)]
  · intro j idx hidx
    dsimp only [st', starTrackerStep] at hidx ⊢
    split_ifs at hidx ⊢ with h
    · dsimp only at hidx
      by_cases heq : idx = ⟨(st.bufLen j).val, h.2.2⟩
      · subst heq
        exact ⟨(u₀, v₀), mem_insert_self _ _, by simp⟩
      · have hlt : idx.val < (st.bufLen j).val := by
          have hne : idx.val ≠ (st.bufLen j).val := fun hv ↦ heq (Fin.ext hv)
          omega
        rw [Function.update_of_ne heq]
        obtain ⟨x, hxs, hbx⟩ := hinv.buf_mem j idx hlt
        exact ⟨x, mem_insert_of_mem hxs, hbx⟩
    · obtain ⟨x, hxs, hbx⟩ := hinv.buf_mem j idx hidx
      exact ⟨x, mem_insert_of_mem hxs, hbx⟩
  · intro j i₁ i₂ h1 h2 heq
    dsimp only [st', starTrackerStep] at h1 h2 heq
    split_ifs at h1 h2 heq with h
    · dsimp only at h1 h2
      set slot : Fin N := ⟨(st.bufLen j).val, h.2.2⟩
      by_cases hi1 : i₁ = slot
      · by_cases hi2 : i₂ = slot
        · exact hi1.trans hi2.symm
        · exfalso
          have hlt2 : i₂.val < (st.bufLen j).val := by
            have hne : i₂.val ≠ (st.bufLen j).val := fun hv ↦ hi2 (Fin.ext hv)
            omega
          rw [hi1, Function.update_self, Function.update_of_ne hi2] at heq
          obtain ⟨x, hxs, hbx⟩ := hinv.buf_mem j i₂ hlt2
          rw [hbx] at heq
          have : (u₀, v₀) = x := Option.some.inj heq
          exact hnot (this ▸ hxs)
      · by_cases hi2 : i₂ = slot
        · exfalso
          have hlt1 : i₁.val < (st.bufLen j).val := by
            have hne : i₁.val ≠ (st.bufLen j).val := fun hv ↦ hi1 (Fin.ext hv)
            omega
          rw [hi2, Function.update_self, Function.update_of_ne hi1] at heq
          obtain ⟨x, hxs, hbx⟩ := hinv.buf_mem j i₁ hlt1
          rw [hbx] at heq
          have : x = (u₀, v₀) := Option.some.inj heq
          exact hnot (this ▸ hxs)
        · have hlt1 : i₁.val < (st.bufLen j).val := by
            have hne : i₁.val ≠ (st.bufLen j).val := fun hv ↦ hi1 (Fin.ext hv)
            omega
          have hlt2 : i₂.val < (st.bufLen j).val := by
            have hne : i₂.val ≠ (st.bufLen j).val := fun hv ↦ hi2 (Fin.ext hv)
            omega
          rw [Function.update_of_ne hi1, Function.update_of_ne hi2] at heq
          exact hinv.buf_inj j i₁ i₂ hlt1 hlt2 heq
    · exact hinv.buf_inj j i₁ i₂ h1 h2 heq
  · intro j u
    dsimp only [st', starTrackerStep]
    split_ifs with h
    · set slot : Fin N := ⟨(st.bufLen j).val, h.2.2⟩
      by_cases hu : u = u₀
      · subst hu
        rw [Function.update_self,
          satInc_val_of_lt (lt_of_lt_of_le h.2.1 (hpow_leN j)), hinv.vertSaved_eq j u]
        have hset : (Finset.univ.filter fun idx : Fin N ↦
            idx.val < (st.bufLen j).val + 1 ∧
              ∃ v, Function.update (st.buf j) slot (some (u, v₀)) idx = some (u, v)) =
            insert slot (Finset.univ.filter fun idx : Fin N ↦
              idx.val < (st.bufLen j).val ∧ ∃ v, st.buf j idx = some (u, v)) := by
          ext idx
          simp only [mem_filter, mem_univ, true_and, mem_insert]
          by_cases hidx : idx = slot
          · subst hidx; simp [slot]
          · have hne : idx.val ≠ (st.bufLen j).val := fun hv ↦ hidx (Fin.ext hv)
            rw [Function.update_of_ne hidx]
            constructor
            · rintro ⟨hlt, hex⟩; exact Or.inr ⟨by omega, hex⟩
            · rintro (rfl | ⟨hlt, hex⟩)
              · exact (hidx rfl).elim
              · exact ⟨by omega, hex⟩
        rw [hset, card_insert_of_notMem (by simp [slot])]
      · rw [Function.update_of_ne hu, hinv.vertSaved_eq j u]
        refine congrArg Finset.card ?_
        ext idx
        simp only [mem_filter, mem_univ, true_and]
        by_cases hidx : idx = slot
        · subst hidx
          simp only [slot, Function.update_self, Option.some.injEq, Prod.mk.injEq,
            lt_self_iff_false, false_and]
          exact ⟨False.elim, fun ⟨_, _, hEq, _⟩ ↦ hu hEq.symm⟩
        · have hne : idx.val ≠ (st.bufLen j).val := fun hv ↦ hidx (Fin.ext hv)
          rw [Function.update_of_ne hidx]
          exact ⟨fun ⟨hlt, hex⟩ ↦ ⟨by omega, hex⟩, fun ⟨hlt, hex⟩ ↦ ⟨by omega, hex⟩⟩
    · exact hinv.vertSaved_eq j u
  · intro j u
    dsimp only [st', starTrackerStep]
    split_ifs with h
    · by_cases hu : u = u₀
      · subst hu
        rw [Function.update_self, satInc_val_of_lt (lt_of_lt_of_le h.2.1 (hpow_leN j))]
        omega
      · rw [Function.update_of_ne hu]; exact hinv.vertSaved_le j u
    · exact hinv.vertSaved_le j u
  · intro j u hpos
    dsimp only [st', starTrackerStep] at hpos ⊢
    split_ifs at hpos with h
    · by_cases hu : u = u₀
      · subst hu; rw [Function.update_self]; exact h.1
      · rw [Function.update_of_ne hu] at hpos ⊢
        exact hinv.vertSaved_pos_deg j u hpos
    · by_cases hu : u = u₀
      · subst hu
        rw [Function.update_self, hdNow]
        have := hinv.vertSaved_pos_deg j u hpos; omega
      · rw [Function.update_of_ne hu]
        exact hinv.vertSaved_pos_deg j u hpos
  · intro j
    dsimp only [st', starTrackerStep]
    split_ifs with h
    · dsimp only
      rw [hinv.bufLen_eq_sum j]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
      rw [Function.update_self, satInc_val_of_lt (lt_of_lt_of_le h.2.1 (hpow_leN j))]
      have hrest : ∑ x ∈ Finset.univ.erase u₀,
          (Function.update (st.vertSaved j) u₀ (satInc (st.vertSaved j u₀)) x).val =
          ∑ x ∈ Finset.univ.erase u₀, (st.vertSaved j x).val := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest]; omega
    · exact hinv.bufLen_eq_sum j
  · intro j hlen' u
    have hlen : (st.bufLen j).val < N := by
      dsimp only [st', starTrackerStep] at hlen'
      split_ifs at hlen' with h
      · exact h.2.2
      · exact hlen'
    by_cases hu : u = u₀
    · subst hu
      rw [hdeg'_u₀]
      have hprev := hinv.no_overflow j hlen u
      dsimp only [st', starTrackerStep]
      split_ifs with h
      · rw [Function.update_self, satInc_val_of_lt (lt_of_lt_of_le h.2.1 (hpow_leN j))]
        omega
      · push Not at h
        by_cases hgt : 2 ^ j.val < (st.deg u).val + 1
        · have hge : 2 ^ j.val ≤ (st.vertSaved j u).val :=
            not_lt.mp (fun hlt ↦ (not_lt.mpr (h (by rwa [hdNow]) hlt)) hlen)
          omega
        · omega
    · rw [hdeg'_ne u hu]
      have hprev := hinv.no_overflow j hlen u
      dsimp only [st', starTrackerStep]
      split_ifs
      · rw [Function.update_of_ne hu]; exact hprev
      · exact hprev

private theorem starInv_foldl [Fintype V] [DecidableEq V] {G : Digraph V} :
    ∀ (s : List (V × V)) (seen : Finset (V × V)) (st : StarTrackerState V),
      StarInv G seen st → s.Nodup → (∀ e ∈ s, e ∉ seen) → (∀ e ∈ s, G.Adj e.1 e.2) →
      StarInv G (seen ∪ s.toFinset) (s.foldl starTrackerStep st)
  | [], seen, st, hinv, _, _, _ => by simpa using hinv
  | e :: s, seen, st, hinv, hnd, hdisj, hadj => by
      rw [List.nodup_cons] at hnd
      have hstep := starInv_step hinv (hdisj e (List.mem_cons_self ..))
        (hadj e (List.mem_cons_self ..))
      have hih := starInv_foldl s (insert e seen) (starTrackerStep st e) hstep hnd.2
        (fun x hx hmem ↦ by
          rcases mem_insert.mp hmem with rfl | hmem
          · exact hnd.1 hx
          · exact hdisj x (List.mem_cons_of_mem e hx) hmem)
        (fun x hx ↦ hadj x (List.mem_cons_of_mem e hx))
      have hunion : insert e seen ∪ s.toFinset = seen ∪ (e :: s).toFinset := by
        ext x; simp only [mem_union, mem_insert, List.mem_toFinset, List.mem_cons]; tauto
      rwa [hunion] at hih

private theorem starInv_exec [Fintype V] [DecidableEq V] {G : Digraph V} {s : List (V × V)}
    (hs : IsEdgeStream G s) :
    StarInv G (edgesBetween G Finset.univ Finset.univ) (starTrackerExec s) := by
  have h := starInv_foldl (G := G) s ∅ StarTrackerState.init (starInv_init G) hs.nodup
    (fun _ _ ↦ Finset.notMem_empty _) (fun e he ↦ (hs.mem_iff e).mp he)
  rwa [Finset.empty_union, hs.toFinset_eq] at h

/-- Soundness of the dense-subset candidate `(U_j, univ)` when `|V| ≤ |U_j| * 2^j`. -/
theorem starHighDegSet_density_ge [Fintype V] [DecidableEq V] [Nonempty V] {G : Digraph V}
    {s : List (V × V)} (hs : IsEdgeStream G s)
    (j : Fin (streamGridSize (Fintype.card V)))
    (hcard : Fintype.card V ≤ (starHighDegSet (starTrackerExec s) j).card * 2 ^ j.val) :
    (starHighDegSet (starTrackerExec s) j).Nonempty ∧
    Real.sqrt ((2 ^ j.val : ℕ) : ℝ) ≤
      density G (starHighDegSet (starTrackerExec s) j) Finset.univ := by
  set st := starTrackerExec s
  set U := starHighDegSet st j
  have hinv := starInv_exec hs
  have hN_pos : 0 < Fintype.card V := Fintype.card_pos
  have hU_pos : 0 < U.card := by
    by_contra h0
    have hU0 : U.card = 0 := by omega
    rw [hU0, zero_mul] at hcard; omega
  refine ⟨Finset.card_pos.mp hU_pos, ?_⟩
  have hdeg_eq : ∀ u, (st.deg u).val = degLeft G Finset.univ u := by
    intro u
    classical
    rw [hinv.deg_eq u, degLeft_eq_card_filter]
    symm
    refine Finset.card_bij (fun v _ ↦ (u, v)) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
      (fun e he ↦ ?_)
    · obtain ⟨_, hadj⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_edgesBetween.mpr ⟨mem_univ _, mem_univ _, hadj⟩, rfl⟩
    · obtain ⟨heE, he1⟩ := mem_filter.mp he
      have hadj := (mem_edgesBetween.mp heE).2.2
      rw [he1] at hadj
      exact ⟨e.2, mem_filter.mpr ⟨mem_univ _, hadj⟩, Prod.ext he1.symm rfl⟩
  have hE_ge : (U.card * 2 ^ j.val : ℕ) ≤ (edgesBetween G U Finset.univ).card := by
    rw [← sum_degLeft_eq_card_edgesBetween]
    calc U.card * 2 ^ j.val
        = ∑ _u ∈ U, 2 ^ j.val := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ U, degLeft G Finset.univ u := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hgt : 2 ^ j.val < (st.deg u).val := (mem_filter.mp hu).2
          rw [hdeg_eq u] at hgt
          omega
  have hU_rpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU_pos
  have hN_rpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hN_pos
  have h2_pos : (0 : ℝ) < (2 ^ j.val : ℕ) := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hsq_pos : 0 < Real.sqrt ((U.card : ℝ) * (Fintype.card V : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hU_rpos hN_rpos)
  rw [density_eq, Finset.card_univ, le_div_iff₀ hsq_pos]
  have hmul : Real.sqrt ((2 ^ j.val : ℕ) : ℝ) *
      Real.sqrt ((U.card : ℝ) * (Fintype.card V : ℝ)) ≤
      (U.card : ℝ) * ((2 ^ j.val : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul h2_pos.le]
    have hsq_le : ((2 ^ j.val : ℕ) : ℝ) * ((U.card : ℝ) * (Fintype.card V : ℝ)) ≤
        ((U.card : ℝ) * ((2 ^ j.val : ℕ) : ℝ)) ^ 2 := by
      have hcard_r : (Fintype.card V : ℝ) ≤ (U.card : ℝ) * ((2 ^ j.val : ℕ) : ℝ) := by
        exact_mod_cast hcard
      nlinarith [mul_pos hU_rpos h2_pos]
    calc Real.sqrt (((2 ^ j.val : ℕ) : ℝ) * ((U.card : ℝ) * (Fintype.card V : ℝ)))
        ≤ Real.sqrt (((U.card : ℝ) * ((2 ^ j.val : ℕ) : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = (U.card : ℝ) * ((2 ^ j.val : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
  have hE_r : (U.card : ℝ) * ((2 ^ j.val : ℕ) : ℝ) ≤
      ((edgesBetween G U Finset.univ).card : ℝ) := by
    exact_mod_cast hE_ge
  exact hmul.trans hE_r

/-- Soundness of the star candidate `({u}, starSavedNeighbors st j u)` when
`(st.vertSaved j u).val = 2^j`. -/
theorem starSavedNeighbors_density_ge [Fintype V] [DecidableEq V] {G : Digraph V}
    {s : List (V × V)} (hs : IsEdgeStream G s)
    (j : Fin (streamGridSize (Fintype.card V))) (u : V)
    (hfull : ((starTrackerExec s).vertSaved j u).val = 2 ^ j.val) :
    (starSavedNeighbors (starTrackerExec s) j u).Nonempty ∧
    Real.sqrt ((2 ^ j.val : ℕ) : ℝ) ≤
      density G {u} (starSavedNeighbors (starTrackerExec s) j u) := by
  set st := starTrackerExec s
  set T := starSavedNeighbors st j u
  have hinv := starInv_exec hs
  have hcard_T : T.card = 2 ^ j.val := by
    rw [← hfull, hinv.vertSaved_eq j u]
    have hbij : ∀ idx ∈ Finset.univ.filter (fun idx : Fin (Fintype.card V) ↦
        idx.val < (st.bufLen j).val ∧ ∃ v, st.buf j idx = some (u, v)),
        ∃ v ∈ T, st.buf j idx = some (u, v) := by
      intro idx hidx
      obtain ⟨hlt, v, hv⟩ := (mem_filter.mp hidx).2
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, idx, hlt, hv⟩, hv⟩
    symm
    refine Finset.card_bij
      (fun idx hidx ↦ ((mem_filter.mp hidx).2.2).choose)
      (fun idx hidx ↦ by
        have hspec := ((mem_filter.mp hidx).2.2).choose_spec
        exact mem_filter.mpr ⟨mem_univ _, idx, (mem_filter.mp hidx).2.1, hspec⟩)
      (fun i₁ h1 i₂ h2 heq ↦ by
        have h1s := ((mem_filter.mp h1).2.2).choose_spec
        have h2s := ((mem_filter.mp h2).2.2).choose_spec
        rw [heq] at h1s
        exact hinv.buf_inj j i₁ i₂ (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
          (h1s.trans h2s.symm))
      (fun v hv ↦ by
        obtain ⟨idx, hlt, hbv⟩ := (mem_filter.mp hv).2
        have hmem : idx ∈ Finset.univ.filter (fun idx : Fin (Fintype.card V) ↦
            idx.val < (st.bufLen j).val ∧ ∃ v, st.buf j idx = some (u, v)) :=
          mem_filter.mpr ⟨mem_univ _, hlt, v, hbv⟩
        refine ⟨idx, hmem, ?_⟩
        have hspec := ((mem_filter.mp hmem).2.2).choose_spec
        have hpair : (u, ((mem_filter.mp hmem).2.2).choose) = (u, v) :=
          Option.some.inj (hspec.symm.trans hbv)
        exact (Prod.mk.inj hpair).2)
  have h2_pos : 0 < 2 ^ j.val := Nat.two_pow_pos _
  refine ⟨Finset.card_pos.mp (by omega), ?_⟩
  have hE : (edgesBetween G {u} T).card = 2 ^ j.val := by
    rw [← hcard_T]
    refine Finset.card_bij (fun e _ ↦ e.2) (fun e he ↦ (mem_edgesBetween.mp he).2.1)
      (fun e₁ h1 e₂ h2 heq ↦ Prod.ext
        ((mem_singleton.mp (mem_edgesBetween.mp h1).1).trans
          (mem_singleton.mp (mem_edgesBetween.mp h2).1).symm) heq)
      (fun v hv ↦ by
        obtain ⟨idx, hlt, hbv⟩ := (mem_filter.mp hv).2
        obtain ⟨e, he_seen, hbe⟩ := hinv.buf_mem j idx hlt
        have he_eq : e = (u, v) := Option.some.inj (hbe.symm.trans hbv)
        have hadj : G.Adj u v := by
          have := hinv.adj e he_seen
          rwa [he_eq] at this
        exact ⟨(u, v), mem_edgesBetween.mpr ⟨mem_singleton_self u, hv, hadj⟩, rfl⟩)
  rw [density_eq, hE, card_singleton, hcard_T, Nat.cast_one, one_mul]
  have hsq : Real.sqrt ((2 ^ j.val : ℕ) : ℝ) * Real.sqrt ((2 ^ j.val : ℕ) : ℝ) =
      ((2 ^ j.val : ℕ) : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hsq_pos : 0 < Real.sqrt ((2 ^ j.val : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr h2_pos)
  rw [le_div_iff₀ hsq_pos, hsq]

/-- For every vertex `u` with out-degree `d = degLeft G univ u ≥ 2`, at level
`j = Nat.log 2 d - 1` either `|V| ≤ |U_j| * 2^j` or `(st.vertSaved j u).val = 2^j`, and
`√d / 2 ≤ √(2^j)`. -/
theorem starTracker_exists_good [Fintype V] [DecidableEq V] {G : Digraph V}
    {s : List (V × V)} (hs : IsEdgeStream G s) {u : V} (hd : 2 ≤ degLeft G Finset.univ u) :
    ∃ j : Fin (streamGridSize (Fintype.card V)),
      Real.sqrt (degLeft G Finset.univ u : ℝ) / 2 ≤ Real.sqrt ((2 ^ j.val : ℕ) : ℝ) ∧
      (Fintype.card V ≤ (starHighDegSet (starTrackerExec s) j).card * 2 ^ j.val ∨
        ((starTrackerExec s).vertSaved j u).val = 2 ^ j.val) := by
  set st := starTrackerExec s
  set d := degLeft G Finset.univ u
  have hd_leN : d ≤ Fintype.card V := by
    classical
    dsimp only [d]
    rw [degLeft_eq_card_filter]
    exact Finset.card_le_univ _
  have hlog_ge1 : 1 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by decide) hd
  have hlog_le : Nat.log 2 d ≤ Nat.log 2 (Fintype.card V) := Nat.log_mono_right hd_leN
  let j : Fin (streamGridSize (Fintype.card V)) :=
    ⟨Nat.log 2 d - 1, by rw [streamGridSize_eq]; omega⟩
  have hj_succ : j.val + 1 = Nat.log 2 d := by dsimp only [j]; omega
  have h2j_le_d : 2 * 2 ^ j.val ≤ d := by
    have := Nat.pow_log_le_self 2 (by omega : d ≠ 0)
    rw [← hj_succ, pow_succ'] at this
    exact this
  have hd_lt_4 : d < 4 * 2 ^ j.val := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    rw [← hj_succ, pow_succ', pow_succ'] at this
    omega
  refine ⟨j, ?_, ?_⟩
  · have hsq4 : Real.sqrt (d : ℝ) ≤ 2 * Real.sqrt ((2 ^ j.val : ℕ) : ℝ) := by
      have h4 : (d : ℝ) ≤ (2 * Real.sqrt ((2 ^ j.val : ℕ) : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hcast : (d : ℝ) ≤ 4 * ((2 ^ j.val : ℕ) : ℝ) := by exact_mod_cast hd_lt_4.le
        linarith
      calc Real.sqrt (d : ℝ)
          ≤ Real.sqrt ((2 * Real.sqrt ((2 ^ j.val : ℕ) : ℝ)) ^ 2) := Real.sqrt_le_sqrt h4
        _ = 2 * Real.sqrt ((2 ^ j.val : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
    linarith
  · have hinv := starInv_exec hs
    have hdeg_u : (st.deg u).val = d := by
      classical
      dsimp only [d]
      rw [hinv.deg_eq u, degLeft_eq_card_filter]
      symm
      refine Finset.card_bij (fun v _ ↦ (u, v))
        (fun v hv ↦ mem_filter.mpr
          ⟨mem_edgesBetween.mpr ⟨mem_univ _, mem_univ _, (mem_filter.mp hv).2⟩, rfl⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
        (fun e he ↦ by
          obtain ⟨heE, he1⟩ := mem_filter.mp he
          have hadj := (mem_edgesBetween.mp heE).2.2
          rw [he1] at hadj
          exact ⟨e.2, mem_filter.mpr ⟨mem_univ _, hadj⟩, Prod.ext he1.symm rfl⟩)
    by_cases hfull : (st.bufLen j).val < Fintype.card V
    · right
      have hge := hinv.no_overflow j hfull u
      have hle := hinv.vertSaved_le j u
      rw [hdeg_u, Nat.min_eq_right (by omega)] at hge
      exact Nat.le_antisymm hle hge
    · left
      have hlenN : Fintype.card V ≤ (st.bufLen j).val := by omega
      rw [hinv.bufLen_eq_sum j] at hlenN
      have hsum_le : ∑ x : V, (st.vertSaved j x).val ≤
          (starHighDegSet st j).card * 2 ^ j.val := by
        have hsplit : ∑ x : V, (st.vertSaved j x).val =
            ∑ x ∈ starHighDegSet st j, (st.vertSaved j x).val := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnot ↦ ?_
          by_contra hne
          have hpos : 0 < (st.vertSaved j x).val := Nat.pos_of_ne_zero hne
          exact hnot (mem_filter.mpr ⟨mem_univ _, hinv.vertSaved_pos_deg j x hpos⟩)
        rw [hsplit]
        calc ∑ x ∈ starHighDegSet st j, (st.vertSaved j x).val
            ≤ ∑ _x ∈ starHighDegSet st j, 2 ^ j.val :=
              Finset.sum_le_sum fun x _ ↦ hinv.vertSaved_le j x
          _ = (starHighDegSet st j).card * 2 ^ j.val := by
              rw [Finset.sum_const, smul_eq_mul]
      exact hlenN.trans hsum_le

end StarTracker

end Papers.arxiv_2509_21729
