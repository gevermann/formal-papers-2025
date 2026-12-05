module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Augusto Rizzi Salvadori, "$Δ$-Nets:
   Interaction-Based System for Optimal Parallel $λ$-Reduction", arXiv:2505.20314,
   https://arxiv.org/abs/2505.20314. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20314.AffineRules

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# $\Delta I$- and $\Delta K$-Nets: Replicator Canonicalization and Repair Rules

This module formalizes the replicator canonicalization rules of Section 4 (`main.tex:682-778`)
together with the two surgical repair rules (`fvRepSpec` and `elimUnitZeroRepNet`) needed for
open terms and 1-port delta-0 replicators in `ProjectionTheorem`:

## Main definitions

- `auxFanRepSpec`: Figure 6 aux-fan replication canonicalization rule (`main.tex:682-757`).
- `mergedDeltas`, `unpairedRepMergeSpec`: unpaired replicator merging (`main.tex:760-768`).
- `partialRepDecaySpec`: partial unpaired replicator decay, including wire replacement when a
  single delta-0 auxiliary port remains (`main.tex:762-763`).
- `CompleteRepDecayValid`, `completeRepDecayNet`: complete replicator decay when all auxiliary
  ports meet erasers (`main.tex:762`).
- `fvRepSpec`, `elimUnitZeroRepNet`: surgical repair rules for free-variable replication and
  1-port delta-0 replicator elimination.

## Main results

- `validSpec_auxFanRepSpec`, `validSpec_unpairedRepMergeSpec`, `validSpec_partialRepDecaySpec`,
  `validSpec_fvRepSpec`: structural validity of all replicator rewrite specs.
- `local_merge_constraint_sound`: soundness of the local unpaired replicator merging constraint
  `0 ≤ lB - lA ≤ d` (`main.tex:768`).
- `inSystem_completeRepDecayNet`, `rootNodes_completeRepDecayNet`,
  `inSystem_elimUnitZeroRepNet`, `rootNodes_elimUnitZeroRepNet`.
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-! ### Helper Lemma on `pairPorts` Injectivity -/

private theorem pairPorts_map_nodup {n : ℕ} {f g : ℕ → Port}
    (hf : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (hg : ∀ i < n, ∀ j < n, g i = g j → i = j)
    (hfg : ∀ i < n, ∀ j < n, f i ≠ g j) :
    (pairPorts ((List.range n).map fun i ↦ (f i, g i))).Nodup := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, pairPorts_append, List.nodup_append]
    refine ⟨ih (fun i hi j hj ↦ hf i (by omega) j (by omega))
        (fun i hi j hj ↦ hg i (by omega) j (by omega))
        (fun i hi j hj ↦ hfg i (by omega) j (by omega)), ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, pairPorts_cons, pairPorts_nil, List.nodup_cons,
        List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      exact hfg k (by omega) k (by omega)
    · intro x hx y hy
      simp only [List.map_cons, List.map_nil, pairPorts_cons, pairPorts_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hy
      rcases mem_pairPorts_iff.1 hx with ⟨q, hq⟩ | ⟨q, hq⟩
      · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hq
        obtain ⟨i, hi, rfl, rfl⟩ := hq
        rcases hy with rfl | rfl
        · intro h; exact absurd (hf i (by omega) k (by omega) h) (by omega)
        · exact hfg i (by omega) k (by omega)
      · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hq
        obtain ⟨i, hi, rfl, rfl⟩ := hq
        rcases hy with rfl | rfl
        · exact (hfg k (by omega) i (by omega)).symm
        · intro h; exact absurd (hg i (by omega) k (by omega) h) (by omega)

/-! ### Rule 1: Aux Fan Replication (`auxFanRepSpec`, Figure 6, `main.tex:682-757`) -/

/-- Aux fan replication canonicalization rule (Figure 6, `main.tex:682-757`): when a replicator `r`
of level `l` and deltas `ds` has principal port `(r, 0)` connected to auxiliary port `1` of fan `f`,
`f` and `r` are replaced by two replicators (`base`, `base + 1`) and `ds.length` fans
(`base + 2 + i`). -/
@[expose] def auxFanRepSpec {Var : Type u} (f r base l : ℕ) (ds : List ℤ) : LocalSpec Var where
  removed := {f, r}
  unwireEdges := [((f, 1), (r, 0))]
  gluePairs := []
  addedNodes :=
    [(base, .replicator l ds), (base + 1, .replicator l ds)] ++
      (List.range ds.length).map fun i ↦ (base + 2 + i, .fan)
  boundaryMap :=
    [((f, 0), (base, 0)), ((f, 2), (base + 1, 0))] ++
      (List.range ds.length).map fun i ↦ ((r, i + 1), (base + 2 + i, 1))
  internalWires :=
    (List.range ds.length).flatMap fun i ↦
      [((base, i + 1), (base + 2 + i, 0)), ((base + 1, i + 1), (base + 2 + i, 2))]

private theorem pairPorts_auxFanRep_int_nodup (base n : ℕ) :
    (pairPorts ((List.range n).flatMap fun i ↦
      [((base, i + 1), (base + 2 + i, 0)), ((base + 1, i + 1), (base + 2 + i, 2))])).Nodup := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, pairPorts_append, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pairPorts_cons,
        pairPorts_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, Prod.mk.injEq]
      refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    · intro x hx y hy
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pairPorts_cons,
        pairPorts_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases mem_pairPorts_iff.1 hx with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
        (simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hq
         obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hq <;>
         rcases hy with rfl | rfl | rfl | rfl <;>
         (intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2; omega))

/-- Validity of `auxFanRepSpec` whenever `(f, 1)` is wired to `(r, 0)` and `base + k`
(`k < 2 + ds.length`) are fresh. -/
theorem validSpec_auxFanRepSpec {Var : Type u} {N : DeltaNet Var} {f r base l : ℕ} {ds : List ℤ}
    (hf : f ∈ N.nodes) (hr : r ∈ N.nodes) (hne : f ≠ r)
    (hkf : N.kind f = .fan) (hkr : N.kind r = .replicator l ds)
    (hm : N.mate (f, 1) = (r, 0))
    (hfresh : ∀ k < 2 + ds.length, base + k ∉ N.nodes) :
    ValidSpec N (auxFanRepSpec f r base l ds) := by
  have hfr_not_add : ∀ k < 2 + ds.length, base + k ≠ f ∧ base + k ≠ r := fun k hk ↦
    ⟨fun h ↦ hfresh k hk (h ▸ hf), fun h ↦ hfresh k hk (h ▸ hr)⟩
  refine {
    removed_sub := by
      intro x hx; simp only [auxFanRepSpec, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    added_fresh := by
      intro p hp
      simp only [auxFanRepSpec, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hp
      rcases hp with (rfl | rfl) | ⟨i, hi, rfl⟩
      · simpa using hfresh 0 (by omega)
      · exact hfresh 1 (by omega)
      · simpa [Nat.add_assoc] using hfresh (2 + i) (by omega)
    added_nodup := by
      simp only [auxFanRepSpec, List.map_append, List.map_cons, List.map_nil, List.map_map,
        List.nodup_append, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      refine ⟨by omega,
        List.nodup_range.map (fun _ _ h ↦ by dsimp only [Function.comp_apply] at h; omega), ?_⟩
      intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [List.mem_map, Function.comp_apply, List.mem_range] at hy
      obtain ⟨i, _, rfl⟩ := hy
      rcases hx with rfl | rfl <;> omega
    unwire_single := ⟨(f, 1), (r, 0), rfl, by simp [auxFanRepSpec], by simp [auxFanRepSpec],
      ⟨hf, by simp [hkf]⟩, hm⟩
    glue_nodup := List.nodup_nil
    bmap_nodup := by
      simp only [auxFanRepSpec, pairPorts_append, List.nodup_append]
      have h0 := hfr_not_add 0 (by omega)
      have h1 := hfr_not_add 1 (by omega)
      refine ⟨?_, pairPorts_map_nodup
        (fun _ _ _ _ h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega)
        (fun _ _ _ _ h ↦ by have := congrArg Prod.fst h; dsimp only at this; omega)
        (fun _ _ j hj h ↦ by
          have := (hfr_not_add (2 + j) (by omega)).2
          have hfst := congrArg Prod.fst h; dsimp only at hfst; omega), ?_⟩
      · simp only [pairPorts_cons, pairPorts_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or, not_false_eq_true, List.nodup_nil, and_true, Prod.mk.injEq]
        refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
      · intro x hx y hy
        simp only [pairPorts_cons, pairPorts_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases mem_pairPorts_iff.1 hy with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
          (simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hq
           obtain ⟨i, hi, rfl, rfl⟩ := hq
           have hfi := hfr_not_add (2 + i) (by omega)
           rcases hx with rfl | rfl | rfl | rfl <;>
           (intro h; have h1' := congrArg Prod.fst h; have h2' := congrArg Prod.snd h
            dsimp only at h1' h2'; omega))
    int_nodup := pairPorts_auxFanRep_int_nodup base ds.length
    glue_disj_bmap := by intro _ h; cases h
    glue_live := by intro _ h; cases h
    bmap_sides := by
      intro p hp
      simp only [auxFanRepSpec, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hp
      rcases hp with (rfl | rfl) | ⟨i, hi, rfl⟩
      · refine ⟨by simp [auxFanRepSpec], ⟨hf, by simp [hkf]⟩,
          fun e he ↦ by
            simp only [auxFanRepSpec, List.mem_singleton] at he; subst he
            exact ⟨by simp, by simp [hne]⟩,
          .replicator l ds, by simp [auxFanRepSpec], by simp⟩
      · refine ⟨by simp [auxFanRepSpec], ⟨hf, by simp [hkf]⟩,
          fun e he ↦ by
            simp only [auxFanRepSpec, List.mem_singleton] at he; subst he
            exact ⟨by simp, by simp [hne]⟩,
          .replicator l ds, by simp [auxFanRepSpec], by simp⟩
      · refine ⟨by simp [auxFanRepSpec], ⟨hr, by simp [hkr]; omega⟩,
          fun e he ↦ by
            simp only [auxFanRepSpec, List.mem_singleton] at he; subst he
            exact ⟨by simp [hne.symm], by simp⟩,
          .fan, by simp [auxFanRepSpec, hi], by simp⟩
    int_sides := by
      intro x hx
      have h0 := hfr_not_add 0 (by omega)
      have h1 := hfr_not_add 1 (by omega)
      rcases mem_pairPorts_iff.1 hx with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
        (simp only [auxFanRepSpec, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq] at hq
         obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hq
         all_goals refine ⟨?_, ?_⟩)
      · exact ⟨.replicator l ds, by simp [auxFanRepSpec], by simp; omega⟩
      · intro hm
        rcases mem_pairPorts_iff.1 hm with ⟨_, h1'⟩ | ⟨_, h1'⟩ <;>
          (simp only [auxFanRepSpec, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_range, Prod.mk.injEq] at h1'
           rcases h1' with (⟨hA, hB⟩ | ⟨hA, hB⟩) | ⟨j, hj, hA, hB⟩ <;> omega)
      · exact ⟨.replicator l ds, by simp [auxFanRepSpec], by simp; omega⟩
      · intro hm
        rcases mem_pairPorts_iff.1 hm with ⟨_, h1'⟩ | ⟨_, h1'⟩ <;>
          (simp only [auxFanRepSpec, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_range, Prod.mk.injEq] at h1'
           rcases h1' with (⟨hA, hB⟩ | ⟨hA, hB⟩) | ⟨j, hj, hA, hB⟩ <;> omega)
      · exact ⟨.fan, by simp [auxFanRepSpec, hi], by simp⟩
      · have hfi := hfr_not_add (2 + i) (by omega)
        intro hm
        rcases mem_pairPorts_iff.1 hm with ⟨_, h1'⟩ | ⟨_, h1'⟩ <;>
          (simp only [auxFanRepSpec, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_range, Prod.mk.injEq] at h1'
           rcases h1' with (⟨hA, hB⟩ | ⟨hA, hB⟩) | ⟨j, hj, hA, hB⟩ <;> omega)
      · exact ⟨.fan, by simp [auxFanRepSpec, hi], by simp⟩
      · have hfi := hfr_not_add (2 + i) (by omega)
        intro hm
        rcases mem_pairPorts_iff.1 hm with ⟨_, h1'⟩ | ⟨_, h1'⟩ <;>
          (simp only [auxFanRepSpec, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_range, Prod.mk.injEq] at h1'
           rcases h1' with (⟨hA, hB⟩ | ⟨hA, hB⟩) | ⟨j, hj, hA, hB⟩ <;> omega)
    removed_covered := by
      rintro ⟨v, j⟩ hv ⟨_, hj⟩
      simp only [auxFanRepSpec, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hvf | hvr
      · subst v
        simp only [hkf, AgentKind.numPorts_fan] at hj
        match j with
        | 0 => exact Or.inr (Or.inr ⟨(base, 0), by simp [auxFanRepSpec]⟩)
        | 1 => exact Or.inl ⟨((f, 1), (r, 0)), by simp [auxFanRepSpec], Or.inl rfl⟩
        | 2 => exact Or.inr (Or.inr ⟨(base + 1, 0), by simp [auxFanRepSpec]⟩)
        | j + 3 => omega
      · subst v
        simp only [hkr, AgentKind.numPorts_replicator] at hj
        match j with
        | 0 => exact Or.inl ⟨((f, 1), (r, 0)), by simp [auxFanRepSpec], Or.inr rfl⟩
        | i + 1 =>
          exact Or.inr (Or.inr ⟨(base + 2 + i, 1), by
            simp only [auxFanRepSpec, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inr ⟨i, by omega, rfl⟩⟩)
    added_covered := by
      intro v k j hvk hj
      simp only [auxFanRepSpec, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hvk
      rcases hvk with (h1 | h1) | ⟨i, hi, h1⟩
      · cases h1
        simp only [AgentKind.numPorts_replicator] at hj
        match j with
        | 0 => exact Or.inl ⟨(f, 0), by simp [auxFanRepSpec]⟩
        | i + 1 =>
          refine Or.inr (mem_pairPorts_iff.2 (Or.inl ⟨(base + 2 + i, 0), ?_⟩))
          simp only [auxFanRepSpec, List.mem_flatMap, List.mem_range, List.mem_cons]
          exact ⟨i, by omega, Or.inl rfl⟩
      · cases h1
        simp only [AgentKind.numPorts_replicator] at hj
        match j with
        | 0 => exact Or.inl ⟨(f, 2), by simp [auxFanRepSpec]⟩
        | i + 1 =>
          refine Or.inr (mem_pairPorts_iff.2 (Or.inl ⟨(base + 2 + i, 2), ?_⟩))
          simp only [auxFanRepSpec, List.mem_flatMap, List.mem_range, List.mem_cons]
          exact ⟨i, by omega, Or.inr (Or.inl rfl)⟩
      · cases h1
        simp only [AgentKind.numPorts_fan] at hj
        match j with
        | 0 =>
          refine Or.inr (mem_pairPorts_iff.2 (Or.inr ⟨(base, i + 1), ?_⟩))
          simp only [auxFanRepSpec, List.mem_flatMap, List.mem_range, List.mem_cons]
          exact ⟨i, hi, Or.inl rfl⟩
        | 1 =>
          refine Or.inl ⟨(r, i + 1), ?_⟩
          simp only [auxFanRepSpec, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr ⟨i, hi, rfl⟩
        | 2 =>
          refine Or.inr (mem_pairPorts_iff.2 (Or.inr ⟨(base + 1, i + 1), ?_⟩))
          simp only [auxFanRepSpec, List.mem_flatMap, List.mem_range, List.mem_cons]
          exact ⟨i, hi, Or.inr (Or.inl rfl)⟩
        | j + 3 => omega
  }

/-! ### Rule 2: Unpaired Replicator Merging (`unpairedRepMergeSpec`, `main.tex:760-768`) -/

/-- Level-delta list obtained by splicing replicator `b`'s deltas `dB` into port `idx` of
replicator `a`'s deltas `dA` (adding `dA[idx]` to each delta of `dB`). -/
@[expose] def mergedDeltas (dA : List ℤ) (idx : ℕ) (dB : List ℤ) : List ℤ :=
  dA.take idx ++ dB.map (fun dj ↦ dA.getD idx 0 + dj) ++ dA.drop (idx + 1)

theorem mergedDeltas_length (dA : List ℤ) (idx : ℕ) (dB : List ℤ) (hidx : idx < dA.length) :
    (mergedDeltas dA idx dB).length = dA.length + dB.length - 1 := by
  simp only [mergedDeltas, List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

/-- Soundness of the local unpaired replicator merging constraint `0 ≤ lB - lA ≤ d`
(`main.tex:768`): for any incoming replicator of level `lC ≠ lA`:
- if `lC < lA`, then `lC < lB` (so `C` replicates both `A` and `B`);
- if `lA < lC`, then `lB < lC + d` (so the replica of `C` exiting port `idx` of `A` strictly
  overshoots `B` and cannot annihilate `B`, emerging from port `j` of `B` at level
  `lC + (d + dB[j])`). -/
theorem local_merge_constraint_sound {lA lB lC : ℕ} {d : ℤ}
    (hlo : 0 ≤ (lB : ℤ) - (lA : ℤ)) (hhi : (lB : ℤ) - (lA : ℤ) ≤ d) :
    (lC < lA → lC < lB) ∧ (lA < lC → (lB : ℤ) < (lC : ℤ) + d) := by
  omega

/-- Unpaired replicator merging canonicalization rule (`main.tex:760-768`): merges replicator `a`
(level `lA`, deltas `dA`) whose auxiliary port `idx + 1` connects to principal port `(b, 0)` of
replicator `b` (level `lB`, deltas `dB`) into a single replicator `base` of level `lA` and deltas
`mergedDeltas dA idx dB`. -/
@[expose] def unpairedRepMergeSpec {Var : Type u}
    (a b idx base lA : ℕ) (dA dB : List ℤ) : LocalSpec Var where
  removed := {a, b}
  unwireEdges := [((a, idx + 1), (b, 0))]
  gluePairs := []
  addedNodes := [(base, .replicator lA (mergedDeltas dA idx dB))]
  boundaryMap :=
    [((a, 0), (base, 0))] ++
      ((List.range idx).map fun i ↦ ((a, i + 1), (base, i + 1))) ++
      ((List.range dB.length).map fun j ↦ ((b, j + 1), (base, idx + j + 1))) ++
      ((List.range (dA.length - idx - 1)).map fun k ↦
        ((a, idx + 2 + k), (base, idx + dB.length + 1 + k)))
  internalWires := []

/-- Validity of `unpairedRepMergeSpec` whenever `(a, idx + 1)` is wired to `(b, 0)` and `base` is
fresh. -/
theorem validSpec_unpairedRepMergeSpec {Var : Type u} {N : DeltaNet Var}
    {a b idx base lA lB : ℕ} {dA dB : List ℤ}
    (ha : a ∈ N.nodes) (hb : b ∈ N.nodes) (hne : a ≠ b)
    (hka : N.kind a = .replicator lA dA) (hkb : N.kind b = .replicator lB dB)
    (hidx : idx < dA.length) (hm : N.mate (a, idx + 1) = (b, 0))
    (hbase : base ∉ N.nodes) :
    ValidSpec N (unpairedRepMergeSpec a b idx base lA dA dB) := by
  have hba : base ≠ a := fun h ↦ hbase (h ▸ ha)
  have hbb : base ≠ b := fun h ↦ hbase (h ▸ hb)
  have hmlen := mergedDeltas_length dA idx dB hidx
  refine {
    removed_sub := by
      intro x hx; simp only [unpairedRepMergeSpec, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    added_fresh := by
      intro p hp; simp only [unpairedRepMergeSpec, List.mem_singleton] at hp; subst hp; exact hbase
    added_nodup := by simp [unpairedRepMergeSpec]
    unwire_single := ⟨(a, idx + 1), (b, 0), rfl, by simp [unpairedRepMergeSpec],
      by simp [unpairedRepMergeSpec], ⟨ha, by simp [hka]; omega⟩, hm⟩
    glue_nodup := List.nodup_nil
    bmap_nodup := by
      simp only [unpairedRepMergeSpec, pairPorts_append, List.nodup_append]
      have hnd1 : (pairPorts ((List.range idx).map fun i ↦ ((a, i + 1), (base, i + 1)))).Nodup :=
        pairPorts_map_nodup
          (fun _ _ _ _ h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega)
          (fun _ _ _ _ h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega)
          (fun _ _ _ _ h ↦ hba (congrArg Prod.fst h).symm)
      have hnd2 : (pairPorts ((List.range dB.length).map
          fun j ↦ ((b, j + 1), (base, idx + j + 1)))).Nodup :=
        pairPorts_map_nodup
          (fun _ _ _ _ h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega)
          (fun _ _ _ _ h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega)
          (fun _ _ _ _ h ↦ hbb (congrArg Prod.fst h).symm)
      have hnd3 : (pairPorts ((List.range (dA.length - idx - 1)).map
          fun k ↦ ((a, idx + 2 + k), (base, idx + dB.length + 1 + k)))).Nodup :=
        pairPorts_map_nodup
          (fun _ _ _ _ h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega)
          (fun _ _ _ _ h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega)
          (fun _ _ _ _ h ↦ hba (congrArg Prod.fst h).symm)
      refine ⟨⟨⟨?_, hnd1, ?_⟩, hnd2, ?_⟩, hnd3, ?_⟩
      · simp [hba.symm]
      · intro x hx y hy
        simp only [pairPorts_cons, pairPorts_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases mem_pairPorts_iff.1 hy with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
          (simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hq
           obtain ⟨i, _, rfl, rfl⟩ := hq
           rcases hx with rfl | rfl <;>
           (intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
            dsimp only at h1 h2; omega))
      · intro x hx y hy
        rcases mem_pairPorts_iff.1 hy with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
          (simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hq
           obtain ⟨j, _, rfl, rfl⟩ := hq
           simp only [List.mem_append, pairPorts_cons, pairPorts_nil, List.mem_cons,
             List.not_mem_nil, or_false] at hx
           rcases hx with (rfl | rfl) | hx1
           · intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
             dsimp only at h1 h2; omega
           · intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
             dsimp only at h1 h2; omega
           · rcases mem_pairPorts_iff.1 hx1 with ⟨q', hq'⟩ | ⟨q', hq'⟩ <;>
               (simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hq'
                obtain ⟨i, hi, rfl, rfl⟩ := hq'
                intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
                dsimp only at h1 h2; omega))
      · intro x hx y hy
        rcases mem_pairPorts_iff.1 hy with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
          (simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hq
           obtain ⟨k, _, rfl, rfl⟩ := hq
           simp only [List.mem_append, pairPorts_cons, pairPorts_nil, List.mem_cons,
             List.not_mem_nil, or_false] at hx
           rcases hx with ((rfl | rfl) | hx1) | hx2
           · intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
             dsimp only at h1 h2; omega
           · intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
             dsimp only at h1 h2; omega
           · rcases mem_pairPorts_iff.1 hx1 with ⟨q', hq'⟩ | ⟨q', hq'⟩ <;>
               (simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hq'
                obtain ⟨i, hi, rfl, rfl⟩ := hq'
                intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
                dsimp only at h1 h2; omega)
           · rcases mem_pairPorts_iff.1 hx2 with ⟨q', hq'⟩ | ⟨q', hq'⟩ <;>
               (simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hq'
                obtain ⟨j, hj, rfl, rfl⟩ := hq'
                intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
                dsimp only at h1 h2; omega))
    int_nodup := List.nodup_nil
    glue_disj_bmap := by intro _ h; cases h
    glue_live := by intro _ h; cases h
    bmap_sides := by
      intro p hp
      simp only [unpairedRepMergeSpec, List.mem_append, List.mem_singleton, List.mem_map,
        List.mem_range] at hp
      rcases hp with ((rfl | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨k, hk, rfl⟩
      · refine ⟨by simp [unpairedRepMergeSpec], ⟨ha, by simp [hka]⟩,
          fun e he ↦ by
            simp only [unpairedRepMergeSpec, List.mem_singleton] at he; subst he
            exact ⟨by simp, by simp [hne]⟩,
          .replicator lA (mergedDeltas dA idx dB), by simp [unpairedRepMergeSpec],
          by simp⟩
      · refine ⟨by simp [unpairedRepMergeSpec], ⟨ha, by simp [hka]; omega⟩,
          fun e he ↦ by
            simp only [unpairedRepMergeSpec, List.mem_singleton] at he; subst he
            exact ⟨by simp; omega, by simp [hne]⟩,
          .replicator lA (mergedDeltas dA idx dB), by simp [unpairedRepMergeSpec],
          by simp [hmlen]; omega⟩
      · refine ⟨by simp [unpairedRepMergeSpec], ⟨hb, by simp [hkb]; omega⟩,
          fun e he ↦ by
            simp only [unpairedRepMergeSpec, List.mem_singleton] at he; subst he
            exact ⟨by simp [hne.symm], by simp⟩,
          .replicator lA (mergedDeltas dA idx dB), by simp [unpairedRepMergeSpec],
          by simp [hmlen]; omega⟩
      · refine ⟨by simp [unpairedRepMergeSpec], ⟨ha, by simp [hka]; omega⟩,
          fun e he ↦ by
            simp only [unpairedRepMergeSpec, List.mem_singleton] at he; subst he
            exact ⟨by simp; omega, by simp [hne]⟩,
          .replicator lA (mergedDeltas dA idx dB), by simp [unpairedRepMergeSpec],
          by simp [hmlen]; omega⟩
    int_sides := by intro _ h; cases h
    removed_covered := by
      rintro ⟨v, p⟩ hv ⟨_, hp⟩
      simp only [unpairedRepMergeSpec, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hva | hvb
      · subst v
        simp only [hka, AgentKind.numPorts_replicator] at hp
        by_cases h0 : p = 0
        · subst h0; exact Or.inr (Or.inr ⟨(base, 0), by simp [unpairedRepMergeSpec]⟩)
        · by_cases hlt : p < idx + 1
          · refine Or.inr (Or.inr ⟨(base, p), ?_⟩)
            simp only [unpairedRepMergeSpec, List.mem_append, List.mem_map, List.mem_range]
            refine Or.inl (Or.inl (Or.inr ⟨p - 1, by omega, ?_⟩))
            simp only [Prod.mk.injEq]; exact ⟨⟨trivial, by omega⟩, ⟨trivial, by omega⟩⟩
          · by_cases heq : p = idx + 1
            · subst heq
              exact Or.inl ⟨((a, idx + 1), (b, 0)), by simp [unpairedRepMergeSpec], Or.inl rfl⟩
            · refine Or.inr (Or.inr ⟨(base, idx + dB.length + 1 + (p - idx - 2)), ?_⟩)
              simp only [unpairedRepMergeSpec, List.mem_append, List.mem_map, List.mem_range]
              refine Or.inr ⟨p - idx - 2, by omega, ?_⟩
              simp only [Prod.mk.injEq]; exact ⟨⟨trivial, by omega⟩, trivial⟩
      · subst v
        simp only [hkb, AgentKind.numPorts_replicator] at hp
        match p with
        | 0 => exact Or.inl ⟨((a, idx + 1), (b, 0)), by simp [unpairedRepMergeSpec], Or.inr rfl⟩
        | j + 1 =>
          refine Or.inr (Or.inr ⟨(base, idx + j + 1), ?_⟩)
          simp only [unpairedRepMergeSpec, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inl (Or.inr ⟨j, by omega, rfl⟩)
    added_covered := by
      intro v k p hvk hp
      simp only [unpairedRepMergeSpec, List.mem_singleton, Prod.mk.injEq] at hvk
      obtain ⟨hvb, hkv⟩ := hvk; subst v; subst k
      simp only [AgentKind.numPorts_replicator, hmlen] at hp
      by_cases h0 : p = 0
      · subst h0; exact Or.inl ⟨(a, 0), by simp [unpairedRepMergeSpec]⟩
      · by_cases h1 : p ≤ idx
        · refine Or.inl ⟨(a, p), ?_⟩
          simp only [unpairedRepMergeSpec, List.mem_append, List.mem_map, List.mem_range]
          refine Or.inl (Or.inl (Or.inr ⟨p - 1, by omega, ?_⟩))
          simp only [Prod.mk.injEq]; exact ⟨⟨trivial, by omega⟩, ⟨trivial, by omega⟩⟩
        · by_cases h2 : p ≤ idx + dB.length
          · refine Or.inl ⟨(b, p - idx), ?_⟩
            simp only [unpairedRepMergeSpec, List.mem_append, List.mem_map, List.mem_range]
            refine Or.inl (Or.inr ⟨p - idx - 1, by omega, ?_⟩)
            simp only [Prod.mk.injEq]; exact ⟨⟨trivial, by omega⟩, ⟨trivial, by omega⟩⟩
          · refine Or.inl ⟨(a, idx + 2 + (p - idx - dB.length - 1)), ?_⟩
            simp only [unpairedRepMergeSpec, List.mem_append, List.mem_map, List.mem_range]
            refine Or.inr ⟨p - idx - dB.length - 1, by omega, ?_⟩
            simp only [Prod.mk.injEq]; exact ⟨trivial, ⟨trivial, by omega⟩⟩
  }

/-! ### Rules 3 & 4: Partial and Complete Replicator Decay (`main.tex:762-763`) -/

/-- Partial unpaired replicator decay (`main.tex:762-763`): removes auxiliary port `idx + 1` of
replicator `r` wired to eraser `e`. If removing `idx` leaves a single delta-0 port (`ds.eraseIdx
idx = [0]`), `r` and `e` are replaced by a direct wire gluing `(r, 0)` to `(r, (1 - idx) + 1)`;
otherwise they are replaced by a reduced replicator `base` with deltas `ds.eraseIdx idx`. -/
@[expose] def partialRepDecaySpec {Var : Type u}
    (r e idx base l : ℕ) (ds : List ℤ) : LocalSpec Var :=
  if ds.eraseIdx idx = [0] then
    { removed := {r, e}
      unwireEdges := [((r, idx + 1), (e, 0))]
      gluePairs := [((r, 0), (r, (1 - idx) + 1))]
      addedNodes := []
      boundaryMap := []
      internalWires := [] }
  else
    { removed := {r, e}
      unwireEdges := [((r, idx + 1), (e, 0))]
      gluePairs := []
      addedNodes := [(base, .replicator l (ds.eraseIdx idx))]
      boundaryMap :=
        [((r, 0), (base, 0))] ++
          ((List.range idx).map fun i ↦ ((r, i + 1), (base, i + 1))) ++
          ((List.range (ds.length - idx - 1)).map fun k ↦
            ((r, idx + 2 + k), (base, idx + 1 + k)))
      internalWires := [] }

/-- Validity of `partialRepDecaySpec` whenever `2 ≤ ds.length`, `idx < ds.length`,
`(r, idx + 1)` is wired to eraser `e`, and `base ∉ N.nodes`. -/
theorem validSpec_partialRepDecaySpec {Var : Type u} {N : DeltaNet Var}
    {r e idx base l : ℕ} {ds : List ℤ}
    (hr : r ∈ N.nodes) (he : e ∈ N.nodes) (hne : r ≠ e)
    (hkr : N.kind r = .replicator l ds) (hke : N.kind e = .eraser)
    (hlen : 2 ≤ ds.length) (hidx : idx < ds.length) (hm : N.mate (r, idx + 1) = (e, 0))
    (hbase : base ∉ N.nodes) :
    ValidSpec N (partialRepDecaySpec r e idx base l ds) := by
  have hbr : base ≠ r := fun h ↦ hbase (h ▸ hr)
  have hlen_er : (ds.eraseIdx idx).length = ds.length - 1 := List.length_eraseIdx_of_lt hidx
  unfold partialRepDecaySpec
  split_ifs with hzero
  · have hds2 : ds.length = 2 := by
      have : (ds.eraseIdx idx).length = 1 := by rw [hzero]; rfl
      omega
    refine {
      removed_sub := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      added_fresh := by intro _ h; cases h
      added_nodup := List.nodup_nil
      unwire_single := ⟨(r, idx + 1), (e, 0), rfl, by simp, by simp,
        ⟨hr, by simp [hkr]; omega⟩, hm⟩
      glue_nodup := by simp
      bmap_nodup := List.nodup_nil
      int_nodup := List.nodup_nil
      glue_disj_bmap := by intro _ _ h; cases h
      glue_live := by
        intro x hx
        simp only [pairPorts_cons, pairPorts_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨by simp, ⟨hr, by simp [hkr]⟩,
            fun w hw ↦ by
              simp only [List.mem_singleton] at hw; subst hw; exact ⟨by simp, by simp [hne]⟩⟩
        · exact ⟨by simp, ⟨hr, by simp [hkr]; omega⟩,
            fun w hw ↦ by
              simp only [List.mem_singleton] at hw; subst hw
              exact ⟨by simp; omega, by simp [hne]⟩⟩
      bmap_sides := by intro _ h; cases h
      int_sides := by intro _ h; cases h
      removed_covered := by
        rintro ⟨v, p⟩ hv ⟨_, hp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hvr | hve
        · subst v
          simp only [hkr, AgentKind.numPorts_replicator, hds2] at hp
          by_cases h0 : p = 0
          · subst h0; exact Or.inr (Or.inl (by simp))
          · by_cases h1 : p = idx + 1
            · subst h1; exact Or.inl ⟨((r, idx + 1), (e, 0)), by simp, Or.inl rfl⟩
            · have hp2 : p = (1 - idx) + 1 := by omega
              subst hp2; exact Or.inr (Or.inl (by simp))
        · subst v
          simp only [hke, AgentKind.numPorts_eraser] at hp
          have hp0 : p = 0 := by omega
          subst hp0; exact Or.inl ⟨((r, idx + 1), (e, 0)), by simp, Or.inr rfl⟩
      added_covered := by intro _ _ _ h; cases h
    }
  · refine {
      removed_sub := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      added_fresh := by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hbase
      added_nodup := by simp
      unwire_single := ⟨(r, idx + 1), (e, 0), rfl, by simp, by simp,
        ⟨hr, by simp [hkr]; omega⟩, hm⟩
      glue_nodup := List.nodup_nil
      bmap_nodup := by
        simp only [pairPorts_append, List.nodup_append]
        have hnd1 : (pairPorts ((List.range idx).map fun i ↦ ((r, i + 1), (base, i + 1)))).Nodup :=
          pairPorts_map_nodup
            (fun _ _ _ _ h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega)
            (fun _ _ _ _ h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega)
            (fun _ _ _ _ h ↦ hbr (congrArg Prod.fst h).symm)
        have hnd2 : (pairPorts ((List.range (ds.length - idx - 1)).map
            fun k ↦ ((r, idx + 2 + k), (base, idx + 1 + k)))).Nodup :=
          pairPorts_map_nodup
            (fun _ _ _ _ h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega)
            (fun _ _ _ _ h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega)
            (fun _ _ _ _ h ↦ hbr (congrArg Prod.fst h).symm)
        refine ⟨⟨?_, hnd1, ?_⟩, hnd2, ?_⟩
        · simp [hbr.symm]
        · intro x hx y hy
          simp only [pairPorts_cons, pairPorts_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases mem_pairPorts_iff.1 hy with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
            (simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hq
             obtain ⟨i, _, rfl, rfl⟩ := hq
             rcases hx with rfl | rfl <;>
             (intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              dsimp only at h1 h2; omega))
        · intro x hx y hy
          rcases mem_pairPorts_iff.1 hy with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
            (simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hq
             obtain ⟨k, _, rfl, rfl⟩ := hq
             simp only [List.mem_append, pairPorts_cons, pairPorts_nil, List.mem_cons,
               List.not_mem_nil, or_false] at hx
             rcases hx with (rfl | rfl) | hx1
             · intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
               dsimp only at h1 h2; omega
             · intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
               dsimp only at h1 h2; omega
             · rcases mem_pairPorts_iff.1 hx1 with ⟨q', hq'⟩ | ⟨q', hq'⟩ <;>
                 (simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hq'
                  obtain ⟨i, hi, rfl, rfl⟩ := hq'
                  intro h; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
                  dsimp only at h1 h2; omega))
      int_nodup := List.nodup_nil
      glue_disj_bmap := by intro _ h; cases h
      glue_live := by intro _ h; cases h
      bmap_sides := by
        intro p hp
        simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hp
        rcases hp with (rfl | ⟨i, hi, rfl⟩) | ⟨k, hk, rfl⟩
        · refine ⟨by simp, ⟨hr, by simp [hkr]⟩,
            fun w hw ↦ by
              simp only [List.mem_singleton] at hw; subst hw; exact ⟨by simp, by simp [hne]⟩,
            .replicator l (ds.eraseIdx idx), by simp, by simp⟩
        · refine ⟨by simp, ⟨hr, by simp [hkr]; omega⟩,
            fun w hw ↦ by
              simp only [List.mem_singleton] at hw; subst hw
              exact ⟨by simp; omega, by simp [hne]⟩,
            .replicator l (ds.eraseIdx idx), by simp, by simp [hlen_er]; omega⟩
        · refine ⟨by simp, ⟨hr, by simp [hkr]; omega⟩,
            fun w hw ↦ by
              simp only [List.mem_singleton] at hw; subst hw
              exact ⟨by simp; omega, by simp [hne]⟩,
            .replicator l (ds.eraseIdx idx), by simp, by simp [hlen_er]; omega⟩
      int_sides := by intro _ h; cases h
      removed_covered := by
        rintro ⟨v, p⟩ hv ⟨_, hp⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hvr | hve
        · subst v
          simp only [hkr, AgentKind.numPorts_replicator] at hp
          by_cases h0 : p = 0
          · subst h0; exact Or.inr (Or.inr ⟨(base, 0), by simp⟩)
          · by_cases hlt : p < idx + 1
            · refine Or.inr (Or.inr ⟨(base, p), ?_⟩)
              simp only [List.mem_append, List.mem_map, List.mem_range]
              refine Or.inl (Or.inr ⟨p - 1, by omega, ?_⟩)
              simp only [Prod.mk.injEq]; exact ⟨⟨trivial, by omega⟩, ⟨trivial, by omega⟩⟩
            · by_cases heq : p = idx + 1
              · subst heq; exact Or.inl ⟨((r, idx + 1), (e, 0)), by simp, Or.inl rfl⟩
              · refine Or.inr (Or.inr ⟨(base, idx + 1 + (p - idx - 2)), ?_⟩)
                simp only [List.mem_append, List.mem_map, List.mem_range]
                refine Or.inr ⟨p - idx - 2, by omega, ?_⟩
                simp only [Prod.mk.injEq]; exact ⟨⟨trivial, by omega⟩, trivial⟩
        · subst v
          simp only [hke, AgentKind.numPorts_eraser] at hp
          have hp0 : p = 0 := by omega
          subst hp0; exact Or.inl ⟨((r, idx + 1), (e, 0)), by simp, Or.inr rfl⟩
      added_covered := by
        intro v k p hvk hp
        simp only [List.mem_singleton, Prod.mk.injEq] at hvk
        obtain ⟨hvb, hkv⟩ := hvk; subst v; subst k
        simp only [AgentKind.numPorts_replicator, hlen_er] at hp
        by_cases h0 : p = 0
        · subst h0; exact Or.inl ⟨(r, 0), by simp⟩
        · by_cases h1 : p ≤ idx
          · refine Or.inl ⟨(r, p), ?_⟩
            simp only [List.mem_append, List.mem_map, List.mem_range]
            refine Or.inl (Or.inr ⟨p - 1, by omega, ?_⟩)
            simp only [Prod.mk.injEq]; exact ⟨⟨trivial, by omega⟩, ⟨trivial, by omega⟩⟩
          · refine Or.inl ⟨(r, idx + 2 + (p - idx - 1)), ?_⟩
            simp only [List.mem_append, List.mem_map, List.mem_range]
            refine Or.inr ⟨p - idx - 1, by omega, ?_⟩
            simp only [Prod.mk.injEq]; exact ⟨trivial, ⟨trivial, by omega⟩⟩
    }

/-- Precondition for complete replicator decay (`main.tex:762`): replicator `r` has every auxiliary
port `(r, i + 1)` connected to a distinct eraser `eras[i]`, with fresh `base ∉ N.nodes`. -/
structure CompleteRepDecayValid {Var : Type u} (N : DeltaNet Var)
    (r : ℕ) (eras : List ℕ) (base l : ℕ) (ds : List ℤ) : Prop where
  /-- Replicator `r` is in the net. -/
  r_mem : r ∈ N.nodes
  /-- `r` has kind `.replicator l ds`. -/
  r_kind : N.kind r = .replicator l ds
  /-- Number of erasers matches the auxiliary arity `ds.length`. -/
  eras_len : eras.length = ds.length
  /-- The erasers are pairwise distinct. -/
  eras_nodup : eras.Nodup
  /-- Every eraser lies in `N.nodes` and has kind `.eraser`. -/
  eras_kind : ∀ e ∈ eras, e ∈ N.nodes ∧ N.kind e = .eraser
  /-- Every auxiliary port `(r, i + 1)` is wired to `(eras[i], 0)`. -/
  aux_wired : ∀ (i : ℕ) (hi : i < eras.length), N.mate (r, i + 1) = (eras[i], 0)
  /-- Replacement eraser ID `base` is fresh. -/
  base_fresh : base ∉ N.nodes

private theorem completeRepDecay_mate_r0_outside {Var : Type u} {N : DeltaNet Var}
    {r : ℕ} {eras : List ℕ} {base l : ℕ} {ds : List ℤ}
    (hv : CompleteRepDecayValid N r eras base l ds) :
    (N.mate (r, 0)).1 ∉ insert r eras.toFinset := by
  intro hmem
  have hlive := N.mate_live (r, 0) hv.r_mem (by simp [hv.r_kind])
  rcases Finset.mem_insert.1 hmem with hr0 | he0
  · have hne := N.mate_ne_self (r, 0) hv.r_mem (by simp [hv.r_kind])
    have hp_lt : (N.mate (r, 0)).2 < ds.length + 1 := by
      rw [hr0, hv.r_kind] at hlive; exact hlive.2
    have hp_pos : 0 < (N.mate (r, 0)).2 := by
      rcases Nat.eq_zero_or_pos (N.mate (r, 0)).2 with h0 | hp
      · exact False.elim (hne (Prod.ext hr0 h0))
      · exact hp
    let i := (N.mate (r, 0)).2 - 1
    have hi : i < eras.length := by rw [hv.eras_len]; omega
    have hpeq : N.mate (r, 0) = (r, i + 1) := Prod.ext hr0 (by omega)
    have h1 := congrArg N.mate hpeq
    rw [N.mate_involutive, hv.aux_wired i hi] at h1
    have hr_eq : r = eras[i] := (Prod.mk.inj h1).1
    have hke := (hv.eras_kind eras[i] (List.getElem_mem hi)).2
    rw [← hr_eq, hv.r_kind] at hke; cases hke
  · rw [List.mem_toFinset] at he0
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 he0
    have hke := (hv.eras_kind eras[i] (List.getElem_mem hi)).2
    have hp0 : (N.mate (r, 0)).2 = 0 := by
      rw [← hget, hke] at hlive
      have hlt : (N.mate (r, 0)).2 < 1 := hlive.2
      omega
    have hpeq : N.mate (r, 0) = (eras[i], 0) := Prod.ext hget.symm hp0
    have h1 := congrArg N.mate (hpeq.trans (hv.aux_wired i hi).symm)
    rw [N.mate_involutive, N.mate_involutive] at h1
    exact absurd (Prod.mk.inj h1).2 (by omega)

/-- Complete replicator decay (`main.tex:762`): replaces a replicator `r` whose auxiliary ports are
all connected to erasers `eras` by a single fresh eraser `base` wired to `N.mate (r, 0)`. -/
def completeRepDecayNet {Var : Type u} (N : DeltaNet Var)
    {r : ℕ} {eras : List ℕ} {base l : ℕ} {ds : List ℤ}
    (hv : CompleteRepDecayValid N r eras base l ds) : DeltaNet Var := by
  let S : Finset ℕ := insert r eras.toFinset
  let w : Port := N.mate (r, 0)
  have hw_out : w.1 ∉ S := completeRepDecay_mate_r0_outside hv
  have hw_live : w.1 ∈ N.nodes ∧ w.2 < (N.kind w.1).numPorts :=
    N.mate_live (r, 0) hv.r_mem (by simp [hv.r_kind])
  have hw_ne_b : w ≠ (base, 0) := fun h ↦ hv.base_fresh (by rw [h] at hw_live; exact hw_live.1)
  have hS_closed : ∀ p : Port, p.1 ∉ S → p ≠ w → (N.mate p).1 ∉ S := by
    intro p hpS hpw hmpS
    by_cases hpl : N.livePort p
    · have hml := N.mate_live p hpl.1 hpl.2
      rcases Finset.mem_insert.1 hmpS with hr0 | he0
      · rw [hr0, hv.r_kind] at hml
        by_cases h0 : (N.mate p).2 = 0
        · have hpeq : N.mate p = (r, 0) := Prod.ext hr0 h0
          have := congrArg N.mate hpeq
          rw [N.mate_involutive] at this
          exact hpw this
        · let i := (N.mate p).2 - 1
          have hi : i < eras.length := by
            rw [hv.eras_len]
            have hlt : (N.mate p).2 < ds.length + 1 := hml.2
            omega
          have hpeq : N.mate p = (r, i + 1) := Prod.ext hr0 (by omega)
          have h1 := congrArg N.mate hpeq
          rw [N.mate_involutive, hv.aux_wired i hi] at h1
          exact hpS (Finset.mem_insert_of_mem (List.mem_toFinset.2
            (by rw [congrArg Prod.fst h1]; exact List.getElem_mem hi)))
      · rw [List.mem_toFinset] at he0
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 he0
        have hke := (hv.eras_kind eras[i] (List.getElem_mem hi)).2
        have hp0 : (N.mate p).2 = 0 := by
          rw [← hget, hke] at hml
          have hlt : (N.mate p).2 < 1 := hml.2
          omega
        have hpeq : N.mate p = (eras[i], 0) := Prod.ext hget.symm hp0
        have h1 := congrArg N.mate (hpeq.trans (hv.aux_wired i hi).symm)
        rw [N.mate_involutive, N.mate_involutive] at h1
        exact hpS (by rw [congrArg Prod.fst h1]; exact Finset.mem_insert_self r _)
    · rw [N.mate_dead p hpl] at hmpS
      exact hpS hmpS
  let mate' : Port → Port := fun p ↦
    if p = (base, 0) then w
    else if p = w then (base, 0)
    else if p.1 ∈ S then p
    else N.mate p
  refine {
    nodes := (N.nodes \ S) ∪ {base}
    kind := fun v ↦ if v = base then .eraser else N.kind v
    mate := mate'
    loops := N.loops
    mate_involutive := fun p ↦ by
      dsimp only [mate']
      by_cases h1 : p = (base, 0)
      · subst h1; simp [hw_ne_b]
      · by_cases h2 : p = w
        · subst h2; simp [h1]
        · by_cases h3 : p.1 ∈ S
          · simp [h1, h2, h3]
          · have hmp_out : (N.mate p).1 ∉ S := hS_closed p h3 h2
            have hmp_b : N.mate p ≠ (base, 0) := by
              intro h
              by_cases hpl : N.livePort p
              · have hml := N.mate_live p hpl.1 hpl.2
                rw [h] at hml; exact hv.base_fresh hml.1
              · rw [N.mate_dead p hpl] at h; exact h1 h
            have hmp_w : N.mate p ≠ w := fun h ↦
              h3 (by
                have h1' := congrArg N.mate h
                rw [N.mate_involutive] at h1'
                change p = N.mate (N.mate (r, 0)) at h1'
                rw [N.mate_involutive] at h1'
                rw [h1']; exact Finset.mem_insert_self r _)
            simp [h1, h2, h3, hmp_b, hmp_w, hmp_out, N.mate_involutive]
    mate_ne_self := fun p hp hj ↦ by
      dsimp only [mate']
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hp
      rcases hp with ⟨hpN, hpS⟩ | hpb
      · have hne_b : p.1 ≠ base := fun h ↦ hv.base_fresh (h ▸ hpN)
        simp only [hne_b, ↓reduceIte] at hj
        have hpb' : p ≠ (base, 0) := fun h ↦ hne_b (congrArg Prod.fst h)
        simp only [hpb', ↓reduceIte]
        by_cases hpw : p = w
        · subst hpw; simp [hw_ne_b.symm]
        · simp only [hpw, hpS, ↓reduceIte]
          exact N.mate_ne_self p hpN hj
      · simp only [hpb, ↓reduceIte, AgentKind.numPorts_eraser] at hj
        have hp0 : p = (base, 0) := Prod.ext hpb (by omega)
        subst hp0; simp [hw_ne_b]
    mate_live := fun p hp hj ↦ by
      dsimp only [mate']
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hp
      rcases hp with ⟨hpN, hpS⟩ | hpb
      · have hne_b : p.1 ≠ base := fun h ↦ hv.base_fresh (h ▸ hpN)
        simp only [hne_b, ↓reduceIte] at hj
        have hpb' : p ≠ (base, 0) := fun h ↦ hne_b (congrArg Prod.fst h)
        simp only [hpb', ↓reduceIte]
        by_cases hpw : p = w
        · simp [hpw]
        · simp only [hpw, hpS, ↓reduceIte]
          have hml := N.mate_live p hpN hj
          have hne_mb : (N.mate p).1 ≠ base := fun h ↦ hv.base_fresh (h ▸ hml.1)
          exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hml.1, hS_closed p hpS hpw⟩),
            by simp [hne_mb, hml.2]⟩
      · simp only [hpb, ↓reduceIte, AgentKind.numPorts_eraser] at hj
        have hp0 : p = (base, 0) := Prod.ext hpb (by omega)
        subst hp0
        simp only [↓reduceIte]
        have hne_wb : w.1 ≠ base := fun h ↦ hv.base_fresh (h ▸ hw_live.1)
        exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hw_live.1, hw_out⟩),
          by simp [hne_wb, hw_live.2]⟩
    mate_dead := fun p hdead ↦ by
      dsimp only [mate']
      by_cases h1 : p = (base, 0)
      · exact False.elim (hdead ⟨by simp [h1], by simp [h1]⟩)
      · by_cases h2 : p = w
        · have hne_wb : w.1 ≠ base := fun h ↦ hv.base_fresh (h ▸ hw_live.1)
          exact False.elim (hdead ⟨Finset.mem_union_left _ (Finset.mem_sdiff.2
            ⟨by rw [h2]; exact hw_live.1, by rw [h2]; exact hw_out⟩),
            by simp [h2, hne_wb, hw_live.2]⟩)
        · by_cases h3 : p.1 ∈ S
          · simp [h1, h2, h3]
          · simp only [h1, h2, h3, ↓reduceIte]
            refine N.mate_dead p fun ⟨hpN, hj⟩ ↦ ?_
            have hne_b : p.1 ≠ base := fun h ↦ hv.base_fresh (h ▸ hpN)
            exact hdead ⟨Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hpN, h3⟩),
              by simp [hne_b, hj]⟩
  }

/-- `completeRepDecayNet` preserves `InSystem .K` (and any system permitting `.eraser`). -/
theorem inSystem_completeRepDecayNet {Var : Type u} {S : Calculus} {N : DeltaNet Var}
    {r : ℕ} {eras : List ℕ} {base l : ℕ} {ds : List ℤ}
    (hv : CompleteRepDecayValid N r eras base l ds)
    (hsys : InSystem S N) (hera : S = .A ∨ S = .K) :
    InSystem S (completeRepDecayNet N hv) := by
  intro v hvN
  change v ∈ (N.nodes \ insert r eras.toFinset) ∪ {base} at hvN
  change InSystemKind S (if v = base then .eraser else N.kind v)
  rcases Finset.mem_union.1 hvN with h1 | h2
  · have hv' : v ∈ N.nodes := (Finset.mem_sdiff.1 h1).1
    have hne : v ≠ base := fun h ↦ hv.base_fresh (h ▸ hv')
    simp only [hne, ↓reduceIte]; exact hsys v hv'
  · rw [Finset.mem_singleton.1 h2]; simp [inSystemKind_eraser_iff, hera]

/-- `completeRepDecayNet` preserves the set of root nodes verbatim. -/
theorem rootNodes_completeRepDecayNet {Var : Type u} {N : DeltaNet Var}
    {r : ℕ} {eras : List ℕ} {base l : ℕ} {ds : List ℤ}
    (hv : CompleteRepDecayValid N r eras base l ds) :
    (completeRepDecayNet N hv).rootNodes = N.rootNodes := by
  ext v
  simp only [DeltaNet.mem_rootNodes]
  change (v ∈ (N.nodes \ insert r eras.toFinset) ∪ {base} ∧
      (if v = base then AgentKind.eraser else N.kind v).isRoot = true) ↔
    (v ∈ N.nodes ∧ (N.kind v).isRoot = true)
  constructor
  · rintro ⟨hvU, hroot⟩
    rcases Finset.mem_union.1 hvU with h1 | h2
    · have hvN := (Finset.mem_sdiff.1 h1).1
      have hne : v ≠ base := fun h ↦ hv.base_fresh (h ▸ hvN)
      simp only [hne, ↓reduceIte] at hroot
      exact ⟨hvN, hroot⟩
    · rw [Finset.mem_singleton.1 h2] at hroot
      simp at hroot
  · rintro ⟨hvN, hroot⟩
    have hne : v ≠ base := fun h ↦ hv.base_fresh (h ▸ hvN)
    have hnotS : v ∉ insert r eras.toFinset := by
      intro hmem
      rcases Finset.mem_insert.1 hmem with rfl | he
      · rw [hv.r_kind] at hroot; simp at hroot
      · rw [(hv.eras_kind v (List.mem_toFinset.1 he)).2] at hroot; simp at hroot
    exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hvN, hnotS⟩), by simp [hne, hroot]⟩

/-! ### Repair Rules: Free-Variable Replication and 1-Port Delta-0 Replicator Elimination -/

/-- Free-variable replication repair rule: when a free-variable node `fv` (`.fvar x`) is wired to
the principal port `(r, 0)` of a replicator `r` (`.replicator l ds`), both are removed and
replaced by `ds.length` fresh copies of `.fvar x` at `base + i`. -/
@[expose] def fvRepSpec {Var : Type u} (fv r base : ℕ) (x : Var) (ds : List ℤ) : LocalSpec Var where
  removed := {fv, r}
  unwireEdges := [((fv, 0), (r, 0))]
  gluePairs := []
  addedNodes := (List.range ds.length).map fun i ↦ (base + i, .fvar x)
  boundaryMap := (List.range ds.length).map fun i ↦ ((r, i + 1), (base + i, 0))
  internalWires := []

/-- Validity of `fvRepSpec`. -/
theorem validSpec_fvRepSpec {Var : Type u} {N : DeltaNet Var} {fv r base l : ℕ} {x : Var}
    {ds : List ℤ}
    (hfv : fv ∈ N.nodes) (hr : r ∈ N.nodes) (hne : fv ≠ r)
    (hkfv : N.kind fv = .fvar x) (hkr : N.kind r = .replicator l ds)
    (hm : N.mate (fv, 0) = (r, 0))
    (hfresh : ∀ k < ds.length, base + k ∉ N.nodes) :
    ValidSpec N (fvRepSpec fv r base x ds) := by
  refine {
    removed_sub := by
      intro v hv; simp only [fvRepSpec, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    added_fresh := by
      intro p hp
      simp only [fvRepSpec, List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp; exact hfresh i hi
    added_nodup := by
      simp only [fvRepSpec, List.map_map]
      exact List.nodup_range.map (fun _ _ h ↦ by dsimp only [Function.comp_apply] at h; omega)
    unwire_single := ⟨(fv, 0), (r, 0), rfl, by simp [fvRepSpec], by simp [fvRepSpec],
      ⟨hfv, by simp [hkfv]⟩, hm⟩
    glue_nodup := List.nodup_nil
    bmap_nodup := pairPorts_map_nodup
      (fun _ _ _ _ h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega)
      (fun _ _ _ _ h ↦ by have := congrArg Prod.fst h; dsimp only at this; omega)
      (fun _ _ j hj h ↦ by
        have hfst : r = base + j := congrArg Prod.fst h
        exact hfresh j hj (hfst ▸ hr))
    int_nodup := List.nodup_nil
    glue_disj_bmap := by intro _ h; cases h
    glue_live := by intro _ h; cases h
    bmap_sides := by
      intro p hp
      simp only [fvRepSpec, List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      refine ⟨by simp [fvRepSpec], ⟨hr, by simp [hkr]; omega⟩,
        fun e he ↦ by
          simp only [fvRepSpec, List.mem_singleton] at he; subst he
          exact ⟨by simp [hne.symm], by simp⟩,
        .fvar x, by simp [fvRepSpec, hi], by simp⟩
    int_sides := by intro _ h; cases h
    removed_covered := by
      rintro ⟨v, p⟩ hv ⟨_, hp⟩
      simp only [fvRepSpec, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hvfv | hvr
      · subst v
        simp only [hkfv, AgentKind.numPorts_fvar] at hp
        have hp0 : p = 0 := by omega
        subst hp0; exact Or.inl ⟨((fv, 0), (r, 0)), by simp [fvRepSpec], Or.inl rfl⟩
      · subst v
        simp only [hkr, AgentKind.numPorts_replicator] at hp
        match p with
        | 0 => exact Or.inl ⟨((fv, 0), (r, 0)), by simp [fvRepSpec], Or.inr rfl⟩
        | i + 1 =>
          exact Or.inr (Or.inr ⟨(base + i, 0), by
            simp only [fvRepSpec, List.mem_map, List.mem_range]; exact ⟨i, by omega, rfl⟩⟩)
    added_covered := by
      intro v k p hvk hp
      simp only [fvRepSpec, List.mem_map, List.mem_range, Prod.mk.injEq] at hvk
      obtain ⟨i, hi, rfl, rfl⟩ := hvk
      simp only [AgentKind.numPorts_fvar] at hp
      have hp0 : p = 0 := by omega
      subst hp0
      exact Or.inl ⟨(r, i + 1), by
        simp only [fvRepSpec, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩⟩
  }

/-- Repair rule for eliminating a 1-port delta-0 replicator `r` (`.replicator l [0]`): deletes `r`
and glues ports `(r, 0)` and `(r, 1)` into a direct wire via `glueOne`. -/
def elimUnitZeroRepNet {Var : Type u} (N : DeltaNet Var) {r l : ℕ}
    (hr : r ∈ N.nodes) (hkr : N.kind r = .replicator l [0]) : DeltaNet Var := by
  let S : Finset Port := N.nodes.biUnion fun v ↦ (Finset.range (N.kind v).numPorts).image (v, ·)
  have hwS : IsWiring S N.mate := by
    have hmem : ∀ p : Port, p ∈ S ↔ p.1 ∈ N.nodes ∧ p.2 < (N.kind p.1).numPorts := by
      intro ⟨v, j⟩
      simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨w, hw, k, hk, rfl, rfl⟩; exact ⟨hw, hk⟩
      · rintro ⟨hv, hj⟩; exact ⟨v, hv, j, hj, rfl, rfl⟩
    refine ⟨N.mate_involutive, fun p hp ↦ ?_, fun p hp ↦ N.mate_dead p fun hlive ↦
      hp ((hmem p).2 hlive)⟩
    obtain ⟨h1, h2⟩ := (hmem p).1 hp
    exact ⟨N.mate_ne_self p h1 h2, (hmem (N.mate p)).2 (N.mate_live p h1 h2)⟩
  have hp0 : (r, 0) ∈ S := by
    simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    exact ⟨r, hr, 0, by simp [hkr], rfl⟩
  have hp1 : (r, 1) ∈ S := by
    simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    exact ⟨r, hr, 1, by simp [hkr], rfl⟩
  have hwg := isWiring_glueOne (l := N.loops) hwS hp0 hp1 (by simp)
  have hS_er : ∀ p : Port,
      p ∈ (S.erase (r, 0)).erase (r, 1) ↔
        p.1 ∈ N.nodes.erase r ∧ p.2 < (N.kind p.1).numPorts := by
    intro ⟨v, j⟩
    simp only [S, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq, ne_eq]
    constructor
    · rintro ⟨h1, h0, w, hw, k, hk, rfl, rfl⟩
      refine ⟨⟨?_, hw⟩, hk⟩
      intro hvr; subst hvr
      simp only [hkr, AgentKind.numPorts_replicator, List.length_cons, List.length_nil] at hk
      omega
    · rintro ⟨⟨hvr, hv⟩, hj⟩
      exact ⟨fun h ↦ hvr h.1, fun h ↦ hvr h.1, v, hv, j, hj, rfl, rfl⟩
  refine {
    nodes := N.nodes.erase r
    kind := N.kind
    mate := (glueOne (r, 0) (r, 1) (N.mate, N.loops)).1
    loops := (glueOne (r, 0) (r, 1) (N.mate, N.loops)).2
    mate_involutive := hwg.1
    mate_ne_self := fun p h1 h2 ↦ (hwg.2.1 p ((hS_er p).2 ⟨h1, h2⟩)).1
    mate_live := fun p h1 h2 ↦ (hS_er _).1 (hwg.2.1 p ((hS_er p).2 ⟨h1, h2⟩)).2
    mate_dead := fun p hdead ↦ hwg.2.2 p fun hp ↦ hdead ((hS_er p).1 hp)
  }

/-- Node set of `elimUnitZeroRepNet`. -/
theorem elimUnitZeroRepNet_nodes {Var : Type u} (N : DeltaNet Var) {r l : ℕ}
    (hr : r ∈ N.nodes) (hkr : N.kind r = .replicator l [0]) :
    (elimUnitZeroRepNet N hr hkr).nodes = N.nodes.erase r := by rfl

/-- Node kinds of `elimUnitZeroRepNet`. -/
theorem elimUnitZeroRepNet_kind {Var : Type u} (N : DeltaNet Var) {r l : ℕ}
    (hr : r ∈ N.nodes) (hkr : N.kind r = .replicator l [0]) (v : ℕ) :
    (elimUnitZeroRepNet N hr hkr).kind v = N.kind v := by rfl

/-- Wiring map of `elimUnitZeroRepNet`. -/
theorem elimUnitZeroRepNet_mate {Var : Type u} (N : DeltaNet Var) {r l : ℕ}
    (hr : r ∈ N.nodes) (hkr : N.kind r = .replicator l [0]) (p : Port) :
    (elimUnitZeroRepNet N hr hkr).mate p = (glueOne (r, 0) (r, 1) (N.mate, N.loops)).1 p := by rfl

/-- Closed-loop count of `elimUnitZeroRepNet`. -/
theorem elimUnitZeroRepNet_loops {Var : Type u} (N : DeltaNet Var) {r l : ℕ}
    (hr : r ∈ N.nodes) (hkr : N.kind r = .replicator l [0]) :
    (elimUnitZeroRepNet N hr hkr).loops = (glueOne (r, 0) (r, 1) (N.mate, N.loops)).2 := by rfl

/-- `elimUnitZeroRepNet` preserves `InSystem S`. -/
theorem inSystem_elimUnitZeroRepNet {Var : Type u} {S : Calculus} {N : DeltaNet Var} {r l : ℕ}
    (hr : r ∈ N.nodes) (hkr : N.kind r = .replicator l [0]) (hsys : InSystem S N) :
    InSystem S (elimUnitZeroRepNet N hr hkr) :=
  fun v hv ↦ hsys v (Finset.mem_of_mem_erase hv)

/-- `elimUnitZeroRepNet` preserves the set of root nodes verbatim. -/
theorem rootNodes_elimUnitZeroRepNet {Var : Type u} {N : DeltaNet Var} {r l : ℕ}
    (hr : r ∈ N.nodes) (hkr : N.kind r = .replicator l [0]) :
    (elimUnitZeroRepNet N hr hkr).rootNodes = N.rootNodes := by
  ext v
  simp only [DeltaNet.mem_rootNodes]
  change (v ∈ N.nodes.erase r ∧ (N.kind v).isRoot = true) ↔ (v ∈ N.nodes ∧ (N.kind v).isRoot = true)
  constructor
  · rintro ⟨hv, hr'⟩; exact ⟨Finset.mem_of_mem_erase hv, hr'⟩
  · rintro ⟨hv, hr'⟩
    refine ⟨Finset.mem_erase.2 ⟨?_, hv⟩, hr'⟩
    intro h; subst h; rw [hkr] at hr'; simp at hr'

section ReplicatorRulesAPI

/-- Explicit splice formula for `mergedDeltas`. -/
theorem mergedDeltas_eval (dA : List ℤ) (idx : ℕ) (dB : List ℤ) :
    mergedDeltas dA idx dB =
      dA.take idx ++ dB.map (fun dj ↦ dA.getD idx 0 + dj) ++ dA.drop (idx + 1) := rfl

/-- Added nodes of `auxFanRepSpec`. -/
@[simp] theorem auxFanRepSpec_addedNodes {Var : Type u} (f r base l : ℕ) (ds : List ℤ) :
    (auxFanRepSpec (Var := Var) f r base l ds).addedNodes =
      [(base, .replicator l ds), (base + 1, .replicator l ds)] ++
        (List.range ds.length).map fun i ↦ (base + 2 + i, .fan) := rfl

/-- Removed nodes of `unpairedRepMergeSpec`. -/
@[simp] theorem unpairedRepMergeSpec_removed {Var : Type u}
    (a b idx base lA : ℕ) (dA dB : List ℤ) :
    (unpairedRepMergeSpec (Var := Var) a b idx base lA dA dB).removed = {a, b} := rfl

/-- Unwired edges of `unpairedRepMergeSpec`. -/
@[simp] theorem unpairedRepMergeSpec_unwireEdges {Var : Type u}
    (a b idx base lA : ℕ) (dA dB : List ℤ) :
    (unpairedRepMergeSpec (Var := Var) a b idx base lA dA dB).unwireEdges =
      [((a, idx + 1), (b, 0))] := rfl

/-- Glued pairs of `unpairedRepMergeSpec`. -/
@[simp] theorem unpairedRepMergeSpec_gluePairs {Var : Type u}
    (a b idx base lA : ℕ) (dA dB : List ℤ) :
    (unpairedRepMergeSpec (Var := Var) a b idx base lA dA dB).gluePairs = [] := rfl

/-- Added nodes of `unpairedRepMergeSpec`. -/
@[simp] theorem unpairedRepMergeSpec_addedNodes {Var : Type u}
    (a b idx base lA : ℕ) (dA dB : List ℤ) :
    (unpairedRepMergeSpec (Var := Var) a b idx base lA dA dB).addedNodes =
      [(base, .replicator lA (mergedDeltas dA idx dB))] := rfl

/-- Boundary port map of `unpairedRepMergeSpec`. -/
@[simp] theorem unpairedRepMergeSpec_boundaryMap {Var : Type u}
    (a b idx base lA : ℕ) (dA dB : List ℤ) :
    (unpairedRepMergeSpec (Var := Var) a b idx base lA dA dB).boundaryMap =
      [((a, 0), (base, 0))] ++
        ((List.range idx).map fun i ↦ ((a, i + 1), (base, i + 1))) ++
        ((List.range dB.length).map fun j ↦ ((b, j + 1), (base, idx + j + 1))) ++
        ((List.range (dA.length - idx - 1)).map fun k ↦
          ((a, idx + 2 + k), (base, idx + dB.length + 1 + k))) := rfl

/-- Internal wires of `unpairedRepMergeSpec`. -/
@[simp] theorem unpairedRepMergeSpec_internalWires {Var : Type u}
    (a b idx base lA : ℕ) (dA dB : List ℤ) :
    (unpairedRepMergeSpec (Var := Var) a b idx base lA dA dB).internalWires = [] := rfl

/-- Added nodes of `partialRepDecaySpec`. -/
theorem partialRepDecaySpec_addedNodes {Var : Type u} (r e idx base l : ℕ) (ds : List ℤ) :
    (partialRepDecaySpec (Var := Var) r e idx base l ds).addedNodes =
      if ds.eraseIdx idx = [0] then []
      else [(base, .replicator l (ds.eraseIdx idx))] := by
  unfold partialRepDecaySpec; split_ifs <;> rfl

/-- Removed nodes of `fvRepSpec`. -/
@[simp] theorem fvRepSpec_removed {Var : Type u} (fv r base : ℕ) (x : Var) (ds : List ℤ) :
    (fvRepSpec fv r base x ds).removed = {fv, r} := rfl

/-- Unwired edges of `fvRepSpec`. -/
@[simp] theorem fvRepSpec_unwireEdges {Var : Type u} (fv r base : ℕ) (x : Var) (ds : List ℤ) :
    (fvRepSpec fv r base x ds).unwireEdges = [((fv, 0), (r, 0))] := rfl

/-- Glued pairs of `fvRepSpec`. -/
@[simp] theorem fvRepSpec_gluePairs {Var : Type u} (fv r base : ℕ) (x : Var) (ds : List ℤ) :
    (fvRepSpec fv r base x ds).gluePairs = [] := rfl

/-- Added nodes of `fvRepSpec`. -/
@[simp] theorem fvRepSpec_addedNodes {Var : Type u} (fv r base : ℕ) (x : Var) (ds : List ℤ) :
    (fvRepSpec fv r base x ds).addedNodes =
      (List.range ds.length).map fun i ↦ (base + i, .fvar x) := rfl

/-- Boundary port map of `fvRepSpec`. -/
@[simp] theorem fvRepSpec_boundaryMap {Var : Type u} (fv r base : ℕ) (x : Var) (ds : List ℤ) :
    (fvRepSpec fv r base x ds).boundaryMap =
      (List.range ds.length).map fun i ↦ ((r, i + 1), (base + i, 0)) := rfl

/-- Internal wires of `fvRepSpec`. -/
@[simp] theorem fvRepSpec_internalWires {Var : Type u} (fv r base : ℕ) (x : Var) (ds : List ℤ) :
    (fvRepSpec fv r base x ds).internalWires = [] := rfl

end ReplicatorRulesAPI

end Papers.arxiv_2505_20314

end
