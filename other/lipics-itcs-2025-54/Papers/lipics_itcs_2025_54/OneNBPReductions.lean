module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.ETHLowerBounds
public import CslibFrontier.Computability.BranchingProgram.ReadOnceParity
import CslibFrontier.Foundations.Data.List.Filter
import Mathlib.Data.Finset.Card

/-!
# `1-NBP` Reductions for Total and Partial `𝒞-MCSP` (`[6, Theorems 4 & 6]`)

This module formalizes the `1-NBP` (`Cslib.BranchingPrograms.NBP.IsReadOnce`) reduction components
used in Corollaries 4 & 27 of `lipics-itcs-2025-54`:

* `totalToPartialNBP` (`[6, Theorem 6]`): any `1-NBP` over `Bool` deciding `TotalClassMCSP hasSize`
  at `(m, s)` yields a `1-NBP` over `Option Bool` deciding `PartialClassMCSP hasSize` at `(m, s)`
  with the same node count and twice as many contacts.
* `ilangoNBP` (`[6, Theorem 4]`): for `n ≥ 2`, any `1-NBP` over `Option Bool` deciding
  `PartialClassMCSP hasSize` at `(6 * n, 6 * n)` (when `CollapsesToOaBP hasSize`) yields a `1-NBP`
  over `Bool` deciding `(n × n)`-BPIS (`BipartitePermutationIndependentSet`) on edge-indicator
  inputs `BPISEdge n → Bool`, with at most the same number of nodes and contacts.
* Path/walk splitting lemmas (`NBPPath`, `NBPMidWalk`, `split_nbpPath`, `hasContactOut`) used in
  `OneNBPLowerBound.lean` to prove the unconditional `1-NBP` lower bound for `(n × n)`-BPIS.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib Cslib.BranchingPrograms Cslib.Circuits.Boolean Cslib.Complexity Cslib.PartialMCSP

public section

/-! ### `[6, Theorem 6]`: Total `1-NBP` to Partial `1-NBP` -/

/-- Lift a `Bool`-alphabet wire of an `NBP` to an `Option Bool`-alphabet wire list, mapping each
contact `(i, b)` to both `(i, some b)` and `(i, none)`. -/
@[expose] def totalToPartialWire {ι : Type*} {n : ℕ} (w : NBP.Wire ι Bool n) :
    List (NBP.Wire ι (Option Bool) n) :=
  match w.label with
  | none => [⟨w.head, none⟩]
  | some (i, b) => [⟨w.head, some (i, some b)⟩, ⟨w.head, some (i, none)⟩]

/-- Lift a total-input `NBP` over `Bool` to a partial-input `NBP` over `Option Bool`. -/
@[expose] def totalToPartialNBP {ι : Type*} :
    {n : ℕ} → NBP ι Bool n → NBP ι (Option Bool) n
  | _, .target => .target
  | _, .node P wires => .node (totalToPartialNBP P) (wires.flatMap totalToPartialWire)

theorem size_totalToPartialNBP {ι : Type*} :
    ∀ {n : ℕ} (P : NBP ι Bool n), (totalToPartialNBP P).size = 2 * P.size
  | _, .target => rfl
  | _, .node P wires => by
    rw [totalToPartialNBP, NBP.size, NBP.size, size_totalToPartialNBP P]
    have hwires :
        (wires.flatMap totalToPartialWire).countP (·.label.isSome) =
          2 * wires.countP (·.label.isSome) := by
      induction wires with
      | nil => rfl
      | cons w ws ih =>
        obtain ⟨hd, _ | ⟨i, b⟩⟩ := w <;>
          simp [totalToPartialWire, List.flatMap_cons, ih]
        omega
    rw [hwires]
    omega

private def LiftTest {ι : Type*} (p : ι × Bool) (q : ι × Option Bool) : Prop :=
  q.1 = p.1 ∧ (q.2 = some p.2 ∨ q.2 = none)

private theorem forall2_getElem {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      ∀ {j : ℕ} (h₁ : j < l₁.length) (h₂ : j < l₂.length), R l₁[j] l₂[j]
  | [], [], .nil, j, h₁, _ => absurd h₁ (Nat.not_lt_zero j)
  | _ :: _, _ :: _, .cons hr _, 0, _, _ => hr
  | _ :: _, _ :: _, .cons _ hrel, _ + 1, h₁, h₂ =>
    forall2_getElem hrel (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

private theorem forall2_append {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ l₁' : List α} {l₂ l₂' : List β},
      List.Forall₂ R l₁ l₂ → List.Forall₂ R l₁' l₂' → List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂')
  | [], _, [], _, .nil, h₂ => h₂
  | _ :: _, _, _ :: _, _, .cons h h₁, h₂ => .cons h (forall2_append h₁ h₂)

private theorem liftTest_rel {ι : Type*} {n : ℕ}
    {w : NBP.Wire ι Bool n} {w' : NBP.Wire ι (Option Bool) n}
    (hw' : w' ∈ totalToPartialWire w) :
    w'.head = w.head ∧ List.Forall₂ LiftTest w.label.toList w'.label.toList := by
  obtain ⟨hd, _ | ⟨i, b⟩⟩ := w <;> simp only [totalToPartialWire, List.mem_cons,
    List.not_mem_nil, or_false] at hw'
  · subst hw'; exact ⟨rfl, .nil⟩
  · rcases hw' with rfl | rfl
    · exact ⟨rfl, .cons ⟨rfl, .inl rfl⟩ .nil⟩
    · exact ⟨rfl, .cons ⟨rfl, .inr rfl⟩ .nil⟩

private theorem mem_tests_totalToPartialNBP_mp {ι : Type*} :
    ∀ {n : ℕ} (P : NBP ι Bool n) (v : Fin n) {l' : List (ι × Option Bool)},
      l' ∈ (totalToPartialNBP P).tests v →
        ∃ l ∈ P.tests v, List.Forall₂ LiftTest l l'
  | _, .target, _, _, h => by
    simp only [totalToPartialNBP, NBP.tests, List.mem_singleton] at h
    subst h
    exact ⟨[], by simp [NBP.tests], .nil⟩
  | _, .node P wires, v, l', h => by
    induction v using Fin.lastCases with
    | last =>
      rw [totalToPartialNBP, NBP.tests_node_last] at h
      simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨w', ⟨w, hw, hw'_mem⟩, r', hr', rfl⟩ := h
      obtain ⟨hhd, hwt⟩ := liftTest_rel hw'_mem
      rw [hhd] at hr'
      obtain ⟨r, hr, hrel⟩ := mem_tests_totalToPartialNBP_mp P w.head hr'
      refine ⟨w.label.toList ++ r, ?_, forall2_append hwt hrel⟩
      rw [NBP.tests_node_last]
      exact List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨r, hr, rfl⟩⟩
    | cast u =>
      rw [totalToPartialNBP, NBP.tests_node_castSucc] at h
      obtain ⟨l, hl, hrel⟩ := mem_tests_totalToPartialNBP_mp P u h
      exact ⟨l, by simpa only [NBP.tests_node_castSucc] using hl, hrel⟩

private theorem exists_mem_tests_totalToPartialNBP {ι : Type*} :
    ∀ {n : ℕ} (P : NBP ι Bool n) (v : Fin n) {l : List (ι × Bool)},
      l ∈ P.tests v → ∀ (T : ι → Option Bool),
      (∀ p ∈ l, T p.1 = some p.2 ∨ T p.1 = none) →
      ∃ l' ∈ (totalToPartialNBP P).tests v,
        (l'.all fun q => T q.1 = q.2) = true
  | _, .target, _, _, hl, _, _ => by
    simp only [NBP.tests, List.mem_singleton] at hl
    subst hl
    exact ⟨[], by simp [totalToPartialNBP, NBP.tests], rfl⟩
  | _, .node P wires, v, l, hl, T, hpass => by
    induction v using Fin.lastCases with
    | last =>
      rw [NBP.tests_node_last] at hl
      simp only [List.mem_flatMap, List.mem_map] at hl
      obtain ⟨w, hw, r, hr, rfl⟩ := hl
      have hpass_r : ∀ p ∈ r, T p.1 = some p.2 ∨ T p.1 = none :=
        fun p hp => hpass p (List.mem_append_right _ hp)
      obtain ⟨r', hr', hpass_r'⟩ := exists_mem_tests_totalToPartialNBP P w.head hr T hpass_r
      have hstep : ∃ w' ∈ totalToPartialWire w,
          w'.head = w.head ∧ (w'.label.toList.all fun q => T q.1 = q.2) = true := by
        obtain ⟨hd, _ | ⟨i, b⟩⟩ := w
        · exact ⟨⟨hd, none⟩, by simp [totalToPartialWire], rfl, rfl⟩
        · have hi := hpass (i, b) (by simp)
          rcases hi with hi | hi
          · exact ⟨⟨hd, some (i, some b)⟩, by simp [totalToPartialWire], rfl, by simp [hi]⟩
          · exact ⟨⟨hd, some (i, none)⟩, by simp [totalToPartialWire], rfl, by simp [hi]⟩
      obtain ⟨w', hw'_mem, hhd, hw'_pass⟩ := hstep
      refine ⟨w'.label.toList ++ r', ?_, ?_⟩
      · rw [totalToPartialNBP, NBP.tests_node_last]
        exact List.mem_flatMap.2 ⟨w', List.mem_flatMap.2 ⟨w, hw, hw'_mem⟩,
          List.mem_map.2 ⟨r', hhd ▸ hr', rfl⟩⟩
      · simp [List.all_append, hw'_pass, hpass_r']
    | cast u =>
      rw [NBP.tests_node_castSucc] at hl
      obtain ⟨l', hl', hpass'⟩ := exists_mem_tests_totalToPartialNBP P u hl T hpass
      exact ⟨l', by simpa only [totalToPartialNBP, NBP.tests_node_castSucc] using hl', hpass'⟩

private theorem map_fst_eq_of_forall2_liftTest {ι : Type*} :
    ∀ {l : List (ι × Bool)} {l' : List (ι × Option Bool)},
      List.Forall₂ LiftTest l l' → l'.map Prod.fst = l.map Prod.fst
  | _, _, .nil => rfl
  | _ :: _, _ :: _, .cons h hrel => by
    simp only [List.map_cons, h.1, map_fst_eq_of_forall2_liftTest hrel]

theorem isReadOnce_totalToPartialNBP {ι : Type*} {n : ℕ} {P : NBP ι Bool n}
    (hro : P.IsReadOnce) : (totalToPartialNBP P).IsReadOnce := by
  intro l' hl'
  cases P with
  | target =>
    simp only [totalToPartialNBP, NBP.routes, List.mem_singleton] at hl'
    subst hl'
    simp
  | node P wires =>
    rw [totalToPartialNBP, NBP.routes_node] at hl'
    rw [← totalToPartialNBP] at hl'
    obtain ⟨l, hl, hrel⟩ := mem_tests_totalToPartialNBP_mp (P.node wires) (Fin.last _) hl'
    rw [map_fst_eq_of_forall2_liftTest hrel]
    exact hro l (by rw [NBP.routes_node]; exact hl)

private theorem completion_from_liftTest {ι : Type*}
    (l : List (ι × Bool)) (l' : List (ι × Option Bool))
    (hrel : List.Forall₂ LiftTest l l') (hnodup : (l.map Prod.fst).Nodup)
    (T : ι → Option Bool) (hpass : ∀ q ∈ l', T q.1 = q.2) :
    ∃ x : ι → Bool, (∀ i b, T i = some b → x i = b) ∧ ∀ p ∈ l, x p.1 = p.2 := by
  classical
  let x : ι → Bool := fun i =>
    if h : ∃ b, (i, b) ∈ l then Classical.choose h else (T i).getD false
  refine ⟨x, ?_, ?_⟩
  · intro i b hTb
    dsimp only [x]
    split_ifs with h
    · have hc : (i, Classical.choose h) ∈ l := Classical.choose_spec h
      obtain ⟨j, hj, hlt⟩ := List.mem_iff_getElem.1 hc
      have hj' : j < l'.length := hrel.length_eq ▸ hj
      have hrelj := forall2_getElem hrel hj hj'
      have hmem' : l'[j] ∈ l' := List.getElem_mem hj'
      have hT := hpass l'[j] hmem'
      rw [hrelj.1, hlt, hTb] at hT
      have h2 := hrelj.2
      rw [hlt] at h2
      rcases h2 with hsome | hnone
      · exact Option.some.inj (hT.trans hsome).symm
      · simp [hnone] at hT
    · simp [hTb]
  · intro ⟨i, b⟩ hib
    dsimp only [x]
    split_ifs with hex
    · have hc : (i, Classical.choose hex) ∈ l := Classical.choose_spec hex
      obtain ⟨j₁, hj₁, hj₁eq⟩ := List.mem_iff_getElem.1 hc
      obtain ⟨j₂, hj₂, hj₂eq⟩ := List.mem_iff_getElem.1 hib
      have hidx : (⟨j₁, by simpa using hj₁⟩ : Fin (l.map Prod.fst).length) =
          ⟨j₂, by simpa using hj₂⟩ := by
        apply (List.nodup_iff_injective_get.1 hnodup)
        simp [List.get_eq_getElem, hj₁eq, hj₂eq]
      have hj_eq : j₁ = j₂ := congrArg Fin.val hidx
      subst hj_eq
      have heq := hj₁eq.symm.trans hj₂eq
      exact congrArg Prod.snd heq
    · exact absurd ⟨b, hib⟩ hex

theorem accepts_totalToPartialNBP_iff {ι : Type*} {n : ℕ}
    {P : NBP ι Bool n} (hro : P.IsReadOnce) (T : ι → Option Bool) :
    (totalToPartialNBP P).Accepts T ↔
      ∃ x : ι → Bool, (∀ i b, T i = some b → x i = b) ∧ P.Accepts x := by
  cases P with
  | target =>
    simp only [totalToPartialNBP, NBP.Accepts, NBP.pathCount, ne_eq, Nat.one_ne_zero,
      not_false_eq_true, true_iff]
    exact ⟨fun i => (T i).getD false, fun i b h => by simp [h], by decide⟩
  | node P wires =>
    simp only [NBP.Accepts, NBP.pathCount_eq_countP, ne_eq, List.countP_eq_zero,
      Bool.not_eq_true, not_forall, Bool.not_eq_false]
    constructor
    · rintro ⟨l', hl', hpass⟩
      rw [totalToPartialNBP, NBP.routes_node] at hl'
      rw [← totalToPartialNBP] at hl'
      obtain ⟨l, hl, hrel⟩ := mem_tests_totalToPartialNBP_mp (P.node wires) (Fin.last _) hl'
      rw [← NBP.routes_node] at hl
      have hpass' : ∀ q ∈ l', T q.1 = q.2 := by
        simpa only [List.all_eq_true, decide_eq_true_eq] using hpass
      obtain ⟨x, hAg, _⟩ := completion_from_liftTest l l' hrel (hro l hl) T hpass'
      exact ⟨x, hAg, l, hl, by simpa only [List.all_eq_true, decide_eq_true_eq]⟩
    · rintro ⟨x, hAg, l, hl, hxpass⟩
      have hxpass' : ∀ p ∈ l, x p.1 = p.2 := by
        simpa only [List.all_eq_true, decide_eq_true_eq] using hxpass
      have hT : ∀ p ∈ l, T p.1 = some p.2 ∨ T p.1 = none := by
        intro p hp
        cases hTp : T p.1 with
        | none => exact Or.inr rfl
        | some b =>
          left
          congr 1
          exact (hAg p.1 b hTp).symm.trans (hxpass' p hp)
      rw [NBP.routes_node] at hl
      obtain ⟨l', hl', hl'pass⟩ :=
        exists_mem_tests_totalToPartialNBP (P.node wires) (Fin.last _) hl T hT
      rw [totalToPartialNBP, ← NBP.routes_node, ← totalToPartialNBP] at hl'
      refine ⟨l', hl', ?_⟩
      simpa only [List.all_eq_true, decide_eq_true_eq] using hl'pass

/-- **`[6, Theorem 6]`**: If a `1-NBP` computes total `TotalClassMCSP hasSize` on `m`-variable truth
tables at threshold `s`, then `totalToPartialNBP P` is a `1-NBP` over `Option Bool` with the same
number of nodes and `2 * P.size` contacts computing `PartialClassMCSP hasSize` at `(m, s)`. -/
theorem totalToPartialNBP_computes_partialClassMCSP
    {hasSize : ∀ k, ℕ → BooleanFunction k → Prop} {m s nNodes : ℕ}
    {P : NBP (Fin (2 ^ m)) Bool nNodes} (hro : P.IsReadOnce)
    (hP : ∀ T : Fin (2 ^ m) → Bool, P.Accepts T ↔ ⟨m, T, s⟩ ∈ TotalClassMCSP hasSize) :
    (totalToPartialNBP P).IsReadOnce ∧
      (totalToPartialNBP P).size = 2 * P.size ∧
      ∀ T : Fin (2 ^ m) → Option Bool,
        (totalToPartialNBP P).Accepts T ↔ ⟨m, T, s⟩ ∈ PartialClassMCSP hasSize := by
  refine ⟨isReadOnce_totalToPartialNBP hro, size_totalToPartialNBP P, fun T => ?_⟩
  rw [accepts_totalToPartialNBP_iff hro]
  constructor
  · rintro ⟨x, hAg, hx⟩
    refine ⟨(MCSP.truthTable m).symm x, ?_, (hP x).mp hx⟩
    rw [PartialMCSP.Instance.agreesWith_iff_table]
    exact fun i b hi => by simpa [MCSP.truthTable] using hAg i b hi
  · rintro ⟨f, hAg, hf⟩
    refine ⟨MCSP.truthTable m f, ?_, (hP _).mpr ?_⟩
    · intro i b hi
      rw [MCSP.truthTable_apply]
      exact (PartialMCSP.Instance.agreesWith_iff_table.mp hAg) i b hi
    · rw [mem_totalClassMCSP_iff]
      simpa [MCSP.Instance.function] using hf

/-! ### `[6, Theorem 4]`: Partial `1-NBP` for `PartialClassMCSP` to `1-NBP` for BPIS -/

/-- Edge index type for `(n × n)`-BPIS: `((j, k), (j', k')) ∈ (Fin n × Fin n) × (Fin n × Fin n)`. -/
abbrev BPISEdge (n : ℕ) : Type := (Fin n × Fin n) × (Fin n × Fin n)

/-- Pack a BPIS edge `((j, k), (j', k'))` into the `6 * n`-bit truth-table index matching Clause (7)
of `ilangoGamma`. -/
@[expose] def edgeInputIdx (n : ℕ) (e : BPISEdge n) : Fin (2 ^ (6 * n)) :=
  BitString.equivFin (6 * n) (packXYZ (antiUnitPair e.1.2 e.2.2) zeros2n (unitPair e.1.1 e.2.1))

private theorem unitPair_eq_iff {n : ℕ} {j₁ j₁' j₂ j₂' : Fin n}
    (h : unitPair j₁ j₁' = unitPair j₂ j₂') : j₁ = j₂ ∧ j₁' = j₂' := by
  have hj1 : unitPair j₁ j₁' ⟨j₁.1, by omega⟩ = true := by simp [unitPair]
  rw [h] at hj1
  simp only [unitPair, decide_eq_true_eq] at hj1
  have h1 : j₁ = j₂ := by
    rcases hj1 with hj | hj
    · exact Fin.ext hj
    · omega
  have hj2 : unitPair j₁ j₁' ⟨n + j₁'.1, by omega⟩ = true := by simp [unitPair]
  rw [h] at hj2
  simp only [unitPair, decide_eq_true_eq] at hj2
  have h2 : j₁' = j₂' := by
    rcases hj2 with hj | hj
    · omega
    · exact Fin.ext (by omega)
  exact ⟨h1, h2⟩

private theorem antiUnitPair_eq_iff {n : ℕ} {k₁ k₁' k₂ k₂' : Fin n}
    (h : antiUnitPair k₁ k₁' = antiUnitPair k₂ k₂') : k₁ = k₂ ∧ k₁' = k₂' := by
  have hk1 : antiUnitPair k₁ k₁' ⟨k₁.1, by omega⟩ = false := by simp [antiUnitPair]
  rw [h] at hk1
  simp only [antiUnitPair, Bool.not_eq_false', decide_eq_true_eq] at hk1
  have h1 : k₁ = k₂ := by
    rcases hk1 with hk | hk
    · exact Fin.ext hk
    · omega
  have hk2 : antiUnitPair k₁ k₁' ⟨n + k₁'.1, by omega⟩ = false := by simp [antiUnitPair]
  rw [h] at hk2
  simp only [antiUnitPair, Bool.not_eq_false', decide_eq_true_eq] at hk2
  have h2 : k₁' = k₂' := by
    rcases hk2 with hk | hk
    · omega
    · exact Fin.ext (by omega)
  exact ⟨h1, h2⟩

theorem edgeInputIdx_injective {n : ℕ} : Function.Injective (edgeInputIdx n) := by
  intro e₁ e₂ h
  have hw := (BitString.equivFin (6 * n)).injective h
  have hx : antiUnitPair e₁.1.2 e₁.2.2 = antiUnitPair e₂.1.2 e₂.2.2 := by
    funext i
    have hi := congrFun hw (xVar i)
    dsimp [packXYZ, xVar] at hi
    simpa [i.2] using hi
  have hz : unitPair e₁.1.1 e₁.2.1 = unitPair e₂.1.1 e₂.2.1 := by
    funext i
    have hi := congrFun hw (zVar i)
    dsimp [packXYZ, zVar] at hi
    simpa [show ¬ (4 * n + i.1 < 2 * n) by omega,
      show ¬ (4 * n + i.1 < 4 * n) by omega] using hi
  obtain ⟨hk₁, hk₂⟩ := antiUnitPair_eq_iff hx
  obtain ⟨hj₁, hj₂⟩ := unitPair_eq_iff hz
  ext <;> simp [hj₁, hk₁, hj₂, hk₂]

/-- Base value of `ilangoGamma (n, [])` at truth-table index `idx` (Clauses (1)–(6)). -/
@[expose] def baseIlangoEntry (n : ℕ) (idx : Fin (2 ^ (6 * n))) : Option Bool :=
  ilangoGamma (n, []) ((BitString.equivFin (6 * n)).symm idx)

private theorem ilangoGamma_bpisEdge_eq {n : ℕ} (hn : 2 ≤ n) (E : BPISEdge n → Bool)
    (idx : Fin (2 ^ (6 * n))) :
    ilangoGamma (n, ((Finset.univ.filter fun e => E e = true).toList.map
      fun e => ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1))))
      ((BitString.equivFin (6 * n)).symm idx) =
    if h : ∃ e : BPISEdge n, edgeInputIdx n e = idx then
      if E (Classical.choose h) then some true else none
    else
      baseIlangoEntry n idx := by
  classical
  set w := (BitString.equivFin (6 * n)).symm idx
  let edges := (Finset.univ.filter fun e => E e = true).toList.map
    fun e : BPISEdge n => ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1))
  by_cases he : ∃ e : BPISEdge n, edgeInputIdx n e = idx
  · have hch := Classical.choose_spec he
    set e₀ := Classical.choose he
    have hw_eq :
        w = packXYZ (antiUnitPair e₀.1.2 e₀.2.2) zeros2n (unitPair e₀.1.1 e₀.2.1) := by
      have := congrArg (BitString.equivFin (6 * n)).symm hch
      simpa [edgeInputIdx, w] using this.symm
    simp only [he, ↓reduceDIte]
    unfold ilangoGamma
    have hx_eq : unpackX w = antiUnitPair e₀.1.2 e₀.2.2 := by
      rw [hw_eq]; funext i; simp [unpackX, packXYZ, xVar, i.2]
    have hy_eq : unpackY w = zeros2n := by
      rw [hw_eq]; funext i
      simp [unpackY, packXYZ, yVar, show ¬ (2 * n + i.1 < 2 * n) by omega,
        show 2 * n + i.1 < 4 * n by omega]
    have hz_eq : unpackZ w = unitPair e₀.1.1 e₀.2.1 := by
      rw [hw_eq]; funext i
      simp [unpackZ, packXYZ, zVar, show ¬ (4 * n + i.1 < 2 * n) by omega,
        show ¬ (4 * n + i.1 < 4 * n) by omega]
    change (if unpackX w = zeros2n then _ else _) = _
    rw [hx_eq, hy_eq, hz_eq]
    have h1 : antiUnitPair e₀.1.2 e₀.2.2 ≠ zeros2n := fun h => by
      have := congrFun h ⟨1 - e₀.1.2.1, by omega⟩
      simp [antiUnitPair, zeros2n] at this; omega
    have h2 : antiUnitPair e₀.1.2 e₀.2.2 ≠ ones2n := fun h => by
      have := congrFun h ⟨e₀.1.2.1, by omega⟩
      simp [antiUnitPair, ones2n] at this
    have h3 : unitPair e₀.1.1 e₀.2.1 ≠ ones2n := fun h => by
      have := congrFun h ⟨1 - e₀.1.1.1, by omega⟩
      simp [unitPair, ones2n] at this; omega
    have h4 : unitPair e₀.1.1 e₀.2.1 ≠ zeros2n := fun h => by
      have := congrFun h ⟨e₀.1.1.1, by omega⟩
      simp [unitPair, zeros2n] at this
    have h5 : unitPair e₀.1.1 e₀.2.1 ≠ leftHalfOnes := fun h => by
      have := congrFun h ⟨n + e₀.2.1.1, by omega⟩
      simp [unitPair, leftHalfOnes] at this
    have h6 : unitPair e₀.1.1 e₀.2.1 ≠ rightHalfOnes := fun h => by
      have := congrFun h ⟨e₀.1.1.1, by omega⟩
      simp [unitPair, rightHalfOnes] at this; omega
    simp only [h1, h2, h3, h4, h5, h6, false_and, ↓reduceIte]
    have he₀ : Classical.choose he = e₀ := rfl
    by_cases hE : E e₀ = true
    · simp only [he₀, hE, ↓reduceIte, decide_eq_true_eq, ite_eq_left_iff]
      intro hnot
      exfalso
      apply hnot
      refine ⟨e₀.1.1, e₀.2.1, e₀.1.2, e₀.2.2, ?_, rfl, trivial, rfl⟩
      rw [List.mem_map]
      exact ⟨e₀, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE⟩), rfl⟩
    · simp only [he₀, hE, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, ite_eq_right_iff]
      rintro ⟨j, j', k, k', hmem, hx, _, hz⟩
      exfalso
      obtain ⟨rfl, rfl⟩ := antiUnitPair_eq_iff hx
      obtain ⟨rfl, rfl⟩ := unitPair_eq_iff hz
      rw [List.mem_map] at hmem
      obtain ⟨e', he', heq⟩ := hmem
      have he'' : e' = e₀ := by
        ext <;> simp only [Prod.mk.injEq] at heq <;>
          first | exact heq.1.1 | exact heq.1.2 | exact heq.2.1 | exact heq.2.2
      subst he''
      rw [Finset.mem_toList, Finset.mem_filter] at he'
      exact hE he'.2
  · simp only [he, ↓reduceDIte]
    unfold baseIlangoEntry ilangoGamma
    have hno7 : ¬ ∃ j j' k k' : Fin n,
        ((j.1, k.1), (j'.1, k'.1)) ∈ edges ∧
        unpackX w = antiUnitPair k k' ∧ unpackY w = zeros2n ∧ unpackZ w = unitPair j j' := by
      rintro ⟨j, j', k, k', _, hx, hy, hz⟩
      apply he
      refine ⟨((j, k), (j', k')), ?_⟩
      have hpack : packXYZ (antiUnitPair k k') zeros2n (unitPair j j') = w := by
        funext v
        have hvc : v.1 < 2 * n ∨ (2 * n ≤ v.1 ∧ v.1 < 4 * n) ∨ 4 * n ≤ v.1 := by omega
        rcases hvc with hv1 | ⟨hv2a, hv2b⟩ | hv3
        · have := congrFun hx ⟨v.1, hv1⟩
          simpa [packXYZ, hv1, unpackX, xVar] using this.symm
        · have := congrFun hy ⟨v.1 - 2 * n, by omega⟩
          simp only [packXYZ, show ¬ (v.1 < 2 * n) by omega, hv2b, ↓reduceDIte, unpackY, yVar]
            at this ⊢
          simpa [show 2 * n + (v.1 - 2 * n) = v.1 by omega] using this.symm
        · have := congrFun hz ⟨v.1 - 4 * n, by omega⟩
          simp only [packXYZ, show ¬ (v.1 < 2 * n) by omega, show ¬ (v.1 < 4 * n) by omega,
            ↓reduceDIte, unpackZ, zVar] at this ⊢
          simpa [show 4 * n + (v.1 - 4 * n) = v.1 by omega] using this.symm
      rw [edgeInputIdx, hpack]
      exact (BitString.equivFin (6 * n)).apply_symm_apply idx
    simp only [edges] at hno7
    simp only [hno7, decide_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_and,
      exists_false, w]

/-- Specialize a wire of a `PartialMCSP` `NBP` (arity `6 * n`) to a wire over `BPISEdge n`. -/
noncomputable def ilangoNBPWire (n : ℕ) {k : ℕ}
    (w : NBP.Wire (Fin (2 ^ (6 * n))) (Option Bool) k) : List (NBP.Wire (BPISEdge n) Bool k) :=
  match w.label with
  | none => [⟨w.head, none⟩]
  | some (idx, opt) =>
    by
      classical
      exact if h : ∃ e : BPISEdge n, edgeInputIdx n e = idx then
        match opt with
        | some true => [⟨w.head, some (Classical.choose h, true)⟩]
        | none => [⟨w.head, some (Classical.choose h, false)⟩]
        | some false => []
      else
        if baseIlangoEntry n idx = opt then [⟨w.head, none⟩] else []

/-- Specialize a `PartialMCSP` `NBP` (arity `6 * n`) to an `NBP` over `BPISEdge n`. -/
noncomputable def ilangoNBP (n : ℕ) :
    {k : ℕ} → NBP (Fin (2 ^ (6 * n))) (Option Bool) k → NBP (BPISEdge n) Bool k
  | _, .target => .target
  | _, .node P wires => .node (ilangoNBP n P) (wires.flatMap (ilangoNBPWire n))

theorem size_ilangoNBP_le (n : ℕ) :
    ∀ {k : ℕ} (P : NBP (Fin (2 ^ (6 * n))) (Option Bool) k), (ilangoNBP n P).size ≤ P.size
  | _, .target => le_rfl
  | _, .node P wires => by
    rw [ilangoNBP, NBP.size, NBP.size]
    refine Nat.add_le_add (size_ilangoNBP_le n P) ?_
    induction wires with
    | nil => simp
    | cons w ws ih =>
      rw [List.flatMap_cons, List.countP_append, List.countP_cons, Nat.add_comm (ws.countP _)]
      refine Nat.add_le_add ?_ ih
      obtain ⟨hd, _ | ⟨idx, opt⟩⟩ := w
      · simp [ilangoNBPWire]
      · simp only [ilangoNBPWire, Option.isSome_some, ↓reduceIte]
        by_cases he : ∃ e : BPISEdge n, edgeInputIdx n e = idx
        · simp only [he, ↓reduceDIte]
          cases opt with
          | none => simp
          | some b => cases b <;> simp
        · by_cases hb : baseIlangoEntry n idx = opt <;> simp [he, hb]

private theorem ilangoNBPWire_tests {n : ℕ} {k : ℕ} (hn : 2 ≤ n) (E : BPISEdge n → Bool)
    (w : NBP.Wire (Fin (2 ^ (6 * n))) (Option Bool) k) :
    (∀ w' ∈ ilangoNBPWire n w, w'.head = w.head) ∧
    ((∃ w' ∈ ilangoNBPWire n w, w'.on E = true) ↔
      w.on ((ilangoBPInstance (n, ((Finset.univ.filter fun e => E e = true).toList.map
        fun e => ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1))))).table)) := by
  classical
  let G : BipartitePermutationGraph :=
    (n, (Finset.univ.filter fun e => E e = true).toList.map
      fun e => ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1)))
  have htab : (ilangoBPInstance G).table =
      fun idx => if h : ∃ e : BPISEdge n, edgeInputIdx n e = idx then
        if E (Classical.choose h) then some true else none
      else baseIlangoEntry n idx := by
    funext idx
    rw [ilangoBPInstance_table]
    simpa [ilangoInstance, G] using ilangoGamma_bpisEdge_eq hn E idx
  change (∀ w' ∈ ilangoNBPWire n w, w'.head = w.head) ∧
    ((∃ w' ∈ ilangoNBPWire n w, w'.on E = true) ↔ w.on (ilangoBPInstance G).table)
  rw [htab]
  obtain ⟨hd, _ | ⟨idx, opt⟩⟩ := w
  · simp [ilangoNBPWire, NBP.Wire.on]
  · simp only [ilangoNBPWire, NBP.Wire.on, Option.all_some]
    by_cases he : ∃ e : BPISEdge n, edgeInputIdx n e = idx
    · simp only [he, ↓reduceDIte]
      cases opt with
      | none =>
        refine ⟨fun w' hw' => by simp only [List.mem_singleton] at hw'; subst hw'; rfl, ?_⟩
        cases hE : E (Classical.choose he) <;> simp [hE]
      | some b =>
        cases b with
        | false =>
          refine ⟨fun w' hw' => by simp at hw', ?_⟩
          cases E (Classical.choose he) <;> simp
        | true =>
          refine ⟨fun w' hw' => by simp only [List.mem_singleton] at hw'; subst hw'; rfl, ?_⟩
          cases hE : E (Classical.choose he) <;> simp [hE]
    · by_cases hb : baseIlangoEntry n idx = opt <;> simp [he, hb]

private theorem ilangoNBPWire_sub {n : ℕ} {k : ℕ}
    {w : NBP.Wire (Fin (2 ^ (6 * n))) (Option Bool) k}
    {w' : NBP.Wire (BPISEdge n) Bool k} (hw' : w' ∈ ilangoNBPWire n w) :
    w'.head = w.head ∧
      (w'.label.toList.map (fun p => edgeInputIdx n p.1)).Sublist
        (w.label.toList.map Prod.fst) := by
  classical
  obtain ⟨hd, _ | ⟨idx, opt⟩⟩ := w <;> simp only [ilangoNBPWire] at hw'
  · simp only [List.mem_singleton] at hw'; subst hw'; exact ⟨rfl, List.Sublist.refl _⟩
  · split_ifs at hw' with he
    · cases opt with
      | none =>
        simp only [List.mem_singleton] at hw'; subst hw'
        exact ⟨rfl, by simp [Option.toList, Classical.choose_spec he]⟩
      | some b =>
        cases b with
        | false => simp at hw'
        | true =>
          simp only [List.mem_singleton] at hw'; subst hw'
          exact ⟨rfl, by simp [Option.toList, Classical.choose_spec he]⟩
    · simp only [List.mem_singleton] at hw'; subst hw'
      exact ⟨rfl, List.nil_sublist _⟩
    · simp at hw'

private theorem mem_tests_ilangoNBP_sublist {n : ℕ} :
    ∀ {k : ℕ} (P : NBP (Fin (2 ^ (6 * n))) (Option Bool) k) (v : Fin k)
      {r' : List (BPISEdge n × Bool)}, r' ∈ (ilangoNBP n P).tests v →
        ∃ r ∈ P.tests v, (r'.map (fun p => edgeInputIdx n p.1)).Sublist (r.map Prod.fst)
  | _, .target, _, _, h => by
    simp only [ilangoNBP, NBP.tests, List.mem_singleton] at h; subst h
    exact ⟨[], by simp [NBP.tests], .slnil⟩
  | _, .node P wires, v, r', h => by
    induction v using Fin.lastCases with
    | last =>
      rw [ilangoNBP, NBP.tests_node_last] at h
      simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨w', ⟨w, hw, hw'_mem⟩, s', hs', rfl⟩ := h
      obtain ⟨hhd, hsub⟩ := ilangoNBPWire_sub hw'_mem
      rw [hhd] at hs'
      obtain ⟨s, hs, hsubs⟩ := mem_tests_ilangoNBP_sublist P w.head hs'
      refine ⟨w.label.toList ++ s, ?_, ?_⟩
      · rw [NBP.tests_node_last]
        exact List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨s, hs, rfl⟩⟩
      · simp only [List.map_append]
        exact hsub.append hsubs
    | cast u =>
      rw [ilangoNBP, NBP.tests_node_castSucc] at h
      obtain ⟨r, hr, hsub⟩ := mem_tests_ilangoNBP_sublist P u h
      exact ⟨r, by simpa only [NBP.tests_node_castSucc] using hr, hsub⟩

theorem isReadOnce_ilangoNBP {n k : ℕ} {P : NBP (Fin (2 ^ (6 * n))) (Option Bool) k}
    (hro : P.IsReadOnce) : (ilangoNBP n P).IsReadOnce := by
  intro r' hr'
  cases P with
  | target =>
    simp only [ilangoNBP, NBP.routes, List.mem_singleton] at hr'; subst hr'; simp
  | node P wires =>
    rw [ilangoNBP, NBP.routes_node] at hr'
    rw [← ilangoNBP] at hr'
    obtain ⟨r, hr, hsub⟩ := mem_tests_ilangoNBP_sublist (P.node wires) (Fin.last _) hr'
    rw [← NBP.routes_node] at hr
    have hnodup_idx : (r'.map fun p => edgeInputIdx n p.1).Nodup := (hro r hr).sublist hsub
    rw [show (r'.map fun p => edgeInputIdx n p.1) = (r'.map Prod.fst).map (edgeInputIdx n) by
      simp [List.map_map, Function.comp_def]] at hnodup_idx
    exact List.Nodup.of_map (edgeInputIdx n) hnodup_idx

private theorem paths_ilangoNBP_pos_iff {n : ℕ} (hn : 2 ≤ n) (E : BPISEdge n → Bool) :
    ∀ {k : ℕ} (P : NBP (Fin (2 ^ (6 * n))) (Option Bool) k) (v : Fin k),
      (ilangoNBP n P).paths E v ≠ 0 ↔
        P.paths (fun idx : Fin (2 ^ (6 * n)) =>
          (ilangoBPInstance (n, ((Finset.univ.filter fun e => E e = true).toList.map
            fun e => ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1))))).table idx) v ≠ 0
  | _, .target, _ => by simp [ilangoNBP, NBP.paths]
  | _, .node P wires, v => by
    let T : Fin (2 ^ (6 * n)) → Option Bool :=
      fun idx : Fin (2 ^ (6 * n)) =>
        (ilangoBPInstance (n, ((Finset.univ.filter fun e => E e = true).toList.map
          fun e => ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1))))).table idx
    change (ilangoNBP n (P.node wires)).paths E v ≠ 0 ↔ (P.node wires).paths T v ≠ 0
    induction v using Fin.lastCases with
    | last =>
      rw [ilangoNBP, NBP.paths_node_last, NBP.paths_node_last]
      simp only [ne_eq, List.sum_eq_zero_iff, List.mem_map, List.mem_filter, not_forall]
      constructor
      · rintro ⟨_, ⟨w', ⟨hw'_flat, hw'_on⟩, rfl⟩, hpos⟩
        obtain ⟨w, hw, hw'_mem⟩ := List.mem_flatMap.1 hw'_flat
        have hwire := ilangoNBPWire_tests hn E w
        have hhd := hwire.1 w' hw'_mem
        have hw_on : w.on T = true := hwire.2.mp ⟨w', hw'_mem, hw'_on⟩
        rw [hhd] at hpos
        exact ⟨_, ⟨w, ⟨hw, hw_on⟩, rfl⟩, (paths_ilangoNBP_pos_iff hn E P w.head).mp hpos⟩
      · rintro ⟨_, ⟨w, ⟨hw, hw_on⟩, rfl⟩, hpos⟩
        have hwire := ilangoNBPWire_tests hn E w
        obtain ⟨w', hw'_mem, hw'_on⟩ := hwire.2.mpr hw_on
        have hhd := hwire.1 w' hw'_mem
        refine ⟨_, ⟨w', ⟨List.mem_flatMap.2 ⟨w, hw, hw'_mem⟩, hw'_on⟩, rfl⟩, ?_⟩
        rw [hhd]
        exact (paths_ilangoNBP_pos_iff hn E P w.head).mpr hpos
    | cast u =>
      rw [ilangoNBP, NBP.paths_node_castSucc, NBP.paths_node_castSucc]
      exact paths_ilangoNBP_pos_iff hn E P u

theorem accepts_ilangoNBP_iff {n : ℕ} (hn : 2 ≤ n) (E : BPISEdge n → Bool)
    {k : ℕ} (P : NBP (Fin (2 ^ (6 * n))) (Option Bool) k) :
    (ilangoNBP n P).Accepts E ↔
      P.Accepts (fun idx : Fin (2 ^ (6 * n)) =>
        (ilangoBPInstance (n, ((Finset.univ.filter fun e => E e = true).toList.map
          fun e => ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1))))).table idx) := by
  cases P with
  | target => simp [ilangoNBP, NBP.Accepts, NBP.pathCount]
  | node P wires =>
    have h1 := paths_ilangoNBP_pos_iff hn E (P.node wires) (Fin.last _)
    rw [ilangoNBP] at h1
    rw [NBP.paths_node_last, NBP.paths_node_last] at h1
    simpa only [NBP.Accepts, ilangoNBP, NBP.pathCount] using h1

/-- **`[6, Theorem 4]`**: Given any `1-NBP` over `Option Bool` deciding `PartialClassMCSP hasSize`
at arity `6 * n`, threshold `6 * n` (`n ≥ 2`, `CollapsesToOaBP hasSize`), `ilangoNBP n P` is a
`1-NBP` over `Bool` with at most the same number of nodes and contacts that decides `(n × n)`-BPIS
on edge-indicator functions `E : BPISEdge n → Bool`. -/
theorem ilangoNBP_computes_bpis
    {hasSize : ∀ m, ℕ → BooleanFunction m → Prop} (hcol : CollapsesToOaBP hasSize)
    {n k : ℕ} (hn : 2 ≤ n) {P : NBP (Fin (2 ^ (6 * n))) (Option Bool) k}
    (hro : P.IsReadOnce)
    (hP : ∀ T : Fin (2 ^ (6 * n)) → Option Bool,
      P.Accepts T ↔ ⟨6 * n, T, 6 * n⟩ ∈ PartialClassMCSP hasSize) :
    (ilangoNBP n P).IsReadOnce ∧
      (ilangoNBP n P).size ≤ P.size ∧
      ∀ E : BPISEdge n → Bool,
        (ilangoNBP n P).Accepts E ↔
          (n, (Finset.univ.filter fun e => E e = true).toList.map
            fun e : BPISEdge n => ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1))) ∈
              BipartitePermutationIndependentSet := by
  refine ⟨isReadOnce_ilangoNBP hro, size_ilangoNBP_le n P, fun E => ?_⟩
  let G : BipartitePermutationGraph :=
    (n, (Finset.univ.filter fun e => E e = true).toList.map
      fun e : BPISEdge n => ((e.1.1.1, e.1.2.1), (e.2.1.1, e.2.2.1)))
  let T : Fin (2 ^ (6 * n)) → Option Bool := fun idx => (ilangoBPInstance G).table idx
  change (ilangoNBP n P).Accepts E ↔ G ∈ BipartitePermutationIndependentSet
  rw [accepts_ilangoNBP_iff hn E P]
  change P.Accepts T ↔ G ∈ BipartitePermutationIndependentSet
  rw [hP T]
  have hmem := mem_bpis_iff_ilangoBPReduction_mem hcol G
  have hInst : PartialMCSP.Instance.mk (6 * n) T (6 * n) = ilangoBPInstance G := rfl
  rw [hInst, ← ilangoBPReduction_of_not_lt (by simp [G]; omega : ¬ G.1 < 2)]
  exact hmem.symm

/-! ### Path and Walk Splitting Helpers for `[6, Theorem 3]` -/

/-- Inductive paths from a node `v` to the target inside an `NBP`. -/
inductive NBPPath {ι α : Type*} : {k : ℕ} → NBP ι α k → Fin k → List (ι × α) → Prop
  | target : NBPPath .target 0 []
  | castSucc {k : ℕ} (P : NBP ι α k) (wires : List (NBP.Wire ι α k))
      (v : Fin k) (l : List (ι × α)) :
      NBPPath P v l → NBPPath (P.node wires) v.castSucc l
  | step {k : ℕ} (P : NBP ι α k) (wires : List (NBP.Wire ι α k))
      (w : NBP.Wire ι α k) (hw : w ∈ wires) (l : List (ι × α)) :
      NBPPath P w.head l → NBPPath (P.node wires) (Fin.last k) (w.label.toList ++ l)

/-- Walks from node `v` to intermediate node `u` inside an `NBP`. -/
inductive NBPMidWalk {ι α : Type*} :
    {k : ℕ} → NBP ι α k → Fin k → Fin k → List (ι × α) → Prop
  | refl {k : ℕ} (P : NBP ι α k) (u : Fin k) : NBPMidWalk P u u []
  | castSucc {k : ℕ} (P : NBP ι α k) (wires : List (NBP.Wire ι α k))
      (v u : Fin k) (l : List (ι × α)) :
      NBPMidWalk P v u l → NBPMidWalk (P.node wires) v.castSucc u.castSucc l
  | step {k : ℕ} (P : NBP ι α k) (wires : List (NBP.Wire ι α k))
      (w : NBP.Wire ι α k) (hw : w ∈ wires) (u : Fin k) (l : List (ι × α)) :
      NBPMidWalk P w.head u l →
        NBPMidWalk (P.node wires) (Fin.last k) u.castSucc (w.label.toList ++ l)

theorem nbpPath_of_mem_tests {ι α : Type*} :
    ∀ {k : ℕ} (P : NBP ι α k) (v : Fin k) {l : List (ι × α)},
      l ∈ P.tests v → NBPPath P v l
  | _, .target, v, l, h => by
    obtain rfl : v = 0 := Subsingleton.elim _ _
    simp only [NBP.tests, List.mem_singleton] at h
    subst h
    exact .target
  | _, .node P wires, v, l, h => by
    induction v using Fin.lastCases with
    | last =>
      rw [NBP.tests_node_last] at h
      simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨w, hw, r, hr, rfl⟩ := h
      exact .step P wires w hw r (nbpPath_of_mem_tests P w.head hr)
    | cast u =>
      rw [NBP.tests_node_castSucc] at h
      exact .castSucc P wires u l (nbpPath_of_mem_tests P u h)

theorem mem_tests_of_nbpPath {ι α : Type*} :
    ∀ {k : ℕ} {P : NBP ι α k} {v : Fin k} {l : List (ι × α)},
      NBPPath P v l → l ∈ P.tests v
  | _, _, _, _, .target => by simp [NBP.tests]
  | _, _, _, _, .castSucc P wires v l h => by
    simpa only [NBP.tests_node_castSucc] using mem_tests_of_nbpPath h
  | _, _, _, _, .step P wires w hw l h => by
    rw [NBP.tests_node_last]
    exact List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨l, mem_tests_of_nbpPath h, rfl⟩⟩

private theorem nbpPath_node_castSucc_inv {ι α : Type*} {k : ℕ}
    {P : NBP ι α k} {wires : List (NBP.Wire ι α k)} {u : Fin k} {l : List (ι × α)}
    (hp : NBPPath (P.node wires) u.castSucc l) : NBPPath P u l := by
  have hm := mem_tests_of_nbpPath hp
  rw [NBP.tests_node_castSucc] at hm
  exact nbpPath_of_mem_tests P u hm

theorem nbpPath_append_of_midWalk {ι α : Type*} :
    ∀ {k : ℕ} {P : NBP ι α k} {v u : Fin k} {l₁ l₂ : List (ι × α)},
      NBPMidWalk P v u l₁ → NBPPath P u l₂ → NBPPath P v (l₁ ++ l₂)
  | _, _, _, _, _, _, .refl _ _, hp => hp
  | _, _, _, _, _, l₂, .castSucc P wires v u l₁ hw, hp =>
    .castSucc P wires v (l₁ ++ l₂)
      (nbpPath_append_of_midWalk hw (nbpPath_node_castSucc_inv hp))
  | _, _, _, _, _, l₂, .step P wires w hw u l₁ hmw, hp => by
    rw [List.append_assoc]
    exact .step P wires w hw (l₁ ++ l₂)
      (nbpPath_append_of_midWalk hmw (nbpPath_node_castSucc_inv hp))

/-- Nodes of an `NBP` that have at least one outgoing contact wire. -/
@[expose] def hasContactOut {ι α : Type*} : {k : ℕ} → NBP ι α k → Fin k → Bool
  | _, .target, _ => false
  | _, .node P wires, v => Fin.lastCases (wires.any (·.label.isSome)) (hasContactOut P) v

theorem card_hasContactOut_le_size {ι α : Type*} :
    ∀ {k : ℕ} (P : NBP ι α k),
      (Finset.univ.filter (fun v : Fin k => hasContactOut P v = true)).card ≤ P.size
  | _, .target => by simp [hasContactOut]
  | _, .node P wires => by
    rw [NBP.size]
    have hsplit :
        Finset.univ.filter (fun v : Fin (_ + 1) => hasContactOut (P.node wires) v = true) =
          (Finset.univ.filter (fun v => hasContactOut P v = true)).map Fin.castSuccEmb ∪
            if wires.any (·.label.isSome) then {Fin.last _} else ∅ := by
      ext v
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map]
      simp only [Finset.mem_univ, true_and, hasContactOut, Fin.castSuccEmb_apply]
      induction v using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.castSucc_ne_last, and_false, exists_false, false_or]
        split_ifs with hsome <;> simp [hsome]
      | cast u =>
        simp only [Fin.lastCases_castSucc, (Fin.castSucc_injective _).eq_iff]
        split_ifs with hsome
        · simp [Fin.castSucc_ne_last]
        · simp
    rw [hsplit]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [Finset.card_map]; exact card_hasContactOut_le_size P
    · split_ifs with hsome
      · simp only [Finset.card_singleton, List.any_eq_true] at hsome ⊢
        obtain ⟨w, hw, hws⟩ := hsome
        exact List.countP_pos_iff.2 ⟨w, hw, hws⟩
      · simp

theorem split_nbpPath {ι α : Type*} [DecidableEq ι] :
    ∀ {k : ℕ} {P : NBP ι α k} {v : Fin k} {l : List (ι × α)},
      NBPPath P v l → ∀ (S : Finset ι) (m : ℕ),
      1 ≤ m → m ≤ l.countP (fun p => decide (p.1 ∈ S)) →
      ∃ (u : Fin k) (l₁ l₂ : List (ι × α)),
        l₁ ++ l₂ = l ∧ NBPMidWalk P v u l₁ ∧ NBPPath P u l₂ ∧
        hasContactOut P u = true ∧
        l₁.countP (fun p => decide (p.1 ∈ S)) = m - 1 ∧
        l₂.countP (fun p => decide (p.1 ∈ S)) = l.countP (fun p => decide (p.1 ∈ S)) - (m - 1)
  | _, _, _, _, .target, _, m, hm1, hle => by
    simp only [List.countP_nil] at hle
    omega
  | _, _, _, _, .castSucc P wires v l hp, S, m, hm1, hle => by
    obtain ⟨u, l₁, l₂, heq, hmw, hpu, hco, hc1, hc2⟩ := split_nbpPath hp S m hm1 hle
    exact ⟨u.castSucc, l₁, l₂, heq, .castSucc P wires v u l₁ hmw, .castSucc P wires u l₂ hpu,
      by simpa [hasContactOut] using hco, hc1, hc2⟩
  | _, _, _, _, .step P wires w hw l hp, S, m, hm1, hle => by
    by_cases hwin : ∃ p ∈ w.label.toList, p.1 ∈ S
    · obtain ⟨⟨i, a⟩, hwmem, hiS⟩ := hwin
      have hwlbl : w.label = some (i, a) := by
        cases hwl : w.label with
        | none => simp [hwl] at hwmem
        | some q => simp only [hwl, Option.toList_some, List.mem_singleton] at hwmem; rw [hwmem]
      have hwcp : w.label.toList.countP (fun p => decide (p.1 ∈ S)) = 1 := by
        simp [hwlbl, hiS]
      by_cases hm_eq : m = 1
      · refine ⟨Fin.last _, [], w.label.toList ++ l, rfl, .refl _ _, .step P wires w hw l hp,
          ?_, ?_, ?_⟩
        · simp only [hasContactOut, Fin.lastCases_last, List.any_eq_true]
          exact ⟨w, hw, by simp [hwlbl]⟩
        · simp [hm_eq]
        · simp [hm_eq]
      · have hm2 : 1 ≤ m - 1 := by omega
        rw [List.countP_append, hwcp] at hle
        have hle' : m - 1 ≤ l.countP (fun p => decide (p.1 ∈ S)) := by omega
        obtain ⟨u, l₁, l₂, heq, hmw, hpu, hco, hc1, hc2⟩ := split_nbpPath hp S (m - 1) hm2 hle'
        refine ⟨u.castSucc, w.label.toList ++ l₁, l₂, by rw [List.append_assoc, heq],
          .step P wires w hw u l₁ hmw, .castSucc P wires u l₂ hpu,
          by simpa [hasContactOut] using hco, ?_, ?_⟩
        · rw [List.countP_append, hwcp, hc1]; omega
        · rw [hc2, List.countP_append, hwcp]; omega
    · have hwcp : w.label.toList.countP (fun p => decide (p.1 ∈ S)) = 0 := by
        rw [List.countP_eq_zero]
        intro p hp'
        simp only [decide_eq_true_eq]
        exact fun h => hwin ⟨p, hp', h⟩
      rw [List.countP_append, hwcp, Nat.zero_add] at hle
      obtain ⟨u, l₁, l₂, heq, hmw, hpu, hco, hc1, hc2⟩ := split_nbpPath hp S m hm1 hle
      refine ⟨u.castSucc, w.label.toList ++ l₁, l₂, by rw [List.append_assoc, heq],
        .step P wires w hw u l₁ hmw, .castSucc P wires u l₂ hpu,
        by simpa [hasContactOut] using hco, ?_, ?_⟩
      · rw [List.countP_append, hwcp, Nat.zero_add, hc1]
      · rw [hc2, List.countP_append, hwcp, Nat.zero_add]

end

end Papers.lipics_itcs_2025_54
