module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sowmitra Das, "Measurement-Assisted
   Clifford Synthesis", arXiv:2511.19732, https://arxiv.org/abs/2511.19732. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19732.CircuitResources

import Mathlib.Tactic.FinCases

/-!
# Parallel Circuit Layering, Exact `CP_1` Depth, and Linear-Depth Pipelining

Formalizes disjoint-wire parallel circuit layering (`IsParallelLayer`, `IsValidLayeredCircuit`),
exact parallel depth `2` for Stage `CP_1` (`cp1Layered_valid`, `cp1Layered_matrix_eq`,
`cp1Circuit_not_single_parallel_layer`), the constructive linear-in-`n` diagonal pipelined schedule
(`pipelinedCPnCP1Layers`, total depth `3n + 3`), and the per-wire gate-count characterization for
active tableau columns (Abstract `main.tex:42`, Construction `main.tex:148`, Outlook
`main.tex:438`) of Sowmitra Das, *"Measurement-Assisted Clifford Synthesis"* (`arXiv:2511.19732`).

## Main definitions

* `Papers.arxiv_2511_19732.gateWireSet`: finite set of wires touched by a placed gate.
* `Papers.arxiv_2511_19732.IsParallelLayer`, `Papers.arxiv_2511_19732.IsValidLayeredCircuit`:
  disjoint-wire parallel circuit layers and layered circuits.
* `Papers.arxiv_2511_19732.wireGateCount`: number of gates in a circuit acting on a given wire.
* `Papers.arxiv_2511_19732.cp1Layered`: 2-layer parallel schedule for Stage `CP_1`.
* `Papers.arxiv_2511_19732.pipelinedCPnCP1Layers`: diagonal pipelined schedule realizing
  `CP_n ++ CP_1` in depth `3n + 3`.

## Main results

* `Papers.arxiv_2511_19732.wireGateCount_le_depth`: any valid parallel layering has depth at
  least the number of gates acting on any single wire.
* `Papers.arxiv_2511_19732.cp1Layered_valid`, `Papers.arxiv_2511_19732.cp1Layered_matrix_eq`,
  `Papers.arxiv_2511_19732.cp1Circuit_not_single_parallel_layer`: Stage `CP_1` has exact
  parallel depth `2` and cannot execute in `1` layer for any `n ≥ 1`.
* `Papers.arxiv_2511_19732.pipelinedCPnCP1Layers_valid`,
  `Papers.arxiv_2511_19732.pipelinedCPnCP1Layers_matrix_eq`,
  `Papers.arxiv_2511_19732.pipelinedCPnCP1Layers_depth`: linear-in-`n` parallel realization
  (confirming Abstract `main.tex:42`).
* `Papers.arxiv_2511_19732.wireGateCount_cpnCircuit_add_cp1Circuit_of_all_active`: any tableau
  with a non-identity Pauli on data qubit `j` in all `2n` rows places `2n + 2` gates on
  `dataWire j`.
-/

public section

namespace Papers.arxiv_2511_19732

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker

/-! ### Parallel layering, exact `CP_1` depth, linear-depth pipeline, and wire gate count -/

/-- The finite set of qubit wires touched by a placed gate `g`. -/
def gateWireSet {N : ℕ} (g : PlacedGate N) : Finset (Fin N) :=
  Finset.univ.image g.wires

/-- A circuit layer `L` is a valid **parallel layer** when its placed gates act on pairwise
disjoint sets of qubit wires. -/
def IsParallelLayer {N : ℕ} (L : Circuit N) : Prop :=
  L.Pairwise fun g₁ g₂ => Disjoint (gateWireSet g₁) (gateWireSet g₂)

/-- A list of parallel layers `LC` is a valid **layered circuit** when every layer is a parallel
layer. Its circuit depth is `LC.length`. -/
def IsValidLayeredCircuit {N : ℕ} (LC : List (Circuit N)) : Prop :=
  ∀ L ∈ LC, IsParallelLayer L

/-- Number of gates in a circuit `C` touching qubit wire `q`. -/
def wireGateCount {N : ℕ} (q : Fin N) (C : Circuit N) : ℕ :=
  (C.filter fun g => decide (q ∈ gateWireSet g)).length

/-- In any single parallel layer, every qubit wire is touched by at most `1` gate. -/
theorem wireGateCount_le_one_of_isParallelLayer {N : ℕ} {L : Circuit N}
    (hL : IsParallelLayer L) (q : Fin N) :
    wireGateCount q L ≤ 1 := by
  induction L with
  | nil => simp [wireGateCount]
  | cons g L ih =>
    rw [IsParallelLayer, List.pairwise_cons] at hL
    rcases hL with ⟨hg, hL'⟩
    simp only [wireGateCount, List.filter_cons]
    by_cases hq : q ∈ gateWireSet g
    · simp only [hq, decide_true, ↓reduceIte, List.length_cons]
      have hzero : (L.filter fun g' => decide (q ∈ gateWireSet g')) = [] := by
        rw [List.filter_eq_nil_iff]
        intro g' hg'
        have hdisj := hg g' hg'
        have hnot : q ∉ gateWireSet g' := Finset.disjoint_left.mp hdisj hq
        simp [hnot]
      rw [hzero]; simp
    · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hL'

/-- **Wire-degree depth lower bound**: in any valid layered circuit `LC`, every qubit wire `q`
is touched by at most `LC.length` gates across the flattened circuit `LC.flatten`. -/
theorem wireGateCount_le_depth {N : ℕ} {LC : List (Circuit N)}
    (hLC : IsValidLayeredCircuit LC) (q : Fin N) :
    wireGateCount q LC.flatten ≤ LC.length := by
  induction LC with
  | nil => simp [wireGateCount]
  | cons L LC ih =>
    rw [List.flatten_cons, wireGateCount, List.filter_append, List.length_append, List.length_cons]
    have h1 : wireGateCount q L ≤ 1 :=
      wireGateCount_le_one_of_isParallelLayer (hLC L (List.mem_cons_self ..)) q
    have h2 : wireGateCount q LC.flatten ≤ LC.length :=
      ih fun L' hL' => hLC L' (List.mem_cons_of_mem _ hL')
    change wireGateCount q L + wireGateCount q LC.flatten ≤ LC.length + 1
    omega

/-- Explicit 2-layer parallel schedule for Stage `CP_1`: all `n` `CX` gates in the first parallel
layer, then all `n` `CZ` gates in the second parallel layer (`main.tex:148`). -/
noncomputable def cp1Layered (n : ℕ) : List (Circuit (2 * n + n)) :=
  [ (List.finRange n).map fun i => placedCtrlPauli ⟨2 * i.1 + 1, by omega⟩ i (true, false),
    (List.finRange n).map fun i => placedCtrlPauli ⟨2 * i.1, by omega⟩ i (false, true) ]

theorem cp1Layered_depth (n : ℕ) : (cp1Layered n).length = 2 := by rfl

theorem cp1Layered_valid (n : ℕ) : IsValidLayeredCircuit (cp1Layered n) := by
  intro L hL
  simp only [cp1Layered, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · rw [IsParallelLayer, List.pairwise_map]
    refine (List.nodup_finRange n).imp fun {i j} hij => ?_
    rw [Finset.disjoint_left]
    intro q hqi hqj
    simp only [gateWireSet, Finset.mem_image, Finset.mem_univ, true_and,
      placedCtrlPauli_wires_apply] at hqi hqj
    rcases hqi with ⟨a, rfl⟩
    rcases hqj with ⟨b, hb⟩
    have hval := congrArg Fin.val hb
    split_ifs at hval <;> simp only [ancWire_val, dataWire_val] at hval
    · exact hij (Fin.ext (by omega))
    · omega
    · omega
    · exact hij (Fin.ext (by omega))
  · rw [IsParallelLayer, List.pairwise_map]
    refine (List.nodup_finRange n).imp fun {i j} hij => ?_
    rw [Finset.disjoint_left]
    intro q hqi hqj
    simp only [gateWireSet, Finset.mem_image, Finset.mem_univ, true_and,
      placedCtrlPauli_wires_apply] at hqi hqj
    rcases hqi with ⟨a, rfl⟩
    rcases hqj with ⟨b, hb⟩
    have hval := congrArg Fin.val hb
    split_ifs at hval <;> simp only [ancWire_val, dataWire_val] at hval
    · exact hij (Fin.ext (by omega))
    · omega
    · omega
    · exact hij (Fin.ext (by omega))

/-- Exact unitary equivalence of the 2-layer parallel `CP_1` schedule with `stageCP1 n`. -/
theorem cp1Layered_matrix_eq (n : ℕ) :
    reindexCircuitMatrix (cp1Layered n).flatten = stageCP1 n := by
  have hlayer : ∀ (L : List (Fin n)), L.Nodup →
      ∀ (f : Fin n → Fin (2 * n)) (u : Bool × Bool),
        reindexCircuitMatrix (L.map fun i => placedCtrlPauli (f i) i u) =
          ancillaFactorMatrix (fun _ => 1)
            (fun a k => if k ∈ L then
              (if ancBit a (f k) then singlePauli u else 1) else 1) := by
    intro L hnd f u
    induction L with
    | nil =>
      simp only [List.map_nil, reindexCircuitMatrix_nil, List.not_mem_nil, ↓reduceIte]
      exact (ancillaFactorMatrix_one n).symm
    | cons i L ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hiL, hndL⟩
      rw [List.map_cons, reindexCircuitMatrix_cons, ih hndL, placedCtrlPauli_reindexed,
        ancillaFactorMatrix_mul]
      congr 1
      · funext a; simp
      · funext a k
        by_cases hki : k = i
        · subst hki; simp [hiL]
        · simp [hki]
  rw [cp1Layered, List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil,
    reindexCircuitMatrix_append]
  have hX := hlayer (List.finRange n) (List.nodup_finRange n)
    (fun i => ⟨2 * i.1 + 1, by omega⟩) (true, false)
  have hZ := hlayer (List.finRange n) (List.nodup_finRange n)
    (fun i => ⟨2 * i.1, by omega⟩) (false, true)
  rw [hX, hZ, ancillaFactorMatrix_mul, stageCP1_eq_filterPostUnitary,
    filterPostUnitary_eq_blockDiagAncilla]
  ext ⟨a, y⟩ ⟨b, w⟩
  simp only [ancillaFactorMatrix_apply, blockDiagAncilla_apply, one_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hprod_eq :
        (∏ j : Fin n,
          ((if a.1 j then pauliZ else 1) * (if a.2 j then pauliX else 1)) (y j) (w j)) =
        (pauliZPow a.1 * pauliXPow a.2) y w := by
      have hfactor : ∀ j : Fin n,
          ((if a.1 j then pauliZ else 1) * (if a.2 j then pauliX else 1)) (y j) (w j) =
            (if w j = (y + a.2) j then (signVal (a.1 j && y j) : ℂ) else 0) := fun j => by
        have hadd : (y + a.2) j = (y j ^^ a.2 j) := rfl
        rw [hadd]
        cases a.1 j <;> cases a.2 j <;> cases y j <;> cases w j <;>
          simp [Matrix.mul_apply, pauliZ_apply, pauliX_apply, signVal]
      simp_rw [hfactor]
      have hlhs : (pauliZPow a.1 * pauliXPow a.2) y w =
          if w = y + a.2 then (signVal (a.1 ⬝ᵥ y) : ℂ) else 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single y
          (fun t _ ht => by simp [pauliZPow_apply, Ne.symm ht]) (by simp),
          pauliZPow_apply, pauliXPow_apply]
        simp only [↓reduceIte]
        split_ifs <;> simp
      rw [hlhs]
      by_cases hw : w = y + a.2
      · simp only [hw, ↓reduceIte]
        have hsum : (signVal (a.1 ⬝ᵥ y) : ℂ) = ∏ j : Fin n, (signVal (a.1 j && y j) : ℂ) := by
          rw [dotProduct]
          have hs : ∀ (s : Finset (Fin n)) (f : Fin n → Bool),
              (signVal (∑ j ∈ s, f j) : ℂ) = ∏ j ∈ s, (signVal (f j) : ℂ) := by
            intro s f
            induction s using Finset.induction with
            | empty => simp [show (0 : Bool) = false from rfl]
            | insert c t hct ihs =>
              rw [Finset.sum_insert hct, Finset.prod_insert hct, ← ihs]
              exact_mod_cast signVal_xor (f c) (∑ j ∈ t, f j)
          exact hs Finset.univ (fun j => a.1 j * y j)
        exact hsum.symm
      · simp only [hw, ↓reduceIte]
        have hex : ∃ j : Fin n, w j ≠ (y + a.2) j := by
          by_contra h; push Not at h; exact hw (funext h)
        obtain ⟨j₀, hj₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [hj₀, ↓reduceIte])
    rw [← hprod_eq]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [List.mem_finRange, ↓reduceIte, ancBit_even, ancBit_odd,
      singlePauli_false_true, singlePauli_true_false]
  · simp [hab]

/-- **Formalization-note witness** (Construction `main.tex:148`): for every `n ≥ 1`, Stage `CP_1`
cannot be executed in a single parallel layer of disjoint two-qubit gates because `Ctrl(X_0)` and
`Ctrl(Z_0)` share data wire `s_0` (`wireGateCount (dataWire 0) (cp1Circuit n) = 2`). -/
theorem cp1Circuit_not_single_parallel_layer {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsParallelLayer (cp1Circuit n) := by
  intro hpar
  have hle := wireGateCount_le_one_of_isParallelLayer hpar (dataWire ⟨0, hn⟩)
  have hge : 2 ≤ wireGateCount (dataWire ⟨0, hn⟩) (cp1Circuit n) := by
    have hmem : (⟨0, hn⟩ : Fin n) ∈ (List.finRange n).reverse := by simp
    obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hmem
    rw [cp1Circuit_eq_flatMap, hsplit, List.flatMap_append, List.flatMap_cons, wireGateCount,
      List.filter_append, List.filter_append, List.length_append, List.length_append]
    have h2 : ([placedCtrlPauli ⟨2 * (⟨0, hn⟩ : Fin n).1 + 1, by omega⟩ ⟨0, hn⟩ (true, false),
        placedCtrlPauli ⟨2 * (⟨0, hn⟩ : Fin n).1, by omega⟩ ⟨0, hn⟩ (false, true)].filter
        fun g => decide (dataWire ⟨0, hn⟩ ∈ gateWireSet g)).length = 2 := by
      have hm1 : dataWire ⟨0, hn⟩ ∈
          gateWireSet (placedCtrlPauli ⟨2 * (⟨0, hn⟩ : Fin n).1 + 1, by omega⟩
            ⟨0, hn⟩ (true, false)) := by
        simp only [gateWireSet, Finset.mem_image, Finset.mem_univ, true_and,
          placedCtrlPauli_wires_apply]
        exact ⟨⟨1, by rw [placedCtrlPauli_arity]; omega⟩, rfl⟩
      have hm2 : dataWire ⟨0, hn⟩ ∈
          gateWireSet (placedCtrlPauli ⟨2 * (⟨0, hn⟩ : Fin n).1, by omega⟩
            ⟨0, hn⟩ (false, true)) := by
        simp only [gateWireSet, Finset.mem_image, Finset.mem_univ, true_and,
          placedCtrlPauli_wires_apply]
        exact ⟨⟨1, by rw [placedCtrlPauli_arity]; omega⟩, rfl⟩
      simp only [List.filter_cons, List.filter_nil, hm1, hm2, decide_true, ↓reduceIte,
        List.length_cons, List.length_nil]
    rw [h2]
    omega
  omega

/-- Diagonal pipelined layer `t` of Stage `CP_n`: executes `Ctrl_{r}(P_{r, j})` for every
`(r, j)` with `r + j = t` and `P_{r, j} ≠ I`. -/
noncomputable def cpnPipelineLayer {n : ℕ} (T : StabilizerTableau (Fin n)) (t : ℕ) :
    Circuit (2 * n + n) :=
  (List.finRange (2 * n)).flatMap fun r =>
    if h : r.1 ≤ t ∧ t - r.1 < n then
      let j : Fin n := ⟨t - r.1, h.2⟩
      let u := tableauEntry T r j
      if u.1 || u.2 then [placedCtrlPauli r j u] else []
    else []

/-- Single parallel layer of ancilla `Z` gates implementing all `-1` signs of Stage `CP_n`. -/
noncomputable def cpnSignLayer {n : ℕ} (T : StabilizerTableau (Fin n)) : Circuit (2 * n + n) :=
  (List.finRange (2 * n)).flatMap fun r =>
    if tableauRowSign T r then [placedAncZ r] else []

/-- Explicit linear-depth parallel schedule for `CP_n ++ CP_1`:
1 ancilla-sign layer + `3n` diagonal two-qubit `CP_n` layers + 2 parallel `CP_1` layers
(total depth `3n + 3`, and `3n + 2` two-qubit layers — strictly linear in `n`, confirming
Abstract `main.tex:42`). -/
noncomputable def pipelinedCPnCP1Layers {n : ℕ} (T : StabilizerTableau (Fin n)) :
    List (Circuit (2 * n + n)) :=
  [cpnSignLayer T] ++ ((List.range (3 * n)).map (cpnPipelineLayer T)) ++ cp1Layered n

theorem pipelinedCPnCP1Layers_depth {n : ℕ} (T : StabilizerTableau (Fin n)) :
    (pipelinedCPnCP1Layers T).length = 3 * n + 3 := by
  simp [pipelinedCPnCP1Layers, cp1Layered]

/-- **Validity of the linear-depth pipelined schedule**: every layer of `pipelinedCPnCP1Layers T`
is a genuine parallel layer with pairwise disjoint gate wires. -/
theorem pipelinedCPnCP1Layers_valid {n : ℕ} (T : StabilizerTableau (Fin n)) :
    IsValidLayeredCircuit (pipelinedCPnCP1Layers T) := by
  intro L hL
  simp only [pipelinedCPnCP1Layers, List.mem_append, List.mem_singleton, List.mem_map] at hL
  rcases hL with (rfl | ⟨t, _, rfl⟩) | hcp1
  · -- Ancilla sign layer: distinct ancilla wires `r₁ ≠ r₂`
    have hgen : ∀ R : List (Fin (2 * n)), R.Nodup →
        IsParallelLayer (R.flatMap fun r => if tableauRowSign T r then [placedAncZ r] else []) := by
      intro R hnd
      induction R with
      | nil => simp [IsParallelLayer]
      | cons r R ih =>
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hrR, hndR⟩
        rw [List.flatMap_cons]
        cases hs : tableauRowSign T r
        · simpa using ih hndR
        · simp only [↓reduceIte, List.cons_append, List.nil_append]
          rw [IsParallelLayer, List.pairwise_cons]
          refine ⟨?_, ih hndR⟩
          intro g hg
          rw [List.mem_flatMap] at hg
          obtain ⟨r', hr', hg'⟩ := hg
          cases hs' : tableauRowSign T r'
          · simp [hs'] at hg'
          · simp only [hs', ↓reduceIte, List.mem_singleton] at hg'
            subst hg'
            have hne : r ≠ r' := fun h => hrR (h ▸ hr')
            rw [Finset.disjoint_left]
            intro q hq1 hq2
            simp only [gateWireSet, Finset.mem_image, Finset.mem_univ, true_and,
              placedAncZ_wires_apply] at hq1 hq2
            rcases hq1 with ⟨_, rfl⟩
            rcases hq2 with ⟨_, hq2⟩
            exact hne (Fin.ext (by
              have := congrArg Fin.val hq2; simpa only [ancWire_val] using this.symm))
    exact hgen (List.finRange (2 * n)) (List.nodup_finRange (2 * n))
  · -- Diagonal pipeline layer `t`: if `r₁ + j₁ = t = r₂ + j₂` with `r₁ ≠ r₂`, then `j₁ ≠ j₂`!
    have hgen : ∀ R : List (Fin (2 * n)), R.Nodup →
        IsParallelLayer (R.flatMap fun r =>
          if h : r.1 ≤ t ∧ t - r.1 < n then
            let j : Fin n := ⟨t - r.1, h.2⟩
            let u := tableauEntry T r j
            if u.1 || u.2 then [placedCtrlPauli r j u] else []
          else []) := by
      intro R hnd
      induction R with
      | nil => simp [IsParallelLayer]
      | cons r R ih =>
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hrR, hndR⟩
        rw [List.flatMap_cons]
        by_cases hrt : r.1 ≤ t ∧ t - r.1 < n
        · simp only [eq_true hrt, ↓reduceDIte]
          cases hu : (tableauEntry T r ⟨t - r.1, hrt.2⟩).1 || (tableauEntry T r ⟨t - r.1, hrt.2⟩).2
          · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
            exact ih hndR
          · simp only [↓reduceIte, List.cons_append, List.nil_append]
            rw [IsParallelLayer, List.pairwise_cons]
            refine ⟨?_, ih hndR⟩
            intro g hg
            rw [List.mem_flatMap] at hg
            obtain ⟨r', hr', hg'⟩ := hg
            by_cases hrt' : r'.1 ≤ t ∧ t - r'.1 < n
            · simp only [eq_true hrt', ↓reduceDIte] at hg'
              cases hu' : (tableauEntry T r' ⟨t - r'.1, hrt'.2⟩).1 ||
                  (tableauEntry T r' ⟨t - r'.1, hrt'.2⟩).2
              · simp [hu'] at hg'
              · simp only [hu', ↓reduceIte, List.mem_singleton] at hg'
                subst hg'
                have hne : r ≠ r' := fun h => hrR (h ▸ hr')
                rw [Finset.disjoint_left]
                intro q hq1 hq2
                simp only [gateWireSet, Finset.mem_image, Finset.mem_univ, true_and,
                  placedCtrlPauli_wires_apply] at hq1 hq2
                rcases hq1 with ⟨a, rfl⟩
                rcases hq2 with ⟨b, hb⟩
                have hval := congrArg Fin.val hb
                split_ifs at hval <;> simp only [ancWire_val, dataWire_val] at hval
                · exact hne (Fin.ext hval.symm)
                · omega
                · omega
                · exact hne (Fin.ext (by omega))
            · simp [eq_false hrt'] at hg'
        · simp only [eq_false hrt, ↓reduceDIte, List.nil_append]
          exact ih hndR
    exact hgen (List.finRange (2 * n)) (List.nodup_finRange (2 * n))
  · exact cp1Layered_valid n L hcp1

/-- **Exact unitary equivalence of the linear-depth pipelined schedule**:
the flattened circuit `(pipelinedCPnCP1Layers T).flatten` realizes
`stageCP1 n * stageCPnOfTableau T` identically. -/
theorem pipelinedCPnCP1Layers_matrix_eq {n : ℕ} (T : StabilizerTableau (Fin n)) :
    reindexCircuitMatrix (pipelinedCPnCP1Layers T).flatten =
      stageCP1 n * stageCPnOfTableau T := by
  have hsign :
      reindexCircuitMatrix (cpnSignLayer T) =
        ancillaFactorMatrix
          (fun a => ∏ r : Fin (2 * n), if ancBit a r then (signVal (tableauRowSign T r) : ℂ) else 1)
          (fun _ _ => 1) := by
    have hgen : ∀ R : List (Fin (2 * n)), R.Nodup →
        reindexCircuitMatrix
            (R.flatMap fun r => if tableauRowSign T r then [placedAncZ r] else []) =
          ancillaFactorMatrix
            (fun a => ∏ r ∈ R.toFinset,
              if ancBit a r then (signVal (tableauRowSign T r) : ℂ) else 1)
            (fun _ _ => 1) := by
      intro R hnd
      induction R with
      | nil =>
        simp only [List.flatMap_nil, reindexCircuitMatrix_nil, List.toFinset_nil, Finset.prod_empty]
        exact (ancillaFactorMatrix_one n).symm
      | cons r R ih =>
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hrR, hndR⟩
        rw [List.flatMap_cons, reindexCircuitMatrix_append, ih hndR]
        have hr_not : r ∉ R.toFinset := by simpa using hrR
        have hhead :
            reindexCircuitMatrix (if tableauRowSign T r then [placedAncZ r] else []) =
              ancillaFactorMatrix
                (fun a => if ancBit a r then (signVal (tableauRowSign T r) : ℂ) else 1)
                (fun _ _ => 1) := by
          cases hs : tableauRowSign T r
          · simp only [Bool.false_eq_true, ↓reduceIte, reindexCircuitMatrix_nil, signVal_false,
              Complex.ofReal_one, ite_self]
            exact (ancillaFactorMatrix_one n).symm
          · simp only [↓reduceIte, reindexCircuitMatrix_cons, reindexCircuitMatrix_nil,
              Matrix.one_mul, signVal_true, Complex.ofReal_neg, Complex.ofReal_one]
            rw [placedAncZ_reindexed r]
            congr 1; funext a; cases ancBit a r <;> simp [signVal]
        rw [hhead, ancillaFactorMatrix_mul]
        congr 1
        · funext a
          rw [List.toFinset_cons, Finset.prod_insert hr_not, mul_comm]
        · funext a j; simp
    have h1 := hgen (List.finRange (2 * n)) (List.nodup_finRange (2 * n))
    have hto : (List.finRange (2 * n)).toFinset = Finset.univ := by ext r; simp
    simpa [cpnSignLayer, hto] using h1
  have hlayer : ∀ t : ℕ,
      reindexCircuitMatrix (cpnPipelineLayer T t) =
        ancillaFactorMatrix (fun _ => 1)
          (fun a j =>
            if h : j.1 ≤ t ∧ t - j.1 < 2 * n then
              let r : Fin (2 * n) := ⟨t - j.1, h.2⟩
              if ancBit a r then singlePauli (tableauEntry T r j) else 1
            else 1) := by
    intro t
    have hgen : ∀ R : List (Fin (2 * n)), R.Nodup →
        reindexCircuitMatrix
            (R.flatMap fun r =>
              if h : r.1 ≤ t ∧ t - r.1 < n then
                let j : Fin n := ⟨t - r.1, h.2⟩
                let u := tableauEntry T r j
                if u.1 || u.2 then [placedCtrlPauli r j u] else []
              else []) =
          ancillaFactorMatrix (fun _ => 1)
            (fun a j =>
              if h : j.1 ≤ t ∧ t - j.1 < 2 * n then
                let r : Fin (2 * n) := ⟨t - j.1, h.2⟩
                if r ∈ R then (if ancBit a r then singlePauli (tableauEntry T r j) else 1) else 1
              else 1) := by
      intro R hnd
      induction R with
      | nil =>
        simp only [List.flatMap_nil, reindexCircuitMatrix_nil, List.not_mem_nil, ↓reduceIte,
          dite_eq_ite, ite_self]
        exact (ancillaFactorMatrix_one n).symm
      | cons r R ih =>
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hrR, hndR⟩
        rw [List.flatMap_cons, reindexCircuitMatrix_append, ih hndR]
        by_cases hrt : r.1 ≤ t ∧ t - r.1 < n
        · simp only [eq_true hrt, ↓reduceDIte]
          have hhead :
              reindexCircuitMatrix
                  (let j : Fin n := ⟨t - r.1, hrt.2⟩
                   let u := tableauEntry T r j
                   if u.1 || u.2 then [placedCtrlPauli r j u] else []) =
                ancillaFactorMatrix (fun _ => 1)
                  (fun a k => if k = ⟨t - r.1, hrt.2⟩ then
                    (if ancBit a r then singlePauli (tableauEntry T r k) else 1) else 1) := by
            dsimp only
            cases hu : (tableauEntry T r ⟨t - r.1, hrt.2⟩).1 ||
                (tableauEntry T r ⟨t - r.1, hrt.2⟩).2
            · simp only [Bool.false_eq_true, ↓reduceIte, reindexCircuitMatrix_nil]
              have hI : singlePauli (tableauEntry T r ⟨t - r.1, hrt.2⟩) = 1 := by
                rcases h : tableauEntry T r ⟨t - r.1, hrt.2⟩ with ⟨x, z⟩
                rw [h] at hu; cases x <;> cases z <;> simp at hu ⊢
              have h1 : (fun (a : AncillaBasis (Fin n)) (k : Fin n) =>
                  if k = ⟨t - r.1, hrt.2⟩ then
                    (if ancBit a r then singlePauli (tableauEntry T r k) else 1) else 1) =
                  fun _ _ => 1 := by
                funext a k
                by_cases hk : k = ⟨t - r.1, hrt.2⟩
                · subst hk; simp [hI]
                · simp [hk]
              rw [h1, ancillaFactorMatrix_one]
            · simp only [↓reduceIte, reindexCircuitMatrix_cons, reindexCircuitMatrix_nil,
                Matrix.one_mul, placedCtrlPauli_reindexed]
              congr 1; funext a k
              by_cases hk : k = ⟨t - r.1, hrt.2⟩
              · subst hk; simp
              · simp [hk]
          rw [hhead, ancillaFactorMatrix_mul]
          congr 1
          · funext a; simp
          · funext a k
            by_cases hk : k = ⟨t - r.1, hrt.2⟩
            · subst hk
              have hkt : (t - r.1) ≤ t ∧ t - (t - r.1) < 2 * n := by omega
              have hreq : (⟨t - (t - r.1), hkt.2⟩ : Fin (2 * n)) = r := Fin.ext (by dsimp; omega)
              simp only [eq_true hkt, ↓reduceDIte, hreq, hrR, ↓reduceIte, List.mem_cons_self,
                Matrix.one_mul]
            · by_cases hkt : k.1 ≤ t ∧ t - k.1 < 2 * n
              · have hne : (⟨t - k.1, hkt.2⟩ : Fin (2 * n)) ≠ r := by
                  intro h; apply hk; apply Fin.ext
                  have hval := congrArg Fin.val h; dsimp at hval ⊢; omega
                simp only [eq_true hkt, ↓reduceDIte, hk, ↓reduceIte, List.mem_cons, hne, false_or,
                  Matrix.mul_one]
              · simp only [eq_false hkt, ↓reduceDIte, hk, ↓reduceIte, Matrix.mul_one]
        · simp only [eq_false hrt, ↓reduceDIte, reindexCircuitMatrix_nil, Matrix.mul_one]
          congr 1; funext a k
          by_cases hkt : k.1 ≤ t ∧ t - k.1 < 2 * n
          · have hne : (⟨t - k.1, hkt.2⟩ : Fin (2 * n)) ≠ r := by
              intro h; apply hrt
              have hval := congrArg Fin.val h; dsimp at hval; omega
            simp only [eq_true hkt, ↓reduceDIte, List.mem_cons, hne, false_or]
          · simp only [eq_false hkt, ↓reduceDIte]
    have h1 := hgen (List.finRange (2 * n)) (List.nodup_finRange (2 * n))
    simpa [cpnPipelineLayer] using h1
  -- Accumulate `m` diagonal layers `t = 0, ..., m - 1`
  have hpipe_accum : ∀ m : ℕ,
      reindexCircuitMatrix (((List.range m).map (cpnPipelineLayer T)).flatten) =
        ancillaFactorMatrix (fun _ => 1)
          (fun a j =>
            ((List.finRange (2 * n)).filter fun r => r.1 + j.1 < m).foldl
              (fun acc r => (if ancBit a r then singlePauli (tableauEntry T r j) else 1) * acc)
              1) := by
    intro m
    induction m with
    | zero =>
      simp only [List.range_zero, List.map_nil, List.flatten_nil, reindexCircuitMatrix_nil]
      rw [← ancillaFactorMatrix_one n]
      congr 1; funext a j
      have hfilt : ((List.finRange (2 * n)).filter fun r => decide (r.1 + j.1 < 0)) = [] := by
        rw [List.filter_eq_nil_iff]; intro r _; simp
      rw [hfilt]; rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, reindexCircuitMatrix_append, ih,
        hlayer m, ancillaFactorMatrix_mul]
      congr 1
      · funext a; simp
      · funext a j
        have hstep :
            ((List.finRange (2 * n)).filter fun r => r.1 + j.1 < m + 1) =
              ((List.finRange (2 * n)).filter fun r => r.1 + j.1 < m) ++
                if h : j.1 ≤ m ∧ m - j.1 < 2 * n then [⟨m - j.1, h.2⟩] else [] := by
          apply List.map_injective_iff.mpr Fin.val_injective
          have hval_fin : (List.finRange (2 * n)).map Fin.val = List.range (2 * n) := by
            apply List.ext_getElem <;> simp
          have hfilt_val : ∀ (p : ℕ → Bool),
              ((List.finRange (2 * n)).filter fun r => p r.1).map Fin.val =
                (List.range (2 * n)).filter p := fun p => by
            change ((List.finRange (2 * n)).filter (p ∘ Fin.val)).map Fin.val = _
            rw [← List.filter_map, hval_fin]
          have hgen : ∀ k : ℕ,
              (List.range k).filter (fun r => decide (r + j.1 < m + 1)) =
                (List.range k).filter (fun r => decide (r + j.1 < m)) ++
                  if j.1 ≤ m ∧ m - j.1 < k then [m - j.1] else [] := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [List.range_succ, List.filter_append, List.filter_append, ihk]
              simp only [List.filter_cons, List.filter_nil]
              by_cases hlt : k + j.1 < m
              · have hlt1 : k + j.1 < m + 1 := by omega
                have hno1 : ¬ (j.1 ≤ m ∧ m - j.1 < k) := by omega
                have hno2 : ¬ (j.1 ≤ m ∧ m - j.1 < k + 1) := by omega
                simp only [hlt, hlt1, decide_true, ↓reduceIte, eq_false hno1, eq_false hno2,
                  List.append_nil]
              · by_cases heq : k + j.1 = m
                · have hlt1 : k + j.1 < m + 1 := by omega
                  have hno1 : ¬ (j.1 ≤ m ∧ m - j.1 < k) := by omega
                  have hyes2 : j.1 ≤ m ∧ m - j.1 < k + 1 := by omega
                  simp only [hlt, hlt1, decide_false, decide_true, Bool.false_eq_true,
                    eq_false hno1, eq_true hyes2, ↓reduceIte, List.append_nil]
                  congr 2; omega
                · have hno_lt1 : ¬ (k + j.1 < m + 1) := by omega
                  by_cases hyes1 : j.1 ≤ m ∧ m - j.1 < k
                  · have hyes2 : j.1 ≤ m ∧ m - j.1 < k + 1 := by omega
                    simp only [hlt, hno_lt1, decide_false, Bool.false_eq_true, ↓reduceIte,
                      eq_true hyes1, eq_true hyes2, List.append_nil]
                  · have hno2 : ¬ (j.1 ≤ m ∧ m - j.1 < k + 1) := by omega
                    simp only [hlt, hno_lt1, decide_false, Bool.false_eq_true, ↓reduceIte,
                      eq_false hyes1, eq_false hno2, List.append_nil]
          rw [hfilt_val (fun r => decide (r + j.1 < m + 1)), List.map_append,
            hfilt_val (fun r => decide (r + j.1 < m)), hgen (2 * n)]
          congr 1
          by_cases hm : j.1 ≤ m ∧ m - j.1 < 2 * n
          · simp [eq_true hm]
          · simp [eq_false hm]
        rw [hstep, List.foldl_append]
        by_cases hm : j.1 ≤ m ∧ m - j.1 < 2 * n
        · simp [eq_true hm]
        · simp [eq_false hm]
  -- Compute `cpnCircuit T` in the exact same `ancillaFactorMatrix` normal form!
  have hcpn_norm :
      reindexCircuitMatrix (cpnCircuit T) =
        ancillaFactorMatrix
          (fun a => ∏ r : Fin (2 * n), if ancBit a r then (signVal (tableauRowSign T r) : ℂ) else 1)
          (fun a j =>
            (List.finRange (2 * n)).foldl
              (fun acc r => (if ancBit a r then singlePauli (tableauEntry T r j) else 1) * acc)
              1) := by
    have hgen : ∀ R : List (Fin (2 * n)), R.Nodup →
        reindexCircuitMatrix (R.flatMap (cpnRowCircuit T)) =
          ancillaFactorMatrix
            (fun a => ∏ r ∈ R.toFinset,
              if ancBit a r then (signVal (tableauRowSign T r) : ℂ) else 1)
            (fun a j =>
              R.foldl
                (fun acc r => (if ancBit a r then singlePauli (tableauEntry T r j) else 1) * acc)
                1) := by
      intro R hnd
      induction R using List.reverseRecOn with
      | nil =>
        simp only [List.flatMap_nil, reindexCircuitMatrix_nil, List.toFinset_nil, Finset.prod_empty,
          List.foldl_nil]
        exact (ancillaFactorMatrix_one n).symm
      | append_singleton R r ih =>
        have hndR : R.Nodup := (List.nodup_append.mp hnd).1
        have hrR : r ∉ R := fun hr => (List.nodup_append.mp hnd).2.2 r hr r (by simp) rfl
        rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          reindexCircuitMatrix_append, ih hndR, cpnRowCircuit_reindexed, ancillaFactorMatrix_mul]
        congr 1
        · funext a
          have hr_not : r ∉ R.toFinset := by simpa using hrR
          have hto : (R ++ [r]).toFinset = insert r R.toFinset := by ext x; simp
          rw [hto, Finset.prod_insert hr_not]
        · funext a j
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 := hgen (List.finRange (2 * n)) (List.nodup_finRange (2 * n))
    have hto : (List.finRange (2 * n)).toFinset = Finset.univ := by ext r; simp
    simpa [cpnCircuit_eq_flatMap, hto] using h1
  -- Assemble all three parts of `pipelinedCPnCP1Layers T`!
  rw [pipelinedCPnCP1Layers, List.flatten_append, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, reindexCircuitMatrix_append, reindexCircuitMatrix_append,
    cp1Layered_matrix_eq, ← cpnCircuit_matrix_eq, hpipe_accum (3 * n), hsign,
    ancillaFactorMatrix_mul, hcpn_norm]
  congr 1
  congr 1
  · funext a; simp
  · funext a j
    have hall : ((List.finRange (2 * n)).filter fun r => r.1 + j.1 < 3 * n) =
        List.finRange (2 * n) := by
      rw [List.filter_eq_self]
      intro r _
      simp only [decide_eq_true_eq]
      omega
    rw [hall, Matrix.mul_one]

/-- If a stabilizer tableau `T` has a non-identity Pauli on data qubit `j₀` in every one of its
`2 * n` rows, then `cpnCircuit T ++ cp1Circuit n` applies exactly `2 * n + 2` gates to
`dataWire j₀` (`2n` in `CP_n` plus `2` in `CP_1`). -/
theorem wireGateCount_cpnCircuit_add_cp1Circuit_of_all_active {n : ℕ}
    (T : StabilizerTableau (Fin n)) (j₀ : Fin n)
    (hactive : ∀ r : Fin (2 * n), (tableauEntry T r j₀).1 || (tableauEntry T r j₀).2 = true) :
    wireGateCount (dataWire j₀) (cpnCircuit T ++ cp1Circuit n) = 2 * n + 2 := by
  have hmem_ctrl : ∀ (r : Fin (2 * n)) (u : Bool × Bool),
      dataWire j₀ ∈ gateWireSet (placedCtrlPauli r j₀ u) := fun r u => by
    simp only [gateWireSet, Finset.mem_image, Finset.mem_univ, true_and,
      placedCtrlPauli_wires_apply]
    exact ⟨⟨1, by rw [placedCtrlPauli_arity]; omega⟩, rfl⟩
  have hnot_ctrl : ∀ (r : Fin (2 * n)) {j : Fin n} (hj : j ≠ j₀) (u : Bool × Bool),
      dataWire j₀ ∉ gateWireSet (placedCtrlPauli r j u) := fun r j hj u => by
    simp only [gateWireSet, Finset.mem_image, Finset.mem_univ, true_and,
      placedCtrlPauli_wires_apply]
    rintro ⟨a, ha⟩
    have hval := congrArg Fin.val ha
    split_ifs at hval <;> simp only [ancWire_val, dataWire_val] at hval
    · omega
    · exact hj (Fin.ext (by omega))
  have hcpn_count : wireGateCount (dataWire j₀) (cpnCircuit T) = 2 * n := by
    have hrow : ∀ r : Fin (2 * n),
        wireGateCount (dataWire j₀) (cpnRowCircuit T r) = 1 := by
      intro r
      have hsign : wireGateCount (dataWire j₀)
          (if tableauRowSign T r then [placedAncZ r] else []) = 0 := by
        cases tableauRowSign T r
        · rfl
        · have hnot : dataWire j₀ ∉ gateWireSet (placedAncZ r) := by
            simp only [gateWireSet, Finset.mem_image, Finset.mem_univ, true_and,
              placedAncZ_wires_apply]
            rintro ⟨_, h⟩
            have hval := congrArg Fin.val h
            simp only [ancWire_val, dataWire_val] at hval
            omega
          simp [wireGateCount, hnot]
      have htail : ∀ L : List (Fin n), L.Nodup →
          wireGateCount (dataWire j₀)
              (L.flatMap fun j =>
                let u := tableauEntry T r j
                if u.1 || u.2 then [placedCtrlPauli r j u] else []) =
            if j₀ ∈ L then 1 else 0 := by
        intro L hnd
        induction L with
        | nil => simp [wireGateCount]
        | cons j L ih =>
          rw [List.nodup_cons] at hnd
          rcases hnd with ⟨hjL, hndL⟩
          rw [List.flatMap_cons, wireGateCount, List.filter_append, List.length_append]
          change wireGateCount (dataWire j₀) _ + wireGateCount (dataWire j₀) _ = _
          rw [ih hndL]
          by_cases hj : j = j₀
          · subst hj
            have hnt : (tableauEntry T r j).1 = true ∨ (tableauEntry T r j).2 = true := by
              simpa [Bool.or_eq_true] using hactive r
            simp [hnt, hjL, wireGateCount, hmem_ctrl]
          · have hnot := hnot_ctrl r hj (tableauEntry T r j)
            have h0 : wireGateCount (dataWire j₀)
                (if (tableauEntry T r j).1 || (tableauEntry T r j).2 then
                  [placedCtrlPauli r j (tableauEntry T r j)] else []) = 0 := by
              cases (tableauEntry T r j).1 || (tableauEntry T r j).2
              · rfl
              · simp [wireGateCount, hnot]
            rw [h0, zero_add]
            simp [Ne.symm hj]
      rw [cpnRowCircuit_eq_append, wireGateCount, List.filter_append, List.length_append]
      change wireGateCount (dataWire j₀) _ + wireGateCount (dataWire j₀) _ = 1
      rw [hsign, zero_add, htail (List.finRange n) (List.nodup_finRange n)]
      simp
    have hflat : ∀ R : List (Fin (2 * n)),
        wireGateCount (dataWire j₀) (R.flatMap (cpnRowCircuit T)) = R.length := by
      intro R
      induction R with
      | nil => simp [wireGateCount]
      | cons r R ih =>
        rw [List.flatMap_cons, wireGateCount, List.filter_append, List.length_append]
        change wireGateCount (dataWire j₀) (cpnRowCircuit T r) +
          wireGateCount (dataWire j₀) (R.flatMap (cpnRowCircuit T)) = _
        rw [hrow r, ih, List.length_cons]
        omega
    rw [cpnCircuit_eq_flatMap, hflat, List.length_finRange]
  have hcp1_count : wireGateCount (dataWire j₀) (cp1Circuit n) = 2 := by
    have hgen : ∀ L : List (Fin n), L.Nodup →
        wireGateCount (dataWire j₀)
            (L.flatMap fun i =>
              [placedCtrlPauli ⟨2 * i.1 + 1, by omega⟩ i (true, false),
                placedCtrlPauli ⟨2 * i.1, by omega⟩ i (false, true)]) =
          if j₀ ∈ L then 2 else 0 := by
      intro L hnd
      induction L with
      | nil => simp [wireGateCount]
      | cons i L ih =>
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hiL, hndL⟩
        rw [List.flatMap_cons, wireGateCount, List.filter_append, List.length_append]
        change wireGateCount (dataWire j₀) _ + wireGateCount (dataWire j₀) _ = _
        rw [ih hndL]
        by_cases hi : i = j₀
        · subst hi
          simp [hiL, wireGateCount, hmem_ctrl]
        · have hn1 := hnot_ctrl ⟨2 * i.1 + 1, by omega⟩ hi (true, false)
          have hn2 := hnot_ctrl ⟨2 * i.1, by omega⟩ hi (false, true)
          simp [wireGateCount, hn1, hn2, Ne.symm hi]
    rw [cp1Circuit_eq_flatMap,
      hgen (List.finRange n).reverse (List.nodup_reverse.mpr (List.nodup_finRange n))]
    simp
  rw [wireGateCount, List.filter_append, List.length_append]
  exact congrArg₂ (· + ·) hcpn_count hcp1_count

end Papers.arxiv_2511_19732

