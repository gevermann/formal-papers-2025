module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24982.Defs

import Mathlib.Tactic.FinCases

/-!
# Gate Counts, Causal DAG Circuit Depth, and Clifford+T Layer Decomposition

This module defines exact gate counts (`gateCount`, `toffoliCount`, `tCount`) and causal DAG
non-Clifford depths (`gateDepth`, `toffoliDepth`, `tDepth`) on `Cslib.Quantum.Circuit n`,
establishes their algebraic composition and parallelism laws, and proves the exact causal-layer
decomposition (`exists_cliffordT_layered_decomp`) of any Clifford+T circuit.

## Main definitions

- `gateCount`, `toffoliCount`, `tCount`: counts of costly gates in a circuit.
- `depthStep`, `depthVec`, `gateDepth`, `toffoliDepth`, `tDepth`: causal DAG depth with respect to
  a costly gate set `G`.

## Main results

- `gateDepth_append_le`, `gateDepth_eq_zero_of_disjoint`, `gateDepth_mapWires`,
  `gateDepth_append_disjoint`, `gateDepth_of_disjoint_wires`, `gateDepth_flatten_disjoint`.
- `PlacedGate.commute_of_disjoint`: placed gates on disjoint wire sets commute.
- `exists_cliffordT_layered_decomp`: any Clifford+T circuit of `T`-depth `D` and `T`-count `C`
  factors as `D + 1` Clifford subcircuits interleaved with `D` parallel `T`-gate layers whose
  sizes sum to `C`.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

/-! ### Gate counts -/

/-- Number of gates in circuit `C` belonging to the costly gate set `G`. -/
noncomputable def gateCount {n : ℕ} (G : Set (Σ k, Gate k)) (C : Circuit n) : ℕ := by
  classical
  exact (C.filter fun g ↦ decide (⟨g.arity, g.gate⟩ ∈ G)).length

/-- Number of Toffoli gates in `C`. -/
@[expose] noncomputable def toffoliCount {n : ℕ} (C : Circuit n) : ℕ :=
  gateCount toffoliOnlySet C

/-- Number of `T` gates in `C`. -/
@[expose] noncomputable def tCount {n : ℕ} (C : Circuit n) : ℕ :=
  gateCount tOnlySet C

@[simp]
theorem gateCount_nil {n : ℕ} (G : Set (Σ k, Gate k)) : gateCount G ([] : Circuit n) = 0 := by
  classical
  simp [gateCount]

theorem gateCount_cons {n : ℕ} (G : Set (Σ k, Gate k)) (g : PlacedGate n) (C : Circuit n) :
    gateCount G (g :: C) = (by classical exact if ⟨g.arity, g.gate⟩ ∈ G then 1 else 0) +
      gateCount G C := by
  classical
  unfold gateCount
  by_cases hg : ⟨g.arity, g.gate⟩ ∈ G <;> simp [hg, Nat.add_comm]

theorem gateCount_append {n : ℕ} (G : Set (Σ k, Gate k)) (C D : Circuit n) :
    gateCount G (C ++ D) = gateCount G C + gateCount G D := by
  classical
  simp [gateCount, List.filter_append]

theorem gateCount_mapWires {m N : ℕ} (G : Set (Σ k, Gate k)) (e : Fin m ↪ Fin N)
    (C : Circuit m) : gateCount G (C.mapWires e) = gateCount G C := by
  induction C with
  | nil => simp
  | cons g C ih =>
    simp only [Circuit.mapWires_cons, gateCount_cons, PlacedGate.mapWires, ih]

theorem gateCount_eq_zero_of_disjoint {n : ℕ} {G B : Set (Σ k, Gate k)} {C : Circuit n}
    (hC : Circuit.IsOver B C) (hdisj : Disjoint B G) : gateCount G C = 0 := by
  induction C with
  | nil => simp
  | cons g C ih =>
    rw [gateCount_cons]
    have hnot : ⟨g.arity, g.gate⟩ ∉ G :=
      Set.disjoint_left.mp hdisj (hC g List.mem_cons_self)
    have ih' := ih (fun g' hg' ↦ hC g' (List.mem_cons_of_mem _ hg'))
    simp [hnot, ih']

/-! ### Causal DAG depth -/

/-- Update the per-qubit causal `G`-depth vector after applying a single gate `g`. -/
noncomputable def depthStep {n : ℕ} (G : Set (Σ k, Gate k)) (d : Fin n → ℕ)
    (g : PlacedGate n) : Fin n → ℕ := by
  classical
  let t : ℕ := Finset.univ.sup (fun i : Fin g.arity ↦ d (g.wires i))
  let cost : ℕ := if ⟨g.arity, g.gate⟩ ∈ G then 1 else 0
  exact fun q ↦ if ∃ i, g.wires i = q then t + cost else d q

/-- Per-qubit causal `G`-depth profile of a circuit `C` (gates applied first-to-last). -/
noncomputable def depthVec {n : ℕ} (G : Set (Σ k, Gate k)) (C : Circuit n) : Fin n → ℕ :=
  C.foldl (depthStep G) (fun _ ↦ 0)

/-- Causal DAG `G`-depth of a circuit `C`: the maximum over all qubits of the number of costly
gates from `G` along any causal wire path in `C`. -/
noncomputable def gateDepth {n : ℕ} (G : Set (Σ k, Gate k)) (C : Circuit n) : ℕ :=
  Finset.univ.sup (depthVec G C)

/-- Causal Toffoli-depth of `C`. -/
@[expose] noncomputable def toffoliDepth {n : ℕ} (C : Circuit n) : ℕ :=
  gateDepth toffoliOnlySet C

/-- Causal `T`-depth of `C`. -/
@[expose] noncomputable def tDepth {n : ℕ} (C : Circuit n) : ℕ :=
  gateDepth tOnlySet C

/-- Each qubit's depth is bounded above by the circuit's `gateDepth`. -/
theorem depthVec_le_gateDepth {n : ℕ} (G : Set (Σ k, Gate k)) (C : Circuit n) (q : Fin n) :
    depthVec G C q ≤ gateDepth G C :=
  Finset.le_sup (f := depthVec G C) (Finset.mem_univ q)

/-- If a costly gate `g ∈ C` touches wire `q`, then `1 ≤ depthVec G C q`. -/
theorem one_le_depthVec_of_mem {n : ℕ} (G : Set (Σ k, Gate k)) {C : Circuit n}
    {g : PlacedGate n} (hg : g ∈ C) (hG : ⟨g.arity, g.gate⟩ ∈ G)
    {q : Fin n} (hq : ∃ i, g.wires i = q) : 1 ≤ depthVec G C q := by
  have haux : ∀ (L : Circuit n) (d : Fin n → ℕ), g ∈ L →
      1 ≤ L.foldl (depthStep G) d q := by
    intro L
    induction L with
    | nil => intro _ h; simp at h
    | cons g' L ih =>
      intro d h
      rcases List.mem_cons.mp h with rfl | hL
      · have hstep : 1 ≤ depthStep G d g q := by
          classical
          unfold depthStep
          rw [ite_eq_left hq, ite_eq_left hG]; omega
        have hge : ∀ (L' : Circuit n) (d' : Fin n → ℕ),
            d' q ≤ L'.foldl (depthStep G) d' q := by
          intro L'; induction L' with
          | nil => intro _; exact le_rfl
          | cons g'' L'' ih'' =>
            intro d'
            refine le_trans ?_ (ih'' _)
            classical
            unfold depthStep
            by_cases h' : ∃ i, g''.wires i = q
            · rw [ite_eq_left h']
              obtain ⟨i, rfl⟩ := h'
              exact le_trans (Finset.le_sup (f := fun j : Fin g''.arity ↦ d' (g''.wires j))
                (Finset.mem_univ i)) (Nat.le_add_right _ _)
            · rw [ite_eq_right h']
        exact le_trans hstep (hge L _)
      · exact ih _ hL
  exact haux C (fun _ ↦ 0) hg

/-- Appending a prefix circuit never decreases the causal depth of any wire. -/
theorem gateDepth_le_append_right {n : ℕ} (G : Set (Σ k, Gate k)) (C₁ C₂ : Circuit n) :
    gateDepth G C₂ ≤ gateDepth G (C₁ ++ C₂) := by
  have hmono : ∀ (L : Circuit n) {d₁ d₂ : Fin n → ℕ}, (∀ r, d₁ r ≤ d₂ r) →
      ∀ r, L.foldl (depthStep G) d₁ r ≤ L.foldl (depthStep G) d₂ r := by
    intro L; induction L with
    | nil => intro _ _ h r; exact h r
    | cons g L ih =>
      intro d₁ d₂ h r
      refine ih (fun s ↦ ?_) r
      classical
      unfold depthStep
      by_cases hs : ∃ i, g.wires i = s
      · rw [ite_eq_left hs, ite_eq_left hs]
        exact Nat.add_le_add_right (Finset.sup_mono_fun fun i _ ↦ h (g.wires i)) _
      · rw [ite_eq_right hs, ite_eq_right hs]; exact h s
  refine Finset.sup_le fun q _ ↦ ?_
  have hle : depthVec G C₂ q ≤ depthVec G (C₁ ++ C₂) q := by
    simp only [depthVec, List.foldl_append]
    exact hmono C₂ (fun _ ↦ Nat.zero_le _) q
  exact le_trans hle (depthVec_le_gateDepth G (C₁ ++ C₂) q)

/-- Monotonicity of `depthStep` in the input depth vector. -/
theorem depthStep_mono {n : ℕ} (G : Set (Σ k, Gate k)) {d₁ d₂ : Fin n → ℕ}
    (h : ∀ q, d₁ q ≤ d₂ q) (g : PlacedGate n) (q : Fin n) :
    depthStep G d₁ g q ≤ depthStep G d₂ g q := by
  classical
  unfold depthStep
  by_cases hq : ∃ i, g.wires i = q
  · rw [ite_eq_left hq, ite_eq_left hq]
    exact Nat.add_le_add_right (Finset.sup_mono_fun fun i _ ↦ h (g.wires i)) _
  · rw [ite_eq_right hq, ite_eq_right hq]
    exact h q

/-- Translation shift of `depthStep`: adding a constant `k` to every wire shifts output by `≤ k`. -/
theorem depthStep_add_const {n : ℕ} (G : Set (Σ k, Gate k)) (d : Fin n → ℕ) (k : ℕ)
    (g : PlacedGate n) (q : Fin n) :
    depthStep G (fun r ↦ k + d r) g q ≤ k + depthStep G d g q := by
  classical
  unfold depthStep
  by_cases hq : ∃ i, g.wires i = q
  · rw [ite_eq_left hq, ite_eq_left hq]
    dsimp only
    have hsup : Finset.univ.sup (fun i : Fin g.arity ↦ k + d (g.wires i)) ≤
        k + Finset.univ.sup (fun i : Fin g.arity ↦ d (g.wires i)) := by
      refine Finset.sup_le fun i _ ↦ ?_
      exact Nat.add_le_add_left (Finset.le_sup (f := fun j : Fin g.arity ↦ d (g.wires j))
        (Finset.mem_univ i)) k
    omega
  · rw [ite_eq_right hq, ite_eq_right hq]

/-- `depthStep` never decreases any wire's depth. -/
theorem le_depthStep {n : ℕ} (G : Set (Σ k, Gate k)) (d : Fin n → ℕ)
    (g : PlacedGate n) (q : Fin n) : d q ≤ depthStep G d g q := by
  classical
  unfold depthStep
  by_cases h : ∃ i, g.wires i = q
  · rw [ite_eq_left h]
    obtain ⟨i, rfl⟩ := h
    exact le_trans (Finset.le_sup (f := fun j : Fin g.arity ↦ d (g.wires j)) (Finset.mem_univ i))
      (Nat.le_add_right _ _)
  · rw [ite_eq_right h]

private theorem foldl_depthStep_mono {n : ℕ} (G : Set (Σ k, Gate k)) (C : Circuit n)
    {d₁ d₂ : Fin n → ℕ} (h : ∀ q, d₁ q ≤ d₂ q) (q : Fin n) :
    C.foldl (depthStep G) d₁ q ≤ C.foldl (depthStep G) d₂ q := by
  induction C generalizing d₁ d₂ with
  | nil => exact h q
  | cons g C ih => exact ih (fun r ↦ depthStep_mono G h g r)

private theorem foldl_depthStep_add_const {n : ℕ} (G : Set (Σ k, Gate k)) (C : Circuit n)
    (d : Fin n → ℕ) (k : ℕ) (q : Fin n) :
    C.foldl (depthStep G) (fun r ↦ k + d r) q ≤ k + C.foldl (depthStep G) d q := by
  induction C generalizing d with
  | nil => exact le_rfl
  | cons g C ih =>
    calc C.foldl (depthStep G) (depthStep G (fun r ↦ k + d r) g) q
        ≤ C.foldl (depthStep G) (fun r ↦ k + depthStep G d g r) q :=
          foldl_depthStep_mono G C (depthStep_add_const G d k g) q
      _ ≤ k + C.foldl (depthStep G) (depthStep G d g) q := ih (depthStep G d g)

private lemma foldl_depthStep_ge {n : ℕ} (G : Set (Σ k, Gate k)) (C : Circuit n)
    (d : Fin n → ℕ) (q : Fin n) : d q ≤ C.foldl (depthStep G) d q := by
  induction C generalizing d with
  | nil => exact le_rfl
  | cons g C ih => exact le_trans (le_depthStep G d g q) (ih _)

@[simp]
theorem gateDepth_nil {n : ℕ} (G : Set (Σ k, Gate k)) : gateDepth G ([] : Circuit n) = 0 := by
  simp [gateDepth, depthVec]

/-- Causal `G`-depth is subadditive under circuit concatenation. -/
theorem gateDepth_append_le {n : ℕ} (G : Set (Σ k, Gate k)) (C D : Circuit n) :
    gateDepth G (C ++ D) ≤ gateDepth G C + gateDepth G D := by
  refine Finset.sup_le fun q _ ↦ ?_
  have h1 : ∀ r, depthVec G C r ≤ gateDepth G C + 0 := fun r ↦ by
    rw [Nat.add_zero]
    exact Finset.le_sup (f := depthVec G C) (Finset.mem_univ r)
  calc depthVec G (C ++ D) q
      = D.foldl (depthStep G) (depthVec G C) q := by simp [depthVec, List.foldl_append]
    _ ≤ D.foldl (depthStep G) (fun _ ↦ gateDepth G C + 0) q :=
        foldl_depthStep_mono G D h1 q
    _ ≤ gateDepth G C + depthVec G D q :=
        foldl_depthStep_add_const G D (fun _ ↦ 0) (gateDepth G C) q
    _ ≤ gateDepth G C + gateDepth G D :=
        Nat.add_le_add_left (Finset.le_sup (f := depthVec G D) (Finset.mem_univ q)) _

/-- Free circuits (containing no gates from `G`) have `G`-depth `0`. -/
theorem gateDepth_eq_zero_of_disjoint {n : ℕ} {G B : Set (Σ k, Gate k)} {C : Circuit n}
    (hC : Circuit.IsOver B C) (hdisj : Disjoint B G) : gateDepth G C = 0 := by
  have hzero : ∀ d : Fin n → ℕ, (∀ q, d q = 0) → ∀ q, C.foldl (depthStep G) d q = 0 := by
    induction C with
    | nil => intro d hd q; exact hd q
    | cons g C ih =>
      intro d hd q
      apply ih (fun g' hg' ↦ hC g' (List.mem_cons_of_mem _ hg'))
      intro r
      classical
      unfold depthStep
      have hnot : ⟨g.arity, g.gate⟩ ∉ G := Set.disjoint_left.mp hdisj (hC g List.mem_cons_self)
      simp [hnot, hd]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun q _ ↦ le_of_eq (hzero _ (fun _ ↦ rfl) q))

/-- A single gate has `G`-depth at most `1`. -/
theorem gateDepth_singleton_le {n : ℕ} (G : Set (Σ k, Gate k)) (g : PlacedGate n) :
    gateDepth G [g] ≤ 1 := by
  refine Finset.sup_le fun q _ ↦ ?_
  classical
  simp only [depthVec, List.foldl_cons, List.foldl_nil, depthStep]
  split_ifs <;> simp

/-- A single costly gate on at least one wire has `G`-depth `1`. -/
theorem gateDepth_singleton_of_mem {n : ℕ} (G : Set (Σ k, Gate k)) (g : PlacedGate n)
    (hg : ⟨g.arity, g.gate⟩ ∈ G) (ha : 0 < g.arity) : gateDepth G [g] = 1 := by
  refine le_antisymm (gateDepth_singleton_le G g) ?_
  have hle : depthVec G [g] (g.wires ⟨0, ha⟩) ≤ gateDepth G [g] :=
    Finset.le_sup (f := depthVec G [g]) (Finset.mem_univ _)
  classical
  have heq : depthVec G [g] (g.wires ⟨0, ha⟩) = 1 := by
    simp only [depthVec, List.foldl_cons, List.foldl_nil, depthStep]
    simp [hg]
  omega

/-- Embedding a circuit into a larger register preserves `depthVec` on the embedded wires and keeps
depth `0` off them. -/
theorem depthVec_mapWires {m N : ℕ} (G : Set (Σ k, Gate k)) (e : Fin m ↪ Fin N)
    (C : Circuit m) :
    (∀ i : Fin m, depthVec G (C.mapWires e) (e i) = depthVec G C i) ∧
    (∀ q : Fin N, (∀ i, e i ≠ q) → depthVec G (C.mapWires e) q = 0) := by
  suffices h : ∀ (d₁ : Fin N → ℕ) (d₂ : Fin m → ℕ),
      (∀ i, d₁ (e i) = d₂ i) → (∀ q, (∀ i, e i ≠ q) → d₁ q = 0) →
      (∀ i, (C.mapWires e).foldl (depthStep G) d₁ (e i) = C.foldl (depthStep G) d₂ i) ∧
      (∀ q, (∀ i, e i ≠ q) → (C.mapWires e).foldl (depthStep G) d₁ q = 0) by
    exact h (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  induction C with
  | nil => intro d₁ d₂ h1 h2; exact ⟨h1, h2⟩
  | cons g C ih =>
    intro d₁ d₂ h1 h2
    rcases g with ⟨arity, gate, wires⟩
    simp only [Circuit.mapWires_cons, List.foldl_cons]
    have hmap_eq : PlacedGate.mapWires e ⟨arity, gate, wires⟩ = ⟨arity, gate, wires.trans e⟩ := rfl
    rw [hmap_eq]
    apply ih
    · intro i
      classical
      unfold depthStep
      have hsup : Finset.univ.sup (fun j : Fin arity ↦ d₁ ((wires.trans e) j)) =
          Finset.univ.sup (fun j : Fin arity ↦ d₂ (wires j)) := by
        congr 1; funext j; exact h1 (wires j)
      have hiff : (∃ j : Fin arity, (wires.trans e) j = e i) ↔ ∃ j : Fin arity, wires j = i :=
        ⟨fun ⟨j, hj⟩ ↦ ⟨j, e.injective hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, congrArg e hj⟩⟩
      rw [hsup, if_congr hiff rfl rfl, h1]
    · intro q hq
      classical
      unfold depthStep
      have hno : ¬∃ j : Fin arity, (wires.trans e) j = q := fun ⟨j, hj⟩ ↦ hq (wires j) hj
      rw [ite_eq_right hno, h2 q hq]

/-- Embedding a circuit into a larger register preserves its `G`-depth. -/
theorem gateDepth_mapWires {m N : ℕ} (G : Set (Σ k, Gate k)) (e : Fin m ↪ Fin N)
    (C : Circuit m) : gateDepth G (C.mapWires e) = gateDepth G C := by
  obtain ⟨hon, hoff⟩ := depthVec_mapWires G e C
  apply le_antisymm
  · refine Finset.sup_le fun q _ ↦ ?_
    by_cases hq : ∃ i, e i = q
    · obtain ⟨i, rfl⟩ := hq
      rw [hon i]
      exact Finset.le_sup (f := depthVec G C) (Finset.mem_univ i)
    · rw [hoff q (forall_not_of_not_exists hq)]
      exact Nat.zero_le _
  · refine Finset.sup_le fun i _ ↦ ?_
    rw [← hon i]
    exact Finset.le_sup (f := depthVec G (C.mapWires e)) (Finset.mem_univ (e i))

/-- A circuit preserves the depth vector on any wire untouched by all of its gates. -/
theorem foldl_depthStep_of_untouched {n : ℕ} (G : Set (Σ k, Gate k)) (C : Circuit n)
    (d : Fin n → ℕ) {q : Fin n} (hq : ∀ g ∈ C, ∀ i, g.wires i ≠ q) :
    C.foldl (depthStep G) d q = d q := by
  induction C generalizing d with
  | nil => rfl
  | cons g C ih =>
    rw [List.foldl_cons, ih (depthStep G d g) (fun g' hg' ↦ hq g' (List.mem_cons_of_mem _ hg'))]
    classical
    unfold depthStep
    have hno : ¬∃ i, g.wires i = q := fun ⟨i, hi⟩ ↦ hq g List.mem_cons_self i hi
    rw [ite_eq_right hno]

/-- Running two circuits `C₁, C₂` that touch disjoint sets of wires has `G`-depth at most
`max (gateDepth G C₁) (gateDepth G C₂)`. -/
theorem gateDepth_append_disjoint {n : ℕ} (G : Set (Σ k, Gate k)) {C₁ C₂ : Circuit n}
    (hdisj : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂) :
    gateDepth G (C₁ ++ C₂) ≤ max (gateDepth G C₁) (gateDepth G C₂) := by
  have hzero_on_C2 : ∀ g₂ ∈ C₂, ∀ i₂, depthVec G C₁ (g₂.wires i₂) = 0 := by
    intro g₂ hg₂ i₂
    exact foldl_depthStep_of_untouched G C₁ (fun _ ↦ 0)
      fun g₁ hg₁ i₁ ↦ hdisj g₁ hg₁ g₂ hg₂ i₁ i₂
  have hagree : ∀ (D : Circuit n) (d₁ d₂ : Fin n → ℕ),
      (∀ g ∈ D, ∀ i, d₁ (g.wires i) = d₂ (g.wires i)) →
      ∀ q, D.foldl (depthStep G) d₁ q =
        if ∃ g ∈ D, ∃ i, g.wires i = q then D.foldl (depthStep G) d₂ q else d₁ q := by
    intro D
    induction D with
    | nil => intro d₁ d₂ _ q; simp
    | cons g D ih =>
      intro d₁ d₂ hEq q
      simp only [List.foldl_cons]
      have hgEq : ∀ i, d₁ (g.wires i) = d₂ (g.wires i) := hEq g List.mem_cons_self
      have hstepEq : ∀ r, (∃ i, g.wires i = r) →
          depthStep G d₁ g r = depthStep G d₂ g r := by
        intro r hr
        classical
        unfold depthStep
        simp only [hr, ↓reduceIte]
        congr 1; congr 1; funext i; exact hgEq i
      have hstepOff : ∀ r, (¬∃ i, g.wires i = r) →
          depthStep G d₁ g r = d₁ r ∧ depthStep G d₂ g r = d₂ r := by
        intro r hr
        classical
        unfold depthStep
        simp [hr]
      have hD_eq : ∀ g' ∈ D, ∀ i,
          depthStep G d₁ g (g'.wires i) = depthStep G d₂ g (g'.wires i) := by
        intro g' hg' i
        by_cases hr : ∃ j, g.wires j = g'.wires i
        · exact hstepEq _ hr
        · rw [(hstepOff _ hr).1, (hstepOff _ hr).2]
          exact hEq g' (List.mem_cons_of_mem _ hg') i
      rw [ih (depthStep G d₁ g) (depthStep G d₂ g) hD_eq q]
      by_cases hD : ∃ g' ∈ D, ∃ i, g'.wires i = q
      · have hex : ∃ g' ∈ g :: D, ∃ i, g'.wires i = q := by
          obtain ⟨g', hg', hq'⟩ := hD; exact ⟨g', List.mem_cons_of_mem _ hg', hq'⟩
        rw [ite_eq_left hD, ite_eq_left hex]
      · rw [ite_eq_right hD]
        by_cases hgq : ∃ i, g.wires i = q
        · have hex : ∃ g' ∈ g :: D, ∃ i, g'.wires i = q := ⟨g, List.mem_cons_self, hgq⟩
          rw [ite_eq_left hex]
          have hDuntouch : ∀ g' ∈ D, ∀ i, g'.wires i ≠ q := fun g' hg' i hi ↦ hD ⟨g', hg', i, hi⟩
          rw [foldl_depthStep_of_untouched G D _ hDuntouch]
          exact hstepEq q hgq
        · have hno : ¬∃ g' ∈ g :: D, ∃ i, g'.wires i = q := by
            rintro ⟨g', hg', hi⟩
            rcases List.mem_cons.mp hg' with rfl | hmem
            · exact hgq hi
            · exact hD ⟨g', hmem, hi⟩
          rw [ite_eq_right hno]
          exact (hstepOff q hgq).1
  refine Finset.sup_le fun q _ ↦ ?_
  have hq := hagree C₂ (depthVec G C₁) (fun _ ↦ 0) hzero_on_C2 q
  have hfold : depthVec G (C₁ ++ C₂) q = C₂.foldl (depthStep G) (depthVec G C₁) q := by
    simp [depthVec, List.foldl_append]
  rw [hfold, hq]
  split_ifs
  · exact le_trans (Finset.le_sup (f := depthVec G C₂) (Finset.mem_univ q)) (le_max_right _ _)
  · exact le_trans (Finset.le_sup (f := depthVec G C₁) (Finset.mem_univ q)) (le_max_left _ _)

/-- A parallel list of gates on pairwise disjoint wire sets has `G`-depth at most `1`. -/
theorem gateDepth_of_disjoint_wires {n : ℕ} (G : Set (Σ k, Gate k)) (L : Circuit n)
    (hdisj : L.Pairwise fun g₁ g₂ ↦ ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂) :
    gateDepth G L ≤ 1 := by
  induction L with
  | nil => simp
  | cons g L ih =>
    obtain ⟨hg, hL⟩ := List.pairwise_cons.mp hdisj
    have hsplit : g :: L = [g] ++ L := rfl
    rw [hsplit]
    have h1 := gateDepth_append_disjoint G (C₁ := [g]) (C₂ := L) (by
      intro g₁ hg₁ g₂ hg₂ i₁ i₂
      obtain rfl := List.mem_singleton.mp hg₁
      exact hg g₂ hg₂ i₁ i₂)
    exact le_trans h1 (max_le (gateDepth_singleton_le G g) (ih hL))

/-- Running a list of subcircuits on pairwise disjoint wire subsets has `G`-depth bounded by the
maximum of their individual `G`-depths. -/
theorem gateDepth_flatten_disjoint {n : ℕ} (G : Set (Σ k, Gate k)) (Ls : List (Circuit n))
    (hdisj : Ls.Pairwise fun C₁ C₂ ↦ ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂)
    {d : ℕ} (hd : ∀ C ∈ Ls, gateDepth G C ≤ d) :
    gateDepth G Ls.flatten ≤ d := by
  induction Ls with
  | nil => simp
  | cons C Ls ih =>
    obtain ⟨hC, hLs⟩ := List.pairwise_cons.mp hdisj
    rw [List.flatten_cons]
    have h1 := gateDepth_append_disjoint G (C₁ := C) (C₂ := Ls.flatten) (by
      intro g₁ hg₁ g₂ hg₂ i₁ i₂
      obtain ⟨C', hC', hg₂'⟩ := List.mem_flatten.mp hg₂
      exact hC C' hC' g₁ hg₁ g₂ hg₂' i₁ i₂)
    exact le_trans h1 (max_le (hd C List.mem_cons_self)
      (ih hLs (fun C' hC' ↦ hd C' (List.mem_cons_of_mem _ hC'))))

/-! ### Commutation of disjoint gates and causal-layer decomposition of Clifford+T circuits -/

/-- Two placed gates acting on disjoint wire sets commute. -/
theorem PlacedGate.commute_of_disjoint {n : ℕ} {g₁ g₂ : PlacedGate n}
    (hdisj : ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, PlacedGate.matrix_apply]
  let z₁ : Fin n → Bool := fun j ↦ if ∃ i, g₁.wires i = j then x j else y j
  let z₂ : Fin n → Bool := fun j ↦ if ∃ i, g₂.wires i = j then x j else y j
  have hiff (z : Fin n → Bool) :
      ((∀ j, (¬∃ i, g₁.wires i = j) → y j = z j) ∧
       (∀ j, (¬∃ i, g₂.wires i = j) → z j = x j)) ↔
      ((∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) ∧ z = z₁) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj1 hj2 ↦ (h1 j hj1).trans (h2 j hj2), funext fun j ↦ ?_⟩
      by_cases hj1 : ∃ i, g₁.wires i = j
      · have hj2 : ¬∃ i, g₂.wires i = j := by
          obtain ⟨i₁, rfl⟩ := hj1; rintro ⟨i₂, hi₂⟩; exact hdisj i₁ i₂ hi₂.symm
        simp [z₁, hj1, h2 j hj2]
      · simp [z₁, hj1, (h1 j hj1).symm]
    · rintro ⟨hoff, rfl⟩
      refine ⟨fun j hj1 ↦ by simp [z₁, hj1], fun j hj2 ↦ ?_⟩
      by_cases hj1 : ∃ i, g₁.wires i = j
      · simp [z₁, hj1]
      · simp [z₁, hj1, hoff j hj1 hj2]
  have hiff' (z : Fin n → Bool) :
      ((∀ j, (¬∃ i, g₂.wires i = j) → y j = z j) ∧
       (∀ j, (¬∃ i, g₁.wires i = j) → z j = x j)) ↔
      ((∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) ∧ z = z₂) := by
    constructor
    · rintro ⟨h2, h1⟩
      refine ⟨fun j hj1 hj2 ↦ (h2 j hj2).trans (h1 j hj1), funext fun j ↦ ?_⟩
      by_cases hj2 : ∃ i, g₂.wires i = j
      · have hj1 : ¬∃ i, g₁.wires i = j := by
          obtain ⟨i₂, rfl⟩ := hj2; rintro ⟨i₁, hi₁⟩; exact hdisj i₁ i₂ hi₁
        simp [z₂, hj2, h1 j hj1]
      · simp [z₂, hj2, (h2 j hj2).symm]
    · rintro ⟨hoff, rfl⟩
      refine ⟨fun j hj2 ↦ by simp [z₂, hj2], fun j hj1 ↦ ?_⟩
      by_cases hj2 : ∃ i, g₂.wires i = j
      · simp [z₂, hj2]
      · simp [z₂, hj2, hoff j hj1 hj2]
  have hL : (∑ z : Fin n → Bool,
      (if ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j then
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (z ∘ g₁.wires) else 0) *
      (if ∀ j, (¬∃ i, g₂.wires i = j) → z j = x j then
        (g₂.gate : Matrix _ _ ℂ) (z ∘ g₂.wires) (x ∘ g₂.wires) else 0)) =
      if ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j then
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires) *
        (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires)
      else 0 := by
    rw [Finset.sum_eq_single z₁]
    · by_cases hoff : ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j
      · obtain ⟨h1, h2⟩ := (hiff z₁).mpr ⟨hoff, rfl⟩
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hoff]
        have hz1g1 : z₁ ∘ g₁.wires = x ∘ g₁.wires := funext fun i ↦ by simp [z₁]
        have hz1g2 : z₁ ∘ g₂.wires = y ∘ g₂.wires := funext fun i ↦ by
          have : ¬∃ i₁, g₁.wires i₁ = g₂.wires i := fun ⟨i₁, hi₁⟩ ↦ hdisj i₁ i hi₁
          simp [z₁, this]
        rw [hz1g1, hz1g2]
      · rw [ite_eq_right hoff]
        by_cases h1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z₁ j
        · by_cases h2 : ∀ j, (¬∃ i, g₂.wires i = j) → z₁ j = x j
          · exact absurd ((hiff z₁).mp ⟨h1, h2⟩).1 hoff
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    · intro z _ hz
      by_cases h1 : ∀ j, (¬∃ i, g₁.wires i = j) → y j = z j
      · by_cases h2 : ∀ j, (¬∃ i, g₂.wires i = j) → z j = x j
        · exact absurd ((hiff z).mp ⟨h1, h2⟩).2 hz
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro hz; exact absurd (Finset.mem_univ z₁) hz
  have hR : (∑ z : Fin n → Bool,
      (if ∀ j, (¬∃ i, g₂.wires i = j) → y j = z j then
        (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (z ∘ g₂.wires) else 0) *
      (if ∀ j, (¬∃ i, g₁.wires i = j) → z j = x j then
        (g₁.gate : Matrix _ _ ℂ) (z ∘ g₁.wires) (x ∘ g₁.wires) else 0)) =
      if ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j then
        (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires) *
        (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires)
      else 0 := by
    rw [Finset.sum_eq_single z₂]
    · by_cases hoff : ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j
      · obtain ⟨h2, h1⟩ := (hiff' z₂).mpr ⟨hoff, rfl⟩
        rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left hoff]
        have hz2g2 : z₂ ∘ g₂.wires = x ∘ g₂.wires := funext fun i ↦ by simp [z₂]
        have hz2g1 : z₂ ∘ g₁.wires = y ∘ g₁.wires := funext fun i ↦ by
          have : ¬∃ i₂, g₂.wires i₂ = g₁.wires i := fun ⟨i₂, hi₂⟩ ↦ hdisj i i₂ hi₂.symm
          simp [z₂, this]
        rw [hz2g2, hz2g1]
      · rw [ite_eq_right hoff]
        by_cases h2 : ∀ j, (¬∃ i, g₂.wires i = j) → y j = z₂ j
        · by_cases h1 : ∀ j, (¬∃ i, g₁.wires i = j) → z₂ j = x j
          · exact absurd ((hiff' z₂).mp ⟨h2, h1⟩).1 hoff
          · rw [ite_eq_right h1, mul_zero]
        · rw [ite_eq_right h2, zero_mul]
    · intro z _ hz
      by_cases h2 : ∀ j, (¬∃ i, g₂.wires i = j) → y j = z j
      · by_cases h1 : ∀ j, (¬∃ i, g₁.wires i = j) → z j = x j
        · exact absurd ((hiff' z).mp ⟨h2, h1⟩).2 hz
        · rw [ite_eq_right h1, mul_zero]
      · rw [ite_eq_right h2, zero_mul]
    · intro hz; exact absurd (Finset.mem_univ z₂) hz
  rw [hL, hR]
  split_ifs <;> [exact mul_comm _ _; rfl]

private def insertByKey {n : ℕ} (x : ℕ × PlacedGate n) :
    List (ℕ × PlacedGate n) → List (ℕ × PlacedGate n)
  | [] => [x]
  | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: insertByKey x ys

private def stableSortByKey {n : ℕ} : List (ℕ × PlacedGate n) → List (ℕ × PlacedGate n)
  | [] => []
  | x :: xs => insertByKey x (stableSortByKey xs)

private lemma mem_insertByKey {n : ℕ} (x : ℕ × PlacedGate n) (L : List (ℕ × PlacedGate n))
    (z : ℕ × PlacedGate n) : z ∈ insertByKey x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insertByKey]
  | cons y ys ih =>
    unfold insertByKey
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

private lemma mem_stableSortByKey {n : ℕ} (L : List (ℕ × PlacedGate n))
    (z : ℕ × PlacedGate n) : z ∈ stableSortByKey L ↔ z ∈ L := by
  induction L with
  | nil => simp [stableSortByKey]
  | cons x xs ih => simp [stableSortByKey, mem_insertByKey, ih]

private lemma insertByKey_sorted {n : ℕ} (x : ℕ × PlacedGate n) {L : List (ℕ × PlacedGate n)}
    (hL : L.Pairwise fun a b ↦ a.1 ≤ b.1) :
    (insertByKey x L).Pairwise fun a b ↦ a.1 ≤ b.1 := by
  induction L with
  | nil => simp [insertByKey]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hL
    unfold insertByKey
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact le_trans hxy (hy z hz')
    · refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      rcases (mem_insertByKey x ys z).mp hz with rfl | hz'
      · omega
      · exact hy z hz'

private lemma stableSortByKey_sorted {n : ℕ} (L : List (ℕ × PlacedGate n)) :
    (stableSortByKey L).Pairwise fun a b ↦ a.1 ≤ b.1 := by
  induction L with
  | nil => simp [stableSortByKey]
  | cons x xs ih => exact insertByKey_sorted x ih

private lemma matrix_insertByKey {n : ℕ} (x : ℕ × PlacedGate n) (L : List (ℕ × PlacedGate n))
    (hcomm : ∀ y ∈ L, y.1 < x.1 → ∀ i₁ i₂, x.2.wires i₁ ≠ y.2.wires i₂) :
    Circuit.matrix ((insertByKey x L).map Prod.snd) =
      Circuit.matrix (L.map Prod.snd) * x.2.matrix := by
  induction L with
  | nil => simp [insertByKey]
  | cons y ys ih =>
    unfold insertByKey
    split_ifs with hxy
    · simp
    · simp only [List.map_cons, Circuit.matrix_cons]
      rw [ih (fun z hz hzx ↦ hcomm z (List.mem_cons_of_mem _ hz) hzx)]
      have hdisj : ∀ i₁ i₂, x.2.wires i₁ ≠ y.2.wires i₂ :=
        hcomm y List.mem_cons_self (Nat.lt_of_not_ge hxy)
      rw [mul_assoc, PlacedGate.commute_of_disjoint hdisj, ← mul_assoc]

private lemma matrix_stableSortByKey {n : ℕ} (L : List (ℕ × PlacedGate n))
    (hvalid : L.Pairwise fun a b ↦ b.1 < a.1 → ∀ i₁ i₂, a.2.wires i₁ ≠ b.2.wires i₂) :
    Circuit.matrix ((stableSortByKey L).map Prod.snd) = Circuit.matrix (L.map Prod.snd) := by
  induction L with
  | nil => simp [stableSortByKey]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hvalid
    simp only [stableSortByKey, List.map_cons, Circuit.matrix_cons]
    rw [matrix_insertByKey x (stableSortByKey xs) (fun y hy hyx ↦
      hx y ((mem_stableSortByKey xs y).mp hy) hyx), ih hxs]

private lemma filter_length_insertByKey {n : ℕ} (p : ℕ × PlacedGate n → Bool)
    (x : ℕ × PlacedGate n) (L : List (ℕ × PlacedGate n)) :
    ((insertByKey x L).filter p).length = (if p x then 1 else 0) + (L.filter p).length := by
  induction L with
  | nil =>
    unfold insertByKey
    cases hpx : p x <;> simp [hpx]
  | cons y ys ih =>
    unfold insertByKey
    by_cases hxy : x.1 ≤ y.1
    · rw [ite_eq_left hxy, List.filter_cons]
      cases p x <;> simp [Nat.add_comm]
    · rw [ite_eq_right hxy, List.filter_cons, List.filter_cons]
      cases p y
      · simp [ih]
      · simp [ih]; omega

private lemma filter_length_stableSortByKey {n : ℕ} (p : ℕ × PlacedGate n → Bool)
    (L : List (ℕ × PlacedGate n)) :
    ((stableSortByKey L).filter p).length = (L.filter p).length := by
  induction L with
  | nil => simp [stableSortByKey]
  | cons x xs ih =>
    simp only [stableSortByKey, filter_length_insertByKey, List.filter_cons, ih]
    cases p x <;> simp [Nat.add_comm]

private noncomputable def tagTDepthAux {n : ℕ} (d : Fin n → ℕ) :
    Circuit n → List (ℕ × PlacedGate n)
  | [] => []
  | g :: C => by
    classical
    let d' := depthStep tOnlySet d g
    let t := Finset.univ.sup (fun i : Fin g.arity ↦ d (g.wires i))
    let key := if ⟨g.arity, g.gate⟩ ∈ tOnlySet then 2 * t + 1 else 2 * t
    exact (key, g) :: tagTDepthAux d' C

private lemma tagTDepthAux_map_snd {n : ℕ} (d : Fin n → ℕ) (C : Circuit n) :
    (tagTDepthAux d C).map Prod.snd = C := by
  induction C generalizing d with
  | nil => rfl
  | cons g C ih =>
    unfold tagTDepthAux
    simp [ih]

private lemma tagTDepthAux_key_le {n : ℕ} (d : Fin n → ℕ) (C : Circuit n)
    (x : ℕ × PlacedGate n) (hx : x ∈ tagTDepthAux d C) :
    x.1 ≤ 2 * Finset.univ.sup (C.foldl (depthStep tOnlySet) d) := by
  induction C generalizing d with
  | nil => simp [tagTDepthAux] at hx
  | cons g C ih =>
    unfold tagTDepthAux at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · classical
      dsimp only
      by_cases hgt : ⟨g.arity, g.gate⟩ ∈ tOnlySet
      · simp only [hgt, ↓reduceIte]
        have ha : 0 < g.arity := by
          obtain ⟨q, rfl⟩ := eq_placedT_of_mem_tOnly hgt
          simp
        let i0 : Fin g.arity := ⟨0, ha⟩
        have hstep : Finset.univ.sup (fun j : Fin g.arity ↦ d (g.wires j)) + 1 ≤
            depthStep tOnlySet d g (g.wires i0) := by
          unfold depthStep
          simp [hgt]
        have h1 := le_trans hstep
          (foldl_depthStep_ge tOnlySet C (depthStep tOnlySet d g) (g.wires i0))
        have h2 : C.foldl (depthStep tOnlySet) (depthStep tOnlySet d g) (g.wires i0) ≤
            Finset.univ.sup (C.foldl (depthStep tOnlySet) (depthStep tOnlySet d g)) :=
          Finset.le_sup (Finset.mem_univ _)
        simp only [List.foldl_cons]
        omega
      · simp only [hgt, ↓reduceIte]
        have hsup : Finset.univ.sup (fun j : Fin g.arity ↦ d (g.wires j)) ≤
            Finset.univ.sup (C.foldl (depthStep tOnlySet) (depthStep tOnlySet d g)) := by
          refine Finset.sup_le fun j _ ↦ ?_
          exact le_trans (le_trans (le_depthStep _ _ _ _)
            (foldl_depthStep_ge tOnlySet C _ (g.wires j))) (Finset.le_sup (Finset.mem_univ _))
        simp only [List.foldl_cons]
        omega
    · exact ih _ hx'

private lemma tagTDepthAux_key_ge_of_wire {n : ℕ} (d : Fin n → ℕ) (C : Circuit n)
    (q : Fin n) (x : ℕ × PlacedGate n) (hx : x ∈ tagTDepthAux d C)
    (i : Fin x.2.arity) (hi : x.2.wires i = q) :
    2 * d q + (by classical exact if ⟨x.2.arity, x.2.gate⟩ ∈ tOnlySet then 1 else 0) ≤ x.1 := by
  induction C generalizing d with
  | nil => simp [tagTDepthAux] at hx
  | cons g C ih =>
    unfold tagTDepthAux at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · classical
      dsimp only
      have hd : d q ≤ Finset.univ.sup (fun j : Fin g.arity ↦ d (g.wires j)) := by
        rw [← hi]
        exact Finset.le_sup (f := fun j : Fin g.arity ↦ d (g.wires j)) (Finset.mem_univ i)
      split_ifs <;> omega
    · have h1 := ih (depthStep tOnlySet d g) hx'
      have h2 := le_depthStep tOnlySet d g q
      classical
      omega

private lemma tagTDepthAux_key_odd_iff {n : ℕ} (d : Fin n → ℕ) (C : Circuit n)
    (x : ℕ × PlacedGate n) (hx : x ∈ tagTDepthAux d C) :
    x.1 % 2 = 1 ↔ ⟨x.2.arity, x.2.gate⟩ ∈ tOnlySet := by
  induction C generalizing d with
  | nil => simp [tagTDepthAux] at hx
  | cons g C ih =>
    unfold tagTDepthAux at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · classical
      dsimp only
      split_ifs with h <;> simp [h]
    · exact ih _ hx'

private lemma tagTDepthAux_pairwise_valid {n : ℕ} (d : Fin n → ℕ) (C : Circuit n) :
    (tagTDepthAux d C).Pairwise fun a b ↦ b.1 < a.1 → ∀ i₁ i₂, a.2.wires i₁ ≠ b.2.wires i₂ := by
  induction C generalizing d with
  | nil => simp [tagTDepthAux]
  | cons g C ih =>
    unfold tagTDepthAux
    refine List.pairwise_cons.mpr ⟨?_, ih _⟩
    intro b hb hba i₁ i₂ hwire
    classical
    let t := Finset.univ.sup (fun j : Fin g.arity ↦ d (g.wires j))
    have hd' : t + (if ⟨g.arity, g.gate⟩ ∈ tOnlySet then 1 else 0) =
        depthStep tOnlySet d g (g.wires i₁) := by
      unfold depthStep
      simp [t]
    have hge := tagTDepthAux_key_ge_of_wire (depthStep tOnlySet d g) C (g.wires i₁) b hb i₂
      hwire.symm
    rw [← hd'] at hge
    dsimp only at hba
    split_ifs at hge hba <;> omega

private lemma tagTDepthAux_t_disjoint {n : ℕ} (d : Fin n → ℕ) (C : Circuit n) :
    (tagTDepthAux d C).Pairwise fun a b ↦
      a.1 % 2 = 1 → b.1 = a.1 → ∀ i₁ i₂, a.2.wires i₁ ≠ b.2.wires i₂ := by
  induction C generalizing d with
  | nil => simp [tagTDepthAux]
  | cons g C ih =>
    unfold tagTDepthAux
    refine List.pairwise_cons.mpr ⟨?_, ih _⟩
    intro b hb hodd hba i₁ i₂ hwire
    classical
    dsimp only at hodd hba
    have hgt : ⟨g.arity, g.gate⟩ ∈ tOnlySet := by
      by_contra hno
      simp [hno] at hodd
    let t := Finset.univ.sup (fun j : Fin g.arity ↦ d (g.wires j))
    have hd' : t + 1 = depthStep tOnlySet d g (g.wires i₁) := by
      unfold depthStep
      simp [hgt, t]
    have hge := tagTDepthAux_key_ge_of_wire (depthStep tOnlySet d g) C (g.wires i₁) b hb i₂
      hwire.symm
    rw [← hd'] at hge
    simp only [hgt, ↓reduceIte] at hba
    omega

private lemma pairwise_insertByKey {n : ℕ} {R : (ℕ × PlacedGate n) → (ℕ × PlacedGate n) → Prop}
    (hsym : ∀ a b, R a b → R b a) (x : ℕ × PlacedGate n) (L : List (ℕ × PlacedGate n))
    (hx : ∀ y ∈ L, R x y) (hL : L.Pairwise R) :
    (insertByKey x L).Pairwise R := by
  induction L with
  | nil => simp [insertByKey]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hL
    unfold insertByKey
    split_ifs
    · exact List.pairwise_cons.mpr ⟨hx, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
    · refine List.pairwise_cons.mpr ⟨?_, ih (fun z hz ↦ hx z (List.mem_cons_of_mem _ hz)) hys⟩
      intro z hz
      rcases (mem_insertByKey x ys z).mp hz with rfl | hz'
      · exact hsym _ _ (hx y List.mem_cons_self)
      · exact hy z hz'

private lemma pairwise_stableSortByKey {n : ℕ}
    {R : (ℕ × PlacedGate n) → (ℕ × PlacedGate n) → Prop}
    (hsym : ∀ a b, R a b → R b a) (L : List (ℕ × PlacedGate n))
    (hL : L.Pairwise R) : (stableSortByKey L).Pairwise R := by
  induction L with
  | nil => simp [stableSortByKey]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hL
    exact pairwise_insertByKey hsym x (stableSortByKey xs)
      (fun y hy ↦ hx y ((mem_stableSortByKey xs y).mp hy)) (ih hxs)

private lemma filter_key_concat {n : ℕ} (L : List (ℕ × PlacedGate n))
    (hsort : L.Pairwise fun a b ↦ a.1 ≤ b.1) (M : ℕ) (hM : ∀ x ∈ L, x.1 < M) :
    L = ((List.range M).map fun k ↦ L.filter fun x ↦ decide (x.1 = k)).flatten := by
  induction M generalizing L with
  | zero =>
    cases L with
    | nil => rfl
    | cons x xs => exact absurd (hM x List.mem_cons_self) (Nat.not_lt_zero _)
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton]
    have hsplit : L = L.filter (fun x ↦ decide (x.1 < M)) ++
        L.filter (fun x ↦ decide (x.1 = M)) := by
      clear ih
      induction L with
      | nil => rfl
      | cons x xs ihL =>
        obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hsort
        have hxM : x.1 ≤ M := Nat.lt_succ_iff.mp (hM x List.mem_cons_self)
        rcases eq_or_lt_of_le hxM with hEq | hLt
        · have hall : ∀ y ∈ xs, y.1 = M := fun y hy ↦ by
            have h1 := hx y hy
            have h2 := Nat.lt_succ_iff.mp (hM y (List.mem_cons_of_mem _ hy))
            omega
          have hf1 : xs.filter (fun y ↦ decide (y.1 < M)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy; simp [hall y hy]
          have hf2 : xs.filter (fun y ↦ decide (y.1 = M)) = xs := by
            rw [List.filter_eq_self]
            intro y hy; simp [hall y hy]
          simp [hEq, hf1, hf2]
        · simp only [List.filter_cons, decide_eq_true hLt, decide_eq_false (Nat.ne_of_lt hLt)]
          congr 1
          exact ihL hxs (fun y hy ↦ hM y (List.mem_cons_of_mem _ hy))
    have hL1_sort : (L.filter fun x ↦ decide (x.1 < M)).Pairwise fun a b ↦ a.1 ≤ b.1 :=
      hsort.filter _
    have hL1_lt : ∀ x ∈ L.filter (fun x ↦ decide (x.1 < M)), x.1 < M := by
      intro x hx; exact of_decide_eq_true (List.mem_filter.mp hx).2
    have hcongr : ∀ k ∈ List.range M,
        (L.filter (fun x ↦ decide (x.1 < M))).filter (fun x ↦ decide (x.1 = k)) =
        L.filter (fun x ↦ decide (x.1 = k)) := by
      intro k hk
      rw [List.filter_filter]
      refine List.filter_congr fun x _ ↦ ?_
      have hkM : k < M := List.mem_range.mp hk
      by_cases hxk : x.1 = k <;> simp [hxk, hkM]
    conv_lhs => rw [hsplit]
    congr 1
    rw [ih _ hL1_sort hL1_lt]
    congr 1
    exact List.map_congr_left hcongr

/-- **Causal-layer decomposition of any Clifford+T circuit**: any circuit `C : Circuit n` over
`cliffordTGateSet` with `T`-depth `D = tDepth C` and `T`-count `k = tCount C` equals the product
`C_D · T_D · ⋯ · C_1 · T_1 · C_0` of `D + 1` Clifford subcircuits `C_0, …, C_D` interleaved with
`D` single-layer `T` subsets `S_1, …, S_D ⊆ Fin n` whose cardinalities sum to `tCount C`. -/
theorem exists_cliffordT_layered_decomp {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cliffordTGateSet C) :
    ∃ (cliff : Fin (tDepth C + 1) → Circuit n) (tLayers : Fin (tDepth C) → Finset (Fin n)),
      (∀ i, Circuit.IsOver cliffordGateSet (cliff i)) ∧
      (∑ i : Fin (tDepth C), (tLayers i).card = tCount C) ∧
      Circuit.matrix C =
        ((List.finRange (tDepth C)).foldl
          (fun U i ↦ Circuit.matrix (cliff i.succ) *
            Circuit.matrix ((tLayers i).toList.map placedT) * U)
          (Circuit.matrix (cliff 0))) := by
  classical
  set D := tDepth C
  let tagged := tagTDepthAux (fun _ ↦ 0) C
  let sorted := stableSortByKey tagged
  have hmat_sorted : Circuit.matrix (sorted.map Prod.snd) = Circuit.matrix C := by
    rw [← tagTDepthAux_map_snd (fun _ ↦ 0) C]
    exact matrix_stableSortByKey tagged (tagTDepthAux_pairwise_valid (fun _ ↦ 0) C)
  have hsort_le : sorted.Pairwise fun a b ↦ a.1 ≤ b.1 := stableSortByKey_sorted tagged
  have hkey_lt : ∀ x ∈ sorted, x.1 < 2 * D + 1 := by
    intro x hx
    have hx' := (mem_stableSortByKey tagged x).mp hx
    have hle := tagTDepthAux_key_le (fun _ ↦ 0) C x hx'
    change x.1 ≤ 2 * D at hle
    omega
  have hsplit : sorted =
      ((List.range (2 * D + 1)).map fun k ↦ sorted.filter fun x ↦ decide (x.1 = k)).flatten :=
    filter_key_concat sorted hsort_le (2 * D + 1) hkey_lt
  let bucket (k : ℕ) : Circuit n := (sorted.filter fun x ↦ decide (x.1 = k)).map Prod.snd
  have hbucket_mem (k : ℕ) (g : PlacedGate n) (hg : g ∈ bucket k) :
      (k, g) ∈ tagged := by
    obtain ⟨⟨k', g'⟩, hmem, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hmem_s, hk'⟩ := List.mem_filter.mp hmem
    have hkeq : k' = k := of_decide_eq_true hk'
    subst hkeq
    exact (mem_stableSortByKey tagged _).mp hmem_s
  let cliff : Fin (D + 1) → Circuit n := fun i ↦ bucket (2 * i.1)
  have hcliff_over (i : Fin (D + 1)) : Circuit.IsOver cliffordGateSet (cliff i) := by
    intro g hg
    have htag := hbucket_mem (2 * i.1) g hg
    have hnotT : ⟨g.arity, g.gate⟩ ∉ tOnlySet := by
      intro hT
      have hodd := (tagTDepthAux_key_odd_iff (fun _ ↦ 0) C (2 * i.1, g) htag).mpr hT
      omega
    have hgC : g ∈ C := by
      rw [← tagTDepthAux_map_snd (fun _ ↦ 0) C]
      exact List.mem_map_of_mem htag
    rcases hC g hgC with hcl | ht
    · exact hcl
    · exact absurd ht hnotT
  have hodd_isT (i : Fin D) (g : PlacedGate n) (hg : g ∈ bucket (2 * i.1 + 1)) :
      ∃ q : Fin n, g = placedT q := by
    have htag := hbucket_mem (2 * i.1 + 1) g hg
    have hT : ⟨g.arity, g.gate⟩ ∈ tOnlySet :=
      (tagTDepthAux_key_odd_iff (fun _ ↦ 0) C (2 * i.1 + 1, g) htag).mp (by omega)
    exact eq_placedT_of_mem_tOnly hT
  have hodd_disj (i : Fin D) :
      (bucket (2 * i.1 + 1)).Pairwise fun g₁ g₂ ↦ ∀ a b, g₁.wires a ≠ g₂.wires b := by
    have hpw_tag : tagged.Pairwise fun a b ↦
        a.1 % 2 = 1 → b.1 = a.1 → ∀ i₁ i₂, a.2.wires i₁ ≠ b.2.wires i₂ :=
      tagTDepthAux_t_disjoint (fun _ ↦ 0) C
    have hpw_sym : ∀ a b : ℕ × PlacedGate n,
        (a.1 % 2 = 1 → b.1 = a.1 → ∀ i₁ i₂, a.2.wires i₁ ≠ b.2.wires i₂) →
        (b.1 % 2 = 1 → a.1 = b.1 → ∀ i₁ i₂, b.2.wires i₁ ≠ a.2.wires i₂) := by
      intro a b h _ hab i₁ i₂ heq
      exact h (by omega) hab.symm i₂ i₁ heq.symm
    have hpw_sort := (pairwise_stableSortByKey hpw_sym tagged hpw_tag).filter
      (fun x ↦ decide (x.1 = 2 * i.1 + 1))
    rw [List.pairwise_map]
    refine hpw_sort.imp_of_mem fun {a b} ha hb h ↦ ?_
    have ha' : a.1 = 2 * i.1 + 1 := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' : b.1 = 2 * i.1 + 1 := of_decide_eq_true (List.mem_filter.mp hb).2
    exact h (by omega) (hb'.trans ha'.symm)
  let tList (i : Fin D) : List (Fin n) :=
    (bucket (2 * i.1 + 1)).filterMap fun g ↦
      if h : 0 < g.arity then some (g.wires ⟨0, h⟩) else none
  have htList_map (i : Fin D) : (tList i).map placedT = bucket (2 * i.1 + 1) := by
    have haux : ∀ L : Circuit n, (∀ g ∈ L, ∃ q, g = placedT q) →
        (L.filterMap fun g ↦ if h : 0 < g.arity then some (g.wires ⟨0, h⟩) else none).map placedT =
          L := by
      intro L hL
      induction L with
      | nil => rfl
      | cons g L ih =>
        obtain ⟨q, rfl⟩ := hL g List.mem_cons_self
        have ha : 0 < (placedT q).arity := by rw [placedT_arity]; omega
        rw [List.filterMap_cons, dite_eq_left ha, placedT_wires_eq, List.map_cons]
        congr 1
        exact ih (fun g' hg' ↦ hL g' (List.mem_cons_of_mem _ hg'))
    exact haux _ (hodd_isT i)
  have htList_nodup (i : Fin D) : (tList i).Nodup := by
    have hpw := hodd_disj i
    rw [← htList_map i, List.pairwise_map] at hpw
    refine hpw.imp fun {q₁ q₂} h hEq ↦ ?_
    subst hEq
    exact h ⟨0, by rw [placedT_arity]; omega⟩ ⟨0, by rw [placedT_arity]; omega⟩ rfl
  let tLayers : Fin D → Finset (Fin n) := fun i ↦ (tList i).toFinset
  have htLayer_card (i : Fin D) : (tLayers i).card = (bucket (2 * i.1 + 1)).length := by
    rw [List.toFinset_card_of_nodup (htList_nodup i), ← htList_map i, List.length_map]
  have hperm_matrix : ∀ (L₁ L₂ : List (Fin n)), L₁.Perm L₂ →
      Circuit.matrix (L₁.map placedT) = Circuit.matrix (L₂.map placedT) := by
    intro L₁ L₂ hperm
    induction hperm with
    | nil => rfl
    | cons a _ ih => simp [ih]
    | swap a b l =>
      simp only [List.map_cons, Circuit.matrix_cons, mul_assoc]
      congr 1
      by_cases hab : a = b
      · subst hab; rfl
      · exact PlacedGate.commute_of_disjoint (fun _ _ ↦ hab)
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have htLayer_mat (i : Fin D) :
      Circuit.matrix ((tLayers i).toList.map placedT) = Circuit.matrix (bucket (2 * i.1 + 1)) := by
    rw [← htList_map i]
    apply hperm_matrix
    exact List.Perm.symm ((List.perm_ext_iff_of_nodup (htList_nodup i) (Finset.nodup_toList _)).mpr
      fun q ↦ by simp [tLayers])
  refine ⟨cliff, tLayers, hcliff_over, ?_, ?_⟩
  · have hcount_eq : tCount C = (sorted.filter fun x ↦ decide (x.1 % 2 = 1)).length := by
      unfold tCount gateCount
      rw [← tagTDepthAux_map_snd (fun _ ↦ 0) C, List.filter_map, List.length_map]
      change (tagged.filter fun x ↦ decide (⟨x.2.arity, x.2.gate⟩ ∈ tOnlySet)).length = _
      rw [← filter_length_stableSortByKey
        (fun x ↦ decide (⟨x.2.arity, x.2.gate⟩ ∈ tOnlySet)) tagged]
      congr 1
      refine List.filter_congr fun x hx ↦ ?_
      have hx' := (mem_stableSortByKey tagged x).mp hx
      have hiff := tagTDepthAux_key_odd_iff (fun _ ↦ 0) C x hx'
      by_cases h : x.1 % 2 = 1
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    rw [hcount_eq]
    have hsum_range : ∀ m : ℕ,
        (∑ i : Fin m, (sorted.filter fun x ↦ decide (x.1 = 2 * i.1 + 1)).length) =
        (sorted.filter fun x ↦ decide (x.1 % 2 = 1 ∧ x.1 < 2 * m)).length := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        have hpart : ∀ (L : List (ℕ × PlacedGate n)),
            (L.filter fun x ↦ decide (x.1 % 2 = 1 ∧ x.1 < 2 * (m + 1))).length =
            (L.filter fun x ↦ decide (x.1 % 2 = 1 ∧ x.1 < 2 * m)).length +
            (L.filter fun x ↦ decide (x.1 = 2 * m + 1)).length := by
          intro L
          induction L with
          | nil => simp
          | cons y ys ihL =>
            simp only [List.filter_cons]
            by_cases h1 : y.1 % 2 = 1 ∧ y.1 < 2 * m
            · have h2 : y.1 % 2 = 1 ∧ y.1 < 2 * (m + 1) := ⟨h1.1, by omega⟩
              have h3 : y.1 ≠ 2 * m + 1 := by omega
              rw [decide_eq_true h2, decide_eq_true h1, decide_eq_false h3]
              simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, ihL]; omega
            · by_cases h3 : y.1 = 2 * m + 1
              · have h2 : y.1 % 2 = 1 ∧ y.1 < 2 * (m + 1) := ⟨by omega, by omega⟩
                rw [decide_eq_true h2, decide_eq_false h1, decide_eq_true h3]
                simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, ihL]; omega
              · have h2 : ¬(y.1 % 2 = 1 ∧ y.1 < 2 * (m + 1)) := by omega
                rw [decide_eq_false h2, decide_eq_false h1, decide_eq_false h3]
                simp only [Bool.false_eq_true, ↓reduceIte, ihL]
        rw [hpart sorted]
    have hcards : (∑ i : Fin D, (tLayers i).card) =
        ∑ i : Fin D, (sorted.filter fun x ↦ decide (x.1 = 2 * i.1 + 1)).length := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [htLayer_card i]
      simp [bucket]
    rw [hcards, hsum_range D]
    congr 1
    refine List.filter_congr fun x hx ↦ ?_
    have hlt := hkey_lt x hx
    by_cases hodd : x.1 % 2 = 1
    · have hlt2 : x.1 < 2 * D := by omega
      simp [hodd, hlt2]
    · simp [hodd]
  · rw [← hmat_sorted, hsplit]
    have hmap_flatten :
        (((List.range (2 * D + 1)).map fun k ↦
            sorted.filter fun x ↦ decide (x.1 = k)).flatten).map Prod.snd =
        ((List.range (2 * D + 1)).map bucket).flatten := by
      rw [List.map_flatten, List.map_map]; rfl
    rw [hmap_flatten]
    have hfold : ∀ m : ℕ, (hm : m ≤ D) →
        Circuit.matrix (((List.range (2 * m + 1)).map bucket).flatten) =
        (List.finRange m).foldl
          (fun U i ↦ Circuit.matrix (cliff ⟨i.1 + 1, by omega⟩) *
            Circuit.matrix ((tLayers ⟨i.1, by omega⟩).toList.map placedT) * U)
          (Circuit.matrix (cliff 0)) := by
      intro m hm
      induction m with
      | zero =>
        simp [cliff, List.range_succ]
      | succ m ih =>
        have hrange : List.range (2 * (m + 1) + 1) =
            List.range (2 * m + 1) ++ [2 * m + 1, 2 * m + 2] := by
          have : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
          rw [this, List.range_succ, List.range_succ, List.append_assoc]
          rfl
        rw [hrange, List.map_append, List.flatten_append, Circuit.matrix_append,
          ih (Nat.le_of_succ_le hm)]
        have hfinRange : List.finRange (m + 1) =
            (List.finRange m).map Fin.castSucc ++ [Fin.last m] := List.finRange_succ_last
        rw [hfinRange, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, Circuit.matrix_append, Fin.val_castSucc, Fin.val_last]
        rw [htLayer_mat ⟨m, hm⟩]
        rfl
    have hD := hfold D le_rfl
    have hstep_eq : ∀ (U : unitaryGroup (Fin n → Bool) ℂ) (i : Fin D),
        (cliff ⟨i.1 + 1, by omega⟩).matrix *
          Circuit.matrix ((tLayers ⟨i.1, by omega⟩).toList.map placedT) * U =
        (cliff i.succ).matrix * Circuit.matrix ((tLayers i).toList.map placedT) * U :=
      fun _ _ ↦ rfl
    simpa [hstep_eq] using hD

/-! ### Semantic API lemmas for `toffoliCount`, `tCount`, `toffoliDepth`, `tDepth` -/

@[simp] theorem toffoliCount_nil {n : ℕ} : toffoliCount ([] : Circuit n) = 0 := gateCount_nil _
@[simp] theorem tCount_nil {n : ℕ} : tCount ([] : Circuit n) = 0 := gateCount_nil _
@[simp] theorem toffoliDepth_nil {n : ℕ} : toffoliDepth ([] : Circuit n) = 0 := gateDepth_nil _
@[simp] theorem tDepth_nil {n : ℕ} : tDepth ([] : Circuit n) = 0 := gateDepth_nil _

theorem toffoliCount_cons {n : ℕ} (g : PlacedGate n) (C : Circuit n) :
    toffoliCount (g :: C) = (by classical exact if ⟨g.arity, g.gate⟩ ∈ toffoliOnlySet then 1 else 0)
      + toffoliCount C := gateCount_cons toffoliOnlySet g C

theorem tCount_cons {n : ℕ} (g : PlacedGate n) (C : Circuit n) :
    tCount (g :: C) = (by classical exact if ⟨g.arity, g.gate⟩ ∈ tOnlySet then 1 else 0) +
      tCount C := gateCount_cons tOnlySet g C

theorem toffoliCount_append {n : ℕ} (C D : Circuit n) :
    toffoliCount (C ++ D) = toffoliCount C + toffoliCount D := gateCount_append toffoliOnlySet C D

theorem tCount_append {n : ℕ} (C D : Circuit n) :
    tCount (C ++ D) = tCount C + tCount D := gateCount_append tOnlySet C D

theorem toffoliCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    toffoliCount (C.mapWires e) = toffoliCount C := gateCount_mapWires toffoliOnlySet e C

theorem tCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    tCount (C.mapWires e) = tCount C := gateCount_mapWires tOnlySet e C

theorem toffoliCount_eq_zero_of_disjoint {n : ℕ} {B : Set (Σ k, Gate k)} {C : Circuit n}
    (hC : Circuit.IsOver B C) (hdisj : Disjoint B toffoliOnlySet) : toffoliCount C = 0 :=
  gateCount_eq_zero_of_disjoint hC hdisj

theorem tCount_eq_zero_of_disjoint {n : ℕ} {B : Set (Σ k, Gate k)} {C : Circuit n}
    (hC : Circuit.IsOver B C) (hdisj : Disjoint B tOnlySet) : tCount C = 0 :=
  gateCount_eq_zero_of_disjoint hC hdisj

theorem toffoliCount_eq_zero_of_isOver_clifford {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cliffordGateSet C) : toffoliCount C = 0 :=
  gateCount_eq_zero_of_disjoint hC disjoint_clifford_toffoliOnly

theorem toffoliDepth_append_le {n : ℕ} (C D : Circuit n) :
    toffoliDepth (C ++ D) ≤ toffoliDepth C + toffoliDepth D :=
  gateDepth_append_le toffoliOnlySet C D

theorem tDepth_append_le {n : ℕ} (C D : Circuit n) :
    tDepth (C ++ D) ≤ tDepth C + tDepth D := gateDepth_append_le tOnlySet C D

theorem toffoliDepth_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    toffoliDepth (C.mapWires e) = toffoliDepth C := gateDepth_mapWires toffoliOnlySet e C

theorem tDepth_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    tDepth (C.mapWires e) = tDepth C := gateDepth_mapWires tOnlySet e C

theorem toffoliDepth_eq_zero_of_disjoint {n : ℕ} {B : Set (Σ k, Gate k)} {C : Circuit n}
    (hC : Circuit.IsOver B C) (hdisj : Disjoint B toffoliOnlySet) : toffoliDepth C = 0 :=
  gateDepth_eq_zero_of_disjoint hC hdisj

theorem tDepth_eq_zero_of_disjoint {n : ℕ} {B : Set (Σ k, Gate k)} {C : Circuit n}
    (hC : Circuit.IsOver B C) (hdisj : Disjoint B tOnlySet) : tDepth C = 0 :=
  gateDepth_eq_zero_of_disjoint hC hdisj

theorem toffoliDepth_singleton_le {n : ℕ} (g : PlacedGate n) : toffoliDepth [g] ≤ 1 :=
  gateDepth_singleton_le toffoliOnlySet g

theorem tDepth_singleton_le {n : ℕ} (g : PlacedGate n) : tDepth [g] ≤ 1 :=
  gateDepth_singleton_le tOnlySet g

theorem toffoliDepth_flatten_disjoint {n : ℕ} (Ls : List (Circuit n))
    (hdisj : Ls.Pairwise fun C₁ C₂ ↦ ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂)
    {d : ℕ} (hd : ∀ C ∈ Ls, toffoliDepth C ≤ d) : toffoliDepth Ls.flatten ≤ d :=
  gateDepth_flatten_disjoint toffoliOnlySet Ls hdisj hd

theorem tDepth_flatten_disjoint {n : ℕ} (Ls : List (Circuit n))
    (hdisj : Ls.Pairwise fun C₁ C₂ ↦ ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂)
    {d : ℕ} (hd : ∀ C ∈ Ls, tDepth C ≤ d) : tDepth Ls.flatten ≤ d :=
  gateDepth_flatten_disjoint tOnlySet Ls hdisj hd

theorem tDepth_append_disjoint {n : ℕ} {C₁ C₂ : Circuit n}
    (hdisj : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂) :
    tDepth (C₁ ++ C₂) ≤ max (tDepth C₁) (tDepth C₂) :=
  gateDepth_append_disjoint tOnlySet hdisj

theorem toffoliDepth_append_disjoint {n : ℕ} {C₁ C₂ : Circuit n}
    (hdisj : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, ∀ i₁ i₂, g₁.wires i₁ ≠ g₂.wires i₂) :
    toffoliDepth (C₁ ++ C₂) ≤ max (toffoliDepth C₁) (toffoliDepth C₂) :=
  gateDepth_append_disjoint toffoliOnlySet hdisj

theorem toffoliCount_singleton_of_mem {n : ℕ} {g : PlacedGate n}
    (hg : ⟨g.arity, g.gate⟩ ∈ toffoliOnlySet) : toffoliCount [g] = 1 := by
  classical simp [toffoliCount_cons, hg]

theorem toffoliCount_singleton_of_not_mem {n : ℕ} {g : PlacedGate n}
    (hg : ⟨g.arity, g.gate⟩ ∉ toffoliOnlySet) : toffoliCount [g] = 0 := by
  classical simp [toffoliCount_cons, hg]

theorem tCount_singleton_of_mem {n : ℕ} {g : PlacedGate n}
    (hg : ⟨g.arity, g.gate⟩ ∈ tOnlySet) : tCount [g] = 1 := by
  classical simp [tCount_cons, hg]

theorem tCount_singleton_of_not_mem {n : ℕ} {g : PlacedGate n}
    (hg : ⟨g.arity, g.gate⟩ ∉ tOnlySet) : tCount [g] = 0 := by
  classical simp [tCount_cons, hg]

theorem one_le_tDepth_of_mem {n : ℕ} {C : Circuit n} {g : PlacedGate n}
    (hg : g ∈ C) (hT : ⟨g.arity, g.gate⟩ ∈ tOnlySet) {q : Fin n} (hq : ∃ i, g.wires i = q) :
    1 ≤ tDepth C :=
  le_trans (one_le_depthVec_of_mem tOnlySet hg hT hq) (depthVec_le_gateDepth tOnlySet C q)

theorem one_le_toffoliDepth_of_mem {n : ℕ} {C : Circuit n} {g : PlacedGate n}
    (hg : g ∈ C) (hT : ⟨g.arity, g.gate⟩ ∈ toffoliOnlySet) {q : Fin n} (hq : ∃ i, g.wires i = q) :
    1 ≤ toffoliDepth C :=
  le_trans (one_le_depthVec_of_mem toffoliOnlySet hg hT hq)
    (depthVec_le_gateDepth toffoliOnlySet C q)

theorem toffoliDepth_singleton_of_mem {n : ℕ} {g : PlacedGate n}
    (hg : ⟨g.arity, g.gate⟩ ∈ toffoliOnlySet) (ha : 0 < g.arity) : toffoliDepth [g] = 1 :=
  gateDepth_singleton_of_mem toffoliOnlySet g hg ha

theorem tDepth_singleton_of_mem {n : ℕ} {g : PlacedGate n}
    (hg : ⟨g.arity, g.gate⟩ ∈ tOnlySet) (ha : 0 < g.arity) : tDepth [g] = 1 :=
  gateDepth_singleton_of_mem tOnlySet g hg ha

end Papers.arxiv_2512_24982
