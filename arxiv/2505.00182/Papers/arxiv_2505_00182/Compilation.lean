module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Daly, Thomas Krauss, Julia Shapiro,
   "Quantum Approaches to the Quadratic Assignment Problem", arXiv:2505.00182,
   https://arxiv.org/abs/2505.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00182.Circuits

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Correctness of Circuit-to-UDG-MWIS Compilation (Section 3.3)

This module formalizes Definition 3.3, Lemma 3.4 (`lem:correctness`), and Theorem 3.5
(`thm:correctness`) of *Quantum Approaches to the Quadratic Assignment Problem*
(`arXiv:2505.00182`):

- `IsCorrectCompilationWith` / `IsCorrectCompilation`: **Definition 3.3** (`main.tex:510-515`).
- `isCorrectCompilationWith_split` / `isCorrectCompilation_split`: **Lemma 3.4**
  (`lem:correctness`, `main.tex:519-577`), showing modularity of correct compilations across
  subcircuit splits with `k = k₁ + k₂ - |B(G₁, G₂)| / 2` and `w̃ = w̃₁ + w̃₂`.
- `isCorrectCompilationWith_closed` and `mwis_correspondence_closed`: **Theorem 3.5**
  (`thm:correctness`, `main.tex:581-595`), showing that tilewise correct compilations yield a
  correct compilation of any closed circuit with `k = ∑ (kᵢ - |V_con(Gᵢ)| / 2)` and `w̃ = ∑ w̃ᵢ`,
  and that for `δ > 2 w̃` the wire assignment map `x(S)` defines a surjection from the MWIS of
  `G_C` onto the maximum-weight valid assignments of `C`.
-/

public section

namespace Papers.arxiv_2505_00182

/-- Explicit-parameter form of **Definition 3.3 (`main.tex:510-515`)**: `G` is a correct
compilation of `C` with parameters `(k, wTilde)` if `wTilde ≥ 0`, `|w(x)| ≤ wTilde` for all valid
`x`, and for every `δ > 0`:
1. every valid assignment `x` is realized by an independent set `S ⊆ V(G)` with
   `w_circ(S, G) = k * δ + w(x)`;
2. every independent set `S ⊆ V(G)` satisfies `w_circ(S, G) ≤ k * δ + w(x(S))` if `x(S)` is valid,
   and `w_circ(S, G) ≤ (k - 1) * δ + wTilde` if `x(S)` is invalid. -/
def IsCorrectCompilationWith {C : WeightedCircuit} (G : CompiledCircuit C)
    (k : ℤ) (wTilde : ℝ) : Prop :=
  0 ≤ wTilde ∧
  (∀ x : WireId C → Bool, C.IsValidAssignment x → |C.assignmentWeight x| ≤ wTilde) ∧
  ∀ δ : ℝ, 0 < δ →
    (∀ x : WireId C → Bool, C.IsValidAssignment x →
      ∃ S : Finset (ℤ × ℤ), S ⊆ G.vertexSet ∧ kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) ∧
        G.wireAssignment S = x ∧ G.circuitWeight δ S = (k : ℝ) * δ + C.assignmentWeight x) ∧
    (∀ S : Finset (ℤ × ℤ), S ⊆ G.vertexSet → kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) →
      (C.IsValidAssignment (G.wireAssignment S) →
        G.circuitWeight δ S ≤ (k : ℝ) * δ + C.assignmentWeight (G.wireAssignment S)) ∧
      (¬ C.IsValidAssignment (G.wireAssignment S) →
        G.circuitWeight δ S ≤ ((k : ℝ) - 1) * δ + wTilde))

theorem isCorrectCompilationWith_iff {C : WeightedCircuit} {G : CompiledCircuit C}
    {k : ℤ} {wTilde : ℝ} :
    IsCorrectCompilationWith G k wTilde ↔
      0 ≤ wTilde ∧
      (∀ x : WireId C → Bool, C.IsValidAssignment x → |C.assignmentWeight x| ≤ wTilde) ∧
      ∀ δ : ℝ, 0 < δ →
        (∀ x : WireId C → Bool, C.IsValidAssignment x →
          ∃ S : Finset (ℤ × ℤ), S ⊆ G.vertexSet ∧ kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) ∧
            G.wireAssignment S = x ∧ G.circuitWeight δ S = (k : ℝ) * δ + C.assignmentWeight x) ∧
        (∀ S : Finset (ℤ × ℤ), S ⊆ G.vertexSet → kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) →
          (C.IsValidAssignment (G.wireAssignment S) →
            G.circuitWeight δ S ≤ (k : ℝ) * δ + C.assignmentWeight (G.wireAssignment S)) ∧
          (¬ C.IsValidAssignment (G.wireAssignment S) →
            G.circuitWeight δ S ≤ ((k : ℝ) - 1) * δ + wTilde)) := by
  rfl

/-- **Definition 3.3 (`main.tex:510-515`)**: `G` is a correct compilation of `C` if there exist
constants `k ∈ ℤ` and `wTilde : ℝ` satisfying `IsCorrectCompilationWith G k wTilde`. -/
def IsCorrectCompilation {C : WeightedCircuit} (G : CompiledCircuit C) : Prop :=
  ∃ (k : ℤ) (wTilde : ℝ), IsCorrectCompilationWith G k wTilde

theorem isCorrectCompilation_iff {C : WeightedCircuit} {G : CompiledCircuit C} :
    IsCorrectCompilation G ↔ ∃ (k : ℤ) (wTilde : ℝ), IsCorrectCompilationWith G k wTilde := by
  rfl

private def restrictWireAssignment {C : WeightedCircuit} {S : Finset (ℤ × ℤ)} (hS : S ⊆ C.cells)
    (x : WireId C → Bool) : WireId (C.restrict S hS) → Bool :=
  fun ⟨pe, hp, he⟩ ↦ x ⟨pe, hS hp, he⟩

private theorem assignmentWeight_split {C C₁ C₂ : WeightedCircuit} (h : SplitsInto C C₁ C₂)
    (x : WireId C → Bool) :
    C.assignmentWeight x =
      (C.restrict C₁.cells h.subset_left).assignmentWeight
        (restrictWireAssignment h.subset_left x) +
      (C.restrict C₂.cells h.subset_right).assignmentWeight
        (restrictWireAssignment h.subset_right x) := by
  classical
  have hunion : C.cells = C₁.cells ∪ C₂.cells := h.union_eq.symm
  rw [WeightedCircuit.assignmentWeight_eq_sum, WeightedCircuit.assignmentWeight_eq_sum,
    WeightedCircuit.assignmentWeight_eq_sum]
  let f : ℤ × ℤ → ℝ := fun p ↦
    if hp : p ∈ C.cells then (C.tile p).weight (C.tileEval x p hp) else 0
  have hC : ∑ p ∈ C.cells.attach, (C.tile p.1).weight (C.tileEval x p.1 p.2) =
      ∑ p ∈ C.cells, f p := by
    rw [← Finset.sum_attach C.cells]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [f, p.2]
  have hL :
      ∑ p ∈ (C.restrict C₁.cells h.subset_left).cells.attach,
          ((C.restrict C₁.cells h.subset_left).tile p.1).weight
            ((C.restrict C₁.cells h.subset_left).tileEval
              (restrictWireAssignment h.subset_left x) p.1 p.2) =
        ∑ p ∈ C₁.cells, f p := by
    rw [← Finset.sum_attach C₁.cells]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hpC : p.1 ∈ C.cells := h.subset_left p.2
    simp only [f, hpC, ↓reduceDIte]
    refine (C.tile p.1).weight_congr _ _ fun e he ↦ ?_
    rw [WeightedCircuit.tileEval_of_mem _ _ p.2 he, WeightedCircuit.tileEval_of_mem _ _ hpC he]
    rfl
  have hR :
      ∑ p ∈ (C.restrict C₂.cells h.subset_right).cells.attach,
          ((C.restrict C₂.cells h.subset_right).tile p.1).weight
            ((C.restrict C₂.cells h.subset_right).tileEval
              (restrictWireAssignment h.subset_right x) p.1 p.2) =
        ∑ p ∈ C₂.cells, f p := by
    rw [← Finset.sum_attach C₂.cells]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hpC : p.1 ∈ C.cells := h.subset_right p.2
    simp only [f, hpC, ↓reduceDIte]
    refine (C.tile p.1).weight_congr _ _ fun e he ↦ ?_
    rw [WeightedCircuit.tileEval_of_mem _ _ p.2 he, WeightedCircuit.tileEval_of_mem _ _ hpC he]
    rfl
  rw [hC, hL, hR, hunion, Finset.sum_union h.disjoint]

private theorem isValidAssignment_restrict {C : WeightedCircuit} {S : Finset (ℤ × ℤ)}
    (hS : S ⊆ C.cells) {x : WireId C → Bool} (hx : C.IsValidAssignment x) :
    (C.restrict S hS).IsValidAssignment (restrictWireAssignment hS x) := by
  rw [WeightedCircuit.isValidAssignment_iff] at hx ⊢
  refine ⟨fun p hp ↦ ?_, fun p hp e he hq ↦ ?_⟩
  · have hcongr :
        (C.tile p).valid ((C.restrict S hS).tileEval (restrictWireAssignment hS x) p hp) ↔
          (C.tile p).valid (C.tileEval x p (hS hp)) :=
      (C.tile p).valid_congr _ _ fun e he ↦ by
        rw [WeightedCircuit.tileEval_of_mem _ _ hp he,
          WeightedCircuit.tileEval_of_mem _ _ (hS hp) he]
        rfl
    exact hcongr.mpr (hx.1 p (hS hp))
  · exact hx.2 p (hS hp) e he (hS hq)

private theorem conCoord_restrict {C : WeightedCircuit} (G : CompiledCircuit C)
    {S : Finset (ℤ × ℤ)} (hS : S ⊆ C.cells) (p : ℤ × ℤ) (e : Edge)
    (he : e ∈ (C.tile p).wires) :
    (G.restrict S hS).conCoord p e he = G.conCoord p e he := by
  rw [CompiledCircuit.conCoord_eq (G.restrict S hS) p e he, CompiledCircuit.conCoord_eq G p e he]
  rfl

private theorem wireAssignment_inter_eq_restrict {C C₁ C₂ : WeightedCircuit}
    (G : CompiledCircuit C) (h : SplitsInto C C₁ C₂) (S : Finset (ℤ × ℤ)) :
    (G.restrict C₁.cells h.subset_left).wireAssignment
        (S ∩ (G.restrict C₁.cells h.subset_left).vertexSet) =
      restrictWireAssignment h.subset_left (G.wireAssignment S) := by
  ext ⟨⟨p, e⟩, hp, he⟩
  have hmem : G.conCoord p e he ∈ (G.restrict C₁.cells h.subset_left).vertexSet := by
    rw [← conCoord_restrict G h.subset_left p e he]
    exact (G.restrict C₁.cells h.subset_left).conCoord_mem_vertexSet hp he
  dsimp only [restrictWireAssignment]
  rw [CompiledCircuit.wireAssignment_apply (G.restrict C₁.cells h.subset_left) _ p hp e he,
    CompiledCircuit.wireAssignment_apply G S p (h.subset_left hp) e he,
    conCoord_restrict G h.subset_left p e he]
  have hiff : G.conCoord p e he ∈ S ∩ (G.restrict C₁.cells h.subset_left).vertexSet ↔
      G.conCoord p e he ∈ S := by
    simp [Finset.mem_inter, hmem]
  simp [hiff]

private theorem wireAssignment_inter_right_eq_restrict {C C₁ C₂ : WeightedCircuit}
    (G : CompiledCircuit C) (h : SplitsInto C C₁ C₂) (S : Finset (ℤ × ℤ)) :
    (G.restrict C₂.cells h.subset_right).wireAssignment
        (S ∩ (G.restrict C₂.cells h.subset_right).vertexSet) =
      restrictWireAssignment h.subset_right (G.wireAssignment S) := by
  ext ⟨⟨p, e⟩, hp, he⟩
  have hmem : G.conCoord p e he ∈ (G.restrict C₂.cells h.subset_right).vertexSet := by
    rw [← conCoord_restrict G h.subset_right p e he]
    exact (G.restrict C₂.cells h.subset_right).conCoord_mem_vertexSet hp he
  dsimp only [restrictWireAssignment]
  rw [CompiledCircuit.wireAssignment_apply (G.restrict C₂.cells h.subset_right) _ p hp e he,
    CompiledCircuit.wireAssignment_apply G S p (h.subset_right hp) e he,
    conCoord_restrict G h.subset_right p e he]
  have hiff : G.conCoord p e he ∈ S ∩ (G.restrict C₂.cells h.subset_right).vertexSet ↔
      G.conCoord p e he ∈ S := by
    simp [Finset.mem_inter, hmem]
  simp [hiff]

/-- Helper computing `|(B₁ ∪ B₂) \ S|` via a boundary matching `partner : B₁ → B₂`. -/
private theorem card_sharedBoundary_sdiff_eq_sum {C C₁ C₂ : WeightedCircuit}
    (G : CompiledCircuit C) (h : SplitsInto C C₁ C₂) (S : Finset (ℤ × ℤ))
    {partner : ℤ × ℤ → ℤ × ℤ} (hinj : Set.InjOn partner (boundaryLeft G h))
    (himg : (boundaryLeft G h).image partner = boundaryRight G h) :
    (sharedBoundary G h \ S).card =
      ∑ v ∈ boundaryLeft G h,
        ((if v ∉ S then (1 : ℕ) else 0) + (if partner v ∉ S then 1 else 0)) := by
  classical
  have hL :
      ∑ v ∈ boundaryLeft G h, (if v ∉ S then (1 : ℕ) else 0) = (boundaryLeft G h \ S).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext v; simp
  have hR :
      ∑ v ∈ boundaryLeft G h, (if partner v ∉ S then (1 : ℕ) else 0) =
        (boundaryRight G h \ S).card := by
    rw [← himg, Finset.sdiff_eq_filter]
    have hfilt :
        ((boundaryLeft G h).image partner).filter (fun w ↦ w ∉ S) =
          ((boundaryLeft G h).filter (fun v ↦ partner v ∉ S)).image partner := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hw⟩
        exact ⟨v, ⟨hv, hw⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hw⟩, rfl⟩
        exact ⟨⟨v, hv, rfl⟩, hw⟩
    rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_image (fun a ha b hb hab ↦
      hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab),
      Finset.sum_filter]
  rw [Finset.sum_add_distrib, hL, hR, ← Finset.card_union_of_disjoint
    ((boundary_disjoint G h).mono Finset.sdiff_subset Finset.sdiff_subset),
    ← Finset.union_sdiff_distrib, sharedBoundary_eq_union]

/-- **Lemma 3.4 (`lem:correctness`, `main.tex:519-577`)** with explicit parameters: if `C` splits
into `C₁` and `C₂` and their induced subcircuit graphs `G₁` and `G₂` are correct compilations with
parameters `(k₁, wTilde₁)` and `(k₂, wTilde₂)`, then `G_C` is a correct compilation of `C` with
parameters `k = k₁ + k₂ - |B(G₁)|` (`= k₁ + k₂ - |B(G₁, G₂)| / 2`) and
`wTilde = wTilde₁ + wTilde₂`. -/
theorem isCorrectCompilationWith_split {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂) {k₁ k₂ : ℤ} {wTilde₁ wTilde₂ : ℝ}
    (h₁ : IsCorrectCompilationWith (G.restrict C₁.cells h.subset_left) k₁ wTilde₁)
    (h₂ : IsCorrectCompilationWith (G.restrict C₂.cells h.subset_right) k₂ wTilde₂) :
    IsCorrectCompilationWith G (k₁ + k₂ - ((boundaryLeft G h).card : ℤ)) (wTilde₁ + wTilde₂) := by
  classical
  let G₁ := G.restrict C₁.cells h.subset_left
  let G₂ := G.restrict C₂.cells h.subset_right
  obtain ⟨partner, hpart_mem, hpart_inj, hpart_img, hpart_form⟩ := boundary_matching G h
  have hB_card :
      ∀ (S : Finset (ℤ × ℤ)), kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) →
        (boundaryLeft G h).card ≤ (sharedBoundary G h \ S).card := by
    intro S hSind
    rw [card_sharedBoundary_sdiff_eq_sum G h S hpart_inj hpart_img]
    have hsum_pair :
        ∀ v ∈ boundaryLeft G h,
          1 ≤ (if v ∉ S then (1 : ℕ) else 0) + (if partner v ∉ S then 1 else 0) := by
      intro v hv
      by_cases hvS : v ∈ S
      · have hpS : partner v ∉ S := fun hpS ↦
          hSind hvS hpS (hpart_mem v hv).2.ne (hpart_mem v hv).2
        simp [hvS, hpS]
      · simp [hvS]
    simpa using Finset.sum_le_sum hsum_pair
  refine ⟨by linarith [h₁.1, h₂.1], fun x hx ↦ ?_, fun δ hδ ↦ ⟨?_, ?_⟩⟩
  · -- Bound on `|w(x)| ≤ wTilde₁ + wTilde₂`
    rw [assignmentWeight_split h x]
    have hb₁ := h₁.2.1 _ (isValidAssignment_restrict h.subset_left hx)
    have hb₂ := h₂.2.1 _ (isValidAssignment_restrict h.subset_right hx)
    calc
      |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ wTilde₁ + wTilde₂ := add_le_add hb₁ hb₂
  · -- Property 1: realizing any valid assignment `x`
    intro x hx
    obtain ⟨S₁, hS₁sub, hS₁ind, hS₁x, hS₁w⟩ :=
      (h₁.2.2 δ hδ).1 (restrictWireAssignment h.subset_left x)
        (isValidAssignment_restrict h.subset_left hx)
    obtain ⟨S₂, hS₂sub, hS₂ind, hS₂x, hS₂w⟩ :=
      (h₂.2.2 δ hδ).1 (restrictWireAssignment h.subset_right x)
        (isValidAssignment_restrict h.subset_right hx)
    let S := S₁ ∪ S₂
    have hSsub : S ⊆ G.vertexSet := by
      rw [← vertexSet_union_of_split G h]
      exact Finset.union_subset_union hS₁sub hS₂sub
    have hS_inter₁ : S ∩ G₁.vertexSet = S₁ := by
      ext v
      simp only [S, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hv₁ | hv₂, hvG₁⟩
        · exact hv₁
        · exact absurd (hS₂sub hv₂)
            (Finset.disjoint_left.mp (vertexSet_disjoint_of_split G h) hvG₁)
      · intro hv₁
        exact ⟨Or.inl hv₁, hS₁sub hv₁⟩
    have hS_inter₂ : S ∩ G₂.vertexSet = S₂ := by
      ext v
      simp only [S, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hv₁ | hv₂, hvG₂⟩
        · exact absurd hvG₂
            (Finset.disjoint_left.mp (vertexSet_disjoint_of_split G h) (hS₁sub hv₁))
        · exact hv₂
      · intro hv₂
        exact ⟨Or.inr hv₂, hS₂sub hv₂⟩
    have hpair_xor : ∀ v ∈ boundaryLeft G h, (v ∈ S₁) ↔ (partner v ∉ S₂) := by
      intro v hv
      obtain ⟨p, hp, e, he, hq, rfl⟩ := (mem_boundaryLeft_iff G h).mp hv
      have hpeq := hpart_form p hp e he hq
      have he' : e.opp ∈ (C.tile (Edge.neighbor p e)).wires :=
        (C.wire_match p (h.subset_left hp) e (h.subset_right hq)).mp he
      have hagree := (WeightedCircuit.isValidAssignment_iff C x).mp hx |>.2 p
        (h.subset_left hp) e he (h.subset_right hq)
      have hv1 : G₁.wireAssignment S₁ ⟨(p, e), hp, he⟩ = x ⟨(p, e), h.subset_left hp, he⟩ :=
        congrFun hS₁x ⟨(p, e), hp, he⟩
      have hv2 : G₂.wireAssignment S₂ ⟨(Edge.neighbor p e, e.opp), hq, he'⟩ =
          x ⟨(Edge.neighbor p e, e.opp), h.subset_right hq, he'⟩ :=
        congrFun hS₂x ⟨(Edge.neighbor p e, e.opp), hq, he'⟩
      have hval_eq : e.wireVal (decide (G.conCoord p e he ∈ S₁)) =
          e.opp.wireVal (decide (G.conCoord (Edge.neighbor p e) e.opp he' ∈ S₂)) := by
        have hraw := (hv1.trans hagree).trans hv2.symm
        rw [CompiledCircuit.wireAssignment_apply G₁ S₁ p hp e he,
          CompiledCircuit.wireAssignment_apply G₂ S₂ (Edge.neighbor p e) hq e.opp he',
          conCoord_restrict G h.subset_left p e he,
          conCoord_restrict G h.subset_right (Edge.neighbor p e) e.opp he'] at hraw
        exact hraw
      rw [hpeq]
      rw [Edge.wireVal_eq_opp_iff] at hval_eq
      by_cases h1 : G.conCoord p e he ∈ S₁ <;>
        by_cases h2 : G.conCoord (Edge.neighbor p e) e.opp he' ∈ S₂ <;>
        simp [h1, h2] at hval_eq ⊢
    have hcross_disj : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ kingGraph.Adj u v := by
      intro u hu₁ v hv₂ hadj
      have huB : u ∈ boundaryLeft G h :=
        (mem_boundaryLeft_iff_exists_adj G h).mpr ⟨hS₁sub hu₁, v, hS₂sub hv₂, hadj⟩
      obtain ⟨p, hp, e, he, hq, rfl⟩ := (mem_boundaryLeft_iff G h).mp huB
      obtain ⟨q, hq', w, hw, rfl⟩ := G₂.mem_vertexSet_iff.mp (hS₂sub hv₂)
      have hpq : p ≠ q := fun heq ↦ Finset.disjoint_left.mp h.disjoint hp (heq ▸ hq')
      have hval_q : isInterior w ∨ ∃ e', onEdge e' w := by
        rcases (G.compile q).verts_valid w hw with hi | ⟨e', he', rfl⟩
        · exact Or.inl hi
        · exact Or.inr ⟨e', (G.compile q).conVertex_onEdge e' he'⟩
      rw [CompiledCircuit.conCoord_eq,
        kingGraph_globalCoord_adj_of_ne hpq
          (Or.inr ⟨e, (G.compile p).conVertex_onEdge e he⟩) hval_q] at hadj
      obtain ⟨e', rfl, he'p, he'q⟩ := hadj
      have hee' : e = e' := onEdge_disjoint ((G.compile p).conVertex_onEdge e he) he'p
      subst hee'
      rcases (G.compile (Edge.neighbor p e)).verts_valid w hw with hi | ⟨e₂, he₂, rfl⟩
      · exact absurd hi (not_isInterior_of_onEdge he'q)
      · have he₂e : e.opp = e₂ :=
          onEdge_disjoint he'q ((G.compile (Edge.neighbor p e)).conVertex_onEdge e₂ he₂)
        subst he₂e
        have hpart_eq : partner (G.conCoord p e he) =
            globalCoord (Edge.neighbor p e)
              ((G.compile (Edge.neighbor p e)).conVertex e.opp he₂) := by
          rw [← CompiledCircuit.conCoord_eq G (Edge.neighbor p e) e.opp he₂]
          exact hpart_form p hp e he hq'
        exact ((hpair_xor _ huB).mp hu₁) (hpart_eq ▸ hv₂)
    have hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) := by
      intro u hu v hv huv hadj
      simp only [Finset.mem_coe, S, Finset.mem_union] at hu hv
      rcases hu with hu₁ | hu₂ <;> rcases hv with hv₁ | hv₂
      · exact hS₁ind hu₁ hv₁ huv hadj
      · exact hcross_disj u hu₁ v hv₂ hadj
      · exact hcross_disj v hv₁ u hu₂ hadj.symm
      · exact hS₂ind hu₂ hv₂ huv hadj
    have hSx : G.wireAssignment S = x := by
      ext ⟨⟨p, e⟩, hp, he⟩
      have hp' := hp
      rw [← h.union_eq, Finset.mem_union] at hp'
      rcases hp' with hp₁ | hp₂
      · have h1 := congrFun (wireAssignment_inter_eq_restrict G h S) ⟨(p, e), hp₁, he⟩
        rw [hS_inter₁, hS₁x] at h1
        simpa [restrictWireAssignment] using h1.symm
      · have h2 := congrFun (wireAssignment_inter_right_eq_restrict G h S) ⟨(p, e), hp₂, he⟩
        rw [hS_inter₂, hS₂x] at h2
        simpa [restrictWireAssignment] using h2.symm
    have hB_exact : (sharedBoundary G h \ S).card = (boundaryLeft G h).card := by
      rw [card_sharedBoundary_sdiff_eq_sum G h S hpart_inj hpart_img]
      have hsum_pair :
          ∀ v ∈ boundaryLeft G h,
            (if v ∉ S then (1 : ℕ) else 0) + (if partner v ∉ S then 1 else 0) = 1 := by
        intro v hv
        have hv_in : (v ∈ S) ↔ (v ∈ S₁) := by
          simp only [S, Finset.mem_union]
          exact ⟨fun h' ↦ h'.elim id (fun h2 ↦
            absurd (hS₂sub h2)
              (Finset.disjoint_left.mp (vertexSet_disjoint_of_split G h)
                (boundaryLeft_subset_vertexSet G h hv))), Or.inl⟩
        have hp_in : (partner v ∈ S) ↔ (partner v ∈ S₂) := by
          simp only [S, Finset.mem_union]
          exact ⟨fun h' ↦ h'.elim (fun h1 ↦
            absurd (boundaryRight_subset_vertexSet G h (hpart_mem v hv).1)
              (Finset.disjoint_left.mp (vertexSet_disjoint_of_split G h) (hS₁sub h1))) id, Or.inr⟩
        have hxor := hpair_xor v hv
        by_cases h1 : v ∈ S₁
        · have h2 : partner v ∉ S₂ := hxor.mp h1
          simp [hv_in, hp_in, h1, h2]
        · have h2 : partner v ∈ S₂ := not_not.mp fun hnot ↦ h1 (hxor.mpr hnot)
          simp [hv_in, hp_in, h1, h2]
      simpa using Finset.sum_congr rfl hsum_pair
    refine ⟨S, hSsub, hSind, hSx, ?_⟩
    have hw := circuitWeight_split G h δ hSsub
    dsimp only at hw
    rw [hw, hS_inter₁, hS_inter₂, hS₁w, hS₂w, hB_exact, assignmentWeight_split h x]
    push_cast
    ring
  · -- Property 2: upper bounds for any independent set `S`
    intro S hSsub hSind
    let S₁ := S ∩ G₁.vertexSet
    let S₂ := S ∩ G₂.vertexSet
    have hS₁ind : kingGraph.IsIndepSet (S₁ : Set (ℤ × ℤ)) :=
      hSind.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
    have hS₂ind : kingGraph.IsIndepSet (S₂ : Set (ℤ × ℤ)) :=
      hSind.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
    have h1_all := (h₁.2.2 δ hδ).2 S₁ Finset.inter_subset_right hS₁ind
    have h2_all := (h₂.2.2 δ hδ).2 S₂ Finset.inter_subset_right hS₂ind
    have h1_any : G₁.circuitWeight δ S₁ ≤ (k₁ : ℝ) * δ + wTilde₁ := by
      by_cases hv : (C.restrict C₁.cells h.subset_left).IsValidAssignment (G₁.wireAssignment S₁)
      · have hle := h1_all.1 hv
        have hab := h₁.2.1 _ hv
        linarith [le_abs_self ((C.restrict C₁.cells h.subset_left).assignmentWeight
          (G₁.wireAssignment S₁))]
      · linarith [h1_all.2 hv]
    have h2_any : G₂.circuitWeight δ S₂ ≤ (k₂ : ℝ) * δ + wTilde₂ := by
      by_cases hv : (C.restrict C₂.cells h.subset_right).IsValidAssignment (G₂.wireAssignment S₂)
      · have hle := h2_all.1 hv
        have hab := h₂.2.1 _ hv
        linarith [le_abs_self ((C.restrict C₂.cells h.subset_right).assignmentWeight
          (G₂.wireAssignment S₂))]
      · linarith [h2_all.2 hv]
    have hB_le : ((boundaryLeft G h).card : ℝ) ≤ ((sharedBoundary G h \ S).card : ℝ) := by
      exact_mod_cast hB_card S hSind
    have hw := circuitWeight_split G h δ hSsub
    dsimp only at hw
    constructor
    · -- Case `x(S)` valid
      intro hx
      have hx₁ : (C.restrict C₁.cells h.subset_left).IsValidAssignment (G₁.wireAssignment S₁) := by
        rw [wireAssignment_inter_eq_restrict G h S]
        exact isValidAssignment_restrict h.subset_left hx
      have hx₂ : (C.restrict C₂.cells h.subset_right).IsValidAssignment (G₂.wireAssignment S₂) := by
        rw [wireAssignment_inter_right_eq_restrict G h S]
        exact isValidAssignment_restrict h.subset_right hx
      have hw₁ := h1_all.1 hx₁
      have hw₂ := h2_all.1 hx₂
      rw [wireAssignment_inter_eq_restrict G h S] at hw₁
      rw [wireAssignment_inter_right_eq_restrict G h S] at hw₂
      rw [hw, assignmentWeight_split h (G.wireAssignment S)]
      push_cast
      nlinarith
    · -- Case `x(S)` invalid
      intro hnotx
      by_cases hx₁ :
          (C.restrict C₁.cells h.subset_left).IsValidAssignment (G₁.wireAssignment S₁)
      · by_cases hx₂ :
            (C.restrict C₂.cells h.subset_right).IsValidAssignment (G₂.wireAssignment S₂)
        · -- Case 3: `x₁` and `x₂` valid, so some boundary wire pair disagrees!
          have hdisagree : ∃ v₀ ∈ boundaryLeft G h, v₀ ∉ S ∧ partner v₀ ∉ S := by
            by_contra hall
            push Not at hall
            apply hnotx
            rw [wireAssignment_inter_eq_restrict G h S] at hx₁
            rw [wireAssignment_inter_right_eq_restrict G h S] at hx₂
            rw [WeightedCircuit.isValidAssignment_iff] at hx₁ hx₂ ⊢
            refine ⟨fun p hp ↦ ?_, fun p hp e he hq ↦ ?_⟩
            · have hp' := hp
              rw [← h.union_eq, Finset.mem_union] at hp'
              rcases hp' with hp₁ | hp₂
              · exact ((C.tile p).valid_congr _ _ fun e he ↦ by
                  rw [WeightedCircuit.tileEval_of_mem (C.restrict C₁.cells h.subset_left) _ hp₁ he,
                    WeightedCircuit.tileEval_of_mem C _ hp he]; rfl).mp (hx₁.1 p hp₁)
              · exact ((C.tile p).valid_congr _ _ fun e he ↦ by
                  rw [WeightedCircuit.tileEval_of_mem (C.restrict C₂.cells h.subset_right) _ hp₂ he,
                    WeightedCircuit.tileEval_of_mem C _ hp he]; rfl).mp (hx₂.1 p hp₂)
            · have hp' := hp
              have hq' := hq
              rw [← h.union_eq, Finset.mem_union] at hp' hq'
              rcases hp' with hp₁ | hp₂ <;> rcases hq' with hq₁ | hq₂
              · exact hx₁.2 p hp₁ e he hq₁
              · have hvB : G.conCoord p e he ∈ boundaryLeft G h :=
                  (mem_boundaryLeft_iff G h).mpr ⟨p, hp₁, e, he, hq₂, rfl⟩
                have hpeq := hpart_form p hp₁ e he hq₂
                have hadj := (hpart_mem _ hvB).2
                have hnotboth : ¬ (G.conCoord p e he ∈ S ∧ partner (G.conCoord p e he) ∈ S) :=
                  fun ⟨h1, h2⟩ ↦ hSind h1 h2 hadj.ne hadj
                have hor : G.conCoord p e he ∈ S ∨ partner (G.conCoord p e he) ∈ S := by
                  by_cases h1 : G.conCoord p e he ∈ S
                  · exact Or.inl h1
                  · exact Or.inr (hall _ hvB h1)
                rw [CompiledCircuit.wireAssignment_apply G S p hp e he,
                  CompiledCircuit.wireAssignment_apply G S (Edge.neighbor p e) hq e.opp
                    ((C.wire_match p hp e hq).mp he),
                  Edge.wireVal_eq_opp_iff, ← hpeq]
                rcases hor with h1 | h2
                · have h2' : partner (G.conCoord p e he) ∉ S := fun h2 ↦ hnotboth ⟨h1, h2⟩
                  simp [h1, h2']
                · have h1' : G.conCoord p e he ∉ S := fun h1 ↦ hnotboth ⟨h1, h2⟩
                  simp [h1', h2]
              · have he' : e.opp ∈ (C.tile (Edge.neighbor p e)).wires :=
                  (C.wire_match p hp e hq).mp he
                have hnb : Edge.neighbor (Edge.neighbor p e) e.opp ∈ C₂.cells := by simpa using hp₂
                have hvB : G.conCoord (Edge.neighbor p e) e.opp he' ∈ boundaryLeft G h :=
                  (mem_boundaryLeft_iff G h).mpr ⟨Edge.neighbor p e, hq₁, e.opp, he', hnb, rfl⟩
                have hpeq : partner (G.conCoord (Edge.neighbor p e) e.opp he') =
                    G.conCoord p e he := by
                  rw [hpart_form (Edge.neighbor p e) hq₁ e.opp he' hnb]
                  exact G.conCoord_congr (Edge.neighbor_opp p e) (Edge.opp_opp e)
                have hadj := (hpart_mem _ hvB).2
                have hnotboth : ¬ (G.conCoord (Edge.neighbor p e) e.opp he' ∈ S ∧
                    G.conCoord p e he ∈ S) :=
                  fun ⟨h1, h2⟩ ↦ hSind h1 h2 (hpeq ▸ hadj).ne (hpeq ▸ hadj)
                have hor : G.conCoord (Edge.neighbor p e) e.opp he' ∈ S ∨
                    G.conCoord p e he ∈ S := by
                  by_cases h1 : G.conCoord (Edge.neighbor p e) e.opp he' ∈ S
                  · exact Or.inl h1
                  · exact Or.inr (hpeq ▸ hall _ hvB h1)
                rw [CompiledCircuit.wireAssignment_apply G S p hp e he,
                  CompiledCircuit.wireAssignment_apply G S (Edge.neighbor p e) hq e.opp he',
                  Edge.wireVal_eq_opp_iff]
                rcases hor with h1 | h2
                · have h2' : G.conCoord p e he ∉ S := fun h2 ↦ hnotboth ⟨h1, h2⟩
                  simp [h1, h2']
                · have h1' : G.conCoord (Edge.neighbor p e) e.opp he' ∉ S :=
                    fun h1 ↦ hnotboth ⟨h1, h2⟩
                  simp [h1', h2]
              · exact hx₂.2 p hp₂ e he hq₂
          obtain ⟨v₀, hv₀B, hv₀S, hpv₀S⟩ := hdisagree
          have hB_strict : (boundaryLeft G h).card + 1 ≤ (sharedBoundary G h \ S).card := by
            rw [card_sharedBoundary_sdiff_eq_sum G h S hpart_inj hpart_img]
            have hsum_pair :
                ∀ v ∈ boundaryLeft G h,
                  (if v = v₀ then (2 : ℕ) else 1) ≤
                    (if v ∉ S then (1 : ℕ) else 0) + (if partner v ∉ S then 1 else 0) := by
              intro v hv
              by_cases heq : v = v₀
              · subst heq; simp [hv₀S, hpv₀S]
              · simp only [heq, ↓reduceIte]
                by_cases hvS : v ∈ S
                · have hpS : partner v ∉ S := fun hpS ↦
                    hSind hvS hpS (hpart_mem v hv).2.ne (hpart_mem v hv).2
                  simp [hvS, hpS]
                · simp [hvS]
            have hle := Finset.sum_le_sum hsum_pair
            have hLHS :
                ∑ v ∈ boundaryLeft G h, (if v = v₀ then (2 : ℕ) else 1) =
                  (boundaryLeft G h).card + 1 := by
              have hsplit :
                  ∀ v ∈ boundaryLeft G h,
                    (if v = v₀ then (2 : ℕ) else 1) = 1 + (if v = v₀ then 1 else 0) := by
                intro v _; split_ifs <;> omega
              rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
              simp [hv₀B]
            linarith
          have hB_strictR :
              ((boundaryLeft G h).card : ℝ) + 1 ≤ ((sharedBoundary G h \ S).card : ℝ) := by
            exact_mod_cast hB_strict
          rw [hw]
          push_cast
          nlinarith
        · -- Case 2: `x₂` invalid
          have hw₂ := h2_all.2 hx₂
          rw [hw]
          push_cast
          nlinarith
      · -- Case 1: `x₁` invalid
        have hw₁ := h1_all.2 hx₁
        rw [hw]
        push_cast
        nlinarith

/-- **Lemma 3.4 (`lem:correctness`, `main.tex:519-521`)**: If `C` splits into `C₁` and `C₂` and
both induced subcircuit graphs are correct compilations, then `G_C` is a correct compilation of `C`.
-/
theorem isCorrectCompilation_split {C C₁ C₂ : WeightedCircuit} (G : CompiledCircuit C)
    (h : SplitsInto C C₁ C₂)
    (h₁ : IsCorrectCompilation (G.restrict C₁.cells h.subset_left))
    (h₂ : IsCorrectCompilation (G.restrict C₂.cells h.subset_right)) :
    IsCorrectCompilation G := by
  obtain ⟨k₁, wTilde₁, hk₁⟩ := h₁
  obtain ⟨k₂, wTilde₂, hk₂⟩ := h₂
  exact ⟨k₁ + k₂ - ((boundaryLeft G h).card : ℤ), wTilde₁ + wTilde₂,
    isCorrectCompilationWith_split G h hk₁ hk₂⟩

/-- General induction over a subcircuit `S ⊆ C.cells`: tilewise correct compilations yield a
correct compilation of `G.restrict S hS` with the additive invariant
`2 * k - |V_con(G_S)| = ∑_{p ∈ S} (2 * k_p - |V_con(G_p)|)` and `wTilde = ∑_{p ∈ S} wTilde_p`. -/
theorem isCorrectCompilationWith_subcircuit {C : WeightedCircuit} (G : CompiledCircuit C)
    (kTile : ℤ × ℤ → ℤ) (wTildeTile : ℤ × ℤ → ℝ)
    (htiles : ∀ p (hp : p ∈ C.cells),
      IsCorrectCompilationWith (G.tileSubcircuit p hp) (kTile p) (wTildeTile p))
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ C.cells) :
    ∃ k : ℤ,
      2 * k - ((G.restrict S hS).connectingVertices.card : ℤ) =
        ∑ p ∈ S.attach,
          (2 * kTile p.1 - ((G.tileSubcircuit p.1 (hS p.2)).connectingVertices.card : ℤ)) ∧
      IsCorrectCompilationWith (G.restrict S hS) k (∑ p ∈ S, wTildeTile p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hcon_empty : (G.restrict ∅ hS).connectingVertices = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        obtain ⟨p, hp, _⟩ := (G.restrict ∅ hS).mem_connectingVertices_iff.mp hv
        exact Finset.notMem_empty p hp
    have hv_empty : (G.restrict ∅ hS).vertexSet = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        obtain ⟨p, hp, _⟩ := (G.restrict ∅ hS).mem_vertexSet_iff.mp hv
        exact Finset.notMem_empty p hp
    have hw0 : ∀ y, (C.restrict ∅ hS).assignmentWeight y = 0 := fun y ↦ by
      rw [WeightedCircuit.assignmentWeight_eq_sum]
      exact Finset.sum_eq_zero fun p _ ↦ absurd p.2 (by simp)
    refine ⟨0, ?_, ?_⟩
    · simp [hcon_empty]
    · refine ⟨by simp, fun x _ ↦ ?_, fun δ _ ↦ ⟨fun x _ ↦ ?_, fun T hT _ ↦ ?_⟩⟩
      · simp [hw0]
      · refine ⟨∅, Finset.empty_subset _, by simp, ?_, ?_⟩
        · ext ⟨⟨p, _⟩, hp, _⟩
          exact absurd hp (Finset.notMem_empty p)
        · rw [CompiledCircuit.circuitWeight_eq, hcon_empty, hw0]; simp
      · have hT0 : T = ∅ := Finset.subset_empty.mp (hv_empty ▸ hT)
        subst hT0
        refine ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩
        · rw [CompiledCircuit.circuitWeight_eq, hcon_empty, hw0]; simp
        · exfalso
          exact hnot ((WeightedCircuit.isValidAssignment_iff _ _).mpr
            ⟨fun p hp ↦ absurd hp (Finset.notMem_empty p),
              fun p hp _ _ _ ↦ absurd hp (Finset.notMem_empty p)⟩)
  | @insert p s hp_not_mem ih =>
    have hpC : p ∈ C.cells := hS (Finset.mem_insert_self p s)
    have hsC : s ⊆ C.cells := Finset.Subset.trans (Finset.subset_insert p s) hS
    obtain ⟨ks, hks_inv, hks_corr⟩ := ih hsC
    let C' := C.restrict (insert p s) hS
    let G' := G.restrict (insert p s) hS
    have hsplit : SplitsInto C' (C.tileSubcircuit p hpC) (C.restrict s hsC) :=
      { union_eq := by simp [C']
        disjoint := by simp [hp_not_mem]
        tile_left := rfl
        tile_right := rfl }
    have hcorr_ins := isCorrectCompilationWith_split G' hsplit (htiles p hpC) hks_corr
    have hcon_part := connectingVertices_partition_of_split G' hsplit
    have hcard_con :
        G'.connectingVertices.card + 2 * (boundaryLeft G' hsplit).card =
          (G.tileSubcircuit p hpC).connectingVertices.card +
            (G.restrict s hsC).connectingVertices.card := by
      rw [← card_sharedBoundary_eq_two_mul G' hsplit,
        ← Finset.card_union_of_disjoint hcon_part.2.1,
        hcon_part.1,
        Finset.card_union_of_disjoint hcon_part.2.2]
      rfl
    have hcard_conZ :
        (G'.connectingVertices.card : ℤ) + 2 * ((boundaryLeft G' hsplit).card : ℤ) =
          ((G.tileSubcircuit p hpC).connectingVertices.card : ℤ) +
            ((G.restrict s hsC).connectingVertices.card : ℤ) := by
      exact_mod_cast hcard_con
    refine ⟨kTile p + ks - ((boundaryLeft G' hsplit).card : ℤ), ?_, ?_⟩
    · have hsum_attach :
          ∑ q ∈ (insert p s).attach,
              (2 * kTile q.1 - ((G.tileSubcircuit q.1 (hS q.2)).connectingVertices.card : ℤ)) =
            (2 * kTile p - ((G.tileSubcircuit p hpC).connectingVertices.card : ℤ)) +
            ∑ q ∈ s.attach,
              (2 * kTile q.1 -
                ((G.tileSubcircuit q.1 (hsC q.2)).connectingVertices.card : ℤ)) := by
        let f : ℤ × ℤ → ℤ := fun q ↦
          if hq : q ∈ C.cells then
            2 * kTile q - ((G.tileSubcircuit q hq).connectingVertices.card : ℤ)
          else 0
        have hLHS :
            ∑ q ∈ (insert p s).attach,
                (2 * kTile q.1 - ((G.tileSubcircuit q.1 (hS q.2)).connectingVertices.card : ℤ)) =
              ∑ q ∈ insert p s, f q := by
          rw [← Finset.sum_attach (insert p s)]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp [f, hS q.2]
        have hRHS :
            ∑ q ∈ s.attach,
                (2 * kTile q.1 - ((G.tileSubcircuit q.1 (hsC q.2)).connectingVertices.card : ℤ)) =
              ∑ q ∈ s, f q := by
          rw [← Finset.sum_attach s]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp [f, hsC q.2]
        rw [hLHS, hRHS, Finset.sum_insert hp_not_mem]
        simp [f, hpC]
      rw [hsum_attach, ← hks_inv]
      linarith
    · rw [Finset.sum_insert hp_not_mem]
      exact hcorr_ins

/-- **Theorem 3.5, Part 1 (`thm:correctness`, `main.tex:581-588`)**: For a closed circuit `C`, if
every tile graph `G_p` is a correct compilation of tile `p` with parameters `(k_p, wTilde_p)`, then
`G_C` is a correct compilation of `C` with
`k = ∑_{p ∈ C} (k_p - |V_con(G_p)| / 2)` and `wTilde = ∑_{p ∈ C} wTilde_p`. -/
theorem isCorrectCompilationWith_closed {C : WeightedCircuit} (G : CompiledCircuit C)
    (hclosed : C.IsClosed) (kTile : ℤ × ℤ → ℤ) (wTildeTile : ℤ × ℤ → ℝ)
    (htiles : ∀ p (hp : p ∈ C.cells),
      IsCorrectCompilationWith (G.tileSubcircuit p hp) (kTile p) (wTildeTile p)) :
    ∃ k : ℤ,
      (k : ℝ) = ∑ p ∈ C.cells.attach,
        ((kTile p.1 : ℝ) - ((G.tileSubcircuit p.1 p.2).connectingVertices.card : ℝ) / 2) ∧
      IsCorrectCompilationWith G k (∑ p ∈ C.cells, wTildeTile p) := by
  obtain ⟨k, hinv, hcorr⟩ :=
    isCorrectCompilationWith_subcircuit G kTile wTildeTile htiles C.cells (Finset.Subset.refl _)
  have hempty : (G.restrict C.cells (Finset.Subset.refl _)).connectingVertices = ∅ :=
    (G.restrict C.cells (Finset.Subset.refl _)).isClosed_iff_connectingVertices_empty.mp hclosed
  have hinv' :
      2 * k = ∑ p ∈ C.cells.attach,
        (2 * kTile p.1 - ((G.tileSubcircuit p.1 p.2).connectingVertices.card : ℤ)) := by
    simpa [hempty] using hinv
  refine ⟨k, ?_, hcorr⟩
  have hR :
      (2 : ℝ) * (k : ℝ) = ∑ p ∈ C.cells.attach,
        ((2 : ℝ) * (kTile p.1 : ℝ) -
          ((G.tileSubcircuit p.1 p.2).connectingVertices.card : ℝ)) := by
    have := congrArg (Int.cast (R := ℝ)) hinv'
    simpa [Int.cast_sum, Int.cast_sub, Int.cast_mul] using this
  have hmul :
      (2 : ℝ) * ∑ p ∈ C.cells.attach,
          ((kTile p.1 : ℝ) - ((G.tileSubcircuit p.1 p.2).connectingVertices.card : ℝ) / 2) =
        ∑ p ∈ C.cells.attach,
          ((2 : ℝ) * (kTile p.1 : ℝ) -
            ((G.tileSubcircuit p.1 p.2).connectingVertices.card : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  linarith

/-- **Theorem 3.5, Part 2 (`thm:correctness`, `main.tex:581-595`)**: When `C` is a closed circuit
admitting at least one valid assignment, `G` is a correct compilation of `C` with parameters
`(k, wTilde)`, and `δ > 2 * wTilde`, the wire assignment map `x(S)` sends every MWIS of `G_C` to a
maximum-weight valid assignment of `C`, and maps the set of MWIS of `G_C` surjectively onto the
set of maximum-weight valid assignments of `C`. -/
theorem mwis_correspondence_closed {C : WeightedCircuit} (G : CompiledCircuit C)
    (hclosed : C.IsClosed) {k : ℤ} {wTilde δ : ℝ}
    (hcorr : IsCorrectCompilationWith G k wTilde)
    (hne : ∃ x : WireId C → Bool, C.IsValidAssignment x)
    (hδ : 2 * wTilde < δ) :
    Set.MapsTo G.graphWireAssignment
      {S : Finset G.vertexSet | IsMWIS G.graph (G.graphWeight δ) S}
      {x : WireId C → Bool | IsOptimalCBOP C.toCBOP x} ∧
    Set.SurjOn G.graphWireAssignment
      {S : Finset G.vertexSet | IsMWIS G.graph (G.graphWeight δ) S}
      {x : WireId C → Bool | IsOptimalCBOP C.toCBOP x} := by
  classical
  have hδpos : 0 < δ := by linarith [hcorr.1]
  let lift : Finset (ℤ × ℤ) → Finset G.vertexSet := fun S ↦
    Finset.univ.filter fun v : G.vertexSet ↦ v.1 ∈ S
  have hlift_map : ∀ {S : Finset (ℤ × ℤ)}, S ⊆ G.vertexSet →
      (lift S).map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
    intro S hS
    ext v
    simp only [lift, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hv ↦ ⟨⟨v, hS hv⟩, hv, rfl⟩⟩
  have hvalid_lift :
      ∀ {x : WireId C → Bool}, C.IsValidAssignment x →
        ∃ S : Finset G.vertexSet,
          G.graph.IsIndepSet (S : Set G.vertexSet) ∧
          G.graphWireAssignment S = x ∧
          subsetWeight (G.graphWeight δ) S = (k : ℝ) * δ + C.assignmentWeight x := by
    intro x hx
    obtain ⟨S, hSsub, hSind, hSx, hSw⟩ := (hcorr.2.2 δ hδpos).1 x hx
    refine ⟨lift S, ?_, ?_, ?_⟩
    · rw [G.isIndepSet_graph_iff, hlift_map hSsub]
      exact hSind
    · simp only [CompiledCircuit.graphWireAssignment_eq, hlift_map hSsub, hSx]
    · rw [G.subsetWeight_graphWeight, hlift_map hSsub,
        ← G.circuitWeight_eq_subsetWeight_of_closed hclosed δ S, hSw]
  have hmwis_valid :
      ∀ S : Finset G.vertexSet, IsMWIS G.graph (G.graphWeight δ) S →
        C.IsValidAssignment (G.graphWireAssignment S) := by
    intro S hSmwis
    rw [isMWIS_iff] at hSmwis
    by_contra hnot
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨S₀, hS₀ind, _, hS₀w⟩ := hvalid_lift hx₀
    have hle := hSmwis.2 S₀ hS₀ind
    let T := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hTsub : T ⊆ G.vertexSet := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
      exact u.2
    have hTind : kingGraph.IsIndepSet (T : Set (ℤ × ℤ)) :=
      (G.isIndepSet_graph_iff S).mp hSmwis.1
    have hSw_ub : subsetWeight (G.graphWeight δ) S ≤ ((k : ℝ) - 1) * δ + wTilde := by
      rw [G.subsetWeight_graphWeight, ← G.circuitWeight_eq_subsetWeight_of_closed hclosed δ T]
      exact ((hcorr.2.2 δ hδpos).2 T hTsub hTind).2
        (by simpa [CompiledCircuit.graphWireAssignment_eq] using hnot)
    have hx₀_lb : -wTilde ≤ C.assignmentWeight x₀ := by
      have := hcorr.2.1 x₀ hx₀
      linarith [neg_abs_le (C.assignmentWeight x₀)]
    linarith
  constructor
  · -- MapsTo: every MWIS maps to an optimal valid assignment
    intro S hSmwis
    change IsMWIS G.graph (G.graphWeight δ) S at hSmwis
    change IsOptimalCBOP C.toCBOP (G.graphWireAssignment S)
    have hxval : C.IsValidAssignment (G.graphWireAssignment S) := hmwis_valid S hSmwis
    rw [isMWIS_iff] at hSmwis
    refine isOptimalCBOP_iff.mpr ⟨(C.mem_toCBOP_valid_iff _).mpr hxval, fun y hy ↦ ?_⟩
    rw [C.mem_toCBOP_valid_iff] at hy
    rw [C.toCBOP_weight, C.toCBOP_weight]
    obtain ⟨Sy, hSyind, _, hSyw⟩ := hvalid_lift hy
    have hle := hSmwis.2 Sy hSyind
    let T := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hTsub : T ⊆ G.vertexSet := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
      exact u.2
    have hTind : kingGraph.IsIndepSet (T : Set (ℤ × ℤ)) :=
      (G.isIndepSet_graph_iff S).mp hSmwis.1
    have hSw_ub :
        subsetWeight (G.graphWeight δ) S ≤
          (k : ℝ) * δ + C.assignmentWeight (G.graphWireAssignment S) := by
      rw [G.subsetWeight_graphWeight, ← G.circuitWeight_eq_subsetWeight_of_closed hclosed δ T,
        CompiledCircuit.graphWireAssignment_eq]
      exact ((hcorr.2.2 δ hδpos).2 T hTsub hTind).1
        (by simpa [CompiledCircuit.graphWireAssignment_eq] using hxval)
    linarith
  · -- SurjOn: every optimal valid assignment is hit by a MWIS
    intro xStar hxStar
    obtain ⟨hxStar_val, hxStar_max⟩ := isOptimalCBOP_iff.mp hxStar
    rw [C.mem_toCBOP_valid_iff] at hxStar_val
    obtain ⟨SStar, hSStar_ind, hSStar_x, hSStar_w⟩ := hvalid_lift hxStar_val
    refine ⟨SStar, isMWIS_iff.mpr ⟨hSStar_ind, fun T hTind ↦ ?_⟩, hSStar_x⟩
    let T' := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hT'sub : T' ⊆ G.vertexSet := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
      exact u.2
    have hT'ind : kingGraph.IsIndepSet (T' : Set (ℤ × ℤ)) :=
      (G.isIndepSet_graph_iff T).mp hTind
    rw [hSStar_w, G.subsetWeight_graphWeight,
      ← G.circuitWeight_eq_subsetWeight_of_closed hclosed δ T']
    by_cases hTv : C.IsValidAssignment (G.wireAssignment T')
    · have h1 := ((hcorr.2.2 δ hδpos).2 T' hT'sub hT'ind).1 hTv
      have h2 := hxStar_max (G.wireAssignment T') ((C.mem_toCBOP_valid_iff _).mpr hTv)
      rw [C.toCBOP_weight, C.toCBOP_weight] at h2
      linarith
    · have h1 := ((hcorr.2.2 δ hδpos).2 T' hT'sub hT'ind).2 hTv
      have h2 : -wTilde ≤ C.assignmentWeight xStar := by
        have := hcorr.2.1 xStar hxStar_val
        linarith [neg_abs_le (C.assignmentWeight xStar)]
      linarith

end Papers.arxiv_2505_00182

end
