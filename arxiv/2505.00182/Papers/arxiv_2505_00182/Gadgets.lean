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

public import Papers.arxiv_2505_00182.Compilation

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete `4 × 4` King's Graph Tile Gadgets: Infrastructure, Variables, Wires, and Turns

This module constructs the local `4 × 4` king's graph compilation framework and the variable, wire,
and turn tile gadgets of *Quantum Approaches to the Quadratic Assignment Problem*
(`arXiv:2505.00182`):

- Local `4 × 4` king's graph compilation infrastructure (`IsLocalCorrectCompilation`,
  `isCorrectCompilationWith_tileSubcircuit_of_local`, `tileSubcircuit_circuitWeight_eq_local`),
  together with the kernel-verified finite independent-set checker (`allIndepCheck`).
- Variable, wire, and turn gadgets: biased variable (`varBias`), unbiased cap (`varCap3`),
  horizontal/vertical wires (`wireH`, `wireV`), and turns (`turn12`, `turn14`, `turn23`), with
  correctness (`Definition 3.3` for all `δ > 0` and all real weights `w`) and exact linear
  delta-deficit bounds.
-/

public section

namespace Papers.arxiv_2505_00182

/-! ### Local `4 × 4` King's Graph Compilation Infrastructure -/

/-- Decidable king's graph adjacency on local `4 × 4` tile box coordinates. -/
@[expose]
def localKingAdj (u v : Fin 4 × Fin 4) : Bool :=
  decide (u ≠ v ∧ ((u.1 : ℤ) - (v.1 : ℤ)).natAbs ≤ 1 ∧ ((u.2 : ℤ) - (v.2 : ℤ)).natAbs ≤ 1)

theorem localKingAdj_eq_decide (u v : Fin 4 × Fin 4) :
    localKingAdj u v =
      decide (u ≠ v ∧ ((u.1 : ℤ) - (v.1 : ℤ)).natAbs ≤ 1 ∧
        ((u.2 : ℤ) - (v.2 : ℤ)).natAbs ≤ 1) := rfl

theorem localKingAdj_eq_true_iff (p : ℤ × ℤ) (u v : Fin 4 × Fin 4) :
    localKingAdj u v = true ↔ kingGraph.Adj (globalCoord p u) (globalCoord p v) := by
  rw [kingGraph_globalCoord_adj_same, kingGraph_adj_iff]
  simp only [localKingAdj, decide_eq_true_eq, ne_eq, Prod.mk.injEq, max_le_iff]
  constructor
  · rintro ⟨hne, hx, hy⟩
    refine ⟨fun ⟨h1, h2⟩ ↦ hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))), hx, hy⟩
  · rintro ⟨hne, hx, hy⟩
    refine ⟨fun h ↦ hne (by cases h; exact ⟨rfl, rfl⟩), hx, hy⟩

/-- Local independence of a subset of a `4 × 4` tile box. -/
def IsLocalIndep (S : Finset (Fin 4 × Fin 4)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, localKingAdj u v = false

theorem isLocalIndep_iff {S : Finset (Fin 4 × Fin 4)} :
    IsLocalIndep S ↔ ∀ u ∈ S, ∀ v ∈ S, localKingAdj u v = false := by
  rfl

theorem isLocalIndep_iff_global (p : ℤ × ℤ) (S : Finset (Fin 4 × Fin 4)) :
    IsLocalIndep S ↔ kingGraph.IsIndepSet ((S.image (globalCoord p) : Finset (ℤ × ℤ)) :
      Set (ℤ × ℤ)) := by
  constructor
  · intro h u hu v hv _ hadj
    simp only [Finset.mem_coe, Finset.mem_image] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    have htrue := (localKingAdj_eq_true_iff p u' v').mpr hadj
    have hfalse := h u' hu' v' hv'
    simp [hfalse] at htrue
  · intro h u hu v hv
    by_contra hne
    have htrue : localKingAdj u v = true := by
      cases hval : localKingAdj u v
      · exact absurd hval hne
      · rfl
    have hadj := (localKingAdj_eq_true_iff p u v).mp htrue
    exact h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv)) hadj.ne hadj

/-- The finite set of connecting vertices of a single compiled tile in local `4 × 4` coordinates. -/
def localConVerts {T : CircuitTile} (G_T : CompiledTile T) : Finset (Fin 4 × Fin 4) :=
  T.wires.attach.image fun e ↦ G_T.conVertex e.1 e.2

theorem mem_localConVerts_iff {T : CircuitTile} (G_T : CompiledTile T) {u : Fin 4 × Fin 4} :
    u ∈ localConVerts G_T ↔ ∃ (e : Edge) (he : e ∈ T.wires), G_T.conVertex e he = u := by
  simp [localConVerts]

/-- Local wire assignment induced by a subset `S ⊆ G_T.verts`. -/
def localWireAssign {T : CircuitTile} (G_T : CompiledTile T) (S : Finset (Fin 4 × Fin 4)) :
    Edge → Bool :=
  fun e ↦ if he : e ∈ T.wires then e.wireVal (decide (G_T.conVertex e he ∈ S)) else false

theorem localWireAssign_of_mem {T : CircuitTile} (G_T : CompiledTile T)
    (S : Finset (Fin 4 × Fin 4)) {e : Edge} (he : e ∈ T.wires) :
    localWireAssign G_T S e = e.wireVal (decide (G_T.conVertex e he ∈ S)) := by
  simp [localWireAssign, he]

/-- Local circuit weight of a subset `S ⊆ G_T.verts` for a single compiled tile `G_T`. -/
def localCircuitWeight {T : CircuitTile} (G_T : CompiledTile T) (δ : ℝ)
    (S : Finset (Fin 4 × Fin 4)) : ℝ :=
  (∑ u ∈ S, G_T.weight δ u) + δ * ((localConVerts G_T \ S).card : ℝ)

/-- Local `4 × 4` delta weight of a subset `S` for a tile with integer delta weights `dwt`. -/
@[expose]
def localDeltaWeight {T : CircuitTile} (dwt : Fin 4 × Fin 4 → ℕ) (G_T : CompiledTile T)
    (S : Finset (Fin 4 × Fin 4)) : ℕ :=
  (∑ u ∈ S, dwt u) + (localConVerts G_T \ S).card

theorem localDeltaWeight_eq_sum_add_card {T : CircuitTile} (dwt : Fin 4 × Fin 4 → ℕ)
    (G_T : CompiledTile T) (S : Finset (Fin 4 × Fin 4)) :
    localDeltaWeight dwt G_T S = (∑ u ∈ S, dwt u) + (localConVerts G_T \ S).card := rfl

theorem localCircuitWeight_eq_delta_add_bias {T : CircuitTile} (G_T : CompiledTile T)
    (dwt : Fin 4 × Fin 4 → ℕ) (bwt : Fin 4 × Fin 4 → ℝ) (δ : ℝ)
    (hsep : ∀ u ∈ G_T.verts, G_T.weight δ u = (dwt u : ℝ) * δ + bwt u)
    {S : Finset (Fin 4 × Fin 4)} (hS : S ⊆ G_T.verts) :
    localCircuitWeight G_T δ S =
      (localDeltaWeight dwt G_T S : ℝ) * δ + ∑ u ∈ S, bwt u := by
  unfold localCircuitWeight localDeltaWeight
  have hsum : ∑ u ∈ S, G_T.weight δ u =
      (∑ u ∈ S, (dwt u : ℝ)) * δ + ∑ u ∈ S, bwt u := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u hu ↦ hsep u (hS hu)
  rw [hsum]
  push_cast
  ring

/-- Extract the local `4 × 4` slice of a global vertex subset `S` inside tile cell `p`. -/
def localTileSlice {C : WeightedCircuit} (G : CompiledCircuit C) (p : ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) : Finset (Fin 4 × Fin 4) :=
  (G.compile p).verts.filter fun u ↦ globalCoord p u ∈ S

theorem localTileSlice_subset {C : WeightedCircuit} (G : CompiledCircuit C) (p : ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) :
    localTileSlice G p S ⊆ (G.compile p).verts :=
  Finset.filter_subset _ _

theorem mem_localTileSlice_iff {C : WeightedCircuit} (G : CompiledCircuit C) (p : ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) {u : Fin 4 × Fin 4} :
    u ∈ localTileSlice G p S ↔ u ∈ (G.compile p).verts ∧ globalCoord p u ∈ S := by
  simp [localTileSlice]

theorem image_localTileSlice_eq {C : WeightedCircuit} (G : CompiledCircuit C)
    {p : ℤ × ℤ} (hp : p ∈ C.cells) (S : Finset (ℤ × ℤ)) :
    (localTileSlice G p S).image (globalCoord p) =
      S ∩ (G.tileSubcircuit p hp).vertexSet := by
  ext v
  rw [Finset.mem_image, Finset.mem_inter, CompiledCircuit.mem_vertexSet_iff]
  simp only [mem_localTileSlice_iff, WeightedCircuit.tileSubcircuit_cells,
    CompiledCircuit.tileSubcircuit_compile, Finset.mem_singleton]
  constructor
  · rintro ⟨u, ⟨hu, hvS⟩, rfl⟩
    exact ⟨hvS, p, rfl, u, hu, rfl⟩
  · rintro ⟨hvS, q, rfl, u, hu, rfl⟩
    exact ⟨u, ⟨hu, hvS⟩, rfl⟩

theorem localTileSlice_isLocalIndep {C : WeightedCircuit} (G : CompiledCircuit C)
    {p : ℤ × ℤ} (hp : p ∈ C.cells) {S : Finset (ℤ × ℤ)}
    (hSind : kingGraph.IsIndepSet (S : Set (ℤ × ℤ))) :
    IsLocalIndep (localTileSlice G p S) := by
  rw [isLocalIndep_iff_global p, image_localTileSlice_eq G hp S]
  exact hSind.mono (Finset.coe_subset.mpr Finset.inter_subset_left)

theorem wireAssignment_eq_localWireAssign {C : WeightedCircuit} (G : CompiledCircuit C)
    {p : ℤ × ℤ} (hp : p ∈ C.cells) {e : Edge} (he : e ∈ (C.tile p).wires)
    (S : Finset (ℤ × ℤ)) :
    G.wireAssignment S ⟨(p, e), hp, he⟩ =
      localWireAssign (G.compile p) (localTileSlice G p S) e := by
  rw [CompiledCircuit.wireAssignment_apply G S p hp e he,
    localWireAssign_of_mem (G.compile p) _ he, CompiledCircuit.conCoord_eq]
  have hiff : globalCoord p ((G.compile p).conVertex e he) ∈ S ↔
      (G.compile p).conVertex e he ∈ localTileSlice G p S := by
    simp [mem_localTileSlice_iff, (G.compile p).conVertex_mem e he]
  simp [hiff]

theorem tileSubcircuit_circuitWeight_eq_local {C : WeightedCircuit} (G : CompiledCircuit C)
    {p : ℤ × ℤ} (hp : p ∈ C.cells) (δ : ℝ) (S : Finset (ℤ × ℤ)) :
    (G.tileSubcircuit p hp).circuitWeight δ (S ∩ (G.tileSubcircuit p hp).vertexSet) =
      localCircuitWeight (G.compile p) δ (localTileSlice G p S) := by
  rw [CompiledCircuit.circuitWeight_eq, ← image_localTileSlice_eq G hp S, subsetWeight_eq_sum]
  unfold localCircuitWeight
  rw [Finset.sum_image (fun a _ b _ hab ↦ globalCoord_inj_right p hab)]
  have hsum :
      ∑ u ∈ localTileSlice G p S, (G.tileSubcircuit p hp).vertexWeight δ (globalCoord p u) =
        ∑ u ∈ localTileSlice G p S, (G.compile p).weight δ u :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [CompiledCircuit.vertexWeight_globalCoord]
      rfl
  have hcon :
      (G.tileSubcircuit p hp).connectingVertices =
        (localConVerts (G.compile p)).image (globalCoord p) := by
    ext v
    rw [CompiledCircuit.mem_connectingVertices_iff]
    simp only [Finset.mem_image, mem_localConVerts_iff,
      WeightedCircuit.tileSubcircuit_cells, WeightedCircuit.tileSubcircuit_tile,
      Finset.mem_singleton]
    constructor
    · rintro ⟨q, rfl, e, he, _, rfl⟩
      exact ⟨(G.compile q).conVertex e he, ⟨e, he, rfl⟩,
        (CompiledCircuit.conCoord_eq (G.tileSubcircuit q hp) q e he).symm⟩
    · rintro ⟨u, ⟨e, he, rfl⟩, rfl⟩
      exact ⟨p, rfl, e, he, Edge.neighbor_ne p e,
        CompiledCircuit.conCoord_eq (G.tileSubcircuit p hp) p e he⟩
  have hsdiff :
      (G.tileSubcircuit p hp).connectingVertices \ (localTileSlice G p S).image (globalCoord p) =
        (localConVerts (G.compile p) \ localTileSlice G p S).image (globalCoord p) := by
    rw [hcon]
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
      exact ⟨u, ⟨hu, fun huS ↦ hnot ⟨u, huS, rfl⟩⟩, rfl⟩
    · rintro ⟨u, ⟨hu, huS⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, fun ⟨w, hwS, heq⟩ ↦ huS (globalCoord_inj_right p heq ▸ hwS)⟩
  rw [hsum, hsdiff, Finset.card_image_of_injective _ (globalCoord_inj_right p)]

/-- Cell-independent local correctness predicate for a compiled `4 × 4` tile `G_T`. -/
def IsLocalCorrectCompilation {T : CircuitTile} (G_T : CompiledTile T)
    (k : ℤ) (wTilde : ℝ) : Prop :=
  0 ≤ wTilde ∧
  (∀ a : Edge → Bool, T.valid a → |T.weight a| ≤ wTilde) ∧
  ∀ δ : ℝ, 0 < δ →
    (∀ a : Edge → Bool, T.valid a →
      ∃ S : Finset (Fin 4 × Fin 4), S ⊆ G_T.verts ∧ IsLocalIndep S ∧
        (∀ e ∈ T.wires, localWireAssign G_T S e = a e) ∧
        localCircuitWeight G_T δ S = (k : ℝ) * δ + T.weight a) ∧
    (∀ S : Finset (Fin 4 × Fin 4), S ⊆ G_T.verts → IsLocalIndep S →
      (T.valid (localWireAssign G_T S) →
        localCircuitWeight G_T δ S ≤ (k : ℝ) * δ + T.weight (localWireAssign G_T S)) ∧
      (¬ T.valid (localWireAssign G_T S) →
        localCircuitWeight G_T δ S ≤ ((k : ℝ) - 1) * δ + wTilde))

theorem isLocalCorrectCompilation_iff {T : CircuitTile} {G_T : CompiledTile T}
    {k : ℤ} {wTilde : ℝ} :
    IsLocalCorrectCompilation G_T k wTilde ↔
      0 ≤ wTilde ∧
      (∀ a : Edge → Bool, T.valid a → |T.weight a| ≤ wTilde) ∧
      ∀ δ : ℝ, 0 < δ →
        (∀ a : Edge → Bool, T.valid a →
          ∃ S : Finset (Fin 4 × Fin 4), S ⊆ G_T.verts ∧ IsLocalIndep S ∧
            (∀ e ∈ T.wires, localWireAssign G_T S e = a e) ∧
            localCircuitWeight G_T δ S = (k : ℝ) * δ + T.weight a) ∧
        (∀ S : Finset (Fin 4 × Fin 4), S ⊆ G_T.verts → IsLocalIndep S →
          (T.valid (localWireAssign G_T S) →
            localCircuitWeight G_T δ S ≤ (k : ℝ) * δ + T.weight (localWireAssign G_T S)) ∧
          (¬ T.valid (localWireAssign G_T S) →
            localCircuitWeight G_T δ S ≤ ((k : ℝ) - 1) * δ + wTilde)) := by
  rfl

/-- Bridge from cell-independent `IsLocalCorrectCompilation` to global
`IsCorrectCompilationWith (G.tileSubcircuit p hp) k wTilde`. -/
theorem isCorrectCompilationWith_tileSubcircuit_of_local {C : WeightedCircuit}
    (G : CompiledCircuit C) {p : ℤ × ℤ} (hp : p ∈ C.cells) {k : ℤ} {wTilde : ℝ}
    (hloc : IsLocalCorrectCompilation (G.compile p) k wTilde) :
    IsCorrectCompilationWith (G.tileSubcircuit p hp) k wTilde := by
  let C_p := C.tileSubcircuit p hp
  let G_p := G.tileSubcircuit p hp
  have hp_in : p ∈ C_p.cells := Finset.mem_singleton_self p
  have hwt_single :
      ∀ x : WireId C_p → Bool,
        C_p.assignmentWeight x = (C.tile p).weight (C_p.tileEval x p hp_in) := by
    intro x
    rw [WeightedCircuit.assignmentWeight_eq_sum]
    have hattach : C_p.cells.attach = {⟨p, hp_in⟩} := by
      ext ⟨q, hq⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp hq
    rw [hattach, Finset.sum_singleton]
    rfl
  have hval_single :
      ∀ x : WireId C_p → Bool,
        C_p.IsValidAssignment x ↔ (C.tile p).valid (C_p.tileEval x p hp_in) := by
    intro x
    rw [WeightedCircuit.isValidAssignment_iff]
    constructor
    · intro hx; exact hx.1 p hp_in
    · intro hv
      refine ⟨fun q hq ↦ ?_, fun q hq e _ hnb ↦ ?_⟩
      · rcases Finset.mem_singleton.mp hq with rfl; exact hv
      · rcases Finset.mem_singleton.mp hq with rfl
        exact absurd (Finset.mem_singleton.mp hnb) (Edge.neighbor_ne q e)
  rw [isCorrectCompilationWith_iff]
  refine ⟨hloc.1, fun x hx ↦ ?_, fun δ hδ ↦ ⟨?_, ?_⟩⟩
  · rw [hwt_single x]
    exact hloc.2.1 _ ((hval_single x).mp hx)
  · intro x hx
    obtain ⟨S_loc, hSsub, hSind, hSassign, hSwt⟩ :=
      (hloc.2.2 δ hδ).1 (C_p.tileEval x p hp_in) ((hval_single x).mp hx)
    let S := S_loc.image (globalCoord p)
    have hS_subG : S ⊆ G_p.vertexSet := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      exact G_p.globalCoord_mem_vertexSet_iff.mpr ⟨hp_in, hSsub hu⟩
    have hS_indG : kingGraph.IsIndepSet (S : Set (ℤ × ℤ)) :=
      (isLocalIndep_iff_global p S_loc).mp hSind
    have hslice : localTileSlice G p S = S_loc := by
      ext u
      simp only [mem_localTileSlice_iff, S, Finset.mem_image]
      constructor
      · rintro ⟨_, w, hw, heq⟩
        exact globalCoord_inj_right p heq ▸ hw
      · intro hu
        exact ⟨hSsub hu, u, hu, rfl⟩
    have hSx : G_p.wireAssignment S = x := by
      ext ⟨⟨q, e⟩, hq, he⟩
      rcases Finset.mem_singleton.mp hq with rfl
      have h1 : G_p.wireAssignment S ⟨(q, e), hq, he⟩ = G.wireAssignment S ⟨(q, e), hp, he⟩ := by
        rw [CompiledCircuit.wireAssignment_apply G_p S q hq e he,
          CompiledCircuit.wireAssignment_apply G S q hp e he,
          CompiledCircuit.conCoord_eq G_p q e he, CompiledCircuit.conCoord_eq G q e he]
        rfl
      rw [h1, wireAssignment_eq_localWireAssign G hp he S, hslice, hSassign e he,
        WeightedCircuit.tileEval_of_mem C_p x hp_in he]
    have hSw : G_p.circuitWeight δ S = (k : ℝ) * δ + C_p.assignmentWeight x := by
      have hinter : S ∩ G_p.vertexSet = S := Finset.inter_eq_left.mpr hS_subG
      rw [← hinter, tileSubcircuit_circuitWeight_eq_local G hp δ S, hslice, hSwt, hwt_single x]
    exact ⟨S, hS_subG, hS_indG, hSx, hSw⟩
  · intro S hSsub hSind
    let S_loc := localTileSlice G p S
    have hS_loc_sub : S_loc ⊆ (G.compile p).verts := localTileSlice_subset G p S
    have hS_loc_ind : IsLocalIndep S_loc := localTileSlice_isLocalIndep G hp hSind
    have hassign_eq : ∀ e ∈ (C.tile p).wires,
        C_p.tileEval (G_p.wireAssignment S) p hp_in e = localWireAssign (G.compile p) S_loc e := by
      intro e he
      rw [WeightedCircuit.tileEval_of_mem C_p _ hp_in he]
      have h1 : G_p.wireAssignment S ⟨(p, e), hp_in, he⟩ =
          G.wireAssignment S ⟨(p, e), hp, he⟩ := by
        rw [CompiledCircuit.wireAssignment_apply G_p S p hp_in e he,
          CompiledCircuit.wireAssignment_apply G S p hp e he,
          CompiledCircuit.conCoord_eq G_p p e he, CompiledCircuit.conCoord_eq G p e he]
        rfl
      rw [h1, wireAssignment_eq_localWireAssign G hp he S]
    have hval_iff : C_p.IsValidAssignment (G_p.wireAssignment S) ↔
        (C.tile p).valid (localWireAssign (G.compile p) S_loc) := by
      rw [hval_single]
      exact (C.tile p).valid_congr _ _ hassign_eq
    have hwt_eq : C_p.assignmentWeight (G_p.wireAssignment S) =
        (C.tile p).weight (localWireAssign (G.compile p) S_loc) := by
      rw [hwt_single]
      exact (C.tile p).weight_congr _ _ hassign_eq
    have hcw_eq : G_p.circuitWeight δ S = localCircuitWeight (G.compile p) δ S_loc := by
      have hinter : S ∩ G_p.vertexSet = S := Finset.inter_eq_left.mpr hSsub
      rw [← hinter, tileSubcircuit_circuitWeight_eq_local G hp δ S]
    have hbound := (hloc.2.2 δ hδ).2 S_loc hS_loc_sub hS_loc_ind
    rw [hval_iff, hwt_eq, hcw_eq]
    exact hbound

/-! ### Kernel-Verified Finite Independent-Set Checker -/

/-- Recursive checker verifying a boolean predicate `P` on every independent sublist of `l`
extending `acc` in the `4 × 4` king's graph. -/
@[expose]
def allIndepCheck (P : List (Fin 4 × Fin 4) → Bool) :
    List (Fin 4 × Fin 4) → List (Fin 4 × Fin 4) → Bool
  | [], acc => P acc
  | v :: vs, acc =>
      allIndepCheck P vs acc &&
      (if acc.all (fun u ↦ !localKingAdj u v) then allIndepCheck P vs (v :: acc) else true)

private theorem exists_nodup_of_allIndepCheck
    (P : List (Fin 4 × Fin 4) → Bool) (l acc : List (Fin 4 × Fin 4))
    (hcheck : allIndepCheck P l acc = true) (hlnodup : l.Nodup) (haccnodup : acc.Nodup)
    (hdisj : ∀ x ∈ acc, x ∉ l) {S : Finset (Fin 4 × Fin 4)} (hSind : IsLocalIndep S)
    (haccS : ∀ x ∈ acc, x ∈ S) (hSsub : ∀ x ∈ S, x ∈ acc ∨ x ∈ l) :
    ∃ res : List (Fin 4 × Fin 4), res.Nodup ∧ res.toFinset = S ∧ P res = true := by
  induction l generalizing acc with
  | nil =>
    refine ⟨acc, haccnodup, ?_, hcheck⟩
    ext x
    simp only [List.mem_toFinset]
    exact ⟨haccS x, fun hx ↦ (hSsub x hx).resolve_right List.not_mem_nil⟩
  | cons v vs ih =>
    simp only [allIndepCheck, Bool.and_eq_true] at hcheck
    obtain ⟨hno, hyes⟩ := hcheck
    rw [List.nodup_cons] at hlnodup
    obtain ⟨hv_not_vs, hvs_nodup⟩ := hlnodup
    by_cases hvS : v ∈ S
    · have hall : acc.all (fun u ↦ !localKingAdj u v) = true := by
        rw [List.all_eq_true]
        intro u hu
        simp [hSind u (haccS u hu) v hvS]
      simp only [hall, ↓reduceIte] at hyes
      have hv_not_acc : v ∉ acc := fun h ↦ hdisj v h (List.mem_cons_self ..)
      refine ih (v :: acc) hyes hvs_nodup (List.nodup_cons.mpr ⟨hv_not_acc, haccnodup⟩) ?_ ?_ ?_
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hv_not_vs
        · exact fun h ↦ hdisj x hx' (List.mem_cons_of_mem v h)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hvS
        · exact haccS x hx'
      · intro x hx
        rcases hSsub x hx with hxacc | hxcons
        · exact Or.inl (List.mem_cons_of_mem v hxacc)
        · rcases List.mem_cons.mp hxcons with rfl | hxvs
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr hxvs
    · refine ih acc hno hvs_nodup haccnodup ?_ haccS ?_
      · intro x hx h
        exact hdisj x hx (List.mem_cons_of_mem v h)
      · intro x hx
        rcases hSsub x hx with hxacc | hxcons
        · exact Or.inl hxacc
        · rcases List.mem_cons.mp hxcons with rfl | hxvs
          · exact absurd hx hvS
          · exact Or.inr hxvs

theorem exists_nodup_of_allIndepCheck_nil
    (P : List (Fin 4 × Fin 4) → Bool) (l : List (Fin 4 × Fin 4))
    (hcheck : allIndepCheck P l [] = true) (hlnodup : l.Nodup)
    {S : Finset (Fin 4 × Fin 4)} (hSsub : S ⊆ l.toFinset) (hSind : IsLocalIndep S) :
    ∃ res : List (Fin 4 × Fin 4), res.Nodup ∧ res.toFinset = S ∧ P res = true :=
  exists_nodup_of_allIndepCheck P l [] hcheck hlnodup List.nodup_nil (by simp) hSind (by simp)
    (fun x hx ↦ Or.inr (List.mem_toFinset.mp (hSsub hx)))

/-- List-level `ℕ` delta weight matching `localDeltaWeight` on nodup lists. -/
@[expose]
def listDeltaWeight (dwt : Fin 4 × Fin 4 → ℕ) (conList l : List (Fin 4 × Fin 4)) : ℕ :=
  (l.map dwt).sum + (conList.filter fun u ↦ !l.contains u).length

theorem listDeltaWeight_eq_localDeltaWeight {T : CircuitTile} (G_T : CompiledTile T)
    (dwt : Fin 4 × Fin 4 → ℕ) (conList res : List (Fin 4 × Fin 4))
    (hcon_nodup : conList.Nodup) (hcon_eq : conList.toFinset = localConVerts G_T)
    (hres_nodup : res.Nodup) {S : Finset (Fin 4 × Fin 4)} (hres_eq : res.toFinset = S) :
    listDeltaWeight dwt conList res = localDeltaWeight dwt G_T S := by
  unfold listDeltaWeight localDeltaWeight
  congr 1
  · rw [← hres_eq, List.sum_toFinset dwt hres_nodup]
  · have hfilt_nodup : (conList.filter fun u ↦ !res.contains u).Nodup := hcon_nodup.filter _
    rw [← List.toFinset_card_of_nodup hfilt_nodup]
    congr 1
    ext u
    simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', Finset.mem_sdiff,
      ← hcon_eq, ← hres_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun hu ↦ by simp [hu] at h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by simp [h2]⟩

theorem list_contains_eq_decide_mem {res : List (Fin 4 × Fin 4)}
    {S : Finset (Fin 4 × Fin 4)} (hres_eq : res.toFinset = S) (u : Fin 4 × Fin 4) :
    res.contains u = decide (u ∈ S) := by
  rw [← hres_eq]
  by_cases h : u ∈ res
  · simp [h]
  · simp [h]

/-- Construct an explicit local independent set from a verified list of coordinates. -/
theorem isLocalIndep_of_list_check (l : List (Fin 4 × Fin 4))
    (h : l.all (fun u ↦ l.all (fun v ↦ !localKingAdj u v)) = true) :
    IsLocalIndep l.toFinset := by
  intro u hu v hv
  rw [List.mem_toFinset] at hu hv
  have h1 := List.all_eq_true.mp h u hu
  have h2 := List.all_eq_true.mp h1 v hv
  simpa using h2

theorem isLocalIndep_of_list_eq {S : Finset (Fin 4 × Fin 4)} (l : List (Fin 4 × Fin 4))
    (heq : l.toFinset = S)
    (h : l.all (fun u ↦ l.all (fun v ↦ !localKingAdj u v)) = true) :
    IsLocalIndep S :=
  heq ▸ isLocalIndep_of_list_check l h

/-! ### The 11 Concrete Circuit Tiles and `4 × 4` King's Graph Gadgets -/

/-- Helper predicate on `Fin 4 × Fin 4` shorthand. -/
abbrev pt (x y : Fin 4) : Fin 4 × Fin 4 := (x, y)

/-! #### 1. Biased Variable Tile on Edge `bottom` (`4`) -/

/-- Single-wire variable tile on edge `bottom` (`4`) with bias `w` on `x_4 = 1`. -/
@[expose, simps]
def varBiasTile (w : ℝ) : CircuitTile where
  wires := {.bottom}
  validSet := Set.univ
  valid_congr _ _ _ := Iff.rfl
  weight a := if a .bottom then w else 0
  weight_congr a b hab := by rw [hab .bottom (by simp)]

/-- Compiled `4 × 4` king's graph gadget for `varBiasTile w` (`k = 2`, `wTilde = |w|`). -/
@[expose]
def varBiasCompiled (w : ℝ) : CompiledTile (varBiasTile w) where
  verts := {pt 2 0, pt 2 1}
  conVertex e _ := pt 2 0
  conVertex_mem e _ := by simp
  conVertex_onEdge e he := by
    have : e = .bottom := by simpa [varBiasTile] using he
    subst this; rw [onEdge_bottom_iff]; decide
  verts_valid u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Or.inr ⟨.bottom, by simp [varBiasTile], rfl⟩
    · exact Or.inl (by rw [isInterior_iff]; decide)
  weight δ u :=
    if u = pt 2 0 then 2 * δ + w else if u = pt 2 1 then δ else 0

/-- Integer `δ`-weight coefficient per vertex in `varBiasCompiled`. -/
@[expose]
def varBiasDwt (u : Fin 4 × Fin 4) : ℕ :=
  if u = pt 2 0 then 2 else if u = pt 2 1 then 1 else 0

private def varBiasBwt (w : ℝ) (u : Fin 4 × Fin 4) : ℝ :=
  if u = pt 2 0 then w else 0

theorem varBias_localWeight_decomp (w δ : ℝ) {S : Finset (Fin 4 × Fin 4)}
    (hS : S ⊆ (varBiasCompiled w).verts) (hSind : IsLocalIndep S) :
    localDeltaWeight varBiasDwt (varBiasCompiled w) S ≤ 2 ∧
    localCircuitWeight (varBiasCompiled w) δ S =
      (localDeltaWeight varBiasDwt (varBiasCompiled w) S : ℝ) * δ +
      (if localWireAssign (varBiasCompiled w) S .bottom then w else 0) := by
  have hsep : ∀ u ∈ (varBiasCompiled w).verts,
      (varBiasCompiled w).weight δ u = (varBiasDwt u : ℝ) * δ + varBiasBwt w u := by
    intro u hu
    simp only [varBiasCompiled, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [varBiasCompiled, varBiasDwt, varBiasBwt]
  have hcw := localCircuitWeight_eq_delta_add_bias (varBiasCompiled w) varBiasDwt (varBiasBwt w)
    δ hsep hS
  have hbias : ∑ u ∈ S, varBiasBwt w u =
      if localWireAssign (varBiasCompiled w) S .bottom then w else 0 := by
    rw [localWireAssign_of_mem (varBiasCompiled w) S (by simp [varBiasTile])]
    simp only [varBiasCompiled]
    by_cases h0 : pt 2 0 ∈ S
    · have h1 : pt 2 1 ∉ S := fun h1 ↦ by
        have := hSind (pt 2 0) h0 (pt 2 1) h1
        simp [localKingAdj] at this
      have hSeq : S = {pt 2 0} := by
        ext u
        constructor
        · intro hu
          have := hS hu
          simp only [varBiasCompiled, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · simp
          · exact absurd hu h1
        · intro hu; simpa [Finset.mem_singleton.mp hu] using h0
      rw [hSeq]; simp [varBiasBwt]
    · by_cases h1 : pt 2 1 ∈ S
      · have hSeq : S = {pt 2 1} := by
          ext u
          constructor
          · intro hu
            have := hS hu
            simp only [varBiasCompiled, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact absurd hu h0
            · simp
          · intro hu; simpa [Finset.mem_singleton.mp hu] using h1
        rw [hSeq]; simp [varBiasBwt]
      · have hSeq : S = ∅ := by
          ext u
          simp only [Finset.notMem_empty, iff_false]
          intro hu
          have := hS hu
          simp only [varBiasCompiled, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact h0 hu
          · exact h1 hu
        rw [hSeq]; simp
  have hcon : ([pt 2 0] : List (Fin 4 × Fin 4)).toFinset = localConVerts (varBiasCompiled w) := by
    ext u; rw [mem_localConVerts_iff]; simp only [List.mem_toFinset, List.mem_singleton,
      Finset.mem_singleton, varBiasTile, varBiasCompiled, exists_prop,
        exists_eq_left]; exact eq_comm
  have hcheck : allIndepCheck (fun l ↦ decide (listDeltaWeight varBiasDwt [pt 2 0] l ≤ 2))
      [pt 2 0, pt 2 1] [] = true := by decide
  obtain ⟨res, hnodup, hres, hok⟩ := exists_nodup_of_allIndepCheck_nil _ [pt 2 0, pt 2 1]
    hcheck (by decide) (by simpa [varBiasCompiled] using hS) hSind
  rw [decide_eq_true_eq, listDeltaWeight_eq_localDeltaWeight (varBiasCompiled w) varBiasDwt
    [pt 2 0] res (by decide) hcon hnodup hres] at hok
  exact ⟨hok, by rw [hcw, hbias]⟩

theorem varBias_localCorrect (w : ℝ) :
    IsLocalCorrectCompilation (varBiasCompiled w) 2 |w| := by
  refine ⟨abs_nonneg w, fun a _ ↦ ?_, fun δ hδ ↦ ⟨fun a _ ↦ ?_, fun S hS hSind ↦ ?_⟩⟩
  · dsimp only [varBiasTile]; split_ifs <;> simp
  · cases ha : a .bottom
    · refine ⟨{pt 2 1}, by dsimp only [varBiasCompiled]; decide,
        isLocalIndep_of_list_eq [pt 2 1] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · have : e = .bottom := by simpa [varBiasTile] using he
        subst this
        rw [localWireAssign_of_mem _ _ he]
        simp [varBiasCompiled, ha]
      · have hdecomp := (varBias_localWeight_decomp w δ (S :=
        {pt 2 1}) (by dsimp only [varBiasCompiled]; decide)
          (isLocalIndep_of_list_eq [pt 2 1] (by simp) (by decide))).2
        have hcon : localConVerts (varBiasCompiled w) = {pt 2 0} := by
          ext u; rw [mem_localConVerts_iff]; simp only [Finset.mem_singleton, varBiasTile,
            varBiasCompiled, exists_prop, exists_eq_left]; exact eq_comm
        have hdw : localDeltaWeight varBiasDwt (varBiasCompiled w) {pt 2 1} = 2 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdecomp, hdw, localWireAssign_of_mem _ _ (by simp [varBiasTile])]
        simp [varBiasCompiled, varBiasTile, ha]
    · refine ⟨{pt 2 0}, by dsimp only [varBiasCompiled]; decide,
        isLocalIndep_of_list_eq [pt 2 0] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · have : e = .bottom := by simpa [varBiasTile] using he
        subst this
        rw [localWireAssign_of_mem _ _ he]
        simp [varBiasCompiled, ha]
      · have hdecomp := (varBias_localWeight_decomp w δ (S :=
        {pt 2 0}) (by dsimp only [varBiasCompiled]; decide)
          (isLocalIndep_of_list_eq [pt 2 0] (by simp) (by decide))).2
        have hcon : localConVerts (varBiasCompiled w) = {pt 2 0} := by
          ext u; rw [mem_localConVerts_iff]; simp only [Finset.mem_singleton, varBiasTile,
            varBiasCompiled, exists_prop, exists_eq_left]; exact eq_comm
        have hdw : localDeltaWeight varBiasDwt (varBiasCompiled w) {pt 2 0} = 2 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdecomp, hdw,
            localWireAssign_of_mem _ _ (by simp [varBiasTile])]
        simp [varBiasCompiled, varBiasTile, ha]
  · obtain ⟨hd, hcw⟩ := varBias_localWeight_decomp w δ hS hSind
    refine ⟨fun _ ↦ ?_, fun hnot ↦ absurd trivial hnot⟩
    rw [hcw]
    have hdR : (localDeltaWeight varBiasDwt (varBiasCompiled w) S : ℝ) ≤ 2 := by exact_mod_cast hd
    dsimp only [varBiasTile]
    have hmul := mul_le_mul_of_nonneg_right hdR hδ.le
    push_cast
    exact add_le_add hmul (le_refl _)

theorem varBias_diff_bound (w : ℝ) (b : Bool) (x4 : Bool) :
    (if x4 then w else 0) - (if b then w else 0) ≤ (if b ≠ x4 then (1 : ℝ) else 0) * |w| := by
  cases b <;> cases x4 <;> simp [le_abs_self, neg_le_abs]

/-! #### 2. Unbiased Variable Cap Tile on Edge `left` (`3`) -/

/-- Single-wire unbiased cap tile on edge `left` (`3`). -/
@[expose, simps]
def varCap3Tile : CircuitTile where
  wires := {.left}
  validSet := Set.univ
  valid_congr _ _ _ := Iff.rfl
  weight _ := 0
  weight_congr _ _ _ := rfl

/-- Compiled `4 × 4` king's graph gadget for `varCap3Tile` (`k = 2`, `wTilde = 0`). -/
@[expose]
def varCap3Compiled : CompiledTile varCap3Tile where
  verts := {pt 0 1, pt 1 1}
  conVertex _ _ := pt 0 1
  conVertex_mem _ _ := by simp
  conVertex_onEdge e he := by
    have : e = .left := by simpa [varCap3Tile] using he
    subst this; rw [onEdge_left_iff]; decide
  verts_valid u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Or.inr ⟨.left, by simp [varCap3Tile], rfl⟩
    · exact Or.inl (by rw [isInterior_iff]; decide)
  weight δ u := if u = pt 0 1 then 2 * δ else if u = pt 1 1 then δ else 0

/-- Integer `δ`-weight coefficient per vertex in `varCap3Compiled`. -/
@[expose]
def varCap3Dwt (u : Fin 4 × Fin 4) : ℕ :=
  if u = pt 0 1 then 2 else if u = pt 1 1 then 1 else 0

theorem varCap3_localWeight_decomp (δ : ℝ) {S : Finset (Fin 4 × Fin 4)}
    (hS : S ⊆ varCap3Compiled.verts) (hSind : IsLocalIndep S) :
    localDeltaWeight varCap3Dwt varCap3Compiled S ≤ 2 ∧
    localCircuitWeight varCap3Compiled δ S =
      (localDeltaWeight varCap3Dwt varCap3Compiled S : ℝ) * δ := by
  have hsep : ∀ u ∈ varCap3Compiled.verts,
      varCap3Compiled.weight δ u = (varCap3Dwt u : ℝ) * δ + 0 := by
    intro u hu
    simp only [varCap3Compiled, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [varCap3Compiled, varCap3Dwt]
  have hcw := localCircuitWeight_eq_delta_add_bias varCap3Compiled varCap3Dwt (fun _ ↦ 0) δ hsep hS
  have hcon : ([pt 0 1] : List (Fin 4 × Fin 4)).toFinset = localConVerts varCap3Compiled := by
    ext u; rw [mem_localConVerts_iff]; simp only [List.mem_toFinset, List.mem_singleton,
      Finset.mem_singleton, varCap3Tile, varCap3Compiled, exists_prop,
        exists_eq_left]; exact eq_comm
  have hcheck : allIndepCheck (fun l ↦ decide (listDeltaWeight varCap3Dwt [pt 0 1] l ≤ 2))
      [pt 0 1, pt 1 1] [] = true := by decide
  obtain ⟨res, hnodup, hres, hok⟩ := exists_nodup_of_allIndepCheck_nil _ [pt 0 1, pt 1 1]
    hcheck (by decide) (by simpa [varCap3Compiled] using hS) hSind
  rw [decide_eq_true_eq, listDeltaWeight_eq_localDeltaWeight varCap3Compiled varCap3Dwt
    [pt 0 1] res (by decide) hcon hnodup hres] at hok
  exact ⟨hok, by simpa using hcw⟩

theorem varCap3_localCorrect : IsLocalCorrectCompilation varCap3Compiled 2 0 := by
  refine ⟨le_refl 0, fun _ _ ↦ by simp [varCap3Tile], fun δ hδ ↦ ⟨fun a _ ↦ ?_,
    fun S hS hSind ↦ ?_⟩⟩
  · have hcon : localConVerts varCap3Compiled = {pt 0 1} := by
      ext u; rw [mem_localConVerts_iff]; simp only [Finset.mem_singleton, varCap3Tile,
        varCap3Compiled, exists_prop, exists_eq_left]; exact eq_comm
    cases ha : a .left
    · refine ⟨{pt 0 1}, by decide,
        isLocalIndep_of_list_eq [pt 0 1] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · have : e = .left := by simpa [varCap3Tile] using he
        subst this; rw [localWireAssign_of_mem _ _ he]; simp [varCap3Compiled, ha]
      · rw [(varCap3_localWeight_decomp δ (by decide)
          (isLocalIndep_of_list_eq [pt 0 1] (by simp) (by decide))).2]
        have hdw : localDeltaWeight varCap3Dwt varCap3Compiled {pt 0 1} = 2 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdw]; simp [varCap3Tile]
    · refine ⟨{pt 1 1}, by decide,
        isLocalIndep_of_list_eq [pt 1 1] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · have : e = .left := by simpa [varCap3Tile] using he
        subst this; rw [localWireAssign_of_mem _ _ he]; simp [varCap3Compiled, ha]
      · rw [(varCap3_localWeight_decomp δ (by decide)
          (isLocalIndep_of_list_eq [pt 1 1] (by simp) (by decide))).2]
        have hdw : localDeltaWeight varCap3Dwt varCap3Compiled {pt 1 1} = 2 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdw]; simp [varCap3Tile]
  · obtain ⟨hd, hcw⟩ := varCap3_localWeight_decomp δ hS hSind
    refine ⟨fun _ ↦ ?_, fun hnot ↦ absurd trivial hnot⟩
    have hdR : (localDeltaWeight varCap3Dwt varCap3Compiled S : ℝ) ≤ 2 := by exact_mod_cast hd
    rw [hcw]; simp only [varCap3Tile, Int.cast_ofNat,
      add_zero]; exact mul_le_mul_of_nonneg_right hdR hδ.le

/-! #### 3–7. Unbiased Wires and Turns (`wireH`, `wireV`, `turn12`, `turn14`, `turn23`) -/

/-- Helper constructing an unbiased 2-edge wire/turn tile enforcing `a e₁ = a e₂`. -/
@[expose, simps]
def twoEdgeTile (e₁ e₂ : Edge) : CircuitTile where
  wires := {e₁, e₂}
  validSet := {a | a e₁ = a e₂}
  valid_congr a b hab := by
    change a e₁ = a e₂ ↔ b e₁ = b e₂
    rw [hab e₁ (by simp), hab e₂ (by simp)]
  weight _ := 0
  weight_congr _ _ _ := rfl

/-- Horizontal wire tile (`right = left`). -/
@[expose]
def wireHTile : CircuitTile := twoEdgeTile .right .left

@[simp] theorem wireHTile_wires : wireHTile.wires = {.right, .left} := rfl
@[simp] theorem wireHTile_validSet : wireHTile.validSet = {a | a .right = a .left} := rfl
@[simp] theorem wireHTile_weight (a : Edge → Bool) : wireHTile.weight a = 0 := rfl

/-- Vertical wire tile (`top = bottom`). -/
@[expose]
def wireVTile : CircuitTile := twoEdgeTile .top .bottom

@[simp] theorem wireVTile_wires : wireVTile.wires = {.top, .bottom} := rfl
@[simp] theorem wireVTile_validSet : wireVTile.validSet = {a | a .top = a .bottom} := rfl
@[simp] theorem wireVTile_weight (a : Edge → Bool) : wireVTile.weight a = 0 := rfl

/-- Turn tile connecting `right` and `top`. -/
@[expose]
def turn12Tile : CircuitTile := twoEdgeTile .right .top

@[simp] theorem turn12Tile_wires : turn12Tile.wires = {.right, .top} := rfl
@[simp] theorem turn12Tile_validSet : turn12Tile.validSet = {a | a .right = a .top} := rfl
@[simp] theorem turn12Tile_weight (a : Edge → Bool) : turn12Tile.weight a = 0 := rfl

/-- Turn tile connecting `right` and `bottom`. -/
@[expose]
def turn14Tile : CircuitTile := twoEdgeTile .right .bottom

@[simp] theorem turn14Tile_wires : turn14Tile.wires = {.right, .bottom} := rfl
@[simp] theorem turn14Tile_validSet : turn14Tile.validSet = {a | a .right = a .bottom} := rfl
@[simp] theorem turn14Tile_weight (a : Edge → Bool) : turn14Tile.weight a = 0 := rfl

/-- Turn tile connecting `top` and `left`. -/
@[expose]
def turn23Tile : CircuitTile := twoEdgeTile .top .left

@[simp] theorem turn23Tile_wires : turn23Tile.wires = {.top, .left} := rfl
@[simp] theorem turn23Tile_validSet : turn23Tile.validSet = {a | a .top = a .left} := rfl
@[simp] theorem turn23Tile_weight (a : Edge → Bool) : turn23Tile.weight a = 0 := rfl

/-- Uniform `2δ` weight function used by all unbiased wires, turns, OR, and AND gadgets. -/
@[expose]
def uniformTwoDwt (_ : Fin 4 × Fin 4) : ℕ := 2

@[simp] theorem uniformTwoDwt_apply (u : Fin 4 × Fin 4) : uniformTwoDwt u = 2 := rfl

/-- Compiled `4 × 4` king's graph gadget for `wireHTile` (`k = 5`, `wTilde = 0`). -/
@[expose, simps]
def wireHCompiled : CompiledTile wireHTile where
  verts := {pt 3 1, pt 0 1, pt 1 1, pt 2 1}
  conVertex e _ := if e = .right then pt 3 1 else pt 0 1
  conVertex_mem e _ := by split_ifs <;> simp
  conVertex_onEdge e he := by
    simp only [wireHTile_wires, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · rw [ite_eq_left rfl, onEdge_right_iff]; decide
    · rw [ite_eq_right (by decide), onEdge_left_iff]; decide
  verts_valid u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨.right, by simp, by simp⟩
    · exact Or.inr ⟨.left, by simp, by simp⟩
    · exact Or.inl (by rw [isInterior_iff]; decide)
    · exact Or.inl (by rw [isInterior_iff]; decide)
  weight δ _ := 2 * δ

theorem wireH_deficit (δ : ℝ) {S : Finset (Fin 4 × Fin 4)}
    (hS : S ⊆ wireHCompiled.verts) (hSind : IsLocalIndep S) :
    let d := localDeltaWeight uniformTwoDwt wireHCompiled S
    let x := localWireAssign wireHCompiled S
    d ≤ 5 ∧
    (if x .right ≠ x .left then 1 else 0) ≤ 5 - d ∧
    localCircuitWeight wireHCompiled δ S = (d : ℝ) * δ := by
  have hcw := localCircuitWeight_eq_delta_add_bias wireHCompiled uniformTwoDwt (fun _ ↦ 0) δ
    (fun _ _ ↦ by simp [wireHCompiled, uniformTwoDwt]) hS
  have hcon : ([pt 3 1, pt 0 1] : List (Fin 4 × Fin 4)).toFinset = localConVerts wireHCompiled := by
    ext u
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_localConVerts_iff, wireHTile, twoEdgeTile, wireHCompiled]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨.right, by simp, by simp⟩
      · exact ⟨.left, by simp, by simp⟩
    · rintro ⟨e, he, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp
  have hcheck :
      allIndepCheck (fun l ↦
        let d := listDeltaWeight uniformTwoDwt [pt 3 1, pt 0 1] l
        let x1 := Edge.right.wireVal (l.contains (pt 3 1))
        let x3 := Edge.left.wireVal (l.contains (pt 0 1))
        decide (d ≤ 5 ∧ (if x1 ≠ x3 then 1 else 0) ≤ 5 - d))
      [pt 3 1, pt 0 1, pt 1 1, pt 2 1] [] = true := by decide
  obtain ⟨res, hnodup, hres, hok⟩ := exists_nodup_of_allIndepCheck_nil _
    [pt 3 1, pt 0 1, pt 1 1, pt 2 1] hcheck (by decide)
    (by simpa [wireHCompiled] using hS) hSind
  simp only [decide_eq_true_eq] at hok
  rw [listDeltaWeight_eq_localDeltaWeight wireHCompiled uniformTwoDwt [pt 3 1, pt 0 1] res
    (by decide) hcon hnodup hres,
    list_contains_eq_decide_mem hres, list_contains_eq_decide_mem hres] at hok
  have hx1 : localWireAssign wireHCompiled S .right = Edge.right.wireVal (decide (pt 3 1 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [wireHTile, twoEdgeTile])]; simp [wireHCompiled]
  have hx3 : localWireAssign wireHCompiled S .left = Edge.left.wireVal (decide (pt 0 1 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [wireHTile, twoEdgeTile])]; simp [wireHCompiled]
  exact ⟨hok.1, by simpa [hx1, hx3] using hok.2, by simpa using hcw⟩

theorem wireH_localCorrect : IsLocalCorrectCompilation wireHCompiled 5 0 := by
  refine ⟨le_refl 0, fun _ _ ↦ by simp [wireHTile, twoEdgeTile],
    fun δ hδ ↦ ⟨fun a ha ↦ ?_, fun S hS hSind ↦ ?_⟩⟩
  · have hcon : localConVerts wireHCompiled = {pt 3 1, pt 0 1} := by
      ext u; simp only [mem_localConVerts_iff, wireHTile, twoEdgeTile, wireHCompiled,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨e, he, rfl⟩; rcases he with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨.right, by simp, by simp⟩
        · exact ⟨.left, by simp, by simp⟩
    have ha' : a .right = a .left := ha
    cases hv : a .right
    · have hl : a .left = false := ha'.symm.trans hv
      refine ⟨{pt 0 1, pt 2 1}, by decide,
        isLocalIndep_of_list_eq [pt 0 1, pt 2 1] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · simp only [wireHTile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          rw [localWireAssign_of_mem _ _ (by simp [wireHTile, twoEdgeTile])] <;>
          simp [wireHCompiled, hv, hl]
      · rw [(wireH_deficit δ (by decide)
          (isLocalIndep_of_list_eq [pt 0 1, pt 2 1] (by simp) (by decide))).2.2]
        have hdw : localDeltaWeight uniformTwoDwt wireHCompiled {pt 0 1, pt 2 1} = 5 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdw]; simp [wireHTile, twoEdgeTile]
    · have hl : a .left = true := ha'.symm.trans hv
      refine ⟨{pt 1 1, pt 3 1}, by decide,
        isLocalIndep_of_list_eq [pt 1 1, pt 3 1] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · simp only [wireHTile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          rw [localWireAssign_of_mem _ _ (by simp [wireHTile, twoEdgeTile])] <;>
          simp [wireHCompiled, hv, hl]
      · rw [(wireH_deficit δ (by decide)
          (isLocalIndep_of_list_eq [pt 1 1, pt 3 1] (by simp) (by decide))).2.2]
        have hdw : localDeltaWeight uniformTwoDwt wireHCompiled {pt 1 1, pt 3 1} = 5 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdw]; simp [wireHTile, twoEdgeTile]
  · obtain ⟨hd, hdef, hcw⟩ := wireH_deficit δ hS hSind
    refine ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩
    · have hdR : (localDeltaWeight uniformTwoDwt wireHCompiled S : ℝ) ≤ 5 := by exact_mod_cast hd
      rw [hcw]; simp only [wireHTile, twoEdgeTile, Int.cast_ofNat,
        add_zero]; exact mul_le_mul_of_nonneg_right hdR hδ.le
    · have hne : localWireAssign wireHCompiled S .right ≠ localWireAssign wireHCompiled S .left :=
        hnot
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hdef
      have hd4 : (localDeltaWeight uniformTwoDwt wireHCompiled S : ℝ) ≤ 4 := by
        exact_mod_cast (show localDeltaWeight uniformTwoDwt wireHCompiled S ≤ 4 by omega)
      rw [hcw]; push_cast; nlinarith

/-- Compiled `4 × 4` king's graph gadget for `wireVTile` (`k = 5`, `wTilde = 0`). -/
@[expose]
def wireVCompiled : CompiledTile wireVTile where
  verts := {pt 1 3, pt 1 0, pt 1 2, pt 1 1}
  conVertex e _ := if e = .top then pt 1 3 else pt 1 0
  conVertex_mem e _ := by split_ifs <;> simp
  conVertex_onEdge e he := by
    simp only [wireVTile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [onEdge_top_iff, onEdge_bottom_iff]
  verts_valid u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨.top, by simp [wireVTile, twoEdgeTile], by simp⟩
    · exact Or.inr ⟨.bottom, by simp [wireVTile, twoEdgeTile], by simp⟩
    · exact Or.inl (by simp [isInterior_iff])
    · exact Or.inl (by simp [isInterior_iff])
  weight δ _ := 2 * δ

theorem wireV_deficit (δ : ℝ) {S : Finset (Fin 4 × Fin 4)}
    (hS : S ⊆ wireVCompiled.verts) (hSind : IsLocalIndep S) :
    let d := localDeltaWeight uniformTwoDwt wireVCompiled S
    let x := localWireAssign wireVCompiled S
    d ≤ 5 ∧
    (if x .top ≠ x .bottom then 1 else 0) ≤ 5 - d ∧
    localCircuitWeight wireVCompiled δ S = (d : ℝ) * δ := by
  have hcw := localCircuitWeight_eq_delta_add_bias wireVCompiled uniformTwoDwt (fun _ ↦ 0) δ
    (fun _ _ ↦ by simp [wireVCompiled, uniformTwoDwt]) hS
  have hcon : ([pt 1 3, pt 1 0] : List (Fin 4 × Fin 4)).toFinset = localConVerts wireVCompiled := by
    ext u
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_localConVerts_iff, wireVTile, twoEdgeTile, wireVCompiled]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨.top, by simp, by simp⟩
      · exact ⟨.bottom, by simp, by simp⟩
    · rintro ⟨e, he, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp
  have hcheck :
      allIndepCheck (fun l ↦
        let d := listDeltaWeight uniformTwoDwt [pt 1 3, pt 1 0] l
        let x2 := Edge.top.wireVal (l.contains (pt 1 3))
        let x4 := Edge.bottom.wireVal (l.contains (pt 1 0))
        decide (d ≤ 5 ∧ (if x2 ≠ x4 then 1 else 0) ≤ 5 - d))
      [pt 1 3, pt 1 0, pt 1 2, pt 1 1] [] = true := by decide
  obtain ⟨res, hnodup, hres, hok⟩ := exists_nodup_of_allIndepCheck_nil _
    [pt 1 3, pt 1 0, pt 1 2, pt 1 1] hcheck (by decide)
    (by simpa [wireVCompiled] using hS) hSind
  simp only [decide_eq_true_eq] at hok
  rw [listDeltaWeight_eq_localDeltaWeight wireVCompiled uniformTwoDwt [pt 1 3, pt 1 0] res
    (by decide) hcon hnodup hres,
    list_contains_eq_decide_mem hres, list_contains_eq_decide_mem hres] at hok
  have hx2 : localWireAssign wireVCompiled S .top = Edge.top.wireVal (decide (pt 1 3 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [wireVTile, twoEdgeTile])]; simp [wireVCompiled]
  have hx4 : localWireAssign wireVCompiled S .bottom =
      Edge.bottom.wireVal (decide (pt 1 0 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [wireVTile, twoEdgeTile])]; simp [wireVCompiled]
  exact ⟨hok.1, by simpa [hx2, hx4] using hok.2, by simpa using hcw⟩

theorem wireV_localCorrect : IsLocalCorrectCompilation wireVCompiled 5 0 := by
  refine ⟨le_refl 0, fun _ _ ↦ by simp [wireVTile, twoEdgeTile],
    fun δ hδ ↦ ⟨fun a ha ↦ ?_, fun S hS hSind ↦ ?_⟩⟩
  · have hcon : localConVerts wireVCompiled = {pt 1 3, pt 1 0} := by
      ext u; simp only [mem_localConVerts_iff, wireVTile, twoEdgeTile, wireVCompiled,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨e, he, rfl⟩; rcases he with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨.top, by simp, by simp⟩
        · exact ⟨.bottom, by simp, by simp⟩
    have ha' : a .top = a .bottom := ha
    cases hv : a .top
    · have hb : a .bottom = false := ha'.symm.trans hv
      refine ⟨{pt 1 3, pt 1 1}, by decide,
        isLocalIndep_of_list_eq [pt 1 3, pt 1 1] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · simp only [wireVTile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          rw [localWireAssign_of_mem _ _ (by simp [wireVTile, twoEdgeTile])] <;>
          simp [wireVCompiled, hv, hb]
      · rw [(wireV_deficit δ (by decide)
          (isLocalIndep_of_list_eq [pt 1 3, pt 1 1] (by simp) (by decide))).2.2]
        have hdw : localDeltaWeight uniformTwoDwt wireVCompiled {pt 1 3, pt 1 1} = 5 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdw]; simp [wireVTile, twoEdgeTile]
    · have hb : a .bottom = true := ha'.symm.trans hv
      refine ⟨{pt 1 2, pt 1 0}, by decide,
        isLocalIndep_of_list_eq [pt 1 2, pt 1 0] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · simp only [wireVTile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          rw [localWireAssign_of_mem _ _ (by simp [wireVTile, twoEdgeTile])] <;>
          simp [wireVCompiled, hv, hb]
      · rw [(wireV_deficit δ (by decide)
          (isLocalIndep_of_list_eq [pt 1 2, pt 1 0] (by simp) (by decide))).2.2]
        have hdw : localDeltaWeight uniformTwoDwt wireVCompiled {pt 1 2, pt 1 0} = 5 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdw]; simp [wireVTile, twoEdgeTile]
  · obtain ⟨hd, hdef, hcw⟩ := wireV_deficit δ hS hSind
    refine ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩
    · have hdR : (localDeltaWeight uniformTwoDwt wireVCompiled S : ℝ) ≤ 5 := by exact_mod_cast hd
      rw [hcw]; simp only [wireVTile, twoEdgeTile, Int.cast_ofNat,
        add_zero]; exact mul_le_mul_of_nonneg_right hdR hδ.le
    · have hne : localWireAssign wireVCompiled S .top ≠ localWireAssign wireVCompiled S .bottom :=
        hnot
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hdef
      have hd4 : (localDeltaWeight uniformTwoDwt wireVCompiled S : ℝ) ≤ 4 := by
        exact_mod_cast (show localDeltaWeight uniformTwoDwt wireVCompiled S ≤ 4 by omega)
      rw [hcw]; push_cast; nlinarith

/-- Compiled `4 × 4` king's graph gadget for `turn12Tile` (`k = 3`, `wTilde = 0`). -/
@[expose]
def turn12Compiled : CompiledTile turn12Tile where
  verts := {pt 3 2, pt 2 3}
  conVertex e _ := if e = .right then pt 3 2 else pt 2 3
  conVertex_mem e _ := by split_ifs <;> simp
  conVertex_onEdge e he := by
    simp only [turn12Tile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [onEdge_right_iff, onEdge_top_iff]
  verts_valid u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Or.inr ⟨.right, by simp [turn12Tile, twoEdgeTile], by simp⟩
    · exact Or.inr ⟨.top, by simp [turn12Tile, twoEdgeTile], by simp⟩
  weight δ _ := 2 * δ

theorem turn12_deficit (δ : ℝ) {S : Finset (Fin 4 × Fin 4)}
    (hS : S ⊆ turn12Compiled.verts) (hSind : IsLocalIndep S) :
    let d := localDeltaWeight uniformTwoDwt turn12Compiled S
    let x := localWireAssign turn12Compiled S
    d ≤ 3 ∧
    (if x .right ≠ x .top then 1 else 0) ≤ 3 - d ∧
    localCircuitWeight turn12Compiled δ S = (d : ℝ) * δ := by
  have hcw := localCircuitWeight_eq_delta_add_bias turn12Compiled uniformTwoDwt (fun _ ↦ 0) δ
    (fun _ _ ↦ by simp [turn12Compiled, uniformTwoDwt]) hS
  have hcon : ([pt 3 2, pt 2 3] : List (Fin 4 × Fin 4)).toFinset =
    localConVerts turn12Compiled := by
    ext u
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_localConVerts_iff, turn12Tile, twoEdgeTile, turn12Compiled]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨.right, by simp, by simp⟩
      · exact ⟨.top, by simp, by simp⟩
    · rintro ⟨e, he, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp
  have hcheck :
      allIndepCheck (fun l ↦
        let d := listDeltaWeight uniformTwoDwt [pt 3 2, pt 2 3] l
        let x1 := Edge.right.wireVal (l.contains (pt 3 2))
        let x2 := Edge.top.wireVal (l.contains (pt 2 3))
        decide (d ≤ 3 ∧ (if x1 ≠ x2 then 1 else 0) ≤ 3 - d))
      [pt 3 2, pt 2 3] [] = true := by decide
  obtain ⟨res, hnodup, hres, hok⟩ := exists_nodup_of_allIndepCheck_nil _
    [pt 3 2, pt 2 3] hcheck (by decide) (by simpa [turn12Compiled] using hS) hSind
  simp only [decide_eq_true_eq] at hok
  rw [listDeltaWeight_eq_localDeltaWeight turn12Compiled uniformTwoDwt [pt 3 2, pt 2 3] res
    (by decide) hcon hnodup hres,
    list_contains_eq_decide_mem hres, list_contains_eq_decide_mem hres] at hok
  have hx1 : localWireAssign turn12Compiled S .right =
    Edge.right.wireVal (decide (pt 3 2 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [turn12Tile, twoEdgeTile])]; simp [turn12Compiled]
  have hx2 : localWireAssign turn12Compiled S .top = Edge.top.wireVal (decide (pt 2 3 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [turn12Tile, twoEdgeTile])]; simp [turn12Compiled]
  exact ⟨hok.1, by simpa [hx1, hx2] using hok.2, by simpa using hcw⟩

theorem turn12_localCorrect : IsLocalCorrectCompilation turn12Compiled 3 0 := by
  refine ⟨le_refl 0, fun _ _ ↦ by simp [turn12Tile, twoEdgeTile],
    fun δ hδ ↦ ⟨fun a ha ↦ ?_, fun S hS hSind ↦ ?_⟩⟩
  · have hcon : localConVerts turn12Compiled = {pt 3 2, pt 2 3} := by
      ext u; simp only [mem_localConVerts_iff, turn12Tile, twoEdgeTile, turn12Compiled,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨e, he, rfl⟩; rcases he with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨.right, by simp, by simp⟩
        · exact ⟨.top, by simp, by simp⟩
    have ha' : a .right = a .top := ha
    cases hv : a .right
    · have ht : a .top = false := ha'.symm.trans hv
      refine ⟨{pt 2 3}, by decide,
        isLocalIndep_of_list_eq [pt 2 3] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · simp only [turn12Tile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          rw [localWireAssign_of_mem _ _ (by simp [turn12Tile, twoEdgeTile])] <;>
          simp [turn12Compiled, hv, ht]
      · rw [(turn12_deficit δ (by decide)
          (isLocalIndep_of_list_eq [pt 2 3] (by simp) (by decide))).2.2]
        have hdw : localDeltaWeight uniformTwoDwt turn12Compiled {pt 2 3} = 3 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdw]; simp [turn12Tile, twoEdgeTile]
    · have ht : a .top = true := ha'.symm.trans hv
      refine ⟨{pt 3 2}, by decide,
        isLocalIndep_of_list_eq [pt 3 2] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · simp only [turn12Tile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          rw [localWireAssign_of_mem _ _ (by simp [turn12Tile, twoEdgeTile])] <;>
          simp [turn12Compiled, hv, ht]
      · rw [(turn12_deficit δ (by decide)
          (isLocalIndep_of_list_eq [pt 3 2] (by simp) (by decide))).2.2]
        have hdw : localDeltaWeight uniformTwoDwt turn12Compiled {pt 3 2} = 3 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdw]; simp [turn12Tile, twoEdgeTile]
  · obtain ⟨hd, hdef, hcw⟩ := turn12_deficit δ hS hSind
    refine ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩
    · have hdR : (localDeltaWeight uniformTwoDwt turn12Compiled S : ℝ) ≤ 3 := by exact_mod_cast hd
      rw [hcw]; simp only [turn12Tile, twoEdgeTile, Int.cast_ofNat,
        add_zero]; exact mul_le_mul_of_nonneg_right hdR hδ.le
    · have hne : localWireAssign turn12Compiled S .right ≠ localWireAssign turn12Compiled S .top :=
        hnot
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hdef
      have hd2 : (localDeltaWeight uniformTwoDwt turn12Compiled S : ℝ) ≤ 2 := by
        exact_mod_cast (show localDeltaWeight uniformTwoDwt turn12Compiled S ≤ 2 by omega)
      rw [hcw]; push_cast; nlinarith

/-- Compiled `4 × 4` king's graph gadget for `turn14Tile` (`k = 4`, `wTilde = 0`). -/
@[expose]
def turn14Compiled : CompiledTile turn14Tile where
  verts := {pt 3 2, pt 1 0, pt 2 1}
  conVertex e _ := if e = .right then pt 3 2 else pt 1 0
  conVertex_mem e _ := by split_ifs <;> simp
  conVertex_onEdge e he := by
    simp only [turn14Tile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [onEdge_right_iff, onEdge_bottom_iff]
  verts_valid u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Or.inr ⟨.right, by simp [turn14Tile, twoEdgeTile], by simp⟩
    · exact Or.inr ⟨.bottom, by simp [turn14Tile, twoEdgeTile], by simp⟩
    · exact Or.inl (by simp [isInterior_iff])
  weight δ _ := 2 * δ

theorem turn14_deficit (δ : ℝ) {S : Finset (Fin 4 × Fin 4)}
    (hS : S ⊆ turn14Compiled.verts) (hSind : IsLocalIndep S) :
    let d := localDeltaWeight uniformTwoDwt turn14Compiled S
    let x := localWireAssign turn14Compiled S
    d ≤ 4 ∧
    (if x .right ≠ x .bottom then 1 else 0) ≤ 4 - d ∧
    localCircuitWeight turn14Compiled δ S = (d : ℝ) * δ := by
  have hcw := localCircuitWeight_eq_delta_add_bias turn14Compiled uniformTwoDwt (fun _ ↦ 0) δ
    (fun _ _ ↦ by simp [turn14Compiled, uniformTwoDwt]) hS
  have hcon : ([pt 3 2, pt 1 0] : List (Fin 4 × Fin 4)).toFinset =
    localConVerts turn14Compiled := by
    ext u
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_localConVerts_iff, turn14Tile, twoEdgeTile, turn14Compiled]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨.right, by simp, by simp⟩
      · exact ⟨.bottom, by simp, by simp⟩
    · rintro ⟨e, he, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp
  have hcheck :
      allIndepCheck (fun l ↦
        let d := listDeltaWeight uniformTwoDwt [pt 3 2, pt 1 0] l
        let x1 := Edge.right.wireVal (l.contains (pt 3 2))
        let x4 := Edge.bottom.wireVal (l.contains (pt 1 0))
        decide (d ≤ 4 ∧ (if x1 ≠ x4 then 1 else 0) ≤ 4 - d))
      [pt 3 2, pt 1 0, pt 2 1] [] = true := by decide
  obtain ⟨res, hnodup, hres, hok⟩ := exists_nodup_of_allIndepCheck_nil _
    [pt 3 2, pt 1 0, pt 2 1] hcheck (by decide) (by simpa [turn14Compiled] using hS) hSind
  simp only [decide_eq_true_eq] at hok
  rw [listDeltaWeight_eq_localDeltaWeight turn14Compiled uniformTwoDwt [pt 3 2, pt 1 0] res
    (by decide) hcon hnodup hres,
    list_contains_eq_decide_mem hres, list_contains_eq_decide_mem hres] at hok
  have hx1 : localWireAssign turn14Compiled S .right =
    Edge.right.wireVal (decide (pt 3 2 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [turn14Tile, twoEdgeTile])]; simp [turn14Compiled]
  have hx4 : localWireAssign turn14Compiled S .bottom =
      Edge.bottom.wireVal (decide (pt 1 0 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [turn14Tile, twoEdgeTile])]; simp [turn14Compiled]
  exact ⟨hok.1, by simpa [hx1, hx4] using hok.2, by simpa using hcw⟩

theorem turn14_localCorrect : IsLocalCorrectCompilation turn14Compiled 4 0 := by
  refine ⟨le_refl 0, fun _ _ ↦ by simp [turn14Tile, twoEdgeTile],
    fun δ hδ ↦ ⟨fun a ha ↦ ?_, fun S hS hSind ↦ ?_⟩⟩
  · have hcon : localConVerts turn14Compiled = {pt 3 2, pt 1 0} := by
      ext u; simp only [mem_localConVerts_iff, turn14Tile, twoEdgeTile, turn14Compiled,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨e, he, rfl⟩; rcases he with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨.right, by simp, by simp⟩
        · exact ⟨.bottom, by simp, by simp⟩
    have ha' : a .right = a .bottom := ha
    cases hv : a .right
    · have hb : a .bottom = false := ha'.symm.trans hv
      refine ⟨{pt 2 1}, by decide,
        isLocalIndep_of_list_eq [pt 2 1] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · simp only [turn14Tile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          rw [localWireAssign_of_mem _ _ (by simp [turn14Tile, twoEdgeTile])] <;>
          simp [turn14Compiled, hv, hb]
      · rw [(turn14_deficit δ (by decide)
          (isLocalIndep_of_list_eq [pt 2 1] (by simp) (by decide))).2.2]
        have hdw : localDeltaWeight uniformTwoDwt turn14Compiled {pt 2 1} = 4 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdw]; simp [turn14Tile, twoEdgeTile]
    · have hb : a .bottom = true := ha'.symm.trans hv
      refine ⟨{pt 3 2, pt 1 0}, by decide,
        isLocalIndep_of_list_eq [pt 3 2, pt 1 0] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · simp only [turn14Tile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          rw [localWireAssign_of_mem _ _ (by simp [turn14Tile, twoEdgeTile])] <;>
          simp [turn14Compiled, hv, hb]
      · rw [(turn14_deficit δ (by decide)
          (isLocalIndep_of_list_eq [pt 3 2, pt 1 0] (by simp) (by decide))).2.2]
        have hdw : localDeltaWeight uniformTwoDwt turn14Compiled {pt 3 2, pt 1 0} = 4 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdw]; simp [turn14Tile, twoEdgeTile]
  · obtain ⟨hd, hdef, hcw⟩ := turn14_deficit δ hS hSind
    refine ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩
    · have hdR : (localDeltaWeight uniformTwoDwt turn14Compiled S : ℝ) ≤ 4 := by exact_mod_cast hd
      rw [hcw]; simp only [turn14Tile, twoEdgeTile, Int.cast_ofNat,
        add_zero]; exact mul_le_mul_of_nonneg_right hdR hδ.le
    · have hne : localWireAssign turn14Compiled S .right ≠
          localWireAssign turn14Compiled S .bottom := hnot
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hdef
      have hd3 : (localDeltaWeight uniformTwoDwt turn14Compiled S : ℝ) ≤ 3 := by
        exact_mod_cast (show localDeltaWeight uniformTwoDwt turn14Compiled S ≤ 3 by omega)
      rw [hcw]; push_cast; nlinarith

/-- Compiled `4 × 4` king's graph gadget for `turn23Tile` (`k = 4`, `wTilde = 0`). -/
@[expose]
def turn23Compiled : CompiledTile turn23Tile where
  verts := {pt 2 3, pt 0 1, pt 1 2}
  conVertex e _ := if e = .top then pt 2 3 else pt 0 1
  conVertex_mem e _ := by split_ifs <;> simp
  conVertex_onEdge e he := by
    simp only [turn23Tile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [onEdge_top_iff, onEdge_left_iff]
  verts_valid u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Or.inr ⟨.top, by simp [turn23Tile, twoEdgeTile], by simp⟩
    · exact Or.inr ⟨.left, by simp [turn23Tile, twoEdgeTile], by simp⟩
    · exact Or.inl (by simp [isInterior_iff])
  weight δ _ := 2 * δ

theorem turn23_deficit (δ : ℝ) {S : Finset (Fin 4 × Fin 4)}
    (hS : S ⊆ turn23Compiled.verts) (hSind : IsLocalIndep S) :
    let d := localDeltaWeight uniformTwoDwt turn23Compiled S
    let x := localWireAssign turn23Compiled S
    d ≤ 4 ∧
    (if x .top ≠ x .left then 1 else 0) ≤ 4 - d ∧
    localCircuitWeight turn23Compiled δ S = (d : ℝ) * δ := by
  have hcw := localCircuitWeight_eq_delta_add_bias turn23Compiled uniformTwoDwt (fun _ ↦ 0) δ
    (fun _ _ ↦ by simp [turn23Compiled, uniformTwoDwt]) hS
  have hcon : ([pt 2 3, pt 0 1] : List (Fin 4 × Fin 4)).toFinset =
    localConVerts turn23Compiled := by
    ext u
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      mem_localConVerts_iff, turn23Tile, twoEdgeTile, turn23Compiled]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨.top, by simp, by simp⟩
      · exact ⟨.left, by simp, by simp⟩
    · rintro ⟨e, he, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp
  have hcheck :
      allIndepCheck (fun l ↦
        let d := listDeltaWeight uniformTwoDwt [pt 2 3, pt 0 1] l
        let x2 := Edge.top.wireVal (l.contains (pt 2 3))
        let x3 := Edge.left.wireVal (l.contains (pt 0 1))
        decide (d ≤ 4 ∧ (if x2 ≠ x3 then 1 else 0) ≤ 4 - d))
      [pt 2 3, pt 0 1, pt 1 2] [] = true := by decide
  obtain ⟨res, hnodup, hres, hok⟩ := exists_nodup_of_allIndepCheck_nil _
    [pt 2 3, pt 0 1, pt 1 2] hcheck (by decide) (by simpa [turn23Compiled] using hS) hSind
  simp only [decide_eq_true_eq] at hok
  rw [listDeltaWeight_eq_localDeltaWeight turn23Compiled uniformTwoDwt [pt 2 3, pt 0 1] res
    (by decide) hcon hnodup hres,
    list_contains_eq_decide_mem hres, list_contains_eq_decide_mem hres] at hok
  have hx2 : localWireAssign turn23Compiled S .top = Edge.top.wireVal (decide (pt 2 3 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [turn23Tile, twoEdgeTile])]; simp [turn23Compiled]
  have hx3 : localWireAssign turn23Compiled S .left = Edge.left.wireVal (decide (pt 0 1 ∈ S)) := by
    rw [localWireAssign_of_mem _ _ (by simp [turn23Tile, twoEdgeTile])]; simp [turn23Compiled]
  exact ⟨hok.1, by simpa [hx2, hx3] using hok.2, by simpa using hcw⟩

theorem turn23_localCorrect : IsLocalCorrectCompilation turn23Compiled 4 0 := by
  refine ⟨le_refl 0, fun _ _ ↦ by simp [turn23Tile, twoEdgeTile],
    fun δ hδ ↦ ⟨fun a ha ↦ ?_, fun S hS hSind ↦ ?_⟩⟩
  · have hcon : localConVerts turn23Compiled = {pt 2 3, pt 0 1} := by
      ext u; simp only [mem_localConVerts_iff, turn23Tile, twoEdgeTile, turn23Compiled,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨e, he, rfl⟩; rcases he with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨.top, by simp, by simp⟩
        · exact ⟨.left, by simp, by simp⟩
    have ha' : a .top = a .left := ha
    cases hv : a .top
    · have hl : a .left = false := ha'.symm.trans hv
      refine ⟨{pt 2 3, pt 0 1}, by decide,
        isLocalIndep_of_list_eq [pt 2 3, pt 0 1] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · simp only [turn23Tile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          rw [localWireAssign_of_mem _ _ (by simp [turn23Tile, twoEdgeTile])] <;>
          simp [turn23Compiled, hv, hl]
      · rw [(turn23_deficit δ (by decide)
          (isLocalIndep_of_list_eq [pt 2 3, pt 0 1] (by simp) (by decide))).2.2]
        have hdw : localDeltaWeight uniformTwoDwt turn23Compiled {pt 2 3, pt 0 1} = 4 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdw]; simp [turn23Tile, twoEdgeTile]
    · have hl : a .left = true := ha'.symm.trans hv
      refine ⟨{pt 1 2}, by decide,
        isLocalIndep_of_list_eq [pt 1 2] (by simp) (by decide), fun e he ↦ ?_, ?_⟩
      · simp only [turn23Tile, twoEdgeTile, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          rw [localWireAssign_of_mem _ _ (by simp [turn23Tile, twoEdgeTile])] <;>
          simp [turn23Compiled, hv, hl]
      · rw [(turn23_deficit δ (by decide)
          (isLocalIndep_of_list_eq [pt 1 2] (by simp) (by decide))).2.2]
        have hdw : localDeltaWeight uniformTwoDwt turn23Compiled {pt 1 2} = 4 := by
          unfold localDeltaWeight; rw [hcon]; decide
        rw [hdw]; simp [turn23Tile, twoEdgeTile]
  · obtain ⟨hd, hdef, hcw⟩ := turn23_deficit δ hS hSind
    refine ⟨fun _ ↦ ?_, fun hnot ↦ ?_⟩
    · have hdR : (localDeltaWeight uniformTwoDwt turn23Compiled S : ℝ) ≤ 4 := by exact_mod_cast hd
      rw [hcw]; simp only [turn23Tile, twoEdgeTile, Int.cast_ofNat,
        add_zero]; exact mul_le_mul_of_nonneg_right hdR hδ.le
    · have hne : localWireAssign turn23Compiled S .top ≠ localWireAssign turn23Compiled S .left :=
        hnot
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hdef
      have hd3 : (localDeltaWeight uniformTwoDwt turn23Compiled S : ℝ) ≤ 3 := by
        exact_mod_cast (show localDeltaWeight uniformTwoDwt turn23Compiled S ≤ 3 by omega)
      rw [hcw]; push_cast; nlinarith


end Papers.arxiv_2505_00182

end
