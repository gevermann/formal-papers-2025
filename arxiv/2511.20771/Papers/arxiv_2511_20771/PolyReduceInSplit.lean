module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20771.PolyReduceStretch

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Exhaustive In-Splitting Stage for Theorem 1 (`thm:stc`)

This module implements Stage 2 of the polynomial-time reduction for
**Theorem 1 (`thm:stc`, `main.tex:1082-1101`)** on `Cslib.Complexity.Graph`:

* `inSplitStepPair`, `inSplitAllPair`: exhaustively in-splits every vertex of in-degree `≥ 3`
  while subdividing `(parent_Γ(v), v)` in `Γ` (`InResolution.lean`), proved `ComputableInPolyTime`
  and yielding `IsBinaryInResolution`, `IsTreeExtension`, and `sw_{N'}(Γ') ≤ sw_N(Γ)`.
-/

public section

namespace Papers.arxiv_2511_20771

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime FinDigraph

/-! ### Stage 2: Executable Exhaustive In-Splitting -/

/-- One in-splitting step on `(N, Γ)` using fresh vertex `base1 + idx`. -/
def inSplitStepPair (base1 : ℕ) (state : Graph × Graph) (idx : ℕ) : Graph × Graph :=
  let N := state.1
  let Γ := state.2
  Option.elim
    (N.distinctVertices.find? fun v => decide (3 ≤ (inNeighborsList N v).length))
    (N, Γ)
    fun v =>
      let ins := inNeighborsList N v
      let u := ins.headD 0
      let w := ins.tail.headD 0
      let x := base1 + idx
      let p := (inNeighborsList Γ v).headD 0
      let N' : Graph :=
        { vertices := x :: N.distinctVertices
          edges := (u, x) :: (w, x) :: (x, v) ::
            ((distinctArcs N).filter fun e => !(e == (u, v)) && !(e == (w, v))) }
      let Γ' : Graph :=
        { vertices := x :: Γ.distinctVertices
          edges := (p, x) :: (x, v) :: ((distinctArcs Γ).filter fun e => !(e == (p, v))) }
      (N', Γ')

/-- Stage 2: exhaustively in-split all vertices of in-degree `≥ 3` in polynomial time. -/
def inSplitAllPair (N Γ : Graph) : Graph × Graph :=
  let base1 := freshVert N
  let m := (distinctArcs N).length
  (List.range m).foldl (inSplitStepPair base1) (N, Γ)

private theorem computableInPolyTime_inSplitStepPair :
    ComputableInPolyTime (fun q : (ℕ × (Graph × Graph)) × ℕ =>
      inSplitStepPair q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encPair encGraph encGraph)) encUnary)
      (encPair encGraph encGraph) := by
  unfold inSplitStepPair
  let encSt := encPair encGraph encGraph
  let encQ := encPair (encPair encNat encSt) encUnary
  let encR := encPair encQ encNat
  let encArc := encPair encNat encNat
  have hbase1 : ComputableInPolyTime (fun q : (ℕ × (Graph × Graph)) × ℕ => q.1.1) encQ encNat :=
    (fst _ _).comp (fst _ _)
  have hN : ComputableInPolyTime (fun q : (ℕ × (Graph × Graph)) × ℕ => q.1.2.1) encQ encGraph :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hΓ : ComputableInPolyTime (fun q : (ℕ × (Graph × Graph)) × ℕ => q.1.2.2) encQ encGraph :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hidx : ComputableInPolyTime (fun q : (ℕ × (Graph × Graph)) × ℕ => q.2) encQ encUnary :=
    snd _ _
  have hfind : ComputableInPolyTime (fun q : (ℕ × (Graph × Graph)) × ℕ =>
      q.1.2.1.distinctVertices.find? fun v => decide (3 ≤ (inNeighborsList q.1.2.1 v).length))
      encQ (encOption encNat) :=
    findWithInput (Graph.computableInPolyTime_distinctVertices.comp hN)
      (unary_le' (const 3)
        ((length_list encNat).comp (computableInPolyTime_inNeighborsList_comp
          (hN.comp (fst _ _)) (snd _ _))))
  have hsome : ComputableInPolyTime (fun r : ((ℕ × (Graph × Graph)) × ℕ) × ℕ =>
      let N := r.1.1.2.1
      let Γ := r.1.1.2.2
      let v := r.2
      let ins := inNeighborsList N v
      let u := ins.headD 0
      let w := ins.tail.headD 0
      let x := r.1.1.1 + r.1.2
      let p := (inNeighborsList Γ v).headD 0
      let N' : Graph :=
        { vertices := x :: N.distinctVertices
          edges := (u, x) :: (w, x) :: (x, v) ::
            ((distinctArcs N).filter fun e => !(e == (u, v)) && !(e == (w, v))) }
      let Γ' : Graph :=
        { vertices := x :: Γ.distinctVertices
          edges := (p, x) :: (x, v) :: ((distinctArcs Γ).filter fun e => !(e == (p, v))) }
      (N', Γ')) encR encSt := by
    have hNr : ComputableInPolyTime (fun r : ((ℕ × (Graph × Graph)) × ℕ) × ℕ => r.1.1.2.1)
        encR encGraph := hN.comp (fst encQ encNat)
    have hΓr : ComputableInPolyTime (fun r : ((ℕ × (Graph × Graph)) × ℕ) × ℕ => r.1.1.2.2)
        encR encGraph := hΓ.comp (fst encQ encNat)
    have hvr : ComputableInPolyTime (fun r : ((ℕ × (Graph × Graph)) × ℕ) × ℕ => r.2) encR encNat :=
      snd _ _
    have hins := computableInPolyTime_inNeighborsList_comp hNr hvr
    have hu := listHeadDWithInput hins (const 0)
    have hw := listHeadDWithInput ((listTail encNat).comp hins) (const 0)
    have hx := binary_add' (hbase1.comp (fst encQ encNat))
      (unary_to_binary.comp (hidx.comp (fst encQ encNat)))
    have hp := listHeadDWithInput (computableInPolyTime_inNeighborsList_comp hΓr hvr) (const 0)
    have hN'v : ComputableInPolyTime (fun r : ((ℕ × (Graph × Graph)) × ℕ) × ℕ =>
        (r.1.1.1 + r.1.2) :: r.1.1.2.1.distinctVertices) encR (encList encNat) := by
      simpa only [Function.comp_def] using
        (cons encNat).comp (hx.prod (Graph.computableInPolyTime_distinctVertices.comp hNr))
    have hNf : ComputableInPolyTime (fun r : ((ℕ × (Graph × Graph)) × ℕ) × ℕ =>
        (distinctArcs r.1.1.2.1).filter fun e =>
          !(e == ((inNeighborsList r.1.1.2.1 r.2).headD 0, r.2)) &&
          !(e == ((inNeighborsList r.1.1.2.1 r.2).tail.headD 0, r.2)))
        encR (encList encArc) :=
      filterWithInput (computableInPolyTime_distinctArcs.comp hNr)
        (bool_and'
          (bool_not.comp (beq (snd _ _) ((hu.comp (fst _ _)).prod (hvr.comp (fst _ _)))))
          (bool_not.comp (beq (snd _ _) ((hw.comp (fst _ _)).prod (hvr.comp (fst _ _))))))
    have hN'e : ComputableInPolyTime (fun r : ((ℕ × (Graph × Graph)) × ℕ) × ℕ =>
        ((inNeighborsList r.1.1.2.1 r.2).headD 0, r.1.1.1 + r.1.2) ::
        ((inNeighborsList r.1.1.2.1 r.2).tail.headD 0, r.1.1.1 + r.1.2) ::
        (r.1.1.1 + r.1.2, r.2) ::
        ((distinctArcs r.1.1.2.1).filter fun e =>
          !(e == ((inNeighborsList r.1.1.2.1 r.2).headD 0, r.2)) &&
          !(e == ((inNeighborsList r.1.1.2.1 r.2).tail.headD 0, r.2))))
        encR (encList encArc) := by
      simpa only [Function.comp_def] using (cons encArc).comp ((hu.prod hx).prod
        ((cons encArc).comp ((hw.prod hx).prod
          ((cons encArc).comp ((hx.prod hvr).prod hNf)))))
    have hΓ'v : ComputableInPolyTime (fun r : ((ℕ × (Graph × Graph)) × ℕ) × ℕ =>
        (r.1.1.1 + r.1.2) :: r.1.1.2.2.distinctVertices) encR (encList encNat) := by
      simpa only [Function.comp_def] using
        (cons encNat).comp (hx.prod (Graph.computableInPolyTime_distinctVertices.comp hΓr))
    have hΓf : ComputableInPolyTime (fun r : ((ℕ × (Graph × Graph)) × ℕ) × ℕ =>
        (distinctArcs r.1.1.2.2).filter fun e =>
          !(e == ((inNeighborsList r.1.1.2.2 r.2).headD 0, r.2)))
        encR (encList encArc) :=
      filterWithInput (computableInPolyTime_distinctArcs.comp hΓr)
        (bool_not.comp (beq (snd _ _) ((hp.comp (fst _ _)).prod (hvr.comp (fst _ _)))))
    have hΓ'e : ComputableInPolyTime (fun r : ((ℕ × (Graph × Graph)) × ℕ) × ℕ =>
        ((inNeighborsList r.1.1.2.2 r.2).headD 0, r.1.1.1 + r.1.2) ::
        (r.1.1.1 + r.1.2, r.2) ::
        ((distinctArcs r.1.1.2.2).filter fun e =>
          !(e == ((inNeighborsList r.1.1.2.2 r.2).headD 0, r.2))))
        encR (encList encArc) := by
      simpa only [Function.comp_def] using (cons encArc).comp ((hp.prod hx).prod
        ((cons encArc).comp ((hx.prod hvr).prod hΓf)))
    exact (encGraph_mk_polyTime hN'v hN'e).prod (encGraph_mk_polyTime hΓ'v hΓ'e)
  exact optionElimWithInput hfind (hN.prod hΓ) hsome

private theorem inSplitAllPair_prefix_bounds (N₁ Γ₁ : Graph) (i : ℕ)
    (hi : i ≤ (distinctArcs N₁).length) :
    let base1 := freshVert N₁
    let m := (distinctArcs N₁).length
    let st := ((List.range m).take i).foldl (inSplitStepPair base1) (N₁, Γ₁)
    let bMax := max (encGraph N₁).length (encGraph Γ₁).length +
      (encNat base1).length + m + 1
    st.1.vertices.length ≤ N₁.vertices.length + i ∧
    st.1.edges.length ≤ N₁.edges.length + 3 * i ∧
    st.2.vertices.length ≤ Γ₁.vertices.length + i ∧
    st.2.edges.length ≤ Γ₁.edges.length + 2 * i ∧
    (∀ u ∈ st.1.vertices, u < base1 + i) ∧
    (∀ u ∈ st.1.vertices, u.size ≤ bMax) ∧
    (∀ e ∈ st.1.edges, e.1.size ≤ bMax ∧ e.2.size ≤ bMax) ∧
    (∀ u ∈ st.2.vertices, u.size ≤ bMax) ∧
    (∀ e ∈ st.2.edges, e.1.size ≤ bMax ∧ e.2.size ≤ bMax) := by
  dsimp only
  set base1 := freshVert N₁
  set m := (distinctArcs N₁).length
  set bMax := max (encGraph N₁).length (encGraph Γ₁).length + (encNat base1).length + m + 1
  have hsize_lt : ∀ x, x < base1 + m → x.size ≤ bMax := fun x hx => by
    have h1 := Nat.size_le_size (le_of_lt hx)
    have h2 := nat_size_add_le base1 m
    have h3 : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
    have h0 : base1.size = (encNat base1).length := (length_encNat_eq_size base1).symm
    omega
  induction i with
  | zero =>
    simp only [List.take_zero, List.foldl_nil, Nat.add_zero, Nat.mul_zero]
    refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; have := List.le_sum_of_mem hu; unfold base1; rw [freshVert_eq_sum_succ]; omega
    · intro u hu; have := vert_size_le_encGraph hu; omega
    · intro e he; have := edge_size_le_encGraph he; omega
    · intro u hu; have := vert_size_le_encGraph hu; omega
    · intro e he; have := edge_size_le_encGraph he; omega
  | succ i ih =>
    obtain ⟨hNv, hNe, hΓv, hΓe, hNlt, hNvb, hNeb, hΓvb, hΓeb⟩ := ih (Nat.le_of_succ_le hi)
    have htake : (List.range m).take (i + 1) = (List.range m).take i ++ [i] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := ((List.range m).take i).foldl (inSplitStepPair base1) (N₁, Γ₁)
    cases hfind : st.1.distinctVertices.find?
        (fun v => decide (3 ≤ (inNeighborsList st.1 v).length)) with
    | none =>
      have hstep_eq : inSplitStepPair base1 st i = st := by
        unfold inSplitStepPair; dsimp only; rw [hfind]; rfl
      rw [hstep_eq]
      exact ⟨by omega, by omega, by omega, by omega,
        fun u hu => (hNlt u hu).trans (Nat.lt_succ_self _), hNvb, hNeb, hΓvb, hΓeb⟩
    | some v =>
      set ins := inNeighborsList st.1 v
      set u := ins.headD 0
      set w := ins.tail.headD 0
      set x := base1 + i
      set p := (inNeighborsList st.2 v).headD 0
      set N_raw : Graph :=
        { vertices := x :: st.1.distinctVertices
          edges := (u, x) :: (w, x) :: (x, v) ::
            ((distinctArcs st.1).filter fun e => !(e == (u, v)) && !(e == (w, v))) }
      set Γ_raw : Graph :=
        { vertices := x :: st.2.distinctVertices
          edges := (p, x) :: (x, v) :: ((distinctArcs st.2).filter fun e => !(e == (p, v))) }
      have hstep_eq : inSplitStepPair base1 st i = (N_raw, Γ_raw) := by
        unfold inSplitStepPair; dsimp only; rw [hfind]; rfl
      rw [hstep_eq]
      have hv_mem : v ∈ st.1.vertices :=
        Graph.mem_distinctVertices.mp (List.mem_of_find?_eq_some hfind)
      have hx_sz : x.size ≤ bMax := hsize_lt _ (by dsimp only [x]; omega)
      have hNdv_len := length_distinctVertices_le st.1
      have hNda_len := length_distinctArcs_le st.1
      have hΓdv_len := length_distinctVertices_le st.2
      have hΓda_len := length_distinctArcs_le st.2
      have head_in_sz : ∀ (G : Graph) (_ : ∀ a ∈ G.vertices, a.size ≤ bMax),
          ((inNeighborsList G v).headD 0).size ≤ bMax ∧
          ((inNeighborsList G v).tail.headD 0).size ≤ bMax := by
        intro G f
        constructor
        · cases hl : inNeighborsList G v with
          | nil => simp
          | cons a _ =>
            have ha := mem_inNeighborsList.mp (hl ▸ List.mem_cons_self)
            exact f a (mem_graphToFinDigraph_verts.mp
              ((graphToFinDigraph G).fst_mem_verts (mem_inNeighbors.mp ha)))
        · cases hl : (inNeighborsList G v).tail with
          | nil => simp
          | cons a _ =>
            have ha := mem_inNeighborsList.mp (List.mem_of_mem_tail (hl ▸ List.mem_cons_self))
            exact f a (mem_graphToFinDigraph_verts.mp
              ((graphToFinDigraph G).fst_mem_verts (mem_inNeighbors.mp ha)))
      have ⟨hu_sz, hw_sz⟩ := head_in_sz st.1 hNvb
      have ⟨hp_sz, _⟩ := head_in_sz st.2 hΓvb
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [N_raw, List.length_cons]; omega
      · simp only [N_raw, List.length_cons]
        have := List.length_filter_le
          (fun e : ℕ × ℕ => !(e == (u, v)) && !(e == (w, v))) (distinctArcs st.1)
        omega
      · simp only [Γ_raw, List.length_cons]; omega
      · simp only [Γ_raw, List.length_cons]
        have := List.length_filter_le (fun e : ℕ × ℕ => !(e == (p, v))) (distinctArcs st.2)
        omega
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · dsimp only [x]; omega
        · exact (hNlt a (Graph.mem_distinctVertices.mp ha')).trans (Nat.lt_succ_self _)
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hx_sz
        · exact hNvb a (Graph.mem_distinctVertices.mp ha')
      · intro e he
        rcases List.mem_cons.mp he with rfl | he1
        · exact ⟨hu_sz, hx_sz⟩
        · rcases List.mem_cons.mp he1 with rfl | he2
          · exact ⟨hw_sz, hx_sz⟩
          · rcases List.mem_cons.mp he2 with rfl | he3
            · exact ⟨hx_sz, hNvb v hv_mem⟩
            · exact hNeb e (mem_graphToFinDigraph_arcs.mp
                (mem_distinctArcs.mp (List.mem_filter.mp he3).1)).1
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hx_sz
        · exact hΓvb a (Graph.mem_distinctVertices.mp ha')
      · intro e he
        rcases List.mem_cons.mp he with rfl | he1
        · exact ⟨hp_sz, hx_sz⟩
        · rcases List.mem_cons.mp he1 with rfl | he2
          · exact ⟨hx_sz, hNvb v hv_mem⟩
          · exact hΓeb e (mem_graphToFinDigraph_arcs.mp
              (mem_distinctArcs.mp (List.mem_filter.mp he2).1)).1

theorem computableInPolyTime_inSplitAllPair :
    ComputableInPolyTime (fun p : Graph × Graph => inSplitAllPair p.1 p.2)
      (encPair encGraph encGraph) (encPair encGraph encGraph) := by
  unfold inSplitAllPair
  let encP := encPair encGraph encGraph
  have hN : ComputableInPolyTime (fun p : Graph × Graph => p.1) encP encGraph := fst _ _
  have hbase1 : ComputableInPolyTime (fun p : Graph × Graph => freshVert p.1) encP encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_freshVert.comp hN
  have hda : ComputableInPolyTime (fun p : Graph × Graph => distinctArcs p.1)
      encP (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using computableInPolyTime_distinctArcs.comp hN
  have hm : ComputableInPolyTime (fun p : Graph × Graph => (distinctArcs p.1).length)
      encP encUnary := by
    simpa only [Function.comp_def] using (length_list (encPair encNat encNat)).comp hda
  have hrng : ComputableInPolyTime (fun p : Graph × Graph => List.range (distinctArcs p.1).length)
      encP (encList encUnary) := by
    simpa only [Function.comp_def] using range.comp hm
  obtain ⟨c0, d0, hc0⟩ := computableInPolyTime_freshVert.polyBounded_length.exists_le
  let bMax_fn : ℕ → ℕ := fun L => L + c0 * (L + 1) ^ d0 + L + 1
  let gBound_fn : ℕ → ℕ := fun L =>
    (2 * L) * (4 * bMax_fn L + 2) + 1 + (4 * L) * (6 * bMax_fn L + 3)
  let B : Graph × Graph → ℕ := fun p => 3 * gBound_fn (encP p).length + 1
  have hB : PolyBounded (fun p => (encP p).length) B := by
    have hb_p : Cslib.PolynomiallyBounded bMax_fn := by dsimp only [bMax_fn]; fun_prop
    have hg_p : Cslib.PolynomiallyBounded gBound_fn := by dsimp only [gBound_fn]; fun_prop
    have hP : Cslib.PolynomiallyBounded fun L : ℕ => 3 * gBound_fn L + 1 := by fun_prop
    obtain ⟨C, D, hCD⟩ := Cslib.polynomiallyBounded_iff_le.mp hP
    exact PolyBounded.of_forall_le C D fun p => hCD (encP p).length
  have hinit : ComputableInPolyTime (fun p : Graph × Graph => (p.1, p.2)) encP encP :=
    hN.prod (snd _ _)
  have hfold := foldlWith (encIn := encP) (encA := encUnary) (encB := encP)
    (encL := encList encUnary) (encP := encNat) (step := inSplitStepPair)
    hbase1 hrng hinit computableInPolyTime_inSplitStepPair hB
    (fun ⟨N₁, Γ₁⟩ i hi => by
      simp only [List.length_range] at hi
      dsimp only [encP]
      rw [length_encPair]
      generalize hst : ((List.range (distinctArcs N₁).length).take i).foldl
        (inSplitStepPair (freshVert N₁)) (N₁, Γ₁) = st
      obtain ⟨hNv, hNe, hΓv, hΓe, _, hNvb, hNeb, hΓvb, hΓeb⟩ :=
        inSplitAllPair_prefix_bounds N₁ Γ₁ i hi
      rw [hst] at hNv hNe hΓv hΓe hNvb hNeb hΓvb hΓeb
      set L := (encP (N₁, Γ₁)).length
      have hLN : (encGraph N₁).length ≤ L := by simp only [L, encP, length_encPair]; omega
      have hLΓ : (encGraph Γ₁).length ≤ L := by simp only [L, encP, length_encPair]; omega
      have hN_len := Graph.length_vertices_add_length_edges_le_encGraph N₁
      have hΓ_len := Graph.length_vertices_add_length_edges_le_encGraph Γ₁
      have hm_le : (distinctArcs N₁).length ≤ L := (length_distinctArcs_le N₁).trans (by omega)
      have hb_le : max (encGraph N₁).length (encGraph Γ₁).length +
          (encNat (freshVert N₁)).length + (distinctArcs N₁).length + 1 ≤ bMax_fn L := by
        have h1 : (encNat (freshVert N₁)).length ≤ c0 * (L + 1) ^ d0 :=
          (hc0 N₁).trans
            (Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left (Nat.add_le_add_right hLN 1) d0))
        dsimp only [bMax_fn]
        exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (max_le hLN hLΓ) h1) hm_le) 1
      have hG1 : (encGraph st.1).length ≤ gBound_fn L :=
        length_encGraph_le (G := st.1) (Vmax := 2 * L) (Emax := 4 * L) (b := bMax_fn L)
          (by omega) (by omega)
          (fun u hu => (hNvb u hu).trans hb_le)
          (fun e he => ⟨(hNeb e he).1.trans hb_le, (hNeb e he).2.trans hb_le⟩)
      have hG2 : (encGraph st.2).length ≤ gBound_fn L :=
        length_encGraph_le (G := st.2) (Vmax := 2 * L) (Emax := 4 * L) (b := bMax_fn L)
          (by omega) (by omega)
          (fun u hu => (hΓvb u hu).trans hb_le)
          (fun e he => ⟨(hΓeb e he).1.trans hb_le, (hΓeb e he).2.trans hb_le⟩)
      change 2 * (encGraph st.1).length + 1 + (encGraph st.2).length ≤ 3 * gBound_fn L + 1
      omega)
  exact hfold.of_enc_eq fun p => congrArg (encPair encGraph encGraph) (by rfl)

private def excessInDeg (D : FinDigraph ℕ) : ℕ :=
  ∑ v ∈ D.verts, (D.inDeg v - 2)

private theorem excessInDeg_le_card_arcs (D : FinDigraph ℕ) : excessInDeg D ≤ D.arcs.card := by
  have h1 : excessInDeg D ≤ ∑ v ∈ D.verts, D.inDeg v :=
    Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
  have h2 : ∑ v ∈ D.verts, D.inDeg v = D.arcs.card := by
    have hcard : ∀ v ∈ D.verts, D.inDeg v = (D.arcs.filter fun e => e.2 = v).card := by
      intro v _
      rw [inDeg]
      refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨mem_inNeighbors.mp hu, rfl⟩
      · intro _ _ _ _ h; exact (Prod.mk.inj h).1
      · intro ⟨a, b⟩ hab
        obtain ⟨hA, rfl⟩ := Finset.mem_filter.mp hab
        exact ⟨a, mem_inNeighbors.mpr hA, rfl⟩
    rw [Finset.sum_congr rfl hcard]
    exact (Finset.card_eq_sum_card_fiberwise fun e he => D.snd_mem_verts he).symm
  omega

theorem inSplitAllPair_spec {N₁ Γ₁ : Graph}
    (hNv : IsValidDigraph N₁) (hΓv : IsValidDigraph Γ₁)
    (hTE : IsTreeExtension (graphToFinDigraph N₁) (graphToFinDigraph Γ₁)) :
    let res := inSplitAllPair N₁ Γ₁
    IsValidDigraph res.1 ∧ IsValidDigraph res.2 ∧
    IsBinaryInResolution (graphToFinDigraph res.1) (graphToFinDigraph N₁) ∧
    IsTreeExtension (graphToFinDigraph res.1) (graphToFinDigraph res.2) ∧
    scanwidthOf (graphToFinDigraph res.1) (graphToFinDigraph res.2) ≤
      scanwidthOf (graphToFinDigraph N₁) (graphToFinDigraph Γ₁) := by
  dsimp only [inSplitAllPair]
  set base1 := freshVert N₁
  set m := (distinctArcs N₁).length
  set D₁ := graphToFinDigraph N₁
  set G₁ := graphToFinDigraph Γ₁
  have hm_eq : m = D₁.arcs.card := by
    rw [← distinctArcs_toFinset N₁, List.toFinset_card_of_nodup (nodup_distinctArcs N₁)]
  suffices h : ∀ i ≤ m,
      let st := ((List.range m).take i).foldl (inSplitStepPair base1) (N₁, Γ₁)
      let D := graphToFinDigraph st.1
      let G := graphToFinDigraph st.2
      IsValidDigraph st.1 ∧ IsValidDigraph st.2 ∧
      Relation.ReflTransGen IsInSplitStep D₁ D ∧
      IsTreeExtension D G ∧
      scanwidthOf D G ≤ scanwidthOf D₁ G₁ ∧
      excessInDeg D + i ≤ m by
    have hall := h m le_rfl
    have htake : (List.range m).take m = List.range m := by
      rw [List.take_of_length_le]; simp
    rw [htake] at hall
    obtain ⟨hv1, hv2, hsteps, hte, hsw, hex⟩ := hall
    have hmax : (graphToFinDigraph ((List.range m).foldl (inSplitStepPair base1)
        (N₁, Γ₁)).1).maxInDeg ≤ 2 := by
      refine Finset.sup_le fun v hv => ?_
      have h0 : (graphToFinDigraph ((List.range m).foldl (inSplitStepPair base1)
          (N₁, Γ₁)).1).inDeg v - 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun w =>
          (graphToFinDigraph ((List.range m).foldl (inSplitStepPair base1) (N₁, Γ₁)).1).inDeg w - 2)
          (fun _ _ => Nat.zero_le _) hv
        change _ ≤ excessInDeg _ at hle
        omega
      omega
    exact ⟨hv1, hv2, ⟨hsteps, hmax⟩, hte, hsw⟩
  intro i hi
  induction i with
  | zero =>
    simp only [List.take_zero, List.foldl_nil, Nat.add_zero]
    exact ⟨hNv, hΓv, .refl, hTE, le_rfl, hm_eq ▸ excessInDeg_le_card_arcs D₁⟩
  | succ i ih =>
    obtain ⟨hv1, hv2, hsteps, hte, hsw, hex⟩ := ih (Nat.le_of_succ_le hi)
    have hpre := inSplitAllPair_prefix_bounds N₁ Γ₁ i (Nat.le_of_succ_le hi)
    dsimp only at hpre
    have htake : (List.range m).take (i + 1) = (List.range m).take i ++ [i] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := ((List.range m).take i).foldl (inSplitStepPair base1) (N₁, Γ₁)
    set D := graphToFinDigraph st.1
    set G := graphToFinDigraph st.2
    cases hfind : st.1.distinctVertices.find?
        (fun v => decide (3 ≤ (inNeighborsList st.1 v).length)) with
    | none =>
      have hstep_eq : inSplitStepPair base1 st i = st := by
        unfold inSplitStepPair; dsimp only; rw [hfind]; rfl
      rw [hstep_eq]
      have hex0 : excessInDeg D = 0 := by
        unfold excessInDeg
        refine Finset.sum_eq_zero fun v hv => ?_
        have hmem : v ∈ st.1.distinctVertices :=
          Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp hv)
        have hfalse := List.find?_eq_none.mp hfind v hmem
        simp only [decide_eq_true_eq, not_le, length_inNeighborsList] at hfalse
        change (graphToFinDigraph st.1).inDeg v - 2 = 0
        omega
      refine ⟨hv1, hv2, hsteps, hte, hsw, ?_⟩
      rw [show excessInDeg (graphToFinDigraph st.1) = 0 from hex0]
      omega
    | some v =>
      set ins := inNeighborsList st.1 v
      set u := ins.headD 0
      set w := ins.tail.headD 0
      set x := base1 + i
      set p := (inNeighborsList st.2 v).headD 0
      set N_raw : Graph :=
        { vertices := x :: st.1.distinctVertices
          edges := (u, x) :: (w, x) :: (x, v) ::
            ((distinctArcs st.1).filter fun e => !(e == (u, v)) && !(e == (w, v))) }
      set G_raw : Graph :=
        { vertices := x :: st.2.distinctVertices
          edges := (p, x) :: (x, v) :: ((distinctArcs st.2).filter fun e => !(e == (p, v))) }
      have hstep_eq : inSplitStepPair base1 st i = (N_raw, G_raw) := by
        unfold inSplitStepPair; dsimp only; rw [hfind]; rfl
      rw [hstep_eq]
      have hv_mem : v ∈ D.verts :=
        mem_graphToFinDigraph_verts.mpr
          (Graph.mem_distinctVertices.mp (List.mem_of_find?_eq_some hfind))
      have hd3 : 3 ≤ D.inDeg v := by
        have h1 := List.find?_some hfind
        simp only [decide_eq_true_eq, length_inNeighborsList] at h1
        exact h1
      have hins_len : 3 ≤ ins.length := by rw [length_inNeighborsList]; exact hd3
      have huw_props : (u, v) ∈ D.arcs ∧ (w, v) ∈ D.arcs ∧ u ≠ w := by
        have hnd : ins.Nodup := nodup_inNeighborsList st.1 v
        cases hins : ins with
        | nil => simp [hins] at hins_len
        | cons a tl =>
          cases htl : tl with
          | nil => simp [hins, htl] at hins_len
          | cons b tl' =>
            have hu_eq : u = a := by simp [u, hins]
            have hw_eq : w = b := by simp [w, hins, htl]
            rw [hins, htl, List.nodup_cons] at hnd
            refine ⟨?_, ?_, ?_⟩
            · rw [hu_eq]
              exact mem_inNeighbors.mp (mem_inNeighborsList.mp
                (by change a ∈ ins; rw [hins]; exact List.mem_cons_self))
            · rw [hw_eq]
              exact mem_inNeighbors.mp (mem_inNeighborsList.mp (by
                change b ∈ ins; rw [hins, htl]; exact List.mem_cons_of_mem _ List.mem_cons_self))
            · rw [hu_eq, hw_eq]; exact fun h => hnd.1 (h ▸ List.mem_cons_self)
      obtain ⟨huv, hwv, huw⟩ := huw_props
      have hx_fresh : x ∉ D.verts := fun hx => by
        have := hpre.2.2.2.2.1 x (mem_graphToFinDigraph_verts.mp hx)
        dsimp only [x] at this; omega
      have hvG : v ∈ G.verts := hte.verts_eq.symm ▸ hv_mem
      have hv_ne_r : v ≠ G.root hte.isOutTree.isRooted := fun hr => by
        have hst := hte.arc_strictReaches (u, v) huv
        rw [hr] at hst
        exact hte.isOutTree.isDAG.not_reaches_of_strictReaches hst
          (hte.isOutTree.isDAG.root_reaches hte.isOutTree.isRooted hst.reaches.src_mem)
      have hpv : (p, v) ∈ G.arcs := by
        have hp_arc := hte.isOutTree.parent_arc hvG hv_ne_r
        have hmem_p : hte.isOutTree.parent hvG hv_ne_r ∈ inNeighborsList st.2 v :=
          mem_inNeighborsList.mpr (mem_inNeighbors.mpr hp_arc)
        cases hinG : inNeighborsList st.2 v with
        | nil => rw [hinG] at hmem_p; simp at hmem_p
        | cons a tl =>
          have ha : (a, v) ∈ G.arcs :=
            mem_inNeighbors.mp (mem_inNeighborsList.mp (hinG ▸ List.mem_cons_self))
          have hp_eq : p = a := by simp [p, hinG]
          rw [hp_eq]; exact ha
      have hN'_val : IsValidDigraph N_raw := by
        intro e he
        rcases List.mem_cons.mp he with rfl | h1
        · exact ⟨List.mem_cons_of_mem _ (Graph.mem_distinctVertices.mpr
              (mem_graphToFinDigraph_verts.mp (D.fst_mem_verts huv))),
            List.mem_cons_self,
            fun h => hx_fresh (by dsimp only at h; exact h ▸ D.fst_mem_verts huv)⟩
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact ⟨List.mem_cons_of_mem _ (Graph.mem_distinctVertices.mpr
                (mem_graphToFinDigraph_verts.mp (D.fst_mem_verts hwv))),
              List.mem_cons_self,
              fun h => hx_fresh (by dsimp only at h; exact h ▸ D.fst_mem_verts hwv)⟩
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact ⟨List.mem_cons_self,
                List.mem_cons_of_mem _ (Graph.mem_distinctVertices.mpr
                  (mem_graphToFinDigraph_verts.mp hv_mem)),
                fun h => hx_fresh (by dsimp only at h; exact h ▸ hv_mem)⟩
            · have hA := mem_distinctArcs.mp (List.mem_filter.mp h3).1
              exact ⟨List.mem_cons_of_mem _ (Graph.mem_distinctVertices.mpr
                  (mem_graphToFinDigraph_verts.mp (D.fst_mem_verts hA))),
                List.mem_cons_of_mem _ (Graph.mem_distinctVertices.mpr
                  (mem_graphToFinDigraph_verts.mp (D.snd_mem_verts hA))),
                D.loopless hA⟩
      have hxG : x ∉ G.verts := fun h => hx_fresh (hte.verts_eq ▸ h)
      have hG'_val : IsValidDigraph G_raw := by
        intro e he
        rcases List.mem_cons.mp he with rfl | h1
        · exact ⟨List.mem_cons_of_mem _ (Graph.mem_distinctVertices.mpr
              (mem_graphToFinDigraph_verts.mp (G.fst_mem_verts hpv))),
            List.mem_cons_self, fun h => hxG (by dsimp only at h; exact h ▸ G.fst_mem_verts hpv)⟩
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact ⟨List.mem_cons_self,
              List.mem_cons_of_mem _ (Graph.mem_distinctVertices.mpr
                (mem_graphToFinDigraph_verts.mp hvG)),
              fun h => hxG (by dsimp only at h; exact h ▸ hvG)⟩
          · have hA := mem_distinctArcs.mp (List.mem_filter.mp h2).1
            exact ⟨List.mem_cons_of_mem _ (Graph.mem_distinctVertices.mpr
                (mem_graphToFinDigraph_verts.mp (G.fst_mem_verts hA))),
              List.mem_cons_of_mem _ (Graph.mem_distinctVertices.mpr
                (mem_graphToFinDigraph_verts.mp (G.snd_mem_verts hA))),
              G.loopless hA⟩
      have hN'_v : (graphToFinDigraph N_raw).verts = insert x D.verts := by
        ext z
        simp only [N_raw, D, mem_graphToFinDigraph_verts, List.mem_cons,
          Graph.mem_distinctVertices, Finset.mem_insert]
      have hN'_a : (graphToFinDigraph N_raw).arcs =
          insert (u, x) (insert (w, x) (insert (x, v) ((D.arcs.erase (u, v)).erase (w, v)))) := by
        ext e
        rw [mem_graphToFinDigraph_arcs_of_valid hN'_val]
        simp only [N_raw, D, List.mem_cons, List.mem_filter, mem_distinctArcs, Bool.and_eq_true,
          Bool.not_eq_true', beq_eq_false_iff_ne, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | rfl | ⟨he, h1, h2⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, he⟩))
        · rintro (rfl | rfl | rfl | ⟨h2, h1, he⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr ⟨he, h1, h2⟩))
      have hG'_eq : graphToFinDigraph G_raw = subdivArc G p v x hpv hxG := by
        apply FinDigraph.ext
        · ext z
          rw [subdivArc_verts]
          simp only [G_raw, G, mem_graphToFinDigraph_verts, List.mem_cons,
            Graph.mem_distinctVertices, Finset.mem_insert]
        · ext e
          rw [mem_graphToFinDigraph_arcs_of_valid hG'_val, subdivArc_arcs]
          simp only [G_raw, G, List.mem_cons, List.mem_filter, mem_distinctArcs,
            Bool.not_eq_true', beq_eq_false_iff_ne, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | ⟨he, h1⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨h1, he⟩)
          · rintro (rfl | rfl | ⟨h1, he⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨he, h1⟩)
      have hstep : IsInSplitStep D (graphToFinDigraph N_raw) :=
        ⟨v, u, w, x, hv_mem, hd3, huv, hwv, huw, hx_fresh, hN'_v, hN'_a⟩
      have hsub := isTreeExtension_inSplit_subdivArc hte hv_mem hd3 huv hwv huw hx_fresh hN'_v
        hN'_a hpv
      dsimp only at hsub
      rw [← hG'_eq] at hsub
      obtain ⟨hinx, _, hinv, _, hother, _, _⟩ :=
        IsInSplitStep.preserves hv_mem hd3 huv hwv huw hx_fresh hN'_v hN'_a
      have hex_dec : excessInDeg (graphToFinDigraph N_raw) + 1 = excessInDeg D := by
        unfold excessInDeg
        rw [hN'_v, Finset.sum_insert hx_fresh, hinx, Nat.sub_self, Nat.zero_add]
        have hsum1 := Finset.add_sum_erase D.verts
          (fun z => (graphToFinDigraph N_raw).inDeg z - 2) hv_mem
        have hsum2 := Finset.add_sum_erase D.verts (fun z => D.inDeg z - 2) hv_mem
        have hcongr : ∑ z ∈ D.verts.erase v, ((graphToFinDigraph N_raw).inDeg z - 2) =
            ∑ z ∈ D.verts.erase v, (D.inDeg z - 2) :=
          Finset.sum_congr rfl fun z hz => by
            obtain ⟨hzv, hzD⟩ := Finset.mem_erase.mp hz
            rw [(hother z hzD hzv).1]
        rw [← hsum1, ← hsum2, hcongr]; omega
      refine ⟨hN'_val, hG'_val, hsteps.tail hstep, hsub.1, hsub.2.trans hsw, ?_⟩
      dsimp only
      omega

end Papers.arxiv_2511_20771
