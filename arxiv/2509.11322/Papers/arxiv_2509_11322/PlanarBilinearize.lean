module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.PlanarFanIn
public import Papers.arxiv_2509_11322.PlanarBilinearBoxEval
public import Papers.arxiv_2509_11322.PlanarBilinearPorts
public import Papers.arxiv_2509_11322.Planarization

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Bilinearization (`Lemma lemma:bil`)

This module formalizes `Lemma lemma:bil` (`planar-circuit.tex:16-54`): any fan-in-2 planar
arithmetic circuit `Φ` of size `s` computing a bilinear form `yᵀ M x` can be transformed into a
fan-in-2 planar bilinear circuit `Ψ` of size `≤ 3000 * s` computing `yᵀ M x`, preserving
`IsReadOnce`.

The construction first reduces fan-out to `≤ 2` (`fan_in_out_two_of_isFanInTwo`, size `≤ 3 * s`)
and then replaces every gate by an `18 × 52` (`936`-gate, `3 * 936 = 2808 ≤ 3000`) triangular-grid
bilinear disk gadget (`PlanarBilinearBox`, `PlanarBilinearBoxEval`) embedded via
`isPlanarGraph_ribbonInflate`.

## Main results

* `planarBilinearCircuit_of_planar`: converts any fan-in-2 planar circuit computing `bilinearForm M`
  into a fan-in-2 planar bilinear circuit of size `≤ 3000 * Φ.size` preserving `IsReadOnce`.
* `exists_readOncePlanarCircuit_bilinearForm`: every bilinear form `yᵀ M x` is computable by a
  read-once fan-in-2 planar arithmetic circuit.
* `planarBilinearCircuitSize_le`: `Lemma lemma:bil` (`planar-circuit.tex:16-54`) —
  `C_p^b(yᵀ M x) ≤ 3000 * C_p(yᵀ M x)`.
-/

public section

namespace Papers.arxiv_2509_11322

open Cslib.Complexity
open Cslib.Complexity.Graph
open Cslib.Complexity.Graph.RotationSystem
open MvPolynomial Finset

section PlanarBilinearize

/-! ### 3. Global Bilinearized Planar Circuit Construction and `Lemma lemma:bil` -/

/-- Algebraic invariant for a single non-leaf gate `v` with children `c1, c2` under bilinearization
weights `(al, be, ga)`. -/
private lemma bilinear_step_alg {F : Type*} [CommRing F] {n : ℕ}
    (Φ₁ : ArithCircuit F (Fin n ⊕ Fin n)) (v : Fin Φ₁.size)
    (c1 c2 : Option (Fin Φ₁.size))
    (hc1_mem : ∀ u, c1 = some u → u ∈ Φ₁.inEdges v)
    (hc2_mem : ∀ w, c2 = some w → w ∈ Φ₁.inEdges v)
    (hcover : ∀ u, u ∈ Φ₁.inEdges v → c1 = some u ∨ c2 = some u)
    (hne : ∀ u w, c1 = some u → c2 = some w → u ≠ w)
    (hnot_vc : ¬ ((∃ x, Φ₁.gate v = .var x) ∨ (∃ c, Φ₁.gate v = .const c))) :
    C (match Φ₁.gate v, c1, c2 with
      | .add, some u, _ => Φ₁.wireWeight u v
      | .mul, some u, none => Φ₁.wireWeight u v
      | .mul, some u, some w => Φ₁.wireWeight u v * Φ₁.wireWeight w v * (Φ₁.gatePoly w).coeff 0
      | _, _, _ => 0) * xLinearPart (match c1 with | some u => Φ₁.gatePoly u | none => 0) +
    C (match Φ₁.gate v, c1, c2 with
      | .add, _, some w => Φ₁.wireWeight w v
      | .mul, none, some w => Φ₁.wireWeight w v
      | .mul, some u, some w => Φ₁.wireWeight u v * Φ₁.wireWeight w v * (Φ₁.gatePoly u).coeff 0
      | _, _, _ => 0) * xLinearPart (match c2 with | some w => Φ₁.gatePoly w | none => 0) =
      xLinearPart (Φ₁.gatePoly v) ∧
    C (match Φ₁.gate v, c1, c2 with
      | .add, some u, _ => Φ₁.wireWeight u v
      | .mul, some u, none => Φ₁.wireWeight u v
      | .mul, some u, some w => Φ₁.wireWeight u v * Φ₁.wireWeight w v * (Φ₁.gatePoly w).coeff 0
      | _, _, _ => 0) * yLinearPart (match c1 with | some u => Φ₁.gatePoly u | none => 0) +
    C (match Φ₁.gate v, c1, c2 with
      | .add, _, some w => Φ₁.wireWeight w v
      | .mul, none, some w => Φ₁.wireWeight w v
      | .mul, some u, some w => Φ₁.wireWeight u v * Φ₁.wireWeight w v * (Φ₁.gatePoly u).coeff 0
      | _, _, _ => 0) * yLinearPart (match c2 with | some w => Φ₁.gatePoly w | none => 0) =
      yLinearPart (Φ₁.gatePoly v) ∧
    C (match Φ₁.gate v, c1, c2 with
      | .add, some u, _ => Φ₁.wireWeight u v
      | .mul, some u, none => Φ₁.wireWeight u v
      | .mul, some u, some w => Φ₁.wireWeight u v * Φ₁.wireWeight w v * (Φ₁.gatePoly w).coeff 0
      | _, _, _ => 0) * bilinearPart (match c1 with | some u => Φ₁.gatePoly u | none => 0) +
    C (match Φ₁.gate v, c1, c2 with
      | .add, _, some w => Φ₁.wireWeight w v
      | .mul, none, some w => Φ₁.wireWeight w v
      | .mul, some u, some w => Φ₁.wireWeight u v * Φ₁.wireWeight w v * (Φ₁.gatePoly u).coeff 0
      | _, _, _ => 0) * bilinearPart (match c2 with | some w => Φ₁.gatePoly w | none => 0) +
    C (match Φ₁.gate v, c1, c2 with
      | .mul, some u, some w => Φ₁.wireWeight u v * Φ₁.wireWeight w v
      | _, _, _ => 0) *
      (xLinearPart (match c1 with | some u => Φ₁.gatePoly u | none => 0) *
         yLinearPart (match c2 with | some w => Φ₁.gatePoly w | none => 0) +
       yLinearPart (match c1 with | some u => Φ₁.gatePoly u | none => 0) *
         xLinearPart (match c2 with | some w => Φ₁.gatePoly w | none => 0)) =
      bilinearPart (Φ₁.gatePoly v) := by
  cases c1 with
  | none =>
    cases c2 with
    | none =>
      have hemp : Φ₁.inEdges v = ∅ := by
        ext u; simp only [Finset.notMem_empty, iff_false]
        intro hu; rcases hcover u hu with h | h <;> cases h
      cases hgv : Φ₁.gate v with
      | var x => exact absurd (Or.inl ⟨x, hgv⟩) hnot_vc
      | const c => exact absurd (Or.inr ⟨c, hgv⟩) hnot_vc
      | add =>
        rw [Φ₁.gatePoly_add hgv, hemp, Finset.sum_empty]
        simp [xLinearPart_zero, yLinearPart_zero, bilinearPart_zero]
      | mul =>
        rw [Φ₁.gatePoly_mul hgv, hemp, Finset.prod_empty, ← map_one C,
          xLinearPart_C, yLinearPart_C, bilinearPart_C]
        simp [xLinearPart_zero, yLinearPart_zero, bilinearPart_zero]
    | some w =>
      have hset : Φ₁.inEdges v = {w} := by
        ext u; simp only [Finset.mem_singleton]
        constructor
        · intro hu; rcases hcover u hu with h | h
          · cases h
          · exact Option.some.inj h.symm
        · intro h; subst h; exact hc2_mem u rfl
      cases hgv : Φ₁.gate v with
      | var x => exact absurd (Or.inl ⟨x, hgv⟩) hnot_vc
      | const c => exact absurd (Or.inr ⟨c, hgv⟩) hnot_vc
      | add =>
        rw [Φ₁.gatePoly_add hgv, hset, Finset.sum_singleton]
        simp [xLinearPart_C_mul, yLinearPart_C_mul, bilinearPart_C_mul,
          xLinearPart_zero, yLinearPart_zero, bilinearPart_zero]
      | mul =>
        rw [Φ₁.gatePoly_mul hgv, hset, Finset.prod_singleton]
        simp [xLinearPart_C_mul, yLinearPart_C_mul, bilinearPart_C_mul,
          xLinearPart_zero, yLinearPart_zero, bilinearPart_zero]
  | some u =>
    cases c2 with
    | none =>
      have hset : Φ₁.inEdges v = {u} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx; rcases hcover x hx with h | h
          · exact Option.some.inj h.symm
          · cases h
        · intro h; subst h; exact hc1_mem x rfl
      cases hgv : Φ₁.gate v with
      | var x => exact absurd (Or.inl ⟨x, hgv⟩) hnot_vc
      | const c => exact absurd (Or.inr ⟨c, hgv⟩) hnot_vc
      | add =>
        rw [Φ₁.gatePoly_add hgv, hset, Finset.sum_singleton]
        simp [xLinearPart_C_mul, yLinearPart_C_mul, bilinearPart_C_mul,
          xLinearPart_zero, yLinearPart_zero, bilinearPart_zero]
      | mul =>
        rw [Φ₁.gatePoly_mul hgv, hset, Finset.prod_singleton]
        simp [xLinearPart_C_mul, yLinearPart_C_mul, bilinearPart_C_mul,
          xLinearPart_zero, yLinearPart_zero, bilinearPart_zero]
    | some w =>
      have huw : u ≠ w := hne u w rfl rfl
      have hset : Φ₁.inEdges v = {u, w} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx; rcases hcover x hx with h | h
          · left; exact Option.some.inj h.symm
          · right; exact Option.some.inj h.symm
        · rintro (h | h) <;> subst h
          · exact hc1_mem x rfl
          · exact hc2_mem x rfl
      cases hgv : Φ₁.gate v with
      | var x => exact absurd (Or.inl ⟨x, hgv⟩) hnot_vc
      | const c => exact absurd (Or.inr ⟨c, hgv⟩) hnot_vc
      | add =>
        rw [Φ₁.gatePoly_add hgv, hset, Finset.sum_pair huw]
        simp [xLinearPart_add, yLinearPart_add, bilinearPart_add,
          xLinearPart_C_mul, yLinearPart_C_mul, bilinearPart_C_mul]
      | mul =>
        rw [Φ₁.gatePoly_mul hgv, hset, Finset.prod_pair huw]
        have hprod : (C (Φ₁.wireWeight u v) * Φ₁.gatePoly u) *
            (C (Φ₁.wireWeight w v) * Φ₁.gatePoly w) =
            C (Φ₁.wireWeight u v * Φ₁.wireWeight w v) *
              (Φ₁.gatePoly u * Φ₁.gatePoly w) := by
          rw [map_mul]; ring
        rw [hprod]
        refine ⟨?_, ?_, ?_⟩
        · rw [xLinearPart_C_mul, xLinearPart_mul]; simp only [map_mul]; ring
        · rw [yLinearPart_C_mul, yLinearPart_mul]; simp only [map_mul]; ring
        · rw [bilinearPart_C_mul, bilinearPart_mul]; simp only [map_mul]; ring

/-- **Planar Bilinearization (`Lemma lemma:bil`, `planar-circuit.tex:16-54`)**: every fan-in-2
planar arithmetic circuit `Φ` computing a bilinear form `bilinearForm M` can be converted into a
fan-in-2 planar bilinear circuit `Ψ` of size `≤ 3000 * Φ.size` computing `bilinearForm M`,
preserving `IsReadOnce`. -/
theorem planarBilinearCircuit_of_planar {F : Type*} [CommRing F] {n : ℕ}
    (Φ : ArithCircuit F (Fin n ⊕ Fin n)) (hfi : Φ.IsFanInTwo) (hP : Φ.IsPlanar)
    {M : Matrix (Fin n) (Fin n) F} (hcomp : Φ.Computes (bilinearForm M)) :
    ∃ Ψ : ArithCircuit F (Fin n ⊕ Fin n),
      Ψ.size ≤ 3000 * Φ.size ∧
      Ψ.IsFanInTwo ∧
      Ψ.IsPlanar ∧
      Ψ.IsBilinearCircuit ∧
      (Φ.IsReadOnce → Ψ.IsReadOnce) ∧
      Ψ.Computes (bilinearForm M) := by
  classical
  obtain ⟨Φ₁, emb₁, hsz₁, hfio₁, hP₁, hro₁, hpoly₁⟩ := fan_in_out_two_of_isFanInTwo Φ hfi hP
  obtain ⟨o₀, ho₀⟩ := (Φ.computes_iff _).mp hcomp
  let o₁ : Fin Φ₁.size := emb₁ o₀
  have ho₁ : Φ₁.gatePoly o₁ = bilinearForm M := (hpoly₁ o₀).trans ho₀
  obtain ⟨r, hr⟩ := (isPlanarGraph_iff_exists_rotationSystem Φ₁.underlyingGraph).mp
    (Φ₁.isPlanar_iff.mp hP₁)
  have hcls := fun v : Fin Φ₁.size => classify_vertex_ports Φ₁ hfio₁ r v
  choose deg arm mode portOf harm_inj harm_fib harm_rot hport_mono hmode_leaf hdir using hcls
  let LG := toListedGraph Φ₁.underlyingGraph
  have hrev_dart : ∀ (v : Fin Φ₁.size) (iv : Fin (deg v)),
      ∃ (u : Fin Φ₁.size) (iu : Fin (deg u)),
        (arm u iu).reverse = arm v iv ∧ u.val = (arm v iv).reverse.vertex := by
    intro v iv
    have hmem : (arm v iv).reverse.vertex ∈ LG.vertices := by
      apply toListedGraph_endpoints_declared
      rcases h : arm v iv with ⟨⟨idx, hidx⟩, b⟩
      refine List.mem_flatMap.mpr ⟨LG.edges[idx], List.getElem_mem hidx, ?_⟩
      cases b
      · have hrev : (Dart.reverse (G := LG) (⟨idx, hidx⟩, false)).vertex = (LG.edges[idx]).2 :=
          bilDart_vertex_true idx hidx
        simp [hrev]
      · have hrev : (Dart.reverse (G := LG) (⟨idx, hidx⟩, true)).vertex = (LG.edges[idx]).1 :=
          bilDart_vertex_false idx hidx
        simp [hrev]
    have hu_lt : (arm v iv).reverse.vertex < Φ₁.size := (mem_toListedGraph_vertices _ _).mp hmem
    let u : Fin Φ₁.size := ⟨(arm v iv).reverse.vertex, hu_lt⟩
    obtain ⟨iu, hiu⟩ := (harm_fib u (arm v iv).reverse).mp rfl
    refine ⟨u, iu, ?_, rfl⟩
    rw [← hiu, Dart.reverse_reverse]
  let inSrc (v : Fin Φ₁.size) (port : Fin 4) : Option (Σ u : Fin Φ₁.size, Fin (deg u)) :=
    if h : ∃ iv : Fin (deg v), portOf v iv = port ∧ (arm v iv).reverse.vertex < v.val then
      let iv := h.choose
      let u := (hrev_dart v iv).choose
      let iu := (hrev_dart v iv).choose_spec.choose
      some ⟨u, iu⟩
    else none
  let inPort2 (v : Fin Φ₁.size) : Fin 4 := if mode v = .caseB then 0 else 3
  let childOf (v : Fin Φ₁.size) (port : Fin 4) : Option (Fin Φ₁.size) :=
    (inSrc v port).map Sigma.fst
  have hchild_mem : ∀ (v : Fin Φ₁.size) (port : Fin 4) (u : Fin Φ₁.size),
      childOf v port = some u → u ∈ Φ₁.inEdges v := by
    intro v port u hu
    dsimp only [childOf, inSrc] at hu
    split_ifs at hu with hex
    · simp only [Option.map_some, Option.some.injEq] at hu
      have hspec := (hrev_dart v hex.choose).choose_spec.choose_spec
      have huval : u.val = (arm v hex.choose).reverse.vertex := hu ▸ hspec.2
      obtain ⟨hu_lt, hmem⟩ := bilDart_in_adj Φ₁
        ((harm_fib v _).mpr ⟨hex.choose, rfl⟩) hex.choose_spec.2
      have hueq : u = ⟨(arm v hex.choose).reverse.vertex, hu_lt⟩ := Fin.ext huval
      exact hueq ▸ hmem
    · cases hu
  have hinEdges_cover : ∀ (v : Fin Φ₁.size) (u : Fin Φ₁.size),
      u ∈ Φ₁.inEdges v → childOf v 2 = some u ∨ childOf v (inPort2 v) = some u := by
    intro v u huv
    have hlt : u < v := Φ₁.acyclic v u huv
    have hadj : Φ₁.underlyingGraph.Adj u v := Φ₁.underlyingGraph_adj_iff.mpr (Or.inl huv)
    have hmem : (u.val, v.val) ∈ LG.edges :=
      (mem_toListedGraph_edges Φ₁.underlyingGraph _).mpr ⟨u.isLt, v.isLt, Fin.lt_def.mp hlt, hadj⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    let d : Dart LG := (⟨idx, hidx⟩, true)
    have hdv : d.vertex = v.val := by rw [bilDart_vertex_true, hget]
    have hdrv : d.reverse.vertex = u.val := by
      change Dart.vertex (G := LG) (⟨idx, hidx⟩, false) = u.val
      rw [bilDart_vertex_false, hget]
    obtain ⟨iv, hiv⟩ := (harm_fib v d).mp hdv
    have hlt_iv : (arm v iv).reverse.vertex < v.val := by
      rw [← hiv, hdrv]; exact Fin.lt_def.mp hlt
    have hport := (hdir v iv).1.mp hlt_iv
    have hshow : ∀ p, portOf v iv = p → childOf v p = some u := fun p hp => by
      have hex : ∃ iv' : Fin (deg v), portOf v iv' = p ∧ (arm v iv').reverse.vertex < v.val :=
        ⟨iv, hp, hlt_iv⟩
      dsimp only [childOf, inSrc]
      rw [dite_eq_left hex, Option.map_some]
      have hch : hex.choose = iv := (hport_mono v).injective (hex.choose_spec.1.trans hp.symm)
      congr 1; apply Fin.ext
      have hs := (hrev_dart v hex.choose).choose_spec.choose_spec.2
      rw [hs, hch, ← hiv, hdrv]
    rcases hport with ⟨hmA, h2 | h3⟩ | ⟨hmB, h0 | h2⟩
    · left; exact hshow 2 h2
    · right; exact hshow (inPort2 v) (by simp [inPort2, hmA, h3])
    · right; exact hshow (inPort2 v) (by simp [inPort2, hmB, h0])
    · left; exact hshow 2 h2
  have hchild_ne : ∀ v : Fin Φ₁.size, ∀ u₁ u₂,
      childOf v 2 = some u₁ → childOf v (inPort2 v) = some u₂ → u₁ ≠ u₂ := by
    intro v u₁ u₂ h1 h2 heq
    subst heq
    have hpne : (2 : Fin 4) ≠ inPort2 v := by dsimp only [inPort2]; split_ifs <;> decide
    dsimp only [childOf, inSrc] at h1 h2
    split_ifs at h1 with hex1
    · split_ifs at h2 with hex2
      · simp only [Option.map_some, Option.some.injEq] at h1 h2
        have hv1 : u₁.val = (arm v hex1.choose).reverse.vertex :=
          h1 ▸ (hrev_dart v hex1.choose).choose_spec.choose_spec.2
        have hv2 : u₁.val = (arm v hex2.choose).reverse.vertex :=
          h2 ▸ (hrev_dart v hex2.choose).choose_spec.choose_spec.2
        have hdeq : arm v hex1.choose = arm v hex2.choose :=
          bilDart_eq_of_vertex_and_rev Φ₁
            (((harm_fib v _).mpr ⟨hex1.choose, rfl⟩).trans
              ((harm_fib v _).mpr ⟨hex2.choose, rfl⟩).symm)
            (hv1.symm.trans hv2)
        have hch := harm_inj v hdeq
        exact hpne (hex1.choose_spec.1.symm.trans (hch ▸ hex2.choose_spec.1))
      · cases h2
    · cases h1
  let al (v : Fin Φ₁.size) : F :=
    match Φ₁.gate v, childOf v 2, childOf v (inPort2 v) with
    | .add, some u, _ => Φ₁.wireWeight u v
    | .mul, some u, none => Φ₁.wireWeight u v
    | .mul, some u, some w => (Φ₁.wireWeight u v * Φ₁.wireWeight w v) * (Φ₁.gatePoly w).coeff 0
    | _, _, _ => 0
  let be (v : Fin Φ₁.size) : F :=
    match Φ₁.gate v, childOf v 2, childOf v (inPort2 v) with
    | .add, _, some w => Φ₁.wireWeight w v
    | .mul, none, some w => Φ₁.wireWeight w v
    | .mul, some u, some w => (Φ₁.wireWeight u v * Φ₁.wireWeight w v) * (Φ₁.gatePoly u).coeff 0
    | _, _, _ => 0
  let ga (v : Fin Φ₁.size) : F :=
    match Φ₁.gate v, childOf v 2, childOf v (inPort2 v) with
    | .mul, some u, some w => Φ₁.wireWeight u v * Φ₁.wireWeight w v
    | _, _, _ => 0
  let bpOf (v : Fin Φ₁.size) : Fin (18 * 52) → CellSpec :=
    match mode v with
    | .leaf =>
        match Φ₁.gate v with
        | .var (.inl _) => bpL true false
        | .var (.inr _) => bpL false true
        | _ => bpL false false
    | .caseA => bpA
    | .caseB => bpB
  let rkOf (v : Fin Φ₁.size) : Fin (18 * 52) → ℕ :=
    match mode v with
    | .caseB => rankB
    | _ => rankA
  have hrk_lt : ∀ v p, rkOf v p < 200000 := fun v p => by
    dsimp only [rkOf]
    cases mode v
    · exact rankA_lt p
    · exact rankA_lt p
    · exact rankB_lt p
  let gKey (q : Fin Φ₁.size × Fin (18 * 52)) : ℕ :=
    (q.1.val * 200000 + rkOf q.1 q.2) * (18 * 52) + q.2.val
  have hgKey_inj : Function.Injective gKey := by
    intro ⟨v1, p1⟩ ⟨v2, p2⟩ h
    dsimp only [gKey] at h
    have h1 := hrk_lt v1 p1; have h2 := hrk_lt v2 p2
    have hp1 := p1.isLt; have hp2 := p2.isLt
    have hp : p1.val = p2.val := by omega
    have hv : v1.val = v2.val := by omega
    exact Prod.ext (Fin.ext hv) (Fin.ext hp)
  let ordG : LinearOrder (Fin Φ₁.size × Fin (18 * 52)) := LinearOrder.lift' gKey hgKey_inj
  have hcardG : Fintype.card (Fin Φ₁.size × Fin (18 * 52)) = Φ₁.size * (18 * 52) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  let iso_ord := @Fintype.orderIsoFinOfCardEq (Fin Φ₁.size × Fin (18 * 52)) ordG _ _ hcardG
  let iso : Fin (Φ₁.size * (18 * 52)) ≃ Fin Φ₁.size × Fin (18 * 52) := iso_ord.toEquiv
  have hlt_iso : ∀ a b : Fin (Φ₁.size * (18 * 52)), a < b ↔ gKey (iso a) < gKey (iso b) :=
    fun a b => (@OrderIso.lt_iff_lt _ _ _ ordG.toPreorder iso_ord a b).symm
  let gateOf (v : Fin Φ₁.size) (p : Fin (18 * 52)) : Fin (Φ₁.size * (18 * 52)) := iso.symm (v, p)
  have hgate_lt_intra : ∀ (v : Fin Φ₁.size) (p q : Fin (18 * 52)),
      rkOf v p < rkOf v q → gateOf v p < gateOf v q := fun v p q hlt => by
    rw [hlt_iso, iso.apply_symm_apply, iso.apply_symm_apply]
    dsimp only [gKey]; have := p.isLt; omega
  have hgate_lt_inter : ∀ (u v : Fin Φ₁.size) (p q : Fin (18 * 52)),
      u < v → gateOf u p < gateOf v q := fun u v p q hlt => by
    rw [hlt_iso, iso.apply_symm_apply, iso.apply_symm_apply]
    dsimp only [gKey]; have := Fin.lt_def.mp hlt; have := hrk_lt u p; have := p.isLt; omega
  have hbp_valid : ∀ v p, cellValid (bpOf v) (rkOf v)
      (match mode v with | .leaf => [] | .caseA => [2, 3] | .caseB => [0, 2])
      (decide (mode v = .leaf)) p = true := by
    intro v p
    dsimp only [bpOf, rkOf]
    cases hm : mode v
    · cases Φ₁.gate v with
      | var z => cases z <;> exact bpL_valid _ _ p
      | const _ => exact bpL_valid false false p
      | add => exact bpL_valid false false p
      | mul => exact bpL_valid false false p
    · exact bpA_valid p
    · exact bpB_valid p
  let Ψ : ArithCircuit F (Fin n ⊕ Fin n) :=
    { size := Φ₁.size * (18 * 52)
      gate := fun z =>
        let vp := iso z
        match bpOf vp.1 vp.2 with
        | .empty => .const 0
        | .extIn port _ =>
            match inSrc vp.1 port with
            | some _ => .add
            | none => .const 0
        | .leafX =>
            match Φ₁.gate vp.1 with
            | .var (.inl j) => .var (.inl j)
            | _ => .const 0
        | .leafY =>
            match Φ₁.gate vp.1 with
            | .var (.inr i) => .var (.inr i)
            | _ => .const 0
        | .copy _ => .add
        | .add _ _ _ _ => .add
        | .mul _ _ => .mul
      inEdges := fun z =>
        let vp := iso z
        match bpOf vp.1 vp.2 with
        | .empty => ∅
        | .extIn port lane =>
            match inSrc vp.1 port with
            | some ⟨u, iu⟩ => {gateOf u (portPt (portOf u iu) (Fin.rev lane))}
            | none => ∅
        | .leafX => ∅
        | .leafY => ∅
        | .copy s => {gateOf vp.1 s}
        | .add s1 s2 _ _ => {gateOf vp.1 s1, gateOf vp.1 s2}
        | .mul s1 s2 => {gateOf vp.1 s1, gateOf vp.1 s2}
      wireWeight := fun x z =>
        let vp := iso z
        match bpOf vp.1 vp.2 with
        | .add s1 s2 w1 w2 =>
            if x = gateOf vp.1 s1 then w1.eval (al vp.1) (be vp.1) (ga vp.1)
            else if x = gateOf vp.1 s2 then w2.eval (al vp.1) (be vp.1) (ga vp.1)
            else 1
        | .mul s1 _ => if x = gateOf vp.1 s1 then ga vp.1 else 1
        | _ => 1
      acyclic := fun z x hx => by
        rcases hvp : iso z with ⟨v, p⟩
        have hzeq : z = gateOf v p := iso.injective (hvp.trans (iso.apply_symm_apply _).symm)
        have hval := hbp_valid v p
        dsimp only at hx; rw [hvp] at hx; dsimp only at hx
        cases hbp : bpOf v p with
        | empty => rw [hbp] at hx; exact (Finset.notMem_empty _ hx).elim
        | leafX => rw [hbp] at hx; exact (Finset.notMem_empty _ hx).elim
        | leafY => rw [hbp] at hx; exact (Finset.notMem_empty _ hx).elim
        | extIn port lane =>
          rw [hbp] at hx; dsimp only at hx
          cases hs : inSrc v port with
          | none => rw [hs] at hx; exact (Finset.notMem_empty _ hx).elim
          | some ui =>
            rw [hs] at hx; dsimp only at hx
            rcases ui with ⟨u, iu⟩
            rw [Finset.mem_singleton.mp hx, hzeq]
            have hu_mem : u ∈ Φ₁.inEdges v := hchild_mem v port u (by simp [childOf, hs])
            exact hgate_lt_inter u v _ p (Φ₁.acyclic v u hu_mem)
        | copy s =>
          rw [hbp] at hx; dsimp only at hx
          have hrk : rkOf v s < rkOf v p := (cellValid_of_copy hval hbp).2
          rw [Finset.mem_singleton.mp hx, hzeq]
          exact hgate_lt_intra v s p hrk
        | add s1 s2 w1 w2 =>
          rw [hbp] at hx; dsimp only at hx
          have ⟨_, _, _, hrk1, hrk2⟩ := cellValid_of_add hval hbp
          rw [hzeq]
          rcases Finset.mem_insert.mp hx with rfl | h2
          · exact hgate_lt_intra v s1 p hrk1
          · rw [Finset.mem_singleton.mp h2]; exact hgate_lt_intra v s2 p hrk2
        | mul s1 s2 =>
          rw [hbp] at hx; dsimp only at hx
          have ⟨_, _, _, hrk1, hrk2⟩ := cellValid_of_mul hval hbp
          rw [hzeq]
          rcases Finset.mem_insert.mp hx with rfl | h2
          · exact hgate_lt_intra v s1 p hrk1
          · rw [Finset.mem_singleton.mp h2]; exact hgate_lt_intra v s2 p hrk2
      input_inEdges_empty := fun z hz => by
        rcases hvp : iso z with ⟨v, p⟩
        rw [hvp] at hz
        dsimp only at hz ⊢
        cases hbp : bpOf v p with
        | empty => rfl
        | leafX => rfl
        | leafY => rfl
        | extIn port lane =>
          rw [hbp] at hz; dsimp only at hz
          cases hs : inSrc v port with
          | none => simp [hs]
          | some ui => rw [hs] at hz; dsimp only at hz; rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        | copy s => rw [hbp] at hz; dsimp only at hz; rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        | add s1 s2 w1 w2 =>
          rw [hbp] at hz; dsimp only at hz; rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        | mul s1 s2 =>
          rw [hbp] at hz; dsimp only at hz; rcases hz with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h }
  have hΨ_inEdges_mul : ∀ v p s1 s2, bpOf v p = .mul s1 s2 →
      Ψ.inEdges (gateOf v p) = {gateOf v s1, gateOf v s2} := by
    intro v p s1 s2 h
    dsimp only [Ψ, gateOf]; rw [iso.apply_symm_apply]; dsimp only; rw [h]
  have hΨ_size : Ψ.size ≤ 3000 * Φ.size := by
    change Φ₁.size * (18 * 52) ≤ 3000 * Φ.size; omega
  have hΨ_fi : Ψ.IsFanInTwo := (Ψ.isFanInTwo_iff).mpr fun z => by
    dsimp only [Ψ]
    cases bpOf (iso z).1 (iso z).2 with
    | empty => simp
    | leafX => simp
    | leafY => simp
    | copy _ => simp
    | add _ _ _ _ => exact Finset.card_le_two
    | mul _ _ => exact Finset.card_le_two
    | extIn port _ => dsimp only; cases inSrc (iso z).1 port <;> simp
  have hΨ_planar : Ψ.IsPlanar := by
    rw [Ψ.isPlanar_iff]
    let slot : ∀ v : Fin Φ₁.size, Fin (deg v) → Fin 3 → Fin (2 * (18 - 1) + 2 * (52 - 1)) :=
      fun v i j => portSlot (portOf v i) j
    have hslot_anti : ∀ (v : Fin Φ₁.size) (i₁ i₂ : Fin (deg v)) (j₁ j₂ : Fin 3),
        3 * i₁.val + j₁.val < 3 * i₂.val + j₂.val →
        (slot v i₂ j₂).val < (slot v i₁ j₁).val := by
      intro v i₁ i₂ j₁ j₂ h
      refine portSlot_anti (portOf v i₁) (portOf v i₂) j₁ j₂ ?_
      by_cases hi : i₁.val = i₂.val
      · have : i₁ = i₂ := Fin.ext hi; subst this; omega
      · have hlt : i₁ < i₂ := Fin.lt_def.mpr (by omega)
        have hpm := Fin.lt_def.mp (hport_mono v hlt)
        omega
    have hrib := isPlanarGraph_ribbonInflate Φ₁.underlyingGraph r hr 18 52 (by omega) (by omega)
      deg arm harm_inj harm_fib harm_rot slot hslot_anti
    let emb : Fin Ψ.size ↪ Fin (Φ₁.size * (18 * 52)) :=
      ⟨fun z => finProdFinEquiv (iso z),
        fun a b hab => iso.injective (finProdFinEquiv.injective hab)⟩
    refine isPlanarGraph_of_emb emb (fun a b hab => ?_) hrib
    have hne : a ≠ b := Ψ.underlyingGraph.ne_of_adj hab
    rw [ribbonInflateGraph_adj_iff]
    refine ⟨fun h => hne (emb.injective h), ?_⟩
    have hdir_wire : ∀ x y : Fin Ψ.size, x ∈ Ψ.inEdges y →
        let px := iso x; let py := iso y
        (px.1 = py.1 ∧ (triGrid 18 52).Adj px.2 py.2) ∨
        (∃ (iu : Fin (deg px.1)) (iv : Fin (deg py.1)) (j : Fin 3),
          (arm px.1 iu).reverse = arm py.1 iv ∧
          px.2 = triGridPerimPoint 18 52 (by omega) (by omega) (slot px.1 iu j) ∧
          py.2 = triGridPerimPoint 18 52 (by omega) (by omega) (slot py.1 iv (Fin.rev j))) := by
      intro x y hxy
      rcases hy : iso y with ⟨v, p⟩
      have hval := hbp_valid v p
      dsimp only [Ψ] at hxy
      rw [hy] at hxy; dsimp only at hxy
      cases hbp : bpOf v p with
      | empty => rw [hbp] at hxy; exact (Finset.notMem_empty _ hxy).elim
      | leafX => rw [hbp] at hxy; exact (Finset.notMem_empty _ hxy).elim
      | leafY => rw [hbp] at hxy; exact (Finset.notMem_empty _ hxy).elim
      | copy s =>
        rw [hbp] at hxy; dsimp only at hxy
        have hadj := (cellValid_of_copy hval hbp).1
        rw [Finset.mem_singleton.mp hxy]
        left; refine ⟨by simp [gateOf], ?_⟩
        simpa [gateOf, hy] using hadj.symm
      | add s1 s2 w1 w2 =>
        rw [hbp] at hxy; dsimp only at hxy
        have ⟨_, hadj1, hadj2, _, _⟩ := cellValid_of_add hval hbp
        rcases Finset.mem_insert.mp hxy with rfl | h2
        · left; refine ⟨by simp [gateOf], ?_⟩; simpa [gateOf, hy] using hadj1.symm
        · rw [Finset.mem_singleton.mp h2]
          left; refine ⟨by simp [gateOf], ?_⟩; simpa [gateOf, hy] using hadj2.symm
      | mul s1 s2 =>
        rw [hbp] at hxy; dsimp only at hxy
        have ⟨_, hadj1, hadj2, _, _⟩ := cellValid_of_mul hval hbp
        rcases Finset.mem_insert.mp hxy with rfl | h2
        · left; refine ⟨by simp [gateOf], ?_⟩; simpa [gateOf, hy] using hadj1.symm
        · rw [Finset.mem_singleton.mp h2]
          left; refine ⟨by simp [gateOf], ?_⟩; simpa [gateOf, hy] using hadj2.symm
      | extIn port lane =>
        rw [hbp] at hxy; dsimp only at hxy
        have hp_eq : p = portPt port lane := (cellValid_of_extIn hval hbp).2
        cases hs : inSrc v port with
        | none => rw [hs] at hxy; exact (Finset.notMem_empty _ hxy).elim
        | some ui =>
          rw [hs] at hxy; dsimp only at hxy
          rcases ui with ⟨u, iu⟩
          rw [Finset.mem_singleton.mp hxy]
          dsimp only [inSrc] at hs
          split_ifs at hs with hex
          simp only [Option.some.injEq, Sigma.mk.injEq] at hs
          have hu_eq : (hrev_dart v hex.choose).choose = u := hs.1
          have hspec := (hrev_dart v hex.choose).choose_spec.choose_spec
          have hiu_heq : HEq (hrev_dart v hex.choose).choose_spec.choose iu := hs.2
          have hrev_eq : (arm u iu).reverse = arm v hex.choose := by
            cases hu_eq; cases hiu_heq; exact hspec.1
          have hport_eq : portOf v hex.choose = port := hex.choose_spec.1
          right
          have hx_iso : iso (gateOf u (portPt (portOf u iu) (Fin.rev lane))) =
              (u, portPt (portOf u iu) (Fin.rev lane)) := iso.apply_symm_apply _
          rw [hx_iso]; dsimp only
          refine ⟨iu, hex.choose, Fin.rev lane, hrev_eq, ?_, ?_⟩
          · simp only [slot, triGridPerimPoint_portSlot]
          · simp only [slot, Fin.rev_rev, hport_eq, triGridPerimPoint_portSlot, hp_eq]
    have hemb_symm : ∀ z : Fin Ψ.size, finProdFinEquiv.symm (emb z) = iso z := fun z =>
      finProdFinEquiv.symm_apply_apply (iso z)
    rw [Ψ.underlyingGraph_adj_iff] at hab
    rw [hemb_symm a, hemb_symm b]
    rcases hab with h | h
    · exact hdir_wire a b h
    · rcases hdir_wire b a h with ⟨h1, h2⟩ | ⟨iu, iv, j, hrev, hp1, hp2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · refine Or.inr ⟨iv, iu, Fin.rev j, ?_, by simpa using hp2, by simpa using hp1⟩
        rw [← hrev, Dart.reverse_reverse]
  have hΨ_ro : Φ.IsReadOnce → Ψ.IsReadOnce := by
    intro hro
    rw [Ψ.isReadOnce_iff]
    intro x z1 z2 hz1 hz2
    have hro1 := Φ₁.isReadOnce_iff.mp (hro₁ hro)
    have hvar : ∀ z : Fin Ψ.size, Ψ.gate z = .var x →
        Φ₁.gate (iso z).1 = .var x ∧
        (iso z).2 = match x with | .inl _ => bpt 2 40 | .inr _ => bpt 1 40 := by
      intro z hz
      rcases hzp : iso z with ⟨v, p⟩
      have hval := hbp_valid v p
      dsimp only [Ψ] at hz
      rw [hzp] at hz; dsimp only at hz
      cases hbp : bpOf v p with
      | empty => rw [hbp] at hz; cases hz
      | copy _ => rw [hbp] at hz; cases hz
      | add _ _ _ _ => rw [hbp] at hz; cases hz
      | mul _ _ => rw [hbp] at hz; cases hz
      | extIn port _ =>
        rw [hbp] at hz; dsimp only at hz; cases hs : inSrc v port <;> simp [hs] at hz
      | leafX =>
        rw [hbp] at hz; dsimp only at hz
        have hp : p = bpt 2 40 := (cellValid_of_leafX hval hbp).2
        cases hgv : Φ₁.gate v with
        | const _ => rw [hgv] at hz; cases hz
        | add => rw [hgv] at hz; cases hz
        | mul => rw [hgv] at hz; cases hz
        | var w =>
          rw [hgv] at hz
          cases w with
          | inr _ => cases hz
          | inl j => cases hz; exact ⟨rfl, hp⟩
      | leafY =>
        rw [hbp] at hz; dsimp only at hz
        have hp : p = bpt 1 40 := (cellValid_of_leafY hval hbp).2
        cases hgv : Φ₁.gate v with
        | const _ => rw [hgv] at hz; cases hz
        | add => rw [hgv] at hz; cases hz
        | mul => rw [hgv] at hz; cases hz
        | var w =>
          rw [hgv] at hz
          cases w with
          | inl _ => cases hz
          | inr i => cases hz; exact ⟨rfl, hp⟩
    obtain ⟨hv1, hp1⟩ := hvar z1 hz1
    obtain ⟨hv2, hp2⟩ := hvar z2 hz2
    have hveq : (iso z1).1 = (iso z2).1 := hro1 x _ _ hv1 hv2
    exact iso.injective (Prod.ext hveq (hp1.trans hp2.symm))
  have hmain : ∀ k : ℕ, ∀ v : Fin Φ₁.size, v.val < k →
      (∀ port : Fin 4,
        (((mode v = .leaf ∨ mode v = .caseA) ∧ (port = 0 ∨ port = 1)) ∨
         (mode v = .caseB ∧ (port = 1 ∨ port = 3))) →
        Ψ.gatePoly (gateOf v (portPt port 0)) = xLinearPart (Φ₁.gatePoly v) ∧
        Ψ.gatePoly (gateOf v (portPt port 1)) = yLinearPart (Φ₁.gatePoly v) ∧
        Ψ.gatePoly (gateOf v (portPt port 2)) = bilinearPart (Φ₁.gatePoly v)) ∧
      (∀ p : Fin (18 * 52), Ψ.gate (gateOf v p) = .mul →
        ∃ a b : Fin Ψ.size, a ≠ b ∧ Ψ.inEdges (gateOf v p) = {a, b} ∧
          IsXLinearForm (Ψ.gatePoly a) ∧ IsYLinearForm (Ψ.gatePoly b)) := by
    intro k
    induction k with
    | zero => intro v hv; omega
    | succ k ih =>
      intro v hv
      let childPoly (port : Fin 4) : MvPolynomial (Fin n ⊕ Fin n) F :=
        match childOf v port with
        | some u => Φ₁.gatePoly u
        | none => 0
      let inVal (port : Fin 4) (lane : Fin 3) : MvPolynomial (Fin n ⊕ Fin n) F :=
        match lane with
        | 0 => bilinearPart (childPoly port)
        | 1 => yLinearPart (childPoly port)
        | 2 => xLinearPart (childPoly port)
      let xLeaf : MvPolynomial (Fin n ⊕ Fin n) F :=
        match Φ₁.gate v with | .var (.inl j) => X (.inl j) | _ => 0
      let yLeaf : MvPolynomial (Fin n ⊕ Fin n) F :=
        match Φ₁.gate v with | .var (.inr i) => X (.inr i) | _ => 0
      have hbox_eval : BoxEvalAt (bpOf v) (al v) (be v) (ga v) xLeaf yLeaf inVal
          (fun p => Ψ.gatePoly (gateOf v p)) := by
        intro p
        have hval := hbp_valid v p
        cases hbp : bpOf v p with
        | empty =>
          dsimp only
          have hg : Ψ.gate (gateOf v p) = .const 0 := by
            dsimp only [Ψ, gateOf]; simp [hbp]
          rw [Ψ.gatePoly_const hg, map_zero]
        | leafX =>
          dsimp only [xLeaf]
          cases hgv : Φ₁.gate v with
          | var z =>
            cases z with
            | inl j =>
              have hg : Ψ.gate (gateOf v p) = .var (.inl j) := by
                dsimp only [Ψ, gateOf]; simp [hbp, hgv]
              exact Ψ.gatePoly_var hg
            | inr i =>
              have hg : Ψ.gate (gateOf v p) = .const 0 := by
                dsimp only [Ψ, gateOf]; simp [hbp, hgv]
              rw [Ψ.gatePoly_const hg, map_zero]
          | const _ =>
            have hg : Ψ.gate (gateOf v p) = .const 0 := by
              dsimp only [Ψ, gateOf]; simp [hbp, hgv]
            rw [Ψ.gatePoly_const hg, map_zero]
          | add =>
            have hg : Ψ.gate (gateOf v p) = .const 0 := by
              dsimp only [Ψ, gateOf]; simp [hbp, hgv]
            rw [Ψ.gatePoly_const hg, map_zero]
          | mul =>
            have hg : Ψ.gate (gateOf v p) = .const 0 := by
              dsimp only [Ψ, gateOf]; simp [hbp, hgv]
            rw [Ψ.gatePoly_const hg, map_zero]
        | leafY =>
          dsimp only [yLeaf]
          cases hgv : Φ₁.gate v with
          | var z =>
            cases z with
            | inl j =>
              have hg : Ψ.gate (gateOf v p) = .const 0 := by
                dsimp only [Ψ, gateOf]; simp [hbp, hgv]
              rw [Ψ.gatePoly_const hg, map_zero]
            | inr i =>
              have hg : Ψ.gate (gateOf v p) = .var (.inr i) := by
                dsimp only [Ψ, gateOf]; simp [hbp, hgv]
              exact Ψ.gatePoly_var hg
          | const _ =>
            have hg : Ψ.gate (gateOf v p) = .const 0 := by
              dsimp only [Ψ, gateOf]; simp [hbp, hgv]
            rw [Ψ.gatePoly_const hg, map_zero]
          | add =>
            have hg : Ψ.gate (gateOf v p) = .const 0 := by
              dsimp only [Ψ, gateOf]; simp [hbp, hgv]
            rw [Ψ.gatePoly_const hg, map_zero]
          | mul =>
            have hg : Ψ.gate (gateOf v p) = .const 0 := by
              dsimp only [Ψ, gateOf]; simp [hbp, hgv]
            rw [Ψ.gatePoly_const hg, map_zero]
        | copy s =>
          dsimp only
          have hg : Ψ.gate (gateOf v p) = .add := by
            dsimp only [Ψ, gateOf]; simp [hbp]
          have hin : Ψ.inEdges (gateOf v p) = {gateOf v s} := by
            dsimp only [Ψ, gateOf]; simp [hbp]
          have hw : Ψ.wireWeight (gateOf v s) (gateOf v p) = 1 := by
            dsimp only [Ψ, gateOf]; simp [hbp]
          rw [Ψ.gatePoly_add hg, hin, Finset.sum_singleton, hw, map_one, one_mul]
        | add s1 s2 w1 w2 =>
          dsimp only
          have hne : s1 ≠ s2 := (cellValid_of_add hval hbp).1
          have hgne : gateOf v s1 ≠ gateOf v s2 := fun h =>
            hne (Prod.mk.inj (iso.symm.injective h)).2
          have hg : Ψ.gate (gateOf v p) = .add := by
            dsimp only [Ψ, gateOf]; simp [hbp]
          have hin : Ψ.inEdges (gateOf v p) = {gateOf v s1, gateOf v s2} := by
            dsimp only [Ψ, gateOf]; simp [hbp]
          have hw1 : Ψ.wireWeight (gateOf v s1) (gateOf v p) =
              w1.eval (al v) (be v) (ga v) := by
            dsimp only [Ψ, gateOf]; simp [hbp]
          have hw2 : Ψ.wireWeight (gateOf v s2) (gateOf v p) =
              w2.eval (al v) (be v) (ga v) := by
            dsimp only [Ψ, gateOf]; simp [hbp, Ne.symm hne]
          rw [Ψ.gatePoly_add hg, hin, Finset.sum_pair hgne, hw1, hw2]
        | mul s1 s2 =>
          dsimp only
          have hne : s1 ≠ s2 := (cellValid_of_mul hval hbp).1
          have hgne : gateOf v s1 ≠ gateOf v s2 := fun h =>
            hne (Prod.mk.inj (iso.symm.injective h)).2
          have hg : Ψ.gate (gateOf v p) = .mul := by
            dsimp only [Ψ, gateOf]; simp [hbp]
          have hin : Ψ.inEdges (gateOf v p) = {gateOf v s1, gateOf v s2} := by
            dsimp only [Ψ, gateOf]; simp [hbp]
          have hw1 : Ψ.wireWeight (gateOf v s1) (gateOf v p) = ga v := by
            dsimp only [Ψ, gateOf]; simp [hbp]
          have hw2 : Ψ.wireWeight (gateOf v s2) (gateOf v p) = 1 := by
            dsimp only [Ψ, gateOf]; simp [hbp, Ne.symm hne]
          rw [Ψ.gatePoly_mul hg, hin, Finset.prod_pair hgne, hw1, hw2, map_one, one_mul]
        | extIn port lane =>
          dsimp only
          cases hs : inSrc v port with
          | none =>
            have hg : Ψ.gate (gateOf v p) = .const 0 := by
              dsimp only [Ψ, gateOf]; simp [hbp, hs]
            rw [Ψ.gatePoly_const hg, map_zero]
            have hc0 : childPoly port = 0 := by simp [childPoly, childOf, hs]
            fin_cases lane <;>
              simp [inVal, hc0, bilinearPart_zero, yLinearPart_zero, xLinearPart_zero]
          | some ui =>
            rcases ui with ⟨u, iu⟩
            have hu_mem : u ∈ Φ₁.inEdges v := hchild_mem v port u (by simp [childOf, hs])
            have hu_lt : u.val < k := by have := Fin.lt_def.mp (Φ₁.acyclic v u hu_mem); omega
            have hg : Ψ.gate (gateOf v p) = .add := by
              dsimp only [Ψ, gateOf]; simp [hbp, hs]
            have hin : Ψ.inEdges (gateOf v p) =
                {gateOf u (portPt (portOf u iu) (Fin.rev lane))} := by
              dsimp only [Ψ, gateOf]; simp [hbp, hs]
            have hw : Ψ.wireWeight (gateOf u (portPt (portOf u iu) (Fin.rev lane)))
                (gateOf v p) = 1 := by
              dsimp only [Ψ, gateOf]; simp [hbp]
            rw [Ψ.gatePoly_add hg, hin, Finset.sum_singleton, hw, map_one, one_mul]
            have hu_out : u.val < (arm u iu).reverse.vertex := by
              dsimp only [inSrc] at hs
              split_ifs at hs with hex
              simp only [Option.some.injEq, Sigma.mk.injEq] at hs
              have hu_eq : (hrev_dart v hex.choose).choose = u := hs.1
              have hiu_heq : HEq (hrev_dart v hex.choose).choose_spec.choose iu := hs.2
              have hspec := (hrev_dart v hex.choose).choose_spec.choose_spec
              have hrev_eq : (arm u iu).reverse = arm v hex.choose := by
                cases hu_eq; cases hiu_heq; exact hspec.1
              have hdv : (arm v hex.choose).vertex = v.val :=
                (harm_fib v _).mpr ⟨hex.choose, rfl⟩
              rw [hrev_eq, hdv]; exact Fin.lt_def.mp (Φ₁.acyclic v u hu_mem)
            have hup := (ih u hu_lt).1 (portOf u iu) ((hdir u iu).2.mp hu_out)
            have hcp : childPoly port = Φ₁.gatePoly u := by simp [childPoly, childOf, hs]
            fin_cases lane
            · simpa [inVal, hcp] using hup.2.2
            · simpa [inVal, hcp] using hup.2.1
            · simpa [inVal, hcp] using hup.1
      have halg : mode v ≠ .leaf →
          C (al v) * xLinearPart (childPoly 2) +
            C (be v) * xLinearPart (childPoly (inPort2 v)) =
            xLinearPart (Φ₁.gatePoly v) ∧
          C (al v) * yLinearPart (childPoly 2) +
            C (be v) * yLinearPart (childPoly (inPort2 v)) =
            yLinearPart (Φ₁.gatePoly v) ∧
          C (al v) * bilinearPart (childPoly 2) +
            C (be v) * bilinearPart (childPoly (inPort2 v)) +
            C (ga v) * (xLinearPart (childPoly 2) * yLinearPart (childPoly (inPort2 v)) +
              yLinearPart (childPoly 2) * xLinearPart (childPoly (inPort2 v))) =
            bilinearPart (Φ₁.gatePoly v) := fun hnotleaf =>
        bilinear_step_alg Φ₁ v (childOf v 2) (childOf v (inPort2 v))
          (hchild_mem v 2) (hchild_mem v (inPort2 v)) (hinEdges_cover v) (hchild_ne v)
          (fun h => hnotleaf ((hmode_leaf v).mpr h))
      cases hm : mode v with
      | leaf =>
        have hvc := (hmode_leaf v).mp hm
        cases hgv : Φ₁.gate v with
        | add => rcases hvc with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hgv] at h <;> cases h
        | mul => rcases hvc with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hgv] at h <;> cases h
        | const c =>
          have hbp_eq : bpOf v = bpL false false := by simp [bpOf, hm, hgv]
          rw [hbp_eq] at hbox_eval
          have hL := eval_bpL hbox_eval
          refine ⟨fun port hp => ?_, fun p hmul => ?_⟩
          · rcases hp with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
            · simp [hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2, Φ₁.gatePoly_const hgv,
                xLinearPart_C, yLinearPart_C, bilinearPart_C]
            · simp [hL.1, hL.2.1, hL.2.2.1, Φ₁.gatePoly_const hgv,
                xLinearPart_C, yLinearPart_C, bilinearPart_C]
            · cases h
          · exfalso
            dsimp only [Ψ, gateOf] at hmul
            rw [iso.apply_symm_apply] at hmul; dsimp only at hmul; rw [hbp_eq] at hmul
            cases h' : bpL false false p with
            | mul s1 s2 => exact bpL_no_mul false false p s1 s2 h'
            | extIn port _ =>
              rw [h'] at hmul; dsimp only at hmul; cases hs : inSrc v port <;> simp [hs] at hmul
            | leafX => rw [h'] at hmul; simp [hgv] at hmul
            | leafY => rw [h'] at hmul; simp [hgv] at hmul
            | _ => rw [h'] at hmul; cases hmul
        | var z =>
          cases z with
          | inl j =>
            have hbp_eq : bpOf v = bpL true false := by simp [bpOf, hm, hgv]
            rw [hbp_eq] at hbox_eval
            have hL := eval_bpL hbox_eval
            refine ⟨fun port hp => ?_, fun p hmul => ?_⟩
            · rcases hp with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
              · simp [hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2, xLeaf, hgv, Φ₁.gatePoly_var hgv,
                  xLinearPart_X_inl, yLinearPart_X_inl, bilinearPart_X]
              · simp [hL.1, hL.2.1, hL.2.2.1, xLeaf, hgv, Φ₁.gatePoly_var hgv,
                  xLinearPart_X_inl, yLinearPart_X_inl, bilinearPart_X]
              · cases h
            · exfalso
              dsimp only [Ψ, gateOf] at hmul
              rw [iso.apply_symm_apply] at hmul; dsimp only at hmul; rw [hbp_eq] at hmul
              cases h' : bpL true false p with
              | mul s1 s2 => exact bpL_no_mul true false p s1 s2 h'
              | extIn port _ =>
                rw [h'] at hmul; dsimp only at hmul
                cases hs : inSrc v port <;> simp [hs] at hmul
              | leafX => rw [h'] at hmul; simp [hgv] at hmul
              | leafY => rw [h'] at hmul; simp [hgv] at hmul
              | _ => rw [h'] at hmul; cases hmul
          | inr i =>
            have hbp_eq : bpOf v = bpL false true := by simp [bpOf, hm, hgv]
            rw [hbp_eq] at hbox_eval
            have hL := eval_bpL hbox_eval
            refine ⟨fun port hp => ?_, fun p hmul => ?_⟩
            · rcases hp with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
              · simp [hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2, yLeaf, hgv, Φ₁.gatePoly_var hgv,
                  xLinearPart_X_inr, yLinearPart_X_inr, bilinearPart_X]
              · simp [hL.1, hL.2.1, hL.2.2.1, yLeaf, hgv, Φ₁.gatePoly_var hgv,
                  xLinearPart_X_inr, yLinearPart_X_inr, bilinearPart_X]
              · cases h
            · exfalso
              dsimp only [Ψ, gateOf] at hmul
              rw [iso.apply_symm_apply] at hmul; dsimp only at hmul; rw [hbp_eq] at hmul
              cases h' : bpL false true p with
              | mul s1 s2 => exact bpL_no_mul false true p s1 s2 h'
              | extIn port _ =>
                rw [h'] at hmul; dsimp only at hmul
                cases hs : inSrc v port <;> simp [hs] at hmul
              | leafX => rw [h'] at hmul; simp [hgv] at hmul
              | leafY => rw [h'] at hmul; simp [hgv] at hmul
              | _ => rw [h'] at hmul; cases hmul
      | caseA =>
        have hbp_eq : bpOf v = bpA := by simp [bpOf, hm]
        rw [hbp_eq] at hbox_eval
        have hA := eval_bpA hbox_eval
        have halg' := halg (by rw [hm]; decide)
        have hip2 : inPort2 v = 3 := by simp [inPort2, hm]
        rw [hip2] at halg'
        refine ⟨fun port hp => ?_, fun p hmul => ?_⟩
        · rcases hp with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
          · exact ⟨hA.2.2.2.1.trans halg'.1, hA.2.2.2.2.1.trans halg'.2.1,
              hA.2.2.2.2.2.1.trans halg'.2.2⟩
          · exact ⟨hA.1.trans halg'.1, hA.2.1.trans halg'.2.1, hA.2.2.1.trans halg'.2.2⟩
          · cases h
        · dsimp only [Ψ, gateOf] at hmul
          rw [iso.apply_symm_apply] at hmul; dsimp only at hmul; rw [hbp_eq] at hmul
          cases h' : bpA p with
          | extIn port _ =>
            rw [h'] at hmul; dsimp only at hmul; cases hs : inSrc v port <;> simp [hs] at hmul
          | leafX => rw [h'] at hmul; dsimp only at hmul; cases hgv : Φ₁.gate v with
              | var z => cases z <;> simp [hgv] at hmul
              | _ => simp [hgv] at hmul
          | leafY => rw [h'] at hmul; dsimp only at hmul; cases hgv : Φ₁.gate v with
              | var z => cases z <;> simp [hgv] at hmul
              | _ => simp [hgv] at hmul
          | empty => rw [h'] at hmul; cases hmul
          | copy _ => rw [h'] at hmul; cases hmul
          | add _ _ _ _ => rw [h'] at hmul; cases hmul
          | mul s1 s2 =>
            rcases bpA_no_mul_outside p s1 s2 h' with rfl | rfl
            · have hs := bpA_mul_1
              rw [hs] at h'; rcases h' with ⟨rfl, rfl⟩
              refine ⟨gateOf v (bpt 2 36), gateOf v (bpt 3 37),
                fun h => by
                  have := (bpt_inj (Prod.mk.inj (iso.symm.injective h)).2).1; omega,
                hΨ_inEdges_mul v _ _ _ (by rw [hbp_eq]; exact hs),
                ?_, ?_⟩
              · rw [hA.2.2.2.2.2.2.1]; exact xLinearPart_isXLinearForm _
              · rw [hA.2.2.2.2.2.2.2.1]; exact yLinearPart_isYLinearForm _
            · have hs := bpA_mul_2
              rw [hs] at h'; rcases h' with ⟨rfl, rfl⟩
              refine ⟨gateOf v (bpt 5 37), gateOf v (bpt 4 36),
                fun h => by
                  have := (bpt_inj (Prod.mk.inj (iso.symm.injective h)).2).1; omega,
                (hΨ_inEdges_mul v _ _ _ (by rw [hbp_eq]; exact hs)).trans (Finset.pair_comm _ _),
                ?_, ?_⟩
              · rw [hA.2.2.2.2.2.2.2.2.2]; exact xLinearPart_isXLinearForm _
              · rw [hA.2.2.2.2.2.2.2.2.1]; exact yLinearPart_isYLinearForm _
      | caseB =>
        have hbp_eq : bpOf v = bpB := by simp [bpOf, hm]
        rw [hbp_eq] at hbox_eval
        have hB := eval_bpB hbox_eval
        have halg' := halg (by rw [hm]; decide)
        have hip2 : inPort2 v = 0 := by simp [inPort2, hm]
        rw [hip2] at halg'
        refine ⟨fun port hp => ?_, fun p hmul => ?_⟩
        · rcases hp with ⟨h, _⟩ | ⟨_, rfl | rfl⟩
          · rcases h with h | h <;> cases h
          · exact ⟨hB.1.trans halg'.1, hB.2.1.trans halg'.2.1, hB.2.2.1.trans halg'.2.2⟩
          · exact ⟨hB.2.2.2.1.trans halg'.1, hB.2.2.2.2.1.trans halg'.2.1,
              hB.2.2.2.2.2.1.trans halg'.2.2⟩
        · dsimp only [Ψ, gateOf] at hmul
          rw [iso.apply_symm_apply] at hmul; dsimp only at hmul; rw [hbp_eq] at hmul
          cases h' : bpB p with
          | extIn port _ =>
            rw [h'] at hmul; dsimp only at hmul; cases hs : inSrc v port <;> simp [hs] at hmul
          | leafX => rw [h'] at hmul; dsimp only at hmul; cases hgv : Φ₁.gate v with
              | var z => cases z <;> simp [hgv] at hmul
              | _ => simp [hgv] at hmul
          | leafY => rw [h'] at hmul; dsimp only at hmul; cases hgv : Φ₁.gate v with
              | var z => cases z <;> simp [hgv] at hmul
              | _ => simp [hgv] at hmul
          | empty => rw [h'] at hmul; cases hmul
          | copy _ => rw [h'] at hmul; cases hmul
          | add _ _ _ _ => rw [h'] at hmul; cases hmul
          | mul s1 s2 =>
            rcases bpB_no_mul_outside p s1 s2 h' with rfl | rfl | rfl | rfl
            · have hs := bpB_mul_1
              rw [hs] at h'; rcases h' with ⟨rfl, rfl⟩
              refine ⟨gateOf v (bpt 2 47), gateOf v (bpt 3 48),
                fun h => by
                  have := (bpt_inj (Prod.mk.inj (iso.symm.injective h)).2).1; omega,
                hΨ_inEdges_mul v _ _ _ (by rw [hbp_eq]; exact hs),
                ?_, ?_⟩
              · rw [hB.2.2.2.2.2.2.1]; exact xLinearPart_isXLinearForm _
              · rw [hB.2.2.2.2.2.2.2.1]; exact yLinearPart_isYLinearForm _
            · have hs := bpB_mul_2
              rw [hs] at h'; rcases h' with ⟨rfl, rfl⟩
              refine ⟨gateOf v (bpt 5 48), gateOf v (bpt 4 47),
                fun h => by
                  have := (bpt_inj (Prod.mk.inj (iso.symm.injective h)).2).1; omega,
                (hΨ_inEdges_mul v _ _ _ (by rw [hbp_eq]; exact hs)).trans (Finset.pair_comm _ _),
                ?_, ?_⟩
              · rw [hB.2.2.2.2.2.2.2.2.2.1]; exact xLinearPart_isXLinearForm _
              · rw [hB.2.2.2.2.2.2.2.2.1]; exact yLinearPart_isYLinearForm _
            · have hs := bpB_mul_3
              rw [hs] at h'; rcases h' with ⟨rfl, rfl⟩
              refine ⟨gateOf v (rot180Pt (bpt 2 47)), gateOf v (rot180Pt (bpt 3 48)),
                fun h => by
                  have := (bpt_inj (rot180Pt_involutive.injective
                    (Prod.mk.inj (iso.symm.injective h)).2)).1; omega,
                hΨ_inEdges_mul v _ _ _ (by rw [hbp_eq]; exact hs),
                ?_, ?_⟩
              · rw [hB.2.2.2.2.2.2.2.2.2.2.1]; exact xLinearPart_isXLinearForm _
              · rw [hB.2.2.2.2.2.2.2.2.2.2.2.1]; exact yLinearPart_isYLinearForm _
            · have hs := bpB_mul_4
              rw [hs] at h'; rcases h' with ⟨rfl, rfl⟩
              refine ⟨gateOf v (rot180Pt (bpt 5 48)), gateOf v (rot180Pt (bpt 4 47)),
                fun h => by
                  have := (bpt_inj (rot180Pt_involutive.injective
                    (Prod.mk.inj (iso.symm.injective h)).2)).1; omega,
                (hΨ_inEdges_mul v _ _ _ (by rw [hbp_eq]; exact hs)).trans (Finset.pair_comm _ _),
                ?_, ?_⟩
              · rw [hB.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact xLinearPart_isXLinearForm _
              · rw [hB.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact yLinearPart_isYLinearForm _
  have hΨ_bil : Ψ.IsBilinearCircuit := (Ψ.isBilinearCircuit_iff).mpr fun z hz => by
    have hz_eq : z = gateOf (iso z).1 (iso z).2 := by simp [gateOf]
    rw [hz_eq] at hz ⊢
    exact (hmain Φ₁.size (iso z).1 (iso z).1.isLt).2 (iso z).2 hz
  have hΨ_comp : Ψ.Computes (bilinearForm M) := by
    rw [Ψ.computes_iff]
    refine ⟨gateOf o₁ (portPt 1 2), ?_⟩
    have hE1 : ((mode o₁ = .leaf ∨ mode o₁ = .caseA) ∧ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 1)) ∨
        (mode o₁ = .caseB ∧ ((1 : Fin 4) = 1 ∨ (1 : Fin 4) = 3)) := by
      cases mode o₁ <;> simp
    have h := ((hmain Φ₁.size o₁ o₁.isLt).1 1 hE1).2.2
    rw [h, ho₁, bilinearPart_bilinearForm]
  exact ⟨Ψ, hΨ_size, hΨ_fi, hΨ_planar, hΨ_bil, hΨ_ro, hΨ_comp⟩

/-- Every bilinear form `yᵀ M x` is computable by a read-once fan-in-2 planar arithmetic circuit. -/
theorem exists_readOncePlanarCircuit_bilinearForm {F : Type*} [CommRing F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) :
    ∃ Φ : ArithCircuit F (Fin n ⊕ Fin n),
      Φ.IsFanInTwo ∧ Φ.IsPlanar ∧ Φ.IsReadOnce ∧ Φ.Computes (bilinearForm M) := by
  classical
  -- Build a direct read-once fan-in-2 circuit of size `2*n + n*n + (n*n + 1)`:
  -- * `0 .. n - 1`: `x_j`
  -- * `n .. 2*n - 1`: `y_i`
  -- * `2*n + (i*n + j)`: `x_j * y_i`
  -- * `2*n + n*n`: `const 0`
  -- * `2*n + n*n + (k + 1)` (`k < n*n`): partial sum of first `k + 1` terms `M (k/n) (k%n) * x * y`
  let sz : ℕ := 2 * n + 2 * (n * n) + 1
  have hnpos : ∀ {t : ℕ}, t < n * n → 0 < n := fun {t} ht => by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at ht
    · exact h
  let Φ₀ : ArithCircuit F (Fin n ⊕ Fin n) :=
    { size := sz
      gate := fun v =>
        if h1 : v.val < n then .var (.inl ⟨v.val, h1⟩)
        else if h2 : v.val < 2 * n then .var (.inr ⟨v.val - n, by omega⟩)
        else if v.val < 2 * n + n * n then .mul
        else if v.val = 2 * n + n * n then .const 0
        else .add
      inEdges := fun v =>
        if h1 : v.val < 2 * n then ∅
        else if h2 : v.val < 2 * n + n * n then
          let k := v.val - 2 * n
          have hk : k < n * n := by omega
          have hn : 0 < n := hnpos hk
          {⟨k % n, by have := Nat.mod_lt k hn; dsimp [sz]; omega⟩,
           ⟨n + k / n, by have := Nat.div_lt_of_lt_mul hk; dsimp [sz]; omega⟩}
        else if h3 : v.val = 2 * n + n * n then ∅
        else
          let k := v.val - (2 * n + n * n) - 1
          {⟨v.val - 1, by omega⟩,
           ⟨2 * n + k, by have hv := v.isLt; dsimp only [sz, k] at hv ⊢; omega⟩}
      wireWeight := fun u v =>
        if v.val ≤ 2 * n + n * n then 1
        else
          let k := v.val - (2 * n + n * n) - 1
          if u.val = 2 * n + k then
            if hkn : k < n * n then
              have hn : 0 < n := hnpos hkn
              M ⟨k / n, Nat.div_lt_of_lt_mul hkn⟩ ⟨k % n, Nat.mod_lt _ hn⟩
            else 1
          else 1
      acyclic := fun v u hu => by
        dsimp only at hu
        split_ifs at hu with h1 h2 h3
        · exact (Finset.notMem_empty _ hu).elim
        · rcases Finset.mem_insert.mp hu with rfl | h'
          · refine Fin.lt_def.mpr ?_
            dsimp
            have hk : v.val - 2 * n < n * n := by omega
            have := Nat.mod_lt (v.val - 2 * n) (hnpos hk)
            omega
          · rw [Finset.mem_singleton.mp h']
            have hk : v.val - 2 * n < n * n := by omega
            have hdiv := Nat.div_lt_of_lt_mul hk
            exact Fin.lt_def.mpr (by dsimp; omega)
        · exact (Finset.notMem_empty _ hu).elim
        · rcases Finset.mem_insert.mp hu with rfl | h'
          · exact Fin.lt_def.mpr (by dsimp; omega)
          · rw [Finset.mem_singleton.mp h']; exact Fin.lt_def.mpr (by dsimp; omega)
      input_inEdges_empty := fun v hv => by
        dsimp only at hv ⊢
        by_cases h1 : v.val < 2 * n
        · rw [dite_eq_left h1]
        · rw [dite_eq_right h1]
          rw [dite_eq_right (by omega), dite_eq_right h1] at hv
          by_cases h2 : v.val < 2 * n + n * n
          · rw [ite_eq_left h2] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          · rw [dite_eq_right h2]
            rw [ite_eq_right h2] at hv
            by_cases h3 : v.val = 2 * n + n * n
            · rw [dite_eq_left h3]
            · rw [ite_eq_right h3] at hv; rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h }
  have hfi₀ : Φ₀.IsFanInTwo := (Φ₀.isFanInTwo_iff).mpr fun v => by
    dsimp only [Φ₀]
    split_ifs <;> first | simp | exact Finset.card_le_two
  have hro₀ : Φ₀.IsReadOnce := by
    rw [Φ₀.isReadOnce_iff]
    intro x u v hu hv
    dsimp only [Φ₀] at hu hv
    cases x with
    | inl j =>
      have hu' : u.val < n ∧ u.val = j.val := by
        split_ifs at hu with h1 h2 h3 h4 <;> cases hu
        exact ⟨h1, rfl⟩
      have hv' : v.val < n ∧ v.val = j.val := by
        split_ifs at hv with h1 h2 h3 h4 <;> cases hv
        exact ⟨h1, rfl⟩
      exact Fin.ext (hu'.2.trans hv'.2.symm)
    | inr i =>
      have hu' : ¬ u.val < n ∧ u.val < 2 * n ∧ u.val - n = i.val := by
        split_ifs at hu with h1 h2 h3 h4 <;> cases hu
        exact ⟨h1, h2, rfl⟩
      have hv' : ¬ v.val < n ∧ v.val < 2 * n ∧ v.val - n = i.val := by
        split_ifs at hv with h1 h2 h3 h4 <;> cases hv
        exact ⟨h1, h2, rfl⟩
      exact Fin.ext (by omega)
  have hx : ∀ j : Fin n, Φ₀.gatePoly ⟨j.val, by dsimp [Φ₀, sz]; omega⟩ = X (.inl j) := fun j =>
    Φ₀.gatePoly_var (by dsimp only [Φ₀]; rw [dite_eq_left j.isLt])
  have hy : ∀ i : Fin n, Φ₀.gatePoly ⟨n + i.val, by dsimp [Φ₀, sz]; omega⟩ = X (.inr i) := fun i =>
    Φ₀.gatePoly_var (by
      dsimp only [Φ₀]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      have hsub : n + i.val - n = i.val := by omega
      simp only [hsub])
  have hmul : ∀ k (hk : k < n * n),
      have hn : 0 < n := hnpos hk
      Φ₀.gatePoly ⟨2 * n + k, by dsimp [Φ₀, sz]; omega⟩ =
        X (.inl ⟨k % n, Nat.mod_lt _ hn⟩) * X (.inr ⟨k / n, Nat.div_lt_of_lt_mul hk⟩) := by
    intro k hk hn
    let v : Fin Φ₀.size := ⟨2 * n + k, by dsimp [Φ₀, sz]; omega⟩
    have hg : Φ₀.gate v = .mul := by
      dsimp only [Φ₀]
      rw [dite_eq_right (by dsimp [v]; omega), dite_eq_right (by dsimp [v]; omega),
        ite_eq_left (by dsimp [v]; omega)]
    have hne : (⟨k % n, by have := Nat.mod_lt k hn; dsimp [Φ₀, sz]; omega⟩ : Fin Φ₀.size) ≠
        ⟨n + k / n, by have := Nat.div_lt_of_lt_mul hk; dsimp [Φ₀, sz]; omega⟩ := fun h =>
      absurd (congrArg Fin.val h) (Nat.ne_of_lt
        (Nat.lt_of_lt_of_le (Nat.mod_lt k hn) (Nat.le_add_right n _)))
    have hin : Φ₀.inEdges v =
        {⟨k % n, by have := Nat.mod_lt k hn; dsimp [Φ₀, sz]; omega⟩,
         ⟨n + k / n, by have := Nat.div_lt_of_lt_mul hk; dsimp [Φ₀, sz]; omega⟩} := by
      dsimp only [Φ₀]
      rw [dite_eq_right (by dsimp [v]; omega), dite_eq_left (by dsimp [v]; omega)]
      ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v]
      have hsub : 2 * n + k - 2 * n = k := by omega
      simp only [hsub]
    have hw : ∀ u, Φ₀.wireWeight u v = 1 := fun u => by
      dsimp only [Φ₀]; rw [ite_eq_left (by dsimp [v]; omega)]
    rw [Φ₀.gatePoly_mul hg, hin, Finset.prod_pair hne, hw, hw, map_one, one_mul, one_mul]
    rw [hx ⟨k % n, Nat.mod_lt _ hn⟩, hy ⟨k / n, Nat.div_lt_of_lt_mul hk⟩]
  have hsum : ∀ m (hm : m ≤ n * n),
      Φ₀.gatePoly ⟨2 * n + n * n + m, by dsimp [Φ₀, sz]; omega⟩ =
        ∑ k : Fin m,
          have hk : k.val < n * n := by omega
          have hn : 0 < n := hnpos hk
          C (M ⟨k.val / n, Nat.div_lt_of_lt_mul hk⟩ ⟨k.val % n, Nat.mod_lt _ hn⟩) *
            (X (.inl ⟨k.val % n, Nat.mod_lt _ hn⟩) *
              X (.inr ⟨k.val / n, Nat.div_lt_of_lt_mul hk⟩)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hg : Φ₀.gate ⟨2 * n + n * n, by dsimp [Φ₀, sz]; omega⟩ = .const 0 := by
        dsimp only [Φ₀]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left rfl]
      rw [show (⟨2 * n + n * n + 0, _⟩ : Fin Φ₀.size) =
            ⟨2 * n + n * n, by dsimp [Φ₀, sz]; omega⟩ from rfl,
        Φ₀.gatePoly_const hg, map_zero, Fin.sum_univ_zero]
    | succ m ih =>
      intro hm
      let v : Fin Φ₀.size := ⟨2 * n + n * n + (m + 1), by dsimp [Φ₀, sz]; omega⟩
      have hg : Φ₀.gate v = .add := by
        dsimp only [Φ₀]
        rw [dite_eq_right (by dsimp [v]; omega), dite_eq_right (by dsimp [v]; omega),
          ite_eq_right (by dsimp [v]; omega), ite_eq_right (by dsimp [v]; omega)]
      have hne : (⟨2 * n + n * n + m, by dsimp [Φ₀, sz]; omega⟩ : Fin Φ₀.size) ≠
          ⟨2 * n + m, by dsimp [Φ₀, sz]; omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hin : Φ₀.inEdges v =
          {⟨2 * n + n * n + m, by dsimp [Φ₀, sz]; omega⟩,
           ⟨2 * n + m, by dsimp [Φ₀, sz]; omega⟩} := by
        dsimp only [Φ₀]
        rw [dite_eq_right (by dsimp [v]; omega), dite_eq_right (by dsimp [v]; omega),
          dite_eq_right (by dsimp [v]; omega)]
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v]; omega
      have hm_lt : m < n * n := by omega
      have hn : 0 < n := hnpos hm_lt
      have hw1 : Φ₀.wireWeight ⟨2 * n + n * n + m, by dsimp [Φ₀, sz]; omega⟩ v = 1 := by
        dsimp only [Φ₀]
        rw [ite_eq_right (by dsimp [v]; omega), ite_eq_right (by dsimp [v]; omega)]
      have hw2 : Φ₀.wireWeight ⟨2 * n + m, by dsimp [Φ₀, sz]; omega⟩ v =
          M ⟨m / n, Nat.div_lt_of_lt_mul hm_lt⟩ ⟨m % n, Nat.mod_lt _ hn⟩ := by
        dsimp only [Φ₀]
        rw [ite_eq_right (by dsimp [v]; omega), ite_eq_left (by dsimp [v]; omega)]
        have hsub : v.val - (2 * n + n * n) - 1 = m := by dsimp [v]; omega
        simp only [hsub, dite_eq_left hm_lt]
      rw [Φ₀.gatePoly_add hg, hin, Finset.sum_pair hne, hw1, hw2, map_one, one_mul,
        ih (by omega), hmul m hm_lt, Fin.sum_univ_castSucc]
      rfl
  have hcomp₀ : Φ₀.Computes (bilinearForm M) := by
    rw [Φ₀.computes_iff]
    refine ⟨⟨2 * n + n * n + n * n, by dsimp [Φ₀, sz]; omega⟩, ?_⟩
    rw [hsum (n * n) le_rfl, bilinearForm_eq_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => ?_
    have hk := k.isLt
    have hn : 0 < n := hnpos hk
    have hfst : (finProdFinEquiv.symm k).1 = ⟨k.val / n, Nat.div_lt_of_lt_mul hk⟩ := by
      apply Fin.ext; simp [finProdFinEquiv_symm_apply]
    have hsnd : (finProdFinEquiv.symm k).2 = ⟨k.val % n, Nat.mod_lt _ hn⟩ := by
      apply Fin.ext; simp [finProdFinEquiv_symm_apply]
    rw [hfst, hsnd]; ring
  obtain ⟨Φ, _, hfi, hP, hro, hcomp⟩ := lemma_planarization Φ₀ hfi₀ hcomp₀
  exact ⟨Φ, hfi, hP, hro hro₀, hcomp⟩

/-- **Lemma `lemma:bil`** (`planar-circuit.tex:16-54`): for every bilinear form `yᵀ M x`,
`C_p^b(yᵀ M x) ≤ 3000 * C_p(yᵀ M x)`. -/
theorem planarBilinearCircuitSize_le {F : Type*} [CommRing F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) :
    planarBilinearCircuitSize (bilinearForm M) ≤ 3000 * planarCircuitSize (bilinearForm M) := by
  let S : Set ℕ := {s : ℕ | ∃ Φ : ArithCircuit F (Fin n ⊕ Fin n),
    Φ.size = s ∧ Φ.IsFanInTwo ∧ Φ.IsPlanar ∧ Φ.Computes (bilinearForm M)}
  have hne : S.Nonempty := by
    obtain ⟨Φ, hfi, hP, _, hcomp⟩ := exists_readOncePlanarCircuit_bilinearForm M
    exact ⟨Φ.size, Φ, rfl, hfi, hP, hcomp⟩
  obtain ⟨Φ, hΦsz, hΦfi, hΦP, hΦcomp⟩ := Nat.sInf_mem hne
  obtain ⟨Ψ, hΨsz, hΨfi, hΨP, hΨbil, _, hΨcomp⟩ :=
    planarBilinearCircuit_of_planar Φ hΦfi hΦP hΦcomp
  have hmem : Ψ.size ∈ {s : ℕ | ∃ Ψ' : ArithCircuit F (Fin n ⊕ Fin n),
      Ψ'.size = s ∧ Ψ'.IsFanInTwo ∧ Ψ'.IsPlanar ∧ Ψ'.IsBilinearCircuit ∧
      Ψ'.Computes (bilinearForm M)} :=
    ⟨Ψ, rfl, hΨfi, hΨP, hΨbil, hΨcomp⟩
  exact (Nat.sInf_le hmem).trans (hΨsz.trans (Nat.mul_le_mul_left 3000 (le_of_eq hΦsz)))

end PlanarBilinearize

end Papers.arxiv_2509_11322
