module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Langmead, "Discrete differential
   geometry in homotopy type theory", arXiv:2504.20363, https://arxiv.org/abs/2504.20363.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20363.Octahedron
public import Papers.arxiv_2504_20363.PolygonRotation
public import Papers.arxiv_2504_20363.Connections
public import Papers.arxiv_2504_20363.VectorFieldsTotals

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Octahedron Tangent Bundle, Spin Vector Field, and Total Index Calculation

This module formalizes the running octahedral sphere example of Greg Langmead, *Discrete
differential geometry in homotopy type theory* (`arXiv:2504.20363`), covering Sections 4.3, 5.3,
and 6.3 under standard Lean axioms.

## Source correspondence (`arXiv:2504.20363`)
- Section 4.3 (Definitions 4.4–4.6): `octaTangentZeroBundle`, `octaLinkPoint`,
  `octaTransportShift`, `octaTangentOneConnection`, `octaTangentOneConnection_transport_from_w`,
  `octaTangentOneConnection_transport_from_y`, `octaTangentOneConnection_transport_equator`,
  `octaTangentOneConnection_faceHolonomy`, `octaTangentOneConnection_faceHolonomyCircle`,
  `octaTangentTwoConnection`.
- Section 5.3: `octaSpinIdx`, `octaSpinVal`, `octaSpinEdgeStep`, `octaSpinVectorField`,
  `octaSpinVectorField_faceSwirlCircle_angleChange`,
  `octaSpinVectorField_faceSwirlCircle_homotopic_inv`,
  `octaSpinVectorField_faceSwirlCircle_homotopic_threeQuarters`,
  `octaNorthSwirling_homotopic_refl`, `octaSouthSwirling_homotopic_refl`.
- Section 6.3: `octahedron_polygonRotation_pow_eight`, `octahedron_totalFlatness_degree`,
  `octaSpinVectorField_faceIndex`, `octaSpinVectorField_totalIndex`,
  `octahedron_totalFlatness_eq_totalIndex`.
-/

namespace Papers.arxiv_2504_20363

public section

open scoped Real unitInterval

/-! ### Private Helpers for the 4-Gon Fiber and Circle Angle Change -/

section Helpers

private theorem rot4_pow_mod (m : ℕ) :
    (polygonRotation 4 (by omega)) ^ m = (polygonRotation 4 (by omega)) ^ (m % 4) := by
  have hdiv : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, polygonRotation_pow_eq_one 4 (by omega), one_pow, one_mul]

private theorem le_four : 2 ≤ 4 := by decide

private theorem rot4_pow_mul (a b : Fin 4) :
    (polygonRotation 4 le_four) ^ a.1 * (polygonRotation 4 le_four) ^ b.1 =
      (polygonRotation 4 le_four) ^ (a + b).1 := by
  rw [← pow_add, rot4_pow_mod, Fin.val_add]

private theorem rot4_pow_trans (a b : Fin 4) :
    ((polygonRotation 4 le_four) ^ a.1).trans ((polygonRotation 4 le_four) ^ b.1) =
      (polygonRotation 4 le_four) ^ (a + b).1 := by
  change (polygonRotation 4 le_four) ^ b.1 * (polygonRotation 4 le_four) ^ a.1 = _
  rw [mul_comm, rot4_pow_mul]

private theorem rot4_pow_symm (a : Fin 4) :
    ((polygonRotation 4 le_four) ^ a.1).symm =
      (polygonRotation 4 le_four) ^ (-a).1 := by
  change ((polygonRotation 4 le_four) ^ a.1)⁻¹ = _
  apply inv_eq_of_mul_eq_one_right
  rw [rot4_pow_mul, add_neg_cancel]
  rfl

private theorem finNext_eq_add_one (i : Fin 4) : finNext i = i + 1 := by
  ext
  simp only [finNext_val, Fin.val_add, Fin.val_one]

private theorem rot4_pow_nat_vertex (m : ℕ) (i : Fin 4) :
    ((polygonRotation 4 le_four) ^ m) (PolygonRealization.vertex i) =
      PolygonRealization.vertex (i + Fin.ofNat 4 m) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, CircleTorsorEquiv.mul_apply, polygonRotation_vertex, ih, finNext_eq_add_one,
      add_assoc]
    congr 1
    ext
    simp only [Fin.ofNat, Fin.val_add, Fin.val_one]
    omega

private theorem rot4_pow_vertex (k i : Fin 4) :
    ((polygonRotation 4 (by omega)) ^ k.1) (PolygonRealization.vertex i) =
      PolygonRealization.vertex (i + k) := by
  have hk : Fin.ofNat 4 k.1 = k := by ext; simp [Fin.ofNat, Nat.mod_eq_of_lt k.2]
  simpa [hk] using rot4_pow_nat_vertex k.1 i

private theorem circle_path_homotopic_of_angleChange_eq {a b : Circle} {γ₁ γ₂ : Path a b}
    (h : Circle.angleChange γ₁ = Circle.angleChange γ₂) : γ₁.Homotopic γ₂ := by
  obtain ⟨θ₁, hθ₁⟩ := Circle.exists_lift γ₁
  obtain ⟨θ₂, hθ₂⟩ := Circle.exists_lift γ₂
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (show Circle.exp (θ₂ 0) = Circle.exp (θ₁ 0) by
    rw [hθ₂ 0, hθ₁ 0, γ₂.source, γ₁.source])
  let θ₂' : unitInterval → ℝ := fun t ↦ θ₂ t - m * (2 * Real.pi)
  have hθ₂'_cont : Continuous θ₂' := θ₂.continuous.sub continuous_const
  have hθ₂'_exp : ∀ t : unitInterval, Circle.exp (θ₂' t) = γ₂ t := fun t ↦ by
    simp only [θ₂', Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hθ₂ t]
  have h0' : θ₂' 0 = θ₁ 0 := by simp [θ₂', hm]
  have h1' : θ₂' 1 = θ₁ 1 := by
    linarith [Circle.angleChange_eq_sub γ₁ θ₁.continuous hθ₁,
      Circle.angleChange_eq_sub γ₂ hθ₂'_cont hθ₂'_exp]
  refine ⟨{ toFun := fun p ↦ Circle.exp ((1 - (p.1 : ℝ)) * θ₁ p.2 + (p.1 : ℝ) * θ₂' p.2)
            continuous_toFun := Circle.exp.continuous.comp (by fun_prop)
            map_zero_left := fun t ↦ by simp [hθ₁ t]
            map_one_left := fun t ↦ by simp [hθ₂'_exp t]
            prop' := fun s t ht ↦ ?_ }⟩
  rcases ht with rfl | rfl
  · simp only [ContinuousMap.coe_mk, h0',
      show (1 - (s : ℝ)) * θ₁ 0 + (s : ℝ) * θ₁ 0 = θ₁ 0 by ring, hθ₁ 0]; rfl
  · simp only [ContinuousMap.coe_mk, h1',
      show (1 - (s : ℝ)) * θ₁ 1 + (s : ℝ) * θ₁ 1 = θ₁ 1 by ring, hθ₁ 1]; rfl

private theorem polygon_path_homotopic_of_angleChange_eq
    {a b : PolygonRealization 4 (by omega)} {γ₁ γ₂ : Path a b}
    (h : Circle.angleChange (γ₁.map (polygonHomeomorphCircle 4 (by omega)).continuous) =
      Circle.angleChange (γ₂.map (polygonHomeomorphCircle 4 (by omega)).continuous)) :
    γ₁.Homotopic γ₂ := by
  let e := polygonHomeomorphCircle 4 (by omega)
  obtain ⟨H⟩ := circle_path_homotopic_of_angleChange_eq h
  exact ⟨{ toFun := fun p ↦ e.symm (H p)
           continuous_toFun := e.symm.continuous.comp H.continuous
           map_zero_left := fun t ↦ by
             change e.symm (H (0, t)) = γ₁ t; rw [H.apply_zero]; exact e.symm_apply_apply _
           map_one_left := fun t ↦ by
             change e.symm (H (1, t)) = γ₂ t; rw [H.apply_one]; exact e.symm_apply_apply _
           prop' := fun s t ht ↦ by
             have hp := H.prop' s t ht
             change H (s, t) = e (γ₁ t) at hp
             change e.symm (H (s, t)) = γ₁ t
             rw [hp]; exact e.symm_apply_apply _ }⟩

private theorem polygonHomeomorphCircle_torsorAut
    (f : CircleTorsorEquiv (PolygonRealization 4 (by omega)) (PolygonRealization 4 (by omega)))
    (x : PolygonRealization 4 (by omega)) :
    polygonHomeomorphCircle 4 (by omega) (f x) =
      autToCircle f * polygonHomeomorphCircle 4 (by omega) x := by
  let e := polygonHomeomorphCircle 4 (by omega)
  have hsmul : f x = autToCircle f • x := by
    rw [autToCircle_apply f x, sdiv_smul]
  rw [hsmul, TopCircleTorsor.ofHomeomorphCircle_smul e, e.apply_symm_apply]

private theorem angleChange_polygon_map_aut
    (f : CircleTorsorEquiv (PolygonRealization 4 (by omega)) (PolygonRealization 4 (by omega)))
    {a b : PolygonRealization 4 (by omega)} (γ : Path a b) :
    Circle.angleChange
        ((γ.map f.continuous).map (polygonHomeomorphCircle 4 (by omega)).continuous) =
      Circle.angleChange (γ.map (polygonHomeomorphCircle 4 (by omega)).continuous) := by
  have hcongr :
      Circle.angleChange
          ((γ.map f.continuous).map (polygonHomeomorphCircle 4 (by omega)).continuous) =
        Circle.angleChange
          ((Path.refl (autToCircle f)).mul
            (γ.map (polygonHomeomorphCircle 4 (by omega)).continuous)) :=
    Circle.angleChange_congr _ _ fun t ↦ polygonHomeomorphCircle_torsorAut f (γ t)
  rw [hcongr, Circle.angleChange_mul, Circle.angleChange_refl, zero_add]

private theorem circle_degree_eq_of_angleChange {x : Circle} (γ : Path x x) {k : ℤ}
    (h : Circle.angleChange γ = (k : ℝ) * (2 * Real.pi)) : Circle.degree γ = k := by
  have h1 := Circle.angleChange_eq_degree_mul γ
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcast : (Circle.degree γ : ℝ) = (k : ℝ) := mul_right_cancel₀ hpi (h1.symm.trans h)
  exact_mod_cast hcast

end Helpers

/-! ### Part 1: Section 4.3 — The Tangent Bundle of the Sphere (`T_0`, `T_1`, `T_2`) -/

section TangentBundle

/-- **Definition 4.4 (`T_0 = link`)**: The principal circle 0-bundle on the octahedron assigning
the 4-gon `PolygonRealization 4` to every vertex, representing `link(v)` in the clockwise order
`octaLinkVertex v`. -/
@[expose] noncomputable def octaTangentZeroBundle : CircleZeroBundle octahedronComplex :=
  CircleZeroBundle.ofFiber octahedronComplex (fun _ ↦ PolygonRealization 4 (by omega))

/-- The `i`-th vertex of the 4-gon fiber over `v : OctaVertex`, corresponding to the link vertex
`octaLinkVertex v i` in Definition 4.4. -/
noncomputable def octaLinkPoint (v : OctaVertex) (i : Fin 4) :
    octaTangentZeroBundle.Fiber v :=
  PolygonRealization.vertex i

/-- Unapplied definitional formula for `octaLinkPoint`. -/
theorem octaLinkPoint_def (v : OctaVertex) :
    octaLinkPoint v =
      fun i : Fin 4 ↦ (PolygonRealization.vertex i : PolygonRealization 4 (by omega)) := by
  rfl

/-- Evaluation of `octaLinkPoint` as a vertex of the 4-gon fiber. -/
theorem octaLinkPoint_eq_vertex (v : OctaVertex) (i : Fin 4) :
    octaLinkPoint v i = PolygonRealization.vertex i := by rfl

/-- Cyclic shift `k : Fin 4` of the parallel transport `T_1(uv)` in Definition 4.5
(`def:transport_oo`), sending index `i` of `link(u)` to index `i + k` of `link(v)`. -/
def octaTransportShift : OctaVertex → OctaVertex → Fin 4
  | .w, .r => 1
  | .w, .g => 0
  | .w, .b => 2
  | .w, .o => 3
  | .r, .w => 3
  | .g, .w => 0
  | .b, .w => 2
  | .o, .w => 1
  | .y, .b => 0
  | .y, .r => 1
  | .y, .g => 2
  | .y, .o => 3
  | .b, .y => 0
  | .r, .y => 3
  | .g, .y => 2
  | .o, .y => 1
  | _, _ => 0

/-- Reversing an edge negates `octaTransportShift` modulo `4`. -/
theorem octaTransportShift_symm (u v : OctaVertex) :
    octaTransportShift v u = -octaTransportShift u v := by
  cases u <;> cases v <;> decide

/-- **Definition 4.5 (`def:transport_oo`, `T_1`)**: The 1-connection on `octaTangentZeroBundle`
transporting along every directed edge `e` by the cyclic shift `polygonRotation 4 ^ k`. -/
noncomputable def octaTangentOneConnection : CircleOneConnection octaTangentZeroBundle where
  transport e := (polygonRotation 4 (by omega)) ^ (octaTransportShift e.src e.dst).1
  transport_symm e := by
    change (polygonRotation 4 (by omega)) ^ (octaTransportShift e.dst e.src).1 =
      ((polygonRotation 4 (by omega)) ^ (octaTransportShift e.src e.dst).1).symm
    rw [octaTransportShift_symm, rot4_pow_symm]

/-- Evaluation of `octaTangentOneConnection.transport` on a directed edge. -/
@[simp] theorem octaTangentOneConnection_transport (e : DirEdge octahedronComplex) :
    octaTangentOneConnection.transport e =
      (polygonRotation 4 (by omega)) ^ (octaTransportShift e.src e.dst).1 := by rfl

/-- Action of `octaTangentOneConnection.transport` on a link vertex `octaLinkPoint`. -/
theorem octaTangentOneConnection_transport_octaLinkPoint (e : DirEdge octahedronComplex)
    (i : Fin 4) :
    octaTangentOneConnection.transport e (octaLinkPoint e.src i) =
      octaLinkPoint e.dst (i + octaTransportShift e.src e.dst) :=
  rot4_pow_vertex (octaTransportShift e.src e.dst) i

/-- **Definition 4.5 vertex-table verification (edges away from `w`)**:
`T_1(wr) : brgo ↦ bygw` (`b, g` fixed), `T_1(wg) : brgo ↦ wryo`,
`T_1(wb) : brgo ↦ yrwo` (`r, o` fixed), and `T_1(wo) : brgo ↦ bwgy`. -/
theorem octaTangentOneConnection_transport_from_w :
    (∀ i : Fin 4,
      octaTangentOneConnection.transport (octaDirEdge .w .r (by decide) (by simp))
        (octaLinkPoint .w i) = octaLinkPoint .r (i + 1)) ∧
    (octaLinkVertex .r 1 = .b ∧ octaLinkVertex .r 2 = .y ∧
      octaLinkVertex .r 3 = .g ∧ octaLinkVertex .r 0 = .w) ∧
    (∀ i : Fin 4,
      octaTangentOneConnection.transport (octaDirEdge .w .g (by decide) (by simp))
        (octaLinkPoint .w i) = octaLinkPoint .g i) ∧
    (octaLinkVertex .g 0 = .w ∧ octaLinkVertex .g 1 = .r ∧
      octaLinkVertex .g 2 = .y ∧ octaLinkVertex .g 3 = .o) ∧
    (∀ i : Fin 4,
      octaTangentOneConnection.transport (octaDirEdge .w .b (by decide) (by simp))
        (octaLinkPoint .w i) = octaLinkPoint .b (i + 2)) ∧
    (octaLinkVertex .b 2 = .y ∧ octaLinkVertex .b 3 = .r ∧
      octaLinkVertex .b 0 = .w ∧ octaLinkVertex .b 1 = .o) ∧
    (∀ i : Fin 4,
      octaTangentOneConnection.transport (octaDirEdge .w .o (by decide) (by simp))
        (octaLinkPoint .w i) = octaLinkPoint .o (i + 3)) ∧
    (octaLinkVertex .o 3 = .b ∧ octaLinkVertex .o 0 = .w ∧
      octaLinkVertex .o 1 = .g ∧ octaLinkVertex .o 2 = .y) := by
  refine ⟨fun i ↦ ?_, by decide, fun i ↦ ?_, by decide,
    fun i ↦ ?_, by decide, fun i ↦ ?_, by decide⟩
  · rw [octaTangentOneConnection_transport, octaDirEdge_src, octaDirEdge_dst]
    exact rot4_pow_vertex 1 i
  · exact (octaTangentOneConnection_transport_octaLinkPoint _ i).trans
      (by simp [octaTransportShift]; rfl)
  · rw [octaTangentOneConnection_transport, octaDirEdge_src, octaDirEdge_dst]
    exact rot4_pow_vertex 2 i
  · rw [octaTangentOneConnection_transport, octaDirEdge_src, octaDirEdge_dst]
    exact rot4_pow_vertex 3 i

/-- **Definition 4.5 vertex-table verification (edges away from `y`)**:
`T_1(yb) : bogr ↦ woyr`, `T_1(yr) : bogr ↦ bygw`, `T_1(yg) : bogr ↦ yowr`, and
`T_1(yo) : bogr ↦ bwgy`. -/
theorem octaTangentOneConnection_transport_from_y :
    (∀ i : Fin 4,
      octaTangentOneConnection.transport (octaDirEdge .y .b (by decide) (by simp))
        (octaLinkPoint .y i) = octaLinkPoint .b i) ∧
    (octaLinkVertex .b 0 = .w ∧ octaLinkVertex .b 1 = .o ∧
      octaLinkVertex .b 2 = .y ∧ octaLinkVertex .b 3 = .r) ∧
    (∀ i : Fin 4,
      octaTangentOneConnection.transport (octaDirEdge .y .r (by decide) (by simp))
        (octaLinkPoint .y i) = octaLinkPoint .r (i + 1)) ∧
    (octaLinkVertex .r 1 = .b ∧ octaLinkVertex .r 2 = .y ∧
      octaLinkVertex .r 3 = .g ∧ octaLinkVertex .r 0 = .w) ∧
    (∀ i : Fin 4,
      octaTangentOneConnection.transport (octaDirEdge .y .g (by decide) (by simp))
        (octaLinkPoint .y i) = octaLinkPoint .g (i + 2)) ∧
    (octaLinkVertex .g 2 = .y ∧ octaLinkVertex .g 3 = .o ∧
      octaLinkVertex .g 0 = .w ∧ octaLinkVertex .g 1 = .r) ∧
    (∀ i : Fin 4,
      octaTangentOneConnection.transport (octaDirEdge .y .o (by decide) (by simp))
        (octaLinkPoint .y i) = octaLinkPoint .o (i + 3)) ∧
    (octaLinkVertex .o 3 = .b ∧ octaLinkVertex .o 0 = .w ∧
      octaLinkVertex .o 1 = .g ∧ octaLinkVertex .o 2 = .y) := by
  refine ⟨fun i ↦ ?_, by decide, fun i ↦ ?_, by decide,
    fun i ↦ ?_, by decide, fun i ↦ ?_, by decide⟩
  · exact (octaTangentOneConnection_transport_octaLinkPoint _ i).trans
      (by simp [octaTransportShift]; rfl)
  · rw [octaTangentOneConnection_transport, octaDirEdge_src, octaDirEdge_dst]
    exact rot4_pow_vertex 1 i
  · rw [octaTangentOneConnection_transport, octaDirEdge_src, octaDirEdge_dst]
    exact rot4_pow_vertex 2 i
  · rw [octaTangentOneConnection_transport, octaDirEdge_src, octaDirEdge_dst]
    exact rot4_pow_vertex 3 i

/-- **Definition 4.5 vertex-table verification (equator edges)**:
`T_1(br) : woyr ↦ wbyg`, `T_1(rg) : wbyg ↦ wryo`, `T_1(go) : wryo ↦ wgyb`, and
`T_1(ob) : wgyb ↦ woyr` all preserve the clockwise link index. -/
theorem octaTangentOneConnection_transport_equator :
    (∀ i : Fin 4,
      octaTangentOneConnection.transport (octaDirEdge .b .r (by decide) (by simp))
        (octaLinkPoint .b i) = octaLinkPoint .r i) ∧
    (∀ i : Fin 4,
      octaTangentOneConnection.transport (octaDirEdge .r .g (by decide) (by simp))
        (octaLinkPoint .r i) = octaLinkPoint .g i) ∧
    (∀ i : Fin 4,
      octaTangentOneConnection.transport (octaDirEdge .g .o (by decide) (by simp))
        (octaLinkPoint .g i) = octaLinkPoint .o i) ∧
    (∀ i : Fin 4,
      octaTangentOneConnection.transport (octaDirEdge .o .b (by decide) (by simp))
        (octaLinkPoint .o i) = octaLinkPoint .b i) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (octaTangentOneConnection_transport_octaLinkPoint _ i).trans
      (by simp [octaTransportShift]; rfl)
  · exact (octaTangentOneConnection_transport_octaLinkPoint _ i).trans
      (by simp [octaTransportShift]; rfl)
  · exact (octaTangentOneConnection_transport_octaLinkPoint _ i).trans
      (by simp [octaTransportShift]; rfl)
  · exact (octaTangentOneConnection_transport_octaLinkPoint _ i).trans
      (by simp [octaTransportShift]; rfl)

private theorem octaFace_shift_sum (f : OctaFace) :
    octaTransportShift f.verts.1 f.verts.2.1 +
      octaTransportShift f.verts.2.1 f.verts.2.2 +
      octaTransportShift f.verts.2.2 f.verts.1 = 1 := by
  cases f <;> decide

/-- **Section 4.3 holonomy theorem**: Every oriented triangular face of the octahedron has
parallel-transport holonomy equal to the clockwise quarter-turn `polygonRotation 4`. -/
theorem octaTangentOneConnection_faceHolonomy (f : OctaFace) :
    faceHolonomy octaTangentOneConnection octahedronPointedFaces f.toSimplexFace =
      polygonRotation 4 (by omega) := by
  ext x
  have hmul :
      (polygonRotation 4 le_four) ^
          (octaTransportShift (octahedronPointedFaces.edge31 f.toSimplexFace).src
            (octahedronPointedFaces.edge31 f.toSimplexFace).dst).1 *
        ((polygonRotation 4 le_four) ^
            (octaTransportShift (octahedronPointedFaces.edge23 f.toSimplexFace).src
              (octahedronPointedFaces.edge23 f.toSimplexFace).dst).1 *
          (polygonRotation 4 le_four) ^
            (octaTransportShift (octahedronPointedFaces.edge12 f.toSimplexFace).src
              (octahedronPointedFaces.edge12 f.toSimplexFace).dst).1) =
        polygonRotation 4 le_four := by
    rw [rot4_pow_mul, rot4_pow_mul]
    simp only [PointedOrientedFaces.edge12_src, PointedOrientedFaces.edge12_dst,
      PointedOrientedFaces.edge23_src, PointedOrientedFaces.edge23_dst,
      PointedOrientedFaces.edge31_src, PointedOrientedFaces.edge31_dst,
      octahedronPointedFaces_triple, OctaFace.triple_v₁, OctaFace.triple_v₂, OctaFace.triple_v₃]
    have hsum :
        octaTransportShift f.verts.2.2 f.verts.1 +
          (octaTransportShift f.verts.2.1 f.verts.2.2 +
            octaTransportShift f.verts.1 f.verts.2.1) = 1 := by
      rw [← octaFace_shift_sum f]; abel
    rw [hsum]
    exact pow_one _
  let y : PolygonRealization 4 le_four := x
  have happly := congrArg (fun g : CircleTorsorEquiv (PolygonRealization 4 le_four)
      (PolygonRealization 4 le_four) ↦ g y) hmul
  rw [CircleTorsorEquiv.mul_apply, CircleTorsorEquiv.mul_apply] at happly
  exact (faceHolonomy_apply octaTangentOneConnection octahedronPointedFaces f.toSimplexFace x).trans
    happly

/-- Every 2-face `F : SimplexFaces octahedronComplex 2` has holonomy `polygonRotation 4`. -/
theorem octaTangentOneConnection_faceHolonomy_all (F : SimplexFaces octahedronComplex 2) :
    faceHolonomy octaTangentOneConnection octahedronPointedFaces F =
      polygonRotation 4 (by omega) := by
  have hF : (octaFaceEquivSimplexFaces.symm F).toSimplexFace = F := by
    rw [← octaFaceEquivSimplexFaces_apply]
    exact octaFaceEquivSimplexFaces.apply_symm_apply F
  rw [← hF]
  exact octaTangentOneConnection_faceHolonomy (octaFaceEquivSimplexFaces.symm F)

/-- In `Circle`, every face of the octahedron has holonomy `Circle.exp (2 * π / 4)`. -/
theorem octaTangentOneConnection_faceHolonomyCircle (f : OctaFace) :
    faceHolonomyCircle octaTangentOneConnection octahedronPointedFaces f.toSimplexFace =
      Circle.exp (2 * Real.pi / 4) := by
  rw [faceHolonomyCircle_def, octaTangentOneConnection_faceHolonomy f]
  exact autToCircle_polygonRotation 4 (by omega)

/-- **Definition 4.6 (`def:octahedron_curvature`, `T_2`)**: The 2-connection on the octahedron
assigning the canonical quarter-turn path `H_R = polygonRotationAutPath 4` to all eight faces
(`wbr, wrg, wgo, wob, yrb, ygr, yog, ybo`; the source text accidentally prints `ybo` twice in
place of `wob`). -/
noncomputable def octaTangentTwoConnection :
    CircleTwoConnection octaTangentOneConnection octahedronPointedFaces where
  flat F := (polygonRotationAutPath 4 (by omega)).cast rfl
    (octaTangentOneConnection_faceHolonomy_all F)

/-- Evaluation of the `Circle`-projected flatness path on any 2-face `F`. -/
theorem octaTangentTwoConnection_flat_toCircle_apply
    (F : SimplexFaces octahedronComplex 2) (t : I) :
    (octaTangentTwoConnection.flat F).toCircle t =
      autToCircle (polygonRotationAutPath 4 (by omega) t) := by
  rw [CircleFlatness.toCircle_apply]
  rfl

/-- Angle change of the flatness path on any 2-face of the octahedron is `π / 2`. -/
theorem octaTangentTwoConnection_flat_angleChange (F : SimplexFaces octahedronComplex 2) :
    Circle.angleChange (octaTangentTwoConnection.flat F).toCircle = Real.pi / 2 := by
  have h := polygonRotationAutPath_angleChange 4 (by omega)
  have hcongr :
      Circle.angleChange (octaTangentTwoConnection.flat F).toCircle =
        Circle.angleChange ((polygonRotationAutPath 4 (by omega)).map autToCircle.continuous) :=
    Circle.angleChange_congr _ _ fun t ↦ octaTangentTwoConnection_flat_toCircle_apply F t
  rw [hcongr, h]
  ring

/-- Composing the quarter-turn rotation `R` eight times yields the identity automorphism
(Section 6.3). -/
theorem octahedron_polygonRotation_pow_eight :
    (polygonRotation 4 (by omega)) ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, polygonRotation_pow_eq_one 4 (by omega),
    one_pow]

/-- **Section 6.3 total curvature degree**: Adding the eight identical flatness paths `H_R` yields
`8 H_R`, whose winding number is `2`. -/
theorem octahedron_totalFlatness_degree :
    Circle.degree (totalFlatnessLoop octahedronWithoutBoundary octaTangentTwoConnection) = 2 := by
  have hpt : ∀ t : I,
      totalFlatnessLoop octahedronWithoutBoundary octaTangentTwoConnection t =
        polygonRotationAutPathPow 4 (by omega) 2 t := by
    intro t
    rw [totalFlatnessLoop_apply, totalFlatness_apply, polygonRotationAutPathPow_apply]
    have hreindex :
        (∏ F : SimplexFaces octahedronComplex 2,
            (octaTangentTwoConnection.flat F).toCircle t) =
          ∏ _f : OctaFace, autToCircle (polygonRotationAutPath 4 (by omega) t) :=
      (Fintype.prod_equiv octaFaceEquivSimplexFaces _ _ fun _ ↦
        (octaTangentTwoConnection_flat_toCircle_apply _ t).symm).symm
    rw [hreindex, Finset.prod_const, Finset.card_univ]
    have hcard : Fintype.card OctaFace = 2 * 4 := by decide
    rw [hcard]
  exact (Circle.degree_congr _ _ hpt).trans (polygonRotationAutPath_mul_pow_degree 4 (by omega) 2)

end TangentBundle

/-! ### Part 2: Section 5.3 — The Spin Vector Field `X_s` on the Sphere -/

section SpinVectorField

/-- Link index of the spin vector field `X_s` at each vertex (Section 5.3):
`w ↦ r` (1 in `brgo`), `r ↦ g` (3 in `wbyg`), `g ↦ w` (0 in `wryo`),
`o ↦ b` (3 in `wgyb`), `b ↦ y` (2 in `woyr`), `y ↦ o` (1 in `bogr`). -/
def octaSpinIdx : OctaVertex → Fin 4
  | .w => 1
  | .r => 3
  | .g => 0
  | .o => 3
  | .b => 2
  | .y => 1

/-- Vertex values of the spin vector field `X_s` in `octaTangentZeroBundle`. -/
noncomputable def octaSpinVal (v : OctaVertex) : octaTangentZeroBundle.Fiber v :=
  octaLinkPoint v (octaSpinIdx v)

/-- Verification of the vertex value table of `X_s` in Section 5.3. -/
theorem octaSpinVal_vertex_table :
    octaLinkVertex .w (octaSpinIdx .w) = .r ∧
    octaLinkVertex .r (octaSpinIdx .r) = .g ∧
    octaLinkVertex .g (octaSpinIdx .g) = .w ∧
    octaLinkVertex .o (octaSpinIdx .o) = .b ∧
    octaLinkVertex .b (octaSpinIdx .b) = .y ∧
    octaLinkVertex .y (octaSpinIdx .y) = .o := by decide

private theorem octaSpin_adjacent (u v : OctaVertex) (hne : u ≠ v) (hnopp : v ≠ u.opp) :
    octaSpinIdx v = finNext (octaSpinIdx u + octaTransportShift u v) ∨
      octaSpinIdx u + octaTransportShift u v = finNext (octaSpinIdx v) := by
  simp only [finNext_eq_add_one]
  cases u <;> cases v <;> simp_all [octaSpinIdx, octaTransportShift]

private theorem octaSpin_step_sign (u v : OctaVertex) (hne : u ≠ v) (hnopp : v ≠ u.opp) :
    (octaSpinIdx v = finNext (octaSpinIdx u + octaTransportShift u v) ∧
      octaSpinIdx v + octaTransportShift v u = finNext (octaSpinIdx u) ∧
      octaSpinIdx u ≠ finNext (octaSpinIdx v + octaTransportShift v u)) ∨
    (octaSpinIdx u + octaTransportShift u v = finNext (octaSpinIdx v) ∧
      octaSpinIdx v ≠ finNext (octaSpinIdx u + octaTransportShift u v) ∧
      octaSpinIdx u = finNext (octaSpinIdx v + octaTransportShift v u)) := by
  simp only [finNext_eq_add_one]
  cases u <;> cases v <;> simp_all [octaSpinIdx, octaTransportShift]

/-- Signed quarter-turn step (`+1` clockwise or `-1` counterclockwise) of the spin vector field
`X_s` along each directed edge of `octahedronComplex`. -/
def octaSpinEdgeStep (e : DirEdge octahedronComplex) : ℤ :=
  if octaSpinIdx e.dst = octaSpinIdx e.src + octaTransportShift e.src e.dst + 1 then 1 else -1

/-- Reversing a directed edge negates `octaSpinEdgeStep`. -/
theorem octaSpinEdgeStep_symm (e : DirEdge octahedronComplex) :
    octaSpinEdgeStep e.symm = -octaSpinEdgeStep e := by
  have hnopp : e.dst ≠ e.src.opp := pair_mem_octahedronComplex_iff.mp e.pair_mem
  have h := octaSpin_step_sign e.src e.dst e.ne hnopp
  simp only [finNext_eq_add_one] at h
  rw [octaSpinEdgeStep, octaSpinEdgeStep]
  rcases h with ⟨h1, _, h3⟩ | ⟨_, h2, h3⟩ <;> split_ifs <;> simp_all

/-- **Section 5.3 edge-table verification (north edges)**:
`wr: yg (+1)`, `wg: rw (-1)`, `wo: wb (-1)`, `wb: ry (-1)`;
`rw: gr (-1)`, `gw: br (+1)`, `ow: br (+1)`, `bw: br (+1)`. -/
theorem octaSpinEdgeStep_north :
    octaSpinEdgeStep (octaDirEdge .w .r (by decide) (by simp)) = 1 ∧
    octaSpinEdgeStep (octaDirEdge .w .g (by decide) (by simp)) = -1 ∧
    octaSpinEdgeStep (octaDirEdge .w .o (by decide) (by simp)) = -1 ∧
    octaSpinEdgeStep (octaDirEdge .w .b (by decide) (by simp)) = -1 ∧
    octaSpinEdgeStep (octaDirEdge .r .w (by decide) (by simp)) = -1 ∧
    octaSpinEdgeStep (octaDirEdge .g .w (by decide) (by simp)) = 1 ∧
    octaSpinEdgeStep (octaDirEdge .o .w (by decide) (by simp)) = 1 ∧
    octaSpinEdgeStep (octaDirEdge .b .w (by decide) (by simp)) = 1 := by
  simp [octaSpinEdgeStep, octaSpinIdx, octaTransportShift]

/-- **Section 5.3 edge-table verification (south edges)**:
`yr: yg (+1)`, `yg: ow (+1)`, `yo: wb (-1)`, `yb: oy (+1)`;
`ry: go (-1)`, `gy: go (-1)`, `oy: bo (+1)`, `by: go (-1)`. -/
theorem octaSpinEdgeStep_south :
    octaSpinEdgeStep (octaDirEdge .y .r (by decide) (by simp)) = 1 ∧
    octaSpinEdgeStep (octaDirEdge .y .g (by decide) (by simp)) = 1 ∧
    octaSpinEdgeStep (octaDirEdge .y .o (by decide) (by simp)) = -1 ∧
    octaSpinEdgeStep (octaDirEdge .y .b (by decide) (by simp)) = 1 ∧
    octaSpinEdgeStep (octaDirEdge .r .y (by decide) (by simp)) = -1 ∧
    octaSpinEdgeStep (octaDirEdge .g .y (by decide) (by simp)) = -1 ∧
    octaSpinEdgeStep (octaDirEdge .o .y (by decide) (by simp)) = 1 ∧
    octaSpinEdgeStep (octaDirEdge .b .y (by decide) (by simp)) = -1 := by
  simp [octaSpinEdgeStep, octaSpinIdx, octaTransportShift]

/-- **Section 5.3 edge-table verification (equator edges)**:
`br: yg (+1)`, `rg: ow (+1)`, `go: wb (-1)`, `ob: ry (-1)`;
`rb: ry (-1)`, `gr: wg (-1)`, `og: ow (+1)`, `bo: yb (+1)`. -/
theorem octaSpinEdgeStep_equator :
    octaSpinEdgeStep (octaDirEdge .b .r (by decide) (by simp)) = 1 ∧
    octaSpinEdgeStep (octaDirEdge .r .g (by decide) (by simp)) = 1 ∧
    octaSpinEdgeStep (octaDirEdge .g .o (by decide) (by simp)) = -1 ∧
    octaSpinEdgeStep (octaDirEdge .o .b (by decide) (by simp)) = -1 ∧
    octaSpinEdgeStep (octaDirEdge .r .b (by decide) (by simp)) = -1 ∧
    octaSpinEdgeStep (octaDirEdge .g .r (by decide) (by simp)) = -1 ∧
    octaSpinEdgeStep (octaDirEdge .o .g (by decide) (by simp)) = 1 ∧
    octaSpinEdgeStep (octaDirEdge .b .o (by decide) (by simp)) = 1 := by
  simp [octaSpinEdgeStep, octaSpinIdx, octaTransportShift]

private noncomputable def octaSpinEdgePath (e : DirEdge octahedronComplex) :
    Path (octaTangentOneConnection.transport e (octaSpinVal e.src)) (octaSpinVal e.dst) :=
  let startIdx : Fin 4 := octaSpinIdx e.src + octaTransportShift e.src e.dst
  let endIdx : Fin 4 := octaSpinIdx e.dst
  have hsrc : octaTangentOneConnection.transport e (octaSpinVal e.src) =
      PolygonRealization.vertex startIdx :=
    octaTangentOneConnection_transport_octaLinkPoint e (octaSpinIdx e.src)
  if h : endIdx = finNext startIdx then
    (PolygonRealization.edgePath startIdx).cast hsrc
      (by rw [octaSpinVal, octaLinkPoint_eq_vertex]; exact congrArg PolygonRealization.vertex h)
  else
    have hprev : startIdx = finNext endIdx :=
      (octaSpin_adjacent e.src e.dst e.ne
        (pair_mem_octahedronComplex_iff.mp e.pair_mem)).resolve_left h
    (PolygonRealization.edgePath endIdx).symm.cast
      (by rw [hsrc, hprev]) (octaLinkPoint_eq_vertex e.dst endIdx)

private theorem octaSpinEdgePath_angleChange (e : DirEdge octahedronComplex) :
    Circle.angleChange
        ((octaSpinEdgePath e).map (polygonHomeomorphCircle 4 (by omega)).continuous) =
      (octaSpinEdgeStep e : ℝ) * (Real.pi / 2) := by
  have hpi : (2 * Real.pi / (4 : ℕ) : ℝ) = Real.pi / 2 := by norm_num; ring
  by_cases h :
      octaSpinIdx e.dst = finNext (octaSpinIdx e.src + octaTransportShift e.src e.dst)
  · have hstep : octaSpinEdgeStep e = 1 := by
      simp only [octaSpinEdgeStep, ← finNext_eq_add_one]
      exact ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)
    rw [hstep, Int.cast_one, one_mul]
    have hcongr :
        Circle.angleChange
            ((octaSpinEdgePath e).map (polygonHomeomorphCircle 4 (by omega)).continuous) =
          Circle.angleChange
            ((PolygonRealization.edgePath
                (octaSpinIdx e.src + octaTransportShift e.src e.dst)).map
              (polygonHomeomorphCircle 4 (by omega)).continuous) :=
      Circle.angleChange_congr _ _ fun t ↦ by
        change polygonHomeomorphCircle 4 (by omega) (octaSpinEdgePath e t) = _
        have heq : octaSpinEdgePath e =
            (PolygonRealization.edgePath
              (octaSpinIdx e.src + octaTransportShift e.src e.dst)).cast
              (octaTangentOneConnection_transport_octaLinkPoint e (octaSpinIdx e.src))
              (by
                rw [octaSpinVal, octaLinkPoint_eq_vertex]
                exact congrArg PolygonRealization.vertex h) := by
          dsimp only [octaSpinEdgePath]
          exact dite_eq_left_of_eq_true (eq_true h)
        rw [heq]
        rfl
    rw [hcongr, polygon_edgePath_angleChange 4 (by omega), hpi]
  · have hstep : octaSpinEdgeStep e = -1 := by
      simp only [octaSpinEdgeStep, ← finNext_eq_add_one]
      exact ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)
    rw [hstep, Int.cast_neg, Int.cast_one, neg_one_mul]
    have hprev :
        octaSpinIdx e.src + octaTransportShift e.src e.dst = finNext (octaSpinIdx e.dst) :=
      (octaSpin_adjacent e.src e.dst e.ne
        (pair_mem_octahedronComplex_iff.mp e.pair_mem)).resolve_left h
    have hcongr :
        Circle.angleChange
            ((octaSpinEdgePath e).map (polygonHomeomorphCircle 4 (by omega)).continuous) =
          Circle.angleChange
            (((PolygonRealization.edgePath (octaSpinIdx e.dst)).map
              (polygonHomeomorphCircle 4 (by omega)).continuous).symm) :=
      Circle.angleChange_congr _ _ fun t ↦ by
        change polygonHomeomorphCircle 4 (by omega) (octaSpinEdgePath e t) = _
        have heq : octaSpinEdgePath e =
            (PolygonRealization.edgePath (octaSpinIdx e.dst)).symm.cast
              ((octaTangentOneConnection_transport_octaLinkPoint e (octaSpinIdx e.src)).trans
                (congrArg (octaLinkPoint e.dst) hprev))
              (octaLinkPoint_eq_vertex e.dst (octaSpinIdx e.dst)) := by
          dsimp only [octaSpinEdgePath]
          exact dite_eq_right_of_eq_false (eq_false h)
        rw [heq]
        rfl
    rw [hcongr, Circle.angleChange_symm, polygon_edgePath_angleChange 4 (by omega), hpi]

/-- **Section 5.3 spin vector field (`X_s`)**: The concrete vector field on the octahedral tangent
bundle `octaTangentOneConnection`. -/
noncomputable def octaSpinVectorField : VectorField octaTangentOneConnection where
  val := octaSpinVal
  edgePath := octaSpinEdgePath
  edgePath_symm e := by
    let f : CircleTorsorEquiv (PolygonRealization 4 (by omega))
        (PolygonRealization 4 (by omega)) :=
      octaTangentOneConnection.transport e.symm
    apply polygon_path_homotopic_of_angleChange_eq
    have hlhs :
        Circle.angleChange
            ((octaSpinEdgePath e.symm).map (polygonHomeomorphCircle 4 (by omega)).continuous) =
          (octaSpinEdgeStep e.symm : ℝ) * (Real.pi / 2) :=
      octaSpinEdgePath_angleChange e.symm
    have hrhs :
        Circle.angleChange
            ((((((octaSpinEdgePath e).map
                (octaTangentOneConnection.transport e.symm).continuous).symm).cast
              rfl
              (octaTangentOneConnection.transport_symm_comp_apply e
                (octaSpinVal e.src)).symm).map
              (polygonHomeomorphCircle 4 (by omega)).continuous)) =
          Circle.angleChange
            ((((octaSpinEdgePath e).map f.continuous).map
              (polygonHomeomorphCircle 4 (by omega)).continuous).symm) :=
      Circle.angleChange_congr _ _ fun _ ↦ rfl
    have hmap :
        Circle.angleChange
            (((octaSpinEdgePath e).map f.continuous).map
              (polygonHomeomorphCircle 4 (by omega)).continuous) =
          Circle.angleChange
            ((octaSpinEdgePath e).map (polygonHomeomorphCircle 4 (by omega)).continuous) :=
      angleChange_polygon_map_aut f (octaSpinEdgePath e)
    refine (hlhs.trans ?_).trans hrhs.symm
    rw [octaSpinEdgeStep_symm e, Circle.angleChange_symm, hmap, octaSpinEdgePath_angleChange e]
    push_cast
    ring

/-- The angle change of `edgeSwirl octaSpinVectorField e` equals `octaSpinEdgeStep e * (π / 2)`. -/
theorem octaSpinVectorField_edgeSwirl_angleChange (e : DirEdge octahedronComplex) :
    Circle.angleChange (edgeSwirl octaSpinVectorField e) =
      (octaSpinEdgeStep e : ℝ) * (Real.pi / 2) := by
  let pHomeo := polygonHomeomorphCircle 4 (by omega)
  let c : Circle := (pHomeo (octaSpinVal e.dst))⁻¹
  have hcongr :
      Circle.angleChange (edgeSwirl octaSpinVectorField e) =
        Circle.angleChange
          ((Path.refl c).mul ((octaSpinEdgePath e).map pHomeo.continuous)) := by
    refine Circle.angleChange_congr _ _ fun t ↦ ?_
    rw [edgeSwirl_apply]
    exact (TopCircleTorsor.ofHomeomorphCircle_sdiv pHomeo
      (octaSpinEdgePath e t) (octaSpinVal e.dst)).trans (by rw [div_eq_mul_inv, mul_comm]; rfl)
  rw [hcongr, Circle.angleChange_mul, Circle.angleChange_refl, zero_add,
    octaSpinEdgePath_angleChange e]

/-- Signed quarter-turn swirling sum of `X_s` around each oriented face of the octahedron:
`+3` on `wrg` and `ybo`, and `-1` on the remaining six faces. -/
def octaSpinFaceSwirlSteps : OctaFace → ℤ
  | .wrg => 3
  | .ybo => 3
  | _ => -1

private theorem octaSpin_face_step_sum (f : OctaFace) :
    octaSpinEdgeStep (octahedronPointedFaces.edge12 f.toSimplexFace) +
      octaSpinEdgeStep (octahedronPointedFaces.edge23 f.toSimplexFace) +
      octaSpinEdgeStep (octahedronPointedFaces.edge31 f.toSimplexFace) =
    octaSpinFaceSwirlSteps f := by
  simp only [octaSpinEdgeStep, PointedOrientedFaces.edge12_src, PointedOrientedFaces.edge12_dst,
    PointedOrientedFaces.edge23_src, PointedOrientedFaces.edge23_dst,
    PointedOrientedFaces.edge31_src, PointedOrientedFaces.edge31_dst,
    octahedronPointedFaces_triple, OctaFace.triple_v₁, OctaFace.triple_v₂, OctaFace.triple_v₃]
  cases f <;> decide

/-- **Section 5.3 face swirling angle change**: On `wrg` and `ybo` the face swirling path has
angle change `3 * (π / 2)` (`gobr`, `+3/4` turn); on the other six faces it has angle change
`-(π / 2)` (`gr`, `-1/4` turn). -/
theorem octaSpinVectorField_faceSwirlCircle_angleChange (f : OctaFace) :
    Circle.angleChange
        (faceSwirlCircle octaSpinVectorField octahedronPointedFaces f.toSimplexFace) =
      (octaSpinFaceSwirlSteps f : ℝ) * (Real.pi / 2) := by
  rw [angleChange_faceSwirlCircle, octaSpinVectorField_edgeSwirl_angleChange,
    octaSpinVectorField_edgeSwirl_angleChange, octaSpinVectorField_edgeSwirl_angleChange]
  have hsum :
      ((octaSpinEdgeStep (octahedronPointedFaces.edge12 f.toSimplexFace) : ℝ) +
          (octaSpinEdgeStep (octahedronPointedFaces.edge23 f.toSimplexFace) : ℝ) +
          (octaSpinEdgeStep (octahedronPointedFaces.edge31 f.toSimplexFace) : ℝ)) =
        (octaSpinFaceSwirlSteps f : ℝ) := by
    exact_mod_cast octaSpin_face_step_sum f
  calc
    (octaSpinEdgeStep (octahedronPointedFaces.edge12 f.toSimplexFace) : ℝ) * (Real.pi / 2) +
        (octaSpinEdgeStep (octahedronPointedFaces.edge23 f.toSimplexFace) : ℝ) * (Real.pi / 2) +
        (octaSpinEdgeStep (octahedronPointedFaces.edge31 f.toSimplexFace) : ℝ) * (Real.pi / 2)
      = ((octaSpinEdgeStep (octahedronPointedFaces.edge12 f.toSimplexFace) : ℝ) +
          (octaSpinEdgeStep (octahedronPointedFaces.edge23 f.toSimplexFace) : ℝ) +
          (octaSpinEdgeStep (octahedronPointedFaces.edge31 f.toSimplexFace) : ℝ)) *
          (Real.pi / 2) := by ring
    _ = (octaSpinFaceSwirlSteps f : ℝ) * (Real.pi / 2) := by rw [hsum]

/-- The canonical `+3/4`-turn path `H_R^3` in `Circle` from `Circle.exp (2 * π / 4)` to `1`. -/
noncomputable def octaThreeQuarterSwirlPath (f : OctaFace) :
    Path (faceHolonomyCircle octaTangentOneConnection octahedronPointedFaces f.toSimplexFace)
      (1 : Circle) where
  toFun t := Circle.exp (2 * Real.pi / 4 + 3 * (2 * Real.pi / 4) * (t : ℝ))
  continuous_toFun := Circle.exp.continuous.comp (by fun_prop)
  source' := by
    rw [octaTangentOneConnection_faceHolonomyCircle]
    simp
  target' := by
    simp only [Set.Icc.coe_one, mul_one]
    rw [show (2 * Real.pi / 4 + 3 * (2 * Real.pi / 4) : ℝ) = 2 * Real.pi by ring,
      Circle.exp_two_pi]

/-- On the six faces with step `-1` (`wgo, wob, wbr, yrb, ygr, yog`), the face swirling path in
`Circle` is homotopic rel endpoints to `H_R⁻¹`, i.e., `(flat_F).toCircle.symm` (Section 6.3). -/
theorem octaSpinVectorField_faceSwirlCircle_homotopic_inv (f : OctaFace)
    (hf : octaSpinFaceSwirlSteps f = -1) :
    (faceSwirlCircle octaSpinVectorField octahedronPointedFaces f.toSimplexFace).Homotopic
      (octaTangentTwoConnection.flat f.toSimplexFace).toCircle.symm := by
  apply circle_path_homotopic_of_angleChange_eq
  rw [octaSpinVectorField_faceSwirlCircle_angleChange, hf, Circle.angleChange_symm,
    octaTangentTwoConnection_flat_angleChange]
  norm_num

/-- On the two singular faces (`wrg` and `ybo`), the face swirling path in `Circle` is homotopic
rel endpoints to the `+3/4`-turn path `H_R^3` (Section 6.3). -/
theorem octaSpinVectorField_faceSwirlCircle_homotopic_threeQuarters (f : OctaFace)
    (hf : octaSpinFaceSwirlSteps f = 3) :
    (faceSwirlCircle octaSpinVectorField octahedronPointedFaces f.toSimplexFace).Homotopic
      (octaThreeQuarterSwirlPath f) := by
  apply circle_path_homotopic_of_angleChange_eq
  rw [octaSpinVectorField_faceSwirlCircle_angleChange, hf]
  have hang := Circle.angleChange_eq_sub (octaThreeQuarterSwirlPath f)
    (θ := fun t : I ↦ 2 * Real.pi / 4 + 3 * (2 * Real.pi / 4) * (t : ℝ))
    (by fun_prop) (fun _ ↦ rfl)
  rw [hang]
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
  ring

/-- The four northern faces of the octahedron (`wbr, wrg, wgo, wob`). -/
def octaNorthFaces : Finset OctaFace :=
  {.wbr, .wrg, .wgo, .wob}

/-- The four southern faces of the octahedron (`yrb, ygr, yog, ybo`). -/
def octaSouthFaces : Finset OctaFace :=
  {.yrb, .ygr, .yog, .ybo}

private theorem prod_holonomy_four_faces (s : Finset OctaFace) (hs : s.card = 4) :
    (∏ f ∈ s,
        faceHolonomyCircle octaTangentOneConnection octahedronPointedFaces f.toSimplexFace) =
      1 := by
  calc
    (∏ f ∈ s, faceHolonomyCircle octaTangentOneConnection octahedronPointedFaces f.toSimplexFace)
      = ∏ _f ∈ s, Circle.exp (2 * Real.pi / 4) :=
          Finset.prod_congr rfl fun f _ ↦ octaTangentOneConnection_faceHolonomyCircle f
    _ = (Circle.exp (2 * Real.pi / 4)) ^ 4 := by rw [Finset.prod_const, hs]
    _ = 1 := by
          rw [← Circle.exp_natCast_mul, show ((4 : ℕ) : ℝ) * (2 * Real.pi / 4) = 2 * Real.pi by
            push_cast; ring, Circle.exp_two_pi]

/-- Product of the four northern face swirling paths in `Circle`, forming a loop at `1`. -/
noncomputable def octaNorthSwirlingLoop : Path (1 : Circle) 1 :=
  (pathProd octaNorthFaces
      (fun f : OctaFace ↦
        faceSwirlCircle octaSpinVectorField octahedronPointedFaces f.toSimplexFace)).cast
    (prod_holonomy_four_faces octaNorthFaces (by decide)).symm
    Finset.prod_const_one.symm

/-- Product of the four southern face swirling paths in `Circle`, forming a loop at `1`. -/
noncomputable def octaSouthSwirlingLoop : Path (1 : Circle) 1 :=
  (pathProd octaSouthFaces
      (fun f : OctaFace ↦
        faceSwirlCircle octaSpinVectorField octahedronPointedFaces f.toSimplexFace)).cast
    (prod_holonomy_four_faces octaSouthFaces (by decide)).symm
    Finset.prod_const_one.symm

/-- **Section 5.3 northern hemisphere cancellation**: The product of the four northern face
swirling paths (`gobr, gr, gr, gr`) is homotopic rel endpoints to `Path.refl 1` (and has winding
degree `0`). -/
theorem octaNorthSwirling_homotopic_refl :
    octaNorthSwirlingLoop.Homotopic (Path.refl 1) ∧ Circle.degree octaNorthSwirlingLoop = 0 := by
  have hang : Circle.angleChange octaNorthSwirlingLoop = 0 := by
    have hcongr :
        Circle.angleChange octaNorthSwirlingLoop =
          Circle.angleChange
            (pathProd octaNorthFaces
              (fun f : OctaFace ↦
                faceSwirlCircle octaSpinVectorField octahedronPointedFaces f.toSimplexFace)) :=
      Circle.angleChange_congr _ _ fun _ ↦ rfl
    rw [hcongr, angleChange_pathProd]
    have hsum :
        (∑ f ∈ octaNorthFaces,
            Circle.angleChange
              (faceSwirlCircle octaSpinVectorField octahedronPointedFaces f.toSimplexFace)) =
          ∑ f ∈ octaNorthFaces, (octaSpinFaceSwirlSteps f : ℝ) * (Real.pi / 2) :=
      Finset.sum_congr rfl fun f _ ↦ octaSpinVectorField_faceSwirlCircle_angleChange f
    rw [hsum, octaNorthFaces]
    simp [octaSpinFaceSwirlSteps]
    ring
  have hhom : octaNorthSwirlingLoop.Homotopic (Path.refl 1) :=
    circle_path_homotopic_of_angleChange_eq (hang.trans (Circle.angleChange_refl 1).symm)
  exact ⟨hhom, (Circle.degree_eq_of_homotopic hhom).trans (Circle.degree_refl 1)⟩

/-- **Section 5.3 southern hemisphere cancellation**: The product of the four southern face
swirling paths is homotopic rel endpoints to `Path.refl 1` (and has winding degree `0`). -/
theorem octaSouthSwirling_homotopic_refl :
    octaSouthSwirlingLoop.Homotopic (Path.refl 1) ∧ Circle.degree octaSouthSwirlingLoop = 0 := by
  have hang : Circle.angleChange octaSouthSwirlingLoop = 0 := by
    have hcongr :
        Circle.angleChange octaSouthSwirlingLoop =
          Circle.angleChange
            (pathProd octaSouthFaces
              (fun f : OctaFace ↦
                faceSwirlCircle octaSpinVectorField octahedronPointedFaces f.toSimplexFace)) :=
      Circle.angleChange_congr _ _ fun _ ↦ rfl
    rw [hcongr, angleChange_pathProd]
    have hsum :
        (∑ f ∈ octaSouthFaces,
            Circle.angleChange
              (faceSwirlCircle octaSpinVectorField octahedronPointedFaces f.toSimplexFace)) =
          ∑ f ∈ octaSouthFaces, (octaSpinFaceSwirlSteps f : ℝ) * (Real.pi / 2) :=
      Finset.sum_congr rfl fun f _ ↦ octaSpinVectorField_faceSwirlCircle_angleChange f
    rw [hsum, octaSouthFaces]
    simp [octaSpinFaceSwirlSteps]
    ring
  have hhom : octaSouthSwirlingLoop.Homotopic (Path.refl 1) :=
    circle_path_homotopic_of_angleChange_eq (hang.trans (Circle.angleChange_refl 1).symm)
  exact ⟨hhom, (Circle.degree_eq_of_homotopic hhom).trans (Circle.degree_refl 1)⟩

end SpinVectorField

/-! ### Part 3: Section 6.3 — Calculation on the Sphere -/

section TotalIndexCalculation

/-- Per-face index formula for `octaSpinVectorField`: `1` on `wrg` and `ybo`, `0` on the other
six faces. -/
theorem octaSpinVectorField_faceIndex_eq (f : OctaFace) :
    faceIndex octaTangentTwoConnection octaSpinVectorField f.toSimplexFace =
      if f = .wrg ∨ f = .ybo then 1 else 0 := by
  rw [faceIndex_def]
  apply circle_degree_eq_of_angleChange
  rw [faceIndexLoop_def, Circle.angleChange_trans, octaTangentTwoConnection_flat_angleChange,
    octaSpinVectorField_faceSwirlCircle_angleChange]
  cases f <;> simp [octaSpinFaceSwirlSteps] <;> ring

/-- **Section 6.3 per-face indices**: Explicit vector-field index of `X_s` on all eight faces of
the octahedron (`1` on `wrg` and `ybo`, `0` on `wgo, wob, wbr, yrb, ygr, yog`). -/
theorem octaSpinVectorField_faceIndex :
    faceIndex octaTangentTwoConnection octaSpinVectorField OctaFace.wrg.toSimplexFace = 1 ∧
    faceIndex octaTangentTwoConnection octaSpinVectorField OctaFace.wgo.toSimplexFace = 0 ∧
    faceIndex octaTangentTwoConnection octaSpinVectorField OctaFace.wob.toSimplexFace = 0 ∧
    faceIndex octaTangentTwoConnection octaSpinVectorField OctaFace.wbr.toSimplexFace = 0 ∧
    faceIndex octaTangentTwoConnection octaSpinVectorField OctaFace.ybo.toSimplexFace = 1 ∧
    faceIndex octaTangentTwoConnection octaSpinVectorField OctaFace.yrb.toSimplexFace = 0 ∧
    faceIndex octaTangentTwoConnection octaSpinVectorField OctaFace.ygr.toSimplexFace = 0 ∧
    faceIndex octaTangentTwoConnection octaSpinVectorField OctaFace.yog.toSimplexFace = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [octaSpinVectorField_faceIndex_eq]

/-- **Section 6.3 total index**: The total index of the spin vector field `X_s` on the octahedron
is `2`. -/
theorem octaSpinVectorField_totalIndex :
    totalIndex octaTangentTwoConnection octaSpinVectorField = 2 := by
  rw [totalIndex_eq_sum]
  have hreindex :
      (∑ F : SimplexFaces octahedronComplex 2,
          faceIndex octaTangentTwoConnection octaSpinVectorField F) =
        ∑ f : OctaFace,
          faceIndex octaTangentTwoConnection octaSpinVectorField f.toSimplexFace :=
    (Fintype.sum_equiv octaFaceEquivSimplexFaces _ _ fun f ↦ by
      simp [octaFaceEquivSimplexFaces_apply]).symm
  rw [hreindex]
  have hsum :
      (∑ f : OctaFace,
          faceIndex octaTangentTwoConnection octaSpinVectorField f.toSimplexFace) =
        ∑ f : OctaFace, (if f = .wrg ∨ f = .ybo then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun f _ ↦ octaSpinVectorField_faceIndex_eq f
  rw [hsum]
  decide

/-- **Section 6.3 witness of Theorem 6.9 on the octahedral 2-sphere**: Both the winding number of
total flatness and the total index of `X_s` equal `2 = χ(S²)`. -/
theorem octahedron_totalFlatness_eq_totalIndex :
    Circle.degree (totalFlatnessLoop octahedronWithoutBoundary octaTangentTwoConnection) = 2 ∧
    totalIndex octaTangentTwoConnection octaSpinVectorField = 2 :=
  ⟨octahedron_totalFlatness_degree, octaSpinVectorField_totalIndex⟩

end TotalIndexCalculation

end

end Papers.arxiv_2504_20363
