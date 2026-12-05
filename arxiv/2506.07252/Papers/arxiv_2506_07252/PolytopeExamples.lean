module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Kenderov, Oleg Mushkarov, Nikolai
   Nikolov, "A Generalization of a Classical Geometric Extremum Problem", arXiv:2506.07252,
   https://arxiv.org/abs/2506.07252. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07252.PlanarGeometry
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Convex Polytope Examples and Exterior Angle Chord Bound

This module formalizes Section 4 Lemma 28, Example 1 (a regular-symmetry
tetrahedron in `ℝ³` with interior point `O`), and Example 2 (a right triangle in `ℝ²` with
exterior point `O`) from Kenderov, Mushkarov, and Nikolov (`arXiv:2506.07252`), using standard Lean
axioms only:

- **Lemma 28 (`lemma_l9_exterior_angle_bound`)**: when `O` lies outside the acute
  angle `∠AEB` (`0 < θ < π/2`), `B ∈ [OA]`, and the Concurrent Perpendiculars Property holds for
  `EA`, `EB`, and `AB` at `A, B, O`, we have `2 |OA| / |AB| ≤ 1 + 1 / sin θ`.
- **Example 1 (`example1_tetrahedron_unique_global_max`)**: for the tetrahedron `C` in `ℝ³` with
  vertices `A₁ = (1, -1, 0)`, `A₂ = (1, 1, 0)`, `A₃ = (-1, 0, 1)`, `A₄ = (-1, 0, -1)` and
  interior point `O = (0, 0, 0)`, the segment between midpoints `A* = (1, 0, 0)` and
  `B* = (-1, 0, 0)` of `[A₁A₂]` and `[A₃A₄]` has length `2` and is the unique global maximizer
  among all chords through `O`, strictly exceeding the four vertex chords (length `4√2 / 3 < 2`)
  and the other two opposite-skew-edge midpoint chords (length `√2 < 2`); neither `A*` nor `B*`
  is a vertex of `C`.
- **Example 2 (`example2_triangle_exterior_global_max_no_vertex`)**: for the right triangle `C`
  in `ℝ²` with vertices `P = (0, 0)`, `Q = (6, 0)`, `R = (0, 2)` and exterior point `O = (0, 3)`,
  the chord `[AB]` with `A = (3, 0)` and `B = (3/2, 3/2)` (`B ∈ [OA]`) has length `√(9/2) > 2`,
  while every chord through `O` meeting a vertex of `C` has length at most `2 = |PR|`, so no
  global maximizer has a vertex endpoint.

## Main declarations

- `E3`: canonical Euclidean 3-space `EuclideanSpace ℝ (Fin 3)`.
- `lemma_l9_exterior_angle_outside`, `lemma_l9_exterior_angle_bound`:
  Section 4 Lemma 28.
- `example1_tetrahedron_unique_global_max`: Section 4 Example 1.
- `example2_triangle_exterior_global_max_no_vertex`: Section 4 Example 2.

## Source correspondence

`kmn.tex` (Section 4, lines 1120–1213):
- Example 1 (lines 1120–1140): `example1_tetrahedron_unique_global_max`.
- Example 2 (lines 1146–1148): `example2_triangle_exterior_global_max_no_vertex`.
- Lemma 28 (`\label{l9}`, lines 1188–1213): `lemma_l9_exterior_angle_outside`,
  `lemma_l9_exterior_angle_bound`.

## Formalization Notes

In Example 1 (`kmn.tex`, line 1131), the paper states that the four chords through `O = (0, 0, 0)`
passing through the vertices `A₁ = (1, -1, 0)`, `A₂ = (1, 1, 0)`, `A₃ = (-1, 0, 1)`, and
`A₄ = (-1, 0, -1)` have length `4√5 / 5`. The opposite endpoints on the boundary are
`(-1/3, 1/3, 0)`, `(-1/3, -1/3, 0)`, `(1/3, 0, -1/3)`, and `(1/3, 0, 1/3)`, so the true Euclidean
length of each of the four vertex chords is `(4 / 3) √2 = 4√2 / 3 ≈ 1.8856 < 2` rather than
`4√5 / 5 ≈ 1.7889 < 2`. The qualitative conclusion `< 2 = |AB|` remains valid;
`example1_tetrahedron_unique_global_max` proves the exact length `4 * Real.sqrt 2 / 3 < 2` and
records `4 * Real.sqrt 2 / 3 ≠ 4 * Real.sqrt 5 / 5`.
-/

public section

open Set Filter Topology
open scoped Real InnerProductSpace

namespace Papers.arxiv_2506_07252

/-! ### Section 4, Lemma 28: Exterior angle CPP chord bound -/

section ExteriorAngleLemma

private lemma e2_ortho_decomp {e : E2} (he : ⟪e, e⟫_ℝ = 1) (w : E2) :
    w = ⟪e, w⟫_ℝ • e + ⟪rot90 e, w⟫_ℝ • rot90 e := by
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at he
    simp only [RCLike.inner_apply, conj_trivial] at he
    linarith [sq (e 0), sq (e 1)]
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, rot90_apply_zero, rot90_apply_one,
      Fin.zero_eta]
    conv_lhs => rw [← mul_one (w 0), ← he_sq]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, rot90_apply_zero, rot90_apply_one,
      Fin.mk_one]
    conv_lhs => rw [← mul_one (w 1), ← he_sq]
    ring

private lemma e2_norm_sq_ortho {e : E2} (he : ⟪e, e⟫_ℝ = 1) (w : E2) :
    ‖w‖ ^ 2 = ⟪e, w⟫_ℝ ^ 2 + ⟪rot90 e, w⟫_ℝ ^ 2 := by
  have hw := e2_ortho_decomp he w
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [hw]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, inner_rot90_self, inner_self_rot90, inner_rot90_rot90, he]
  ring

private lemma exists_unitDir_eq {n : E2} (hn : ‖n‖ = 1) : ∃ φ : ℝ, unitDir φ = n := by
  have hsq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have h1 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    linarith [sq (n 0), sq (n 1)]
  have hn0_le : n 0 ≤ 1 := by nlinarith [sq_nonneg (n 1), sq_nonneg (n 0 - 1)]
  have hn0_ge : -1 ≤ n 0 := by nlinarith [sq_nonneg (n 1), sq_nonneg (n 0 + 1)]
  let α : ℝ := Real.arccos (n 0)
  have hcos_α : Real.cos α = n 0 := Real.cos_arccos hn0_ge hn0_le
  have hsin_α : Real.sin α = |n 1| := by
    rw [Real.sin_arccos, show 1 - n 0 ^ 2 = n 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  refine ⟨if 0 ≤ n 1 then α else -α, ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, unitDir_apply_zero]
    split_ifs <;> simp [hcos_α]
  · simp only [Fin.mk_one, unitDir_apply_one]
    split_ifs with hnonneg
    · rw [hsin_α, abs_of_nonneg hnonneg]
    · push Not at hnonneg
      rw [Real.sin_neg, hsin_α, abs_of_neg hnonneg, neg_neg]

/-- When `B` lies strictly between `O` and `A` (`B ∈ segment ℝ O A`, `B ≠ O`, `A ≠ B`), `O` lies
strictly outside the closed sector spanned by `A - E` and `B - E`:
`O - E = a • (A - E) + b • (B - E)` with `a < 0` and `0 < b`. -/
theorem lemma_l9_exterior_angle_outside {A B O E : E2}
    (hB_seg : B ∈ segment ℝ O A) (hBO : B ≠ O) (hAB : A ≠ B) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ O - E = a • (A - E) + b • (B - E) := by
  rw [segment_eq_image] at hB_seg
  rcases hB_seg with ⟨t, ht, hB_eq⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hBO
    simpa using hB_eq.symm
  have ht1 : t ≠ 1 := by
    rintro rfl
    apply hAB
    simpa using hB_eq
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
  refine ⟨-(t / (1 - t)), (1 - t)⁻¹, neg_lt_zero.mpr (div_pos ht_pos h1t_pos),
    inv_pos.mpr h1t_pos, ?_⟩
  have hO_comb : (1 - t) • O = B - t • A := eq_sub_of_add_eq hB_eq
  have hO_eq : O = (1 - t)⁻¹ • (B - t • A) := by
    rw [← hO_comb, inv_smul_smul₀ h1t_pos.ne']
  rw [hO_eq]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [h1t_pos.ne']
  ring

/-- **Lemma 28** (`\label{l9}`, lines 1188–1213):
let `A, B, O, E ∈ E2` be such that `B ∈ segment ℝ O A` (`B ≠ O`, `A ≠ B`, `E ≠ A`, `E ≠ B`),
`0 < θ < π / 2` where `θ = InnerProductGeometry.angle (A - E) (B - E)` (so `O` lies outside
`∠AEB`), and the Concurrent Perpendiculars Property holds for the lines `EA`, `EB`, and `AB` at
`A, B, O`. Then `(2 * dist O A) / dist A B ≤ 1 + 1 / Real.sin θ`. -/
theorem lemma_l9_exterior_angle_bound {A B O E : E2}
    (hB_seg : B ∈ segment ℝ O A) (hBO : B ≠ O) (hAB : A ≠ B)
    (hEA : E ≠ A) (hEB : E ≠ B)
    (hθ_pos : 0 < InnerProductGeometry.angle (A - E) (B - E))
    (hθ_lt : InnerProductGeometry.angle (A - E) (B - E) < Real.pi / 2)
    (hcpp : ConcurrentPerpendiculars
      (AffineSubspace.mk' E (Submodule.span ℝ {A - E}))
      (AffineSubspace.mk' E (Submodule.span ℝ {B - E}))
      (AffineSubspace.mk' O (Submodule.span ℝ {A - O})) A B O) :
    (2 * dist O A) / dist A B ≤
      1 + 1 / Real.sin (InnerProductGeometry.angle (A - E) (B - E)) := by
  set u : E2 := A - E
  set v : E2 := B - E
  set rA : ℝ := ‖u‖
  set rB : ℝ := ‖v‖
  set θ : ℝ := InnerProductGeometry.angle u v
  have hu : u ≠ 0 := sub_ne_zero.mpr hEA.symm
  have hv : v ≠ 0 := sub_ne_zero.mpr hEB.symm
  have hrA : 0 < rA := norm_pos_iff.mpr hu
  have hrB : 0 < rB := norm_pos_iff.mpr hv
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  set e₁ : E2 := rA⁻¹ • u
  have he1_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrA.le), inv_mul_cancel₀ hrA.ne']
  have he1_inner : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he1_norm, one_pow]
  have hu_eq : u = rA • e₁ := by
    dsimp [e₁]; rw [smul_smul, mul_inv_cancel₀ hrA.ne', one_smul]
  have he1_v : ⟪e₁, v⟫_ℝ = rB * Real.cos θ := by
    dsimp [e₁]
    rw [inner_smul_left, conj_trivial, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm u v]
    change rA⁻¹ * (Real.cos θ * (rA * rB)) = rB * Real.cos θ
    field_simp [hrA.ne']
  have hrot_v_sq : ⟪rot90 e₁, v⟫_ℝ ^ 2 = (rB * Real.sin θ) ^ 2 := by
    have hnorm_v := e2_norm_sq_ortho he1_inner v
    change rB ^ 2 = ⟪e₁, v⟫_ℝ ^ 2 + ⟪rot90 e₁, v⟫_ℝ ^ 2 at hnorm_v
    rw [he1_v] at hnorm_v
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    linear_combination -hnorm_v - rB ^ 2 * hsc
  set e₂ : E2 := if ⟪rot90 e₁, v⟫_ℝ = rB * Real.sin θ then rot90 e₁ else -rot90 e₁
  have he2_inner : ⟪e₂, e₂⟫_ℝ = 1 := by
    dsimp [e₂]
    split_ifs <;> simp [he1_norm]
  have he12_inner : ⟪e₁, e₂⟫_ℝ = 0 := by
    dsimp [e₂]
    split_ifs <;> simp
  have he21_inner : ⟪e₂, e₁⟫_ℝ = 0 := by
    rw [real_inner_comm, he12_inner]
  have he2_v : ⟪e₂, v⟫_ℝ = rB * Real.sin θ := by
    dsimp [e₂]
    split_ifs with hpos
    · exact hpos
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrot_v_sq with h1 | h2
      · exact False.elim (hpos h1)
      · simp [h2]
  have hortho_e2 (w : E2) : w = ⟪e₁, w⟫_ℝ • e₁ + ⟪e₂, w⟫_ℝ • e₂ := by
    have hw := e2_ortho_decomp he1_inner w
    dsimp [e₂]
    split_ifs
    · exact hw
    · simp only [inner_neg_left, smul_neg, neg_smul, neg_neg]
      exact hw
  have hv_eq : v = (rB * Real.cos θ) • e₁ + (rB * Real.sin θ) • e₂ := by
    conv_lhs => rw [hortho_e2 v, he1_v, he2_v]
  rw [segment_eq_image] at hB_seg
  rcases hB_seg with ⟨t, ht, hB_eq⟩
  dsimp only at hB_eq
  have ht0 : t ≠ 0 := by rintro rfl; apply hBO; simpa using hB_eq.symm
  have ht1 : t ≠ 1 := by rintro rfl; apply hAB; simpa using hB_eq
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
  have hOA_vec : O - A = (1 - t)⁻¹ • (B - A) := by
    have h1 : (1 - t) • (O - A) = B - A := by
      calc (1 - t) • (O - A) = ((1 - t) • O + t • A) - A := by module
        _ = B - A := by rw [hB_eq]
    rw [← h1, inv_smul_smul₀ h1t_pos.ne']
  have hOB_vec : O - B = (t / (1 - t)) • (B - A) := by
    calc O - B = (O - A) - (B - A) := by abel
      _ = ((1 - t)⁻¹ - 1) • (B - A) := by rw [hOA_vec, sub_smul, one_smul]
      _ = (t / (1 - t)) • (B - A) := by
          congr 1; field_simp [h1t_pos.ne']; ring
  have hBA_ne : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hBA_norm_pos : 0 < ‖B - A‖ := norm_pos_iff.mpr hBA_ne
  obtain ⟨φ, hφ_eq⟩ := exists_unitDir_eq (n := ‖B - A‖⁻¹ • (B - A)) (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hBA_norm_pos.le),
      inv_mul_cancel₀ hBA_norm_pos.ne'])
  have hBA_unit : B - A = ‖B - A‖ • unitDir φ := by
    rw [hφ_eq, smul_smul, mul_inv_cancel₀ hBA_norm_pos.ne', one_smul]
  have hAO : A - O = -((1 - t)⁻¹ * ‖B - A‖) • unitDir φ := by
    calc A - O = -(O - A) := (neg_sub O A).symm
      _ = -((1 - t)⁻¹ • (B - A)) := by rw [hOA_vec]
      _ = -((1 - t)⁻¹ • (‖B - A‖ • unitDir φ)) := by conv_lhs => rw [hBA_unit]
      _ = -((1 - t)⁻¹ * ‖B - A‖) • unitDir φ := by module
  have hspan_ray : AffineSubspace.mk' O (Submodule.span ℝ {A - O}) = rayLine O φ := by
    ext X
    rw [mem_rayLine_iff, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨-c * (1 - t)⁻¹ * ‖B - A‖, ?_⟩
      have hX : X = O + c • (A - O) := eq_add_of_sub_eq' hc.symm
      rw [hX, hAO]
      module
    · rintro ⟨c, rfl⟩
      refine ⟨-c * (1 - t) * ‖B - A‖⁻¹, ?_⟩
      rw [add_sub_cancel_left, hAO, smul_smul]
      congr 1; field_simp [h1t_pos.ne', hBA_norm_pos.ne']
  have hBA_vec : B - A = (rB * Real.cos θ - rA) • e₁ + (rB * Real.sin θ) • e₂ := by
    calc B - A = v - u := by dsimp [u, v]; abel
      _ = ((rB * Real.cos θ) • e₁ + (rB * Real.sin θ) • e₂) - rA • e₁ := by rw [hv_eq, hu_eq]
      _ = (rB * Real.cos θ - rA) • e₁ + (rB * Real.sin θ) • e₂ := by rw [sub_smul]; abel
  have h_u_rot_v_sq : ⟪u, rot90 v⟫_ℝ ^ 2 = (rA * rB * Real.sin θ) ^ 2 := by
    have hrot_v : rot90 v = (rB * Real.cos θ) • rot90 e₁ + (rB * Real.sin θ) • rot90 e₂ := by
      simp only [hv_eq, rot90_add, rot90_smul]
    have he1_rote2_sq : ⟪e₁, rot90 e₂⟫_ℝ ^ 2 = 1 := by
      dsimp [e₂]; split_ifs
      · rw [rot90_rot90, inner_neg_right, he1_inner]; norm_num
      · rw [rot90_neg, rot90_rot90, neg_neg, he1_inner]; norm_num
    have h_uv : ⟪u, rot90 v⟫_ℝ = rA * (rB * Real.sin θ) * ⟪e₁, rot90 e₂⟫_ℝ := by
      simp only [hu_eq, hrot_v, inner_smul_left, conj_trivial, inner_add_right, inner_smul_right,
        inner_self_rot90, mul_zero, zero_add]
      ring
    rw [h_uv]
    calc (rA * (rB * Real.sin θ) * ⟪e₁, rot90 e₂⟫_ℝ) ^ 2
        = (rA * rB * Real.sin θ) ^ 2 * ⟪e₁, rot90 e₂⟫_ℝ ^ 2 := by ring
      _ = (rA * rB * Real.sin θ) ^ 2 := by rw [he1_rote2_sq, mul_one]
  have h_skew : ⟪u, rot90 v⟫_ℝ + ⟪v, rot90 u⟫_ℝ = 0 := by
    have h0 := inner_self_rot90 (u + v)
    rw [rot90_add, inner_add_left, inner_add_right, inner_add_right,
      inner_self_rot90, inner_self_rot90] at h0
    linarith
  have h_uv_rot_eq : ⟪u, rot90 (B - A)⟫_ℝ = ⟪v, rot90 (B - A)⟫_ℝ := by
    have hBA_vu : B - A = v - u := by dsimp [u, v]; abel
    rw [hBA_vu, rot90_sub, inner_sub_right, inner_sub_right, inner_self_rot90, inner_self_rot90]
    linarith
  have h_u_rot_ne : ⟪u, rot90 (B - A)⟫_ℝ ≠ 0 := by
    have h1 : ⟪u, rot90 (B - A)⟫_ℝ = ⟪u, rot90 v⟫_ℝ := by
      have hBA_vu : B - A = v - u := by dsimp [u, v]; abel
      rw [hBA_vu, rot90_sub, inner_sub_right, inner_self_rot90, sub_zero]
    intro h0
    rw [h1] at h0
    have hpos : 0 < (rA * rB * Real.sin θ) ^ 2 := by positivity
    rw [← h_u_rot_v_sq, h0] at hpos
    norm_num at hpos
  have h1_rot : ⟪u, rot90 (unitDir φ)⟫_ℝ ≠ 0 := by
    intro h0
    have : ⟪u, rot90 (B - A)⟫_ℝ = 0 := by
      rw [hBA_unit, rot90_smul, inner_smul_right, h0, mul_zero]
    exact h_u_rot_ne this
  have h_den_eq : ⟪u, rot90 (unitDir φ)⟫_ℝ = ⟪v, rot90 (unitDir φ)⟫_ℝ := by
    simp only [hφ_eq, rot90_smul, inner_smul_right, h_uv_rot_eq]
  have h2_rot : ⟪v, rot90 (unitDir φ)⟫_ℝ ≠ 0 := h_den_eq ▸ h1_rot
  rw [hspan_ray] at hcpp
  have hcpp_eq : ⟪u, A - O⟫_ℝ / ⟪u, rot90 (unitDir φ)⟫_ℝ =
      ⟪v, B - O⟫_ℝ / ⟪v, rot90 (unitDir φ)⟫_ℝ :=
    (concurrentPerpendiculars_iff_perp_points_eq
      (P₁ := E) (P₂ := E) (A₀ := A) (B₀ := B) (O := O) h1_rot h2_rot).mp hcpp
  have h_u_BA : ⟪u, B - A⟫_ℝ = rA * (rB * Real.cos θ - rA) := by
    simp only [hu_eq, hBA_vec, inner_smul_left, conj_trivial, inner_add_right, inner_smul_right,
      he1_inner, he12_inner]
    ring
  have h_v_BA : ⟪v, B - A⟫_ℝ = rB * (rB - rA * Real.cos θ) := by
    simp only [hv_eq, hBA_vec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, he1_inner, he2_inner, he12_inner, he21_inner]
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    linear_combination rB ^ 2 * hsc
  have hAO_eq : A - O = (-(1 - t)⁻¹) • (B - A) := by rw [← neg_sub, hOA_vec, neg_smul]
  have hBO_eq : B - O = (-(t / (1 - t))) • (B - A) := by rw [← neg_sub, hOB_vec, neg_smul]
  rw [hAO_eq, hBO_eq, inner_smul_right, inner_smul_right, h_u_BA, h_v_BA, ← h_den_eq] at hcpp_eq
  have h_num_eq : -(1 - t)⁻¹ * (rA * (rB * Real.cos θ - rA)) =
      -(t / (1 - t)) * (rB * (rB - rA * Real.cos θ)) :=
    (div_left_inj₀ h1_rot).mp hcpp_eq
  have hBA_sq : ⟪B - A, B - A⟫_ℝ = rA ^ 2 - 2 * rA * rB * Real.cos θ + rB ^ 2 := by
    simp only [hBA_vec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, he1_inner, he2_inner, he12_inner, he21_inner]
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    linear_combination rB ^ 2 * hsc
  have hBA_sq_pos : 0 < ⟪B - A, B - A⟫_ℝ := real_inner_self_pos.mpr hBA_ne
  have h1t_inv : (1 - t)⁻¹ =
      (rB * (rB - rA * Real.cos θ)) / (rA ^ 2 - 2 * rA * rB * Real.cos θ + rB ^ 2) := by
    have hmul : (1 - t) * (-(1 - t)⁻¹ * (rA * (rB * Real.cos θ - rA))) =
        (1 - t) * (-(t / (1 - t)) * (rB * (rB - rA * Real.cos θ))) := by rw [h_num_eq]
    have h1 : -(rA * (rB * Real.cos θ - rA)) = -t * (rB * (rB - rA * Real.cos θ)) := by
      have hc1 : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ h1t_pos.ne'
      have hc2 : (1 - t) * (t / (1 - t)) = t := mul_div_cancel₀ t h1t_pos.ne'
      linear_combination hmul + (rA * (rB * Real.cos θ - rA)) * hc1 -
        (rB * (rB - rA * Real.cos θ)) * hc2
    have h2 : (1 - t) * (rB * (rB - rA * Real.cos θ)) =
        rA ^ 2 - 2 * rA * rB * Real.cos θ + rB ^ 2 := by
      linear_combination -h1
    have hden_pos : 0 < rA ^ 2 - 2 * rA * rB * Real.cos θ + rB ^ 2 := by
      rw [← hBA_sq]; exact hBA_sq_pos
    have hnum_pos : 0 < rB * (rB - rA * Real.cos θ) := by
      have : 0 < (1 - t) * (rB * (rB - rA * Real.cos θ)) := by rw [h2]; exact hden_pos
      exact pos_of_mul_pos_right this h1t_pos.le
    rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff hnum_pos.ne']
    exact h2
  have hdist_ratio : dist O A / dist A B = (1 - t)⁻¹ := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev A B, hOA_vec, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr h1t_pos.le), mul_div_cancel_right₀ _ hBA_norm_pos.ne']
  have hgoal_rewrite : (2 * dist O A) / dist A B =
      (2 * (rB * (rB - rA * Real.cos θ))) / (rA ^ 2 - 2 * rA * rB * Real.cos θ + rB ^ 2) := by
    rw [mul_div_assoc, hdist_ratio, h1t_inv, mul_div_assoc]; ring
  rw [hgoal_rewrite]
  have h1sin_pos : 0 < 1 + Real.sin θ := by linarith
  have hden_pos : 0 < rA ^ 2 - 2 * rA * rB * Real.cos θ + rB ^ 2 := by
    rw [← hBA_sq]; exact hBA_sq_pos
  have hrhs_eq : 1 + 1 / Real.sin θ = (1 + Real.sin θ) / Real.sin θ := by
    field_simp [hsin.ne']; ring
  rw [hrhs_eq, div_le_div_iff₀ hden_pos hsin]
  have hsq : 0 ≤ ((1 + Real.sin θ) * rA - Real.cos θ * rB) ^ 2 := sq_nonneg _
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hpoly : 0 ≤ (1 + Real.sin θ) *
      ((1 + Real.sin θ) * (rA ^ 2 - 2 * rA * rB * Real.cos θ + rB ^ 2) -
        2 * (rB * (rB - rA * Real.cos θ)) * Real.sin θ) := by
    linear_combination hsq + rB ^ 2 * hsc
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hpoly h1sin_pos)

end ExteriorAngleLemma

/-! ### Shared Euclidean interior exclusion helper -/

section FrontierHelpers

private lemma not_mem_interior_of_inner_eq_max {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {v x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hv : v ≠ 0) (hbd : ∀ y ∈ S, ⟪v, y⟫_ℝ ≤ c) (heq : ⟪v, x⟫_ℝ = c) :
    x ∉ interior S := by
  intro hx
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa [zero_smul, add_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (htend.eventually (mem_interior_iff_mem_nhds.mp hx))
  have hmem : x + (δ / 2) • v ∈ S := by
    have hlt : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    exact hball hlt
  have hle := hbd _ hmem
  rw [inner_add_right, inner_smul_right, heq] at hle
  have hvv : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.mpr hv
  nlinarith [half_pos hδ_pos]

end FrontierHelpers

/-! ### Section 4, Example 1: Tetrahedron in `ℝ³` (`kmn.tex`, lines 1120–1140) -/

section Example1Tetrahedron

/-- Canonical Euclidean 3-space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable abbrev tetA₁ : E3 := !₂[1, -1, 0]
private noncomputable abbrev tetA₂ : E3 := !₂[1, 1, 0]
private noncomputable abbrev tetA₃ : E3 := !₂[-1, 0, 1]
private noncomputable abbrev tetA₄ : E3 := !₂[-1, 0, -1]

private noncomputable def tetSet : Set E3 :=
  convexHull ℝ ({tetA₁, tetA₂, tetA₃, tetA₄} : Set E3)

private def tetHProp (x : E3) : Prop :=
  (-x 0 + 2 * x 1 ≤ 1) ∧ (-x 0 - 2 * x 1 ≤ 1) ∧ (x 0 - 2 * x 2 ≤ 1) ∧ (x 0 + 2 * x 2 ≤ 1)

private def tetIntProp (x : E3) : Prop :=
  (-x 0 + 2 * x 1 < 1) ∧ (-x 0 - 2 * x 1 < 1) ∧ (x 0 - 2 * x 2 < 1) ∧ (x 0 + 2 * x 2 < 1)

private lemma mem_tetSet_iff {x : E3} : x ∈ tetSet ↔ tetHProp x := by
  constructor
  · intro hx
    have hconv : Convex ℝ {y : E3 | tetHProp y} := by
      intro y hy z hz a b ha hb hab
      rw [Set.mem_ofPred_eq, tetHProp] at hy hz ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
    have hsub : ({tetA₁, tetA₂, tetA₃, tetA₄} : Set E3) ⊆ {y : E3 | tetHProp y} := by
      intro y hy
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        (simp only [mem_ofPred_eq, tetHProp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]; norm_num)
    exact convexHull_min hsub hconv hx
  · rintro ⟨h1, h2, h3, h4⟩
    let w₁ : ℝ := (1 + x 0 - 2 * x 1) / 4
    let w₂ : ℝ := (1 + x 0 + 2 * x 1) / 4
    let w₃ : ℝ := (1 - x 0 + 2 * x 2) / 4
    let w₄ : ℝ := (1 - x 0 - 2 * x 2) / 4
    have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; linarith
    have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; linarith
    have hw₃ : 0 ≤ w₃ := by dsimp [w₃]; linarith
    have hw₄ : 0 ≤ w₄ := by dsimp [w₄]; linarith
    have hx_comb : x = w₁ • tetA₁ + w₂ • tetA₂ + w₃ • tetA₃ + w₄ • tetA₄ := by
      ext i
      fin_cases i <;> simp [w₁, w₂, w₃, w₄] <;> ring
    rw [hx_comb]
    change _ ∈ convexHull ℝ ({tetA₁, tetA₂, tetA₃, tetA₄} : Set E3)
    have hconv := convex_convexHull ℝ ({tetA₁, tetA₂, tetA₃, tetA₄} : Set E3)
    have hm1 : tetA₁ ∈ convexHull ℝ ({tetA₁, tetA₂, tetA₃, tetA₄} : Set E3) :=
      subset_convexHull _ _ (by simp)
    have hm2 : tetA₂ ∈ convexHull ℝ ({tetA₁, tetA₂, tetA₃, tetA₄} : Set E3) :=
      subset_convexHull _ _ (by simp)
    have hm3 : tetA₃ ∈ convexHull ℝ ({tetA₁, tetA₂, tetA₃, tetA₄} : Set E3) :=
      subset_convexHull _ _ (by simp)
    have hm4 : tetA₄ ∈ convexHull ℝ ({tetA₁, tetA₂, tetA₃, tetA₄} : Set E3) :=
      subset_convexHull _ _ (by simp)
    by_cases h12_0 : w₁ + w₂ = 0
    · have hw1_0 : w₁ = 0 := by linarith
      have hw2_0 : w₂ = 0 := by linarith
      have h34_1 : w₃ + w₄ = 1 := by dsimp [w₁, w₂, w₃, w₄] at *; linarith
      simpa [hw1_0, hw2_0] using hconv hm3 hm4 hw₃ hw₄ h34_1
    · by_cases h34_0 : w₃ + w₄ = 0
      · have hw3_0 : w₃ = 0 := by linarith
        have hw4_0 : w₄ = 0 := by linarith
        have h12_1 : w₁ + w₂ = 1 := by dsimp [w₁, w₂, w₃, w₄] at *; linarith
        simpa [hw3_0, hw4_0] using hconv hm1 hm2 hw₁ hw₂ h12_1
      · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12_0)
        have h34_pos : 0 < w₃ + w₄ := lt_of_le_of_ne (by linarith) (Ne.symm h34_0)
        have hsum : (w₁ + w₂) + (w₃ + w₄) = 1 := by dsimp [w₁, w₂, w₃, w₄]; ring
        have h12 : w₁ • tetA₁ + w₂ • tetA₂ + w₃ • tetA₃ + w₄ • tetA₄ =
            (w₁ + w₂) • (((w₁ / (w₁ + w₂)) • tetA₁ + (w₂ / (w₁ + w₂)) • tetA₂)) +
              (w₃ + w₄) • (((w₃ / (w₃ + w₄)) • tetA₃ + (w₄ / (w₃ + w₄)) • tetA₄)) := by
          ext i
          fin_cases i <;>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
            field_simp [h12_0, h34_0] <;> ring
        rw [h12]
        refine hconv ?_ ?_ h12_pos.le h34_pos.le hsum
        · refine hconv hm1 hm2 (div_nonneg hw₁ h12_pos.le) (div_nonneg hw₂ h12_pos.le) ?_
          field_simp [h12_0]
        · refine hconv hm3 hm4 (div_nonneg hw₃ h34_pos.le) (div_nonneg hw₄ h34_pos.le) ?_
          field_simp [h34_0]

private lemma tetSet_isCompactPolyhedron : Convex.IsCompactPolyhedron tetSet :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨⟨tetA₁, subset_convexHull _ _ (by simp)⟩,
     ⟨{tetA₁, tetA₂, tetA₃, tetA₄}, by simp [tetSet, Finset.coe_insert, Finset.coe_singleton]⟩⟩

private lemma mem_interior_tetSet_iff {x : E3} : x ∈ interior tetSet ↔ tetIntProp x := by
  constructor
  · intro hx
    have h1 : -x 0 + 2 * x 1 ≠ 1 := by
      intro heq
      have hinner (y : E3) : ⟪(!₂[-1, 2, 0] : E3), y⟫_ℝ = -y 0 + 2 * y 1 := by
        simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
      refine not_mem_interior_of_inner_eq_max (v := !₂[-1, 2, 0]) (c := 1) ?_ ?_ ?_ hx
      · intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num at this
      · intro y hy; rw [hinner]; exact (mem_tetSet_iff.mp hy).1
      · rw [hinner]; exact heq
    have h2 : -x 0 - 2 * x 1 ≠ 1 := by
      intro heq
      have hinner (y : E3) : ⟪(!₂[-1, -2, 0] : E3), y⟫_ℝ = -y 0 - 2 * y 1 := by
        simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
      refine not_mem_interior_of_inner_eq_max (v := !₂[-1, -2, 0]) (c := 1) ?_ ?_ ?_ hx
      · intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num at this
      · intro y hy; rw [hinner]; exact (mem_tetSet_iff.mp hy).2.1
      · rw [hinner]; exact heq
    have h3 : x 0 - 2 * x 2 ≠ 1 := by
      intro heq
      have hinner (y : E3) : ⟪(!₂[1, 0, -2] : E3), y⟫_ℝ = y 0 - 2 * y 2 := by
        simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
      refine not_mem_interior_of_inner_eq_max (v := !₂[1, 0, -2]) (c := 1) ?_ ?_ ?_ hx
      · intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num at this
      · intro y hy; rw [hinner]; exact (mem_tetSet_iff.mp hy).2.2.1
      · rw [hinner]; exact heq
    have h4 : x 0 + 2 * x 2 ≠ 1 := by
      intro heq
      have hinner (y : E3) : ⟪(!₂[1, 0, 2] : E3), y⟫_ℝ = y 0 + 2 * y 2 := by
        simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
      refine not_mem_interior_of_inner_eq_max (v := !₂[1, 0, 2]) (c := 1) ?_ ?_ ?_ hx
      · intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num at this
      · intro y hy; rw [hinner]; exact (mem_tetSet_iff.mp hy).2.2.2
      · rw [hinner]; exact heq
    obtain ⟨le1, le2, le3, le4⟩ := mem_tetSet_iff.mp (interior_subset hx)
    exact ⟨lt_of_le_of_ne le1 h1, lt_of_le_of_ne le2 h2,
      lt_of_le_of_ne le3 h3, lt_of_le_of_ne le4 h4⟩
  · intro hx
    let U : Set E3 :=
      {y | -y 0 + 2 * y 1 < 1} ∩ {y | -y 0 - 2 * y 1 < 1} ∩
        ({y | y 0 - 2 * y 2 < 1} ∩ {y | y 0 + 2 * y 2 < 1})
    have hU_open : IsOpen U := by
      have hc (i : Fin 3) : Continuous (fun y : E3 ↦ y i) :=
        PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
      exact ((isOpen_lt ((hc 0).neg.add (continuous_const.mul (hc 1))) continuous_const).inter
        (isOpen_lt ((hc 0).neg.sub (continuous_const.mul (hc 1))) continuous_const)).inter
        ((isOpen_lt ((hc 0).sub (continuous_const.mul (hc 2))) continuous_const).inter
          (isOpen_lt ((hc 0).add (continuous_const.mul (hc 2))) continuous_const))
    have hU_sub : U ⊆ tetSet := fun y hy ↦
      mem_tetSet_iff.mpr ⟨hy.1.1.le, hy.1.2.le, hy.2.1.le, hy.2.2.le⟩
    exact interior_maximal hU_sub hU_open ⟨⟨hx.1, hx.2.1⟩, ⟨hx.2.2.1, hx.2.2.2⟩⟩

private lemma mem_frontier_tetSet_iff {x : E3} :
    x ∈ frontier tetSet ↔ tetHProp x ∧
      (-x 0 + 2 * x 1 = 1 ∨ -x 0 - 2 * x 1 = 1 ∨ x 0 - 2 * x 2 = 1 ∨ x 0 + 2 * x 2 = 1) := by
  rw [frontier, tetSet_isCompactPolyhedron.isClosed.closure_eq, Set.mem_sdiff,
    mem_tetSet_iff, mem_interior_tetSet_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hnot⟩
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    by_contra hnone
    push Not at hnone
    exact hnot ⟨lt_of_le_of_ne h1 hnone.1, lt_of_le_of_ne h2 hnone.2.1,
      lt_of_le_of_ne h3 hnone.2.2.1, lt_of_le_of_ne h4 hnone.2.2.2⟩
  · rintro ⟨hH, heq⟩
    refine ⟨hH, fun hI ↦ ?_⟩
    rcases heq with e1 | e2 | e3 | e4 <;> linarith [hI.1, hI.2.1, hI.2.2.1, hI.2.2.2]

private lemma e3_norm_sq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma tet_subcase2b_poly {a₀ u : ℝ} (ha₀_nn : 0 ≤ a₀) (ha₀_le1 : a₀ ≤ 1)
    (hu_nn : 0 ≤ u) (hu_le : u ≤ 1 + a₀) (h3au : 1 ≤ 3 * a₀ + u) :
    0 ≤ 16 * (a₀ + u) ^ 2 - (1 + a₀ + u) ^ 2 * (1 - 2 * a₀ + 5 * a₀ ^ 2 + u ^ 2) ∧
      (16 * (a₀ + u) ^ 2 - (1 + a₀ + u) ^ 2 * (1 - 2 * a₀ + 5 * a₀ ^ 2 + u ^ 2) = 0 →
        a₀ = 1 ∧ u = 0) := by
  set x : ℝ := 1 - a₀
  have hx_nn : 0 ≤ x := by dsimp [x]; linarith
  have hx_le1 : x ≤ 1 := by dsimp [x]; linarith
  by_cases hx23 : x ≤ 2 / 3
  · have hy : 0 ≤ 2 - x - u := by dsimp [x]; linarith
    have hz : 0 ≤ 2 - 3 * x + u := by dsimp [x]; linarith
    have ht1 : 0 ≤ 2 * x * (2 - 3 * x) * (2 - x) ^ 2 := by
      have : 0 ≤ 2 - 3 * x := by linarith
      positivity
    have ht2 : 0 ≤ x ^ 4 := by positivity
    have hp1 : 0 ≤ (2 - x - u) * (8 + 8 * u + u ^ 2) := by positivity
    have hp2 : 0 ≤ x * (2 - 3 * x + u) * (8 - 6 * x) := by
      have : 0 ≤ 8 - 6 * x := by linarith
      positivity
    have hp3 : 0 ≤ 3 * u ^ 2 * x := by positivity
    have hp4 : 0 ≤ (2 - x - u) * (8 + 8 * u + u ^ 2) + 2 * u ^ 2 + 12 * u * x - 8 * x ^ 3 := by
      by_cases hux : x ≤ u
      · have : 8 * x ^ 3 ≤ 12 * u * x := by nlinarith [sq_nonneg x]
        linarith [sq_nonneg u]
      · push Not at hux
        have hy_ge : 2 / 3 ≤ 2 - x - u := by linarith
        have hprod : 16 / 3 ≤ (2 - x - u) * (8 + 8 * u + u ^ 2) := by nlinarith [sq_nonneg u]
        have hx3_le : 8 * x ^ 3 ≤ 64 / 27 := by nlinarith [sq_nonneg x]
        nlinarith [sq_nonneg u]
    have hid : 16 * (a₀ + u) ^ 2 - (1 + a₀ + u) ^ 2 * (1 - 2 * a₀ + 5 * a₀ ^ 2 + u ^ 2) =
        2 * x * (2 - 3 * x) * (2 - x) ^ 2 + x ^ 4 +
          u * ((2 - x - u) * (8 + 8 * u + u ^ 2) + x * (2 - 3 * x + u) * (8 - 6 * x) +
            3 * u ^ 2 * x + 2 * u ^ 2 + 12 * u * x - 8 * x ^ 3) := by dsimp [x]; ring
    have hbr : 0 ≤ (2 - x - u) * (8 + 8 * u + u ^ 2) + x * (2 - 3 * x + u) * (8 - 6 * x) +
        3 * u ^ 2 * x + 2 * u ^ 2 + 12 * u * x - 8 * x ^ 3 := by linarith
    have hu_term : 0 ≤ u * ((2 - x - u) * (8 + 8 * u + u ^ 2) + x * (2 - 3 * x + u) * (8 - 6 * x) +
        3 * u ^ 2 * x + 2 * u ^ 2 + 12 * u * x - 8 * x ^ 3) := mul_nonneg hu_nn hbr
    have hnonneg : 0 ≤ 16 * (a₀ + u) ^ 2 -
        (1 + a₀ + u) ^ 2 * (1 - 2 * a₀ + 5 * a₀ ^ 2 + u ^ 2) := by
      rw [hid]; linarith
    refine ⟨hnonneg, fun heq ↦ ?_⟩
    rw [hid] at heq
    have hx4_0 : x ^ 4 = 0 := by linarith
    have hx2_0 : x ^ 2 = 0 := by nlinarith
    have hx0 : x = 0 := by nlinarith
    have ha0_1 : a₀ = 1 := by dsimp [x] at hx0; linarith
    rw [hx0] at heq
    simp only [sub_zero, zero_mul, mul_zero, zero_add] at heq
    norm_num at heq
    have hu0 : u = 0 := by
      rcases heq with rfl | h0
      · rfl
      · have hpos_fac : 0 < (2 - u) * (8 + 8 * u + u ^ 2) + 2 * u ^ 2 := by
          have : 0 ≤ 2 - u := by linarith
          nlinarith [sq_nonneg u]
        linarith
    exact ⟨ha0_1, hu0⟩
  · push Not at hx23
    set v : ℝ := u - (3 * x - 2)
    have hv_nn : 0 ≤ v := by dsimp [v, x]; linarith
    have hv_le : v ≤ 4 * (1 - x) := by dsimp [v, x]; linarith
    set s₁ : ℝ := 1 - x
    have hs₁_nn : 0 ≤ s₁ := by dsimp [s₁]; linarith
    have hs₁_le : s₁ ≤ 1 / 3 := by dsimp [s₁]; linarith
    have hPv0 : 0 < -8 * (7 * x ^ 4 - 10 * x ^ 3 - 4 * x ^ 2 + 8 * x - 2) := by
      have hid0 : 81 * (-8 * (7 * x ^ 4 - 10 * x ^ 3 - 4 * x ^ 2 + 8 * x - 2)) =
          8 * (2 + (1 - 3 * s₁) * (79 - 423 * s₁ ^ 2 + 75 * s₁ + 189 * s₁ ^ 3)) := by
        dsimp [s₁]; ring
      have hs₁_sq : s₁ ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ hs₁_nn hs₁_le 2
      have hfac1 : 0 ≤ 1 - 3 * s₁ := by linarith
      have hfac2 : 0 ≤ 79 - 423 * s₁ ^ 2 + 75 * s₁ + 189 * s₁ ^ 3 := by
        have : 0 ≤ 75 * s₁ + 189 * s₁ ^ 3 := by positivity
        linarith
      have hprod : 0 ≤ (1 - 3 * s₁) * (79 - 423 * s₁ ^ 2 + 75 * s₁ + 189 * s₁ ^ 3) :=
        mul_nonneg hfac1 hfac2
      linarith
    have hQv : 0 < -v ^ 3 - 10 * v ^ 2 * x + 4 * v ^ 2 - 42 * v * x ^ 2 +
        36 * v * x + 8 * v - 80 * x ^ 3 + 96 * x ^ 2 + 32 * x - 32 := by
      have hidQ : -v ^ 3 - 10 * v ^ 2 * x + 4 * v ^ 2 - 42 * v * x ^ 2 +
          36 * v * x + 8 * v - 80 * x ^ 3 + 96 * x ^ 2 + 32 * x - 32 =
          v * (8 + 4 * v - v ^ 2) +
            (v * x * (36 - 42 * x - 10 * v) + 16 * (5 * x ^ 2 - x - 2) * (1 - x) + 16 * x) := by
        ring
      rw [hidQ]
      have h1 : 0 ≤ v * (8 + 4 * v - v ^ 2) := by
        have hv_ub : v ≤ 4 / 3 := by linarith
        have : v ^ 2 ≤ (4 / 3) ^ 2 := pow_le_pow_left₀ hv_nn hv_ub 2
        have : 0 ≤ 8 + 4 * v - v ^ 2 := by linarith
        exact mul_nonneg hv_nn this
      have h2 : 0 < v * x * (36 - 42 * x - 10 * v) +
          16 * (5 * x ^ 2 - x - 2) * (1 - x) + 16 * x := by
        have hv_rem : 0 ≤ 4 * (1 - x) - v := by
          dsimp [s₁] at hv_le
          linarith
        have hconc : -8 * x * (x + 2) * (1 - x) ≤ v * x * (36 - 42 * x - 10 * v) := by
          have hidc : v * x * (36 - 42 * x - 10 * v) - (-8 * x * (x + 2) * (1 - x)) =
              2 * x * (5 * v + x + 2) * (4 * (1 - x) - v) := by ring
          have hposc : 0 ≤ 2 * x * (5 * v + x + 2) * (4 * (1 - x) - v) := by positivity
          linarith
        have hcomb : -8 * x * (x + 2) * (1 - x) + 16 * (5 * x ^ 2 - x - 2) * (1 - x) + 16 * x =
            8 * (1 - x) * (9 * x ^ 2 - 4 * x - 4) + 16 * x := by ring
        have hq : -8 / 3 ≤ 9 * x ^ 2 - 4 * x - 4 := by
          have hsq : 9 * x ^ 2 - 4 * x - 4 = (9 * x + 2) * (x - 2 / 3) - 8 / 3 := by ring
          nlinarith
        have h1x : 0 ≤ 1 - x := by linarith
        have hq2 : 8 * (1 - x) * (-8 / 3) ≤ 8 * (1 - x) * (9 * x ^ 2 - 4 * x - 4) := by
          nlinarith
        linarith
      linarith
    have hstrictP : 0 < 16 * (a₀ + u) ^ 2 -
        (1 + a₀ + u) ^ 2 * (1 - 2 * a₀ + 5 * a₀ ^ 2 + u ^ 2) := by
      have hidP : 16 * (a₀ + u) ^ 2 -
          (1 + a₀ + u) ^ 2 * (1 - 2 * a₀ + 5 * a₀ ^ 2 + u ^ 2) =
          -8 * (7 * x ^ 4 - 10 * x ^ 3 - 4 * x ^ 2 + 8 * x - 2) +
            v * (-v ^ 3 - 10 * v ^ 2 * x + 4 * v ^ 2 - 42 * v * x ^ 2 +
              36 * v * x + 8 * v - 80 * x ^ 3 + 96 * x ^ 2 + 32 * x - 32) := by
        dsimp [v, x]; ring
      have hv_term : 0 ≤ v * (-v ^ 3 - 10 * v ^ 2 * x + 4 * v ^ 2 - 42 * v * x ^ 2 +
          36 * v * x + 8 * v - 80 * x ^ 3 + 96 * x ^ 2 + 32 * x - 32) := mul_nonneg hv_nn hQv.le
      rw [hidP]; linarith
    exact ⟨hstrictP.le, fun heq ↦ False.elim (hstrictP.ne' heq)⟩

private lemma tet_forward_case1 {a₀ a₁' a₂ s : ℝ} (hs : 0 < s) (ha₀ : 0 ≤ a₀) (ha0_le1 : a₀ ≤ 1)
    (ha3 : a₀ - 2 * a₂ ≤ 1) (ha4 : a₀ + 2 * a₂ ≤ 1) (ha2_sq : 4 * a₂ ^ 2 ≤ (1 - a₀) ^ 2)
    (eA1' : -a₀ + 2 * a₁' = 1) (hb2' : s * a₀ + 2 * s * a₁' ≤ 1)
    (hB_eq' : s * a₀ - 2 * s * a₁' = 1 ∨ s * a₀ + 2 * s * a₁' = 1 ∨
      -s * a₀ + 2 * s * a₂ = 1 ∨ -s * a₀ - 2 * s * a₂ = 1) :
    (1 + s) ^ 2 * (a₀ ^ 2 + a₁' ^ 2 + a₂ ^ 2) ≤ 4 ∧
      ((1 + s) ^ 2 * (a₀ ^ 2 + a₁' ^ 2 + a₂ ^ 2) = 4 → False) := by
  have hnormA : 2 * (a₀ ^ 2 + a₁' ^ 2 + a₂ ^ 2) ≤ 1 + 3 * a₀ ^ 2 := by
    have : (2 * a₁') ^ 2 = (1 + a₀) ^ 2 := by linear_combination (2 * a₁' + 1 + a₀) * eA1'
    nlinarith
  have hs_le : s * (1 + 2 * a₀) ≤ 1 := by linear_combination hb2' - s * eA1'
  have hs_pos_den : 0 < 1 + 2 * a₀ := by linarith
  rcases hB_eq' with eB1' | eB2' | eB3' | eB4'
  · have : -s = 1 := by linear_combination eB1' + s * eA1'
    linarith
  · have hs_eq : s * (1 + 2 * a₀) = 1 := by linear_combination eB2' - s * eA1'
    have h1s : 1 + s = (2 + 2 * a₀) / (1 + 2 * a₀) := by field_simp [hs_pos_den.ne']; linarith
    have hstrict : (2 + 2 * a₀) ^ 2 * (a₀ ^ 2 + a₁' ^ 2 + a₂ ^ 2) < 4 * (1 + 2 * a₀) ^ 2 := by
      have hpoly : 0 < 4 * (1 + 2 * a₀) ^ 2 - 2 * (1 + a₀) ^ 2 * (1 + 3 * a₀ ^ 2) := by
        have hidp : 4 * (1 + 2 * a₀) ^ 2 - 2 * (1 + a₀) ^ 2 * (1 + 3 * a₀ ^ 2) =
            2 * (1 - a₀ ^ 2) + 12 * a₀ * (1 - a₀ ^ 2) + 4 * a₀ ^ 2 + 6 * a₀ ^ 2 * (1 - a₀ ^ 2) := by
          ring
        have h1a : 0 ≤ 1 - a₀ ^ 2 := by nlinarith
        have hpos1 : 0 < 2 * (1 - a₀ ^ 2) + 4 * a₀ ^ 2 := by nlinarith [sq_nonneg a₀]
        have hpos2 : 0 ≤ 12 * a₀ * (1 - a₀ ^ 2) + 6 * a₀ ^ 2 * (1 - a₀ ^ 2) := by positivity
        linarith
      nlinarith
    have hden_ne : (1 + 2 * a₀) ^ 2 ≠ 0 := by positivity
    rw [h1s, div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hs_pos_den)]
    refine ⟨hstrict.le, fun heq ↦ ?_⟩
    rw [div_eq_iff hden_ne] at heq
    exact hstrict.ne heq
  · have h1 : 1 ≤ s * (1 - 2 * a₀) := by
      have : -a₀ + 2 * a₂ ≤ 1 - 2 * a₀ := by linarith
      have : s * (-a₀ + 2 * a₂) ≤ s * (1 - 2 * a₀) := mul_le_mul_of_nonneg_left this hs.le
      linarith
    have h2 : s * (1 - 2 * a₀) ≤ s * (1 + 2 * a₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hs.le
    have ha0_0 : a₀ = 0 := by nlinarith
    have hs_1 : s = 1 := by nlinarith
    have hstrict : (1 + s) ^ 2 * (a₀ ^ 2 + a₁' ^ 2 + a₂ ^ 2) < 4 := by nlinarith
    exact ⟨hstrict.le, fun heq ↦ hstrict.ne heq⟩
  · have h1 : 1 ≤ s * (1 - 2 * a₀) := by
      have : -a₀ - 2 * a₂ ≤ 1 - 2 * a₀ := by linarith
      have : s * (-a₀ - 2 * a₂) ≤ s * (1 - 2 * a₀) := mul_le_mul_of_nonneg_left this hs.le
      linarith
    have h2 : s * (1 - 2 * a₀) ≤ s * (1 + 2 * a₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hs.le
    have ha0_0 : a₀ = 0 := by nlinarith
    have hs_1 : s = 1 := by nlinarith
    have hstrict : (1 + s) ^ 2 * (a₀ ^ 2 + a₁' ^ 2 + a₂ ^ 2) < 4 := by nlinarith
    exact ⟨hstrict.le, fun heq ↦ hstrict.ne heq⟩

private lemma tet_forward_subcase2b {a₀ a₁ a₂' s : ℝ} (u : ℝ) (ha₀ : 0 ≤ a₀) (ha0_le1 : a₀ ≤ 1)
    (hu_nn : 0 ≤ u) (hu_le : u ≤ 1 + a₀) (hu_sq : u ^ 2 = 4 * a₁ ^ 2)
    (eA3' : a₀ - 2 * a₂' = 1) (hb4' : -s * a₀ - 2 * s * a₂' ≤ 1) (hsu : s * (a₀ + u) = 1) :
    (1 + s) ^ 2 * (a₀ ^ 2 + a₁ ^ 2 + a₂' ^ 2) ≤ 4 ∧
      ((1 + s) ^ 2 * (a₀ ^ 2 + a₁ ^ 2 + a₂' ^ 2) = 4 →
        a₀ = 1 ∧ a₁ = 0 ∧ a₂' = 0 ∧ s = 1) := by
  have ha2_eq : 4 * a₂' ^ 2 = (1 - a₀) ^ 2 := by
    linear_combination -(2 * a₂' + a₀ - 1) * eA3'
  have h3au : 1 ≤ 3 * a₀ + u := by
    have h1 : s * (1 - 2 * a₀) ≤ 1 := by linear_combination hb4' - s * eA3'
    have h2 : s * (1 - 2 * a₀) ≤ s * (a₀ + u) := by linarith
    nlinarith
  have hau_pos : 0 < a₀ + u := by linarith
  have h1s : 1 + s = (1 + a₀ + u) / (a₀ + u) := by field_simp [hau_pos.ne']; linarith
  have hnormA : 4 * (a₀ ^ 2 + a₁ ^ 2 + a₂' ^ 2) = 1 - 2 * a₀ + 5 * a₀ ^ 2 + u ^ 2 := by
    linear_combination ha2_eq - hu_sq
  obtain ⟨hP_nn, hP_eq⟩ := tet_subcase2b_poly ha₀ ha0_le1 hu_nn hu_le h3au
  have hden_ne : (a₀ + u) ^ 2 ≠ 0 := by positivity
  rw [h1s, div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hau_pos)]
  refine ⟨by nlinarith, fun heq ↦ ?_⟩
  rw [div_eq_iff hden_ne] at heq
  have hP0 : 16 * (a₀ + u) ^ 2 -
      (1 + a₀ + u) ^ 2 * (1 - 2 * a₀ + 5 * a₀ ^ 2 + u ^ 2) = 0 := by nlinarith
  obtain ⟨ha0_1, hu0⟩ := hP_eq hP0
  have ha1_0 : a₁ = 0 := by
    have : a₁ ^ 2 = 0 := by nlinarith
    nlinarith [sq_nonneg a₁]
  have ha2_0 : a₂' = 0 := by linear_combination (ha0_1 - eA3') / 2
  have hs_1 : s = 1 := by linear_combination hsu - s * ha0_1 - s * hu0
  exact ⟨ha0_1, ha1_0, ha2_0, hs_1⟩

private lemma tet_forward_case2 {a₀ a₁ a₂' s : ℝ} (hs : 0 < s) (ha₀ : 0 ≤ a₀) (ha0_le1 : a₀ ≤ 1)
    (ha1 : -a₀ + 2 * a₁ ≤ 1) (ha2 : -a₀ - 2 * a₁ ≤ 1)
    (hb1 : s * a₀ - 2 * s * a₁ ≤ 1) (hb2 : s * a₀ + 2 * s * a₁ ≤ 1)
    (eA3' : a₀ - 2 * a₂' = 1) (hb4' : -s * a₀ - 2 * s * a₂' ≤ 1)
    (hB_eq' : s * a₀ - 2 * s * a₁ = 1 ∨ s * a₀ + 2 * s * a₁ = 1 ∨
      -s * a₀ + 2 * s * a₂' = 1 ∨ -s * a₀ - 2 * s * a₂' = 1) :
    (1 + s) ^ 2 * (a₀ ^ 2 + a₁ ^ 2 + a₂' ^ 2) ≤ 4 ∧
      ((1 + s) ^ 2 * (a₀ ^ 2 + a₁ ^ 2 + a₂' ^ 2) = 4 →
        a₀ = 1 ∧ a₁ = 0 ∧ a₂' = 0 ∧ s = 1) := by
  have ha2_eq : 4 * a₂' ^ 2 = (1 - a₀) ^ 2 := by
    linear_combination -(2 * a₂' + a₀ - 1) * eA3'
  rcases hB_eq' with eB1' | eB2' | eB3' | eB4'
  · have ha1_nonpos : a₁ ≤ 0 := by
      have : 4 * (s * a₁) ≤ 0 := by linarith [hb2, eB1']
      nlinarith
    exact tet_forward_subcase2b (-2 * a₁) ha₀ ha0_le1 (by linarith) (by linarith [ha2]) (by ring)
      eA3' hb4' (by linear_combination eB1')
  · have ha1_nonneg : 0 ≤ a₁ := by
      have : 0 ≤ 4 * (s * a₁) := by linarith [hb1, eB2']
      nlinarith
    exact tet_forward_subcase2b (2 * a₁) ha₀ ha0_le1 (by linarith) (by linarith [ha1]) (by ring)
      eA3' hb4' (by linear_combination eB2')
  · have : -s = 1 := by linear_combination eB3' + s * eA3'
    linarith
  · have hs_eq : s * (1 - 2 * a₀) = 1 := by linear_combination eB4' - s * eA3'
    have hden : 0 < 1 - 2 * a₀ := by nlinarith
    have ha1_3 : 4 * a₁ ^ 2 ≤ (1 - 3 * a₀) ^ 2 := by
      have h3 : a₀ + 2 * a₁ ≤ 1 - 2 * a₀ := by nlinarith
      have h4 : a₀ - 2 * a₁ ≤ 1 - 2 * a₀ := by nlinarith
      nlinarith
    have hnormA : 2 * (a₀ ^ 2 + a₁ ^ 2 + a₂' ^ 2) ≤ 1 - 4 * a₀ + 7 * a₀ ^ 2 := by nlinarith
    have ha0_13 : 3 * a₀ ≤ 1 := by nlinarith
    have h1s : 1 + s = (2 * (1 - a₀)) / (1 - 2 * a₀) := by field_simp [hden.ne']; linarith
    have hstrict : (2 * (1 - a₀)) ^ 2 * (a₀ ^ 2 + a₁ ^ 2 + a₂' ^ 2) < 4 * (1 - 2 * a₀) ^ 2 := by
      have hpoly : 0 < 4 * (1 - 2 * a₀) ^ 2 -
          2 * (1 - a₀) ^ 2 * (1 - 4 * a₀ + 7 * a₀ ^ 2) := by
        have hidp : 81 * (4 * (1 - 2 * a₀) ^ 2 -
            2 * (1 - a₀) ^ 2 * (1 - 4 * a₀ + 7 * a₀ ^ 2)) =
            4 + (1 - 3 * a₀) * (158 - 846 * a₀ ^ 2 + 150 * a₀ + 378 * a₀ ^ 3) := by ring
        have ha0_sq : a₀ ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ ha₀ (by linarith) 2
        have hfac1 : 0 ≤ 1 - 3 * a₀ := by linarith
        have hfac2 : 0 ≤ 158 - 846 * a₀ ^ 2 + 150 * a₀ + 378 * a₀ ^ 3 := by
          have : 0 ≤ 150 * a₀ + 378 * a₀ ^ 3 := by positivity
          linarith
        have hprod : 0 ≤ (1 - 3 * a₀) * (158 - 846 * a₀ ^ 2 + 150 * a₀ + 378 * a₀ ^ 3) :=
          mul_nonneg hfac1 hfac2
        linarith
      nlinarith [sq_nonneg (1 - a₀)]
    have hden_ne : (1 - 2 * a₀) ^ 2 ≠ 0 := by positivity
    rw [h1s, div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hden)]
    refine ⟨hstrict.le, fun heq ↦ ?_⟩
    rw [div_eq_iff hden_ne] at heq
    exact False.elim (hstrict.ne heq)

private lemma tet_forward_chord_bound {a₀ a₁ a₂ s : ℝ} (hs : 0 < s) (ha₀ : 0 ≤ a₀)
    (hA : tetHProp !₂[a₀, a₁, a₂]) (hB : tetHProp !₂[-s * a₀, -s * a₁, -s * a₂])
    (hA_eq : -a₀ + 2 * a₁ = 1 ∨ -a₀ - 2 * a₁ = 1 ∨ a₀ - 2 * a₂ = 1 ∨ a₀ + 2 * a₂ = 1)
    (hB_eq : s * a₀ - 2 * s * a₁ = 1 ∨ s * a₀ + 2 * s * a₁ = 1 ∨
      -s * a₀ + 2 * s * a₂ = 1 ∨ -s * a₀ - 2 * s * a₂ = 1) :
    (1 + s) ^ 2 * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) ≤ 4 ∧
      ((1 + s) ^ 2 * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) = 4 →
        !₂[a₀, a₁, a₂] = (!₂[1, 0, 0] : E3) ∧
          !₂[-s * a₀, -s * a₁, -s * a₂] = (!₂[-1, 0, 0] : E3)) := by
  have hA' : (-a₀ + 2 * a₁ ≤ 1) ∧ (-a₀ - 2 * a₁ ≤ 1) ∧ (a₀ - 2 * a₂ ≤ 1) ∧ (a₀ + 2 * a₂ ≤ 1) :=
    hA
  have hB' : (s * a₀ - 2 * s * a₁ ≤ 1) ∧ (s * a₀ + 2 * s * a₁ ≤ 1) ∧
      (-s * a₀ + 2 * s * a₂ ≤ 1) ∧ (-s * a₀ - 2 * s * a₂ ≤ 1) := by
    obtain ⟨hb1', hb2', hb3', hb4'⟩ :
        -(-s * a₀) + 2 * (-s * a₁) ≤ 1 ∧ -(-s * a₀) - 2 * (-s * a₁) ≤ 1 ∧
        (-s * a₀) - 2 * (-s * a₂) ≤ 1 ∧ (-s * a₀) + 2 * (-s * a₂) ≤ 1 := hB
    exact ⟨by linear_combination hb1', by linear_combination hb2',
      by linear_combination hb3', by linear_combination hb4'⟩
  rcases hA' with ⟨ha1, ha2, ha3, ha4⟩
  rcases hB' with ⟨hb1, hb2, hb3, hb4⟩
  have ha0_le1 : a₀ ≤ 1 := by linarith
  have ha2_sq : 4 * a₂ ^ 2 ≤ (1 - a₀) ^ 2 := by nlinarith
  rcases hA_eq with eA1 | eA2 | eA3 | eA4
  · obtain ⟨hle, hf⟩ :=
      tet_forward_case1 hs ha₀ ha0_le1 ha3 ha4 ha2_sq eA1 hb2 hB_eq
    exact ⟨hle, fun heq ↦ False.elim (hf heq)⟩
  · have hB_swap : s * a₀ - 2 * s * (-a₁) = 1 ∨ s * a₀ + 2 * s * (-a₁) = 1 ∨
        -s * a₀ + 2 * s * a₂ = 1 ∨ -s * a₀ - 2 * s * a₂ = 1 := by
      rcases hB_eq with h | h | h | h
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    obtain ⟨hle, hf⟩ :=
      tet_forward_case1 hs ha₀ ha0_le1 ha3 ha4 ha2_sq (by linarith) (by linarith) hB_swap
    exact ⟨by linarith, fun heq ↦ False.elim (hf (by linarith))⟩
  · obtain ⟨hle, hvals⟩ := tet_forward_case2 hs ha₀ ha0_le1 ha1 ha2 hb1 hb2 eA3 hb4 hB_eq
    refine ⟨hle, fun heq ↦ ?_⟩
    obtain ⟨ha0_1, ha1_0, ha2_0, hs_1⟩ := hvals heq
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [ha0_1, ha1_0, ha2_0, hs_1]
  · have hB_swap : s * a₀ - 2 * s * a₁ = 1 ∨ s * a₀ + 2 * s * a₁ = 1 ∨
        -s * a₀ + 2 * s * (-a₂) = 1 ∨ -s * a₀ - 2 * s * (-a₂) = 1 := by
      rcases hB_eq with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
    obtain ⟨hle, hvals⟩ :=
      tet_forward_case2 hs ha₀ ha0_le1 ha1 ha2 hb1 hb2 (by linarith) (by linarith) hB_swap
    refine ⟨by linarith, fun heq ↦ ?_⟩
    obtain ⟨ha0_1, ha1_0, ha2_neg, hs_1⟩ := hvals (by linarith)
    have ha2_0 : a₂ = 0 := by linarith
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [ha0_1, ha1_0, ha2_0, hs_1]

/-- **Example 1** (`kmn.tex`, lines 1120–1140):
for the tetrahedron `C = convexHull ℝ {A₁, A₂, A₃, A₄}` in `E3` with `A₁ = (1, -1, 0)`,
`A₂ = (1, 1, 0)`, `A₃ = (-1, 0, 1)`, `A₄ = (-1, 0, -1)` and `O = (0, 0, 0)`:
1. `O ∈ interior C` and `Convex.IsCompactPolyhedron C`;
2. The four vertex chords through `O` have endpoints on `frontier C` and equal Euclidean length
   `4 * Real.sqrt 2 / 3 < 2` (correcting the printed `4 * Real.sqrt 5 / 5`);
3. The three opposite-skew-edge midpoint chords through `O` (`[A*, B*]` of length `2`, and
   `[C₀, D₀]`, `[E₀, F₀]` of length `Real.sqrt 2 < 2`) have endpoints on `frontier C`;
4. Every chord `[AB]` through `O` with `A, B ∈ frontier C` satisfies `dist A B ≤ 2`, with equality
   `dist A B = 2` if and only if `{A, B} = {A*, B*}`, and neither `A*` nor `B*` is a vertex of `C`.
-/
theorem example1_tetrahedron_unique_global_max :
    let A₁ : E3 := !₂[1, -1, 0]
    let A₂ : E3 := !₂[1, 1, 0]
    let A₃ : E3 := !₂[-1, 0, 1]
    let A₄ : E3 := !₂[-1, 0, -1]
    let C : Set E3 := convexHull ℝ ({A₁, A₂, A₃, A₄} : Set E3)
    let O : E3 := 0
    let A_star : E3 := !₂[1, 0, 0]
    let B_star : E3 := !₂[-1, 0, 0]
    let B₁ : E3 := !₂[-(1 / 3), 1 / 3, 0]
    let B₂ : E3 := !₂[-(1 / 3), -(1 / 3), 0]
    let B₃ : E3 := !₂[1 / 3, 0, -(1 / 3)]
    let B₄ : E3 := !₂[1 / 3, 0, 1 / 3]
    let C₀ : E3 := !₂[0, -(1 / 2), -(1 / 2)]
    let D₀ : E3 := !₂[0, 1 / 2, 1 / 2]
    let E₀ : E3 := !₂[0, -(1 / 2), 1 / 2]
    let F₀ : E3 := !₂[0, 1 / 2, -(1 / 2)]
    (O ∈ interior C ∧ Convex.IsCompactPolyhedron C) ∧
    (A₁ ∈ frontier C ∧ B₁ ∈ frontier C ∧ O ∈ segment ℝ A₁ B₁ ∧ dist A₁ B₁ = 4 * Real.sqrt 2 / 3) ∧
    (A₂ ∈ frontier C ∧ B₂ ∈ frontier C ∧ O ∈ segment ℝ A₂ B₂ ∧ dist A₂ B₂ = 4 * Real.sqrt 2 / 3) ∧
    (A₃ ∈ frontier C ∧ B₃ ∈ frontier C ∧ O ∈ segment ℝ A₃ B₃ ∧ dist A₃ B₃ = 4 * Real.sqrt 2 / 3) ∧
    (A₄ ∈ frontier C ∧ B₄ ∈ frontier C ∧ O ∈ segment ℝ A₄ B₄ ∧ dist A₄ B₄ = 4 * Real.sqrt 2 / 3) ∧
    (4 * Real.sqrt 2 / 3 < 2 ∧ 4 * Real.sqrt 2 / 3 ≠ 4 * Real.sqrt 5 / 5) ∧
    (A_star ∈ frontier C ∧ B_star ∈ frontier C ∧ O ∈ segment ℝ A_star B_star ∧
      dist A_star B_star = 2) ∧
    (C₀ ∈ frontier C ∧ D₀ ∈ frontier C ∧ O ∈ segment ℝ C₀ D₀ ∧ dist C₀ D₀ = Real.sqrt 2) ∧
    (E₀ ∈ frontier C ∧ F₀ ∈ frontier C ∧ O ∈ segment ℝ E₀ F₀ ∧ dist E₀ F₀ = Real.sqrt 2) ∧
    Real.sqrt 2 < 2 ∧
    (∀ A B : E3, A ∈ frontier C → B ∈ frontier C → O ∈ segment ℝ A B →
      dist A B ≤ 2 ∧ (dist A B = 2 ↔ ({A, B} : Set E3) = {A_star, B_star})) ∧
    (A_star ∉ ({A₁, A₂, A₃, A₄} : Set E3) ∧ B_star ∉ ({A₁, A₂, A₃, A₄} : Set E3)) := by
  intro A₁ A₂ A₃ A₄ C O A_star B_star B₁ B₂ B₃ B₄ C₀ D₀ E₀ F₀
  change (O ∈ interior tetSet ∧ Convex.IsCompactPolyhedron tetSet) ∧
    (tetA₁ ∈ frontier tetSet ∧ B₁ ∈ frontier tetSet ∧ O ∈ segment ℝ tetA₁ B₁ ∧
      dist tetA₁ B₁ = 4 * Real.sqrt 2 / 3) ∧
    (tetA₂ ∈ frontier tetSet ∧ B₂ ∈ frontier tetSet ∧ O ∈ segment ℝ tetA₂ B₂ ∧
      dist tetA₂ B₂ = 4 * Real.sqrt 2 / 3) ∧
    (tetA₃ ∈ frontier tetSet ∧ B₃ ∈ frontier tetSet ∧ O ∈ segment ℝ tetA₃ B₃ ∧
      dist tetA₃ B₃ = 4 * Real.sqrt 2 / 3) ∧
    (tetA₄ ∈ frontier tetSet ∧ B₄ ∈ frontier tetSet ∧ O ∈ segment ℝ tetA₄ B₄ ∧
      dist tetA₄ B₄ = 4 * Real.sqrt 2 / 3) ∧
    (4 * Real.sqrt 2 / 3 < 2 ∧ 4 * Real.sqrt 2 / 3 ≠ 4 * Real.sqrt 5 / 5) ∧
    (A_star ∈ frontier tetSet ∧ B_star ∈ frontier tetSet ∧ O ∈ segment ℝ A_star B_star ∧
      dist A_star B_star = 2) ∧
    (C₀ ∈ frontier tetSet ∧ D₀ ∈ frontier tetSet ∧ O ∈ segment ℝ C₀ D₀ ∧
      dist C₀ D₀ = Real.sqrt 2) ∧
    (E₀ ∈ frontier tetSet ∧ F₀ ∈ frontier tetSet ∧ O ∈ segment ℝ E₀ F₀ ∧
      dist E₀ F₀ = Real.sqrt 2) ∧
    Real.sqrt 2 < 2 ∧
    (∀ A B : E3, A ∈ frontier tetSet → B ∈ frontier tetSet → O ∈ segment ℝ A B →
      dist A B ≤ 2 ∧ (dist A B = 2 ↔ ({A, B} : Set E3) = {A_star, B_star})) ∧
    (A_star ∉ ({tetA₁, tetA₂, tetA₃, tetA₄} : Set E3) ∧
      B_star ∉ ({tetA₁, tetA₂, tetA₃, tetA₄} : Set E3))
  have hO_int : O ∈ interior tetSet := by
    rw [mem_interior_tetSet_iff]; simp [tetIntProp, O]
  have hv1 : A_star ∈ frontier tetSet ∧ B_star ∈ frontier tetSet ∧
      O ∈ segment ℝ A_star B_star ∧ dist A_star B_star = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp, A_star]
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp, B_star]
    · rw [segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext i; fin_cases i
      · simp [A_star, B_star, O]; norm_num
      · simp [A_star, B_star, O]
      · simp [A_star, B_star, O]
    · rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_eq_norm, e3_norm_sq]
      simp [A_star, B_star]; norm_num
  have h_chord1 : tetA₁ ∈ frontier tetSet ∧ B₁ ∈ frontier tetSet ∧
      O ∈ segment ℝ tetA₁ B₁ ∧ dist tetA₁ B₁ = 4 * Real.sqrt 2 / 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp]; norm_num
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp, B₁]; norm_num
    · rw [segment_eq_image]
      refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext i; fin_cases i <;> simp [B₁, O] <;> norm_num
    · rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_eq_norm, e3_norm_sq]
      simp [B₁]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
  have h_chord2 : tetA₂ ∈ frontier tetSet ∧ B₂ ∈ frontier tetSet ∧
      O ∈ segment ℝ tetA₂ B₂ ∧ dist tetA₂ B₂ = 4 * Real.sqrt 2 / 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp]; norm_num
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp, B₂]; norm_num
    · rw [segment_eq_image]
      refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext i; fin_cases i <;> simp [B₂, O] <;> norm_num
    · rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_eq_norm, e3_norm_sq]
      simp [B₂]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
  have h_chord3 : tetA₃ ∈ frontier tetSet ∧ B₃ ∈ frontier tetSet ∧
      O ∈ segment ℝ tetA₃ B₃ ∧ dist tetA₃ B₃ = 4 * Real.sqrt 2 / 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp]; norm_num
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp, B₃]; norm_num
    · rw [segment_eq_image]
      refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext i; fin_cases i <;> simp [B₃, O] <;> norm_num
    · rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_eq_norm, e3_norm_sq]
      simp [B₃]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
  have h_chord4 : tetA₄ ∈ frontier tetSet ∧ B₄ ∈ frontier tetSet ∧
      O ∈ segment ℝ tetA₄ B₄ ∧ dist tetA₄ B₄ = 4 * Real.sqrt 2 / 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp]; norm_num
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp, B₄]; norm_num
    · rw [segment_eq_image]
      refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext i; fin_cases i <;> simp [B₄, O] <;> norm_num
    · rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_eq_norm, e3_norm_sq]
      simp [B₄]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
  have h_skew1 : C₀ ∈ frontier tetSet ∧ D₀ ∈ frontier tetSet ∧
      O ∈ segment ℝ C₀ D₀ ∧ dist C₀ D₀ = Real.sqrt 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp, C₀]
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp, D₀]
    · rw [segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext i; fin_cases i <;> simp [C₀, D₀, O] <;> norm_num
    · rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_eq_norm, e3_norm_sq,
        Real.sq_sqrt (by norm_num)]
      simp [C₀, D₀]; norm_num
  have h_skew2 : E₀ ∈ frontier tetSet ∧ F₀ ∈ frontier tetSet ∧
      O ∈ segment ℝ E₀ F₀ ∧ dist E₀ F₀ = Real.sqrt 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp, E₀]
    · rw [mem_frontier_tetSet_iff]; simp [tetHProp, F₀]
    · rw [segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext i; fin_cases i <;> simp [E₀, F₀, O] <;> norm_num
    · rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_eq_norm, e3_norm_sq,
        Real.sq_sqrt (by norm_num)]
      simp [E₀, F₀]; norm_num
  have h_arith : (4 * Real.sqrt 2 / 3 < 2 ∧ 4 * Real.sqrt 2 / 3 ≠ 4 * Real.sqrt 5 / 5) ∧
      Real.sqrt 2 < 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hp2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hp5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    refine ⟨⟨by nlinarith, fun heq ↦ by nlinarith⟩, by nlinarith⟩
  refine ⟨⟨hO_int, tetSet_isCompactPolyhedron⟩, h_chord1, h_chord2, h_chord3, h_chord4,
    h_arith.1, hv1, h_skew1, h_skew2, h_arith.2, ?_, ?_⟩
  · intro A B hA_fr hB_fr hO_seg
    rw [segment_eq_image] at hO_seg
    rcases hO_seg with ⟨t, ht, hO_eq⟩
    have hA_not_int : A ∉ interior tetSet := hA_fr.2
    have hB_not_int : B ∉ interior tetSet := hB_fr.2
    have hA_ne : A ≠ 0 := fun h0 ↦ hA_not_int (h0 ▸ hO_int)
    have hB_ne : B ≠ 0 := fun h0 ↦ hB_not_int (h0 ▸ hO_int)
    have ht0 : t ≠ 0 := by rintro rfl; apply hA_ne; simpa [O] using hO_eq
    have ht1 : t ≠ 1 := by rintro rfl; apply hB_ne; simpa [O] using hO_eq
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
    set s : ℝ := (1 - t) / t
    have hs_pos : 0 < s := div_pos h1t_pos ht_pos
    have hB_vec : B = (-s) • A := by
      have h1 : t • B = (-(1 - t)) • A := by
        have h0 : (1 - t) • A + t • B = 0 := hO_eq
        calc t • B = ((1 - t) • A + t • B) - (1 - t) • A := by module
          _ = (-(1 - t)) • A := by rw [h0]; module
      calc B = t⁻¹ • (t • B) := by rw [inv_smul_smul₀ ht_pos.ne']
        _ = t⁻¹ • ((-(1 - t)) • A) := by rw [h1]
        _ = (-s) • A := by rw [smul_smul]; congr 1; dsimp [s]; ring
    have hA_vec : A = (-s⁻¹) • B := by
      rw [hB_vec, smul_smul, neg_mul_neg, inv_mul_cancel₀ hs_pos.ne', one_smul]
    have hpair_iff : ∀ X Y : E3, ({X, Y} : Set E3) = {A_star, B_star} → dist X Y = 2 := by
      intro X Y hset
      have hX_mem : X ∈ ({A_star, B_star} : Set E3) := by rw [← hset]; simp
      have hY_mem : Y ∈ ({A_star, B_star} : Set E3) := by rw [← hset]; simp
      simp only [mem_insert_iff, mem_singleton_iff] at hX_mem hY_mem
      rcases hX_mem with rfl | rfl <;> rcases hY_mem with rfl | rfl
      · exfalso
        have hB_in : B_star ∈ ({A_star, A_star} : Set E3) := by rw [hset]; simp
        simp only [mem_insert_iff, mem_singleton_iff, or_self] at hB_in
        have := congr_fun (congr_arg WithLp.ofLp hB_in) 0
        simp [A_star, B_star] at this; norm_num at this
      · exact hv1.2.2.2
      · rw [dist_comm]; exact hv1.2.2.2
      · exfalso
        have hA_in : A_star ∈ ({B_star, B_star} : Set E3) := by rw [hset]; simp
        simp only [mem_insert_iff, mem_singleton_iff, or_self] at hA_in
        have := congr_fun (congr_arg WithLp.ofLp hA_in) 0
        simp [A_star, B_star] at this; norm_num at this
    by_cases ha0_sign : 0 ≤ A 0
    · obtain ⟨hAH, hA_eq⟩ := mem_frontier_tetSet_iff.mp hA_fr
      obtain ⟨hBH, hB_eq⟩ := mem_frontier_tetSet_iff.mp hB_fr
      have hA_id : (!₂[A 0, A 1, A 2] : E3) = A := by ext i; fin_cases i <;> simp
      have hB_id : (!₂[-s * A 0, -s * A 1, -s * A 2] : E3) = B := by
        rw [hB_vec]; ext i; fin_cases i <;> simp
      rw [← hA_id] at hAH
      rw [← hB_id] at hBH
      have hB_eq' : s * A 0 - 2 * s * A 1 = 1 ∨ s * A 0 + 2 * s * A 1 = 1 ∨
          -s * A 0 + 2 * s * A 2 = 1 ∨ -s * A 0 - 2 * s * A 2 = 1 := by
        simp only [hB_vec, PiLp.smul_apply, smul_eq_mul] at hB_eq
        rcases hB_eq with h | h | h | h
        · exact Or.inl (by linear_combination h)
        · exact Or.inr (Or.inl (by linear_combination h))
        · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
        · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))
      obtain ⟨hle4, heq4⟩ := tet_forward_chord_bound hs_pos ha0_sign hAH hBH hA_eq hB_eq'
      have hdist_sq : dist A B ^ 2 = (1 + s) ^ 2 * (A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2) := by
        have hsub : A - B = (1 + s) • A := by rw [hB_vec]; module
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, e3_norm_sq]
      have hle2 : dist A B ≤ 2 := by nlinarith [dist_nonneg (x := A) (y := B), hdist_sq]
      refine ⟨hle2, ⟨fun hd2 ↦ ?_, hpair_iff A B⟩⟩
      have hsq4 : (1 + s) ^ 2 * (A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2) = 4 := by
        rw [← hdist_sq, hd2]; norm_num
      obtain ⟨hA_eq_star, hB_eq_star⟩ := heq4 hsq4
      rw [hA_id] at hA_eq_star
      rw [hB_id] at hB_eq_star
      rw [hA_eq_star, hB_eq_star]
    · push Not at ha0_sign
      have hb0_pos : 0 ≤ B 0 := by
        rw [hB_vec]; simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
      obtain ⟨hBH, hB_eq⟩ := mem_frontier_tetSet_iff.mp hB_fr
      obtain ⟨hAH, hA_eq⟩ := mem_frontier_tetSet_iff.mp hA_fr
      have hB_id : (!₂[B 0, B 1, B 2] : E3) = B := by ext i; fin_cases i <;> simp
      have hA_id : (!₂[-s⁻¹ * B 0, -s⁻¹ * B 1, -s⁻¹ * B 2] : E3) = A := by
        rw [hA_vec]; ext i; fin_cases i <;> simp
      rw [← hB_id] at hBH
      rw [← hA_id] at hAH
      have hA_eq' : s⁻¹ * B 0 - 2 * s⁻¹ * B 1 = 1 ∨ s⁻¹ * B 0 + 2 * s⁻¹ * B 1 = 1 ∨
          -s⁻¹ * B 0 + 2 * s⁻¹ * B 2 = 1 ∨ -s⁻¹ * B 0 - 2 * s⁻¹ * B 2 = 1 := by
        simp only [hA_vec, PiLp.smul_apply, smul_eq_mul] at hA_eq
        rcases hA_eq with h | h | h | h
        · exact Or.inl (by linear_combination h)
        · exact Or.inr (Or.inl (by linear_combination h))
        · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
        · exact Or.inr (Or.inr (Or.inr (by linear_combination h)))
      obtain ⟨hle4, heq4⟩ :=
        tet_forward_chord_bound (inv_pos.mpr hs_pos) hb0_pos hBH hAH hB_eq hA_eq'
      have hdist_sq' : dist A B ^ 2 = (1 + s⁻¹) ^ 2 * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) := by
        have hsub : B - A = (1 + s⁻¹) • B := by rw [hA_vec]; module
        rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity),
          mul_pow, e3_norm_sq]
      have hle2 : dist A B ≤ 2 := by nlinarith [dist_nonneg (x := A) (y := B), hdist_sq']
      refine ⟨hle2, ⟨fun hd2 ↦ ?_, hpair_iff A B⟩⟩
      have hsq4 : (1 + s⁻¹) ^ 2 * (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) = 4 := by
        rw [← hdist_sq', hd2]; norm_num
      obtain ⟨hB_eq_star, hA_eq_star⟩ := heq4 hsq4
      rw [hB_id] at hB_eq_star
      rw [hA_id] at hA_eq_star
      rw [hA_eq_star, hB_eq_star, pair_comm]
  · refine ⟨?_, ?_⟩
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (h | h | h | h)
      · have := congr_fun (congr_arg WithLp.ofLp h) 1; simp [A_star] at this
      · have := congr_fun (congr_arg WithLp.ofLp h) 1; simp [A_star] at this
      · have := congr_fun (congr_arg WithLp.ofLp h) 2; simp [A_star] at this
      · have := congr_fun (congr_arg WithLp.ofLp h) 2; simp [A_star] at this
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (h | h | h | h)
      · have := congr_fun (congr_arg WithLp.ofLp h) 0; simp [B_star] at this; norm_num at this
      · have := congr_fun (congr_arg WithLp.ofLp h) 0; simp [B_star] at this; norm_num at this
      · have := congr_fun (congr_arg WithLp.ofLp h) 2; simp [B_star] at this
      · have := congr_fun (congr_arg WithLp.ofLp h) 2; simp [B_star] at this

end Example1Tetrahedron

/-! ### Section 4, Example 2: Right triangle in `ℝ²` (`kmn.tex`, lines 1146–1148) -/

section Example2Triangle

private noncomputable abbrev triP : E2 := !₂[0, 0]
private noncomputable abbrev triQ : E2 := !₂[6, 0]
private noncomputable abbrev triR : E2 := !₂[0, 2]

private noncomputable def triSet : Set E2 :=
  convexHull ℝ ({triP, triQ, triR} : Set E2)

private lemma mem_triSet_iff {x : E2} :
    x ∈ triSet ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + 3 * x 1 ≤ 6 := by
  constructor
  · intro hx
    have hconv : Convex ℝ {y : E2 | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + 3 * y 1 ≤ 6} := by
      intro y hy z hz a b ha hb hab
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy hz ⊢
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hsub : ({triP, triQ, triR} : Set E2) ⊆
        {y : E2 | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + 3 * y 1 ≤ 6} := by
      intro y hy
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · simp
      · simp
      · simp; norm_num
    exact convexHull_min hsub hconv hx
  · rintro ⟨hx0, hx1, hx2⟩
    let wP : ℝ := 1 - x 0 / 6 - x 1 / 2
    let wQ : ℝ := x 0 / 6
    let wR : ℝ := x 1 / 2
    have hwP : 0 ≤ wP := by dsimp [wP]; linarith
    have hwQ : 0 ≤ wQ := by dsimp [wQ]; linarith
    have hwR : 0 ≤ wR := by dsimp [wR]; linarith
    have hx_comb : x = wP • triP + wQ • triQ + wR • triR := by
      ext i; fin_cases i <;> simp [wP, wQ, wR]
    rw [hx_comb]
    change _ ∈ convexHull ℝ ({triP, triQ, triR} : Set E2)
    have hconv := convex_convexHull ℝ ({triP, triQ, triR} : Set E2)
    have hmP : triP ∈ convexHull ℝ ({triP, triQ, triR} : Set E2) :=
      subset_convexHull _ _ (by simp)
    have hmQ : triQ ∈ convexHull ℝ ({triP, triQ, triR} : Set E2) :=
      subset_convexHull _ _ (by simp)
    have hmR : triR ∈ convexHull ℝ ({triP, triQ, triR} : Set E2) :=
      subset_convexHull _ _ (by simp)
    by_cases hQR : wQ + wR = 0
    · have hwQ0 : wQ = 0 := by linarith
      have hwR0 : wR = 0 := by linarith
      have hwP1 : wP = 1 := by dsimp [wP, wQ, wR] at *; linarith
      simpa [hwP1, hwQ0, hwR0] using hmP
    · have hQR_pos : 0 < wQ + wR := lt_of_le_of_ne (by linarith) (Ne.symm hQR)
      have hsum : wP + (wQ + wR) = 1 := by dsimp [wP, wQ, wR]; ring
      have heq : wP • triP + wQ • triQ + wR • triR =
          wP • triP + (wQ + wR) • ((wQ / (wQ + wR)) • triQ + (wR / (wQ + wR)) • triR) := by
        ext i
        fin_cases i <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
          field_simp [hQR] <;> ring
      rw [heq]
      refine hconv hmP ?_ hwP hQR_pos.le hsum
      refine hconv hmQ hmR (div_nonneg hwQ hQR_pos.le) (div_nonneg hwR hQR_pos.le) ?_
      field_simp [hQR]

private lemma triSet_isCompactPolyhedron : Convex.IsCompactPolyhedron triSet :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨⟨triP, subset_convexHull _ _ (by simp)⟩,
     ⟨{triP, triQ, triR}, by simp [triSet, Finset.coe_insert, Finset.coe_singleton]⟩⟩

private lemma mem_interior_triSet_iff {x : E2} :
    x ∈ interior triSet ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 0 + 3 * x 1 < 6 := by
  constructor
  · intro hx
    have h0 : x 0 ≠ 0 := by
      intro heq
      have hinner (y : E2) : ⟪(!₂[-1, 0] : E2), y⟫_ℝ = -y 0 := by
        simp [PiLp.inner_apply, Fin.sum_univ_two]
      refine not_mem_interior_of_inner_eq_max (v := !₂[-1, 0]) (c := 0) ?_ ?_ ?_ hx
      · intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num at this
      · intro y hy; rw [hinner]; linarith [(mem_triSet_iff.mp hy).1]
      · rw [hinner]; linarith
    have h1 : x 1 ≠ 0 := by
      intro heq
      have hinner (y : E2) : ⟪(!₂[0, -1] : E2), y⟫_ℝ = -y 1 := by
        simp [PiLp.inner_apply, Fin.sum_univ_two]
      refine not_mem_interior_of_inner_eq_max (v := !₂[0, -1]) (c := 0) ?_ ?_ ?_ hx
      · intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) 1; norm_num at this
      · intro y hy; rw [hinner]; linarith [(mem_triSet_iff.mp hy).2.1]
      · rw [hinner]; linarith
    have h2 : x 0 + 3 * x 1 ≠ 6 := by
      intro heq
      have hinner (y : E2) : ⟪(!₂[1, 3] : E2), y⟫_ℝ = y 0 + 3 * y 1 := by
        simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
      refine not_mem_interior_of_inner_eq_max (v := !₂[1, 3]) (c := 6) ?_ ?_ ?_ hx
      · intro h0; have := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num at this
      · intro y hy; rw [hinner]; exact (mem_triSet_iff.mp hy).2.2
      · rw [hinner]; exact heq
    obtain ⟨le0, le1, le2⟩ := mem_triSet_iff.mp (interior_subset hx)
    exact ⟨lt_of_le_of_ne le0 (Ne.symm h0), lt_of_le_of_ne le1 (Ne.symm h1),
      lt_of_le_of_ne le2 h2⟩
  · intro hx
    let U : Set E2 := {y | 0 < y 0} ∩ ({y | 0 < y 1} ∩ {y | y 0 + 3 * y 1 < 6})
    have hU_open : IsOpen U := by
      have hc (i : Fin 2) : Continuous (fun y : E2 ↦ y i) :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i
      exact (isOpen_lt continuous_const (hc 0)).inter
        ((isOpen_lt continuous_const (hc 1)).inter
          (isOpen_lt ((hc 0).add (continuous_const.mul (hc 1))) continuous_const))
    have hU_sub : U ⊆ triSet := fun y hy ↦
      mem_triSet_iff.mpr ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
    exact interior_maximal hU_sub hU_open ⟨hx.1, ⟨hx.2.1, hx.2.2⟩⟩

private lemma mem_frontier_triSet_iff {x : E2} :
    x ∈ frontier triSet ↔ (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + 3 * x 1 ≤ 6) ∧
      (x 0 = 0 ∨ x 1 = 0 ∨ x 0 + 3 * x 1 = 6) := by
  rw [frontier, triSet_isCompactPolyhedron.isClosed.closure_eq, Set.mem_sdiff,
    mem_triSet_iff, mem_interior_triSet_iff]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, hnot⟩
    refine ⟨⟨h0, h1, h2⟩, ?_⟩
    by_contra hnone
    push Not at hnone
    exact hnot ⟨lt_of_le_of_ne h0 (Ne.symm hnone.1),
      lt_of_le_of_ne h1 (Ne.symm hnone.2.1), lt_of_le_of_ne h2 hnone.2.2⟩
  · rintro ⟨hH, heq⟩
    refine ⟨hH, fun hI ↦ ?_⟩
    rcases heq with e0 | e1 | e2 <;> linarith [hI.1, hI.2.1, hI.2.2]

private lemma e2_norm_sq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- **Example 2** (`kmn.tex`, lines 1146–1148):
for the right triangle `C = convexHull ℝ {P, Q, R}` in `E2` with `P = (0, 0)`, `Q = (6, 0)`,
`R = (0, 2)` and the exterior point `O = (0, 3)`:
1. `O ∉ C` and `Convex.IsCompactPolyhedron C`;
2. The chord `[AB]` with `A = (3, 0) ∈ frontier C` and `B = (3/2, 3/2) ∈ frontier C` satisfies
   `B ∈ segment ℝ O A` and `dist A B = Real.sqrt (9 / 2) > 2 = dist P R`;
3. Every chord `[XY]` with `X, Y ∈ frontier C`, `Y ∈ segment ℝ O X`, and either `X` or `Y` a
   vertex `{P, Q, R}` satisfies `dist X Y ≤ 2 < dist A B`, so no global maximizer has a vertex
   endpoint. -/
theorem example2_triangle_exterior_global_max_no_vertex :
    let P : E2 := !₂[0, 0]
    let Q : E2 := !₂[6, 0]
    let R : E2 := !₂[0, 2]
    let C : Set E2 := convexHull ℝ ({P, Q, R} : Set E2)
    let O : E2 := !₂[0, 3]
    let A : E2 := !₂[3, 0]
    let B : E2 := !₂[3 / 2, 3 / 2]
    (O ∉ C ∧ Convex.IsCompactPolyhedron C) ∧
    (A ∈ frontier C ∧ B ∈ frontier C ∧ B ∈ segment ℝ O A ∧
      dist A B = Real.sqrt (9 / 2) ∧ dist P R = 2 ∧ 2 < Real.sqrt (9 / 2)) ∧
    (∀ X Y : E2, X ∈ frontier C → Y ∈ frontier C → Y ∈ segment ℝ O X →
      (X ∈ ({P, Q, R} : Set E2) ∨ Y ∈ ({P, Q, R} : Set E2)) →
      dist X Y ≤ 2 ∧ dist X Y < dist A B) := by
  intro P Q R C O A B
  change (O ∉ triSet ∧ Convex.IsCompactPolyhedron triSet) ∧
    (A ∈ frontier triSet ∧ B ∈ frontier triSet ∧ B ∈ segment ℝ O A ∧
      dist A B = Real.sqrt (9 / 2) ∧ dist triP triR = 2 ∧ 2 < Real.sqrt (9 / 2)) ∧
    (∀ X Y : E2, X ∈ frontier triSet → Y ∈ frontier triSet → Y ∈ segment ℝ O X →
      (X ∈ ({triP, triQ, triR} : Set E2) ∨ Y ∈ ({triP, triQ, triR} : Set E2)) →
      dist X Y ≤ 2 ∧ dist X Y < dist A B)
  have hO_out : O ∉ triSet := by
    rw [mem_triSet_iff]; simp [O]; norm_num
  have hAB_dist : dist A B = Real.sqrt (9 / 2) := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_eq_norm, e2_norm_sq,
      Real.sq_sqrt (by norm_num)]
    simp [A, B]; norm_num
  have hPR_dist : dist triP triR = 2 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), dist_eq_norm, e2_norm_sq]
    simp
  have h2_lt : 2 < Real.sqrt (9 / 2) := by
    have hsq : Real.sqrt (9 / 2) ^ 2 = 9 / 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt (9 / 2) := Real.sqrt_nonneg _
    nlinarith
  have hAB_facts : A ∈ frontier triSet ∧ B ∈ frontier triSet ∧ B ∈ segment ℝ O A ∧
      dist A B = Real.sqrt (9 / 2) ∧ dist triP triR = 2 ∧ 2 < Real.sqrt (9 / 2) := by
    refine ⟨?_, ?_, ?_, hAB_dist, hPR_dist, h2_lt⟩
    · rw [mem_frontier_triSet_iff]; simp [A]; norm_num
    · rw [mem_frontier_triSet_iff]; simp [B]; norm_num
    · rw [segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      ext i; fin_cases i <;> simp [O, A, B] <;> norm_num
  refine ⟨⟨hO_out, triSet_isCompactPolyhedron⟩, hAB_facts, ?_⟩
  intro X Y hX_fr hY_fr hY_seg hvtx
  have hX_mem : 0 ≤ X 0 ∧ 0 ≤ X 1 ∧ X 0 + 3 * X 1 ≤ 6 := (mem_frontier_triSet_iff.mp hX_fr).1
  have hY_mem : 0 ≤ Y 0 ∧ 0 ≤ Y 1 ∧ Y 0 + 3 * Y 1 ≤ 6 := (mem_frontier_triSet_iff.mp hY_fr).1
  rw [segment_eq_image] at hY_seg
  rcases hY_seg with ⟨t, ht, hY_eq⟩
  have hY0 : Y 0 = t * X 0 := by
    have := congr_fun (congr_arg WithLp.ofLp hY_eq) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, O, Matrix.cons_val_zero, mul_zero,
      zero_add] at this
    exact this.symm
  have hY1 : Y 1 = 3 * (1 - t) + t * X 1 := by
    have := congr_fun (congr_arg WithLp.ofLp hY_eq) 1
    simp [O] at this
    linarith
  have hle2 : dist X Y ≤ 2 := by
    have hsq4 : dist X Y ^ 2 ≤ 4 := by
      rw [dist_eq_norm, e2_norm_sq, PiLp.sub_apply, PiLp.sub_apply]
      rcases hvtx with hX_v | hY_v
      · simp only [mem_insert_iff, mem_singleton_iff] at hX_v
        rcases hX_v with rfl | rfl | rfl
        · -- X = P = (0, 0)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hY0 hY1
          have ht_ge : 1 / 3 ≤ t := by linarith [hY_mem.2.2]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hY0, hY1]
          nlinarith [sq_nonneg (1 - t), sq_nonneg (t - 1 / 3)]
        · -- X = Q = (6, 0)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hY0 hY1
          have ht1 : t = 1 := by linarith [hY_mem.2.2, ht.2]
          simp [ht1, hY0, hY1]
        · -- X = R = (0, 2)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero] at hY0 hY1
          have ht1 : t = 1 := by linarith [hY_mem.2.2, ht.2]
          simp [ht1, hY0, hY1]
      · have ht_ne0 : t ≠ 0 := by
          rintro rfl
          have hYO : Y = O := by ext i; fin_cases i <;> simp [hY0, hY1, O]
          exact hO_out (hYO ▸ (mem_frontier_triSet_iff.mp hY_fr).1 |> mem_triSet_iff.mpr)
        have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_ne0)
        simp only [mem_insert_iff, mem_singleton_iff] at hY_v
        rcases hY_v with rfl | rfl | rfl
        · -- Y = P = (0, 0)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hY0 hY1
          have ht1 : t = 1 := by nlinarith [hX_mem.2.1, ht.2]
          subst ht1
          have hX0 : X 0 = 0 := by linarith
          have hX1 : X 1 = 0 := by linarith
          simp [hX0, hX1]
        · -- Y = Q = (6, 0)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hY0 hY1
          have ht1 : t = 1 := by nlinarith [hX_mem.2.1, ht.2]
          subst ht1
          have hX0 : X 0 = 6 := by linarith
          have hX1 : X 1 = 0 := by linarith
          simp [hX0, hX1]
        · -- Y = R = (0, 2)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hY0 hY1
          have hX0 : X 0 = 0 := (mul_eq_zero.mp hY0.symm).resolve_left ht_pos.ne'
          have hX1_eq : t * X 1 = 3 * t - 1 := by linarith
          have ht_ge : 1 / 3 ≤ t := by nlinarith [hX_mem.2.1]
          have hdiff : t * (2 - X 1) = 1 - t := by linarith
          have hdiff_sq : t ^ 2 * ((X 1 - 2) ^ 2 - 4) ≤ 0 := by
            have : t ^ 2 * ((X 1 - 2) ^ 2 - 4) =
                (t * (2 - X 1)) ^ 2 - 4 * t ^ 2 := by ring
            rw [this, hdiff]
            nlinarith [sq_nonneg (t - 1 / 3)]
          have hsub_le : (X 1 - 2) ^ 2 ≤ 4 := by
            have : (X 1 - 2) ^ 2 - 4 ≤ 0 :=
              nonpos_of_mul_nonpos_right hdiff_sq (sq_pos_of_pos ht_pos)
            linarith
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hX0]
          nlinarith
    nlinarith [dist_nonneg (x := X) (y := Y)]
  exact ⟨hle2, lt_of_le_of_lt hle2 (hAB_dist ▸ h2_lt)⟩

end Example2Triangle

end Papers.arxiv_2506_07252
