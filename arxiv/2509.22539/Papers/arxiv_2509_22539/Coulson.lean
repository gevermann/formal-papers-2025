module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idweep J. Gogoi, J. Buragohain, A. Bharali,
   E. Devi, "On Randić energy of a vertex", arXiv:2509.22539, https://arxiv.org/abs/2509.22539v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2509_22539.Defs
public import Papers.arxiv_2509_22539.BipartiteCharpoly

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Coulson Integral Formula for Randić Energy of a Vertex (Theorem 5.2)

This module formalizes Theorem 5.2 of Idweep J. Gogoi, J. Buragohain, A. Bharali, and E. Devi,
*"On Randić energy of a vertex"* (`arXiv:2509.22539v1`), establishing the Coulson integral formula
for the Randić energy of a vertex (in both real-part and complex Bochner integral forms) in terms
of the vertex-deleted principal submatrix $R(G)_{(v)}$, together with a counterexample on $P_3$
showing that $R(G)_{(v)}$ cannot be replaced by the Randić matrix $R(G - v)$ of the induced
subgraph.

## Main declarations

- `randicVertexDeletedSubmatrix`, `randicVertexDeletedSubmatrix_def`,
  `randicVertexDeletedSubmatrix_apply`, `randicPrincipalSubmatrixCharpoly`,
  `randicPrincipalSubmatrixCharpoly_def`, `integrable_coulsonVertexIntegrand`,
  `randicVertexEnergy_eq_coulson_integral`, `integrable_coulsonVertexComplexIntegrand`,
  `randicVertexEnergy_eq_coulson_complex_integral`, `pathThree_counterexample_thm52`.

## Source correspondence

Corresponds to `Randic_energy_of_a_vertex.tex`
(`arXiv:2509.22539v1`), Section 5, Theorem 5.2
(`\label{Coulson integral formula to energy of a vertex}`, lines 589–594).

## Formalization Notes

See `README.md#formalization-notes` regarding Theorem 5.2: the numerator polynomial is the
characteristic polynomial $\psi_R(G_{(v)}; z) = \det(zI - R(G)_{(v)})$ of the principal
submatrix obtained by deleting row and column $v$ from $R(G)$, rather than $\psi_R(G - v_i; z)$
of the induced subgraph's Randić matrix (falsified on $P_3$ in `pathThree_counterexample_thm52`).
-/

public section

open scoped Matrix Polynomial BigOperators Finset
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2509_22539

/-! ### 1. Coulson Integral Formula for Randić Vertex Energy -/

section CoulsonVertexEnergy

variable {V : Type*} [Fintype V]

/-- The **vertex-deleted principal submatrix** $R(G)_{(v)}$ obtained by deleting row and column
`v` from `randicMatrix G` (keeping the original vertex degrees of `G` in the edge weights). -/
noncomputable def randicVertexDeletedSubmatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Matrix {u : V // u ≠ v} {u : V // u ≠ v} ℝ :=
  (randicMatrix G).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `randicVertexDeletedSubmatrix`. -/
theorem randicVertexDeletedSubmatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    randicVertexDeletedSubmatrix G v =
      (randicMatrix G).submatrix Subtype.val Subtype.val := by rfl

/-- Entrywise evaluation of `randicVertexDeletedSubmatrix`. -/
@[simp, grind =]
theorem randicVertexDeletedSubmatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (i j : {u : V // u ≠ v}) :
    randicVertexDeletedSubmatrix G v i j = randicMatrix G i.1 j.1 := by rfl

/-- The characteristic polynomial $\psi_R(G_{(v)}; x) = \det(xI - R(G)_{(v)})$ of the
vertex-deleted principal submatrix at `v`. -/
noncomputable def randicPrincipalSubmatrixCharpoly [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℝ[X] :=
  (randicVertexDeletedSubmatrix G v).charpoly

/-- Definitional expansion of `randicPrincipalSubmatrixCharpoly`. -/
theorem randicPrincipalSubmatrixCharpoly_def [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    randicPrincipalSubmatrixCharpoly G v = (randicVertexDeletedSubmatrix G v).charpoly := by rfl

private lemma adjugate_diag_eq_det_submatrix_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (M : Matrix ι ι R) (v : ι) :
    M.adjugate v v = (M.submatrix (Subtype.val : {u : ι // u ≠ v} → ι) Subtype.val).det := by
  let e : Unit ⊕ {u : ι // u ≠ v} ≃ ι :=
    { toFun := Sum.elim (fun _ ↦ v) Subtype.val
      invFun := fun u ↦ if h : u = v then Sum.inl () else Sum.inr ⟨u, h⟩
      left_inv := fun x ↦ by
        cases x with
        | inl x => cases x; simp
        | inr u => simp [u.2]
      right_inv := fun u ↦ by by_cases h : u = v <;> simp [h] }
  rw [Matrix.adjugate_apply, ← Matrix.det_submatrix_equiv_self e,
    show (M.updateRow v (Pi.single v 1)).submatrix e e =
      Matrix.fromBlocks (1 : Matrix Unit Unit R) 0 (Matrix.of fun u _ ↦ M u.1 v)
        (M.submatrix (Subtype.val : {u : ι // u ≠ v} → ι) Subtype.val) by
      ext x y
      cases x with
      | inl x =>
        cases y with
        | inl y => cases x; cases y; simp [e]
        | inr y => simp [e, y.2]
      | inr x =>
        cases y with
        | inl y => simp [e, x.2]
        | inr y => simp [e, x.2],
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private lemma z_smul_one_sub_map_eq_charmatrix_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (z : ℂ) :
    z • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ) =
      A.charmatrix.map (Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.charmatrix_apply_eq]
  · simp [hij]

private lemma det_z_smul_one_sub_map_eq_eval₂ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (z : ℂ) :
    (z • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ)).det =
      A.charpoly.eval₂ (algebraMap ℝ ℂ) z := by
  rw [z_smul_one_sub_map_eq_charmatrix_eval]
  change ((Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z).mapMatrix A.charmatrix).det =
    Polynomial.eval₂RingHom (algebraMap ℝ ℂ) z A.charpoly
  rw [← RingHom.map_det, Matrix.charpoly]

private lemma charpoly_ratio_eq_sum_eigenvector_resolvent [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) {x : ℝ} (hx : x ≠ 0) :
    let z : ℂ := Complex.I * (x : ℂ)
    (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) z /
      (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) z =
    ∑ j : V, (((isHermitian_randicMatrix G).eigenvectorUnitary.1 v j : ℂ) ^ 2) /
      (z - ((isHermitian_randicMatrix G).eigenvalues j : ℂ)) := by
  intro z
  let hH := isHermitian_randicMatrix G
  let Y : Matrix V V ℝ := hH.eigenvectorUnitary
  let lam : V → ℝ := hH.eigenvalues
  let YC : Matrix V V ℂ := Y.map (algebraMap ℝ ℂ)
  let RC : Matrix V V ℂ := (randicMatrix G).map (algebraMap ℝ ℂ)
  have hY : Y * Yᵀ = 1 := by
    simpa [Y, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hR : randicMatrix G = Y * Matrix.diagonal lam * Yᵀ := by
    simpa [Y, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hYC : YC * YCᵀ = 1 := by
    ext i j
    simpa [YC, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (algebraMap ℝ ℂ) (congrFun (congrFun hY i) j)
  have hYCt : YCᵀ * YC = 1 := mul_eq_one_comm.mp hYC
  have hRC : RC = YC * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * YCᵀ := by
    ext i j
    have hRij := congrArg (algebraMap ℝ ℂ) (congrFun (congrFun hR i) j)
    simpa [RC, YC, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hRij
  have hne : ∀ j : V, z - (lam j : ℂ) ≠ 0 := fun j h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [z, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add, sub_zero] at him
    exact hx him
  let D : Matrix V V ℂ := Matrix.diagonal (fun j ↦ z - (lam j : ℂ))
  let Dinv : Matrix V V ℂ := Matrix.diagonal (fun j ↦ (z - (lam j : ℂ))⁻¹)
  have hDDinv : D * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, Dinv, mul_inv_cancel₀ (hne i)]
    · simp [D, Dinv, hij]
  have hsub : z • (1 : Matrix V V ℂ) - RC = YC * D * YCᵀ := by
    have h1 : z • (1 : Matrix V V ℂ) = YC * (z • (1 : Matrix V V ℂ)) * YCᵀ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hYC]
    have hD : z • (1 : Matrix V V ℂ) - Matrix.diagonal (fun j ↦ (lam j : ℂ)) = D := by
      ext i j; by_cases hij : i = j <;> simp [D, hij]
    rw [h1, hRC, ← Matrix.sub_mul, ← Matrix.mul_sub, hD]
  let M : Matrix V V ℂ := z • (1 : Matrix V V ℂ) - RC
  let Minv : Matrix V V ℂ := YC * Dinv * YCᵀ
  have hMMinv : M * Minv = 1 := by
    calc
      M * Minv = (YC * D * YCᵀ) * (YC * Dinv * YCᵀ) := by rw [show M = YC * D * YCᵀ from hsub]
      _ = YC * (D * ((YCᵀ * YC) * Dinv)) * YCᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hYCt, Matrix.one_mul, hDDinv, Matrix.mul_one, hYC]
  have hinv_vv : (M⁻¹) v v = ∑ j : V, ((Y v j : ℂ) ^ 2) / (z - (lam j : ℂ)) := by
    rw [Matrix.inv_eq_right_inv hMMinv]
    simp only [Minv, YC, Dinv, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.map_apply, Complex.coe_algebraMap, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring_nf
  have hdetM : M.det = (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) z := by
    rw [randicCharpoly_def]; exact det_z_smul_one_sub_map_eq_eval₂ (randicMatrix G) z
  have hadjM :
      M.adjugate v v = (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) z := by
    rw [adjugate_diag_eq_det_submatrix_ne M v, randicPrincipalSubmatrixCharpoly_def,
      ← det_z_smul_one_sub_map_eq_eval₂]
    congr 1; ext ⟨i, hi⟩ ⟨j, hj⟩
    by_cases hij : i = j
    · subst hij; simp [M, RC, randicVertexDeletedSubmatrix_def]
    · have hij' : (⟨i, hi⟩ : {u : V // u ≠ v}) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
      simp [M, RC, hij, hij', randicVertexDeletedSubmatrix_def]
  have hcramer : (M⁻¹) v v =
      (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) z /
        (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) z := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hadjM, hdetM, Ring.inverse_eq_inv',
      div_eq_inv_mul]
  rw [← hcramer, hinv_vv]

private lemma one_sub_coulson_ratio [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) {x : ℝ} (hx : x ≠ 0) :
    let hH := isHermitian_randicMatrix G
    let z : ℂ := Complex.I * (x : ℂ)
    (1 : ℂ) - Complex.I * (x : ℂ) *
      (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
      (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) =
    ∑ j : V, ((hH.eigenvectorUnitary.1 v j : ℂ) ^ 2) *
      (-(hH.eigenvalues j : ℂ) / (z - (hH.eigenvalues j : ℂ))) := by
  intro hH z
  have hY :
      (hH.eigenvectorUnitary : Matrix V V ℝ) * (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hrowC : ∑ j : V, ((hH.eigenvectorUnitary.1 v j : ℂ) ^ 2) = 1 := by
    exact_mod_cast (by simpa [Matrix.mul_apply, sq] using congrFun (congrFun hY v) v :
      ∑ j : V, (hH.eigenvectorUnitary.1 v j) ^ 2 = 1)
  have hne : ∀ j : V, z - (hH.eigenvalues j : ℂ) ≠ 0 := fun j h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [z, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add, sub_zero] at him
    exact hx him
  have hratio := charpoly_ratio_eq_sum_eigenvector_resolvent G v hx
  dsimp only at hratio
  rw [show (1 : ℂ) - Complex.I * (x : ℂ) *
      (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
      (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) =
      1 - z * ((randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) z /
        (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) z) by simp [z, mul_div_assoc],
    hratio, ← hrowC, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (1 : ℂ) - z / (z - (hH.eigenvalues j : ℂ)) =
      -(hH.eigenvalues j : ℂ) / (z - (hH.eigenvalues j : ℂ)) := by field_simp [hne j]; ring
  rw [← h1]; ring

private lemma re_one_sub_coulson_ratio [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) {x : ℝ} (hx : x ≠ 0) :
    (1 - (Complex.I * (x : ℂ) *
      (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
      (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re =
    ∑ j : V,
      ((isHermitian_randicMatrix G).eigenvectorUnitary.1 v j) ^ 2 *
        (((isHermitian_randicMatrix G).eigenvalues j) ^ 2 /
          (x ^ 2 + ((isHermitian_randicMatrix G).eigenvalues j) ^ 2)) := by
  let hH := isHermitian_randicMatrix G
  have h0 := congrArg Complex.re (one_sub_coulson_ratio G v hx)
  change (1 - Complex.I * (x : ℂ) *
      (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
      (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ))).re = _ at h0
  rw [h0, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ((hH.eigenvectorUnitary.1 v j : ℂ) ^ 2) =
      (((hH.eigenvectorUnitary.1 v j) ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  congr 1
  have hden : Complex.normSq (Complex.I * (x : ℂ) - (hH.eigenvalues j : ℂ)) =
      x ^ 2 + (hH.eigenvalues j) ^ 2 := by simp [Complex.normSq_apply]; ring
  rw [Complex.div_re, hden]; simp; ring

private lemma integrable_sq_div_sq_add_sq (a : ℝ) :
    Integrable (fun x : ℝ ↦ a ^ 2 / (x ^ 2 + a ^ 2)) := by
  by_cases ha : a = 0
  · subst ha; simp
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    rw [show (fun x : ℝ ↦ a ^ 2 / (x ^ 2 + a ^ 2)) = fun x : ℝ ↦ (1 + (x / |a|) ^ 2)⁻¹ from
      funext fun x ↦ by
        have hd : x ^ 2 + a ^ 2 ≠ 0 := by positivity
        have hd' : 1 + (x / |a|) ^ 2 ≠ 0 := by positivity
        field_simp [ha_pos.ne', hd, hd']; nlinarith [sq_abs a]]
    exact integrable_inv_one_add_sq.comp_div ha_pos.ne'

private lemma integral_sq_div_sq_add_sq (a : ℝ) :
    ∫ x : ℝ, a ^ 2 / (x ^ 2 + a ^ 2) = Real.pi * |a| := by
  by_cases ha : a = 0
  · subst ha; simp
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    rw [show (fun x : ℝ ↦ a ^ 2 / (x ^ 2 + a ^ 2)) = fun x : ℝ ↦ (1 + (x / |a|) ^ 2)⁻¹ from
        funext fun x ↦ by
          have hd : x ^ 2 + a ^ 2 ≠ 0 := by positivity
          have hd' : 1 + (x / |a|) ^ 2 ≠ 0 := by positivity
          field_simp [ha_pos.ne', hd, hd']; nlinarith [sq_abs a],
      Measure.integral_comp_div (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) |a|,
      integral_univ_inv_one_add_sq, abs_of_pos ha_pos, smul_eq_mul, mul_comm]

private lemma integrable_finset_sum_set {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ j : ι, Integrable (f j)) :
    Integrable (fun x : ℝ ↦ ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [show (fun x : ℝ ↦ ∑ i ∈ insert j s, f i x) = fun x : ℝ ↦ f j x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert hj]
    exact (hf j).add ih

private lemma integral_finset_sum_univ {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ j : ι, Integrable (f j)) :
    (∫ x : ℝ, ∑ j : ι, f j x) = ∑ j : ι, ∫ x : ℝ, f j x := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [show (fun x : ℝ ↦ ∑ i ∈ insert j s, f i x) = fun x : ℝ ↦ f j x + ∑ i ∈ s, f i x from
        funext fun x ↦ Finset.sum_insert hj,
      integral_add (hf j) (integrable_finset_sum_set s f hf), Finset.sum_insert hj, ih]

private lemma ae_ne_zero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

/-- Integrability on `ℝ` of the real part of the vertex Coulson integrand
`x ↦ (1 - (I * x * ψ_R(G_{(v)}; I * x) / ψ_R(G; I * x))).re`. -/
theorem integrable_coulsonVertexIntegrand [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    Integrable (fun x : ℝ ↦
      (1 - (Complex.I * (x : ℂ) *
        (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
        (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re) := by
  let hH : (randicMatrix G).IsHermitian := isHermitian_randicMatrix G
  let Y : Matrix V V ℝ := hH.eigenvectorUnitary
  refine (integrable_finset_sum_set Finset.univ
    (fun j x ↦ (Y v j) ^ 2 * ((hH.eigenvalues j) ^ 2 / (x ^ 2 + (hH.eigenvalues j) ^ 2)))
    fun j ↦ (integrable_sq_div_sq_add_sq (hH.eigenvalues j)).const_mul ((Y v j) ^ 2)).congr ?_
  filter_upwards [ae_ne_zero] with x hx0
  exact (re_one_sub_coulson_ratio G v hx0).symm

/-- **Coulson integral formula for Randić vertex energy**:
For any finite simple graph `G` and vertex `v : V`, the Randić vertex energy $\mathcal{RE}_G(v)$
is given by the Coulson integral formula
$$\mathcal{RE}_G(v) = \frac{1}{\pi} \int_{\mathbb{R}} \mathrm{Re}\!\left(1 -
  \frac{\mathbf{i} x\, \psi_R(G_{(v)}; \mathbf{i} x)}{\psi_R(G; \mathbf{i} x)}\right) dx,$$
where $\psi_R(G_{(v)}; z) = \det(zI - R(G)_{(v)})$ is the characteristic polynomial of the
vertex-deleted principal submatrix `randicVertexDeletedSubmatrix G v`. -/
theorem randicVertexEnergy_eq_coulson_integral [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    randicVertexEnergy G v =
      (1 / Real.pi) * ∫ x : ℝ,
        (1 - (Complex.I * (x : ℂ) *
          (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
          (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re := by
  let hH : (randicMatrix G).IsHermitian := isHermitian_randicMatrix G
  let Y : Matrix V V ℝ := hH.eigenvectorUnitary
  have hae :
      (fun x : ℝ ↦
        (1 - (Complex.I * (x : ℂ) *
          (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
          (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re) =ᵐ[volume]
      fun x : ℝ ↦
        ∑ j : V, (Y v j) ^ 2 *
          ((hH.eigenvalues j) ^ 2 / (x ^ 2 + (hH.eigenvalues j) ^ 2)) := by
    filter_upwards [ae_ne_zero] with x hx0
    exact re_one_sub_coulson_ratio G v hx0
  rw [integral_congr_ae hae,
    integral_finset_sum_univ
      (fun j x ↦ (Y v j) ^ 2 * ((hH.eigenvalues j) ^ 2 / (x ^ 2 + (hH.eigenvalues j) ^ 2)))
      fun j ↦ (integrable_sq_div_sq_add_sq (hH.eigenvalues j)).const_mul ((Y v j) ^ 2)]
  simp only [integral_const_mul, integral_sq_div_sq_add_sq]
  rw [randicVertexEnergy_eq_sum_eigenvectorUnitary_sq_mul_abs G v, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    dsimp only [Y]
    field_simp [Real.pi_ne_zero]

end CoulsonVertexEnergy

/-! ### 2. Complex Bochner Integral and Counterexample for Theorem 5.2 -/

section CoulsonComplexAndCounterexample

variable {V : Type*} [Fintype V]

private lemma im_one_sub_coulson_ratio [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) {x : ℝ} (hx : x ≠ 0) :
    (1 - (Complex.I * (x : ℂ) *
      (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
      (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).im =
    ∑ j : V,
      ((isHermitian_randicMatrix G).eigenvectorUnitary.1 v j) ^ 2 *
        ((isHermitian_randicMatrix G).eigenvalues j * x /
          (x ^ 2 + ((isHermitian_randicMatrix G).eigenvalues j) ^ 2)) := by
  let hH := isHermitian_randicMatrix G
  have h0 := congrArg Complex.im (one_sub_coulson_ratio G v hx)
  change (1 - Complex.I * (x : ℂ) *
      (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
      (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ))).im = _ at h0
  rw [h0, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ((hH.eigenvectorUnitary.1 v j : ℂ) ^ 2) =
      (((hH.eigenvectorUnitary.1 v j) ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
  congr 1
  have hden : Complex.normSq (Complex.I * (x : ℂ) - (hH.eigenvalues j : ℂ)) =
      x ^ 2 + (hH.eigenvalues j) ^ 2 := by simp [Complex.normSq_apply]; ring
  rw [Complex.div_im, hden]; simp; ring

private lemma integrable_im_coulson_term (a : ℝ) :
    Integrable (fun x : ℝ ↦ a * (1 - a ^ 2) * x / ((x ^ 2 + a ^ 2) * (x ^ 2 + 1))) := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hcont :
        Continuous (fun x : ℝ ↦ a * (1 - a ^ 2) * x / ((x ^ 2 + a ^ 2) * (x ^ 2 + 1))) :=
      Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by positivity
    refine (integrable_inv_one_add_sq.const_mul (|1 - a ^ 2| / 2)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul a (1 - a ^ 2),
      abs_of_pos (by positivity : 0 < (x ^ 2 + a ^ 2) * (x ^ 2 + 1))]
    have hamgm : 2 * (|a| * |x|) ≤ x ^ 2 + a ^ 2 := by
      nlinarith [sq_nonneg (|x| - |a|), sq_abs x, sq_abs a]
    have hdiv1 : |a| * |x| / (x ^ 2 + a ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc
      |a| * |1 - a ^ 2| * |x| / ((x ^ 2 + a ^ 2) * (x ^ 2 + 1))
          = |1 - a ^ 2| * (|a| * |x| / (x ^ 2 + a ^ 2)) * (1 + x ^ 2)⁻¹ := by
            rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ |1 - a ^ 2| * (1 / 2) * (1 + x ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv1 (abs_nonneg _)) (by positivity)
      _ = |1 - a ^ 2| / 2 * (1 + x ^ 2)⁻¹ := by ring

private lemma integrable_im_coulsonVertexIntegrand [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    Integrable (fun x : ℝ ↦
      (1 - (Complex.I * (x : ℂ) *
        (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
        (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).im) := by
  let hH : (randicMatrix G).IsHermitian := isHermitian_randicMatrix G
  let Y : Matrix V V ℝ := hH.eigenvectorUnitary
  let lam : V → ℝ := hH.eigenvalues
  have hY : Y * Yᵀ = 1 := by
    simpa [Y, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hR : randicMatrix G = Y * Matrix.diagonal lam * Yᵀ := by
    simpa [Y, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hdiag0 : ∑ j : V, (Y v j) ^ 2 * lam j = 0 := by
    have h1 := randicMatrix_pow_diag_eq_sum_sq_mul_pow G hY hR 1 v
    simp only [pow_one, randicMatrix_apply_self] at h1; exact h1.symm
  refine (integrable_finset_sum_set Finset.univ
    (fun j x ↦ (Y v j) ^ 2 *
      (lam j * (1 - (lam j) ^ 2) * x / ((x ^ 2 + (lam j) ^ 2) * (x ^ 2 + 1))))
    fun j ↦ (integrable_im_coulson_term (lam j)).const_mul ((Y v j) ^ 2)).congr ?_
  filter_upwards [ae_ne_zero] with x hx0
  rw [im_one_sub_coulson_ratio G v hx0]
  have hsub0 : (∑ j : V, (Y v j) ^ 2 * (lam j * x / (x ^ 2 + 1))) = 0 := by
    rw [show (∑ j : V, (Y v j) ^ 2 * (lam j * x / (x ^ 2 + 1))) =
        (∑ j : V, (Y v j) ^ 2 * lam j) * (x / (x ^ 2 + 1)) from by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hdiag0, zero_mul]
  rw [← sub_zero (∑ j : V, (Y v j) ^ 2 * (lam j * x / (x ^ 2 + (lam j) ^ 2))), ← hsub0,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : lam j = 0
  · simp [hj]
  · have hd1 : x ^ 2 + (lam j) ^ 2 ≠ 0 := by positivity
    have hd2 : x ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hd1, hd2]; ring

/-- Integrability on `ℝ` of the complex-valued vertex Coulson integrand
`x ↦ 1 - I * x * ψ_R(G_{(v)}; I * x) / ψ_R(G; I * x)`. -/
theorem integrable_coulsonVertexComplexIntegrand [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    Integrable (fun x : ℝ ↦
      (1 : ℂ) - Complex.I * (x : ℂ) *
        (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
        (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ))) := by
  let f : ℝ → ℂ := fun x ↦
    (1 : ℂ) - Complex.I * (x : ℂ) *
      (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
      (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ))
  have hre : Integrable (fun x : ℝ ↦ (f x).re) := by
    simpa [f, mul_div_assoc] using integrable_coulsonVertexIntegrand G v
  have him : Integrable (fun x : ℝ ↦ (f x).im) := by
    simpa [f, mul_div_assoc] using integrable_im_coulsonVertexIntegrand G v
  have hf_int : Integrable f := by
    rw [show f = fun x : ℝ ↦ ((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I from
      funext fun x ↦ (Complex.re_add_im (f x)).symm]
    exact hre.ofReal.add (him.ofReal.mul_const Complex.I)
  exact hf_int

/-- **Complex Bochner Coulson integral formula for Randić vertex energy**:
For any finite simple graph `G` and vertex `v : V`, the Randić vertex energy $\mathcal{RE}_G(v)$
equals the complex Bochner integral
$$\mathcal{RE}_G(v) = \frac{1}{\pi} \int_{\mathbb{R}} \left(1 -
  \frac{\mathbf{i} x\, \psi_R(G_{(v)}; \mathbf{i} x)}{\psi_R(G; \mathbf{i} x)}\right) dx.$$ -/
theorem randicVertexEnergy_eq_coulson_complex_integral [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (randicVertexEnergy G v : ℂ) =
      (1 / (Real.pi : ℂ)) * ∫ x : ℝ,
        ((1 : ℂ) - Complex.I * (x : ℂ) *
          (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
          (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ))) := by
  let f : ℝ → ℂ := fun x ↦
    (1 : ℂ) - Complex.I * (x : ℂ) *
      (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
      (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ))
  have hre : Integrable (fun x : ℝ ↦ (f x).re) := by
    simpa [f, mul_div_assoc] using integrable_coulsonVertexIntegrand G v
  have him : Integrable (fun x : ℝ ↦ (f x).im) := by
    simpa [f, mul_div_assoc] using integrable_im_coulsonVertexIntegrand G v
  have him_odd : (fun x : ℝ ↦ (f (-x)).im) =ᵐ[volume] fun x : ℝ ↦ -(f x).im := by
    filter_upwards [ae_ne_zero] with x hx0
    have h1 := im_one_sub_coulson_ratio G v (neg_ne_zero.mpr hx0)
    have h2 := im_one_sub_coulson_ratio G v hx0
    change (f (-x)).im = _ at h1; change (f x).im = _ at h2
    rw [h1, h2, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have him_zero : (∫ x : ℝ, (f x).im) = 0 := by
    have hcomp := Measure.integral_comp_mul_left (fun x : ℝ ↦ (f x).im) (-1)
    have hneg1 : (fun x : ℝ ↦ (f (-1 * x)).im) = fun x : ℝ ↦ (f (-x)).im :=
      funext fun x ↦ by simp
    have hnorm : |(-1 : ℝ)⁻¹| = 1 := by norm_num
    rw [hneg1, integral_congr_ae him_odd, integral_neg, hnorm, one_smul] at hcomp; linarith
  have hint_f : (∫ x : ℝ, f x) = ((∫ x : ℝ, (f x).re : ℝ) : ℂ) := by
    have hadd := integral_add hre.ofReal (him.ofReal.mul_const Complex.I)
    have h1 : (∫ x : ℝ, ((f x).re : ℂ)) = ((∫ x : ℝ, (f x).re : ℝ) : ℂ) := integral_ofReal
    have h2 : (∫ x : ℝ, ((f x).im : ℂ) * Complex.I) =
        ((∫ x : ℝ, (f x).im : ℝ) : ℂ) * Complex.I := by
      rw [integral_mul_const]; exact congrArg (· * Complex.I) integral_ofReal
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (Complex.re_add_im (f x)).symm),
      show (∫ x : ℝ, (((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I)) =
        (∫ x : ℝ, ((f x).re : ℂ)) + ∫ x : ℝ, ((f x).im : ℂ) * Complex.I from hadd,
      h1, h2, him_zero, Complex.ofReal_zero, zero_mul, add_zero]
  change (randicVertexEnergy G v : ℂ) = (1 / (Real.pi : ℂ)) * ∫ x : ℝ, f x
  rw [hint_f, randicVertexEnergy_eq_coulson_integral G v,
    show (∫ x : ℝ, (f x).re) = ∫ x : ℝ, (1 - (Complex.I * (x : ℂ) *
      (randicPrincipalSubmatrixCharpoly G v).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
      (randicCharpoly G).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re from by
      simp [f, mul_div_assoc]]
  push_cast; rfl

/-- **Counterexample for the vertex-deleted numerator polynomial on $P_3$**: on the 3-vertex path
$P_3$ at leaf vertex `0`, replacing the characteristic polynomial $\psi_R((P_3)_{(0)}; z)$ of the
vertex-deleted principal submatrix $R(P_3)_{(0)}$ by $\psi_R(P_3 - 0; z) = \psi_R(K_2; z) =
z^2 - 1$ makes the Coulson integral equal to `0`, whereas $\mathcal{RE}_{P_3}(0) = 1 / 2$. -/
theorem pathThree_counterexample_thm52 :
    let P₃ : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    P₃.Connected ∧
      2 ≤ Fintype.card (Fin 3) ∧
      randicVertexEnergy P₃ 0 = 1 / 2 ∧
      ((1 / Real.pi) * ∫ x : ℝ,
        (1 - (Complex.I * (x : ℂ) *
          (randicCharpoly (P₃.induce {u : Fin 3 | u ≠ 0})).eval₂ (algebraMap ℝ ℂ)
            (Complex.I * (x : ℂ)) /
          (randicCharpoly P₃).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re) = 0 ∧
      randicVertexEnergy P₃ 0 ≠
        (1 / Real.pi) * ∫ x : ℝ,
          (1 - (Complex.I * (x : ℂ) *
            (randicCharpoly (P₃.induce {u : Fin 3 | u ≠ 0})).eval₂ (algebraMap ℝ ℂ)
              (Complex.I * (x : ℂ)) /
            (randicCharpoly P₃).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re := by
  classical
  dsimp only
  let P₃ : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  have hdeg0 : P₃.degree 0 = 1 := by decide
  have hdeg1 : P₃.degree 1 = 2 := by decide
  have hdeg2 : P₃.degree 2 = 1 := by decide
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / Real.sqrt 2
    | 0, 2 => 1 / 2
    | 1, 0 => 1 / Real.sqrt 2
    | 1, 1 => 0
    | 1, 2 => -1 / Real.sqrt 2
    | 2, 0 => 1 / 2
    | 2, 1 => -1 / Real.sqrt 2
    | 2, 2 => 1 / 2
    | _, _ => 0
  let lam : Fin 3 → ℝ := ![1, 0, -1]
  have hY : Y * Yᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Y, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
          Fin.sum_univ_three, Matrix.of_apply, Fin.isValue]
        norm_num
        field_simp [hne2]; nlinarith [hsq2]
  have hm00 : randicMatrix P₃ 0 0 = 0 := randicMatrix_apply_self P₃ 0
  have hm11 : randicMatrix P₃ 1 1 = 0 := randicMatrix_apply_self P₃ 1
  have hm22 : randicMatrix P₃ 2 2 = 0 := randicMatrix_apply_self P₃ 2
  have hm02 : randicMatrix P₃ 0 2 = 0 := by simp [randicMatrix_apply, show ¬ P₃.Adj 0 2 by decide]
  have hm20 : randicMatrix P₃ 2 0 = 0 := by simp [randicMatrix_apply, show ¬ P₃.Adj 2 0 by decide]
  have hm01 : randicMatrix P₃ 0 1 = 1 / Real.sqrt 2 := by
    rw [randicMatrix_apply_of_adj P₃ (by decide), hdeg0, hdeg1]; norm_num
  have hm10 : randicMatrix P₃ 1 0 = 1 / Real.sqrt 2 := by
    rw [randicMatrix_apply_of_adj P₃ (by decide), hdeg0, hdeg1]; norm_num
  have hm12 : randicMatrix P₃ 1 2 = 1 / Real.sqrt 2 := by
    rw [randicMatrix_apply_of_adj P₃ (by decide), hdeg1, hdeg2]; norm_num
  have hm21 : randicMatrix P₃ 2 1 = 1 / Real.sqrt 2 := by
    rw [randicMatrix_apply_of_adj P₃ (by decide), hdeg1, hdeg2]; norm_num
  have hm_entry (i j : Fin 3) :
      randicMatrix P₃ i j =
        match i.val, j.val with
        | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 1 / Real.sqrt 2
        | _, _ => 0 := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · exact hm00
    · exact hm01
    · exact hm02
    · exact hm10
    · exact hm11
    · exact hm12
    · exact hm20
    · exact hm21
    · exact hm22
  have hR : randicMatrix P₃ = Y * Matrix.diagonal lam * Yᵀ := by
    ext i j
    rw [hm_entry i j]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, Y, lam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_ite, mul_zero] <;>
      norm_num <;> field_simp [hne2] <;> norm_num
  have henergy : randicVertexEnergy P₃ 0 = 1 / 2 := by
    rw [randicVertexEnergy_eq_sum_sq_mul_abs P₃ hY hR 0, Fin.sum_univ_three]
    dsimp [Y, lam]; norm_num
  let H₀ := P₃.induce {u : Fin 3 | u ≠ 0}
  have hcp_H₀ (x : ℝ) :
      (randicCharpoly H₀).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) = -((x : ℂ) ^ 2 + 1) := by
    rw [randicCharpoly_def, ← det_z_smul_one_sub_map_eq_eval₂]
    let e : Fin 2 ≃ {u : Fin 3 | u ≠ 0} :=
      { toFun := fun i ↦ if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
        invFun := fun u ↦ if u.1 = 1 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun ⟨u, hu⟩ ↦ by fin_cases u <;> simp at hu ⊢ }
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
    have hd1 : H₀.degree ⟨1, by decide⟩ = 1 := by decide
    have hd2 : H₀.degree ⟨2, by decide⟩ = 1 := by decide
    have h00 : randicMatrix H₀ (e 0) (e 0) = 0 := randicMatrix_apply_self H₀ (e 0)
    have h11 : randicMatrix H₀ (e 1) (e 1) = 0 := randicMatrix_apply_self H₀ (e 1)
    have h01 : randicMatrix H₀ (e 0) (e 1) = 1 := by
      change randicMatrix H₀ ⟨1, by decide⟩ ⟨2, by decide⟩ = 1
      rw [randicMatrix_apply_of_adj H₀ (by decide), hd1, hd2]; norm_num
    have h10 : randicMatrix H₀ (e 1) (e 0) = 1 := by
      change randicMatrix H₀ ⟨2, by decide⟩ ⟨1, by decide⟩ = 1
      rw [randicMatrix_apply_of_adj H₀ (by decide), hd1, hd2]; norm_num
    have hne01 : e 0 ≠ e 1 := fun h ↦ absurd (e.injective h) (by decide)
    have hne10 : e 1 ≠ e 0 := fun h ↦ absurd (e.injective h) (by decide)
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, Complex.coe_algebraMap, smul_eq_mul, Fin.isValue, ↓reduceIte,
      h00, h11, h01, h10, hne01, hne10, mul_one, mul_zero, Complex.ofReal_zero,
      Complex.ofReal_one, sub_zero, zero_sub]
    calc
      (Complex.I * (x : ℂ)) * (Complex.I * (x : ℂ)) - (-1) * (-1)
          = Complex.I ^ 2 * (x : ℂ) ^ 2 - 1 := by ring
      _ = -((x : ℂ) ^ 2 + 1) := by rw [Complex.I_sq]; ring
  have hcp_P₃ (x : ℝ) :
      (randicCharpoly P₃).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) =
        -Complex.I * (x : ℂ) * ((x : ℂ) ^ 2 + 1) := by
    rw [randicCharpoly_def, ← det_z_smul_one_sub_map_eq_eval₂, Matrix.det_fin_three]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      Complex.coe_algebraMap, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one,
      Fin.reduceEq, mul_one, mul_zero, hm00, hm11, hm22, hm02, hm20, hm01, hm10, hm12, hm21,
      Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_one, sub_zero, zero_sub]
    have hsq2C : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hinv2C : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
      field_simp [Complex.ofReal_ne_zero.mpr hne2]; rw [hsq2C]
    calc
      Complex.I * (x : ℂ) * (Complex.I * (x : ℂ)) * (Complex.I * (x : ℂ)) -
          Complex.I * (x : ℂ) * -(1 / (Real.sqrt 2 : ℂ)) * -(1 / (Real.sqrt 2 : ℂ)) -
          -(1 / (Real.sqrt 2 : ℂ)) * -(1 / (Real.sqrt 2 : ℂ)) * (Complex.I * (x : ℂ)) +
          0 + 0 * -(1 / (Real.sqrt 2 : ℂ)) * -(1 / (Real.sqrt 2 : ℂ))
          = Complex.I ^ 2 * Complex.I * (x : ℂ) ^ 3 -
              2 * (Complex.I * (x : ℂ)) * ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 := by ring
      _ = -Complex.I * (x : ℂ) * ((x : ℂ) ^ 2 + 1) := by rw [hinv2C, Complex.I_sq]; ring
  have hint_zero :
      ((1 / Real.pi) * ∫ x : ℝ,
        (1 - (Complex.I * (x : ℂ) *
          (randicCharpoly H₀).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
          (randicCharpoly P₃).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re) = 0 := by
    have hae :
        (fun x : ℝ ↦
          (1 - (Complex.I * (x : ℂ) *
            (randicCharpoly H₀).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)) /
            (randicCharpoly P₃).eval₂ (algebraMap ℝ ℂ) (Complex.I * (x : ℂ)))).re) =ᵐ[volume]
        fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [ae_ne_zero] with x hx0
      rw [hcp_H₀ x, hcp_P₃ x]
      have hden_ne : (x : ℂ) ^ 2 + 1 ≠ 0 := fun h0 ↦ by
        have hre0 := congrArg Complex.re h0
        simp [sq] at hre0; nlinarith [sq_nonneg x]
      rw [show Complex.I * (x : ℂ) * -((x : ℂ) ^ 2 + 1) /
          (-Complex.I * (x : ℂ) * ((x : ℂ) ^ 2 + 1)) = 1 from by
        field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hx0, hden_ne],
        sub_self, Complex.zero_re]
    rw [integral_congr_ae hae, integral_zero, mul_zero]
  refine ⟨SimpleGraph.connected_pathGraph.mpr (by decide), by decide, henergy, hint_zero, ?_⟩
  rw [henergy, hint_zero]; norm_num

end CoulsonComplexAndCounterexample

end Papers.arxiv_2509_22539
