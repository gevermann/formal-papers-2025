module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaonan Dong, Tanvi Wadhawan, "A Note on
   the Constants in Inverse Trace Inequalities for Polynomials Orthogonal to Lower-Order
   Subspaces", arXiv:2512.14570, https://arxiv.org/abs/2512.14570, DOI:
   https://doi.org/10.1007/s10915-026-03422-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14570.Defs
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Inverse Trace Inequality on a Planar Triangle (Section 3)

This module formalizes Section 3 of Zhaonan Dong and Tanvi Wadhawan, *A Note on the Constants in
Inverse Trace Inequalities for Polynomials Orthogonal to Lower-Order Subspaces*
(`arXiv:2512.14570`, `Inverse_estimate.tex`), following the paper's proof on the
reference triangle $\hat{T} = \{(r, s) \mid -1 \le r, s \le 1,\; r + s \le 0\}$ via the 2D Duffy
mapping, the 2D Proriol–Koornwinder–Dubiner (PKD) orthonormal polynomial basis, the block-diagonal
face mass matrix with rank-one blocks $Z^{(i)}$, and affine scaling to an arbitrary planar
triangle $T$.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `refTrianglePaper`, `mem_refTrianglePaper_closedInterior_iff`: the paper's reference triangle
  $\hat{T}$ with vertices $(-1, -1)$, $(1, -1)$, $(-1, 1)$.
- `duffyMap2D`, `setIntegral_refTrianglePaper_duffy`: the 2D Duffy map from $[-1, 1]^2$ onto
  $\hat{T}$ and the associated change-of-variables integral formula.
- `pkdBasis2DPoly`, `pkdBasis2D`, `pkdBasis2D_mem_polySubspace`, `pkdBasis2D_duffy`,
  `pkdBasis2D_face`, `integral_pkdBasis2D_mul`: the 2D PKD orthonormal polynomial basis on
  $\hat{T}$.
- `triangleFaceMatrix`, `triangleFaceMatrix_eq`, `triangleBlockVec`, `triangleBlockMatrix`,
  `triangleBlockEigenvalue_le`, `triangleBlockEigenvalue_eq`: the block-diagonal face mass matrix
  $L$ and its rank-one blocks $Z^{(i)}$.
- `triangle_inverse_trace_ref`: the inverse trace inequality on the reference triangle $\hat{T}$.
- `setIntegral_simplexFace_refTrianglePaper_sq`: exact identification of the 1D Hausdorff face
  integral on $\hat{T}$ with the $[-1, 1]$ edge integral via radial divergence and FTC.
- `triangle_inverse_trace_inequality`: the sharp inverse trace inequality on an arbitrary planar
  triangle $T$ ($d = 2$ case of Theorem 1.1).

## Source correspondence

- `Inverse_estimate.tex` Section 3 (Inverse inequality on a 2D triangle, establishing Theorem 1.1
  for $d = 2$).
-/

public section

namespace Papers.arxiv_2512_14570

open MeasureTheory Polynomial
open scoped RealInnerProductSpace

/-! ### Private algebraic and integration helpers -/

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hrew : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a t)) (integrable_finset_sum_aux t hft),
      ih hft, Finset.sum_insert ha]

private lemma totalDegree_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℝ) (d : ℕ) (hf : ∀ x ∈ s, (f x).totalDegree ≤ d) :
    (∑ x ∈ s, f x).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a t))
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

/-! ### 1. Reference triangle $\hat{T}$ and 2D Duffy mapping -/

section ReferenceTriangleAndDuffy

private noncomputable def refToPaper2D :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := (2 : ℝ) • u + WithLp.toLp 2 ![(-1 : ℝ), -1]
  invFun v := (2 : ℝ)⁻¹ • (v - WithLp.toLp 2 ![(-1 : ℝ), -1])
  left_inv u := by
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  right_inv v := by
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  linear :=
    { toFun := fun v ↦ (2 : ℝ) • v
      map_add' := fun u v ↦ smul_add (2 : ℝ) u v
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      invFun := fun v ↦ (2 : ℝ)⁻¹ • v
      left_inv := fun v ↦ by ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
      right_inv := fun v ↦ by ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring }
  map_vadd' p v := by
    ext i
    change ((2 : ℝ) • (v + p) + WithLp.toLp 2 ![(-1 : ℝ), -1]).ofLp i =
      ((2 : ℝ) • v + ((2 : ℝ) • p + WithLp.toLp 2 ![(-1 : ℝ), -1])).ofLp i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The paper's reference triangle $\hat{T} = \{(r, s) \mid -1 \le r, s \le 1,\; r + s \le 0\}$
with vertices `(-1, -1)`, `(1, -1)`, and `(-1, 1)`. -/
noncomputable def refTrianglePaper : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  (FiniteElement.refSimplex 2).map refToPaper2D.toAffineMap refToPaper2D.injective

theorem refTrianglePaper_points_zero :
    refTrianglePaper.points 0 = WithLp.toLp 2 ![(-1 : ℝ), -1] := by
  ext i
  change ((2 : ℝ) • (FiniteElement.refSimplex 2).points 0 +
      WithLp.toLp 2 ![(-1 : ℝ), -1]).ofLp i = (WithLp.toLp 2 ![(-1 : ℝ), -1]).ofLp i
  rw [FiniteElement.refSimplex_points_zero]
  simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul,
    mul_zero, zero_add]

theorem refTrianglePaper_points_one :
    refTrianglePaper.points 1 = WithLp.toLp 2 ![(1 : ℝ), -1] := by
  ext i
  change ((2 : ℝ) • (FiniteElement.refSimplex 2).points 1 +
      WithLp.toLp 2 ![(-1 : ℝ), -1]).ofLp i = (WithLp.toLp 2 ![(1 : ℝ), -1]).ofLp i
  rw [show (FiniteElement.refSimplex 2).points 1 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) from
    FiniteElement.refSimplex_points_succ 2 0]
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> norm_num

theorem refTrianglePaper_points_two :
    refTrianglePaper.points 2 = WithLp.toLp 2 ![(-1 : ℝ), 1] := by
  ext i
  change ((2 : ℝ) • (FiniteElement.refSimplex 2).points 2 +
      WithLp.toLp 2 ![(-1 : ℝ), -1]).ofLp i = (WithLp.toLp 2 ![(-1 : ℝ), 1]).ofLp i
  rw [show (FiniteElement.refSimplex 2).points 2 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from
    FiniteElement.refSimplex_points_succ 2 1]
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> norm_num

private lemma simplexChart_refTrianglePaper_eq :
    FiniteElement.simplexChart refTrianglePaper = refToPaper2D := by
  apply AffineEquiv.ext; intro u
  have h0 : FiniteElement.simplexChart refTrianglePaper 0 = refToPaper2D 0 := by
    rw [← FiniteElement.refSimplex_points_zero 2, FiniteElement.simplexChart_apply_vertex]; rfl
  have hlin : (FiniteElement.simplexChart refTrianglePaper).linear = refToPaper2D.linear := by
    apply LinearEquiv.ext; intro v
    have hbasis : v = v.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        v.ofLp 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    have he : ∀ j : Fin 2,
        (FiniteElement.simplexChart refTrianglePaper).linear (EuclideanSpace.single j (1 : ℝ)) =
        refToPaper2D.linear (EuclideanSpace.single j (1 : ℝ)) := fun j ↦ by
      have h1 := (FiniteElement.simplexChart refTrianglePaper).map_vadd
        (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single j (1 : ℝ))
      have h2 := refToPaper2D.map_vadd
        (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single j (1 : ℝ))
      simp only [vadd_eq_add, add_zero] at h1 h2
      have hpt : FiniteElement.simplexChart refTrianglePaper (EuclideanSpace.single j (1 : ℝ)) =
          refToPaper2D (EuclideanSpace.single j (1 : ℝ)) := by
        have hj := FiniteElement.simplexChart_apply_vertex refTrianglePaper j.succ
        rw [FiniteElement.refSimplex_points_succ] at hj; rw [hj]; rfl
      rw [h1, h2, h0] at hpt; exact add_right_cancel hpt
    rw [hbasis, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he 0, he 1]
  have h1 := (FiniteElement.simplexChart refTrianglePaper).map_vadd
    (0 : EuclideanSpace ℝ (Fin 2)) u
  have h2 := refToPaper2D.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) u
  simp only [vadd_eq_add, add_zero] at h1 h2
  rw [h1, h2, h0, hlin]

/-- Coordinate characterization of `refTrianglePaper.closedInterior`:
`u ∈ refTrianglePaper.closedInterior ↔ -1 ≤ u₀ ∧ -1 ≤ u₁ ∧ u₀ + u₁ ≤ 0`. -/
theorem mem_refTrianglePaper_closedInterior_iff (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ refTrianglePaper.closedInterior ↔
      -1 ≤ u.ofLp 0 ∧ -1 ≤ u.ofLp 1 ∧ u.ofLp 0 + u.ofLp 1 ≤ 0 := by
  have himg : refTrianglePaper.closedInterior =
      refToPaper2D '' (FiniteElement.refSimplex 2).closedInterior := by
    rw [← simplexChart_refTrianglePaper_eq]
    exact (FiniteElement.image_closedInterior_simplexChart refTrianglePaper).symm
  rw [himg]
  have hmem : u ∈ refToPaper2D '' (FiniteElement.refSimplex 2).closedInterior ↔
      refToPaper2D.symm u ∈ (FiniteElement.refSimplex 2).closedInterior :=
    ⟨fun ⟨v, hv, heq⟩ ↦ by subst heq; simpa using hv, fun hv ↦ ⟨refToPaper2D.symm u, hv, by simp⟩⟩
  rw [hmem, FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg,
    FiniteElement.refSimplex_two_eq_refTriangle2D,
    ← FiniteElement.thinTriangle2D_one_eq_refTriangle2D]
  rcases FiniteElement.barycentricCoord_thinTriangle2D zero_lt_one (refToPaper2D.symm u) with
    ⟨hb0, hb1, hb2⟩
  have hc0 : (refToPaper2D.symm u).ofLp 0 = (u.ofLp 0 + 1) / 2 := by
    change ((2 : ℝ)⁻¹ • (u - WithLp.toLp 2 ![(-1 : ℝ), -1])).ofLp 0 = (u.ofLp 0 + 1) / 2
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_zero]; ring
  have hc1 : (refToPaper2D.symm u).ofLp 1 = (u.ofLp 1 + 1) / 2 := by
    change ((2 : ℝ)⁻¹ • (u - WithLp.toLp 2 ![(-1 : ℝ), -1])).ofLp 1 = (u.ofLp 1 + 1) / 2
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [hb0, hc0, hc1, inv_one, one_mul] at h0
    rw [hb1, hc0] at h1
    rw [hb2, hc1, inv_one, one_mul] at h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · change 0 ≤ FiniteElement.barycentricCoord (FiniteElement.thinTriangle2D zero_lt_one) 0 _
      rw [hb0, hc0, hc1, inv_one, one_mul]; linarith
    · change 0 ≤ FiniteElement.barycentricCoord (FiniteElement.thinTriangle2D zero_lt_one) 1 _
      rw [hb1, hc0]; linarith
    · change 0 ≤ FiniteElement.barycentricCoord (FiniteElement.thinTriangle2D zero_lt_one) 2 _
      rw [hb2, hc1, inv_one, one_mul]; linarith

/-- The 2D Duffy mapping from $[-1, 1]^2$ onto the reference triangle $\hat{T}$:
$(a, b) \mapsto \left(\frac{1 + a}{2}(1 - b) - 1,\; b\right)$. -/
noncomputable def duffyMap2D (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((1 + a) / 2) * (1 - b) - 1, b]

theorem duffyMap2D_def (a b : ℝ) :
    duffyMap2D a b = WithLp.toLp 2 ![((1 + a) / 2) * (1 - b) - 1, b] := by
  unfold duffyMap2D; rfl

@[simp]
theorem duffyMap2D_neg_one (a : ℝ) :
    duffyMap2D a (-1) = WithLp.toLp 2 ![a, -1] := by
  rw [duffyMap2D_def]; ext i; fin_cases i
  · simp; ring
  · simp

private lemma continuous_duffyMap2D : Continuous (fun p : ℝ × ℝ ↦ duffyMap2D p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ duffyMap2D p.1 p.2) =
      fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![((1 + p.1) / 2) * (1 - p.2) - 1, p.2] := by
    ext p i; simp [duffyMap2D_def]
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (((continuous_const.add continuous_fst).div_const 2).mul
      (continuous_const.sub continuous_snd)).sub continuous_const
  · exact continuous_snd

/-- 2D Duffy change-of-variables integral formula on `refTrianglePaper`:
for continuous `f`, $\int_{\hat{T}} f(u)\,du = \int_{-1}^1 \frac{1 - b}{2} \int_{-1}^1
f(\mathrm{duffyMap2D}(a, b))\,da\,db$. -/
theorem setIntegral_refTrianglePaper_duffy {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Continuous f) :
    ∫ u in refTrianglePaper.closedInterior, f u =
      ∫ b in Set.Icc (-1 : ℝ) 1,
        ((1 - b) / 2) * ∫ a in Set.Icc (-1 : ℝ) 1, f (duffyMap2D a b) := by
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (ι := Fin 2)).comp
      (MeasureTheory.volume_preserving_finTwoArrow (α := ℝ)).symm
  have he_apply : ∀ p : ℝ × ℝ, e p = WithLp.toLp 2 ![p.1, p.2] := fun p ↦ by
    ext i; fin_cases i <;> rfl
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | -1 ≤ p.1 ∧ -1 ≤ p.2 ∧ p.1 + p.2 ≤ 0}
  have hS_pre : e ⁻¹' refTrianglePaper.closedInterior = S := by
    ext p
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, mem_refTrianglePaper_closedInterior_iff,
      he_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  let g : ℝ × ℝ → ℝ := fun p ↦ f (WithLp.toLp 2 ![p.1, p.2])
  have hg_cont : Continuous g := by
    refine hf.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_))
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hStep1 : ∫ u in refTrianglePaper.closedInterior, f u = ∫ p in S, g p := by
    have hpull :=
      he.setIntegral_preimage_emb e.measurableEmbedding f refTrianglePaper.closedInterior
    rw [hS_pre] at hpull; rw [← hpull]
    exact setIntegral_congr_fun hS_meas fun p _ ↦ by rw [he_apply]
  have hS_comp : IsCompact S := by
    have hsub : S ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      rintro ⟨r, b⟩ ⟨hr, hb, hrb⟩
      exact ⟨⟨hr, by linarith⟩, ⟨hb, by linarith⟩⟩
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hS_closed hsub
  have hint_ind : Integrable (S.indicator g) (volume.prod volume) := by
    rw [integrable_indicator_iff hS_meas]
    exact hg_cont.continuousOn.integrableOn_compact hS_comp
  rw [hStep1, ← integral_indicator hS_meas, Measure.volume_eq_prod, integral_prod_symm _ hint_ind,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  by_cases hb : b ∈ Set.Icc (-1 : ℝ) 1
  · simp only [Set.indicator_of_mem hb]
    have hslice : (fun r : ℝ ↦ S.indicator g (r, b)) =
        (Set.Icc (-1 : ℝ) (-b)).indicator (fun r ↦ g (r, b)) := by
      ext r; by_cases hr : r ∈ Set.Icc (-1 : ℝ) (-b)
      · have hmem : (r, b) ∈ S := ⟨hr.1, hb.1, by linarith [hr.2]⟩
        simp [Set.indicator_of_mem hr, Set.indicator_of_mem hmem]
      · have hnot : (r, b) ∉ S := fun ⟨h1, _, h3⟩ ↦ hr ⟨h1, by linarith⟩
        simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem hnot]
    rw [hslice, integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hb.2] : (-1 : ℝ) ≤ -b),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    by_cases hb1 : b = 1
    · subst hb1; simp
    · have hc_pos : 0 < (1 - b) / 2 := by have := lt_of_le_of_ne hb.2 hb1; linarith
      have hsub := intervalIntegral.integral_comp_mul_add
        (fun r ↦ g (r, b)) (a := (-1 : ℝ)) (b := 1) (c := (1 - b) / 2)
        (d := (-1 - b) / 2) hc_pos.ne'
      rw [show ((1 - b) / 2) * (-1) + (-1 - b) / 2 = -1 by ring,
        show ((1 - b) / 2) * 1 + (-1 - b) / 2 = -b by ring] at hsub
      have hduf : ∀ a : ℝ, f (duffyMap2D a b) = g (((1 - b) / 2) * a + (-1 - b) / 2, b) := by
        intro a; rw [show ((1 - b) / 2) * a + (-1 - b) / 2 = ((1 + a) / 2) * (1 - b) - 1 by ring,
          duffyMap2D_def]
      simp_rw [hduf]
      rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  · simp only [Set.indicator_of_notMem hb]
    have hzero : ∀ r : ℝ, S.indicator g (r, b) = 0 := fun r ↦ by
      have hnot : (r, b) ∉ S := by rintro ⟨h1, h2, h3⟩; exact hb ⟨h2, by linarith⟩
      exact Set.indicator_of_notMem hnot g
    simp_rw [hzero]; exact integral_zero _ _

end ReferenceTriangleAndDuffy

/-! ### 2. 2D Proriol–Koornwinder–Dubiner (PKD) orthonormal polynomial basis -/

section PKDBasis2D

/-- The 2D PKD polynomial $\psi_{ij}(r, s)$ as a bivariate polynomial in `MvPolynomial (Fin 2) ℝ`,
defined by homogenizing `weightedJacobiPoly 0 i` with `(2r + s + 1)/2` and `(1 - s)/2` and
multiplying by `weightedJacobiPoly (2 * i + 1) j` evaluated at `s`. -/
noncomputable def pkdBasis2DPoly (i j : ℕ) : MvPolynomial (Fin 2) ℝ :=
  (∑ m ∈ Finset.range (i + 1),
    MvPolynomial.C ((weightedJacobiPoly 0 i).coeff m) *
      (MvPolynomial.C (1 / 2 : ℝ) *
        (MvPolynomial.C (2 : ℝ) * MvPolynomial.X 0 + MvPolynomial.X 1 + 1)) ^ m *
      (MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X 1)) ^ (i - m)) *
  (∑ n ∈ Finset.range (j + 1),
    MvPolynomial.C ((weightedJacobiPoly (2 * i + 1) j).coeff n) *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ n)

theorem pkdBasis2DPoly_def (i j : ℕ) :
    pkdBasis2DPoly i j =
      (∑ m ∈ Finset.range (i + 1),
        MvPolynomial.C ((weightedJacobiPoly 0 i).coeff m) *
          (MvPolynomial.C (1 / 2 : ℝ) *
            (MvPolynomial.C (2 : ℝ) * MvPolynomial.X 0 + MvPolynomial.X 1 + 1)) ^ m *
          (MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X 1)) ^ (i - m)) *
      (∑ n ∈ Finset.range (j + 1),
        MvPolynomial.C ((weightedJacobiPoly (2 * i + 1) j).coeff n) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ n) := by
  unfold pkdBasis2DPoly; rfl

/-- The 2D PKD basis function $\psi_{ij} : \mathbb{R}^2 \to \mathbb{R}$. -/
noncomputable def pkdBasis2D (i j : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun u ↦ MvPolynomial.eval u.ofLp (pkdBasis2DPoly i j)

theorem pkdBasis2D_def (i j : ℕ) :
    pkdBasis2D i j = fun u ↦ MvPolynomial.eval u.ofLp (pkdBasis2DPoly i j) := by
  unfold pkdBasis2D; rfl

@[simp]
theorem pkdBasis2D_apply (i j : ℕ) (u : EuclideanSpace ℝ (Fin 2)) :
    pkdBasis2D i j u = MvPolynomial.eval u.ofLp (pkdBasis2DPoly i j) := by
  rw [pkdBasis2D_def]

private lemma totalDegree_pkdBasis2DPoly_le (i j : ℕ) :
    (pkdBasis2DPoly i j).totalDegree ≤ i + j := by
  rw [pkdBasis2DPoly_def]
  set A : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (1 / 2 : ℝ) *
      (MvPolynomial.C (2 : ℝ) * MvPolynomial.X 0 + MvPolynomial.X 1 + 1)
  set B : MvPolynomial (Fin 2) ℝ := MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X 1)
  have hA : A.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_add _ _).trans
      (max_le ?_ (by rw [MvPolynomial.totalDegree_X]))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hB : B.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add,
      show (1 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.X 1 =
        1 + MvPolynomial.C (-1 : ℝ) * MvPolynomial.X 1 by simp [sub_eq_add_neg]]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine totalDegree_sum_le _ _ i fun m hm ↦ ?_
    have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have h1 : (MvPolynomial.C ((weightedJacobiPoly 0 i).coeff m) * A ^ m).totalDegree ≤ m := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by have := Nat.mul_le_mul_left m hA; omega)
    have h2 : (B ^ (i - m)).totalDegree ≤ i - m :=
      (MvPolynomial.totalDegree_pow _ _).trans (by have := Nat.mul_le_mul_left (i - m) hB; omega)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  · refine totalDegree_sum_le _ _ j fun n hn ↦ ?_
    have hnj : n ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]; omega

/-- If `i + j ≤ p`, then `pkdBasis2D i j ∈ polySubspace 2 p`. -/
theorem pkdBasis2D_mem_polySubspace {i j p : ℕ} (hij : i + j ≤ p) :
    pkdBasis2D i j ∈ polySubspace 2 (p : ℤ) := by
  rw [polySubspace_ofNat, Module.mem_polyFunSubmodule_euclidean_iff]
  refine ⟨pkdBasis2DPoly i j, ?_, fun x ↦ pkdBasis2D_apply i j x⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (totalDegree_pkdBasis2DPoly_le i j).trans hij

private lemma continuous_pkdBasis2D (i j : ℕ) : Continuous (pkdBasis2D i j) :=
  continuous_of_mem_polySubspace (pkdBasis2D_mem_polySubspace (p := i + j) le_rfl)

/-- Evaluation of `pkdBasis2D i j` along the 2D Duffy map:
$\psi_{ij}(\mathrm{duffyMap2D}(a, b)) =
\tilde{P}_i^{(0,0)}(a) \left(\frac{1 - b}{2}\right)^i \tilde{P}_j^{(2i+1, 0)}(b)$. -/
theorem pkdBasis2D_duffy (i j : ℕ) (a b : ℝ) :
    pkdBasis2D i j (duffyMap2D a b) =
      (weightedJacobiPoly 0 i).eval a * ((1 - b) / 2) ^ i *
        (weightedJacobiPoly (2 * i + 1) j).eval b := by
  rw [pkdBasis2D_apply, pkdBasis2DPoly_def, duffyMap2D_def, map_mul, map_sum, map_sum]
  congr 1
  · have hA : MvPolynomial.eval ![((1 + a) / 2) * (1 - b) - 1, b]
        (MvPolynomial.C (1 / 2 : ℝ) *
          (MvPolynomial.C (2 : ℝ) * MvPolynomial.X 0 + MvPolynomial.X 1 + 1)) =
        a * ((1 - b) / 2) := by simp; ring
    have hB : MvPolynomial.eval ![((1 + a) / 2) * (1 - b) - 1, b]
        (MvPolynomial.C (1 / 2 : ℝ) * (1 - MvPolynomial.X 1)) = (1 - b) / 2 := by simp; ring
    rw [Finset.sum_congr rfl fun m hm ↦ ?_, ← Finset.sum_mul,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_weightedJacobiPoly_le 0 i))]
    have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [map_mul, map_mul, MvPolynomial.eval_C, map_pow, map_pow, hA, hB, mul_pow]
    calc _ = (weightedJacobiPoly 0 i).coeff m * a ^ m *
            (((1 - b) / 2) ^ m * ((1 - b) / 2) ^ (i - m)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hmi]
  · rw [Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (natDegree_weightedJacobiPoly_le (2 * i + 1) j))]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Trace of `pkdBasis2D i j` on the bottom face $s = -1$:
$\psi_{ij}(r, -1) = \tilde{P}_i^{(0,0)}(r) (-1)^j \sqrt{i + j + 1}$. -/
theorem pkdBasis2D_face (i j : ℕ) (r : ℝ) :
    pkdBasis2D i j (WithLp.toLp 2 ![r, -1]) =
      (weightedJacobiPoly 0 i).eval r * (-1 : ℝ) ^ j * Real.sqrt ((i + j + 1 : ℕ) : ℝ) := by
  rw [← duffyMap2D_neg_one r, pkdBasis2D_duffy, eval_neg_one_weightedJacobiPoly,
    show ((1 - (-1 : ℝ)) / 2) ^ i = 1 by norm_num, mul_one,
    show (((2 * j + (2 * i + 1) + 1 : ℕ) : ℝ) / 2) = ((i + j + 1 : ℕ) : ℝ) by push_cast; ring,
    mul_assoc]

/-- $L^2(\hat{T})$-orthonormality of the 2D PKD basis `pkdBasis2D`. -/
theorem integral_pkdBasis2D_mul (i j k l : ℕ) :
    ∫ u in refTrianglePaper.closedInterior, pkdBasis2D i j u * pkdBasis2D k l u =
      if (i, j) = (k, l) then 1 else 0 := by
  have hcont : Continuous (fun u ↦ pkdBasis2D i j u * pkdBasis2D k l u) :=
    (continuous_pkdBasis2D i j).mul (continuous_pkdBasis2D k l)
  rw [setIntegral_refTrianglePaper_duffy hcont]
  have hinner : ∀ b : ℝ, ((1 - b) / 2) * ∫ a in Set.Icc (-1 : ℝ) 1,
        pkdBasis2D i j (duffyMap2D a b) * pkdBasis2D k l (duffyMap2D a b) =
      (if i = k then (1 : ℝ) else 0) * (((1 - b) / 2) ^ (i + k + 1) *
        (weightedJacobiPoly (2 * i + 1) j).eval b *
        (weightedJacobiPoly (2 * k + 1) l).eval b) := fun b ↦ by
    have hfac : ∀ a : ℝ, pkdBasis2D i j (duffyMap2D a b) * pkdBasis2D k l (duffyMap2D a b) =
        (((1 - b) / 2) ^ (i + k) * (weightedJacobiPoly (2 * i + 1) j).eval b *
          (weightedJacobiPoly (2 * k + 1) l).eval b) *
        (((1 - a) / 2) ^ 0 * (weightedJacobiPoly 0 i).eval a *
          (weightedJacobiPoly 0 k).eval a) := fun a ↦ by
      rw [pkdBasis2D_duffy, pkdBasis2D_duffy, pow_zero, one_mul, pow_add]; ring
    simp_rw [hfac, integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_weightedJacobiPoly_mul 0 i k]
    rw [pow_succ']; ring
  simp_rw [hinner]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, one_mul, Prod.mk.injEq, true_and]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show i + i + 1 = 2 * i + 1 by omega]
    exact integral_weightedJacobiPoly_mul (2 * i + 1) j l
  · simp only [hik, ↓reduceIte, zero_mul, Prod.mk.injEq, false_and, integral_zero]

private def pkdIndexSet (p : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (p + 1) ×ˢ Finset.range (p + 1)).filter (fun ij ↦ ij.1 + ij.2 ≤ p)

private lemma mem_pkdIndexSet_iff {p : ℕ} {ij : ℕ × ℕ} :
    ij ∈ pkdIndexSet p ↔ ij.1 + ij.2 ≤ p := by
  simp only [pkdIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

private lemma card_pkdIndexSet (p : ℕ) : (pkdIndexSet p).card = (2 + p).choose p := by
  have hsum : (pkdIndexSet p).card = ∑ i ∈ Finset.range (p + 1), (p + 1 - i) := by
    have hbij : (pkdIndexSet p).card =
        ((Finset.range (p + 1)).sigma (fun i ↦ Finset.range (p + 1 - i))).card := by
      refine Finset.card_bij (fun ij _ ↦ ⟨ij.1, ij.2⟩)
        (fun ij hij ↦ by
          rw [mem_pkdIndexSet_iff] at hij; simp only [Finset.mem_sigma, Finset.mem_range]; omega)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.1 h.2)
        (fun ⟨i, j⟩ hij ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hij
          exact ⟨(i, j), mem_pkdIndexSet_iff.mpr (by omega), rfl⟩)
    rw [hbij, Finset.card_sigma]; simp
  have hnat : ∀ q : ℕ, ∑ i ∈ Finset.range (q + 1), (q + 1 - i) = (2 + q).choose q := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      have hstep : ∑ k ∈ Finset.range (q + 1), (q + 1 + 1 - (k + 1)) =
          ∑ k ∈ Finset.range (q + 1), (q + 1 - k) := Finset.sum_congr rfl fun _ _ ↦ by omega
      rw [Finset.sum_range_succ', hstep, ih,
        show (2 + (q + 1)).choose (q + 1) = (2 + q).choose q + (2 + q).choose (q + 1) by
          rw [show 2 + (q + 1) = (2 + q) + 1 by omega, Nat.choose_succ_succ],
        show (2 + q).choose (q + 1) = q + 2 by
          rw [show 2 + q = (q + 1) + 1 by omega, Nat.choose_succ_self_right]]
      omega
  exact hsum.trans (hnat p)

private lemma integral_sum_pkdBasis2D_mul (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) (kl : ℕ × ℕ) :
    ∫ u in refTrianglePaper.closedInterior,
        (∑ ij ∈ s, c ij * pkdBasis2D ij.1 ij.2 u) * pkdBasis2D kl.1 kl.2 u =
      if kl ∈ s then c kl else 0 := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finset_sum_aux s fun ij _ ↦ by
    exact (continuous_const.mul
      ((continuous_pkdBasis2D ij.1 ij.2).mul
        (continuous_pkdBasis2D kl.1 kl.2))).continuousOn.integrableOn_compact
      (FiniteElement.isCompact_closedInterior refTrianglePaper)]
  simp_rw [integral_const_mul, integral_pkdBasis2D_mul]
  have hite : ∀ ij ∈ s, c ij * (if (ij.1, ij.2) = (kl.1, kl.2) then (1 : ℝ) else 0) =
      if ij = kl then c kl else 0 := fun ij _ ↦ by
    by_cases h : ij = kl
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' s kl]

private lemma pkdBasis2D_expansion {p : ℕ} {ξ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hξ : ξ ∈ polySubspace 2 (p : ℤ)) :
    ξ = ∑ ij ∈ pkdIndexSet p,
      (∫ u in refTrianglePaper.closedInterior, ξ u * pkdBasis2D ij.1 ij.2 u) •
        pkdBasis2D ij.1 ij.2 := by
  let b : pkdIndexSet p → polySubspace 2 (p : ℤ) :=
    fun ij ↦ ⟨pkdBasis2D ij.1.1 ij.1.2,
      pkdBasis2D_mem_polySubspace (mem_pkdIndexSet_iff.mp ij.2)⟩
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]; intro c hc kl
    let c' : ℕ × ℕ → ℝ := fun ij ↦ if h : ij ∈ pkdIndexSet p then c ⟨ij, h⟩ else 0
    have hfun : ∀ u, (∑ ij ∈ pkdIndexSet p, c' ij * pkdBasis2D ij.1 ij.2 u) = 0 := fun u ↦ by
      have hu := congrFun (congrArg Subtype.val hc) u
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b] at hu
      rw [← hu, ← Finset.sum_coe_sort (pkdIndexSet p)]
      refine Finset.sum_congr rfl fun ij _ ↦ by simp [c', ij.2]
    have h0 := integral_sum_pkdBasis2D_mul (pkdIndexSet p) c' kl.1
    simp_rw [hfun, zero_mul, integral_zero] at h0
    simpa [c', kl.2] using h0.symm
  have hcard : Fintype.card (pkdIndexSet p) = Module.finrank ℝ (polySubspace 2 (p : ℤ)) := by
    rw [Fintype.card_coe, card_pkdIndexSet, polySubspace_ofNat,
      Module.finrank_polyFunSubmodule, finrank_euclideanSpace_fin]
  have : Nonempty (pkdIndexSet p) := ⟨⟨(0, 0), mem_pkdIndexSet_iff.mpr (by omega)⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hval : ξ = ∑ ij : pkdIndexSet p, B.repr ⟨ξ, hξ⟩ ij • pkdBasis2D ij.1.1 ij.1.2 := by
    simpa [B, b] using congrArg Subtype.val (B.sum_repr ⟨ξ, hξ⟩).symm
  let c' : ℕ × ℕ → ℝ := fun ij ↦ if h : ij ∈ pkdIndexSet p then B.repr ⟨ξ, hξ⟩ ⟨ij, h⟩ else 0
  have hval' : ∀ u, ξ u = ∑ ij ∈ pkdIndexSet p, c' ij * pkdBasis2D ij.1 ij.2 u := fun u ↦ by
    have hu := congrFun hval u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hu
    rw [hu, ← Finset.sum_coe_sort (pkdIndexSet p)]
    refine Finset.sum_congr rfl fun ij _ ↦ by simp [c', ij.2]
  have hcoeff : ∀ kl : pkdIndexSet p,
      B.repr ⟨ξ, hξ⟩ kl =
        ∫ u in refTrianglePaper.closedInterior, ξ u * pkdBasis2D kl.1.1 kl.1.2 u := fun kl ↦ by
    simp_rw [hval']
    rw [integral_sum_pkdBasis2D_mul (pkdIndexSet p) c' kl.1]
    simp [c', kl.2]
  conv_lhs => rw [hval]
  simp_rw [hcoeff]
  exact Finset.sum_coe_sort (pkdIndexSet p) fun ij ↦
    (∫ u in refTrianglePaper.closedInterior, ξ u * pkdBasis2D ij.1 ij.2 u) •
      pkdBasis2D ij.1 ij.2

private lemma sub_l2ProjSimplex_refTrianglePaper_eq {p : ℕ} {n : ℤ} (hn : -1 ≤ n)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ : ξ ∈ polySubspace 2 (p : ℤ)) :
    ξ - l2ProjSimplex refTrianglePaper n ξ =
      ∑ ij ∈ (pkdIndexSet p).filter (fun ij ↦ (n + 1).toNat ≤ ij.1 + ij.2),
        (∫ u in refTrianglePaper.closedInterior, ξ u * pkdBasis2D ij.1 ij.2 u) •
          pkdBasis2D ij.1 ij.2 := by
  let c : ℕ × ℕ → ℝ := fun ij ↦
    ∫ u in refTrianglePaper.closedInterior, ξ u * pkdBasis2D ij.1 ij.2 u
  let S : Finset (ℕ × ℕ) := (pkdIndexSet p).filter (fun ij ↦ (n + 1).toNat ≤ ij.1 + ij.2)
  let π : EuclideanSpace ℝ (Fin 2) → ℝ :=
    ∑ ij ∈ (pkdIndexSet p).filter (fun ij ↦ ¬ ((n + 1).toNat ≤ ij.1 + ij.2)),
      c ij • pkdBasis2D ij.1 ij.2
  have hsplit : ξ = π + ∑ ij ∈ S, c ij • pkdBasis2D ij.1 ij.2 := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]; exact pkdBasis2D_expansion hξ
  have hdiff : ξ - π = ∑ ij ∈ S, c ij • pkdBasis2D ij.1 ij.2 :=
    (eq_sub_of_add_eq' hsplit.symm).symm
  have hπ_mem : π ∈ polySubspace 2 n := by
    by_cases hn0 : 0 ≤ n
    · rw [← Int.toNat_of_nonneg hn0]
      refine Submodule.sum_mem _ fun ij hij ↦
        Submodule.smul_mem _ _ (pkdBasis2D_mem_polySubspace ?_)
      rw [Finset.mem_filter] at hij; omega
    · have hneg : n = -1 := by omega
      subst hneg
      have hempty : (pkdIndexSet p).filter
          (fun ij ↦ ¬ (((-1 : ℤ) + 1).toNat ≤ ij.1 + ij.2)) = ∅ := by ext; simp
      change ∑ ij ∈ _, _ ∈ polySubspace 2 (-1)
      rw [hempty, Finset.sum_empty]; exact Submodule.zero_mem _
  have hπ_eq : π = l2ProjSimplex refTrianglePaper n ξ := by
    refine eq_l2ProjSimplex_of_ortho refTrianglePaper n
      (continuous_of_mem_polySubspace hξ).continuousOn hπ_mem fun q hq ↦ ?_
    by_cases hn0 : 0 ≤ n
    · rw [← Int.toNat_of_nonneg hn0] at hq
      have hq_exp := pkdBasis2D_expansion hq
      let d : ℕ × ℕ → ℝ := fun kl ↦
        ∫ v in refTrianglePaper.closedInterior, q v * pkdBasis2D kl.1 kl.2 v
      have hval : ∀ u, (ξ u - π u) * q u =
          ∑ kl ∈ pkdIndexSet n.toNat, d kl *
            ((∑ ij ∈ S, c ij * pkdBasis2D ij.1 ij.2 u) * pkdBasis2D kl.1 kl.2 u) := fun u ↦ by
        have h1 : ξ u - π u = (ξ - π) u := rfl
        rw [h1, hdiff]; conv_lhs => rw [hq_exp]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun kl _ ↦ by ring
      simp_rw [hval]
      rw [integral_finset_sum_aux _ fun kl _ ↦ ?_]
      · refine Finset.sum_eq_zero fun kl hkl ↦ ?_
        rw [integral_const_mul, integral_sum_pkdBasis2D_mul S c kl]
        have hnot : kl ∉ S := by
          simp only [S, Finset.mem_filter]; rw [mem_pkdIndexSet_iff] at hkl; omega
        simp [hnot]
      · refine ContinuousOn.integrableOn_compact
          (FiniteElement.isCompact_closedInterior refTrianglePaper) ?_
        have hcont_S : Continuous (fun u ↦ ∑ ij ∈ S, c ij * pkdBasis2D ij.1 ij.2 u) := by
          have : (fun u ↦ ∑ ij ∈ S, c ij * pkdBasis2D ij.1 ij.2 u) = (ξ - π) := by
            ext u; rw [hdiff]; simp [Finset.sum_apply]
          rw [this]
          exact (continuous_of_mem_polySubspace hξ).sub (continuous_of_mem_polySubspace hπ_mem)
        exact (continuous_const.mul (hcont_S.mul (continuous_pkdBasis2D kl.1 kl.2))).continuousOn
    · rw [polySubspace_of_neg 2 (by omega), Submodule.mem_bot] at hq; subst hq; simp
  rw [← hπ_eq]; exact hdiff

private lemma parseval_pkdBasis2D (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    ∫ u in refTrianglePaper.closedInterior,
        (∑ ij ∈ s, c ij * pkdBasis2D ij.1 ij.2 u) ^ 2 =
      ∑ ij ∈ s, (c ij) ^ 2 := by
  have hcont_s : Continuous (fun u ↦ ∑ ij ∈ s, c ij * pkdBasis2D ij.1 ij.2 u) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_pkdBasis2D a.1 a.2)).add ih
  have hexp : ∀ u, (∑ ij ∈ s, c ij * pkdBasis2D ij.1 ij.2 u) ^ 2 =
      ∑ kl ∈ s, c kl * ((∑ ij ∈ s, c ij * pkdBasis2D ij.1 ij.2 u) * pkdBasis2D kl.1 kl.2 u) := by
    intro u; rw [sq, Finset.mul_sum]; refine Finset.sum_congr rfl fun kl _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum_aux s fun kl _ ↦ by
    exact (continuous_const.mul
      (hcont_s.mul (continuous_pkdBasis2D kl.1 kl.2))).continuousOn.integrableOn_compact
      (FiniteElement.isCompact_closedInterior refTrianglePaper)]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [integral_const_mul, integral_sum_pkdBasis2D_mul s c kl,
    ite_eq_left_iff.mpr fun h ↦ (h hkl).elim, sq]

end PKDBasis2D

/-! ### 3. Face mass matrix $L$, rank-one blocks $Z^{(i)}$, and reference triangle bound -/

section FaceMassMatrix

/-- Entry $L_{(ij)(kl)} = \int_{-1}^1 \psi_{ij}(r, -1) \psi_{kl}(r, -1)\,dr$ of the 2D face mass
matrix on the face $s = -1$ of $\hat{T}$. -/
noncomputable def triangleFaceMatrix (i j k l : ℕ) : ℝ :=
  ∫ r in Set.Icc (-1 : ℝ) 1,
    pkdBasis2D i j (WithLp.toLp 2 ![r, -1]) * pkdBasis2D k l (WithLp.toLp 2 ![r, -1])

theorem triangleFaceMatrix_def (i j k l : ℕ) :
    triangleFaceMatrix i j k l =
      ∫ r in Set.Icc (-1 : ℝ) 1,
        pkdBasis2D i j (WithLp.toLp 2 ![r, -1]) * pkdBasis2D k l (WithLp.toLp 2 ![r, -1]) := by
  unfold triangleFaceMatrix; rfl

/-- Exact closed form of the face mass matrix entry $L_{(ij)(kl)}$:
$L_{(ij)(kl)} = \delta_{ik} (-1)^{j+l} \sqrt{i + j + 1} \sqrt{k + l + 1}$. -/
theorem triangleFaceMatrix_eq (i j k l : ℕ) :
    triangleFaceMatrix i j k l =
      (if i = k then (1 : ℝ) else 0) * (-1 : ℝ) ^ (j + l) *
        Real.sqrt ((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((k + l + 1 : ℕ) : ℝ) := by
  rw [triangleFaceMatrix_def]
  have hrew : ∀ r : ℝ,
      pkdBasis2D i j (WithLp.toLp 2 ![r, -1]) * pkdBasis2D k l (WithLp.toLp 2 ![r, -1]) =
        ((-1 : ℝ) ^ (j + l) * Real.sqrt ((i + j + 1 : ℕ) : ℝ) *
          Real.sqrt ((k + l + 1 : ℕ) : ℝ)) *
        (((1 - r) / 2) ^ 0 *
          (weightedJacobiPoly 0 i).eval r * (weightedJacobiPoly 0 k).eval r) := fun r ↦ by
    rw [pkdBasis2D_face, pkdBasis2D_face, pow_zero, one_mul, pow_add]; ring
  simp_rw [hrew, integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_weightedJacobiPoly_mul 0 i k]
  ring

/-- The rank-one block vector $\mathbf{v}^{(i)}_j = (-1)^j \sqrt{i + j + 1}$. -/
noncomputable def triangleBlockVec (i j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * Real.sqrt ((i + j + 1 : ℕ) : ℝ)

theorem triangleBlockVec_def (i j : ℕ) :
    triangleBlockVec i j = (-1 : ℝ) ^ j * Real.sqrt ((i + j + 1 : ℕ) : ℝ) := by
  unfold triangleBlockVec; rfl

/-- Entry $(j, l)$ of the $i$-th rank-one diagonal block
$Z^{(i)} = \mathbf{v}^{(i)} (\mathbf{v}^{(i)})^\top$. -/
noncomputable def triangleBlockMatrix (i j l : ℕ) : ℝ :=
  triangleBlockVec i j * triangleBlockVec i l

theorem triangleBlockMatrix_def (i j l : ℕ) :
    triangleBlockMatrix i j l = triangleBlockVec i j * triangleBlockVec i l := by
  unfold triangleBlockMatrix; rfl

/-- Block-diagonal decomposition of `triangleFaceMatrix`:
$L_{(ij)(kl)} = \delta_{ik} Z^{(i)}_{jl}$. -/
theorem triangleFaceMatrix_eq_block (i j k l : ℕ) :
    triangleFaceMatrix i j k l = if i = k then triangleBlockMatrix i j l else 0 := by
  rw [triangleFaceMatrix_eq, triangleBlockMatrix_def, triangleBlockVec_def, triangleBlockVec_def]
  split_ifs with hik
  · subst hik; rw [one_mul, pow_add]; ring
  · ring

private lemma triangleBlockVec_sq (i j : ℕ) :
    (triangleBlockVec i j) ^ 2 = ((i + j : ℕ) : ℝ) + 1 := by
  rw [triangleBlockVec_def, mul_pow, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow,
    one_mul, Real.sq_sqrt (by positivity)]
  push_cast; ring

private lemma sum_Icc_succ_eq (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p) :
    ∑ k ∈ Finset.Icc (n + 1).toNat p, ((k : ℝ) + 1) =
      ((p : ℝ) - n) * ((p : ℝ) + n + 3) / 2 := by
  have hhalf : ∑ k ∈ Finset.Icc (n + 1).toNat p, ((k : ℝ) + 1) =
      (∑ k ∈ Finset.Icc (n + 1).toNat p, (2 * (k : ℝ) + (2 : ℕ))) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hhalf, sum_linear_weights 2 p hn hnp]; push_cast; ring

/-- Exact eigenvalue of the $i$-th rank-one block $Z^{(i)}$ when $i \le n + 1$:
$\sum_{j = n+1-i}^{p-i} (\mathbf{v}^{(i)}_j)^2 = \frac{(p - n)(p + n + 3)}{2}$. -/
theorem triangleBlockEigenvalue_eq (p i : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    (hi : i ≤ (n + 1).toNat) :
    ∑ j ∈ (Finset.range (p + 1)).filter (fun j ↦ (n + 1).toNat ≤ i + j ∧ i + j ≤ p),
        (triangleBlockVec i j) ^ 2 =
      ((p : ℝ) - n) * ((p : ℝ) + n + 3) / 2 := by
  simp_rw [triangleBlockVec_sq]
  rw [← sum_Icc_succ_eq p hn hnp]
  refine Finset.sum_bij (fun j _ ↦ i + j)
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr hj.2)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact ⟨k - i, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩)
    (fun _ _ ↦ rfl)

/-- Spectral radius bound for every diagonal block $Z^{(i)}$ ($i = 0, \dots, p$):
$\sum_{\substack{0 \le j \le p \\ n + 1 \le i + j \le p}} (\mathbf{v}^{(i)}_j)^2
\le \frac{(p - n)(p + n + 3)}{2}$. -/
theorem triangleBlockEigenvalue_le (p i : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p) :
    ∑ j ∈ (Finset.range (p + 1)).filter (fun j ↦ (n + 1).toNat ≤ i + j ∧ i + j ≤ p),
        (triangleBlockVec i j) ^ 2 ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 3) / 2 := by
  simp_rw [triangleBlockVec_sq]
  rw [← sum_Icc_succ_eq p hn hnp]
  let s := (Finset.range (p + 1)).filter (fun j ↦ (n + 1).toNat ≤ i + j ∧ i + j ≤ p)
  have himg : s.image (fun j ↦ i + j) ⊆ Finset.Icc (n + 1).toNat p := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    simp only [s, Finset.mem_filter, Finset.mem_range] at hj; exact Finset.mem_Icc.mpr hj.2
  have hsum_img : ∑ j ∈ s, (((i + j : ℕ) : ℝ) + 1) =
      ∑ k ∈ s.image (fun j ↦ i + j), ((k : ℝ) + 1) :=
    (Finset.sum_image (f := fun k : ℕ ↦ ((k : ℝ) + 1)) (g := fun j : ℕ ↦ i + j)
      (fun _ _ _ _ h ↦ Nat.add_left_cancel h)).symm
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity

/-- Inverse trace inequality on the reference triangle `refTrianglePaper` along the face $s = -1$:
$\int_{-1}^1 \theta(r, -1)^2\,dr \le \frac{(p - n)(p + n + 3)}{2} \int_{\hat{T}} \theta(u)^2\,du$,
where $\theta = \xi - \Pi_{\hat{T}}^n \xi$. -/
theorem triangle_inverse_trace_ref (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ : ξ ∈ polySubspace 2 (p : ℤ)) :
    ∫ r in Set.Icc (-1 : ℝ) 1,
        (ξ (WithLp.toLp 2 ![r, -1]) -
          l2ProjSimplex refTrianglePaper n ξ (WithLp.toLp 2 ![r, -1])) ^ 2 ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 3) / 2 *
        ∫ u in refTrianglePaper.closedInterior,
          (ξ u - l2ProjSimplex refTrianglePaper n ξ u) ^ 2 := by
  let S : Finset (ℕ × ℕ) := (pkdIndexSet p).filter (fun ij ↦ (n + 1).toNat ≤ ij.1 + ij.2)
  let c : ℕ × ℕ → ℝ := fun ij ↦
    ∫ u in refTrianglePaper.closedInterior, ξ u * pkdBasis2D ij.1 ij.2 u
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := ξ - l2ProjSimplex refTrianglePaper n ξ
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ WithLp.toLp 2 ![r, (-1 : ℝ)]
  have hθ_apply : ∀ u, θ u = ∑ ij ∈ S, c ij * pkdBasis2D ij.1 ij.2 u := fun u ↦ by
    simpa [θ, S, c, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (sub_l2ProjSimplex_refTrianglePaper_eq hn hξ) u
  have hvol : ∫ u in refTrianglePaper.closedInterior, (θ u) ^ 2 = ∑ ij ∈ S, (c ij) ^ 2 := by
    simp_rw [hθ_apply]; exact parseval_pkdBasis2D S c
  have hcont_line : Continuous γ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have hface_quad : ∫ r in Set.Icc (-1 : ℝ) 1, (θ (γ r)) ^ 2 =
      ∑ ij ∈ S, ∑ kl ∈ S, c ij * triangleFaceMatrix ij.1 ij.2 kl.1 kl.2 * c kl := by
    have hcont_θ : Continuous (fun r : ℝ ↦ θ (γ r)) :=
      ((continuous_of_mem_polySubspace hξ).sub
        (continuous_of_mem_polySubspace (l2ProjSimplex_mem refTrianglePaper n ξ))).comp hcont_line
    have hexp1 : ∀ r, (θ (γ r)) ^ 2 = ∑ ij ∈ S, (c ij * pkdBasis2D ij.1 ij.2 (γ r)) * θ (γ r) :=
      fun r ↦ by rw [sq, ← Finset.sum_mul, ← hθ_apply]
    simp_rw [hexp1]
    rw [integral_finset_sum_aux S fun ij _ ↦ by
      exact ((continuous_const.mul ((continuous_pkdBasis2D ij.1 ij.2).comp hcont_line)).mul
        hcont_θ).continuousOn.integrableOn_compact isCompact_Icc]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    have hexp2 : ∀ r, (c ij * pkdBasis2D ij.1 ij.2 (γ r)) * θ (γ r) =
        ∑ kl ∈ S, (c ij * c kl) * (pkdBasis2D ij.1 ij.2 (γ r) * pkdBasis2D kl.1 kl.2 (γ r)) :=
      fun r ↦ by rw [hθ_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp2]
    rw [integral_finset_sum_aux S fun kl _ ↦ by
      exact (continuous_const.mul (((continuous_pkdBasis2D ij.1 ij.2).comp hcont_line).mul
        ((continuous_pkdBasis2D kl.1 kl.2).comp hcont_line))).continuousOn.integrableOn_compact
        isCompact_Icc]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    rw [integral_const_mul, ← triangleFaceMatrix_def]; ring
  let J : ℕ → Finset ℕ := fun i ↦
    (Finset.range (p + 1)).filter (fun j ↦ (n + 1).toNat ≤ i + j ∧ i + j ≤ p)
  have hsum_S : ∀ F : ℕ × ℕ → ℝ,
      ∑ ij ∈ S, F ij = ∑ i ∈ Finset.range (p + 1), ∑ j ∈ J i, F (i, j) := fun F ↦ by
    rw [← Finset.sum_sigma (Finset.range (p + 1)) J (fun x ↦ F (x.1, x.2))]
    refine Finset.sum_bij (fun ij _ ↦ ⟨ij.1, ij.2⟩)
      (fun ij hij ↦ by
        simp only [S, Finset.mem_filter, mem_pkdIndexSet_iff] at hij
        simp only [Finset.mem_sigma, Finset.mem_range, J, Finset.mem_filter]; omega)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.1 h.2)
      (fun ⟨i, j⟩ hij ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range, J, Finset.mem_filter] at hij
        exact ⟨(i, j), by simp only [S, Finset.mem_filter, mem_pkdIndexSet_iff]; omega, rfl⟩)
      (fun _ _ ↦ rfl)
  change ∫ r in Set.Icc (-1 : ℝ) 1, (θ (γ r)) ^ 2 ≤
    _ * ∫ u in refTrianglePaper.closedInterior, (θ u) ^ 2
  rw [hface_quad, hvol, hsum_S, hsum_S]
  have hblock : ∀ i ∈ Finset.range (p + 1),
      ∑ j ∈ J i, ∑ kl ∈ S, c (i, j) * triangleFaceMatrix i j kl.1 kl.2 * c kl =
        ∑ j ∈ J i, ∑ l ∈ J i,
          c (i, j) * (triangleBlockVec i j * triangleBlockVec i l) * c (i, l) := fun i hi ↦ by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsum_S]
    have hcol : ∑ k ∈ Finset.range (p + 1),
        ∑ l ∈ J k, c (i, j) * triangleFaceMatrix i j k l * c (k, l) =
        ∑ k ∈ Finset.range (p + 1), if k = i then
          ∑ l ∈ J i, c (i, j) * (triangleBlockVec i j * triangleBlockVec i l) * c (i, l)
        else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [triangleFaceMatrix_eq_block, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            triangleBlockMatrix_def]
      · simp only [hki, ↓reduceIte]
        exact Finset.sum_eq_zero fun l _ ↦ by
          rw [triangleFaceMatrix_eq_block, ite_eq_right_iff.mpr fun h ↦ (hki h.symm).elim,
            mul_zero, zero_mul]
    rw [hcol, Finset.sum_ite_eq' (Finset.range (p + 1)) i]; simp [hi]
  rw [Finset.sum_congr rfl hblock, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ∑ j ∈ J i, ∑ l ∈ J i,
          c (i, j) * (triangleBlockVec i j * triangleBlockVec i l) * c (i, l)
      ≤ (∑ j ∈ J i, (triangleBlockVec i j) ^ 2) * (∑ j ∈ J i, (c (i, j)) ^ 2) :=
        rankOne_quadForm_le (J i) (triangleBlockVec i) (fun j ↦ c (i, j))
    _ ≤ (((p : ℝ) - n) * ((p : ℝ) + n + 3) / 2) * (∑ j ∈ J i, (c (i, j)) ^ 2) :=
        mul_le_mul_of_nonneg_right (triangleBlockEigenvalue_le p i hn hnp)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end FaceMassMatrix

/-! ### 4. Face Hausdorff integral bridge and Theorem 4.1 (arbitrary planar triangle) -/

section ScalingAndMainTheorem

private lemma barycentricCoord_refTrianglePaper_two (x : EuclideanSpace ℝ (Fin 2)) :
    FiniteElement.barycentricCoord refTrianglePaper 2 x = (x.ofLp 1 + 1) / 2 := by
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    { toFun := fun u ↦ (u.ofLp 1 + 1) / 2
      linear :=
        { toFun := fun v ↦ v.ofLp 1 / 2
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring }
      map_vadd' := fun _ _ ↦ by simp [vadd_eq_add]; ring }
  have hsum :
      ∑ j : Fin 3, (FiniteElement.simplexAffineBasis refTrianglePaper).coord j x = 1 := by simp
  have hmap := Finset.map_affineCombination (s := Finset.univ)
    (p := (FiniteElement.simplexAffineBasis refTrianglePaper : Fin 3 → EuclideanSpace ℝ (Fin 2)))
    (w := fun j ↦ (FiniteElement.simplexAffineBasis refTrianglePaper).coord j x) hsum f
  rw [(FiniteElement.simplexAffineBasis refTrianglePaper).affineCombination_coord_eq_self x,
    Finset.affineCombination_eq_linear_combination _ _ _ hsum, Fin.sum_univ_three] at hmap
  have hf0 : f (refTrianglePaper.points 0) = 0 := by
    rw [refTrianglePaper_points_zero]; change ((-1 : ℝ) + 1) / 2 = 0; ring
  have hf1 : f (refTrianglePaper.points 1) = 0 := by
    rw [refTrianglePaper_points_one]; change ((-1 : ℝ) + 1) / 2 = 0; ring
  have hf2 : f (refTrianglePaper.points 2) = 1 := by
    rw [refTrianglePaper_points_two]; change ((1 : ℝ) + 1) / 2 = 1; ring
  have hpts : ∀ j : Fin 3,
      (FiniteElement.simplexAffineBasis refTrianglePaper) j = refTrianglePaper.points j :=
    fun _ ↦ rfl
  simp only [Function.comp_apply, hpts, hf0, hf1, hf2, smul_eq_mul, mul_zero, zero_add,
    mul_one] at hmap
  rw [FiniteElement.barycentricCoord_def]; exact hmap.symm

private lemma simplexAltitude_refTrianglePaper_two :
    FiniteElement.simplexAltitude refTrianglePaper 2 = 2 := by
  rw [FiniteElement.simplexAltitude_def]
  have hgrad : FiniteElement.affineGrad (FiniteElement.barycentricCoord refTrianglePaper 2) =
      EuclideanSpace.single (1 : Fin 2) (1 / 2 : ℝ) := by
    apply ext_inner_right ℝ; intro v
    have hsub := FiniteElement.inner_affineGrad_sub
      (FiniteElement.barycentricCoord refTrianglePaper 2) 0 v
    rw [sub_zero, barycentricCoord_refTrianglePaper_two v,
      barycentricCoord_refTrianglePaper_two 0] at hsub
    simp only [WithLp.ofLp_zero, Pi.zero_apply, zero_add] at hsub
    rw [hsub, EuclideanSpace.inner_single_left]; simp; ring
  rw [hgrad, PiLp.norm_single]; norm_num

/-- On `refTrianglePaper`, the 1D Hausdorff integral of `q^2` over the bottom face
`simplexFace _ 2` equals the 1D Lebesgue integral $\int_{-1}^1 q(r, -1)^2\,dr$. -/
theorem setIntegral_simplexFace_refTrianglePaper_sq
    {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : ContDiff ℝ 1 q) :
    ∫ x in FiniteElement.simplexFace refTrianglePaper 2, (q x) ^ 2 ∂μHE[1] =
      ∫ r in Set.Icc (-1 : ℝ) 1, (q (WithLp.toLp 2 ![r, -1])) ^ 2 := by
  have hrad := FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq refTrianglePaper 2 hq
  rw [simplexAltitude_refTrianglePaper_two] at hrad
  have hcont_div : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (2 : ℝ) * (q x) ^ 2 + 2 * q x * fderiv ℝ q x (x - refTrianglePaper.points 2)) :=
    (continuous_const.mul (hq.continuous.pow 2)).add
      ((continuous_const.mul hq.continuous).mul
        ((hq.continuous_fderiv one_ne_zero).clm_apply (continuous_id.sub continuous_const)))
  rw [Nat.cast_ofNat, setIntegral_refTrianglePaper_duffy hcont_div] at hrad
  let H : ℝ × ℝ → ℝ := fun p ↦ ((1 - p.2) / 2) *
    ((2 : ℝ) * (q (duffyMap2D p.1 p.2)) ^ 2 +
      2 * q (duffyMap2D p.1 p.2) *
        fderiv ℝ q (duffyMap2D p.1 p.2) (duffyMap2D p.1 p.2 - refTrianglePaper.points 2))
  have hH_cont : Continuous H :=
    ((continuous_const.sub continuous_snd).div_const 2).mul (hcont_div.comp continuous_duffyMap2D)
  have hswap : ∫ b in Set.Icc (-1 : ℝ) 1, ((1 - b) / 2) * ∫ a in Set.Icc (-1 : ℝ) 1,
        ((2 : ℝ) * (q (duffyMap2D a b)) ^ 2 + 2 * q (duffyMap2D a b) *
          fderiv ℝ q (duffyMap2D a b) (duffyMap2D a b - refTrianglePaper.points 2)) =
      ∫ a in Set.Icc (-1 : ℝ) 1, ∫ b in Set.Icc (-1 : ℝ) 1, H (a, b) := by
    simp_rw [← integral_const_mul]
    have hint : IntegrableOn H (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) (volume.prod volume) :=
      hH_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hint_sw : IntegrableOn (fun p : ℝ × ℝ ↦ H p.swap)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) (volume.prod volume) :=
      (hH_cont.comp continuous_swap).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    exact (MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ ↦ H p.swap) hint_sw).symm.trans
      ((MeasureTheory.setIntegral_prod_swap (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) H
        (μ := volume) (ν := volume)).trans (MeasureTheory.setIntegral_prod H hint))
  have hftc : ∀ a : ℝ, ∫ b in Set.Icc (-1 : ℝ) 1, H (a, b) =
      2 * (q (WithLp.toLp 2 ![a, -1])) ^ 2 := fun a ↦ by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun b ↦ duffyMap2D a b
    let F : ℝ → ℝ := fun b ↦ -2 * (((1 - b) / 2) ^ 2 * (q (γ b)) ^ 2)
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 + a) / 2, 1]
    have hγ_deriv : ∀ b : ℝ, HasDerivAt γ v b := fun b ↦ by
      let u0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 + a) / 2 - 1, 0]
      have hγ_eq : γ = fun t ↦ t • v + u0 := by
        ext t i; fin_cases i
        · simp [γ, duffyMap2D_def, v, u0]; ring
        · simp [γ, duffyMap2D_def, v, u0]
      rw [hγ_eq]
      have hd : HasDerivAt (fun t : ℝ ↦ t • v + u0) ((1 : ℝ) • v) b :=
        ((hasDerivAt_id b).smul_const v).add_const u0
      rwa [one_smul] at hd
    have hF_deriv : ∀ b ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (H (a, b)) b := fun b _ ↦ by
      have hqγ : HasDerivAt (fun t ↦ q (γ t)) (fderiv ℝ q (γ b) v) b :=
        ((hq.differentiable one_ne_zero (γ b)).hasFDerivAt).comp_hasDerivAt b (hγ_deriv b)
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (0 - 1) b :=
        (hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_id b)
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) (-(1 / 2 : ℝ)) b := by
        convert h1.div_const 2 using 1; ring
      convert ((hlin.pow 2).mul (hqγ.pow 2)).const_mul (-2 : ℝ) using 1
      have hvec : ((1 - b) / 2) • v =
          (-(1 / 2 : ℝ)) • (duffyMap2D a b - refTrianglePaper.points 2) := by
        rw [duffyMap2D_def, refTrianglePaper_points_two]
        ext i; fin_cases i <;> simp [v] <;> ring
      have hfd_eq : ((1 - b) / 2) * fderiv ℝ q (duffyMap2D a b) v =
          -(1 / 2 : ℝ) *
            fderiv ℝ q (duffyMap2D a b) (duffyMap2D a b - refTrianglePaper.points 2) := by
        change ((1 - b) / 2) • fderiv ℝ q (duffyMap2D a b) v =
          (-(1 / 2 : ℝ)) •
            fderiv ℝ q (duffyMap2D a b) (duffyMap2D a b - refTrianglePaper.points 2)
        rw [← map_smul, ← map_smul, hvec]
      dsimp only [H, γ]
      simp only [Pi.pow_apply, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      linear_combination 4 * ((1 - b) / 2) * q (duffyMap2D a b) * hfd_eq
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((hH_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-1) 1)]
    simp only [F, γ, duffyMap2D_neg_one]; ring
  rw [hswap] at hrad; simp_rw [hftc, integral_const_mul] at hrad; linarith

/-- **Inverse trace inequality for the planar triangle (Section 3, $d = 2$ case of Theorem 1.1)**:
For any planar triangle $T$, face $F \subset \partial T$ opposite vertex $\ell$, integer
$-1 \le n \le p$, and polynomial $\xi \in \mathbb{P}_p(T)$ with $\theta = \xi - \Pi_T^n \xi$,
$$
\|\theta\|_{L^2(F)}^2 \le \frac{(p - n)(p + n + 3)}{2} \frac{|F|}{|T|} \|\theta\|_{L^2(T)}^2.
$$ -/
theorem triangle_inverse_trace_inequality
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (ℓ : Fin 3)
    (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    {ξ : EuclideanSpace ℝ (Fin 2) → ℝ} (hξ : ξ ∈ polySubspace 2 p) :
    ∫ x in FiniteElement.simplexFace T ℓ, (ξ x - l2ProjSimplex T n ξ x) ^ 2 ∂μHE[1] ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 3) / 2 *
        ((T.faceOpposite ℓ).volume / T.volume) *
        ∫ x in T.closedInterior, (ξ x - l2ProjSimplex T n ξ x) ^ 2 := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap ℓ 2
  let T' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := T.reindex e
  have hface_eq : FiniteElement.simplexFace T' 2 = FiniteElement.simplexFace T ℓ := by
    rw [simplexFace_reindex]; simp [e]
  have halt_eq : FiniteElement.simplexAltitude T' 2 = FiniteElement.simplexAltitude T ℓ := by
    rw [simplexAltitude_reindex]; simp [e]
  rw [← hface_eq, ← T.closedInterior_reindex e,
    ← l2ProjSimplex_reindex T e n (continuous_of_mem_polySubspace hξ).continuousOn]
  let φ := FiniteElement.simplexChart refTrianglePaper
  let ψ := FiniteElement.simplexChart T'
  let A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := φ.symm.trans ψ
  have hA_comp : ∀ u, A (φ u) = ψ u := fun u ↦ by simp [A]
  let ξ_hat : EuclideanSpace ℝ (Fin 2) → ℝ := ξ ∘ A
  have hξ_hat_mem : ξ_hat ∈ polySubspace 2 (p : ℤ) := by
    rw [polySubspace_ofNat] at hξ ⊢
    rw [← FiniteElement.comp_simplexChart_mem_polyFunSubmodule refTrianglePaper]
    convert (FiniteElement.comp_simplexChart_mem_polyFunSubmodule T').mpr hξ using 1
    ext u; exact congrArg ξ (hA_comp u)
  have hproj_hat : l2ProjSimplex T' n ξ ∘ A = l2ProjSimplex refTrianglePaper n ξ_hat := by
    have h1 : l2ProjSimplex T' n ξ ∘ ψ = l2ProjSimplex (FiniteElement.refSimplex 2) n (ξ ∘ ψ) :=
      l2ProjSimplex_comp_simplexChart T' n (continuous_of_mem_polySubspace hξ).continuousOn
    have h2 : l2ProjSimplex refTrianglePaper n ξ_hat ∘ φ =
        l2ProjSimplex (FiniteElement.refSimplex 2) n (ξ_hat ∘ φ) :=
      l2ProjSimplex_comp_simplexChart refTrianglePaper n
        (continuous_of_mem_polySubspace hξ_hat_mem).continuousOn
    rw [show ξ_hat ∘ φ = ξ ∘ ψ by ext u; exact congrArg ξ (hA_comp u), ← h1] at h2
    ext y; simpa [Function.comp, A] using (congrFun h2 (φ.symm y)).symm
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := ξ - l2ProjSimplex T' n ξ
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := ξ_hat - l2ProjSimplex refTrianglePaper n ξ_hat
  have hq_comp : q ∘ φ = θ ∘ ψ := by ext u; simp [q, θ, ξ_hat, ← hproj_hat, hA_comp u]
  have hθ_mem : θ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p := by
    rw [← polySubspace_ofNat]
    exact Submodule.sub_mem _ hξ (polySubspace_mono 2 hnp (l2ProjSimplex_mem T' n ξ))
  have hq_mem : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p := by
    rw [← polySubspace_ofNat]
    exact Submodule.sub_mem _ hξ_hat_mem
      (polySubspace_mono 2 hnp (l2ProjSimplex_mem refTrianglePaper n ξ_hat))
  have hθ_c1 : ContDiff ℝ 1 θ :=
    (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule hθ_mem).contDiff.of_le le_top
  have hq_c1 : ContDiff ℝ 1 q :=
    (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule hq_mem).contDiff.of_le le_top
  have hchain : ∀ (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ)
      (_ : g ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) p) (u : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ g (FiniteElement.simplexChart S u) (FiniteElement.simplexChart S u - S.points 2) =
        fderiv ℝ (g ∘ FiniteElement.simplexChart S) u
          (u - (FiniteElement.refSimplex 2).points 2) := fun S g hg u ↦ by
    let Ac := (FiniteElement.simplexChart S).toContinuousAffineEquiv.toContinuousAffineMap
    have hfd : fderiv ℝ (g ∘ FiniteElement.simplexChart S) u =
        (fderiv ℝ g (FiniteElement.simplexChart S u)).comp Ac.contLinear :=
      (((FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg).1
        (FiniteElement.simplexChart S u)).hasFDerivAt.comp u Ac.hasFDerivAt).fderiv
    have hvec : Ac.contLinear (u - (FiniteElement.refSimplex 2).points 2) =
        FiniteElement.simplexChart S u - S.points 2 := by
      change (FiniteElement.simplexChart S).linear (u - (FiniteElement.refSimplex 2).points 2) = _
      have hv := (FiniteElement.simplexChart S).map_vadd
        ((FiniteElement.refSimplex 2).points 2) (u - (FiniteElement.refSimplex 2).points 2)
      simp only [vadd_eq_add, sub_add_cancel, FiniteElement.simplexChart_apply_vertex] at hv
      rw [hv, add_sub_cancel_right]
    rw [hfd, ContinuousLinearMap.comp_apply, hvec]
  have hrad_T' := FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq T' 2 hθ_c1
  have hrad_ref :=
    FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq refTrianglePaper 2 hq_c1
  rw [FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul T'] at hrad_T'
  rw [FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul refTrianglePaper]
    at hrad_ref
  have hrad_int_eq :
      ∫ u in (FiniteElement.refSimplex 2).closedInterior,
        ((2 : ℝ) * (θ (ψ u)) ^ 2 + 2 * θ (ψ u) * fderiv ℝ θ (ψ u) (ψ u - T'.points 2)) =
      ∫ u in (FiniteElement.refSimplex 2).closedInterior,
        ((2 : ℝ) * (q (φ u)) ^ 2 +
          2 * q (φ u) * fderiv ℝ q (φ u) (φ u - refTrianglePaper.points 2)) := by
    refine setIntegral_congr_fun
      (FiniteElement.isClosed_closedInterior (FiniteElement.refSimplex 2)).measurableSet
      fun u _ ↦ ?_
    have h1 : fderiv ℝ θ (ψ u) (ψ u - T'.points 2) =
        fderiv ℝ (θ ∘ ψ) u (u - (FiniteElement.refSimplex 2).points 2) := hchain T' θ hθ_mem u
    have h2 : fderiv ℝ q (φ u) (φ u - refTrianglePaper.points 2) =
        fderiv ℝ (q ∘ φ) u (u - (FiniteElement.refSimplex 2).points 2) :=
      hchain refTrianglePaper q hq_mem u
    have hqu : q (φ u) = θ (ψ u) := congrFun hq_comp u
    rw [h1, h2, hq_comp, hqu]
  let JT : ℝ := |LinearMap.det ψ.linear.toLinearMap|
  let Jref : ℝ := |LinearMap.det φ.linear.toLinearMap|
  have hJT_pos : 0 < JT := FiniteElement.abs_det_simplexChart_pos T'
  have hJref_pos : 0 < Jref := FiniteElement.abs_det_simplexChart_pos refTrianglePaper
  have hface_scale :
      FiniteElement.simplexAltitude T' 2 *
          ∫ x in FiniteElement.simplexFace T' 2, (θ x) ^ 2 ∂μHE[1] =
        (JT / Jref) * (FiniteElement.simplexAltitude refTrianglePaper 2 *
          ∫ y in FiniteElement.simplexFace refTrianglePaper 2, (q y) ^ 2 ∂μHE[1]) := by
    rw [hrad_T', hrad_ref]
    change JT * (∫ u in (FiniteElement.refSimplex 2).closedInterior,
        ((2 : ℝ) * (θ (ψ u)) ^ 2 + 2 * θ (ψ u) * fderiv ℝ θ (ψ u) (ψ u - T'.points 2))) =
      (JT / Jref) * (Jref * ∫ u in (FiniteElement.refSimplex 2).closedInterior,
        ((2 : ℝ) * (q (φ u)) ^ 2 +
          2 * q (φ u) * fderiv ℝ q (φ u) (φ u - refTrianglePaper.points 2)))
    rw [hrad_int_eq]; field_simp [hJref_pos.ne']
  have hvol_scale :
      ∫ x in T'.closedInterior, (θ x) ^ 2 =
        (JT / Jref) * ∫ y in refTrianglePaper.closedInterior, (q y) ^ 2 := by
    rw [FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul T',
      FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul refTrianglePaper]
    change JT * ∫ u in (FiniteElement.refSimplex 2).closedInterior, (θ (ψ u)) ^ 2 =
      (JT / Jref) * (Jref * ∫ u in (FiniteElement.refSimplex 2).closedInterior, (q (φ u)) ^ 2)
    rw [show (fun u ↦ (q (φ u)) ^ 2) = fun u ↦ (θ (ψ u)) ^ 2 by
      ext u; exact congrArg (· ^ 2) (congrFun hq_comp u)]
    field_simp [hJref_pos.ne']
  set C : ℝ := ((p : ℝ) - n) * ((p : ℝ) + n + 3) / 2
  have href_bound : ∫ y in FiniteElement.simplexFace refTrianglePaper 2, (q y) ^ 2 ∂μHE[1] ≤
      C * ∫ y in refTrianglePaper.closedInterior, (q y) ^ 2 := by
    rw [setIntegral_simplexFace_refTrianglePaper_sq hq_c1]
    exact triangle_inverse_trace_ref p hn hnp hξ_hat_mem
  have halt_pos : 0 < FiniteElement.simplexAltitude T' 2 := FiniteElement.simplexAltitude_pos T' 2
  have hratio : 2 * (FiniteElement.simplexAltitude T' 2)⁻¹ =
      (T.faceOpposite ℓ).volume / T.volume := by
    rw [halt_eq, inv_simplexAltitude_eq T ℓ]; push_cast
    field_simp [(Affine.Simplex.volume_pos T).ne']
  have hmain : FiniteElement.simplexAltitude T' 2 *
        ∫ x in FiniteElement.simplexFace T' 2, (θ x) ^ 2 ∂μHE[1] ≤
      2 * C * ∫ x in T'.closedInterior, (θ x) ^ 2 := by
    rw [hface_scale, hvol_scale, simplexAltitude_refTrianglePaper_two]
    calc (JT / Jref) *
          (2 * ∫ y in FiniteElement.simplexFace refTrianglePaper 2, (q y) ^ 2 ∂μHE[1])
        ≤ (JT / Jref) * (2 * (C * ∫ y in refTrianglePaper.closedInterior, (q y) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left href_bound zero_le_two)
            (div_nonneg hJT_pos.le hJref_pos.le)
      _ = 2 * C * ((JT / Jref) * ∫ y in refTrianglePaper.closedInterior, (q y) ^ 2) := by ring
  have hdiv := mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr halt_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ halt_pos.ne', one_mul] at hdiv
  calc ∫ x in FiniteElement.simplexFace T' 2, (ξ x - l2ProjSimplex T' n ξ x) ^ 2 ∂μHE[1]
      ≤ (FiniteElement.simplexAltitude T' 2)⁻¹ * (2 * C * ∫ x in T'.closedInterior, (θ x) ^ 2) :=
        hdiv
    _ = C * (2 * (FiniteElement.simplexAltitude T' 2)⁻¹) *
          ∫ x in T'.closedInterior, (θ x) ^ 2 := by ring
    _ = C * ((T.faceOpposite ℓ).volume / T.volume) *
          ∫ x in T'.closedInterior, (ξ x - l2ProjSimplex T' n ξ x) ^ 2 := by rw [hratio]; rfl

end ScalingAndMainTheorem

end Papers.arxiv_2512_14570
