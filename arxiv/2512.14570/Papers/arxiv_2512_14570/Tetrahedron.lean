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
# Inverse Trace Inequality on a 3D Tetrahedron

Formalization of the 3D tetrahedral specialization of Theorem 1.1 (corresponding to the
commented-out 3D section in `Inverse_estimate.tex`) via the 3D Duffy mapping, 3D Dubiner
orthonormal basis, block-diagonal face mass matrix $L$, and affine scaling under standard Lean
axioms.

## Main declarations

- `refTetraPaper`, `mem_refTetraPaper_closedInterior_iff`, `duffyMap3D`, `duffyFace3D`,
  `setIntegral_refTetraPaper_duffy`: reference tetrahedron $\hat{T}$ and 3D Duffy integral formula.
- `homogPoly1`, `dubinerBasis3DPoly`, `dubinerBasis3D`, `dubinerBasis3D_mem_polySubspace`,
  `dubinerBasis3D_duffy`, `dubinerBasis3D_face`, `integral_dubinerBasis3D_mul`: 3D Dubiner basis.
- `tetraFaceMatrix`, `tetraFaceMatrix_eq`, `tetraBlockVec`, `tetraBlockMatrix`,
  `tetraFaceMatrix_eq_block`, `tetraBlockEigenvalue_eq`, `tetraBlockEigenvalue_le`,
  `tetrahedron_inverse_trace_ref`: face mass matrix $L$, rank-one blocks $Z_{(\alpha)}$, ref bound.
- `setIntegral_simplexFace_refTetraPaper_sq`, `tetrahedron_inverse_trace_inequality`: 3D
  inverse trace inequality on an arbitrary tetrahedron ($d = 3$ case of Theorem 1.1).

## Implementation note

- In the commented-out 3D section of `Inverse_estimate.tex`, the displayed $r$-coordinate of the
  3D Duffy map omits a factor of $1/2$ in the $(1 - b)$ term; the standard 3D Duffy map
  $r = \frac{1 + a}{2}\frac{1 - b}{2}(1 - c) - 1$ is used here (leaving the Dubiner basis and
  the 3D inverse trace inequality unchanged).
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
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x by
      ext x; exact Finset.sum_insert ha]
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
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x by
        ext x; exact Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a t)) (integrable_finset_sum_aux t hft),
      ih hft, Finset.sum_insert ha]

private lemma totalDegree_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 3) ℝ) (d : ℕ) (hf : ∀ x ∈ s, (f x).totalDegree ≤ d) :
    (∑ x ∈ s, f x).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a t))
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

/-! ### 1. Reference tetrahedron $\hat{T}$ and 3D Duffy mapping -/

section ReferenceTetraAndDuffy

private noncomputable def refToPaper3D :
    EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := (2 : ℝ) • u + WithLp.toLp 2 ![(-1 : ℝ), -1, -1]
  invFun v := (2 : ℝ)⁻¹ • (v - WithLp.toLp 2 ![(-1 : ℝ), -1, -1])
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
    change ((2 : ℝ) • (v + p) + WithLp.toLp 2 ![(-1 : ℝ), -1, -1]).ofLp i =
      ((2 : ℝ) • v + ((2 : ℝ) • p + WithLp.toLp 2 ![(-1 : ℝ), -1, -1])).ofLp i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The paper's reference tetrahedron
$\hat{T} = \{(r, s, t) \mid -1 \le r, s, t \le 1,\; r + s + t \le -1\}$ with vertices
`(-1, -1, -1)`, `(1, -1, -1)`, `(-1, 1, -1)`, and `(-1, -1, 1)`. -/
noncomputable def refTetraPaper : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  (FiniteElement.refSimplex 3).map refToPaper3D.toAffineMap refToPaper3D.injective

theorem refTetraPaper_points_zero :
    refTetraPaper.points 0 = WithLp.toLp 2 ![(-1 : ℝ), -1, -1] := by
  ext i
  change ((2 : ℝ) • (FiniteElement.refSimplex 3).points 0 +
      WithLp.toLp 2 ![(-1 : ℝ), -1, -1]).ofLp i = (WithLp.toLp 2 ![(-1 : ℝ), -1, -1]).ofLp i
  rw [FiniteElement.refSimplex_points_zero]
  simp

private lemma refTetraPaper_points_succ (m : Fin 3) :
    refTetraPaper.points m.succ =
      (2 : ℝ) • EuclideanSpace.single m (1 : ℝ) + WithLp.toLp 2 ![(-1 : ℝ), -1, -1] := by
  change (2 : ℝ) • (FiniteElement.refSimplex 3).points m.succ +
    WithLp.toLp 2 ![(-1 : ℝ), -1, -1] = _
  rw [FiniteElement.refSimplex_points_succ 3 m]

theorem refTetraPaper_points_one : refTetraPaper.points 1 = WithLp.toLp 2 ![(1 : ℝ), -1, -1] := by
  rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, refTetraPaper_points_succ]
  ext i; fin_cases i <;> simp [EuclideanSpace.single]; norm_num

theorem refTetraPaper_points_two : refTetraPaper.points 2 = WithLp.toLp 2 ![(-1 : ℝ), 1, -1] := by
  rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, refTetraPaper_points_succ]
  ext i; fin_cases i <;> simp [EuclideanSpace.single]; norm_num

theorem refTetraPaper_points_three :
    refTetraPaper.points 3 = WithLp.toLp 2 ![(-1 : ℝ), -1, 1] := by
  rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, refTetraPaper_points_succ]
  ext i; fin_cases i <;> simp [EuclideanSpace.single]; norm_num

private lemma barycentricCoord_refTetraPaper_of_affine (j : Fin 4)
    (f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ)
    (hf : ∀ k : Fin 4, f (refTetraPaper.points k) = if k = j then 1 else 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    FiniteElement.barycentricCoord refTetraPaper j x = f x := by
  have hsum :
      ∑ k : Fin 4, (FiniteElement.simplexAffineBasis refTetraPaper).coord k x = 1 := by simp
  have hmap := Finset.map_affineCombination (s := Finset.univ)
    (p := (FiniteElement.simplexAffineBasis refTetraPaper : Fin 4 → EuclideanSpace ℝ (Fin 3)))
    (w := fun k ↦ (FiniteElement.simplexAffineBasis refTetraPaper).coord k x) hsum f
  rw [(FiniteElement.simplexAffineBasis refTetraPaper).affineCombination_coord_eq_self x,
    Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hmap
  have hpts : ∀ k : Fin 4,
      (FiniteElement.simplexAffineBasis refTetraPaper) k = refTetraPaper.points k := fun _ ↦ rfl
  simp_rw [Function.comp_apply, hpts, hf, smul_eq_mul, mul_ite, mul_one, mul_zero] at hmap
  rw [Finset.sum_ite_eq' Finset.univ j] at hmap
  simp only [Finset.mem_univ, ↓reduceIte] at hmap
  rw [FiniteElement.barycentricCoord_def]; exact hmap.symm

private lemma barycentricCoord_refTetraPaper_zero (x : EuclideanSpace ℝ (Fin 3)) :
    FiniteElement.barycentricCoord refTetraPaper 0 x =
      -(x.ofLp 0 + x.ofLp 1 + x.ofLp 2 + 1) / 2 := by
  let f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
    { toFun := fun u ↦ -(u.ofLp 0 + u.ofLp 1 + u.ofLp 2 + 1) / 2
      linear :=
        { toFun := fun v ↦ -(v.ofLp 0 + v.ofLp 1 + v.ofLp 2) / 2
          map_add' := fun u v ↦ by simp only [PiLp.add_apply]; ring
          map_smul' := fun c v ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_vadd' := fun u v ↦ by
        change -((v + u).ofLp 0 + (v + u).ofLp 1 + (v + u).ofLp 2 + 1) / 2 =
          -(v.ofLp 0 + v.ofLp 1 + v.ofLp 2) / 2 + -(u.ofLp 0 + u.ofLp 1 + u.ofLp 2 + 1) / 2
        simp only [PiLp.add_apply]; ring }
  refine barycentricCoord_refTetraPaper_of_affine 0 f (fun k ↦ ?_) x
  fin_cases k <;> simp [f, refTetraPaper_points_zero, refTetraPaper_points_one,
    refTetraPaper_points_two, refTetraPaper_points_three]

private lemma barycentricCoord_refTetraPaper_succ (m : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    FiniteElement.barycentricCoord refTetraPaper m.succ x = (x.ofLp m + 1) / 2 := by
  let f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
    { toFun := fun u ↦ (u.ofLp m + 1) / 2
      linear :=
        { toFun := fun v ↦ v.ofLp m / 2
          map_add' := fun u v ↦ by simp only [PiLp.add_apply]; ring
          map_smul' := fun c v ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_vadd' := fun u v ↦ by
        change ((v + u).ofLp m + 1) / 2 = v.ofLp m / 2 + (u.ofLp m + 1) / 2
        simp only [PiLp.add_apply]; ring }
  refine barycentricCoord_refTetraPaper_of_affine m.succ f (fun k ↦ ?_) x
  fin_cases m <;> fin_cases k <;> simp [f, refTetraPaper_points_zero, refTetraPaper_points_one,
    refTetraPaper_points_two, refTetraPaper_points_three]

/-- Coordinate characterization of `refTetraPaper.closedInterior`:
`u ∈ refTetraPaper.closedInterior ↔ -1 ≤ u₀ ∧ -1 ≤ u₁ ∧ -1 ≤ u₂ ∧ u₀ + u₁ + u₂ ≤ -1`. -/
theorem mem_refTetraPaper_closedInterior_iff (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ refTetraPaper.closedInterior ↔
      -1 ≤ u.ofLp 0 ∧ -1 ≤ u.ofLp 1 ∧ -1 ≤ u.ofLp 2 ∧
        u.ofLp 0 + u.ofLp 1 + u.ofLp 2 ≤ -1 := by
  rw [FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg]
  have h0 := barycentricCoord_refTetraPaper_zero u
  have h1 := barycentricCoord_refTetraPaper_succ 0 u
  have h2 := barycentricCoord_refTetraPaper_succ 1 u
  have h3 := barycentricCoord_refTetraPaper_succ 2 u
  constructor
  · intro h
    have hb0 := h 0; have hb1 := h (0 : Fin 3).succ
    have hb2 := h (1 : Fin 3).succ; have hb3 := h (2 : Fin 3).succ
    rw [h0] at hb0; rw [h1] at hb1; rw [h2] at hb2; rw [h3] at hb3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hu0, hu1, hu2, hsum⟩ k
    fin_cases k
    · change 0 ≤ FiniteElement.barycentricCoord refTetraPaper 0 u; rw [h0]; linarith
    · change 0 ≤ FiniteElement.barycentricCoord refTetraPaper (0 : Fin 3).succ u; rw [h1]; linarith
    · change 0 ≤ FiniteElement.barycentricCoord refTetraPaper (1 : Fin 3).succ u; rw [h2]; linarith
    · change 0 ≤ FiniteElement.barycentricCoord refTetraPaper (2 : Fin 3).succ u; rw [h3]; linarith

/-- The standard 3D Duffy mapping from $[-1, 1]^3$ onto the reference tetrahedron $\hat{T}$:
$(a, b, c) \mapsto \left(\frac{1 + a}{2}\frac{1 - b}{2}(1 - c) - 1,\;
\frac{1 + b}{2}(1 - c) - 1,\; c\right)$. -/
noncomputable def duffyMap3D (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![((1 + a) / 2) * ((1 - b) / 2) * (1 - c) - 1, ((1 + b) / 2) * (1 - c) - 1, c]

theorem duffyMap3D_def (a b c : ℝ) : duffyMap3D a b c =
    WithLp.toLp 2 ![((1 + a) / 2) * ((1 - b) / 2) * (1 - c) - 1,
      ((1 + b) / 2) * (1 - c) - 1, c] := by unfold duffyMap3D; rfl

/-- Restriction of the 3D Duffy mapping to the bottom face $c = -1$ ($t = -1$). -/
noncomputable def duffyFace3D (a b : ℝ) : EuclideanSpace ℝ (Fin 3) := duffyMap3D a b (-1)

theorem duffyFace3D_def (a b : ℝ) : duffyFace3D a b = duffyMap3D a b (-1) := by
  unfold duffyFace3D; rfl

@[simp]
theorem duffyFace3D_eq (a b : ℝ) :
    duffyFace3D a b = WithLp.toLp 2 ![((1 + a) / 2) * (1 - b) - 1, b, -1] := by
  rw [duffyFace3D_def, duffyMap3D_def]; ext i; fin_cases i <;> simp; all_goals ring

private lemma continuous_duffyMap3D :
    Continuous (fun p : ℝ × (ℝ × ℝ) ↦ duffyMap3D p.2.2 p.2.1 p.1) := by
  rw [show (fun p : ℝ × (ℝ × ℝ) ↦ duffyMap3D p.2.2 p.2.1 p.1) =
      fun p : ℝ × (ℝ × ℝ) ↦
        WithLp.toLp 2 ![((1 + p.2.2) / 2) * ((1 - p.2.1) / 2) * (1 - p.1) - 1,
          ((1 + p.2.1) / 2) * (1 - p.1) - 1, p.1] by ext p i; simp [duffyMap3D_def]]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (((((continuous_const.add (continuous_snd.comp continuous_snd)).div_const 2).mul
      ((continuous_const.sub (continuous_fst.comp continuous_snd)).div_const 2)).mul
      (continuous_const.sub continuous_fst)).sub continuous_const)
  · exact (((continuous_const.add (continuous_fst.comp continuous_snd)).div_const 2).mul
      (continuous_const.sub continuous_fst)).sub continuous_const
  · exact continuous_fst

private lemma continuous_duffyFace3D :
    Continuous (fun p : ℝ × ℝ ↦ duffyFace3D p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ duffyFace3D p.1 p.2) =
      (fun p : ℝ × (ℝ × ℝ) ↦ duffyMap3D p.2.2 p.2.1 p.1) ∘
        fun p : ℝ × ℝ ↦ ((-1 : ℝ), p.2, p.1) := by funext p; exact duffyFace3D_def p.1 p.2
  rw [h]
  exact continuous_duffyMap3D.comp
    (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))

/-- 3D Duffy change-of-variables integral formula on `refTetraPaper`:
for continuous `f`,
$\int_{\hat{T}} f(u)\,du = \int_{-1}^1 \left(\frac{1 - c}{2}\right)^2
\int_{-1}^1 \frac{1 - b}{2} \int_{-1}^1 f(\mathrm{duffyMap3D}(a, b, c))\,da\,db\,dc$. -/
theorem setIntegral_refTetraPaper_duffy {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) :
    ∫ u in refTetraPaper.closedInterior, f u =
      ∫ c in Set.Icc (-1 : ℝ) 1, ((1 - c) / 2) ^ 2 *
        ∫ b in Set.Icc (-1 : ℝ) 1, ((1 - b) / 2) *
          ∫ a in Set.Icc (-1 : ℝ) 1, f (duffyMap3D a b c) := by
  let e2 : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) :=
    MeasurableEquiv.prodComm.trans (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  let e : ℝ × (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    ((MeasurableEquiv.refl ℝ).prodCongr e2).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.trans
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (ι := Fin 3)).comp
      ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.comp
        ((MeasurePreserving.id volume).prod
          ((MeasureTheory.volume_preserving_finTwoArrow (α := ℝ)).symm.comp
            Measure.measurePreserving_swap)))
  have he_apply : ∀ p : ℝ × (ℝ × ℝ), e p = WithLp.toLp 2 ![p.2.2, p.2.1, p.1] := fun p ↦ by
    ext i; fin_cases i <;> rfl
  let S : Set (ℝ × (ℝ × ℝ)) :=
    {p | -1 ≤ p.2.2 ∧ -1 ≤ p.2.1 ∧ -1 ≤ p.1 ∧ p.2.2 + p.2.1 + p.1 ≤ -1}
  have hS_pre : e ⁻¹' refTetraPaper.closedInterior = S := by
    ext p; simp [S, mem_refTetraPaper_closedInterior_iff, he_apply]
  let g : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ f (WithLp.toLp 2 ![p.2.2, p.2.1, p.1])
  have hg_cont : Continuous g :=
    hf.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_snd.comp continuous_snd
      · exact continuous_fst.comp continuous_snd
      · exact continuous_fst))
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        ((isClosed_le continuous_const continuous_fst).inter
          (isClosed_le (((continuous_snd.comp continuous_snd).add
            (continuous_fst.comp continuous_snd)).add continuous_fst) continuous_const)))
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hStep1 : ∫ u in refTetraPaper.closedInterior, f u = ∫ p in S, g p := by
    have hpull := he.setIntegral_preimage_emb e.measurableEmbedding f refTetraPaper.closedInterior
    rw [hS_pre] at hpull; rw [← hpull]
    exact setIntegral_congr_fun hS_meas fun p _ ↦ by rw [he_apply]
  have hS_sub : S ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
    fun ⟨_, _, _⟩ ⟨hr, hs, hc, hsum⟩ ↦ ⟨⟨hc, by linarith⟩, ⟨hs, by linarith⟩, ⟨hr, by linarith⟩⟩
  have hint_ind : Integrable (S.indicator g) (volume.prod (volume.prod volume)) :=
    (integrable_indicator_iff hS_meas).mpr (hg_cont.continuousOn.integrableOn_compact
      ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hS_closed hS_sub))
  rw [hStep1, ← integral_indicator hS_meas, Measure.volume_eq_prod, Measure.volume_eq_prod,
    integral_prod _ hint_ind, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  by_cases hc : c ∈ Set.Icc (-1 : ℝ) 1
  · simp only [Set.indicator_of_mem hc]
    let Sc : Set (ℝ × ℝ) := {q | -1 ≤ q.2 ∧ -1 ≤ q.1 ∧ q.2 + q.1 + c ≤ -1}
    have hSc_closed : IsClosed Sc :=
      (isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_const continuous_fst).inter
          (isClosed_le ((continuous_snd.add continuous_fst).add continuous_const) continuous_const))
    have hSc_sub : Sc ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
      fun ⟨_, _⟩ ⟨hr, hs, hsum⟩ ↦ ⟨⟨hs, by linarith [hc.1]⟩, ⟨hr, by linarith [hc.1]⟩⟩
    have hslice_c : (fun q : ℝ × ℝ ↦ S.indicator g (c, q)) = Sc.indicator (fun q ↦ g (c, q)) := by
      ext ⟨s, r⟩; by_cases hq : (s, r) ∈ Sc
      · have hm : (c, s, r) ∈ S := ⟨hq.1, hq.2.1, hc.1, hq.2.2⟩
        simp [Set.indicator_of_mem hq, Set.indicator_of_mem hm]
      · have hn : (c, s, r) ∉ S := fun ⟨h1, h2, _, h4⟩ ↦ hq ⟨h1, h2, h4⟩
        simp [Set.indicator_of_notMem hq, Set.indicator_of_notMem hn]
    have hint_c : Integrable (Sc.indicator (fun q : ℝ × ℝ ↦ g (c, q))) (volume.prod volume) :=
      (integrable_indicator_iff hSc_closed.measurableSet).mpr
        ((hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
          ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hSc_closed hSc_sub))
    rw [hslice_c, integral_prod _ hint_c]
    have hslice_s : ∀ s : ℝ, ∫ r : ℝ, Sc.indicator (fun q : ℝ × ℝ ↦ g (c, q)) (s, r) =
        (Set.Icc (-1 : ℝ) (-c)).indicator (fun s ↦ ∫ r in Set.Icc (-1 : ℝ) (-1 - c - s),
          g (c, s, r)) s := fun s ↦ by
      by_cases hs : s ∈ Set.Icc (-1 : ℝ) (-c)
      · simp only [Set.indicator_of_mem hs]
        have hr_eq : (fun r : ℝ ↦ Sc.indicator (fun q : ℝ × ℝ ↦ g (c, q)) (s, r)) =
            (Set.Icc (-1 : ℝ) (-1 - c - s)).indicator (fun r ↦ g (c, s, r)) := by
          ext r; by_cases hr : r ∈ Set.Icc (-1 : ℝ) (-1 - c - s)
          · have hm : (s, r) ∈ Sc := ⟨hr.1, hs.1, by linarith [hr.2]⟩
            simp [Set.indicator_of_mem hr, Set.indicator_of_mem hm]
          · have hn : (s, r) ∉ Sc := fun ⟨h1, _, h3⟩ ↦ hr ⟨h1, by linarith⟩
            simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem hn]
        rw [hr_eq, integral_indicator measurableSet_Icc]
      · simp only [Set.indicator_of_notMem hs]
        have hzero : ∀ r : ℝ, Sc.indicator (fun q : ℝ × ℝ ↦ g (c, q)) (s, r) = 0 := fun r ↦ by
          have hnot : (s, r) ∉ Sc := fun ⟨h1, h2, h3⟩ ↦ hs ⟨h2, by linarith⟩
          exact Set.indicator_of_notMem hnot _
        simp_rw [hzero]; exact integral_zero _ _
    simp_rw [hslice_s]
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hc.2] : (-1 : ℝ) ≤ -c)]
    by_cases hc1 : c = 1
    · subst hc1; simp
    · have hcc_pos : 0 < (1 - c) / 2 := by have := lt_of_le_of_ne hc.2 hc1; linarith
      let F : ℝ → ℝ := fun s ↦ ∫ r in Set.Icc (-1 : ℝ) (-1 - c - s), g (c, s, r)
      have hsub_s := intervalIntegral.integral_comp_mul_add F (a := (-1 : ℝ)) (b := 1)
        (c := (1 - c) / 2) (d := (-1 - c) / 2) hcc_pos.ne'
      rw [show ((1 - c) / 2) * (-1) + (-1 - c) / 2 = -1 by ring,
        show ((1 - c) / 2) * 1 + (-1 - c) / 2 = -c by ring] at hsub_s
      have hs_eq : ∫ s in (-1 : ℝ)..(-c), F s =
          ((1 - c) / 2) * ∫ b in Set.Icc (-1 : ℝ) 1, F (((1 + b) / 2) * (1 - c) - 1) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        simp_rw [show ∀ b : ℝ, ((1 + b) / 2) * (1 - c) - 1 = ((1 - c) / 2) * b + (-1 - c) / 2
          from fun b ↦ by ring, hsub_s, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcc_pos.ne',
          one_mul]
      rw [hs_eq, sq, mul_assoc]; congr 1; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun b hb ↦ ?_
      dsimp only [F]
      rw [show -1 - c - (((1 + b) / 2) * (1 - c) - 1) = ((1 - b) / 2) * (1 - c) - 1 by ring,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by
          have : 0 ≤ (1 - b) / 2 := by linarith [hb.2]
          nlinarith : (-1 : ℝ) ≤ ((1 - b) / 2) * (1 - c) - 1),
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      by_cases hb1 : b = 1
      · subst hb1; simp
      · have hbb_pos : 0 < (1 - b) / 2 := by have := lt_of_le_of_ne hb.2 hb1; linarith
        have hjac_pos : 0 < ((1 - b) / 2) * ((1 - c) / 2) := mul_pos hbb_pos hcc_pos
        have hsub_r := intervalIntegral.integral_comp_mul_add
          (fun r ↦ g (c, ((1 + b) / 2) * (1 - c) - 1, r)) (a := (-1 : ℝ)) (b := 1)
          (c := ((1 - b) / 2) * ((1 - c) / 2))
          (d := ((1 - b) / 2) * ((1 - c) / 2) - 1) hjac_pos.ne'
        rw [show ((1 - b) / 2) * ((1 - c) / 2) * (-1) +
              (((1 - b) / 2) * ((1 - c) / 2) - 1) = -1 by ring,
          show ((1 - b) / 2) * ((1 - c) / 2) * 1 +
              (((1 - b) / 2) * ((1 - c) / 2) - 1) = ((1 - b) / 2) * (1 - c) - 1 by ring] at hsub_r
        have hduf : ∀ a : ℝ, f (duffyMap3D a b c) = g (c, ((1 + b) / 2) * (1 - c) - 1,
            ((1 - b) / 2) * ((1 - c) / 2) * a + (((1 - b) / 2) * ((1 - c) / 2) - 1)) := fun a ↦ by
          rw [duffyMap3D_def]; dsimp only [g]; congr 2; ext i; fin_cases i
          · simp; ring
          · simp
          · simp
        simp_rw [hduf]; rw [hsub_r, smul_eq_mul]; field_simp [hjac_pos.ne']
  · simp only [Set.indicator_of_notMem hc]
    have hzero : ∀ q : ℝ × ℝ, S.indicator g (c, q) = 0 := fun q ↦ by
      have hnot : (c, q) ∉ S := by rintro ⟨h1, h2, h3, h4⟩; exact hc ⟨h3, by linarith⟩
      exact Set.indicator_of_notMem hnot g
    simp_rw [hzero]; exact integral_zero _ _

end ReferenceTetraAndDuffy

/-! ### 2. 3D Dubiner orthonormal polynomial basis -/

section DubinerBasis3D

/-- Homogenization of a univariate polynomial `P` of degree at most `d` with respect to two
trivariate polynomials `num` and `den`: $\sum_{m=0}^d P_m \, \mathrm{num}^m \, \mathrm{den}^{d-m}$.
-/
noncomputable def homogPoly1 (P : ℝ[X]) (d : ℕ)
    (num den : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ m ∈ Finset.range (d + 1), MvPolynomial.C (P.coeff m) * num ^ m * den ^ (d - m)

theorem homogPoly1_def (P : ℝ[X]) (d : ℕ) (num den : MvPolynomial (Fin 3) ℝ) :
    homogPoly1 P d num den =
      ∑ m ∈ Finset.range (d + 1), MvPolynomial.C (P.coeff m) * num ^ m * den ^ (d - m) := by
  unfold homogPoly1; rfl

private lemma totalDegree_homogPoly1_le (P : ℝ[X]) (d : ℕ)
    {num den : MvPolynomial (Fin 3) ℝ} (hnum : num.totalDegree ≤ 1)
    (hden : den.totalDegree ≤ 1) :
    (homogPoly1 P d num den).totalDegree ≤ d := by
  rw [homogPoly1_def]
  refine totalDegree_sum_le _ _ d fun m hm ↦ ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h1 : (MvPolynomial.C (P.coeff m) * num ^ m).totalDegree ≤ m := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ _).trans (by have := Nat.mul_le_mul_left m hnum; omega)
  have h2 : (den ^ (d - m)).totalDegree ≤ d - m :=
    (MvPolynomial.totalDegree_pow _ _).trans (by have := Nat.mul_le_mul_left (d - m) hden; omega)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

private lemma eval_homogPoly1 (P : ℝ[X]) (d : ℕ) (hdeg : P.natDegree ≤ d)
    (num den : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) (w : ℝ)
    (hrel : MvPolynomial.eval x num = w * MvPolynomial.eval x den) :
    MvPolynomial.eval x (homogPoly1 P d num den) = (MvPolynomial.eval x den) ^ d * P.eval w := by
  rw [homogPoly1_def, map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [map_mul, map_mul, MvPolynomial.eval_C, map_pow, map_pow, hrel, mul_pow]
  calc P.coeff m * (w ^ m * (MvPolynomial.eval x den) ^ m) * (MvPolynomial.eval x den) ^ (d - m)
      = ((MvPolynomial.eval x den) ^ m * (MvPolynomial.eval x den) ^ (d - m)) *
          (P.coeff m * w ^ m) := by ring
    _ = (MvPolynomial.eval x den) ^ d * (P.coeff m * w ^ m) := by
          rw [← pow_add, Nat.add_sub_of_le hmd]

/-- The 3D Dubiner polynomial $\psi_{ijk}(r, s, t)$ as a trivariate polynomial in
`MvPolynomial (Fin 3) ℝ`, obtained by homogenizing the three normalized Jacobi factors. -/
noncomputable def dubinerBasis3DPoly (i j k : ℕ) : MvPolynomial (Fin 3) ℝ :=
  homogPoly1 (weightedJacobiPoly 0 i) i
      (MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.C (2 : ℝ) * MvPolynomial.X 0 +
        MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.C (2 : ℝ)))
      (MvPolynomial.C (-(1 / 2 : ℝ)) * (MvPolynomial.X 1 + MvPolynomial.X 2)) *
    homogPoly1 (weightedJacobiPoly (2 * i + 1) j) j
      (MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.C (2 : ℝ) * MvPolynomial.X 1 +
        MvPolynomial.X 2 + MvPolynomial.C (1 : ℝ)))
      (MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.C (1 : ℝ) - MvPolynomial.X 2)) *
    homogPoly1 (weightedJacobiPoly (2 * (i + j) + 2) k) k (MvPolynomial.X 2) 1

theorem dubinerBasis3DPoly_def (i j k : ℕ) : dubinerBasis3DPoly i j k =
    homogPoly1 (weightedJacobiPoly 0 i) i
        (MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.C (2 : ℝ) * MvPolynomial.X 0 +
          MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.C (2 : ℝ)))
        (MvPolynomial.C (-(1 / 2 : ℝ)) * (MvPolynomial.X 1 + MvPolynomial.X 2)) *
      homogPoly1 (weightedJacobiPoly (2 * i + 1) j) j
        (MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.C (2 : ℝ) * MvPolynomial.X 1 +
          MvPolynomial.X 2 + MvPolynomial.C (1 : ℝ)))
        (MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.C (1 : ℝ) - MvPolynomial.X 2)) *
      homogPoly1 (weightedJacobiPoly (2 * (i + j) + 2) k) k (MvPolynomial.X 2) 1 := by
  unfold dubinerBasis3DPoly; rfl

/-- The 3D Dubiner basis function $\psi_{ijk} : \mathbb{R}^3 \to \mathbb{R}$. -/
noncomputable def dubinerBasis3D (i j k : ℕ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun u ↦ MvPolynomial.eval u.ofLp (dubinerBasis3DPoly i j k)

theorem dubinerBasis3D_def (i j k : ℕ) : dubinerBasis3D i j k =
    fun u ↦ MvPolynomial.eval u.ofLp (dubinerBasis3DPoly i j k) := by unfold dubinerBasis3D; rfl

@[simp]
theorem dubinerBasis3D_apply (i j k : ℕ) (u : EuclideanSpace ℝ (Fin 3)) :
    dubinerBasis3D i j k u = MvPolynomial.eval u.ofLp (dubinerBasis3DPoly i j k) := by
  rw [dubinerBasis3D_def]

private lemma totalDegree_dubinerBasis3DPoly_le (i j k : ℕ) :
    (dubinerBasis3DPoly i j k).totalDegree ≤ i + j + k := by
  rw [dubinerBasis3DPoly_def]
  have hC : ∀ c : ℝ, (MvPolynomial.C c : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := fun c ↦ by
    rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
  have hX : ∀ idx : Fin 3, (MvPolynomial.X idx : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
    fun idx ↦ by rw [MvPolynomial.totalDegree_X]
  have hC_mul : ∀ (c : ℝ) (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ 1 →
      (MvPolynomial.C c * P).totalDegree ≤ 1 := fun c P hP ↦
    (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hP)
  have hC_mul_X : ∀ (c : ℝ) (idx : Fin 3),
      (MvPolynomial.C c * MvPolynomial.X idx : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
    fun c idx ↦ hC_mul c _ (hX idx)
  have hadd : ∀ P Q : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ 1 → Q.totalDegree ≤ 1 →
      (P + Q).totalDegree ≤ 1 := fun P Q hP hQ ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le hP hQ)
  refine (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · exact totalDegree_homogPoly1_le _ i
      (hC_mul _ _ (hadd _ _ (hadd _ _ (hadd _ _ (hC_mul_X 2 0) (hX 1)) (hX 2)) (hC 2)))
      (hC_mul _ _ (hadd _ _ (hX 1) (hX 2)))
  · exact totalDegree_homogPoly1_le _ j
      (hC_mul _ _ (hadd _ _ (hadd _ _ (hC_mul_X 2 1) (hX 2)) (hC 1)))
      (hC_mul _ _ (by
        rw [show (MvPolynomial.C (1 : ℝ) : MvPolynomial (Fin 3) ℝ) - MvPolynomial.X 2 =
          MvPolynomial.C (1 : ℝ) + MvPolynomial.C (-1 : ℝ) * MvPolynomial.X 2 by
            simp [sub_eq_add_neg]]
        exact hadd _ _ (hC 1) (hC_mul_X (-1) 2)))
  · exact totalDegree_homogPoly1_le _ k
      (hX 2) (by rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1)

/-- If `i + j + k ≤ p`, then `dubinerBasis3D i j k ∈ polySubspace 3 p`. -/
theorem dubinerBasis3D_mem_polySubspace {i j k p : ℕ} (hijk : i + j + k ≤ p) :
    dubinerBasis3D i j k ∈ polySubspace 3 (p : ℤ) := by
  rw [polySubspace_ofNat, Module.mem_polyFunSubmodule_euclidean_iff]
  refine ⟨dubinerBasis3DPoly i j k, ?_, fun x ↦ dubinerBasis3D_apply i j k x⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (totalDegree_dubinerBasis3DPoly_le i j k).trans hijk

private lemma continuous_dubinerBasis3D (i j k : ℕ) : Continuous (dubinerBasis3D i j k) :=
  continuous_of_mem_polySubspace (dubinerBasis3D_mem_polySubspace (p := i + j + k) le_rfl)

/-- Evaluation of `dubinerBasis3D i j k` along the 3D Duffy mapping. -/
theorem dubinerBasis3D_duffy (i j k : ℕ) (a b c : ℝ) :
    dubinerBasis3D i j k (duffyMap3D a b c) =
      (weightedJacobiPoly 0 i).eval a * ((1 - b) / 2) ^ i *
        (weightedJacobiPoly (2 * i + 1) j).eval b * ((1 - c) / 2) ^ (i + j) *
        (weightedJacobiPoly (2 * (i + j) + 2) k).eval c := by
  rw [dubinerBasis3D_apply, dubinerBasis3DPoly_def, duffyMap3D_def, map_mul, map_mul]
  let x : Fin 3 → ℝ :=
    ![((1 + a) / 2) * ((1 - b) / 2) * (1 - c) - 1, ((1 + b) / 2) * (1 - c) - 1, c]
  let n1 : MvPolynomial (Fin 3) ℝ := MvPolynomial.C (1 / 2 : ℝ) *
    (MvPolynomial.C (2 : ℝ) * MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 +
      MvPolynomial.C (2 : ℝ))
  let d1 : MvPolynomial (Fin 3) ℝ := MvPolynomial.C (-(1 / 2 : ℝ)) *
    (MvPolynomial.X 1 + MvPolynomial.X 2)
  let n2 : MvPolynomial (Fin 3) ℝ := MvPolynomial.C (1 / 2 : ℝ) *
    (MvPolynomial.C (2 : ℝ) * MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.C (1 : ℝ))
  let d2 : MvPolynomial (Fin 3) ℝ := MvPolynomial.C (1 / 2 : ℝ) *
    (MvPolynomial.C (1 : ℝ) - MvPolynomial.X 2)
  have hd1 : MvPolynomial.eval x d1 = ((1 - b) / 2) * ((1 - c) / 2) := by simp [d1, x]; ring
  have hn1 : MvPolynomial.eval x n1 = a * MvPolynomial.eval x d1 := by rw [hd1]; simp [n1, x]; ring
  have hd2 : MvPolynomial.eval x d2 = (1 - c) / 2 := by simp [d2, x]; ring
  have hn2 : MvPolynomial.eval x n2 = b * MvPolynomial.eval x d2 := by rw [hd2]; simp [n2, x]; ring
  have hn3 : MvPolynomial.eval x (MvPolynomial.X 2) = c * MvPolynomial.eval x 1 := by simp [x]
  change MvPolynomial.eval x (homogPoly1 (weightedJacobiPoly 0 i) i n1 d1) *
      MvPolynomial.eval x (homogPoly1 (weightedJacobiPoly (2 * i + 1) j) j n2 d2) *
      MvPolynomial.eval x
        (homogPoly1 (weightedJacobiPoly (2 * (i + j) + 2) k) k (MvPolynomial.X 2) 1) = _
  rw [eval_homogPoly1 _ _ (natDegree_weightedJacobiPoly_le 0 i) n1 d1 x a hn1,
    eval_homogPoly1 _ _ (natDegree_weightedJacobiPoly_le (2 * i + 1) j) n2 d2 x b hn2,
    eval_homogPoly1 _ _ (natDegree_weightedJacobiPoly_le (2 * (i + j) + 2) k) _ 1 x c hn3,
    hd1, hd2, map_one, one_pow, one_mul, mul_pow, pow_add]; ring

/-- Trace of `dubinerBasis3D i j k` on the bottom face $c = -1$. -/
theorem dubinerBasis3D_face (i j k : ℕ) (a b : ℝ) :
    dubinerBasis3D i j k (duffyFace3D a b) =
      (weightedJacobiPoly 0 i).eval a * ((1 - b) / 2) ^ i *
        (weightedJacobiPoly (2 * i + 1) j).eval b *
        ((-1 : ℝ) ^ k * Real.sqrt (((2 * (i + j + k) + 3 : ℕ) : ℝ) / 2)) := by
  rw [duffyFace3D_def, dubinerBasis3D_duffy, eval_neg_one_weightedJacobiPoly,
    show ((1 - (-1 : ℝ)) / 2) ^ (i + j) = 1 by norm_num, mul_one,
    show 2 * k + (2 * (i + j) + 2) + 1 = 2 * (i + j + k) + 3 by omega]

/-- $L^2(\hat{T})$-orthonormality of the 3D Dubiner basis `dubinerBasis3D`. -/
theorem integral_dubinerBasis3D_mul (i j k l m n : ℕ) :
    ∫ u in refTetraPaper.closedInterior, dubinerBasis3D i j k u * dubinerBasis3D l m n u =
      if (i, j, k) = (l, m, n) then 1 else 0 := by
  have hcont : Continuous (fun u ↦ dubinerBasis3D i j k u * dubinerBasis3D l m n u) :=
    (continuous_dubinerBasis3D i j k).mul (continuous_dubinerBasis3D l m n)
  rw [setIntegral_refTetraPaper_duffy hcont]
  have hinner_a : ∀ b c : ℝ,
      ((1 - b) / 2) * ∫ a in Set.Icc (-1 : ℝ) 1,
          dubinerBasis3D i j k (duffyMap3D a b c) * dubinerBasis3D l m n (duffyMap3D a b c) =
        (if i = l then (1 : ℝ) else 0) *
          (((1 - c) / 2) ^ (i + j + (l + m)) *
            (weightedJacobiPoly (2 * (i + j) + 2) k).eval c *
            (weightedJacobiPoly (2 * (l + m) + 2) n).eval c) *
          (((1 - b) / 2) ^ (i + l + 1) * (weightedJacobiPoly (2 * i + 1) j).eval b *
            (weightedJacobiPoly (2 * l + 1) m).eval b) := fun b c ↦ by
    have hfac : ∀ a : ℝ,
        dubinerBasis3D i j k (duffyMap3D a b c) * dubinerBasis3D l m n (duffyMap3D a b c) =
          ((((1 - c) / 2) ^ (i + j + (l + m)) *
              (weightedJacobiPoly (2 * (i + j) + 2) k).eval c *
              (weightedJacobiPoly (2 * (l + m) + 2) n).eval c) *
            (((1 - b) / 2) ^ (i + l) * (weightedJacobiPoly (2 * i + 1) j).eval b *
              (weightedJacobiPoly (2 * l + 1) m).eval b)) *
          (((1 - a) / 2) ^ 0 * (weightedJacobiPoly 0 i).eval a *
            (weightedJacobiPoly 0 l).eval a) := fun a ↦ by
      rw [dubinerBasis3D_duffy, dubinerBasis3D_duffy, pow_zero, one_mul, pow_add, pow_add]; ring
    simp_rw [hfac, integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_weightedJacobiPoly_mul 0 i l]; rw [pow_succ']; ring
  simp_rw [hinner_a]
  by_cases hil : i = l
  · subst hil; simp only [↓reduceIte, one_mul]
    have hinner_b : ∀ c : ℝ,
        ((1 - c) / 2) ^ 2 * ∫ b in Set.Icc (-1 : ℝ) 1,
            (((1 - c) / 2) ^ (i + j + (i + m)) *
              (weightedJacobiPoly (2 * (i + j) + 2) k).eval c *
              (weightedJacobiPoly (2 * (i + m) + 2) n).eval c) *
            (((1 - b) / 2) ^ (i + i + 1) * (weightedJacobiPoly (2 * i + 1) j).eval b *
              (weightedJacobiPoly (2 * i + 1) m).eval b) =
          (if j = m then (1 : ℝ) else 0) *
            (((1 - c) / 2) ^ (i + j + (i + m) + 2) *
              (weightedJacobiPoly (2 * (i + j) + 2) k).eval c *
              (weightedJacobiPoly (2 * (i + m) + 2) n).eval c) := fun c ↦ by
      rw [integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        show i + i + 1 = 2 * i + 1 by omega, integral_weightedJacobiPoly_mul (2 * i + 1) j m,
        pow_add]; ring
    simp_rw [hinner_b]
    by_cases hjm : j = m
    · subst hjm; simp only [↓reduceIte, one_mul, Prod.mk.injEq, true_and]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        show i + j + (i + j) + 2 = 2 * (i + j) + 2 by omega]
      exact integral_weightedJacobiPoly_mul (2 * (i + j) + 2) k n
    · simp only [hjm, ↓reduceIte, zero_mul, Prod.mk.injEq, true_and, false_and, integral_zero]
  · simp only [hil, ↓reduceIte, zero_mul, Prod.mk.injEq, false_and, integral_zero, mul_zero]

private def dubinerIndexSet (p : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (p + 1) ×ˢ (Finset.range (p + 1) ×ˢ Finset.range (p + 1))).filter
    (fun t ↦ t.1 + t.2.1 + t.2.2 ≤ p)

private lemma mem_dubinerIndexSet_iff {p : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ dubinerIndexSet p ↔ t.1 + t.2.1 + t.2.2 ≤ p := by
  simp only [dubinerIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

private lemma card_pairIndexSet (q : ℕ) :
    ((Finset.range (q + 1) ×ˢ Finset.range (q + 1)).filter (fun ij ↦ ij.1 + ij.2 ≤ q)).card =
      (2 + q).choose q := by
  induction q with
  | zero => decide
  | succ q ih =>
    let A := (Finset.range (q + 1) ×ˢ Finset.range (q + 1)).filter (fun ij ↦ ij.1 + ij.2 ≤ q)
    let B := (Finset.range (q + 2) ×ˢ Finset.range (q + 2)).filter (fun ij ↦ ij.1 + ij.2 = q + 1)
    have hsplit : (Finset.range (q + 2) ×ˢ Finset.range (q + 2)).filter
        (fun ij ↦ ij.1 + ij.2 ≤ q + 1) = A ∪ B := by
      ext ⟨i, j⟩; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]; omega
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
      simp only [A, B, Finset.mem_filter] at h1 h2; omega
    have hbdry : B.card = (Finset.range (q + 2)).card :=
      Finset.card_bij (fun ij _ ↦ ij.1)
        (fun ij hij ↦ by
          simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
          exact Finset.mem_range.mpr (by omega))
        (fun ⟨_, _⟩ h1 ⟨_, _⟩ h2 heq ↦ by
          simp only [B, Finset.mem_filter] at h1 h2; exact Prod.ext heq (by dsimp at *; omega))
        (fun i hi ↦ ⟨(i, q + 1 - i), by
          rw [Finset.mem_range] at hi
          simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, hbdry, Finset.card_range,
      show 2 + (q + 1) = (2 + q) + 1 by omega, Nat.choose_succ_succ,
      show (2 + q).choose (q + 1) = q + 2 by
        rw [show 2 + q = (q + 1) + 1 by omega, Nat.choose_succ_self_right]]

private lemma card_dubinerIndexSet (p : ℕ) : (dubinerIndexSet p).card = (3 + p).choose p := by
  induction p with
  | zero => decide
  | succ p ih =>
    let B := (dubinerIndexSet (p + 1)).filter (fun t ↦ t.1 + t.2.1 + t.2.2 = p + 1)
    have hsplit : dubinerIndexSet (p + 1) = dubinerIndexSet p ∪ B := by
      ext t; simp only [B, Finset.mem_union, Finset.mem_filter, mem_dubinerIndexSet_iff]; omega
    have hdisj : Disjoint (dubinerIndexSet p) B := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      simp only [B, Finset.mem_filter, mem_dubinerIndexSet_iff] at h1 h2; omega
    have hbdry : B.card = (2 + (p + 1)).choose (p + 1) := by
      rw [← card_pairIndexSet (p + 1)]
      refine Finset.card_bij (fun t _ ↦ (t.1, t.2.1))
        (fun t ht ↦ by
          simp only [B, Finset.mem_filter, mem_dubinerIndexSet_iff] at ht
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
        (fun ⟨_, _, _⟩ h1 ⟨_, _, _⟩ h2 heq ↦ by
          simp only [B, Finset.mem_filter] at h1 h2; simp only [Prod.mk.injEq] at heq
          exact Prod.ext heq.1 (Prod.ext heq.2 (by dsimp at *; omega)))
        (fun ⟨i, j⟩ hij ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
          exact ⟨(i, j, p + 1 - i - j), by
            simp only [B, Finset.mem_filter, mem_dubinerIndexSet_iff]; omega, rfl⟩)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, hbdry,
      show 3 + (p + 1) = (3 + p) + 1 by omega, Nat.choose_succ_succ,
      show 2 + (p + 1) = 3 + p by omega]

private lemma integral_sum_dubinerBasis3D_mul (s : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → ℝ)
    (t0 : ℕ × ℕ × ℕ) :
    ∫ u in refTetraPaper.closedInterior,
        (∑ t ∈ s, c t * dubinerBasis3D t.1 t.2.1 t.2.2 u) *
          dubinerBasis3D t0.1 t0.2.1 t0.2.2 u =
      if t0 ∈ s then c t0 else 0 := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finset_sum_aux s fun t _ ↦ by
    exact (continuous_const.mul ((continuous_dubinerBasis3D t.1 t.2.1 t.2.2).mul
      (continuous_dubinerBasis3D t0.1 t0.2.1 t0.2.2))).continuousOn.integrableOn_compact
      (FiniteElement.isCompact_closedInterior refTetraPaper)]
  simp_rw [integral_const_mul, integral_dubinerBasis3D_mul]
  have hite : ∀ t ∈ s,
      c t * (if (t.1, t.2.1, t.2.2) = (t0.1, t0.2.1, t0.2.2) then (1 : ℝ) else 0) =
        if t = t0 then c t0 else 0 := fun t _ ↦ by
    by_cases h : t = t0
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' s t0]

private lemma dubinerBasis3D_expansion {p : ℕ} {ξ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hξ : ξ ∈ polySubspace 3 (p : ℤ)) :
    ξ = ∑ t ∈ dubinerIndexSet p,
      (∫ u in refTetraPaper.closedInterior, ξ u * dubinerBasis3D t.1 t.2.1 t.2.2 u) •
        dubinerBasis3D t.1 t.2.1 t.2.2 := by
  let b : dubinerIndexSet p → polySubspace 3 (p : ℤ) :=
    fun t ↦ ⟨dubinerBasis3D t.1.1 t.1.2.1 t.1.2.2,
      dubinerBasis3D_mem_polySubspace (mem_dubinerIndexSet_iff.mp t.2)⟩
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]; intro c hc t0
    let c' : ℕ × ℕ × ℕ → ℝ := fun t ↦ if h : t ∈ dubinerIndexSet p then c ⟨t, h⟩ else 0
    have hfun : ∀ u, (∑ t ∈ dubinerIndexSet p, c' t * dubinerBasis3D t.1 t.2.1 t.2.2 u) = 0 :=
      fun u ↦ by
        have hu := congrFun (congrArg Subtype.val hc) u
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b] at hu
        rw [← hu, ← Finset.sum_coe_sort (dubinerIndexSet p)]
        exact Finset.sum_congr rfl fun t _ ↦ by simp [c', t.2]
    have h0 := integral_sum_dubinerBasis3D_mul (dubinerIndexSet p) c' t0.1
    simp_rw [hfun, zero_mul, integral_zero] at h0; simpa [c', t0.2] using h0.symm
  have hcard : Fintype.card (dubinerIndexSet p) = Module.finrank ℝ (polySubspace 3 (p : ℤ)) := by
    rw [Fintype.card_coe, card_dubinerIndexSet, polySubspace_ofNat,
      Module.finrank_polyFunSubmodule, finrank_euclideanSpace_fin]
  have : Nonempty (dubinerIndexSet p) :=
    ⟨⟨(0, 0, 0), mem_dubinerIndexSet_iff.mpr (by dsimp; omega)⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hval : ξ = ∑ t : dubinerIndexSet p, B.repr ⟨ξ, hξ⟩ t •
      dubinerBasis3D t.1.1 t.1.2.1 t.1.2.2 := by
    simpa [B, b] using congrArg Subtype.val (B.sum_repr ⟨ξ, hξ⟩).symm
  let c' : ℕ × ℕ × ℕ → ℝ := fun t ↦ if h : t ∈ dubinerIndexSet p then B.repr ⟨ξ, hξ⟩ ⟨t, h⟩ else 0
  have hval' : ∀ u, ξ u = ∑ t ∈ dubinerIndexSet p, c' t * dubinerBasis3D t.1 t.2.1 t.2.2 u :=
    fun u ↦ by
      have hu := congrFun hval u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hu
      rw [hu, ← Finset.sum_coe_sort (dubinerIndexSet p)]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [c', t.2]
  have hcoeff : ∀ t0 : dubinerIndexSet p, B.repr ⟨ξ, hξ⟩ t0 =
      ∫ u in refTetraPaper.closedInterior, ξ u * dubinerBasis3D t0.1.1 t0.1.2.1 t0.1.2.2 u :=
    fun t0 ↦ by
      simp_rw [hval']
      rw [integral_sum_dubinerBasis3D_mul (dubinerIndexSet p) c' t0.1]; simp [c', t0.2]
  conv_lhs => rw [hval]
  simp_rw [hcoeff]
  exact Finset.sum_coe_sort (dubinerIndexSet p) fun t ↦
    (∫ u in refTetraPaper.closedInterior, ξ u * dubinerBasis3D t.1 t.2.1 t.2.2 u) •
      dubinerBasis3D t.1 t.2.1 t.2.2

private lemma sub_l2ProjSimplex_refTetraPaper_eq {p : ℕ} {n : ℤ} (hn : -1 ≤ n)
    {ξ : EuclideanSpace ℝ (Fin 3) → ℝ} (hξ : ξ ∈ polySubspace 3 (p : ℤ)) :
    ξ - l2ProjSimplex refTetraPaper n ξ =
      ∑ t ∈ (dubinerIndexSet p).filter (fun t ↦ (n + 1).toNat ≤ t.1 + t.2.1 + t.2.2),
        (∫ u in refTetraPaper.closedInterior, ξ u * dubinerBasis3D t.1 t.2.1 t.2.2 u) •
          dubinerBasis3D t.1 t.2.1 t.2.2 := by
  let c : ℕ × ℕ × ℕ → ℝ := fun t ↦
    ∫ u in refTetraPaper.closedInterior, ξ u * dubinerBasis3D t.1 t.2.1 t.2.2 u
  let S : Finset (ℕ × ℕ × ℕ) :=
    (dubinerIndexSet p).filter (fun t ↦ (n + 1).toNat ≤ t.1 + t.2.1 + t.2.2)
  let π : EuclideanSpace ℝ (Fin 3) → ℝ :=
    ∑ t ∈ (dubinerIndexSet p).filter (fun t ↦ ¬ ((n + 1).toNat ≤ t.1 + t.2.1 + t.2.2)),
      c t • dubinerBasis3D t.1 t.2.1 t.2.2
  have hsplit : ξ = π + ∑ t ∈ S, c t • dubinerBasis3D t.1 t.2.1 t.2.2 := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]; exact dubinerBasis3D_expansion hξ
  have hdiff : ξ - π = ∑ t ∈ S, c t • dubinerBasis3D t.1 t.2.1 t.2.2 :=
    (eq_sub_of_add_eq' hsplit.symm).symm
  have hπ_mem : π ∈ polySubspace 3 n := by
    by_cases hn0 : 0 ≤ n
    · rw [← Int.toNat_of_nonneg hn0]
      refine Submodule.sum_mem _ fun t ht ↦
        Submodule.smul_mem _ _ (dubinerBasis3D_mem_polySubspace ?_)
      rw [Finset.mem_filter] at ht; omega
    · have hneg : n = -1 := by omega
      subst hneg
      have hempty : (dubinerIndexSet p).filter
          (fun t ↦ ¬ (((-1 : ℤ) + 1).toNat ≤ t.1 + t.2.1 + t.2.2)) = ∅ := by ext; simp
      change ∑ t ∈ _, _ ∈ polySubspace 3 (-1)
      rw [hempty, Finset.sum_empty]; exact Submodule.zero_mem _
  have hπ_eq : π = l2ProjSimplex refTetraPaper n ξ := by
    refine eq_l2ProjSimplex_of_ortho refTetraPaper n
      (continuous_of_mem_polySubspace hξ).continuousOn hπ_mem fun q hq ↦ ?_
    by_cases hn0 : 0 ≤ n
    · rw [← Int.toNat_of_nonneg hn0] at hq
      have hq_exp := dubinerBasis3D_expansion hq
      let d : ℕ × ℕ × ℕ → ℝ := fun t0 ↦
        ∫ v in refTetraPaper.closedInterior, q v * dubinerBasis3D t0.1 t0.2.1 t0.2.2 v
      have hval : ∀ u, (ξ u - π u) * q u =
          ∑ t0 ∈ dubinerIndexSet n.toNat, d t0 *
            ((∑ t ∈ S, c t * dubinerBasis3D t.1 t.2.1 t.2.2 u) *
              dubinerBasis3D t0.1 t0.2.1 t0.2.2 u) := fun u ↦ by
        have h1 : ξ u - π u = (ξ - π) u := rfl
        rw [h1, hdiff]; conv_lhs => rw [hq_exp]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hval]
      rw [integral_finset_sum_aux _ fun t0 _ ↦ ?_]
      · refine Finset.sum_eq_zero fun t0 ht0 ↦ ?_
        rw [integral_const_mul, integral_sum_dubinerBasis3D_mul S c t0]
        have hnot : t0 ∉ S := by
          simp only [S, Finset.mem_filter]; rw [mem_dubinerIndexSet_iff] at ht0; omega
        simp [hnot]
      · have hcont_S : Continuous (fun u ↦ ∑ t ∈ S, c t * dubinerBasis3D t.1 t.2.1 t.2.2 u) := by
          rw [show (fun u ↦ ∑ t ∈ S, c t * dubinerBasis3D t.1 t.2.1 t.2.2 u) = (ξ - π) by
            ext u; rw [hdiff]; simp [Finset.sum_apply]]
          exact (continuous_of_mem_polySubspace hξ).sub (continuous_of_mem_polySubspace hπ_mem)
        refine ContinuousOn.integrableOn_compact
          (FiniteElement.isCompact_closedInterior refTetraPaper) ?_
        exact (continuous_const.mul
          (hcont_S.mul (continuous_dubinerBasis3D t0.1 t0.2.1 t0.2.2))).continuousOn
    · rw [polySubspace_of_neg 3 (by omega), Submodule.mem_bot] at hq; subst hq; simp
  rw [← hπ_eq]; exact hdiff

private lemma parseval_dubinerBasis3D (s : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → ℝ) :
    ∫ u in refTetraPaper.closedInterior,
        (∑ t ∈ s, c t * dubinerBasis3D t.1 t.2.1 t.2.2 u) ^ 2 =
      ∑ t ∈ s, (c t) ^ 2 := by
  have hcont_s : Continuous (fun u ↦ ∑ t ∈ s, c t * dubinerBasis3D t.1 t.2.1 t.2.2 u) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_dubinerBasis3D a.1 a.2.1 a.2.2)).add ih
  have hexp : ∀ u, (∑ t ∈ s, c t * dubinerBasis3D t.1 t.2.1 t.2.2 u) ^ 2 =
      ∑ t0 ∈ s, c t0 * ((∑ t ∈ s, c t * dubinerBasis3D t.1 t.2.1 t.2.2 u) *
        dubinerBasis3D t0.1 t0.2.1 t0.2.2 u) := fun u ↦ by
    rw [sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finset_sum_aux s fun t0 _ ↦ by
    exact ContinuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior refTetraPaper)
      (continuous_const.mul
        (hcont_s.mul (continuous_dubinerBasis3D t0.1 t0.2.1 t0.2.2))).continuousOn]
  refine Finset.sum_congr rfl fun t0 ht0 ↦ ?_
  rw [integral_const_mul, integral_sum_dubinerBasis3D_mul s c t0,
    ite_eq_left_iff.mpr fun h ↦ (h ht0).elim, sq]

end DubinerBasis3D

/-! ### 3. 3D Face mass matrix $L$, rank-one blocks $Z_{(\alpha)}$, and reference bound -/

section FaceMassMatrix3D

/-- Entry $L_{(ijk)(lmn)}$ of the 3D face mass matrix on the bottom face $c = -1$ of $\hat{T}$,
computed in 2D Duffy coordinates $(a, b) \in [-1, 1]^2$ with Jacobian $(1 - b) / 2$. -/
noncomputable def tetraFaceMatrix (i j k l m n : ℕ) : ℝ :=
  ∫ b in Set.Icc (-1 : ℝ) 1, ((1 - b) / 2) *
    ∫ a in Set.Icc (-1 : ℝ) 1,
      dubinerBasis3D i j k (duffyFace3D a b) * dubinerBasis3D l m n (duffyFace3D a b)

theorem tetraFaceMatrix_def (i j k l m n : ℕ) : tetraFaceMatrix i j k l m n =
    ∫ b in Set.Icc (-1 : ℝ) 1, ((1 - b) / 2) * ∫ a in Set.Icc (-1 : ℝ) 1,
      dubinerBasis3D i j k (duffyFace3D a b) * dubinerBasis3D l m n (duffyFace3D a b) := by
  unfold tetraFaceMatrix; rfl

private lemma tetraFaceInner_eq (i j k l m n : ℕ) (b : ℝ) :
    ((1 - b) / 2) * ∫ a in Set.Icc (-1 : ℝ) 1,
        dubinerBasis3D i j k (duffyFace3D a b) * dubinerBasis3D l m n (duffyFace3D a b) =
      (if i = l then (1 : ℝ) else 0) *
        ((-1 : ℝ) ^ (k + n) * Real.sqrt (((2 * (i + j + k) + 3 : ℕ) : ℝ) / 2) *
          Real.sqrt (((2 * (l + m + n) + 3 : ℕ) : ℝ) / 2)) *
        (((1 - b) / 2) ^ (i + l + 1) * (weightedJacobiPoly (2 * i + 1) j).eval b *
          (weightedJacobiPoly (2 * l + 1) m).eval b) := by
  have hfac : ∀ a : ℝ,
      dubinerBasis3D i j k (duffyFace3D a b) * dubinerBasis3D l m n (duffyFace3D a b) =
        (((-1 : ℝ) ^ (k + n) * Real.sqrt (((2 * (i + j + k) + 3 : ℕ) : ℝ) / 2) *
            Real.sqrt (((2 * (l + m + n) + 3 : ℕ) : ℝ) / 2)) *
          (((1 - b) / 2) ^ (i + l) * (weightedJacobiPoly (2 * i + 1) j).eval b *
            (weightedJacobiPoly (2 * l + 1) m).eval b)) *
        (((1 - a) / 2) ^ 0 * (weightedJacobiPoly 0 i).eval a *
          (weightedJacobiPoly 0 l).eval a) := fun a ↦ by
    rw [dubinerBasis3D_face, dubinerBasis3D_face, pow_zero, one_mul, pow_add, pow_add]; ring
  simp_rw [hfac, integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_weightedJacobiPoly_mul 0 i l]
  rw [pow_succ']; ring

/-- Exact closed form of the 3D face mass matrix entry $L_{(ijk)(lmn)}$:
$L_{(ijk)(lmn)} = \delta_{il}\,\delta_{jm}\,(-1)^{k+n}
\sqrt{\frac{2(i+j+k)+3}{2}}\sqrt{\frac{2(l+m+n)+3}{2}}$. -/
theorem tetraFaceMatrix_eq (i j k l m n : ℕ) :
    tetraFaceMatrix i j k l m n =
      (if i = l then (1 : ℝ) else 0) * (if j = m then (1 : ℝ) else 0) * (-1 : ℝ) ^ (k + n) *
        Real.sqrt (((2 * (i + j + k) + 3 : ℕ) : ℝ) / 2) *
        Real.sqrt (((2 * (l + m + n) + 3 : ℕ) : ℝ) / 2) := by
  rw [tetraFaceMatrix_def]; simp_rw [tetraFaceInner_eq]
  by_cases hil : i = l
  · subst hil; simp only [↓reduceIte, one_mul]
    rw [integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show i + i + 1 = 2 * i + 1 by omega, integral_weightedJacobiPoly_mul (2 * i + 1) j m]; ring
  · simp only [hil, ↓reduceIte, zero_mul, integral_zero]

/-- The rank-one block vector
$\boldsymbol{\nu}^{(\alpha)}_k = (-1)^k \sqrt{\frac{2(\alpha+k)+3}{2}}$ for $\alpha = i + j$. -/
noncomputable def tetraBlockVec (α k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * Real.sqrt (((2 * (α + k) + 3 : ℕ) : ℝ) / 2)

theorem tetraBlockVec_def (α k : ℕ) :
    tetraBlockVec α k = (-1 : ℝ) ^ k * Real.sqrt (((2 * (α + k) + 3 : ℕ) : ℝ) / 2) := by
  unfold tetraBlockVec; rfl

/-- Entry $(k, n)$ of the rank-one diagonal block $Z_{(\alpha)} = \boldsymbol{\nu}^{(\alpha)}
(\boldsymbol{\nu}^{(\alpha)})^\top$. -/
noncomputable def tetraBlockMatrix (α k n : ℕ) : ℝ := tetraBlockVec α k * tetraBlockVec α n

theorem tetraBlockMatrix_def (α k n : ℕ) :
    tetraBlockMatrix α k n = tetraBlockVec α k * tetraBlockVec α n := by
  unfold tetraBlockMatrix; rfl

/-- Block-diagonal decomposition of `tetraFaceMatrix`:
$L_{(ijk)(lmn)} = \delta_{(i,j),(l,m)} Z_{(i + j), k n}$. -/
theorem tetraFaceMatrix_eq_block (i j k l m n : ℕ) :
    tetraFaceMatrix i j k l m n =
      if (i, j) = (l, m) then tetraBlockMatrix (i + j) k n else 0 := by
  rw [tetraFaceMatrix_eq, tetraBlockMatrix_def, tetraBlockVec_def, tetraBlockVec_def]
  by_cases hil : i = l
  · by_cases hjm : j = m
    · subst hil; subst hjm; simp only [↓reduceIte, one_mul]; rw [pow_add]; ring
    · simp only [hil, hjm, ↓reduceIte, Prod.mk.injEq, true_and]; ring
  · simp only [hil, ↓reduceIte, Prod.mk.injEq, false_and]; ring

private lemma tetraBlockVec_sq (α k : ℕ) :
    (tetraBlockVec α k) ^ 2 = (2 * ((α + k : ℕ) : ℝ) + 3) / 2 := by
  rw [tetraBlockVec_def, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow,
    one_mul, Real.sq_sqrt (by positivity)]; push_cast; ring

private lemma sum_Icc_3d_eq (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p) :
    ∑ s ∈ Finset.Icc (n + 1).toNat p, (2 * (s : ℝ) + 3) / 2 =
      ((p : ℝ) - n) * ((p : ℝ) + n + 4) / 2 := by
  rw [← Finset.sum_div]
  have hcast : ∑ s ∈ Finset.Icc (n + 1).toNat p, (2 * (s : ℝ) + 3) =
      ∑ s ∈ Finset.Icc (n + 1).toNat p, (2 * (s : ℝ) + (3 : ℕ)) :=
    Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
  rw [hcast, sum_linear_weights 3 p hn hnp]; push_cast; ring

/-- Exact eigenvalue of the rank-one block $Z_{(\alpha)}$ when $\alpha \le n + 1$. -/
theorem tetraBlockEigenvalue_eq (p α : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    (hα : α ≤ (n + 1).toNat) :
    ∑ k ∈ (Finset.range (p + 1)).filter (fun k ↦ (n + 1).toNat ≤ α + k ∧ α + k ≤ p),
        (tetraBlockVec α k) ^ 2 = ((p : ℝ) - n) * ((p : ℝ) + n + 4) / 2 := by
  simp_rw [tetraBlockVec_sq]; rw [← sum_Icc_3d_eq p hn hnp]
  refine Finset.sum_bij (fun k _ ↦ α + k)
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hk; exact Finset.mem_Icc.mpr hk.2)
    (fun _ _ _ _ h ↦ by omega)
    (fun s hs ↦ by
      rw [Finset.mem_Icc] at hs
      exact ⟨s - α, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩)
    (fun _ _ ↦ rfl)

/-- Spectral radius bound for every diagonal block $Z_{(\alpha)}$. -/
theorem tetraBlockEigenvalue_le (p α : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p) :
    ∑ k ∈ (Finset.range (p + 1)).filter (fun k ↦ (n + 1).toNat ≤ α + k ∧ α + k ≤ p),
        (tetraBlockVec α k) ^ 2 ≤ ((p : ℝ) - n) * ((p : ℝ) + n + 4) / 2 := by
  simp_rw [tetraBlockVec_sq]; rw [← sum_Icc_3d_eq p hn hnp]
  let s := (Finset.range (p + 1)).filter (fun k ↦ (n + 1).toNat ≤ α + k ∧ α + k ≤ p)
  have himg : s.image (fun k ↦ α + k) ⊆ Finset.Icc (n + 1).toNat p := by
    intro r hr; rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    simp only [s, Finset.mem_filter, Finset.mem_range] at hk; exact Finset.mem_Icc.mpr hk.2
  rw [(Finset.sum_image (f := fun r : ℕ ↦ (2 * (r : ℝ) + 3) / 2) (g := fun k : ℕ ↦ α + k)
    (fun _ _ _ _ h ↦ Nat.add_left_cancel h)).symm]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity

/-- Inverse trace inequality on the reference tetrahedron `refTetraPaper` along the bottom face
$c = -1$ for $\theta = \xi - \Pi_{\hat{T}}^n \xi$. -/
theorem tetrahedron_inverse_trace_ref (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    {ξ : EuclideanSpace ℝ (Fin 3) → ℝ} (hξ : ξ ∈ polySubspace 3 (p : ℤ)) :
    ∫ b in Set.Icc (-1 : ℝ) 1, ((1 - b) / 2) *
        ∫ a in Set.Icc (-1 : ℝ) 1,
          (ξ (duffyFace3D a b) - l2ProjSimplex refTetraPaper n ξ (duffyFace3D a b)) ^ 2 ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 4) / 2 *
        ∫ u in refTetraPaper.closedInterior, (ξ u - l2ProjSimplex refTetraPaper n ξ u) ^ 2 := by
  let S : Finset (ℕ × ℕ × ℕ) :=
    (dubinerIndexSet p).filter (fun t ↦ (n + 1).toNat ≤ t.1 + t.2.1 + t.2.2)
  let c : ℕ × ℕ × ℕ → ℝ := fun t ↦
    ∫ u in refTetraPaper.closedInterior, ξ u * dubinerBasis3D t.1 t.2.1 t.2.2 u
  let θ : EuclideanSpace ℝ (Fin 3) → ℝ := ξ - l2ProjSimplex refTetraPaper n ξ
  have hθ_apply : ∀ u, θ u = ∑ t ∈ S, c t * dubinerBasis3D t.1 t.2.1 t.2.2 u := fun u ↦ by
    simpa [θ, S, c, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (sub_l2ProjSimplex_refTetraPaper_eq hn hξ) u
  have hvol : ∫ u in refTetraPaper.closedInterior, (θ u) ^ 2 = ∑ t ∈ S, (c t) ^ 2 := by
    simp_rw [hθ_apply]; exact parseval_dubinerBasis3D S c
  have hcont_θ : Continuous θ := (continuous_of_mem_polySubspace hξ).sub
    (continuous_of_mem_polySubspace (l2ProjSimplex_mem refTetraPaper n ξ))
  have hcont_face : ∀ t : ℕ × ℕ × ℕ,
      Continuous (fun q : ℝ × ℝ ↦ dubinerBasis3D t.1 t.2.1 t.2.2 (duffyFace3D q.1 q.2)) :=
    fun t ↦ (continuous_dubinerBasis3D t.1 t.2.1 t.2.2).comp continuous_duffyFace3D
  have hface_quad : ∫ b in Set.Icc (-1 : ℝ) 1, ((1 - b) / 2) *
        ∫ a in Set.Icc (-1 : ℝ) 1, (θ (duffyFace3D a b)) ^ 2 =
      ∑ t1 ∈ S, ∑ t2 ∈ S, c t1 * tetraFaceMatrix t1.1 t1.2.1 t1.2.2 t2.1 t2.2.1 t2.2.2 * c t2 := by
    have hinner : ∀ b : ℝ, ((1 - b) / 2) * ∫ a in Set.Icc (-1 : ℝ) 1, (θ (duffyFace3D a b)) ^ 2 =
        ∑ t1 ∈ S, ∑ t2 ∈ S, (c t1 * c t2) * (((1 - b) / 2) * ∫ a in Set.Icc (-1 : ℝ) 1,
          dubinerBasis3D t1.1 t1.2.1 t1.2.2 (duffyFace3D a b) *
            dubinerBasis3D t2.1 t2.2.1 t2.2.2 (duffyFace3D a b)) := fun b ↦ by
      simp_rw [show ∀ a, (θ (duffyFace3D a b)) ^ 2 =
          ∑ t1 ∈ S, (c t1 * dubinerBasis3D t1.1 t1.2.1 t1.2.2 (duffyFace3D a b)) *
            θ (duffyFace3D a b) from fun a ↦ by rw [sq, ← Finset.sum_mul, ← hθ_apply]]
      rw [integral_finset_sum_aux S fun t1 _ ↦ by
        exact ((continuous_const.mul
            ((hcont_face t1).comp (continuous_id.prodMk continuous_const))).mul
          ((hcont_θ.comp continuous_duffyFace3D).comp
            (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_compact
          isCompact_Icc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t1 _ ↦ ?_
      simp_rw [show ∀ a, (c t1 * dubinerBasis3D t1.1 t1.2.1 t1.2.2 (duffyFace3D a b)) *
            θ (duffyFace3D a b) =
          ∑ t2 ∈ S, (c t1 * c t2) * (dubinerBasis3D t1.1 t1.2.1 t1.2.2 (duffyFace3D a b) *
            dubinerBasis3D t2.1 t2.2.1 t2.2.2 (duffyFace3D a b)) from fun a ↦ by
        rw [hθ_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      rw [integral_finset_sum_aux S fun t2 _ ↦ by
        exact ContinuousOn.integrableOn_compact isCompact_Icc (continuous_const.mul
          (((hcont_face t1).comp (continuous_id.prodMk continuous_const)).mul
            ((hcont_face t2).comp (continuous_id.prodMk continuous_const)))).continuousOn,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun t2 _ ↦ by rw [integral_const_mul]; ring
    simp_rw [hinner]
    have hint_pair : ∀ t1 t2 : ℕ × ℕ × ℕ,
        IntegrableOn (fun b : ℝ ↦ (c t1 * c t2) * (((1 - b) / 2) *
            ∫ a in Set.Icc (-1 : ℝ) 1, dubinerBasis3D t1.1 t1.2.1 t1.2.2 (duffyFace3D a b) *
              dubinerBasis3D t2.1 t2.2.1 t2.2.2 (duffyFace3D a b)))
          (Set.Icc (-1 : ℝ) 1) volume := fun t1 t2 ↦ by
      simp_rw [tetraFaceInner_eq]
      exact (continuous_const.mul (continuous_const.mul
        (((((continuous_const.sub continuous_id).div_const 2).pow _).mul
          (weightedJacobiPoly _ _).continuous).mul
          (weightedJacobiPoly _ _).continuous))).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_finset_sum_aux S fun t1 _ ↦ integrable_finset_sum_aux S fun t2 _ ↦ hint_pair t1 t2]
    refine Finset.sum_congr rfl fun t1 _ ↦ ?_
    rw [integral_finset_sum_aux S fun t2 _ ↦ hint_pair t1 t2]
    exact Finset.sum_congr rfl fun t2 _ ↦ by rw [integral_const_mul, ← tetraFaceMatrix_def]; ring
  let IJ : Finset (ℕ × ℕ) := Finset.range (p + 1) ×ˢ Finset.range (p + 1)
  let K : ℕ × ℕ → Finset ℕ := fun ij ↦
    (Finset.range (p + 1)).filter
      (fun k ↦ (n + 1).toNat ≤ (ij.1 + ij.2) + k ∧ (ij.1 + ij.2) + k ≤ p)
  have hsum_S : ∀ F : ℕ × ℕ × ℕ → ℝ,
      ∑ t ∈ S, F t = ∑ ij ∈ IJ, ∑ k ∈ K ij, F (ij.1, ij.2, k) := fun F ↦ by
    rw [← Finset.sum_sigma IJ K (fun x ↦ F (x.1.1, x.1.2, x.2))]
    refine Finset.sum_bij (fun t _ ↦ ⟨(t.1, t.2.1), t.2.2⟩)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter, mem_dubinerIndexSet_iff] at ht
        simp only [Finset.mem_sigma, IJ, Finset.mem_product, Finset.mem_range, K,
          Finset.mem_filter]; omega)
      (fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h ↦ by
        simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2))
      (fun ⟨⟨i, j⟩, k⟩ h ↦ by
        simp only [Finset.mem_sigma, IJ, Finset.mem_product, Finset.mem_range, K,
          Finset.mem_filter] at h
        exact ⟨(i, j, k), by simp only [S, Finset.mem_filter, mem_dubinerIndexSet_iff]; omega, rfl⟩)
      (fun _ _ ↦ rfl)
  change ∫ b in Set.Icc (-1 : ℝ) 1, ((1 - b) / 2) *
      ∫ a in Set.Icc (-1 : ℝ) 1, (θ (duffyFace3D a b)) ^ 2 ≤
    _ * ∫ u in refTetraPaper.closedInterior, (θ u) ^ 2
  rw [hface_quad, hvol, hsum_S, hsum_S]
  have hblock : ∀ ij ∈ IJ,
      ∑ k ∈ K ij, ∑ t2 ∈ S,
          c (ij.1, ij.2, k) * tetraFaceMatrix ij.1 ij.2 k t2.1 t2.2.1 t2.2.2 * c t2 =
        ∑ k ∈ K ij, ∑ k' ∈ K ij, c (ij.1, ij.2, k) *
          (tetraBlockVec (ij.1 + ij.2) k * tetraBlockVec (ij.1 + ij.2) k') *
          c (ij.1, ij.2, k') := fun ij hij ↦ by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsum_S]
    have hcol : ∑ lm ∈ IJ, ∑ k' ∈ K lm,
          c (ij.1, ij.2, k) * tetraFaceMatrix ij.1 ij.2 k lm.1 lm.2 k' * c (lm.1, lm.2, k') =
        ∑ lm ∈ IJ, if lm = ij then ∑ k' ∈ K ij, c (ij.1, ij.2, k) *
          (tetraBlockVec (ij.1 + ij.2) k * tetraBlockVec (ij.1 + ij.2) k') * c (ij.1, ij.2, k')
        else 0 := by
      refine Finset.sum_congr rfl fun lm _ ↦ ?_
      by_cases hlm : lm = ij
      · subst hlm; simp only [↓reduceIte]
        exact Finset.sum_congr rfl fun k' _ ↦ by
          rw [tetraFaceMatrix_eq_block, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            tetraBlockMatrix_def]
      · simp only [hlm, ↓reduceIte]
        exact Finset.sum_eq_zero fun k' _ ↦ by
          rw [tetraFaceMatrix_eq_block, ite_eq_right_iff.mpr fun h ↦ (hlm h.symm).elim,
            mul_zero, zero_mul]
    rw [hcol, Finset.sum_ite_eq' IJ ij]; simp [hij]
  rw [Finset.sum_congr rfl hblock, Finset.mul_sum]
  refine Finset.sum_le_sum fun ij _ ↦ ?_
  calc ∑ k ∈ K ij, ∑ k' ∈ K ij, c (ij.1, ij.2, k) *
        (tetraBlockVec (ij.1 + ij.2) k * tetraBlockVec (ij.1 + ij.2) k') * c (ij.1, ij.2, k')
      ≤ (∑ k ∈ K ij, (tetraBlockVec (ij.1 + ij.2) k) ^ 2) *
          (∑ k ∈ K ij, (c (ij.1, ij.2, k)) ^ 2) :=
        rankOne_quadForm_le (K ij) (tetraBlockVec (ij.1 + ij.2)) (fun k ↦ c (ij.1, ij.2, k))
    _ ≤ (((p : ℝ) - n) * ((p : ℝ) + n + 4) / 2) * (∑ k ∈ K ij, (c (ij.1, ij.2, k)) ^ 2) :=
        mul_le_mul_of_nonneg_right (tetraBlockEigenvalue_le p (ij.1 + ij.2) hn hnp)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end FaceMassMatrix3D

/-! ### 4. Face Hausdorff integral bridge and arbitrary-tetrahedron scaling -/

section ScalingAndMainTheorem3D

private lemma simplexAltitude_refTetraPaper_three :
    FiniteElement.simplexAltitude refTetraPaper 3 = 2 := by
  rw [FiniteElement.simplexAltitude_def]
  have h3 : ∀ u, FiniteElement.barycentricCoord refTetraPaper 3 u = (u.ofLp 2 + 1) / 2 :=
    barycentricCoord_refTetraPaper_succ 2
  have hgrad : FiniteElement.affineGrad (FiniteElement.barycentricCoord refTetraPaper 3) =
      EuclideanSpace.single (2 : Fin 3) (1 / 2 : ℝ) := by
    apply ext_inner_right ℝ; intro v
    have hsub := FiniteElement.inner_affineGrad_sub
      (FiniteElement.barycentricCoord refTetraPaper 3) 0 v
    rw [sub_zero, h3 v, h3 0] at hsub
    simp only [WithLp.ofLp_zero, Pi.zero_apply, zero_add] at hsub
    rw [hsub, EuclideanSpace.inner_single_left]; simp; ring
  rw [hgrad, PiLp.norm_single]; norm_num

/-- On `refTetraPaper`, the 2D Hausdorff integral of `q^2` over the bottom face
`simplexFace _ 3` equals the 2D Duffy face integral
$\int_{-1}^1 \frac{1 - b}{2} \int_{-1}^1 q(\mathrm{duffyFace3D}(a, b))^2\,da\,db$. -/
theorem setIntegral_simplexFace_refTetraPaper_sq
    {q : EuclideanSpace ℝ (Fin 3) → ℝ} (hq : ContDiff ℝ 1 q) :
    ∫ x in FiniteElement.simplexFace refTetraPaper 3, (q x) ^ 2 ∂μHE[2] =
      ∫ b in Set.Icc (-1 : ℝ) 1, ((1 - b) / 2) *
        ∫ a in Set.Icc (-1 : ℝ) 1, (q (duffyFace3D a b)) ^ 2 := by
  have hrad := FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq refTetraPaper 3 hq
  rw [simplexAltitude_refTetraPaper_three] at hrad
  let D : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    (3 : ℝ) * (q x) ^ 2 + 2 * q x * fderiv ℝ q x (x - refTetraPaper.points 3)
  have hD_cont : Continuous D :=
    (continuous_const.mul (hq.continuous.pow 2)).add
      ((continuous_const.mul hq.continuous).mul
        ((hq.continuous_fderiv one_ne_zero).clm_apply (continuous_id.sub continuous_const)))
  rw [Nat.cast_ofNat, setIntegral_refTetraPaper_duffy hD_cont] at hrad
  let H : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ ((1 - p.1) / 2) ^ 2 * D (duffyMap3D p.2.2 p.2.1 p.1)
  let G : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ ((1 - p.2.1) / 2) * H p
  have hH_cont : Continuous H :=
    (((continuous_const.sub continuous_fst).div_const 2).pow 2).mul
      (hD_cont.comp continuous_duffyMap3D)
  have hG_cont : Continuous G :=
    ((continuous_const.sub (continuous_fst.comp continuous_snd)).div_const 2).mul hH_cont
  let I : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hI_comp : IsCompact I := isCompact_Icc
  have hftc : ∀ a b : ℝ, ∫ c in I, H (c, b, a) = 2 * (q (duffyFace3D a b)) ^ 2 := fun a b ↦ by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun c ↦ duffyMap3D a b c
    let F : ℝ → ℝ := fun c ↦ -2 * (((1 - c) / 2) ^ 3 * (q (γ c)) ^ 2)
    let v : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![-((1 + a) / 2) * ((1 - b) / 2), -((1 + b) / 2), 1]
    have hγ_deriv : ∀ c : ℝ, HasDerivAt γ v c := fun c ↦ by
      let u0 : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 ![((1 + a) / 2) * ((1 - b) / 2) - 1, (1 + b) / 2 - 1, 0]
      have hγ_eq : γ = fun t ↦ t • v + u0 := by
        ext t i; fin_cases i <;> simp [γ, duffyMap3D_def, v, u0] <;> ring
      rw [hγ_eq]
      have hd : HasDerivAt (fun t : ℝ ↦ t • v + u0) ((1 : ℝ) • v) c :=
        ((hasDerivAt_id c).smul_const v).add_const u0
      rwa [one_smul] at hd
    have hF_deriv : ∀ c ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (H (c, b, a)) c := fun c _ ↦ by
      have hqγ : HasDerivAt (fun t ↦ q (γ t)) (fderiv ℝ q (γ c) v) c :=
        ((hq.differentiable one_ne_zero (γ c)).hasFDerivAt).comp_hasDerivAt c (hγ_deriv c)
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (0 - 1) c :=
        (hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) (-(1 / 2 : ℝ)) c := by
        convert h1.div_const 2 using 1; ring
      convert ((hlin.pow 3).mul (hqγ.pow 2)).const_mul (-2 : ℝ) using 1
      have hvec : ((1 - c) / 2) • v =
          (-(1 / 2 : ℝ)) • (duffyMap3D a b c - refTetraPaper.points 3) := by
        rw [duffyMap3D_def, refTetraPaper_points_three]
        ext i; fin_cases i <;> simp [v] <;> ring
      have hfd_eq : ((1 - c) / 2) * fderiv ℝ q (duffyMap3D a b c) v =
          -(1 / 2 : ℝ) *
            fderiv ℝ q (duffyMap3D a b c) (duffyMap3D a b c - refTetraPaper.points 3) := by
        change ((1 - c) / 2) • fderiv ℝ q (duffyMap3D a b c) v =
          (-(1 / 2 : ℝ)) •
            fderiv ℝ q (duffyMap3D a b c) (duffyMap3D a b c - refTetraPaper.points 3)
        rw [← map_smul, ← map_smul, hvec]
      dsimp only [H, D, γ]
      simp only [Pi.pow_apply, show (3 : ℕ) - 1 = 2 by rfl, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      linear_combination 4 * ((1 - c) / 2) ^ 2 * q (duffyMap3D a b c) * hfd_eq
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      ((hH_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-1) 1)]
    simp only [F, γ, duffyFace3D_def]; ring
  have hG_int : IntegrableOn G (I ×ˢ (I ×ˢ I)) (volume.prod (volume.prod volume)) :=
    hG_cont.continuousOn.integrableOn_compact (hI_comp.prod (hI_comp.prod hI_comp))
  have hG_sw_int : IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ G p.swap) ((I ×ˢ I) ×ˢ I)
      ((volume.prod volume).prod volume) :=
    (hG_cont.comp continuous_swap).continuousOn.integrableOn_compact
      ((hI_comp.prod hI_comp).prod hI_comp)
  have hG_lhs : ∫ c in I, ((1 - c) / 2) ^ 2 *
        ∫ b in I, ((1 - b) / 2) * ∫ a in I, D (duffyMap3D a b c) =
      ∫ p in I ×ˢ (I ×ˢ I), G p ∂(volume.prod (volume.prod volume)) := by
    rw [MeasureTheory.setIntegral_prod G hG_int]
    refine setIntegral_congr_fun measurableSet_Icc fun c _ ↦ ?_
    rw [MeasureTheory.setIntegral_prod (fun q : ℝ × ℝ ↦ G (c, q))
      ((hG_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (hI_comp.prod hI_comp)), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun b _ ↦ ?_
    dsimp only [G, H]; rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
  have hG_rhs : ∫ p in I ×ˢ (I ×ˢ I), G p ∂(volume.prod (volume.prod volume)) =
      2 * ∫ b in I, ((1 - b) / 2) * ∫ a in I, (q (duffyFace3D a b)) ^ 2 := by
    rw [← MeasureTheory.setIntegral_prod_swap I (I ×ˢ I) G (μ := volume) (ν := volume.prod volume),
      MeasureTheory.setIntegral_prod (fun p : (ℝ × ℝ) × ℝ ↦ G p.swap) hG_sw_int]
    have hinner : ∀ ba : ℝ × ℝ, ∫ c in I, G (ba, c).swap =
        ((1 - ba.1) / 2) * (2 * (q (duffyFace3D ba.2 ba.1)) ^ 2) := fun ba ↦ by
      dsimp only [G, Prod.swap]; rw [integral_const_mul, hftc ba.2 ba.1]
    simp_rw [hinner]
    have hcont_ba : Continuous (fun ba : ℝ × ℝ ↦
        ((1 - ba.1) / 2) * (2 * (q (duffyFace3D ba.2 ba.1)) ^ 2)) :=
      ((continuous_const.sub continuous_fst).div_const 2).mul
        (continuous_const.mul ((hq.continuous.comp
          (continuous_duffyFace3D.comp continuous_swap)).pow 2))
    rw [MeasureTheory.setIntegral_prod _
      (hcont_ba.continuousOn.integrableOn_compact (hI_comp.prod hI_comp)), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun b _ ↦ ?_
    dsimp only; rw [integral_const_mul, integral_const_mul]; ring
  rw [hG_lhs, hG_rhs] at hrad; linarith

/-- Sharp inverse trace inequality on a 3D tetrahedron: for any tetrahedron $T$, face
$F \subset \partial T$ opposite vertex $\ell$, integer $-1 \le n \le p$, and polynomial
$\xi \in \mathbb{P}_p(T)$ with $\theta = \xi - \Pi_T^n \xi$,
$$
\|\theta\|_{L^2(F)}^2 \le \frac{(p - n)(p + n + 4)}{3} \frac{|F|}{|T|} \|\theta\|_{L^2(T)}^2.
$$ -/
theorem tetrahedron_inverse_trace_inequality
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (ℓ : Fin 4)
    (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    {ξ : EuclideanSpace ℝ (Fin 3) → ℝ} (hξ : ξ ∈ polySubspace 3 p) :
    ∫ x in FiniteElement.simplexFace T ℓ, (ξ x - l2ProjSimplex T n ξ x) ^ 2 ∂μHE[2] ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 4) / 3 *
        ((T.faceOpposite ℓ).volume / T.volume) *
        ∫ x in T.closedInterior, (ξ x - l2ProjSimplex T n ξ x) ^ 2 := by
  let e : Fin 4 ≃ Fin 4 := Equiv.swap ℓ 3
  let T' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := T.reindex e
  have hface_eq : FiniteElement.simplexFace T' 3 = FiniteElement.simplexFace T ℓ := by
    rw [simplexFace_reindex]; simp [e]
  have halt_eq : FiniteElement.simplexAltitude T' 3 = FiniteElement.simplexAltitude T ℓ := by
    rw [simplexAltitude_reindex]; simp [e]
  rw [← hface_eq, ← T.closedInterior_reindex e,
    ← l2ProjSimplex_reindex T e n (continuous_of_mem_polySubspace hξ).continuousOn]
  let φ := FiniteElement.simplexChart refTetraPaper
  let ψ := FiniteElement.simplexChart T'
  let A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) := φ.symm.trans ψ
  have hA_comp : ∀ u, A (φ u) = ψ u := fun u ↦ by simp [A]
  let ξ_hat : EuclideanSpace ℝ (Fin 3) → ℝ := ξ ∘ A
  have hξ_hat_mem : ξ_hat ∈ polySubspace 3 (p : ℤ) := by
    rw [polySubspace_ofNat] at hξ ⊢
    rw [← FiniteElement.comp_simplexChart_mem_polyFunSubmodule refTetraPaper]
    convert (FiniteElement.comp_simplexChart_mem_polyFunSubmodule T').mpr hξ using 1
    ext u; exact congrArg ξ (hA_comp u)
  have hproj_hat : l2ProjSimplex T' n ξ ∘ A = l2ProjSimplex refTetraPaper n ξ_hat := by
    have h1 : l2ProjSimplex T' n ξ ∘ ψ = l2ProjSimplex (FiniteElement.refSimplex 3) n (ξ ∘ ψ) :=
      l2ProjSimplex_comp_simplexChart T' n (continuous_of_mem_polySubspace hξ).continuousOn
    have h2 : l2ProjSimplex refTetraPaper n ξ_hat ∘ φ =
        l2ProjSimplex (FiniteElement.refSimplex 3) n (ξ_hat ∘ φ) :=
      l2ProjSimplex_comp_simplexChart refTetraPaper n
        (continuous_of_mem_polySubspace hξ_hat_mem).continuousOn
    rw [show ξ_hat ∘ φ = ξ ∘ ψ by ext u; exact congrArg ξ (hA_comp u), ← h1] at h2
    ext y; simpa [Function.comp, A] using (congrFun h2 (φ.symm y)).symm
  let θ : EuclideanSpace ℝ (Fin 3) → ℝ := ξ - l2ProjSimplex T' n ξ
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := ξ_hat - l2ProjSimplex refTetraPaper n ξ_hat
  have hq_comp : q ∘ φ = θ ∘ ψ := by ext u; simp [q, θ, ξ_hat, ← hproj_hat, hA_comp u]
  have hθ_mem : θ ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) p := by
    rw [← polySubspace_ofNat]
    exact Submodule.sub_mem _ hξ (polySubspace_mono 3 hnp (l2ProjSimplex_mem T' n ξ))
  have hq_mem : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) p := by
    rw [← polySubspace_ofNat]
    exact Submodule.sub_mem _ hξ_hat_mem
      (polySubspace_mono 3 hnp (l2ProjSimplex_mem refTetraPaper n ξ_hat))
  have hθ_c1 : ContDiff ℝ 1 θ :=
    (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule hθ_mem).contDiff.of_le le_top
  have hq_c1 : ContDiff ℝ 1 q :=
    (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule hq_mem).contDiff.of_le le_top
  have hchain : ∀ (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
      (g : EuclideanSpace ℝ (Fin 3) → ℝ)
      (_ : g ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 3)) p) (u : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ g (FiniteElement.simplexChart S u) (FiniteElement.simplexChart S u - S.points 3) =
        fderiv ℝ (g ∘ FiniteElement.simplexChart S) u
          (u - (FiniteElement.refSimplex 3).points 3) := fun S g hg u ↦ by
    let Ac := (FiniteElement.simplexChart S).toContinuousAffineEquiv.toContinuousAffineMap
    have hfd : fderiv ℝ (g ∘ FiniteElement.simplexChart S) u =
        (fderiv ℝ g (FiniteElement.simplexChart S u)).comp Ac.contLinear :=
      (((FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg).1
        (FiniteElement.simplexChart S u)).hasFDerivAt.comp u Ac.hasFDerivAt).fderiv
    have hvec : Ac.contLinear (u - (FiniteElement.refSimplex 3).points 3) =
        FiniteElement.simplexChart S u - S.points 3 := by
      change (FiniteElement.simplexChart S).linear (u - (FiniteElement.refSimplex 3).points 3) = _
      have hv := (FiniteElement.simplexChart S).map_vadd
        ((FiniteElement.refSimplex 3).points 3) (u - (FiniteElement.refSimplex 3).points 3)
      simp only [vadd_eq_add, sub_add_cancel, FiniteElement.simplexChart_apply_vertex] at hv
      rw [hv, add_sub_cancel_right]
    rw [hfd, ContinuousLinearMap.comp_apply, hvec]
  have hrad_T' := FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq T' 3 hθ_c1
  have hrad_ref :=
    FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq refTetraPaper 3 hq_c1
  rw [FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul T'] at hrad_T'
  rw [FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul refTetraPaper] at hrad_ref
  have hrad_int_eq :
      ∫ u in (FiniteElement.refSimplex 3).closedInterior,
        ((3 : ℝ) * (θ (ψ u)) ^ 2 + 2 * θ (ψ u) * fderiv ℝ θ (ψ u) (ψ u - T'.points 3)) =
      ∫ u in (FiniteElement.refSimplex 3).closedInterior,
        ((3 : ℝ) * (q (φ u)) ^ 2 +
          2 * q (φ u) * fderiv ℝ q (φ u) (φ u - refTetraPaper.points 3)) := by
    refine setIntegral_congr_fun
      (FiniteElement.isClosed_closedInterior (FiniteElement.refSimplex 3)).measurableSet
      fun u _ ↦ ?_
    have h1 : fderiv ℝ θ (ψ u) (ψ u - T'.points 3) =
        fderiv ℝ (θ ∘ ψ) u (u - (FiniteElement.refSimplex 3).points 3) := hchain T' θ hθ_mem u
    have h2 : fderiv ℝ q (φ u) (φ u - refTetraPaper.points 3) =
        fderiv ℝ (q ∘ φ) u (u - (FiniteElement.refSimplex 3).points 3) :=
      hchain refTetraPaper q hq_mem u
    have hqu : q (φ u) = θ (ψ u) := congrFun hq_comp u
    rw [h1, h2, hq_comp, hqu]
  let JT : ℝ := |LinearMap.det ψ.linear.toLinearMap|
  let Jref : ℝ := |LinearMap.det φ.linear.toLinearMap|
  have hJT_pos : 0 < JT := FiniteElement.abs_det_simplexChart_pos T'
  have hJref_pos : 0 < Jref := FiniteElement.abs_det_simplexChart_pos refTetraPaper
  have hface_scale : FiniteElement.simplexAltitude T' 3 *
        ∫ x in FiniteElement.simplexFace T' 3, (θ x) ^ 2 ∂μHE[2] =
      (JT / Jref) * (FiniteElement.simplexAltitude refTetraPaper 3 *
        ∫ y in FiniteElement.simplexFace refTetraPaper 3, (q y) ^ 2 ∂μHE[2]) := by
    rw [hrad_T', hrad_ref]
    change JT * (∫ u in (FiniteElement.refSimplex 3).closedInterior,
        ((3 : ℝ) * (θ (ψ u)) ^ 2 + 2 * θ (ψ u) * fderiv ℝ θ (ψ u) (ψ u - T'.points 3))) =
      (JT / Jref) * (Jref * ∫ u in (FiniteElement.refSimplex 3).closedInterior,
        ((3 : ℝ) * (q (φ u)) ^ 2 +
          2 * q (φ u) * fderiv ℝ q (φ u) (φ u - refTetraPaper.points 3)))
    rw [hrad_int_eq]; field_simp [hJref_pos.ne']
  have hvol_scale : ∫ x in T'.closedInterior, (θ x) ^ 2 =
      (JT / Jref) * ∫ y in refTetraPaper.closedInterior, (q y) ^ 2 := by
    rw [FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul T',
      FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul refTetraPaper]
    change JT * ∫ u in (FiniteElement.refSimplex 3).closedInterior, (θ (ψ u)) ^ 2 =
      (JT / Jref) * (Jref * ∫ u in (FiniteElement.refSimplex 3).closedInterior, (q (φ u)) ^ 2)
    rw [show (fun u ↦ (q (φ u)) ^ 2) = fun u ↦ (θ (ψ u)) ^ 2 by
      ext u; exact congrArg (· ^ 2) (congrFun hq_comp u)]
    field_simp [hJref_pos.ne']
  set Cref : ℝ := ((p : ℝ) - n) * ((p : ℝ) + n + 4) / 2
  have href_bound : ∫ y in FiniteElement.simplexFace refTetraPaper 3, (q y) ^ 2 ∂μHE[2] ≤
      Cref * ∫ y in refTetraPaper.closedInterior, (q y) ^ 2 := by
    rw [setIntegral_simplexFace_refTetraPaper_sq hq_c1]
    exact tetrahedron_inverse_trace_ref p hn hnp hξ_hat_mem
  have halt_pos : 0 < FiniteElement.simplexAltitude T' 3 := FiniteElement.simplexAltitude_pos T' 3
  have hratio : 3 * (FiniteElement.simplexAltitude T' 3)⁻¹ =
      (T.faceOpposite ℓ).volume / T.volume := by
    rw [halt_eq, inv_simplexAltitude_eq T ℓ]; push_cast
    field_simp [(Affine.Simplex.volume_pos T).ne']
  have hmain : FiniteElement.simplexAltitude T' 3 *
        ∫ x in FiniteElement.simplexFace T' 3, (θ x) ^ 2 ∂μHE[2] ≤
      2 * Cref * ∫ x in T'.closedInterior, (θ x) ^ 2 := by
    rw [hface_scale, hvol_scale, simplexAltitude_refTetraPaper_three]
    calc (JT / Jref) *
          (2 * ∫ y in FiniteElement.simplexFace refTetraPaper 3, (q y) ^ 2 ∂μHE[2])
        ≤ (JT / Jref) * (2 * (Cref * ∫ y in refTetraPaper.closedInterior, (q y) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left href_bound zero_le_two)
            (div_nonneg hJT_pos.le hJref_pos.le)
      _ = 2 * Cref * ((JT / Jref) * ∫ y in refTetraPaper.closedInterior, (q y) ^ 2) := by ring
  have hdiv := mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr halt_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ halt_pos.ne', one_mul] at hdiv
  calc ∫ x in FiniteElement.simplexFace T' 3, (ξ x - l2ProjSimplex T' n ξ x) ^ 2 ∂μHE[2]
      ≤ (FiniteElement.simplexAltitude T' 3)⁻¹ *
          (2 * Cref * ∫ x in T'.closedInterior, (θ x) ^ 2) := hdiv
    _ = ((p : ℝ) - n) * ((p : ℝ) + n + 4) / 3 * (3 * (FiniteElement.simplexAltitude T' 3)⁻¹) *
          ∫ x in T'.closedInterior, (θ x) ^ 2 := by dsimp only [Cref]; ring
    _ = ((p : ℝ) - n) * ((p : ℝ) + n + 4) / 3 * ((T.faceOpposite ℓ).volume / T.volume) *
          ∫ x in T'.closedInterior, (ξ x - l2ProjSimplex T' n ξ x) ^ 2 := by rw [hratio]; rfl

end ScalingAndMainTheorem3D

end Papers.arxiv_2512_14570
