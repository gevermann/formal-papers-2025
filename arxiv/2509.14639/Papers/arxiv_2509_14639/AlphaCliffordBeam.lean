module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Beals, Jacek Szmigielski, "A
   generalization of the beam problem: Connection to multi-component Camassa-Holm dynamics",
   arXiv:2509.14639 (v1), https://arxiv.org/abs/2509.14639. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14639.CliffordBeam

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Infinite-Interval `α`-Clifford Matrix String and 2-Component Camassa–Holm System

This module formalizes Subsection 2.3 of Beals and Szmigielski (`arXiv:2509.14639v1`) on the
infinite interval `(-∞, ∞)`:

1. **Infinite-interval `α`-Clifford matrix string deformation (Theorem 2.16)**:
   `alphaCliffordBeam_infiniteInterval` proves the `α`-zero-curvature compatibility equivalence and
   deformation flow identity for `b(x; λ) = u(x) + λ⁻¹ e_0`, `a(x) = e_0 v(x)` (`v ∈ V`), and
   `v_x = -2 P_V \vec{M}`, `u_{xxx} - 4 α u_x = 2 m_{0,x} ε_0`.
2. **Minkowski `α = 1` two-component Camassa–Holm specialization (Example 2.17)**:
   `alphaCliffordBeam_minkowski_example` reduces the `2`-dimensional Minkowski `(1, -1)` system
   with `m = m₀ + m₁`, `n = m₀ - m₁` to `m_t = L_m u - v m`, `n_t = L_n u + v n`,
   `u_{xxx} - 4 u_x = (m + n)_x`, `v_x = n - m`.
3. **Non-trivial constraint realization (`exists_alphaCliffordBeam_constraints`)**:
   Constructs a nontrivial compactly supported smooth profile `(u, m, v)` satisfying all
   infinite-interval `α`-Clifford beam constraints for any `α : ℝ`.

## Main declarations

* `alphaCliffordBeam_infiniteInterval` (Theorem 2.16)
* `alphaCliffordBeam_minkowski_example` (Example 2.17)
* `exists_alphaCliffordBeam_constraints`

## Source correspondence

* Subsection 2.3 (`\eqref{eq:alphaEB}`–`\eqref{eq:Vconstraints line}`):
  `alphaCliffordBeam_infiniteInterval` (Theorem 2.16), `exists_alphaCliffordBeam_constraints`.
* Subsection 2.3, Example 2.17: `alphaCliffordBeam_minkowski_example`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_14639

open Filter Topology
open scoped Matrix
open scoped Papers.arxiv_2509_14639

/-! ### Infinite-Interval `α`-Clifford Matrix String and 2-Component Camassa–Holm System -/

section InfiniteIntervalAlphaBeam

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {B : LinearMap.BilinForm ℝ W} {n : ℕ} (F : CliffordOrthonormalFrame B (n + 1))

/-- Infinite-interval `α`-Clifford matrix string deformation theorem (`C = e_0`, `b_{-1} = e_0`):
verifies the `α`-zero-curvature compatibility equations for
`b(x; λ) = u(x) + λ⁻¹ e_0` and `a(x) = e_0 v(x)`, establishes equivalence with the constraints
`v_x = -2 P_V \vec{M}` and `u_{xxx} - 4 α u_x = 2 m_{0,x} ε_0` and evolution equation
`M_t = L_M u + B(M_W, v_W) e_0 - B(M_W, e_0) v_cl` (equivalently
`\vec{M}_t = L_{\vec{M}} u + A S \vec{M}`), and applies `alpha_zeroCurvature_of_compat`. -/
theorem alphaCliffordBeam_infiniteInterval
    {u u' u'' u''' : ℝ → ℝ} {m m' : ℝ → Fin (n + 1) → ℝ} {v v' : ℝ → Fin n → ℝ}
    {m_t : Fin (n + 1) → ℝ} {alpha lam x : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hx : x ∈ s) (hlam : lam ≠ 0)
    (hu₁ : ∀ y ∈ s, HasDerivAt u (u' y) y) (hu₂ : ∀ y ∈ s, HasDerivAt u' (u'' y) y)
    (hu₃ : HasDerivAt u'' (u''' x) x) (hm₁ : HasDerivAt m (m' x) x)
    (hv₁ : ∀ y ∈ s, HasDerivAt v (v' y) y) :
    let e₀ : CliffordAlgebra B.toQuadraticMap := CliffordAlgebra.ι B.toQuadraticMap (F.basis 0)
    let M : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ cliffordVec F (m y)
    let v_cl : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ cliffordVec F (Fin.cons 0 (v y))
    let b : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap) + lam⁻¹ • e₀
    let a : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ e₀ * v_cl y
    let a' : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun y ↦ e₀ * cliffordVec F (Fin.cons 0 (v' y))
    (∀ y ∈ s, a' y + lam • (b y * M y - M y * b y) = 0 ↔
      v' y = (-2 : ℝ) • Fin.tail (m y)) ∧
    ((lam • cliffordVec F m_t = -(1 / 2 : ℝ) • (u''' x • (1 : CliffordAlgebra B.toQuadraticMap)) +
        (2 * alpha) • (u' x • (1 : CliffordAlgebra B.toQuadraticMap)) +
        (lam / 2) • (deriv (fun y ↦ M y * b y + b y * M y) x +
          M x * (u' x • (1 : CliffordAlgebra B.toQuadraticMap)) +
          (u' x • (1 : CliffordAlgebra B.toQuadraticMap)) * M x +
          (a x * M x - M x * a x))) ↔
      (u''' x - 4 * alpha * u' x = 2 * m' x 0 * F.sign 0 ∧
        m_t = vecChSymmOp m u x + skewBorderMat (v x) *ᵥ (Matrix.diagonal F.sign *ᵥ m x) ∧
        cliffordVec F m_t =
          chSymmOp M (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x +
            B (F.basis.equivFun.symm (m x)) (F.basis.equivFun.symm (Fin.cons 0 (v x))) • e₀ -
            B (F.basis.equivFun.symm (m x)) (F.basis 0) • v_cl x)) ∧
    (∀ {φ φ' : ℝ → CliffordAlgebra B.toQuadraticMap},
      (∀ y ∈ s, HasDerivAt φ (φ' y) y) →
      (∀ y ∈ s, HasDerivAt φ' ((alpha • 1 + lam • M y) * φ y) y) →
      (∀ y ∈ s, v' y = (-2 : ℝ) • Fin.tail (m y)) →
      u''' x - 4 * alpha * u' x = 2 * m' x 0 * F.sign 0 →
      m_t = vecChSymmOp m u x + skewBorderMat (v x) *ᵥ (Matrix.diagonal F.sign *ᵥ m x) →
      deriv (deriv (deformFlow a b φ)) x =
        (alpha • 1 + lam • M x) * deformFlow a b φ x + lam • (cliffordVec F m_t * φ x)) := by
  intro e₀ M v_cl b a a'
  have hxs : s ∈ 𝓝 x := hs.mem_nhds hx
  obtain ⟨hM₁, hb₁, hb₂, hb₃, ha₁, hcompat₂_iff, hcompat₁_iff⟩ :=
    general_cliffordBeam_compat F m_t (alpha := alpha) hxs hlam
      (fun y _ ↦ hasDerivAt_const y (1 : ℝ)) (fun y _ ↦ hasDerivAt_const y (0 : ℝ))
      (hasDerivAt_const x (0 : ℝ)) hu₁ hu₂ hu₃ hm₁
      (fun y hy ↦ hasDerivAt_skewBorderMat (hv₁ y hy))
      (fun y _ ↦ skewBorderMat_transpose (v y)) (by simp) (c := Pi.single 0 1)
  have ha_eq : a = fun y ↦ cliffordBivec F (skewBorderMat (v y)) :=
    funext fun y ↦ (cliffordBivec_skewBorderMat F (v y)).symm
  have ha'_eq : a' = fun y ↦ cliffordBivec F (skewBorderMat (v' y)) :=
    funext fun y ↦ (cliffordBivec_skewBorderMat F (v' y)).symm
  have hb_eq : b = fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap) +
      (lam⁻¹ * (1 : ℝ)) • cliffordVec F (Pi.single 0 1) :=
    funext fun y ↦ by simp [b, e₀]
  have hcomm_e0v : (1 / 2 : ℝ) • (a x * M x - M x * a x) =
      B (F.basis.equivFun.symm (m x)) (F.basis.equivFun.symm (Fin.cons 0 (v x))) • e₀ -
        B (F.basis.equivFun.symm (m x)) (F.basis 0) • v_cl x :=
    cliffordVec_e0_v_comm_vec F (v x) (m x)
  have hevol_equiv :
      (cliffordVec F m_t =
        chSymmOp M (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x +
          (1 / 2 : ℝ) • (a x * M x - M x * a x)) ↔
      (m_t = vecChSymmOp m u x + skewBorderMat (v x) *ᵥ (Matrix.diagonal F.sign *ᵥ m x) ∧
        cliffordVec F m_t =
          chSymmOp M (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x +
            B (F.basis.equivFun.symm (m x)) (F.basis.equivFun.symm (Fin.cons 0 (v x))) • e₀ -
            B (F.basis.equivFun.symm (m x)) (F.basis 0) • v_cl x) := by
    have ha_x : a x = cliffordBivec F (skewBorderMat (v x)) :=
      (cliffordBivec_skewBorderMat F (v x)).symm
    have hvec_cliff :
        chSymmOp M (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x +
          (1 / 2 : ℝ) • (a x * M x - M x * a x) =
        cliffordVec F (vecChSymmOp m u x +
          skewBorderMat (v x) *ᵥ (Matrix.diagonal F.sign *ᵥ m x)) := by
      dsimp only [M]
      rw [map_add, cliffordVec_vecChSymmOp F hm₁ (hu₁ x hx), ha_x,
        cliffordBivec_comm_vec_eq F (skewBorderMat (v x)) (skewBorderMat_transpose (v x)) (m x),
        smul_smul]; norm_num
    rw [hvec_cliff, cliffordVec_inj]
    exact ⟨fun h ↦ ⟨h, by rw [h, ← hvec_cliff, hcomm_e0v, ← add_sub_assoc]⟩, fun ⟨h, _⟩ ↦ h⟩
  have hinner0 : 2 * frameInner F (vecChSymmOp m (fun _ ↦ 1) x) (Pi.single 0 1) =
      2 * m' x 0 * F.sign 0 := by
    rw [frameInner_def]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, vecChSymmOp_apply hm₁ (hasDerivAt_const x 1) 0, chSymmOp_const_one]
    rw [(hasDerivAt_pi.mp hm₁ 0).deriv]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro y hy; rw [ha'_eq, hb_eq, hcompat₂_iff y hy]
    simpa using skewBorderMat_constraint_iff (v' y) (m y) 1
  · have h0 : (lam⁻¹ * (0 : ℝ)) = 0 := by ring
    rw [ha_eq, hb_eq]
    dsimp only
    simp only [h0, zero_smul, add_zero] at hcompat₁_iff
    rw [ha_eq] at hevol_equiv
    dsimp only [M] at hevol_equiv
    rw [hcompat₁_iff, hinner0, hevol_equiv]
  · intro φ φ' hφ₁ hφ₂ hv_eq hu_eq hm_t_eq
    have ha₂ : HasDerivAt (fun y ↦ cliffordBivec F (skewBorderMat (v' y)))
        (cliffordBivec F (skewBorderMat ((-2 : ℝ) • Fin.tail (m' x)))) x := by
      simp_rw [cliffordBivec_apply]
      refine HasDerivAt.fun_sum fun μ _ ↦ HasDerivAt.fun_sum fun ν _ ↦ HasDerivAt.smul_const ?_ _
      have hsub : HasDerivAt (fun y ↦ skewBorderMat ((-2 : ℝ) • Fin.tail (m y)) μ ν)
          (skewBorderMat ((-2 : ℝ) • Fin.tail (m' x)) μ ν) x := by
        refine Fin.cases ?_ ?_ μ <;> refine Fin.cases ?_ ?_ ν
        · simpa using hasDerivAt_const x (0 : ℝ)
        · intro j
          exact ((hasDerivAt_pi.mp hm₁ j.succ).const_mul (-2 : ℝ)).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem univ_mem fun y _ ↦ by simp [Fin.tail])
        · intro i
          exact ((hasDerivAt_pi.mp hm₁ i.succ).const_mul (-2 : ℝ)).neg.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem univ_mem fun y _ ↦ by simp [Fin.tail])
        · intro i j; simpa using hasDerivAt_const x (0 : ℝ)
      exact hsub.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hxs fun y hy ↦ by rw [hv_eq y hy])
    have hcompat₂ : ∀ y ∈ s,
        cliffordBivec F (skewBorderMat (v' y)) +
          lam • ((u y • (1 : CliffordAlgebra B.toQuadraticMap) +
            (lam⁻¹ * (1 : ℝ)) • cliffordVec F (Pi.single 0 1)) * M y -
          M y * (u y • (1 : CliffordAlgebra B.toQuadraticMap) +
            (lam⁻¹ * (1 : ℝ)) • cliffordVec F (Pi.single 0 1))) = 0 := fun y hy ↦ by
      rw [hcompat₂_iff y hy]
      have hv' : v' y = (-2 * (1 : ℝ)) • Fin.tail (m y) := by simpa using hv_eq y hy
      exact (skewBorderMat_constraint_iff (v' y) (m y) 1).mpr hv'
    have hcompat₁ :
        lam • cliffordVec F m_t =
          -(1 / 2 : ℝ) • ((fun y ↦ u''' y • (1 : CliffordAlgebra B.toQuadraticMap)) x) +
          (2 * alpha) • ((fun y ↦ u' y • (1 : CliffordAlgebra B.toQuadraticMap) +
            (lam⁻¹ * (0 : ℝ)) • cliffordVec F (Pi.single 0 1)) x) +
          (lam / 2) • (deriv (fun y ↦ M y *
              (u y • (1 : CliffordAlgebra B.toQuadraticMap) +
                (lam⁻¹ * (1 : ℝ)) • cliffordVec F (Pi.single 0 1)) +
              (u y • (1 : CliffordAlgebra B.toQuadraticMap) +
                (lam⁻¹ * (1 : ℝ)) • cliffordVec F (Pi.single 0 1)) * M y) x +
            M x * ((fun y ↦ u' y • (1 : CliffordAlgebra B.toQuadraticMap) +
              (lam⁻¹ * (0 : ℝ)) • cliffordVec F (Pi.single 0 1)) x) +
            ((fun y ↦ u' y • (1 : CliffordAlgebra B.toQuadraticMap) +
              (lam⁻¹ * (0 : ℝ)) • cliffordVec F (Pi.single 0 1)) x) * M x +
            (cliffordBivec F (skewBorderMat (v x)) * M x -
              M x * cliffordBivec F (skewBorderMat (v x)))) := by
      have h1 := hcompat₁_iff.mpr ⟨by rw [hinner0]; exact hu_eq, ?_⟩
      · have h0 : (lam⁻¹ * (0 : ℝ)) = 0 := by ring
        simpa only [h0, zero_smul, add_zero] using h1
      · rw [hm_t_eq, map_add, cliffordVec_vecChSymmOp F hm₁ (hu₁ x hx),
          cliffordBivec_comm_vec_eq F (skewBorderMat (v x)) (skewBorderMat_transpose (v x)) (m x),
          smul_smul]; norm_num
    rw [ha_eq, hb_eq]
    exact alpha_zeroCurvature_of_compat
      (M' := fun _ ↦ cliffordVec F (m' x))
      (b''' := fun y ↦ u''' y • (1 : CliffordAlgebra B.toQuadraticMap))
      (a'' := fun _ ↦ cliffordBivec F (skewBorderMat ((-2 : ℝ) • Fin.tail (m' x))))
      hxs hM₁ hb₁ hb₂ hb₃ ha₁ ha₂ hφ₁ hφ₂ hcompat₂ hcompat₁

end InfiniteIntervalAlphaBeam

/-- General two-dimensional infinite-interval `α`-Clifford matrix string system over an
arbitrary `2`-dimensional orthonormal frame `F` with signs `(ε₀, ε₁)` and arbitrary `α : ℝ`:
`m_{0,t} = (m₀ u)_x + u_x m₀ + v ε₁ m₁`, `m_{1,t} = (m₁ u)_x + u_x m₁ - v ε₀ m₀`,
`v_x = -2 m₁`, `u_{xxx} - 4 α u_x = 2 m_{0,x} ε₀`, and `α`-zero-curvature Lax compatibility. -/
theorem alphaCliffordBeam_dim2_general
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {B : LinearMap.BilinForm ℝ W} (F : CliffordOrthonormalFrame B 2)
    {m₀ m₁ u v u' u'' v' : ℝ → ℝ} {m₀' m₁' u''' m₀_t m₁_t alpha x : ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hx : x ∈ s)
    (hm₀ : HasDerivAt m₀ m₀' x) (hm₁ : HasDerivAt m₁ m₁' x)
    (hu₁ : ∀ y ∈ s, HasDerivAt u (u' y) y) (hu₂ : ∀ y ∈ s, HasDerivAt u' (u'' y) y)
    (hu₃ : HasDerivAt u'' u''' x) (hv : ∀ y ∈ s, HasDerivAt v (v' y) y) :
    let mVec : ℝ → Fin 2 → ℝ := fun y ↦ ![m₀ y, m₁ y]
    let vVec : ℝ → Fin 1 → ℝ := fun y ↦ ![v y]
    let S := Matrix.diagonal F.sign
    ((![m₀_t, m₁_t] = vecChSymmOp mVec u x +
        skewBorderMat (vVec x) *ᵥ (S *ᵥ mVec x) ∧
      (∀ y ∈ s, (fun _ : Fin 1 ↦ v' y) = (-2 : ℝ) • Fin.tail (mVec y)) ∧
      u''' - 4 * alpha * u' x = 2 * m₀' * F.sign 0) ↔
     (m₀_t = chSymmOp m₀ u x + v x * F.sign 1 * m₁ x ∧
      m₁_t = chSymmOp m₁ u x - v x * F.sign 0 * m₀ x ∧
      (∀ y ∈ s, v' y = -2 * m₁ y) ∧
      u''' - 4 * alpha * u' x = 2 * m₀' * F.sign 0)) ∧
    (∀ {lam : ℝ} {φ φ' : ℝ → CliffordAlgebra B.toQuadraticMap},
      lam ≠ 0 → (∀ y ∈ s, HasDerivAt φ (φ' y) y) →
      (∀ y ∈ s, HasDerivAt φ'
        ((alpha • 1 + lam • cliffordVec F (mVec y)) * φ y) y) →
      m₀_t = chSymmOp m₀ u x + v x * F.sign 1 * m₁ x →
      m₁_t = chSymmOp m₁ u x - v x * F.sign 0 * m₀ x →
      (∀ y ∈ s, v' y = -2 * m₁ y) →
      u''' - 4 * alpha * u' x = 2 * m₀' * F.sign 0 →
      let e₀ : CliffordAlgebra B.toQuadraticMap :=
        CliffordAlgebra.ι B.toQuadraticMap (F.basis 0)
      let b : ℝ → CliffordAlgebra B.toQuadraticMap :=
        fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap) + lam⁻¹ • e₀
      let a : ℝ → CliffordAlgebra B.toQuadraticMap :=
        fun y ↦ e₀ * cliffordVec F (Fin.cons 0 (vVec y))
      deriv (deriv (deformFlow a b φ)) x =
        (alpha • 1 + lam • cliffordVec F (mVec x)) * deformFlow a b φ x +
          lam • (cliffordVec F ![m₀_t, m₁_t] * φ x)) := by
  intro mVec vVec S
  have hmVec : HasDerivAt mVec ![m₀', m₁'] x := hasDerivAt_pair_vec hm₀ hm₁
  have hux : HasDerivAt u (u' x) x := hu₁ x hx
  have hevol_iff :
      (![m₀_t, m₁_t] = vecChSymmOp mVec u x + skewBorderMat (vVec x) *ᵥ (S *ᵥ mVec x)) ↔
      (m₀_t = chSymmOp m₀ u x + v x * F.sign 1 * m₁ x ∧
       m₁_t = chSymmOp m₁ u x - v x * F.sign 0 * m₀ x) := by
    have hs00 : skewBorderMat (vVec x) 0 0 = 0 := rfl
    have hs01 : skewBorderMat (vVec x) 0 1 = v x := rfl
    have hs10 : skewBorderMat (vVec x) 1 0 = -v x := rfl
    have hs11 : skewBorderMat (vVec x) 1 1 = 0 := rfl
    have h0 : (vecChSymmOp mVec u x + skewBorderMat (vVec x) *ᵥ (S *ᵥ mVec x)) 0 =
        chSymmOp m₀ u x + v x * F.sign 1 * m₁ x := by
      rw [Pi.add_apply, vecChSymmOp_apply hmVec hux 0]
      have hm0_eq : (fun y ↦ mVec y 0) = m₀ := rfl
      rw [hm0_eq]
      simp only [Matrix.mulVec, dotProduct, S, mVec]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [hs00, hs01]; ring
    have h1 : (vecChSymmOp mVec u x + skewBorderMat (vVec x) *ᵥ (S *ᵥ mVec x)) 1 =
        chSymmOp m₁ u x - v x * F.sign 0 * m₀ x := by
      rw [Pi.add_apply, vecChSymmOp_apply hmVec hux 1]
      have hm1_eq : (fun y ↦ mVec y 1) = m₁ := rfl
      rw [hm1_eq]
      simp only [Matrix.mulVec, dotProduct, S, mVec]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [hs10, hs11]; ring
    rw [funext_iff, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
  have hv_iff :
      (∀ y ∈ s, (fun _ : Fin 1 ↦ v' y) = (-2 : ℝ) • Fin.tail (mVec y)) ↔
      (∀ y ∈ s, v' y = -2 * m₁ y) := by
    refine forall₂_congr fun y _ ↦ ?_
    rw [funext_iff, Fin.forall_fin_one]; simp [mVec]
  refine ⟨by rw [hevol_iff, hv_iff, and_assoc], ?_⟩
  intro lam φ φ' hlam hφ₁ hφ₂ hm0_eq hm1_eq hv_eq hu_eq
  have hv1 : ∀ y ∈ s, HasDerivAt vVec (fun _ : Fin 1 ↦ v' y) y := fun y hy ↦
    hasDerivAt_pi.mpr fun i ↦ by fin_cases i; exact hv y hy
  exact (alphaCliffordBeam_infiniteInterval F hs hx hlam
    hu₁ hu₂ hu₃ hmVec hv1 (m' := fun _ ↦ ![m₀', m₁']) (u''' := fun _ ↦ u''')).2.2
    hφ₁ hφ₂ (hv_iff.mpr hv_eq) hu_eq (hevol_iff.mpr ⟨hm0_eq, hm1_eq⟩)

/-- Two-component Camassa–Holm system on `(-∞, ∞)` obtained from the infinite-interval
`α`-Clifford matrix string with `α = 1`, `W = ℝ^2`, Minkowski signature `(1, -1)`, and
`m = m₀ + m₁`, `n = m₀ - m₁`:
`m_t = L_m u - v m`, `n_t = L_n u + v n`, `u_{xxx} - 4 u_x = L_{m+n} 1 = (m + n)_x`,
`v_x = n - m`. -/
theorem alphaCliffordBeam_minkowski_example
    {m₀ m₁ u v u' u'' v' : ℝ → ℝ} {m₀' m₁' u''' m₀_t m₁_t x : ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hx : x ∈ s)
    (hm₀ : HasDerivAt m₀ m₀' x) (hm₁ : HasDerivAt m₁ m₁' x)
    (hu₁ : ∀ y ∈ s, HasDerivAt u (u' y) y) (hu₂ : ∀ y ∈ s, HasDerivAt u' (u'' y) y)
    (hu₃ : HasDerivAt u'' u''' x) (hv : ∀ y ∈ s, HasDerivAt v (v' y) y) :
    let mVec : ℝ → Fin 2 → ℝ := fun y ↦ ![m₀ y, m₁ y]
    let vVec : ℝ → Fin 1 → ℝ := fun y ↦ ![v y]
    let m : ℝ → ℝ := fun y ↦ m₀ y + m₁ y
    let n : ℝ → ℝ := fun y ↦ m₀ y - m₁ y
    let S := Matrix.diagonal minkowskiFrame.sign
    ((![m₀_t, m₁_t] = vecChSymmOp mVec u x +
        skewBorderMat (vVec x) *ᵥ (S *ᵥ mVec x) ∧
      (∀ y ∈ s, (fun _ : Fin 1 ↦ v' y) = (-2 : ℝ) • Fin.tail (mVec y)) ∧
      u''' - 4 * 1 * u' x = 2 * m₀' * minkowskiFrame.sign 0) ↔
     (m₀_t + m₁_t = chSymmOp m u x - v x * m x ∧
      m₀_t - m₁_t = chSymmOp n u x + v x * n x ∧
      (∀ y ∈ s, v' y = n y - m y) ∧
      u''' - 4 * u' x = chSymmOp (fun y ↦ m y + n y) (fun _ ↦ 1) x ∧
      u''' - 4 * u' x = deriv (fun y ↦ m y + n y) x)) ∧
    (∀ {lam : ℝ} {φ φ' : ℝ → CliffordAlgebra minkowskiBilin.toQuadraticMap},
      lam ≠ 0 → (∀ y ∈ s, HasDerivAt φ (φ' y) y) →
      (∀ y ∈ s, HasDerivAt φ'
        (((1 : ℝ) • 1 + lam • cliffordVec minkowskiFrame (mVec y)) * φ y) y) →
      m₀_t + m₁_t = chSymmOp m u x - v x * m x →
      m₀_t - m₁_t = chSymmOp n u x + v x * n x →
      (∀ y ∈ s, v' y = n y - m y) →
      u''' - 4 * u' x = deriv (fun y ↦ m y + n y) x →
      let e₀ : CliffordAlgebra minkowskiBilin.toQuadraticMap :=
        CliffordAlgebra.ι minkowskiBilin.toQuadraticMap (minkowskiFrame.basis 0)
      let b : ℝ → CliffordAlgebra minkowskiBilin.toQuadraticMap :=
        fun y ↦ u y • (1 : CliffordAlgebra minkowskiBilin.toQuadraticMap) + lam⁻¹ • e₀
      let a : ℝ → CliffordAlgebra minkowskiBilin.toQuadraticMap :=
        fun y ↦ e₀ * cliffordVec minkowskiFrame (Fin.cons 0 (vVec y))
      deriv (deriv (deformFlow a b φ)) x =
        ((1 : ℝ) • 1 + lam • cliffordVec minkowskiFrame (mVec x)) * deformFlow a b φ x +
          lam • (cliffordVec minkowskiFrame ![m₀_t, m₁_t] * φ x)) := by
  intro mVec vVec m n S
  have hmVec : HasDerivAt mVec ![m₀', m₁'] x := hasDerivAt_pair_vec hm₀ hm₁
  have hux : HasDerivAt u (u' x) x := hu₁ x hx
  have hevol_iff := dim2_minkowski_vec_evol_iff (v_x := v x) (m₀_t := m₀_t) (m₁_t := m₁_t)
    hm₀ hm₁ hux
  have hv_iff :
      (∀ y ∈ s, (fun _ : Fin 1 ↦ v' y) = (-2 : ℝ) • Fin.tail (mVec y)) ↔
      (∀ y ∈ s, v' y = n y - m y) := by
    refine forall₂_congr fun y _ ↦ ?_
    rw [funext_iff, Fin.forall_fin_one]; simp [mVec, n, m]; ring_nf
  have hmn_deriv : deriv (fun y ↦ m y + n y) x = 2 * m₀' := by
    have hmn : (fun y ↦ m y + n y) = fun y ↦ 2 * m₀ y := funext fun y ↦ by simp [m, n]; ring
    rw [hmn, (hm₀.const_mul 2).deriv]
  have hu_iff :
      (u''' - 4 * 1 * u' x = 2 * m₀' * minkowskiFrame.sign 0) ↔
      (u''' - 4 * u' x = chSymmOp (fun y ↦ m y + n y) (fun _ ↦ 1) x ∧
        u''' - 4 * u' x = deriv (fun y ↦ m y + n y) x) := by
    rw [chSymmOp_const_one, hmn_deriv]
    have hs0 : minkowskiFrame.sign 0 = 1 := rfl
    rw [hs0]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨_, h⟩ ↦ by linarith⟩
  refine ⟨by rw [hevol_iff, hv_iff, hu_iff, and_assoc], ?_⟩
  intro lam φ φ' hlam hφ₁ hφ₂ hm_eq hn_eq hv_eq hu_eq
  have hv1 : ∀ y ∈ s, HasDerivAt vVec (fun _ : Fin 1 ↦ v' y) y := fun y hy ↦
    hasDerivAt_pi.mpr fun i ↦ by fin_cases i; exact hv y hy
  have hu_compat : u''' - 4 * 1 * u' x =
      2 * (![m₀', m₁'] : Fin 2 → ℝ) 0 * minkowskiFrame.sign 0 :=
    hu_iff.mpr ⟨by simpa [chSymmOp_const_one] using hu_eq, hu_eq⟩
  exact (alphaCliffordBeam_infiniteInterval minkowskiFrame hs hx hlam
    hu₁ hu₂ hu₃ hmVec hv1 (m' := fun _ ↦ ![m₀', m₁']) (u''' := fun _ ↦ u''')).2.2
    hφ₁ hφ₂ (hv_iff.mpr hv_eq) hu_compat (hevol_iff.mpr ⟨hm_eq, hn_eq⟩)

private noncomputable def alphaBump (x : ℝ) : ℝ :=
  expNegInvGlue (1 - x ^ 2)

private lemma alphaBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) alphaBump := by
  unfold alphaBump; fun_prop

private lemma alphaBump_pos {x : ℝ} (hx : |x| < 1) : 0 < alphaBump x :=
  expNegInvGlue.pos_of_pos (by have := abs_lt.mp hx; nlinarith)

private lemma alphaBump_supp {x : ℝ} (hx : |x| ≥ 1) : alphaBump x = 0 :=
  expNegInvGlue.zero_of_nonpos (by
    rcases le_abs.mp hx with h | h <;> nlinarith)

section AlphaConstraintExistence

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
  {B : LinearMap.BilinForm ℝ W} {n : ℕ} (F : CliffordOrthonormalFrame B (n + 1))

/-- Non-trivial constraint realization for the infinite-interval `α`-Clifford matrix string:
for any `alpha : ℝ` and any orthonormal frame `F` of dimension `n + 1`, there exist smooth
compactly supported `(u, m, v)` with `u ≠ 0` and `m ≠ 0` satisfying `v_x = -2 P_V \vec{M}` and
`u_{xxx} - 4 α u_x = 2 m_{0,x} ε_0` everywhere on `ℝ`. -/
theorem exists_alphaCliffordBeam_constraints (alpha : ℝ) :
    ∃ u u' u'' u''' : ℝ → ℝ, ∃ m m' : ℝ → Fin (n + 1) → ℝ, ∃ v v' : ℝ → Fin n → ℝ,
      u ≠ 0 ∧ m ≠ 0 ∧
      (∀ x : ℝ, HasDerivAt u (u' x) x) ∧
      (∀ x : ℝ, HasDerivAt u' (u'' x) x) ∧
      (∀ x : ℝ, HasDerivAt u'' (u''' x) x) ∧
      (∀ x : ℝ, HasDerivAt m (m' x) x) ∧
      (∀ x : ℝ, HasDerivAt v (v' x) x) ∧
      (∀ x : ℝ, v' x = (-2 : ℝ) • Fin.tail (m x)) ∧
      (∀ x : ℝ, u''' x - 4 * alpha * u' x = 2 * m' x 0 * F.sign 0) := by
  let u := alphaBump
  let u' := deriv u
  let u'' := deriv u'
  let u''' := deriv u''
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := alphaBump_contDiff
  have hu1 : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦
    (hu_cd.differentiable (by norm_num) x).hasDerivAt
  have hu'_cd : ContDiff ℝ (⊤ : ℕ∞) u' :=
    (contDiff_succ_iff_deriv.1
      (by simpa using hu_cd : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) u)).2.2
  have hu2 : ∀ x : ℝ, HasDerivAt u' (u'' x) x := fun x ↦
    (hu'_cd.differentiable (by norm_num) x).hasDerivAt
  have hu''_cd : ContDiff ℝ (⊤ : ℕ∞) u'' :=
    (contDiff_succ_iff_deriv.1
      (by simpa using hu'_cd : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) u')).2.2
  have hu3 : ∀ x : ℝ, HasDerivAt u'' (u''' x) x := fun x ↦
    (hu''_cd.differentiable (by norm_num) x).hasDerivAt
  let m₀ : ℝ → ℝ := fun x ↦ (F.sign 0 / 2) * (u'' x - 4 * alpha * u x)
  let m₀' : ℝ → ℝ := fun x ↦ (F.sign 0 / 2) * (u''' x - 4 * alpha * u' x)
  have hm0_d : ∀ x : ℝ, HasDerivAt m₀ (m₀' x) x := fun x ↦
    ((hu3 x).sub ((hu1 x).const_mul (4 * alpha))).const_mul (F.sign 0 / 2)
  let m : ℝ → Fin (n + 1) → ℝ := fun x ↦ Fin.cons (m₀ x) (fun _ ↦ 0)
  let m' : ℝ → Fin (n + 1) → ℝ := fun x ↦ Fin.cons (m₀' x) (fun _ ↦ 0)
  have hm_d : ∀ x : ℝ, HasDerivAt m (m' x) x := fun x ↦ by
    rw [hasDerivAt_pi]
    intro μ
    refine Fin.cases ?_ ?_ μ
    · simpa [m, m'] using hm0_d x
    · intro i; simpa [m, m'] using hasDerivAt_const x (0 : ℝ)
  have hu_ne : u ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp only [Pi.zero_apply] at h0
    have hp : 0 < u 0 := alphaBump_pos (by norm_num)
    linarith
  have hm_ne : m ≠ 0 := by
    intro hm0
    have h0 : ∀ x : ℝ, u'' x - 4 * alpha * u x = 0 := fun x ↦ by
      have hx0 := congrFun (congrFun hm0 x) 0
      simp only [m, Fin.cons_zero, Pi.zero_apply] at hx0
      have hdiv : F.sign 0 / 2 ≠ 0 := div_ne_zero (F.sign_ne_zero 0) (by norm_num)
      exact (mul_eq_zero.mp hx0).resolve_left hdiv
    set C : ℝ := 1 + 4 * |alpha|
    have hC : 0 ≤ C := by positivity
    let E : ℝ → ℝ := fun x ↦ (u x ^ 2 + u' x ^ 2) * Real.exp (-2 * C * x)
    have hE_deriv : ∀ x : ℝ, u'' x = 4 * alpha * u x →
        2 * u x * u' x + 2 * u' x * u'' x ≤ 2 * C * (u x ^ 2 + u' x ^ 2) := fun x huxx ↦ by
      rw [huxx]
      have h1 : 2 * u x * u' x + 2 * u' x * (4 * alpha * u x) = (2 + 8 * alpha) * (u x * u' x) := by
        ring
      have habs : |2 + 8 * alpha| ≤ 2 * C := by
        calc |2 + 8 * alpha| ≤ |2| + |8 * alpha| := abs_add_le _ _
          _ = 2 + 8 * |alpha| := by rw [abs_mul]; norm_num
          _ = 2 * C := by simp [C]; ring
      have huv : 2 * |u x * u' x| ≤ u x ^ 2 + u' x ^ 2 := by
        have hsq : 0 ≤ (|u x| - |u' x|) ^ 2 := sq_nonneg _
        rw [abs_mul]
        nlinarith [sq_abs (u x), sq_abs (u' x)]
      calc 2 * u x * u' x + 2 * u' x * (4 * alpha * u x)
          = (2 + 8 * alpha) * (u x * u' x) := h1
        _ ≤ |2 + 8 * alpha| * |u x * u' x| := le_trans (le_abs_self _) (by rw [abs_mul])
        _ ≤ (2 * C) * |u x * u' x| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
        _ = C * (2 * |u x * u' x|) := by ring
        _ ≤ C * (u x ^ 2 + u' x ^ 2) := mul_le_mul_of_nonneg_left huv hC
        _ ≤ 2 * C * (u x ^ 2 + u' x ^ 2) := by
          nlinarith [sq_nonneg (u x), sq_nonneg (u' x)]
    have hEd : ∀ x : ℝ, HasDerivAt E
        (((2 * u x * u' x + 2 * u' x * u'' x) - 2 * C * (u x ^ 2 + u' x ^ 2)) *
          Real.exp (-2 * C * x)) x := fun x ↦ by
      have hd1 : HasDerivAt (fun y ↦ u y ^ 2 + u' y ^ 2) (2 * u x * u' x + 2 * u' x * u'' x) x :=
        (((hu1 x).pow 2).fun_add ((hu2 x).pow 2)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun y ↦ Real.exp (-2 * C * y)) (-2 * C * Real.exp (-2 * C * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-2 * C)).exp
      exact (hd1.mul hd2).congr_deriv (by ring)
    have hE_le : ∀ x ∈ Set.Icc (0 : ℝ) 2, E x ≤ E 0 := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · exact le_rfl
      · have hEc : Continuous E := continuous_iff_continuousAt.mpr fun y ↦ (hEd y).continuousAt
        obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope E
          (fun y ↦ ((2 * u y * u' y + 2 * u' y * u'' y) - 2 * C * (u y ^ 2 + u' y ^ 2)) *
            Real.exp (-2 * C * y)) hx_pos hEc.continuousOn (fun y _ ↦ hEd y)
        have hnp : ((2 * u ξ * u' ξ + 2 * u' ξ * u'' ξ) - 2 * C * (u ξ ^ 2 + u' ξ ^ 2)) *
            Real.exp (-2 * C * ξ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [hE_deriv ξ (sub_eq_zero.mp (h0 ξ))])
            (Real.exp_pos _).le
        rw [hslope] at hnp
        have hpos : 0 < x - 0 := sub_pos.mpr hx_pos
        have hnum : E x - E 0 ≤ 0 := by
          by_contra hgt
          push Not at hgt
          exact absurd (div_pos hgt hpos) (not_lt.mpr hnp)
        linarith
    have hu2_zero : u 2 = 0 := alphaBump_supp (by norm_num)
    have hu'2_zero : u' 2 = 0 := by
      have hz : HasDerivAt u 0 2 := (hasDerivAt_const 2 (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))
          fun y hy ↦ alphaBump_supp (le_abs.mpr (Or.inl hy.le)))
      exact (hu1 2).unique hz
    have hE2 : E 2 = 0 := by simp [E, hu2_zero, hu'2_zero]
    have hE0_nn : 0 ≤ E 0 := by
      simp only [E, mul_zero, Real.exp_zero, mul_one]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hE_rev : ∀ x ∈ Set.Icc (0 : ℝ) 2, E x ≤ E 2 := by
      intro x hx
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · exact le_rfl
      · let Er : ℝ → ℝ := fun y ↦ (u y ^ 2 + u' y ^ 2) * Real.exp (2 * C * y)
        have hErd : ∀ y : ℝ, HasDerivAt Er
            (((2 * u y * u' y + 2 * u' y * u'' y) + 2 * C * (u y ^ 2 + u' y ^ 2)) *
              Real.exp (2 * C * y)) y := fun y ↦ by
          have hd1 : HasDerivAt (fun z ↦ u z ^ 2 + u' z ^ 2)
              (2 * u y * u' y + 2 * u' y * u'' y) y :=
            (((hu1 y).pow 2).fun_add ((hu2 y).pow 2)).congr_deriv (by ring)
          have hd2 : HasDerivAt (fun z ↦ Real.exp (2 * C * z))
              (2 * C * Real.exp (2 * C * y)) y := by
            simpa [mul_comm] using ((hasDerivAt_id y).const_mul (2 * C)).exp
          exact (hd1.mul hd2).congr_deriv (by ring)
        have hErc : Continuous Er := continuous_iff_continuousAt.mpr fun y ↦ (hErd y).continuousAt
        have hEr_ge : Er x ≤ Er 2 := by
          obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope Er
            (fun y ↦ ((2 * u y * u' y + 2 * u' y * u'' y) + 2 * C * (u y ^ 2 + u' y ^ 2)) *
              Real.exp (2 * C * y)) hx_lt hErc.continuousOn (fun y _ ↦ hErd y)
          have hnn : 0 ≤ ((2 * u ξ * u' ξ + 2 * u' ξ * u'' ξ) + 2 * C * (u ξ ^ 2 + u' ξ ^ 2)) *
              Real.exp (2 * C * ξ) := by
            have hneg_le : -(2 * C * (u ξ ^ 2 + u' ξ ^ 2)) ≤ 2 * u ξ * u' ξ + 2 * u' ξ * u'' ξ := by
              rw [sub_eq_zero.mp (h0 ξ)]
              have h1 : 2 * u ξ * u' ξ + 2 * u' ξ * (4 * alpha * u ξ) =
                  (2 + 8 * alpha) * (u ξ * u' ξ) := by ring
              have habs : |2 + 8 * alpha| ≤ 2 * C := by
                calc |2 + 8 * alpha| ≤ |2| + |8 * alpha| := abs_add_le _ _
                  _ = 2 + 8 * |alpha| := by rw [abs_mul]; norm_num
                  _ = 2 * C := by simp [C]; ring
              have huv : 2 * |u ξ * u' ξ| ≤ u ξ ^ 2 + u' ξ ^ 2 := by
                have hsq : 0 ≤ (|u ξ| - |u' ξ|) ^ 2 := sq_nonneg _
                rw [abs_mul]
                nlinarith [sq_abs (u ξ), sq_abs (u' ξ)]
              have hbound : |2 * u ξ * u' ξ + 2 * u' ξ * (4 * alpha * u ξ)| ≤
                  2 * C * (u ξ ^ 2 + u' ξ ^ 2) := by
                rw [h1, abs_mul]
                calc |2 + 8 * alpha| * |u ξ * u' ξ| ≤ (2 * C) * |u ξ * u' ξ| :=
                      mul_le_mul_of_nonneg_right habs (abs_nonneg _)
                  _ = C * (2 * |u ξ * u' ξ|) := by ring
                  _ ≤ C * (u ξ ^ 2 + u' ξ ^ 2) := mul_le_mul_of_nonneg_left huv hC
                  _ ≤ 2 * C * (u ξ ^ 2 + u' ξ ^ 2) := by
                      nlinarith [sq_nonneg (u ξ), sq_nonneg (u' ξ)]
              exact neg_le_of_abs_le hbound
            exact mul_nonneg (by linarith) (Real.exp_pos _).le
          rw [hslope] at hnn
          have hpos : 0 < 2 - x := sub_pos.mpr hx_lt
          have hnum : 0 ≤ Er 2 - Er x := by
            by_contra hlt
            push Not at hlt
            exact absurd (div_neg_of_neg_of_pos hlt hpos) (not_lt.mpr hnn)
          linarith
        have hEr2 : Er 2 = 0 := by simp [Er, hu2_zero, hu'2_zero]
        have hErx_nn : 0 ≤ Er x :=
          mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le
        have hErx_zero : Er x = 0 := le_antisymm (hEr_ge.trans hEr2.le) hErx_nn
        have hsum_zero : u x ^ 2 + u' x ^ 2 = 0 :=
          (mul_eq_zero.mp hErx_zero).resolve_right (Real.exp_ne_zero _)
        simp only [E, hsum_zero, zero_mul, hE2, le_rfl]
    have hE0_le : E 0 ≤ E 2 := hE_rev 0 ⟨le_rfl, by norm_num⟩
    rw [hE2] at hE0_le
    have hE0_zero : E 0 = 0 := le_antisymm hE0_le hE0_nn
    have hu0_sq : u 0 ^ 2 = 0 := by
      have hsum : u 0 ^ 2 + u' 0 ^ 2 = 0 := by simpa [E] using hE0_zero
      linarith [sq_nonneg (u 0), sq_nonneg (u' 0)]
    have hp : 0 < u 0 := alphaBump_pos (by norm_num)
    exact absurd (sq_eq_zero_iff.mp hu0_sq) hp.ne'
  refine ⟨u, u', u'', u''', m, m', fun _ _ ↦ 0, fun _ _ ↦ 0,
    hu_ne, hm_ne, hu1, hu2, hu3, hm_d, fun x ↦ hasDerivAt_const x _, ?_, ?_⟩
  · intro x; ext j; simp [m]
  · intro x
    change u''' x - 4 * alpha * u' x = 2 * m₀' x * F.sign 0
    dsimp only [m₀']
    have hsq : F.sign 0 * F.sign 0 = 1 := F.sign_sq 0
    calc u''' x - 4 * alpha * u' x
        = (u''' x - 4 * alpha * u' x) * (F.sign 0 * F.sign 0) := by rw [hsq, mul_one]
      _ = 2 * ((F.sign 0 / 2) * (u''' x - 4 * alpha * u' x)) * F.sign 0 := by ring

end AlphaConstraintExistence

end Papers.arxiv_2509_14639
