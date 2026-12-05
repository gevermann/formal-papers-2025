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

public import Papers.arxiv_2509_14639.CliffordOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Finite-Interval Clifford Beam Deformation and `O(W)`-Invariance

This module formalizes Subsection 2.1 of Beals and Szmigielski (`arXiv:2509.14639v1`) on the
finite interval `[-1, 1]`:

1. **Parabolic weight `β(x) = 1 - x^2`**:
   `beamBeta`, `hasDerivAt_beamBeta`, `hasDerivAt_beamBeta_deriv`,
   `hasDerivAt_beamBeta_second_deriv`, `cliffordBeam_bNeg1_boundary` (Dirichlet boundary
   preservation at `x = ±1`), and `cliffordBeam_bNeg1_third_deriv` (`b_{-1,xxx} = 0`).
2. **Clifford matrix string deformation on `[-1, 1]` (Theorem 2.5)**:
   `cliffordBeam_evol_tfae`, `cliffordBeam_evol_iff_comp`, `cliffordBeam_evol_iff_vec`,
   `cliffordBeam_finiteInterval_zeroCurvature`, and `exists_cliffordBeam_constraints` (existence
   and non-trivial realization of the `[-1, 1]` Dirichlet beam constraints).
3. **Orthogonal group `O(W)`-invariance (Theorem 2.6)**:
   `orthogonalMatrix`, `orthogonalMatrix_transpose_mul_diagonal_mul`, and
   `cliffordBeam_orthogonal_invariant`.
4. **Minkowski `(+, -)` example (Example 2.7) and `C = e_0` specialization (Theorem 2.8)**:
   `cliffordBeam_minkowski_example`, `skewBorderMat`, `cliffordBivec_skewBorderMat`,
   `cliffordVec_e0_v_comm_vec`, and `cliffordBeam_e0_finiteInterval`.

## Main declarations

* `beamBeta`, `hasDerivAt_beamBeta`, `hasDerivAt_beamBeta_deriv`,
  `hasDerivAt_beamBeta_second_deriv`, `cliffordBeam_bNeg1_boundary`,
  `cliffordBeam_bNeg1_third_deriv`
* `cliffordBeam_evol_tfae`, `cliffordBeam_evol_iff_comp`, `cliffordBeam_evol_iff_vec`
* `cliffordBeam_finiteInterval_zeroCurvature`, `exists_cliffordBeam_constraints`
* `orthogonalMatrix`, `orthogonalMatrix_transpose_mul_diagonal_mul`,
  `cliffordBeam_orthogonal_invariant`
* `skewBorderMat`, `cliffordBeam_minkowski_example`, `cliffordBivec_skewBorderMat`,
  `cliffordVec_e0_v_comm_vec`, `cliffordBeam_e0_finiteInterval`

## Source correspondence

* Subsection 2.1 (`\eqref{eq:EB}`–`\eqref{eq:Cliffbeamcomp}`): `beamBeta`,
  `cliffordBeam_bNeg1_boundary`, `cliffordBeam_bNeg1_third_deriv`, `cliffordBeam_evol_iff_comp`,
  `cliffordBeam_finiteInterval_zeroCurvature` (Theorem 2.5), `exists_cliffordBeam_constraints`.
* Subsection 2.1 (`\eqref{eq:VCliff}`–`\eqref{eq:Vconstraints1}`): `cliffordBeam_evol_iff_vec`,
  `orthogonalMatrix`, `orthogonalMatrix_transpose_mul_diagonal_mul`,
  `cliffordBeam_orthogonal_invariant` (Theorem 2.6).
* Subsection 2.1, Example 2.7: `cliffordBeam_minkowski_example`.
* Subsection 2.1 (`\eqref{eq:EBbis}`–`\eqref{eq:Vconstraints}`): `skewBorderMat`,
  `cliffordBeam_e0_finiteInterval` (Theorem 2.8).

## Formalization Notes

None. Note that in `\eqref{eq:VCliff}`, the source writes `(\vec{M}u)_x + (\vec{M})_x u` as a
typographical slip for `(\vec{M}u)_x + \vec{M} u_x`, matching the component formula
`\eqref{eq:Cliffbeamcomp}` and Examples 2.7 and 2.17; this formalization uses
`L_M f = (M f)_x + M f_x` throughout.
-/

@[expose] public section

namespace Papers.arxiv_2509_14639

open Filter Topology
open scoped Matrix
open scoped Papers.arxiv_2509_14639

/-! ### Finite-Interval Clifford Beam Deformation on `[-1, 1]` -/

/-- Parabolic weight `β(x) = 1 - x^2` for the finite-interval Clifford beam deformation on
`[-1, 1]`. -/
def beamBeta (x : ℝ) : ℝ :=
  1 - x ^ 2

@[simp] lemma beamBeta_neg_one : beamBeta (-1) = 0 := by norm_num [beamBeta]
@[simp] lemma beamBeta_one : beamBeta 1 = 0 := by norm_num [beamBeta]

/-- First derivative of `beamBeta`: `β'(x) = -2 x`. -/
theorem hasDerivAt_beamBeta (x : ℝ) : HasDerivAt beamBeta (-2 * x) x :=
  ((hasDerivAt_const x 1).sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)

/-- Second derivative of `beamBeta`: `β''(x) = -2`. -/
theorem hasDerivAt_beamBeta_deriv (x : ℝ) : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) x := by
  simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)

/-- Third derivative of `beamBeta`: `β'''(x) = 0`. -/
theorem hasDerivAt_beamBeta_second_deriv (x : ℝ) : HasDerivAt (fun _ : ℝ ↦ (-2 : ℝ)) 0 x :=
  hasDerivAt_const x (-2 : ℝ)

section FiniteIntervalBeam

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {B : LinearMap.BilinForm ℝ W} {d : ℕ} (F : CliffordOrthonormalFrame B d)

/-- Boundary vanishing of `b_{-1}(x) = β(x) C` at `x = ±1` and preservation of Dirichlet
boundary conditions under `deformFlow` when `u(±1) = 0`. -/
theorem cliffordBeam_bNeg1_boundary (c : Fin d → ℝ)
    {a : ℝ → CliffordAlgebra B.toQuadraticMap} {u : ℝ → ℝ}
    {φ : ℝ → CliffordAlgebra B.toQuadraticMap} {lam : ℝ}
    (hum : u (-1) = 0) (hup : u 1 = 0)
    (hφm : φ (-1) = 0) (hφp : φ 1 = 0) :
    let bNeg1 : ℝ → CliffordAlgebra B.toQuadraticMap := fun x ↦ beamBeta x • cliffordVec F c
    let b : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun x ↦ u x • (1 : CliffordAlgebra B.toQuadraticMap) + lam⁻¹ • bNeg1 x
    (bNeg1 (-1) = 0 ∧ bNeg1 1 = 0) ∧
    (deformFlow a b φ (-1) = 0 ∧ deformFlow a b φ 1 = 0) := by
  intro bNeg1 b
  have hbNeg1 : bNeg1 (-1) = 0 ∧ bNeg1 1 = 0 := by simp [bNeg1]
  refine ⟨hbNeg1, deformFlow_boundary_zero hφm hφp ?_ ?_⟩ <;> simp [b, hum, hup, hbNeg1]

/-- Vanishing of the third spatial derivative `b_{-1, xxx} = 0` for
`b_{-1}(x) = (1 - x^2) C`. -/
theorem cliffordBeam_bNeg1_third_deriv (c : Fin d → ℝ) (x : ℝ) :
    deriv (deriv (deriv (fun y ↦ beamBeta y • cliffordVec F c))) x = 0 := by
  have hd1 : (fun y : ℝ ↦ deriv (fun z : ℝ ↦ beamBeta z • cliffordVec F c) y) =
      fun y : ℝ ↦ (-2 * y) • cliffordVec F c := funext fun y ↦
    ((hasDerivAt_beamBeta y).smul_const (cliffordVec F c)).deriv
  have hd2 : (fun y : ℝ ↦ deriv (fun z : ℝ ↦ (-2 * z) • cliffordVec F c) y) =
      fun _ : ℝ ↦ (-2 : ℝ) • cliffordVec F c := funext fun y ↦
    ((hasDerivAt_beamBeta_deriv y).smul_const (cliffordVec F c)).deriv
  change deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ deriv (fun w : ℝ ↦
    beamBeta w • cliffordVec F c) z) y) x = 0
  rw [hd1, hd2, deriv_const]

/-- Three-way equivalence between the Clifford algebra evolution equation
`M_t = L_M u + (1 / 2)[a, M]`, the component ODEs
`m_{μ,t} = (m_μ u)_x + u_x m_μ + ∑ ν, a_{μν} ε_ν m_ν`, and the matrix-vector evolution
equation `\vec{M}_t = L_{\vec{M}} u + A S \vec{M}` where `S = Matrix.diagonal F.sign`. -/
theorem cliffordBeam_evol_tfae
    {m : ℝ → Fin d → ℝ} {u : ℝ → ℝ} {m' m_t : Fin d → ℝ} {u' x : ℝ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hAskew : Aᵀ = -A)
    (hm : HasDerivAt m m' x) (hu : HasDerivAt u u' x) :
    List.TFAE
      [cliffordVec F m_t =
          chSymmOp (fun y ↦ cliffordVec F (m y))
            (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x +
            (1 / 2 : ℝ) •
              (cliffordBivec F A * cliffordVec F (m x) -
                cliffordVec F (m x) * cliffordBivec F A),
       ∀ μ : Fin d,
          m_t μ = (deriv (fun y ↦ m y μ * u y) x + u' * m x μ) +
            ∑ ν : Fin d, A μ ν * F.sign ν * m x ν,
       m_t = vecChSymmOp m u x + A *ᵥ (Matrix.diagonal F.sign *ᵥ m x)] := by
  have hrhs :
      chSymmOp (fun y ↦ cliffordVec F (m y))
        (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x +
        (1 / 2 : ℝ) •
          (cliffordBivec F A * cliffordVec F (m x) - cliffordVec F (m x) * cliffordBivec F A) =
      cliffordVec F (vecChSymmOp m u x + A *ᵥ (Matrix.diagonal F.sign *ᵥ m x)) := by
    rw [map_add, cliffordVec_vecChSymmOp F hm hu]
    congr 1; rw [cliffordBivec_comm_vec_eq F A hAskew (m x), smul_smul]; norm_num
  have h13 :
      (cliffordVec F m_t =
        chSymmOp (fun y ↦ cliffordVec F (m y))
          (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x +
          (1 / 2 : ℝ) •
            (cliffordBivec F A * cliffordVec F (m x) - cliffordVec F (m x) * cliffordBivec F A)) ↔
      (m_t = vecChSymmOp m u x + A *ᵥ (Matrix.diagonal F.sign *ᵥ m x)) := by
    rw [hrhs, cliffordVec_inj]
  have h23 :
      (∀ μ : Fin d,
        m_t μ = (deriv (fun y ↦ m y μ * u y) x + u' * m x μ) +
          ∑ ν : Fin d, A μ ν * F.sign ν * m x ν) ↔
      (m_t = vecChSymmOp m u x + A *ᵥ (Matrix.diagonal F.sign *ᵥ m x)) := by
    rw [funext_iff]
    refine forall_congr' fun μ ↦ ?_
    rw [Pi.add_apply, vecChSymmOp_apply hm hu μ, chSymmOp_def, hu.deriv]
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]
    have hmul : u' * m x μ = m x μ * u' := mul_comm _ _
    rw [hmul]
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Equivalence between the Clifford algebra evolution equation and its component ODEs. -/
theorem cliffordBeam_evol_iff_comp
    {m : ℝ → Fin d → ℝ} {u : ℝ → ℝ} {m' m_t : Fin d → ℝ} {u' x : ℝ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hAskew : Aᵀ = -A)
    (hm : HasDerivAt m m' x) (hu : HasDerivAt u u' x) :
    (cliffordVec F m_t =
      chSymmOp (fun y ↦ cliffordVec F (m y))
        (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x +
        (1 / 2 : ℝ) •
          (cliffordBivec F A * cliffordVec F (m x) - cliffordVec F (m x) * cliffordBivec F A)) ↔
    (∀ μ : Fin d,
      m_t μ = (deriv (fun y ↦ m y μ * u y) x + u' * m x μ) +
        ∑ ν : Fin d, A μ ν * F.sign ν * m x ν) :=
  (cliffordBeam_evol_tfae F A hAskew hm hu).out 1 2

/-- Equivalence between the Clifford algebra evolution equation and the matrix-vector form
`\vec{M}_t = L_{\vec{M}} u + A S \vec{M}`. -/
theorem cliffordBeam_evol_iff_vec
    {m : ℝ → Fin d → ℝ} {u : ℝ → ℝ} {m' m_t : Fin d → ℝ} {u' x : ℝ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hAskew : Aᵀ = -A)
    (hm : HasDerivAt m m' x) (hu : HasDerivAt u u' x) :
    (cliffordVec F m_t =
      chSymmOp (fun y ↦ cliffordVec F (m y))
        (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x +
        (1 / 2 : ℝ) •
          (cliffordBivec F A * cliffordVec F (m x) - cliffordVec F (m x) * cliffordBivec F A)) ↔
    (m_t = vecChSymmOp m u x + A *ᵥ (Matrix.diagonal F.sign *ᵥ m x)) :=
  (cliffordBeam_evol_tfae F A hAskew hm hu).out 1 3

/-- Finite-interval Clifford beam zero-curvature theorem on `[-1, 1]`:
if `m`, `u`, and skew-symmetric `A` satisfy the constraints
`A_{μν, x} = 2 (1 - x^2) (m_μ c_ν - m_ν c_μ)` and
`u_{xxx} = 2 ⟨L_{\vec{M}} β, \vec{C}⟩_F`, together with the evolution equation
`\vec{M}_t = L_{\vec{M}} u + A S \vec{M}`, then `b(x; λ) = u(x) + λ⁻¹ (1 - x^2) C` and
`a(x) = ∑ μ < ν, A_{μν}(x) e_μ e_ν` satisfy the symmetric zero-curvature compatibility
equations and preserve every solution `φ` of `φ_{xx} = λ M φ` under `deformFlow a b φ`. -/
theorem cliffordBeam_finiteInterval_zeroCurvature
    {u u' u'' u''' : ℝ → ℝ} {m m' : ℝ → Fin d → ℝ} {c : Fin d → ℝ}
    {A A' : ℝ → Matrix (Fin d) (Fin d) ℝ} {m_t : Fin d → ℝ}
    {lam x : ℝ} {s : Set ℝ} (hs : IsOpen s) (hx : x ∈ s) (hlam : lam ≠ 0)
    (hu₁ : ∀ y ∈ s, HasDerivAt u (u' y) y)
    (hu₂ : ∀ y ∈ s, HasDerivAt u' (u'' y) y)
    (hu₃ : HasDerivAt u'' (u''' x) x)
    (hm₁ : HasDerivAt m (m' x) x)
    (hA₁ : ∀ y ∈ s, HasDerivAt A (A' y) y)
    (hAskew : ∀ y ∈ s, (A y)ᵀ = -(A y))
    (hA_eq : ∀ y ∈ s, ∀ μ ν : Fin d, μ < ν →
      A' y μ ν = 2 * beamBeta y * (m y μ * c ν - m y ν * c μ))
    (hu_eq : u''' x = 2 * frameInner F (vecChSymmOp m beamBeta x) c)
    (hm_t : m_t = vecChSymmOp m u x + A x *ᵥ (Matrix.diagonal F.sign *ᵥ m x))
    {φ φ' : ℝ → CliffordAlgebra B.toQuadraticMap}
    (hφ₁ : ∀ y ∈ s, HasDerivAt φ (φ' y) y)
    (hφ₂ : ∀ y ∈ s, HasDerivAt φ' ((lam • cliffordVec F (m y)) * φ y) y) :
    let M : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ cliffordVec F (m y)
    let b : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap) + (lam⁻¹ * beamBeta y) • cliffordVec F c
    let a : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ cliffordBivec F (A y)
    deriv (deriv (deformFlow a b φ)) x =
      (lam • M x) * deformFlow a b φ x + lam • (cliffordVec F m_t * φ x) := by
  intro M b a
  have hxs : s ∈ 𝓝 x := hs.mem_nhds hx
  obtain ⟨hM₁, hb₁, hb₂, hb₃, ha₁, hcompat₂_iff, hcompat₁_iff⟩ :=
    general_cliffordBeam_compat F m_t (alpha := 0) hxs hlam
      (fun y _ ↦ hasDerivAt_beamBeta y) (fun y _ ↦ hasDerivAt_beamBeta_deriv y)
      (hasDerivAt_beamBeta_second_deriv x) hu₁ hu₂ hu₃ hm₁ hA₁ hAskew (by simp)
  have hA'_eq : ∀ y ∈ s, A' y = (2 * beamBeta y) • wedgeMat (m y) c := by
    intro y hy
    have hsmul_skew : ((2 * beamBeta y) • wedgeMat (m y) c)ᵀ =
        -((2 * beamBeta y) • wedgeMat (m y) c) := by
      rw [Matrix.transpose_smul, wedgeMat_transpose, smul_neg]
    apply cliffordBivec_injective_of_skew F (skew_deriv_at (hs.mem_nhds hy) hA₁ hAskew) hsmul_skew
    rw [← sub_eq_zero, ← map_sub, cliffordBivec_eq_zero_iff]
    exact fun μ ν hμν ↦ by simp [hA_eq y hy μ ν hμν]
  have ha₂ : HasDerivAt (fun y ↦ cliffordBivec F (A' y))
      (cliffordBivec F ((2 * (-2 * x)) • wedgeMat (m x) c +
        (2 * beamBeta x) • wedgeMat (m' x) c)) x := by
    simp_rw [cliffordBivec_apply]
    refine HasDerivAt.fun_sum fun μ _ ↦ HasDerivAt.fun_sum fun ν _ ↦ HasDerivAt.smul_const ?_ _
    have hentry := (((hasDerivAt_beamBeta x).const_mul 2).fun_mul
      (((hasDerivAt_pi.mp hm₁ μ).mul_const (c ν)).fun_sub
        ((hasDerivAt_pi.mp hm₁ ν).mul_const (c μ))))
    have heq : (fun y ↦ A' y μ ν) =ᶠ[𝓝 x]
        (fun y ↦ (2 * beamBeta y) * (m y μ * c ν - m y ν * c μ)) :=
      Filter.eventuallyEq_of_mem hxs fun y hy ↦ by rw [hA'_eq y hy]; simp [wedgeMat_apply]
    exact (hentry.congr_deriv (by simp [wedgeMat_apply])).congr_of_eventuallyEq heq
  have hcompat₂ : ∀ y ∈ s, cliffordBivec F (A' y) + lam • (b y * M y - M y * b y) = 0 :=
    fun y hy ↦ (hcompat₂_iff y hy).mpr (hA_eq y hy)
  have hcompat₁ :
      lam • cliffordVec F m_t =
        -(1 / 2 : ℝ) • ((fun y ↦ u''' y • (1 : CliffordAlgebra B.toQuadraticMap)) x) +
        (lam / 2) • (deriv (fun y ↦ M y * b y + b y * M y) x +
          M x * (u' x • (1 : CliffordAlgebra B.toQuadraticMap) +
            (lam⁻¹ * (-2 * x)) • cliffordVec F c) +
          (u' x • (1 : CliffordAlgebra B.toQuadraticMap) +
            (lam⁻¹ * (-2 * x)) • cliffordVec F c) * M x +
          (a x * M x - M x * a x)) := by
    have h1 := hcompat₁_iff.mpr ⟨by simpa using hu_eq, ?_⟩
    · have h20 : (2 * (0 : ℝ)) = 0 := by ring
      simpa [h20] using h1
    · rw [hm_t, map_add, cliffordVec_vecChSymmOp F hm₁ (hu₁ x hx),
        cliffordBivec_comm_vec_eq F (A x) (hAskew x hx) (m x), smul_smul]; norm_num
  have h00 : (0 : ℝ) • (1 : CliffordAlgebra B.toQuadraticMap) = 0 := zero_smul _ _
  have hb3' : HasDerivAt (fun y ↦ u'' y • (1 : CliffordAlgebra B.toQuadraticMap) +
      (lam⁻¹ * (-2 : ℝ)) • cliffordVec F c)
      ((fun y ↦ u''' y • (1 : CliffordAlgebra B.toQuadraticMap)) x) x := by
    simpa [h00] using hb₃
  exact zeroCurvature_of_compat
    (M' := fun _ ↦ cliffordVec F (m' x))
    (a'' := fun _ ↦ cliffordBivec F ((2 * (-2 * x)) • wedgeMat (m x) c +
      (2 * beamBeta x) • wedgeMat (m' x) c))
    (b''' := fun y ↦ u''' y • (1 : CliffordAlgebra B.toQuadraticMap))
    hxs hM₁ hb₁ hb₂ hb3' ha₁ ha₂ hφ₁ hφ₂ hcompat₂ hcompat₁

end FiniteIntervalBeam

section ConstraintExistence

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
  {B : LinearMap.BilinForm ℝ W} {d : ℕ} (F : CliffordOrthonormalFrame B d)

/-- Existence of solutions `(u, A)` satisfying the `[-1, 1]` Clifford beam Dirichlet and
differential constraints for any `C¹` density `m` and fixed vector `c`, together with an
explicit nontrivial realization. -/
theorem exists_cliffordBeam_constraints
    {m m' : ℝ → Fin d → ℝ} (c : Fin d → ℝ)
    (hm : ∀ y : ℝ, HasDerivAt m (m' y) y) (hm' : Continuous m') :
    ∃ u u' u'' u''' : ℝ → ℝ, ∃ A A' : ℝ → Matrix (Fin d) (Fin d) ℝ,
      u (-1) = 0 ∧ u 1 = 0 ∧
      (∀ y : ℝ, HasDerivAt u (u' y) y) ∧
      (∀ y : ℝ, HasDerivAt u' (u'' y) y) ∧
      (∀ y : ℝ, HasDerivAt u'' (u''' y) y) ∧
      (∀ y : ℝ, HasDerivAt A (A' y) y) ∧
      (∀ y : ℝ, (A y)ᵀ = -(A y)) ∧
      (∀ y : ℝ, ∀ μ ν : Fin d, μ < ν →
        A' y μ ν = 2 * beamBeta y * (m y μ * c ν - m y ν * c μ)) ∧
      (∀ y : ℝ, u''' y = 2 * frameInner F (vecChSymmOp m beamBeta y) c) := by
  have hm_cont : Continuous m := continuous_iff_continuousAt.mpr fun y ↦ (hm y).continuousAt
  let A' : ℝ → Matrix (Fin d) (Fin d) ℝ := fun y ↦ (2 * beamBeta y) • wedgeMat (m y) c
  let A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun x ↦
    Matrix.of fun μ ν ↦ ∫ y in (0 : ℝ)..x, A' y μ ν
  have hA'_cont : ∀ μ ν : Fin d, Continuous (fun y ↦ A' y μ ν) := by
    intro μ ν
    have hmμ : Continuous (fun y ↦ m y μ) := (continuous_apply μ).comp hm_cont
    have hmν : Continuous (fun y ↦ m y ν) := (continuous_apply ν).comp hm_cont
    have hβ : Continuous beamBeta := continuous_const.sub (continuous_pow 2)
    have hfun : (fun y ↦ A' y μ ν) = fun y ↦ 2 * beamBeta y * (m y μ * c ν - m y ν * c μ) := by
      ext y; simp [A', wedgeMat_apply]
    rw [hfun]
    exact (continuous_const.mul hβ).mul
      ((hmμ.mul continuous_const).sub (hmν.mul continuous_const))
  have hA_deriv : ∀ y : ℝ, HasDerivAt A (A' y) y := by
    intro y
    change HasDerivAt (fun x μ ν ↦ A x μ ν) (fun μ ν ↦ A' y μ ν) y
    rw [hasDerivAt_pi]; intro μ; rw [hasDerivAt_pi]; intro ν
    exact intervalIntegral.integral_hasDerivAt_right
      ((hA'_cont μ ν).intervalIntegrable 0 y)
      ((hA'_cont μ ν).stronglyMeasurableAtFilter _ _) (hA'_cont μ ν).continuousAt
  have hA_skew : ∀ y : ℝ, (A y)ᵀ = -(A y) := by
    intro y
    ext μ ν
    simp only [A, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    have hneg : (fun z ↦ A' z ν μ) = fun z ↦ -(A' z μ ν) := funext fun z ↦ by
      simp only [A', Matrix.smul_apply, smul_eq_mul, wedgeMat_apply]; ring
    rw [hneg, intervalIntegral.integral_neg]
  let rhs : ℝ → ℝ := fun y ↦ 2 * frameInner F (vecChSymmOp m beamBeta y) c
  have hrhs_eq : rhs = fun y ↦
      2 * ∑ μ : Fin d, F.sign μ * ((-2 * y) * m y μ + beamBeta y * m' y μ + (-2 * y) * m y μ) *
        c μ := by
    ext y
    simp only [rhs, frameInner_def]
    congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [vecChSymmOp_apply (hm y) (hasDerivAt_beamBeta y) μ,
      chSymmOp_real_eq (hasDerivAt_pi.mp (hm y) μ) (hasDerivAt_beamBeta y)]
    ring
  have hsum_cont : ∀ (s : Finset (Fin d)) (g : Fin d → ℝ → ℝ),
      (∀ μ ∈ s, Continuous (g μ)) → Continuous (fun y ↦ ∑ μ ∈ s, g μ y) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _ _; simpa using continuous_const
    | @insert a s ha ih =>
      intro g hg
      simp_rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih g fun μ hμ ↦ hg μ (Finset.mem_insert_of_mem hμ))
  have hrhs_cont : Continuous rhs := by
    rw [hrhs_eq]
    refine continuous_const.mul (hsum_cont Finset.univ _ fun μ _ ↦ ?_)
    have hmμ : Continuous (fun y ↦ m y μ) := (continuous_apply μ).comp hm_cont
    have hm'μ : Continuous (fun y ↦ m' y μ) := (continuous_apply μ).comp hm'
    have hβ : Continuous beamBeta := continuous_const.sub (continuous_pow 2)
    have h2 : Continuous (fun y : ℝ ↦ -2 * y) := continuous_const.mul continuous_id
    exact (continuous_const.mul (((h2.mul hmμ).add (hβ.mul hm'μ)).add (h2.mul hmμ))).mul
      continuous_const
  let U2 : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, rhs y
  have hU2_deriv : ∀ y : ℝ, HasDerivAt U2 (rhs y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hrhs_cont.intervalIntegrable 0 y)
      (hrhs_cont.stronglyMeasurableAtFilter _ _) hrhs_cont.continuousAt
  have hU2_cont : Continuous U2 :=
    continuous_iff_continuousAt.mpr fun y ↦ (hU2_deriv y).continuousAt
  let U1 : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, U2 y
  have hU1_deriv : ∀ y : ℝ, HasDerivAt U1 (U2 y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hU2_cont.intervalIntegrable 0 y)
      (hU2_cont.stronglyMeasurableAtFilter _ _) hU2_cont.continuousAt
  have hU1_cont : Continuous U1 :=
    continuous_iff_continuousAt.mpr fun y ↦ (hU1_deriv y).continuousAt
  let U0 : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, U1 y
  have hU0_deriv : ∀ y : ℝ, HasDerivAt U0 (U1 y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hU1_cont.intervalIntegrable 0 y)
      (hU1_cont.stronglyMeasurableAtFilter _ _) hU1_cont.continuousAt
  let α₀ : ℝ := (U0 (-1) + U0 1) / 2
  let α₁ : ℝ := (U0 1 - U0 (-1)) / 2
  let u : ℝ → ℝ := fun x ↦ U0 x - (α₀ + α₁ * x)
  let u' : ℝ → ℝ := fun x ↦ U1 x - α₁
  refine ⟨u, u', U2, rhs, A, A', ?_, ?_, ?_, ?_, hU2_deriv, hA_deriv, hA_skew, ?_, fun _ ↦ rfl⟩
  · dsimp only [u, α₀, α₁]; ring
  · dsimp only [u, α₀, α₁]; ring
  · intro y
    have hlin : HasDerivAt (fun x ↦ α₀ + α₁ * x) α₁ y :=
      ((hasDerivAt_const y α₀).fun_add ((hasDerivAt_id y).const_mul α₁)).congr_deriv (by ring)
    exact (hU0_deriv y).fun_sub hlin
  · intro y
    exact (hU1_deriv y).sub_const α₁
  · intro y μ ν _; simp [A', wedgeMat_apply]

end ConstraintExistence

/-! ### Orthogonal Group `O(W)`-Invariance -/

section OrthogonalInvariance

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
  {B : LinearMap.BilinForm ℝ W} {d : ℕ} (F : CliffordOrthonormalFrame B d)

/-- Matrix representation `R_g = LinearMap.toMatrix F.basis F.basis g.toLinearMap` of a linear
automorphism `g : W ≃ₗ[ℝ] W` relative to the orthonormal frame `F`. -/
noncomputable def orthogonalMatrix (g : W ≃ₗ[ℝ] W) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix F.basis F.basis g.toLinearMap

/-- Right inverse identity `R_g * R_{g⁻¹} = 1`. -/
theorem orthogonalMatrix_mul_symm (g : W ≃ₗ[ℝ] W) :
    orthogonalMatrix F g * orthogonalMatrix F g.symm = 1 := by
  rw [orthogonalMatrix, orthogonalMatrix, ← LinearMap.toMatrix_mul]
  change LinearMap.toMatrix F.basis F.basis (g.toLinearMap.comp g.symm.toLinearMap) = 1
  have hcomp : g.toLinearMap.comp g.symm.toLinearMap = LinearMap.id := by ext x; simp
  rw [hcomp, LinearMap.toMatrix_id]

/-- Left inverse identity `R_{g⁻¹} * R_g = 1`. -/
theorem orthogonalMatrix_symm_mul (g : W ≃ₗ[ℝ] W) :
    orthogonalMatrix F g.symm * orthogonalMatrix F g = 1 := by
  rw [orthogonalMatrix, orthogonalMatrix, ← LinearMap.toMatrix_mul]
  change LinearMap.toMatrix F.basis F.basis (g.symm.toLinearMap.comp g.toLinearMap) = 1
  have hcomp : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id := by ext x; simp
  rw [hcomp, LinearMap.toMatrix_id]

/-- Orthogonality relation `R_gᵀ * S * R_g = S` for `S = Matrix.diagonal F.sign` whenever
`g : W ≃ₗ[ℝ] W` preserves the bilinear form `B`. -/
theorem orthogonalMatrix_transpose_mul_diagonal_mul (g : W ≃ₗ[ℝ] W)
    (hg : ∀ u v : W, B (g u) (g v) = B u v) :
    (orthogonalMatrix F g)ᵀ * Matrix.diagonal F.sign * orthogonalMatrix F g =
      Matrix.diagonal F.sign := by
  have hg_basis : ∀ μ : Fin d,
      g (F.basis μ) = ∑ ρ : Fin d, orthogonalMatrix F g ρ μ • F.basis ρ := by
    intro μ
    have hmul := LinearMap.toMatrix_mulVec_repr F.basis F.basis g.toLinearMap (F.basis μ)
    conv_lhs => rw [← Module.Basis.sum_repr F.basis (g (F.basis μ))]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hρ := congrFun hmul ρ
    change (orthogonalMatrix F g *ᵥ ⇑(F.basis.repr (F.basis μ))) ρ =
      F.basis.repr (g (F.basis μ)) ρ at hρ
    rw [← hρ]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Module.Basis.repr_self, Finsupp.single_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single μ]
    · simp
    · intro x _ hx; exact ite_eq_right hx.symm
    · intro hμ; exact False.elim (hμ (Finset.mem_univ μ))
  ext μ ν
  have hB : B (g (F.basis μ)) (g (F.basis ν)) = Matrix.diagonal F.sign μ ν := by
    rw [hg, F.bilin_basis]; simp [Matrix.diagonal]
  rw [hg_basis μ, hg_basis ν] at hB
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    F.bilin_basis, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hB
  rw [← hB]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Finset.sum_eq_single ρ]
  · simp only [Matrix.diagonal_apply_eq]; ring
  · intro x _ hx
    rw [Matrix.diagonal_apply_ne F.sign hx, mul_zero]
  · intro hρ; exact False.elim (hρ (Finset.mem_univ ρ))

private lemma orthogonalMatrix_conj_inj (g : W ≃ₗ[ℝ] W) (A B : Matrix (Fin d) (Fin d) ℝ) :
    orthogonalMatrix F g * A * (orthogonalMatrix F g)ᵀ =
      orthogonalMatrix F g * B * (orthogonalMatrix F g)ᵀ ↔ A = B := by
  constructor
  · intro h
    have hT : (orthogonalMatrix F g)ᵀ * (orthogonalMatrix F g.symm)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, orthogonalMatrix_symm_mul, Matrix.transpose_one]
    have hassoc : ∀ X : Matrix (Fin d) (Fin d) ℝ,
        orthogonalMatrix F g.symm * (orthogonalMatrix F g * X * (orthogonalMatrix F g)ᵀ) *
          (orthogonalMatrix F g.symm)ᵀ = X := fun X ↦ by
      simp only [Matrix.mul_assoc]
      rw [hT, Matrix.mul_one, ← Matrix.mul_assoc, orthogonalMatrix_symm_mul, Matrix.one_mul]
    simpa [hassoc] using
      congrArg (fun M ↦ orthogonalMatrix F g.symm * M * (orthogonalMatrix F g.symm)ᵀ) h
  · rintro rfl; rfl

private lemma wedgeMat_mulVec (R : Matrix (Fin d) (Fin d) ℝ) (m c : Fin d → ℝ) :
    wedgeMat (R *ᵥ m) (R *ᵥ c) = R * wedgeMat m c * Rᵀ := by
  ext μ ν
  simp only [wedgeMat_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  have h1 : (∑ x : Fin d, R μ x * m x) * (∑ x : Fin d, R ν x * c x) =
      ∑ σ : Fin d, ∑ ρ : Fin d, R μ ρ * (m ρ * c σ) * R ν σ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  have h2 : (∑ x : Fin d, R ν x * m x) * (∑ x : Fin d, R μ x * c x) =
      ∑ σ : Fin d, ∑ ρ : Fin d, R μ ρ * (m σ * c ρ) * R ν σ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ρ _ ↦ by ring

private lemma hasDerivAt_mulVec_const (R : Matrix (Fin d) (Fin d) ℝ)
    {m : ℝ → Fin d → ℝ} {m' : Fin d → ℝ} {x : ℝ} (hm : HasDerivAt m m' x) :
    HasDerivAt (fun y ↦ R *ᵥ m y) (R *ᵥ m') x := by
  rw [hasDerivAt_pi]; intro μ
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun ν _ ↦ (hasDerivAt_pi.mp hm ν).const_mul (R μ ν)

private lemma vecChSymmOp_mulVec_const (R : Matrix (Fin d) (Fin d) ℝ)
    {m : ℝ → Fin d → ℝ} {u : ℝ → ℝ} {m' : Fin d → ℝ} {u' x : ℝ}
    (hm : HasDerivAt m m' x) (hu : HasDerivAt u u' x) :
    vecChSymmOp (fun y ↦ R *ᵥ m y) u x = R *ᵥ vecChSymmOp m u x := by
  rw [vecChSymmOp_eq (hasDerivAt_mulVec_const R hm) hu, vecChSymmOp_eq hm hu]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]

private lemma upper_tri_eq_of_skew {X Y : Matrix (Fin d) (Fin d) ℝ}
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) :
    (∀ μ ν : Fin d, μ < ν → X μ ν = Y μ ν) ↔ X = Y := by
  constructor
  · intro h
    ext μ ν
    rcases lt_trichotomy μ ν with hlt | rfl | hgt
    · exact h μ ν hlt
    · have hx := congrFun (congrFun hX μ) μ
      have hy := congrFun (congrFun hY μ) μ
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hx hy
      linarith
    · have hνμ := h ν μ hgt
      have hx := congrFun (congrFun hX ν) μ
      have hy := congrFun (congrFun hY ν) μ
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hx hy
      linarith
  · rintro rfl _ _ _; rfl

/-- Invariance of the vector Clifford beam evolution equation and constraints under the orthogonal
group `O(W)`: for any `g : W ≃ₗ[ℝ] W` preserving `B`, the transformation
`m ↦ R_g *ᵥ m`, `c ↦ R_g *ᵥ c`, `A ↦ R_g * A * R_gᵀ`, `u ↦ u` preserves differentiability,
skew-symmetry, the evolution equation `\vec{M}_t = L_{\vec{M}} u + A S \vec{M}`, and both
constraints `A_{μν,x} = 2 β(x) (m_μ c_ν - m_ν c_μ)` and
`u_{xxx} = 2 ⟨L_{\vec{M}} β, \vec{C}⟩_F`. -/
theorem cliffordBeam_orthogonal_invariant (g : W ≃ₗ[ℝ] W)
    (hg : ∀ u v : W, B (g u) (g v) = B u v)
    {m : ℝ → Fin d → ℝ} {u β : ℝ → ℝ} {m' m_t c : Fin d → ℝ} {u' u''' β' x : ℝ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {A' : Matrix (Fin d) (Fin d) ℝ}
    (hm : HasDerivAt m m' x) (hu : HasDerivAt u u' x) (hβ : HasDerivAt β β' x)
    (hA : HasDerivAt A A' x) (hAskew : A'ᵀ = -A') :
    let R := orthogonalMatrix F g
    let S := Matrix.diagonal F.sign
    HasDerivAt (fun y ↦ R *ᵥ m y) (R *ᵥ m') x ∧
    HasDerivAt (fun y ↦ R * A y * Rᵀ) (R * A' * Rᵀ) x ∧
    ((R *ᵥ m_t = vecChSymmOp (fun y ↦ R *ᵥ m y) u x + (R * A x * Rᵀ) *ᵥ (S *ᵥ (R *ᵥ m x))) ↔
      (m_t = vecChSymmOp m u x + A x *ᵥ (S *ᵥ m x))) ∧
    ((∀ μ ν : Fin d, μ < ν →
        (R * A' * Rᵀ) μ ν = 2 * β x * ((R *ᵥ m x) μ * (R *ᵥ c) ν - (R *ᵥ m x) ν * (R *ᵥ c) μ)) ↔
      (∀ μ ν : Fin d, μ < ν → A' μ ν = 2 * β x * (m x μ * c ν - m x ν * c μ))) ∧
    ((u''' = 2 * frameInner F (vecChSymmOp (fun y ↦ R *ᵥ m y) β x) (R *ᵥ c)) ↔
      (u''' = 2 * frameInner F (vecChSymmOp m β x) c)) := by
  intro R S
  have hRSR : Rᵀ * S * R = S := orthogonalMatrix_transpose_mul_diagonal_mul F g hg
  have hA_conj : HasDerivAt (fun y ↦ R * A y * Rᵀ) (R * A' * Rᵀ) x := by
    let Af : ℝ → Fin d → Fin d → ℝ := A
    have hAf : HasDerivAt Af A' x := hA
    change HasDerivAt (fun y μ ν ↦ (R * A y * Rᵀ) μ ν) (fun μ ν ↦ (R * A' * Rᵀ) μ ν) x
    rw [hasDerivAt_pi]; intro μ; rw [hasDerivAt_pi]; intro ν
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine HasDerivAt.fun_sum fun σ _ ↦ ?_
    exact (HasDerivAt.fun_sum fun ρ _ ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hAf ρ) σ).const_mul (R μ ρ)).mul_const (R ν σ)
  refine ⟨hasDerivAt_mulVec_const R hm, hA_conj, ?_, ?_, ?_⟩
  · have hterm : (R * A x * Rᵀ) *ᵥ (S *ᵥ (R *ᵥ m x)) = R *ᵥ (A x *ᵥ (S *ᵥ m x)) := by
      calc (R * A x * Rᵀ) *ᵥ (S *ᵥ (R *ᵥ m x))
          = (R * A x * Rᵀ * S * R) *ᵥ m x := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (R * A x * (Rᵀ * S * R)) *ᵥ m x := by simp only [Matrix.mul_assoc]
        _ = (R * A x * S) *ᵥ m x := by rw [hRSR]
        _ = R *ᵥ (A x *ᵥ (S *ᵥ m x)) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [vecChSymmOp_mulVec_const R hm hu, hterm, ← Matrix.mulVec_add]
    exact ⟨fun h ↦ by
      have h' := congrArg (orthogonalMatrix F g.symm *ᵥ ·) h
      simpa [R, Matrix.mulVec_mulVec, orthogonalMatrix_symm_mul] using h',
      fun h ↦ by rw [h]⟩
  · have hskewL : (R * A' * Rᵀ)ᵀ = -(R * A' * Rᵀ) := by
      simp [Matrix.transpose_mul, hAskew, Matrix.mul_assoc]
    have hskewR : ((2 * β x) • wedgeMat (R *ᵥ m x) (R *ᵥ c))ᵀ =
        -((2 * β x) • wedgeMat (R *ᵥ m x) (R *ᵥ c)) := by
      rw [Matrix.transpose_smul, wedgeMat_transpose, smul_neg]
    have hskewR₀ : ((2 * β x) • wedgeMat (m x) c)ᵀ = -((2 * β x) • wedgeMat (m x) c) := by
      rw [Matrix.transpose_smul, wedgeMat_transpose, smul_neg]
    change (∀ μ ν : Fin d, μ < ν →
        (R * A' * Rᵀ) μ ν = ((2 * β x) • wedgeMat (R *ᵥ m x) (R *ᵥ c)) μ ν) ↔
      (∀ μ ν : Fin d, μ < ν → A' μ ν = ((2 * β x) • wedgeMat (m x) c) μ ν)
    rw [upper_tri_eq_of_skew hskewL hskewR, upper_tri_eq_of_skew hAskew hskewR₀,
      wedgeMat_mulVec R (m x) c, ← Matrix.smul_mul, ← Matrix.mul_smul, orthogonalMatrix_conj_inj]
  · have hinner : frameInner F (vecChSymmOp (fun y ↦ R *ᵥ m y) β x) (R *ᵥ c) =
        frameInner F (vecChSymmOp m β x) c := by
      rw [vecChSymmOp_mulVec_const R hm hβ, frameInner_eq_dotProduct_diagonal,
        frameInner_eq_dotProduct_diagonal]
      simp only [dotProduct, Matrix.mulVec]
      have h1 : ∑ i : Fin d, (∑ j : Fin d, R i j * vecChSymmOp m β x j) *
            (∑ k : Fin d, S i k * ∑ l : Fin d, R k l * c l) =
          ∑ j : Fin d, vecChSymmOp m β x j *
            ∑ l : Fin d, (∑ i : Fin d, ∑ k : Fin d, R i j * S i k * R k l) * c l := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hentry : (∑ i : Fin d, ∑ k : Fin d, R i j * S i k * R k l) = S j l := by
        have h := congrFun (congrFun hRSR j) l
        simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
        simp_rw [Finset.sum_mul] at h
        rw [Finset.sum_comm] at h
        exact h
      rw [hentry]
    rw [hinner]

end OrthogonalInvariance

/-! ### Two-Dimensional Minkowski Example on `[-1, 1]` and Bordered `C = e_0` Specialization -/

section SpecializationE0

/-- Skew-symmetric `(n + 1) × (n + 1)` bordered matrix `![![0, vᵀ], ![-v, 0]]` associated to a
vector `v : Fin n → ℝ` in the orthogonal complement of `e_0`. -/
def skewBorderMat {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun μ ν ↦
    Fin.cases (Fin.cases 0 (fun j ↦ v j) ν) (fun i ↦ Fin.cases (-v i) (fun _ ↦ 0) ν) μ

@[simp] lemma skewBorderMat_zero_zero {n : ℕ} (v : Fin n → ℝ) : skewBorderMat v 0 0 = 0 := rfl
@[simp] lemma skewBorderMat_zero_succ {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    skewBorderMat v 0 j.succ = v j := rfl
@[simp] lemma skewBorderMat_succ_zero {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    skewBorderMat v i.succ 0 = -v i := rfl
@[simp] lemma skewBorderMat_succ_succ {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) :
    skewBorderMat v i.succ j.succ = 0 := rfl

/-- Skew-symmetry `(skewBorderMat v)ᵀ = -(skewBorderMat v)`. -/
theorem skewBorderMat_transpose {n : ℕ} (v : Fin n → ℝ) :
    (skewBorderMat v)ᵀ = -skewBorderMat v := by
  ext μ ν; refine Fin.cases ?_ ?_ μ <;> refine Fin.cases ?_ ?_ ν <;> simp

lemma dim2_minkowski_vec_evol_iff {m₀ m₁ u : ℝ → ℝ} {m₀' m₁' u' v_x m₀_t m₁_t x : ℝ}
    (hm₀ : HasDerivAt m₀ m₀' x) (hm₁ : HasDerivAt m₁ m₁' x) (hux : HasDerivAt u u' x) :
    ![m₀_t, m₁_t] = vecChSymmOp (fun y ↦ ![m₀ y, m₁ y]) u x +
        skewBorderMat ![v_x] *ᵥ (Matrix.diagonal minkowskiFrame.sign *ᵥ ![m₀ x, m₁ x]) ↔
    (m₀_t + m₁_t = chSymmOp (fun y ↦ m₀ y + m₁ y) u x - v_x * (m₀ x + m₁ x) ∧
      m₀_t - m₁_t = chSymmOp (fun y ↦ m₀ y - m₁ y) u x + v_x * (m₀ x - m₁ x)) := by
  have hmVec := hasDerivAt_pair_vec hm₀ hm₁
  rw [funext_iff, Fin.forall_fin_two]
  have hs00 : skewBorderMat ![v_x] 0 0 = 0 := rfl
  have hs01 : skewBorderMat ![v_x] 0 1 = v_x := rfl
  have hs10 : skewBorderMat ![v_x] 1 0 = -v_x := rfl
  have hs11 : skewBorderMat ![v_x] 1 1 = 0 := rfl
  have h0 : (vecChSymmOp (fun y ↦ ![m₀ y, m₁ y]) u x +
      skewBorderMat ![v_x] *ᵥ (Matrix.diagonal minkowskiFrame.sign *ᵥ ![m₀ x, m₁ x])) 0 =
      chSymmOp m₀ u x - v_x * m₁ x := by
    rw [Pi.add_apply, vecChSymmOp_apply hmVec hux 0]
    simp only [Matrix.mulVec, dotProduct, minkowskiFrame_sign]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hs00, hs01]; ring
  have h1 : (vecChSymmOp (fun y ↦ ![m₀ y, m₁ y]) u x +
      skewBorderMat ![v_x] *ᵥ (Matrix.diagonal minkowskiFrame.sign *ᵥ ![m₀ x, m₁ x])) 1 =
      chSymmOp m₁ u x - v_x * m₀ x := by
    rw [Pi.add_apply, vecChSymmOp_apply hmVec hux 1]
    simp only [Matrix.mulVec, dotProduct, minkowskiFrame_sign]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hs10, hs11]; ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
  have hsub : (fun y ↦ m₀ y - m₁ y) = fun y ↦ m₀ y + (-m₁ y) := funext fun y ↦ sub_eq_add_neg _ _
  have hneg : chSymmOp (fun y ↦ -m₁ y) u x = -chSymmOp m₁ u x := by
    rw [chSymmOp_eq hm₁.fun_neg hux, chSymmOp_eq hm₁ hux]; ring
  have hadd' : chSymmOp (fun y ↦ m₀ y + (-m₁ y)) u x =
      chSymmOp m₀ u x + chSymmOp (fun y ↦ -m₁ y) u x :=
    chSymmOp_add_left hm₀ hm₁.fun_neg hux
  rw [chSymmOp_add_left hm₀ hm₁ hux, hsub, hadd', hneg]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩

lemma hasDerivAt_skewBorderMat {k : ℕ} {v : ℝ → Fin k → ℝ} {v' : Fin k → ℝ} {x : ℝ}
    (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y ↦ skewBorderMat (v y)) (skewBorderMat v') x := by
  change HasDerivAt (fun y μ ν ↦ skewBorderMat (v y) μ ν) (fun μ ν ↦ skewBorderMat v' μ ν) x
  rw [hasDerivAt_pi]; intro μ; rw [hasDerivAt_pi]; intro ν
  refine Fin.cases ?_ ?_ μ <;> refine Fin.cases ?_ ?_ ν
  · simpa using hasDerivAt_const x (0 : ℝ)
  · intro j; simpa using hasDerivAt_pi.mp hv j
  · intro i; simpa using (hasDerivAt_pi.mp hv i).fun_neg
  · intro i j; simpa using hasDerivAt_const x (0 : ℝ)

lemma skewBorderMat_constraint_iff {k : ℕ} (hv' : Fin k → ℝ) (m : Fin (k + 1) → ℝ) (β : ℝ) :
    (∀ μ ν : Fin (k + 1), μ < ν →
      skewBorderMat hv' μ ν = 2 * β * (m μ * (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) ν -
        m ν * (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) μ)) ↔
    hv' = (-2 * β) • Fin.tail m := by
  constructor
  · intro h; ext j
    have hj := h 0 j.succ (Fin.succ_pos j)
    have hp1 : (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) j.succ = 0 :=
      Pi.single_eq_of_ne (Fin.succ_ne_zero j) _
    have hp0 : (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) 0 = 1 := Pi.single_eq_same 0 1
    rw [skewBorderMat_zero_succ, hp1, hp0] at hj; simp [hj, Fin.tail]
  · intro h μ ν
    revert ν μ
    refine Fin.cases ?_ ?_
    · refine Fin.cases ?_ ?_
      · intro hlt; exact False.elim (lt_irrefl _ hlt)
      · intro j _; have hj := congrFun h j
        have hp1 : (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) j.succ = 0 :=
          Pi.single_eq_of_ne (Fin.succ_ne_zero j) _
        have hp0 : (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) 0 = 1 := Pi.single_eq_same 0 1
        simp only [Pi.smul_apply, smul_eq_mul, Fin.tail] at hj
        rw [skewBorderMat_zero_succ, hp1, hp0, hj]; ring
    · intro i
      refine Fin.cases ?_ ?_
      · intro hlt; exact False.elim (Nat.not_lt_zero _ hlt)
      · intro j _
        have hpi : (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) i.succ = 0 :=
          Pi.single_eq_of_ne (Fin.succ_ne_zero i) _
        have hpj : (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) j.succ = 0 :=
          Pi.single_eq_of_ne (Fin.succ_ne_zero j) _
        rw [skewBorderMat_succ_succ, hpi, hpj]; ring

/-- General two-dimensional Clifford beam system on `[-1, 1]` over an arbitrary `2`-dimensional
orthonormal frame `F` with signs `(ε₀, ε₁)` and arbitrary direction vector `c = (c₀, c₁)`:
`m_{0,t} = (m₀ u)_x + u_x m₀ + v ε₁ m₁`, `m_{1,t} = (m₁ u)_x + u_x m₁ - v ε₀ m₀`,
`v_x = 2 β(x) (m₀ c₁ - m₁ c₀)`, `u_{xxx} = 2 (ε₀ c₀ L_{m₀} β(x) + ε₁ c₁ L_{m₁} β(x))`,
and zero-curvature Lax compatibility. -/
theorem cliffordBeam_dim2_general
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {B : LinearMap.BilinForm ℝ W} (F : CliffordOrthonormalFrame B 2)
    (c : Fin 2 → ℝ)
    {m₀ m₁ u v u' u'' v' : ℝ → ℝ} {m₀' m₁' u''' m₀_t m₁_t x : ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hx : x ∈ s)
    (hm₀ : HasDerivAt m₀ m₀' x) (hm₁ : HasDerivAt m₁ m₁' x)
    (hu₁ : ∀ y ∈ s, HasDerivAt u (u' y) y) (hu₂ : ∀ y ∈ s, HasDerivAt u' (u'' y) y)
    (hu₃ : HasDerivAt u'' u''' x) (hv : ∀ y ∈ s, HasDerivAt v (v' y) y) :
    let mVec : ℝ → Fin 2 → ℝ := fun y ↦ ![m₀ y, m₁ y]
    let S := Matrix.diagonal F.sign
    ((![m₀_t, m₁_t] = vecChSymmOp mVec u x + skewBorderMat ![v x] *ᵥ (S *ᵥ mVec x) ∧
      (∀ y ∈ s, ∀ μ ν : Fin 2, μ < ν →
        skewBorderMat ![v' y] μ ν =
          2 * beamBeta y * (mVec y μ * c ν - mVec y ν * c μ)) ∧
      u''' = 2 * frameInner F (vecChSymmOp mVec beamBeta x) c) ↔
     (m₀_t = chSymmOp m₀ u x + v x * F.sign 1 * m₁ x ∧
      m₁_t = chSymmOp m₁ u x - v x * F.sign 0 * m₀ x ∧
      (∀ y ∈ s, v' y = 2 * beamBeta y * (m₀ y * c 1 - m₁ y * c 0)) ∧
      u''' = 2 * (F.sign 0 * chSymmOp m₀ beamBeta x * c 0 +
        F.sign 1 * chSymmOp m₁ beamBeta x * c 1))) ∧
    (∀ {lam : ℝ} {φ φ' : ℝ → CliffordAlgebra B.toQuadraticMap},
      lam ≠ 0 → (∀ y ∈ s, HasDerivAt φ (φ' y) y) →
      (∀ y ∈ s, HasDerivAt φ' ((lam • cliffordVec F (mVec y)) * φ y) y) →
      m₀_t = chSymmOp m₀ u x + v x * F.sign 1 * m₁ x →
      m₁_t = chSymmOp m₁ u x - v x * F.sign 0 * m₀ x →
      (∀ y ∈ s, v' y = 2 * beamBeta y * (m₀ y * c 1 - m₁ y * c 0)) →
      u''' = 2 * (F.sign 0 * chSymmOp m₀ beamBeta x * c 0 +
        F.sign 1 * chSymmOp m₁ beamBeta x * c 1) →
      let b : ℝ → CliffordAlgebra B.toQuadraticMap :=
        fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap) +
          (lam⁻¹ * beamBeta y) • cliffordVec F c
      let a : ℝ → CliffordAlgebra B.toQuadraticMap :=
        fun y ↦ cliffordBivec F (skewBorderMat ![v y])
      deriv (deriv (deformFlow a b φ)) x =
        (lam • cliffordVec F (mVec x)) * deformFlow a b φ x +
          lam • (cliffordVec F ![m₀_t, m₁_t] * φ x)) := by
  intro mVec S
  have hmVec : HasDerivAt mVec ![m₀', m₁'] x := hasDerivAt_pair_vec hm₀ hm₁
  have hux : HasDerivAt u (u' x) x := hu₁ x hx
  have hβx : HasDerivAt beamBeta (-2 * x) x := hasDerivAt_beamBeta x
  have hevol_iff :
      (![m₀_t, m₁_t] = vecChSymmOp mVec u x + skewBorderMat ![v x] *ᵥ (S *ᵥ mVec x)) ↔
      (m₀_t = chSymmOp m₀ u x + v x * F.sign 1 * m₁ x ∧
       m₁_t = chSymmOp m₁ u x - v x * F.sign 0 * m₀ x) := by
    have hs00 : skewBorderMat ![v x] 0 0 = 0 := rfl
    have hs01 : skewBorderMat ![v x] 0 1 = v x := rfl
    have hs10 : skewBorderMat ![v x] 1 0 = -v x := rfl
    have hs11 : skewBorderMat ![v x] 1 1 = 0 := rfl
    have h0 : (vecChSymmOp mVec u x + skewBorderMat ![v x] *ᵥ (S *ᵥ mVec x)) 0 =
        chSymmOp m₀ u x + v x * F.sign 1 * m₁ x := by
      rw [Pi.add_apply, vecChSymmOp_apply hmVec hux 0]
      have hm0_eq : (fun y ↦ mVec y 0) = m₀ := rfl
      rw [hm0_eq]
      simp only [Matrix.mulVec, dotProduct, S, mVec]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [hs00, hs01]; ring
    have h1 : (vecChSymmOp mVec u x + skewBorderMat ![v x] *ᵥ (S *ᵥ mVec x)) 1 =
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
      (∀ y ∈ s, ∀ μ ν : Fin 2, μ < ν →
        skewBorderMat ![v' y] μ ν =
          2 * beamBeta y * (mVec y μ * c ν - mVec y ν * c μ)) ↔
      (∀ y ∈ s, v' y = 2 * beamBeta y * (m₀ y * c 1 - m₁ y * c 0)) := by
    refine forall₂_congr fun y _ ↦ ?_
    have hs01 : skewBorderMat ![v' y] 0 1 = v' y := rfl
    constructor
    · intro h; have h01 := h 0 1 (by decide); rw [hs01] at h01; exact h01
    · intro h μ ν hμν; fin_cases μ <;> fin_cases ν
      · exact False.elim (lt_irrefl _ hμν)
      · exact h
      · exact False.elim (Nat.not_lt_zero _ hμν)
      · exact False.elim (lt_irrefl _ hμν)
  have hu_iff :
      u''' = 2 * frameInner F (vecChSymmOp mVec beamBeta x) c ↔
      u''' = 2 * (F.sign 0 * chSymmOp m₀ beamBeta x * c 0 +
        F.sign 1 * chSymmOp m₁ beamBeta x * c 1) := by
    have hfi : frameInner F (vecChSymmOp mVec beamBeta x) c =
        F.sign 0 * chSymmOp m₀ beamBeta x * c 0 +
          F.sign 1 * chSymmOp m₁ beamBeta x * c 1 := by
      rw [frameInner_def, Fin.sum_univ_two, vecChSymmOp_apply hmVec hβx 0,
        vecChSymmOp_apply hmVec hβx 1]
      have hm0' : (fun y ↦ mVec y 0) = m₀ := rfl
      have hm1' : (fun y ↦ mVec y 1) = m₁ := rfl
      rw [hm0', hm1']
    rw [hfi]
  refine ⟨by rw [hevol_iff, hv_iff, hu_iff, and_assoc], ?_⟩
  intro lam φ φ' hlam hφ₁ hφ₂ hm0_eq hm1_eq hv_eq hu_eq
  have hv1 : ∀ y ∈ s, HasDerivAt (fun z ↦ skewBorderMat ![v z]) (skewBorderMat ![v' y]) y :=
    fun y hy ↦ hasDerivAt_skewBorderMat
      (hasDerivAt_pi.mpr fun i ↦ by fin_cases i; exact hv y hy)
  exact cliffordBeam_finiteInterval_zeroCurvature F (u''' := fun _ ↦ u''')
    (m' := fun _ ↦ ![m₀', m₁']) hs hx hlam hu₁ hu₂ hu₃ hmVec hv1
    (fun y _ ↦ skewBorderMat_transpose ![v y]) (hv_iff.mpr hv_eq) (hu_iff.mpr hu_eq)
    (hevol_iff.mpr ⟨hm0_eq, hm1_eq⟩) hφ₁ hφ₂ (c := c)

/-- Two-dimensional Clifford beam equations on `[-1, 1]` instantiated on `minkowskiFrame`
(`sign = ![1, -1]`, `c = ![1, 0]`, `m = m₀ + m₁`, `n = m₀ - m₁`), recovering
`m_t = L_m u - v m`, `n_t = L_n u + v n`, `u_{xxx} = L_{m+n} β`, and `v_x = β (n - m)`. -/
theorem cliffordBeam_minkowski_example
    {m₀ m₁ u v u' u'' v' : ℝ → ℝ} {m₀' m₁' u''' m₀_t m₁_t x : ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hx : x ∈ s)
    (hm₀ : HasDerivAt m₀ m₀' x) (hm₁ : HasDerivAt m₁ m₁' x)
    (hu₁ : ∀ y ∈ s, HasDerivAt u (u' y) y) (hu₂ : ∀ y ∈ s, HasDerivAt u' (u'' y) y)
    (hu₃ : HasDerivAt u'' u''' x) (hv : ∀ y ∈ s, HasDerivAt v (v' y) y) :
    let mVec : ℝ → Fin 2 → ℝ := fun y ↦ ![m₀ y, m₁ y]
    let m : ℝ → ℝ := fun y ↦ m₀ y + m₁ y
    let n : ℝ → ℝ := fun y ↦ m₀ y - m₁ y
    let S := Matrix.diagonal minkowskiFrame.sign
    ((![m₀_t, m₁_t] = vecChSymmOp mVec u x + skewBorderMat ![v x] *ᵥ (S *ᵥ mVec x) ∧
      (∀ y ∈ s, ∀ μ ν : Fin 2, μ < ν →
        skewBorderMat ![v' y] μ ν =
          2 * beamBeta y * (mVec y μ * ![1, 0] ν - mVec y ν * ![1, 0] μ)) ∧
      u''' = 2 * frameInner minkowskiFrame (vecChSymmOp mVec beamBeta x) ![1, 0]) ↔
     (m₀_t + m₁_t = chSymmOp m u x - v x * m x ∧
      m₀_t - m₁_t = chSymmOp n u x + v x * n x ∧
      (∀ y ∈ s, v' y = beamBeta y * (n y - m y)) ∧
      u''' = chSymmOp (fun y ↦ m y + n y) beamBeta x)) ∧
    (∀ {lam : ℝ} {φ φ' : ℝ → CliffordAlgebra minkowskiBilin.toQuadraticMap},
      lam ≠ 0 → (∀ y ∈ s, HasDerivAt φ (φ' y) y) →
      (∀ y ∈ s, HasDerivAt φ' ((lam • cliffordVec minkowskiFrame (mVec y)) * φ y) y) →
      m₀_t + m₁_t = chSymmOp m u x - v x * m x →
      m₀_t - m₁_t = chSymmOp n u x + v x * n x →
      (∀ y ∈ s, v' y = beamBeta y * (n y - m y)) →
      u''' = chSymmOp (fun y ↦ m y + n y) beamBeta x →
      let b : ℝ → CliffordAlgebra minkowskiBilin.toQuadraticMap :=
        fun y ↦ u y • (1 : CliffordAlgebra minkowskiBilin.toQuadraticMap) +
          (lam⁻¹ * beamBeta y) • cliffordVec minkowskiFrame ![1, 0]
      let a : ℝ → CliffordAlgebra minkowskiBilin.toQuadraticMap :=
        fun y ↦ cliffordBivec minkowskiFrame (skewBorderMat ![v y])
      deriv (deriv (deformFlow a b φ)) x =
        (lam • cliffordVec minkowskiFrame (mVec x)) * deformFlow a b φ x +
          lam • (cliffordVec minkowskiFrame ![m₀_t, m₁_t] * φ x)) := by
  intro mVec m n S
  have hmVec : HasDerivAt mVec ![m₀', m₁'] x := hasDerivAt_pair_vec hm₀ hm₁
  have hux : HasDerivAt u (u' x) x := hu₁ x hx
  have hβx : HasDerivAt beamBeta (-2 * x) x := hasDerivAt_beamBeta x
  have hevol_iff := dim2_minkowski_vec_evol_iff (v_x := v x) (m₀_t := m₀_t) (m₁_t := m₁_t)
    hm₀ hm₁ hux
  have hv_iff :
      (∀ y ∈ s, ∀ μ ν : Fin 2, μ < ν →
        skewBorderMat ![v' y] μ ν =
          2 * beamBeta y * (mVec y μ * ![1, 0] ν - mVec y ν * ![1, 0] μ)) ↔
      (∀ y ∈ s, v' y = beamBeta y * (n y - m y)) := by
    refine forall₂_congr fun y _ ↦ ?_
    have hs01 : skewBorderMat ![v' y] 0 1 = v' y := rfl
    constructor
    · intro h; have h01 := h 0 1 (by decide); rw [hs01] at h01
      simp [mVec, n, m] at h01 ⊢; linarith
    · intro h μ ν hμν; fin_cases μ <;> fin_cases ν
      · exact False.elim (lt_irrefl _ hμν)
      · change skewBorderMat ![v' y] 0 1 = 2 * beamBeta y * (mVec y 0 * ![1, 0] 1 -
          mVec y 1 * ![1, 0] 0)
        rw [hs01, h]; simp [mVec, n, m]; ring
      · exact False.elim (Nat.not_lt_zero _ hμν)
      · exact False.elim (lt_irrefl _ hμν)
  have hu_iff :
      u''' = 2 * frameInner minkowskiFrame (vecChSymmOp mVec beamBeta x) ![1, 0] ↔
      u''' = chSymmOp (fun y ↦ m y + n y) beamBeta x := by
    have hfi : frameInner minkowskiFrame (vecChSymmOp mVec beamBeta x) ![1, 0] =
        chSymmOp m₀ beamBeta x := by
      rw [frameInner_def, Fin.sum_univ_two, vecChSymmOp_apply hmVec hβx 0]
      have hm0' : (fun y ↦ mVec y 0) = m₀ := rfl
      rw [hm0']; simp [minkowskiFrame_sign]
    have hmn : (fun y ↦ m y + n y) = fun y ↦ m₀ y + m₀ y := funext fun y ↦ by simp [m, n]
    rw [hfi, hmn, chSymmOp_add_left hm₀ hm₀ hβx]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨by rw [hevol_iff, hv_iff, hu_iff, and_assoc], ?_⟩
  intro lam φ φ' hlam hφ₁ hφ₂ hm_eq hn_eq hv_eq hu_eq
  have hv1 : ∀ y ∈ s, HasDerivAt (fun z ↦ skewBorderMat ![v z]) (skewBorderMat ![v' y]) y :=
    fun y hy ↦ hasDerivAt_skewBorderMat
      (hasDerivAt_pi.mpr fun i ↦ by fin_cases i; exact hv y hy)
  have hu_compat : (fun _ : ℝ ↦ u''') x =
      2 * frameInner minkowskiFrame (vecChSymmOp mVec beamBeta x) ![1, 0] :=
    hu_iff.mpr hu_eq
  exact cliffordBeam_finiteInterval_zeroCurvature minkowskiFrame (u''' := fun _ ↦ u''')
    (m' := fun _ ↦ ![m₀', m₁']) hs hx hlam hu₁ hu₂ hu₃ hmVec hv1
    (fun y _ ↦ skewBorderMat_transpose ![v y]) (hv_iff.mpr hv_eq) hu_compat
    (hevol_iff.mpr ⟨hm_eq, hn_eq⟩) hφ₁ hφ₂

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  {B : LinearMap.BilinForm ℝ W} {n : ℕ} (F : CliffordOrthonormalFrame B (n + 1))

/-- Clifford bivector identity `cliffordBivec F (skewBorderMat v) = e_0 * v_cl` for
`v_cl = cliffordVec F (Fin.cons 0 v)`. -/
theorem cliffordBivec_skewBorderMat (v : Fin n → ℝ) :
    cliffordBivec F (skewBorderMat v) =
      CliffordAlgebra.ι B.toQuadraticMap (F.basis 0) * cliffordVec F (Fin.cons 0 v) := by
  let e : Fin (n + 1) → CliffordAlgebra B.toQuadraticMap :=
    fun μ ↦ CliffordAlgebra.ι B.toQuadraticMap (F.basis μ)
  rw [cliffordBivec_apply, Fin.sum_univ_succ]
  have h0 : (∑ ν ∈ Finset.Ioi (0 : Fin (n + 1)), skewBorderMat v 0 ν • (e 0 * e ν)) =
      ∑ j : Fin n, v j • (e 0 * e j.succ) := by
    have hfilt : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.image Fin.succ := by
      ext ν
      simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h; obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr h.ne'; exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩; exact Fin.succ_pos j
    rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ Fin.succ_injective _ h)]
    simp
  have hrest : (∑ i : Fin n, ∑ ν ∈ Finset.Ioi i.succ,
      skewBorderMat v i.succ ν • (e i.succ * e ν)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun ν hν ↦ by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt (Finset.mem_Ioi.mp hν)); simp
  rw [h0, hrest, add_zero, cliffordVec_apply, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, zero_smul, zero_add, Fin.cons_succ, Finset.mul_sum,
    Algebra.mul_smul_comm]; rfl

/-- Commutator identity `(1 / 2) [e_0 v_cl, M] = B(M_W, v_W) • e_0 - B(M_W, e_0) • v_cl`
for `v_cl = cliffordVec F (Fin.cons 0 v)`. -/
theorem cliffordVec_e0_v_comm_vec (v : Fin n → ℝ) (m : Fin (n + 1) → ℝ) :
    (1 / 2 : ℝ) •
        (CliffordAlgebra.ι B.toQuadraticMap (F.basis 0) * cliffordVec F (Fin.cons 0 v) *
          cliffordVec F m -
        cliffordVec F m *
          (CliffordAlgebra.ι B.toQuadraticMap (F.basis 0) * cliffordVec F (Fin.cons 0 v))) =
      B (F.basis.equivFun.symm m) (F.basis.equivFun.symm (Fin.cons 0 v)) •
          CliffordAlgebra.ι B.toQuadraticMap (F.basis 0) -
        B (F.basis.equivFun.symm m) (F.basis 0) • cliffordVec F (Fin.cons 0 v) := by
  rw [← cliffordBivec_skewBorderMat F v, cliffordBivec_comm_vec_eq F (skewBorderMat v)
    (skewBorderMat_transpose v) m, smul_smul]
  have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [hhalf, one_smul]
  have hvec : skewBorderMat v *ᵥ (Matrix.diagonal F.sign *ᵥ m) =
      B (F.basis.equivFun.symm m) (F.basis.equivFun.symm (Fin.cons 0 v)) • Pi.single 0 (1 : ℝ) -
        B (F.basis.equivFun.symm m) (F.basis 0) • Fin.cons 0 v := by
    have hB0 : B (F.basis.equivFun.symm m) (F.basis 0) = F.sign 0 * m 0 := by
      have h0 : F.basis 0 = F.basis.equivFun.symm (Pi.single 0 1) := by
        simp [Module.Basis.equivFun_symm_apply]
      rw [h0, ← frameInner_eq_bilin]; simp [frameInner_def, Pi.single_apply]
    rw [← frameInner_eq_bilin, hB0]
    ext μ
    refine Fin.cases ?_ ?_ μ
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
        Fin.cons_zero, mul_zero, sub_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
        skewBorderMat_zero_zero, zero_mul, skewBorderMat_zero_succ, zero_add, frameInner_def,
        Fin.cons_succ, Matrix.diagonal_apply_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Matrix.diagonal_apply, Fin.succ_ne_zero, ↓reduceIte, zero_add,
          Fin.succ_inj, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
        ring
    · intro i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero, Fin.cons_succ, zero_sub,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ, skewBorderMat_succ_zero,
        skewBorderMat_succ_succ, zero_mul, Finset.sum_const_zero, add_zero,
        Matrix.diagonal_apply_eq]
      simp only [Matrix.diagonal_apply, ite_eq_right (Fin.succ_ne_zero _).symm, zero_mul,
        Finset.sum_const_zero]
      ring
  rw [hvec, map_sub, map_smul, map_smul, cliffordVec_single, one_smul]

omit [FiniteDimensional ℝ W] in
/-- Existence of solutions `(u, v)` to the `C = e_0` finite-interval Clifford beam constraints
`u(-1) = u(1) = 0`, `v_x = -2 β(x) P_V \vec{M}`, and `u_{xxx} = 2 ε_0 L_{m_0} β(x)` for any
`C¹` density `m`. -/
theorem exists_cliffordBeam_e0_constraints
    {m m' : ℝ → Fin (n + 1) → ℝ}
    (hm : ∀ y : ℝ, HasDerivAt m (m' y) y) (hm' : Continuous m') :
    ∃ u u' u'' u''' : ℝ → ℝ, ∃ v v' : ℝ → Fin n → ℝ,
      u (-1) = 0 ∧ u 1 = 0 ∧
      (∀ y : ℝ, HasDerivAt u (u' y) y) ∧
      (∀ y : ℝ, HasDerivAt u' (u'' y) y) ∧
      (∀ y : ℝ, HasDerivAt u'' (u''' y) y) ∧
      (∀ y : ℝ, HasDerivAt v (v' y) y) ∧
      (∀ y : ℝ, v' y = (-2 * beamBeta y) • Fin.tail (m y)) ∧
      (∀ y : ℝ, u''' y = 2 * F.sign 0 * chSymmOp (fun z ↦ m z 0) beamBeta y) := by
  obtain ⟨u, u', u'', u''', A, A', hu_m1, hu_p1, hu₁, hu₂, hu₃, hA, _, hA_eq, hu_eq⟩ :=
    exists_cliffordBeam_constraints F (Pi.single 0 (1 : ℝ)) hm hm'
  let v : ℝ → Fin n → ℝ := fun y j ↦ A y 0 j.succ
  let v' : ℝ → Fin n → ℝ := fun y j ↦ A' y 0 j.succ
  refine ⟨u, u', u'', u''', v, v', hu_m1, hu_p1, hu₁, hu₂, hu₃, ?_, ?_, ?_⟩
  · intro y
    rw [hasDerivAt_pi]
    intro j
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (hA y) 0) j.succ
  · intro y
    ext j
    have h0j : (0 : Fin (n + 1)) < j.succ := Fin.succ_pos j
    have h := hA_eq y 0 j.succ h0j
    simp only [v', Pi.smul_apply, smul_eq_mul, Fin.tail, Pi.single_apply,
      Fin.succ_ne_zero, ↓reduceIte, mul_zero, mul_one, zero_sub] at h ⊢
    linarith
  · intro y
    have hfi : frameInner F (vecChSymmOp m beamBeta y) (Pi.single 0 (1 : ℝ)) =
        F.sign 0 * chSymmOp (fun z ↦ m z 0) beamBeta y := by
      rw [frameInner_def]
      simp [vecChSymmOp_apply (hm y) (hasDerivAt_beamBeta y) 0, Pi.single_apply]
    rw [hu_eq y, hfi]; ring

/-- Equivalence between the zero-curvature compatibility conditions for
`b = u + λ⁻¹ β(x) e_0`, `a = e_0 v` and the `C = e_0` constraint and evolution equations
`v_x = -2 β(x) P_V \vec{M}`, `u_{xxx} = 2 ε_0 L_{m_0} β(x)`, and
`\vec{M}_t = L_{\vec{M}} u + A S \vec{M}`. -/
theorem cliffordBeam_e0_compat
    {u u' u'' u''' : ℝ → ℝ} {m m' : ℝ → Fin (n + 1) → ℝ} {v v' : ℝ → Fin n → ℝ}
    {m_t : Fin (n + 1) → ℝ} {lam x : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hx : x ∈ s) (hlam : lam ≠ 0)
    (hu₁ : ∀ y ∈ s, HasDerivAt u (u' y) y) (hu₂ : ∀ y ∈ s, HasDerivAt u' (u'' y) y)
    (hu₃ : HasDerivAt u'' (u''' x) x) (hm₁ : HasDerivAt m (m' x) x)
    (hv₁ : ∀ y ∈ s, HasDerivAt v (v' y) y) :
    let e₀ : CliffordAlgebra B.toQuadraticMap := CliffordAlgebra.ι B.toQuadraticMap (F.basis 0)
    let M : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ cliffordVec F (m y)
    let v_cl : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ cliffordVec F (Fin.cons 0 (v y))
    let b : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap) + (lam⁻¹ * beamBeta y) • e₀
    let a : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ e₀ * v_cl y
    let a' : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun y ↦ e₀ * cliffordVec F (Fin.cons 0 (v' y))
    (∀ y ∈ s, a' y + lam • (b y * M y - M y * b y) = 0 ↔
      v' y = (-2 * beamBeta y) • Fin.tail (m y)) ∧
    ((lam • cliffordVec F m_t = -(1 / 2 : ℝ) • (u''' x • (1 : CliffordAlgebra B.toQuadraticMap)) +
        (lam / 2) • (deriv (fun y ↦ M y * b y + b y * M y) x +
          M x * (u' x • (1 : CliffordAlgebra B.toQuadraticMap) +
            (lam⁻¹ * (-2 * x)) • e₀) +
          (u' x • (1 : CliffordAlgebra B.toQuadraticMap) +
            (lam⁻¹ * (-2 * x)) • e₀) * M x +
          (a x * M x - M x * a x))) ↔
      (u''' x = 2 * F.sign 0 * chSymmOp (fun y ↦ m y 0) beamBeta x ∧
        m_t = vecChSymmOp m u x +
          skewBorderMat (v x) *ᵥ (Matrix.diagonal F.sign *ᵥ m x))) := by
  intro e₀ M v_cl b a a'
  have hxs : s ∈ 𝓝 x := hs.mem_nhds hx
  obtain ⟨_, _, _, _, _, hcompat₂_iff, hcompat₁_iff⟩ :=
    general_cliffordBeam_compat F m_t (alpha := 0) hxs hlam
      (fun y _ ↦ hasDerivAt_beamBeta y) (fun y _ ↦ hasDerivAt_beamBeta_deriv y)
      (hasDerivAt_beamBeta_second_deriv x) hu₁ hu₂ hu₃ hm₁
      (fun y hy ↦ hasDerivAt_skewBorderMat (hv₁ y hy))
      (fun y _ ↦ skewBorderMat_transpose (v y)) (by simp) (c := Pi.single 0 1)
  have ha_eq : a = fun y ↦ cliffordBivec F (skewBorderMat (v y)) :=
    funext fun y ↦ (cliffordBivec_skewBorderMat F (v y)).symm
  have ha'_eq : a' = fun y ↦ cliffordBivec F (skewBorderMat (v' y)) :=
    funext fun y ↦ (cliffordBivec_skewBorderMat F (v' y)).symm
  have hb_eq : b = fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap) +
      (lam⁻¹ * beamBeta y) • cliffordVec F (Pi.single 0 1) :=
    funext fun y ↦ by simp [b, e₀]
  have hfi : frameInner F (vecChSymmOp m beamBeta x) (Pi.single 0 1) =
      F.sign 0 * chSymmOp (fun y ↦ m y 0) beamBeta x := by
    rw [frameInner_def]; simp [vecChSymmOp_apply hm₁ (hasDerivAt_beamBeta x) 0, Pi.single_apply]
  have hevol_vec := cliffordBeam_evol_iff_vec F (skewBorderMat (v x))
    (skewBorderMat_transpose (v x)) hm₁ (hu₁ x hx) (m_t := m_t)
  refine ⟨?_, ?_⟩
  · intro y hy
    rw [ha'_eq, hb_eq, hcompat₂_iff y hy, skewBorderMat_constraint_iff]
  · rw [ha_eq, hb_eq]
    dsimp only [M]
    rw [← hevol_vec]
    simpa [e₀, hfi, mul_assoc] using hcompat₁_iff

/-- Finite-interval Clifford beam specialization `C = e_0` on `[-1, 1]`:
connects the Clifford algebra evolution equation
`M_t = L_M u + B(M_W, v_W) e_0 - B(M_W, e_0) v_cl`, its vector form
`\vec{M}_t = L_{\vec{M}} u + A S \vec{M}` with bordered skew-symmetric matrix `A`, the
constraints `v_x = -2 β(x) P_V \vec{M}` and `u_{xxx} = 2 ε_0 L_{m_0} β(x)`, and
`zeroCurvature_of_compat`. -/
theorem cliffordBeam_e0_finiteInterval
    {u u' u'' u''' : ℝ → ℝ} {m m' : ℝ → Fin (n + 1) → ℝ} {v v' : ℝ → Fin n → ℝ}
    {m_t : Fin (n + 1) → ℝ} {lam x : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hx : x ∈ s) (hlam : lam ≠ 0)
    (hu₁ : ∀ y ∈ s, HasDerivAt u (u' y) y) (hu₂ : ∀ y ∈ s, HasDerivAt u' (u'' y) y)
    (hu₃ : HasDerivAt u'' (u''' x) x) (hm₁ : HasDerivAt m (m' x) x)
    (hv₁ : ∀ y ∈ s, HasDerivAt v (v' y) y)
    (hv_eq : ∀ y ∈ s, v' y = (-2 * beamBeta y) • Fin.tail (m y))
    (hu_eq : u''' x = 2 * F.sign 0 * chSymmOp (fun y ↦ m y 0) beamBeta x)
    (hm_t : m_t = vecChSymmOp m u x +
      skewBorderMat (v x) *ᵥ (Matrix.diagonal F.sign *ᵥ m x)) :
    let e₀ : CliffordAlgebra B.toQuadraticMap := CliffordAlgebra.ι B.toQuadraticMap (F.basis 0)
    let M : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ cliffordVec F (m y)
    let v_cl : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ cliffordVec F (Fin.cons 0 (v y))
    let b : ℝ → CliffordAlgebra B.toQuadraticMap :=
      fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap) + (lam⁻¹ * beamBeta y) • e₀
    let a : ℝ → CliffordAlgebra B.toQuadraticMap := fun y ↦ e₀ * v_cl y
    cliffordVec F m_t =
      chSymmOp M (fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap)) x +
        B (F.basis.equivFun.symm (m x)) (F.basis.equivFun.symm (Fin.cons 0 (v x))) • e₀ -
        B (F.basis.equivFun.symm (m x)) (F.basis 0) • v_cl x ∧
    ∀ {φ φ' : ℝ → CliffordAlgebra B.toQuadraticMap},
      (∀ y ∈ s, HasDerivAt φ (φ' y) y) →
      (∀ y ∈ s, HasDerivAt φ' ((lam • M y) * φ y) y) →
      deriv (deriv (deformFlow a b φ)) x =
        (lam • M x) * deformFlow a b φ x + lam • (cliffordVec F m_t * φ x) := by
  intro e₀ M v_cl b a
  have hux : HasDerivAt u (u' x) x := hu₁ x hx
  constructor
  · have hcomm : cliffordVec F (skewBorderMat (v x) *ᵥ (Matrix.diagonal F.sign *ᵥ m x)) =
        B (F.basis.equivFun.symm (m x)) (F.basis.equivFun.symm (Fin.cons 0 (v x))) • e₀ -
          B (F.basis.equivFun.symm (m x)) (F.basis 0) • v_cl x := by
      calc cliffordVec F (skewBorderMat (v x) *ᵥ (Matrix.diagonal F.sign *ᵥ m x))
          = (1 / 2 : ℝ) •
              (cliffordBivec F (skewBorderMat (v x)) * cliffordVec F (m x) -
                cliffordVec F (m x) * cliffordBivec F (skewBorderMat (v x))) := by
            rw [cliffordBivec_comm_vec_eq F (skewBorderMat (v x))
              (skewBorderMat_transpose (v x)) (m x), smul_smul]; norm_num
        _ = (1 / 2 : ℝ) •
              (e₀ * v_cl x * cliffordVec F (m x) - cliffordVec F (m x) * (e₀ * v_cl x)) := by
            rw [cliffordBivec_skewBorderMat F (v x)]
        _ = B (F.basis.equivFun.symm (m x)) (F.basis.equivFun.symm (Fin.cons 0 (v x))) • e₀ -
              B (F.basis.equivFun.symm (m x)) (F.basis 0) • v_cl x :=
            cliffordVec_e0_v_comm_vec F (v x) (m x)
    rw [hm_t, map_add, cliffordVec_vecChSymmOp F hm₁ hux, hcomm, add_sub_assoc]
  · intro φ φ' hφ₁ hφ₂
    have ha_eq : a = fun y ↦ cliffordBivec F (skewBorderMat (v y)) :=
      funext fun y ↦ (cliffordBivec_skewBorderMat F (v y)).symm
    have hb_eq : b = fun y ↦ u y • (1 : CliffordAlgebra B.toQuadraticMap) +
        (lam⁻¹ * beamBeta y) • cliffordVec F (Pi.single 0 1) :=
      funext fun y ↦ by simp [b, e₀]
    rw [ha_eq, hb_eq]
    refine cliffordBeam_finiteInterval_zeroCurvature F hs hx hlam hu₁ hu₂ hu₃ hm₁
      (fun y hy ↦ hasDerivAt_skewBorderMat (hv₁ y hy))
      (fun y _ ↦ skewBorderMat_transpose (v y))
      (fun y hy ↦ (skewBorderMat_constraint_iff (v' y) (m y) (beamBeta y)).mpr (hv_eq y hy))
      ?_ hm_t hφ₁ hφ₂
    have hfi : frameInner F (vecChSymmOp m beamBeta x) (Pi.single 0 1) =
        F.sign 0 * chSymmOp (fun y ↦ m y 0) beamBeta x := by
      rw [frameInner_def]; simp [vecChSymmOp_apply hm₁ (hasDerivAt_beamBeta x) 0, Pi.single_apply]
    rw [hfi, hu_eq]; ring

end SpecializationE0

end Papers.arxiv_2509_14639
