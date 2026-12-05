module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Guarino, Yannis Voet, Pablo
   Antolin, Annalisa Buffa, "Stabilization techniques for immersogeometric analysis of plate and
   shell problems in explicit dynamics", arXiv:2509.00522 (v1),
   https://arxiv.org/abs/2509.00522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00522.Stabilization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Mass Assembly Bridge, Kirchhoff Zero-Shear Kinematics, and Section 5 Benchmarks

Formalizes the assembly bridge connecting the continuous shell inertia form to the consistent
mass matrix, general Kirchhoff–Love zero-shear kinematics, and the analytical benchmark
constructions of Section 5 (`Article.tex:465-1030`) of Guarino–Voet–Antolin–Buffa
(`arXiv:2509.00522v1`):

1. **Semi-discrete assembly & harmonic witness
   (`\eqref{eq: Mu_M_theta}`, `\eqref{eq: CFL_condition}`):**
   exact equality between `rmInertiaBilinear` evaluated on semi-discrete fields `(u_h, θ_h)` and
   the quadratic pairing against `consistentMassMatrix`, plus an explicit harmonic-mode witness
   satisfying `IsSemiDiscreteSolution` and `SatisfiesCFLCondition`.
2. **Kirchhoff–Love zero-shear rotation (`Article.tex:473, 693, 813`)**:
   for any regular surface `F`, defining `θ_K = -∑_α (a₃ · u_{,α}) a^α` guarantees
   `a₃ · θ_K = 0`, `rmShearStrain F u θ_K = 0`, and `generalizedShearStress = 0`, specializing
   on flat plates to `-∑_α w_{,α} a^α`.
3. **Example 4 (`ex: fuselage_window`, `Article.tex:799-835`)**:
   exact geometry of the cylindrical fuselage panel `fuselageParam R`, verifying regularity,
   first/second fundamental forms, `SatisfiesAngleCond`, `minRadiusOfCurvature = R`,
   admissible slenderness `η > 1/2`, and joint non-vacuity of the main mass-matrix,
   elasticity, and lumping theorems on a non-flat curved shell with a linear B-spline basis.
4. **Examples 1, 2, 3, and 5 (`Article.tex:469-956`)**:
   manufactured displacement fields and exact potential-derivative identities explaining why
   the prescribed rotated-plate and B-pillar loads are orthogonal to Kirchhoff–Love virtual
   displacements.

## Source correspondence

* Section 3 (`Article.tex:344-368`, `\eqref{eq: semi_discrete_pb}`, `\eqref{eq: Mu_M_theta}`)
* Section 5, Examples 1–5 (`Article.tex:465-1030`, `\eqref{eq: exact_sol_cut_out}`,
  `\eqref{eq: manufactured_sol_fuselage}`)

## Formalization Notes

None in Section 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00522

open Elasticity Matrix MeasureTheory ParametricSurface WithLp
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

/-! ### 1. Continuous-to-discrete mass assembly bridge and harmonic ODE witness -/

section AssemblyAndODE

/-- Flatten displacement coefficients `uCoeffs : Fin m → ℝ³` and rotation coefficients
`θCoeffs : Fin m → ℝ²` into a single global degree-of-freedom vector. -/
def shellDofVec {m : ℕ} (uCoeffs : Fin m → EuclideanSpace ℝ (Fin 3))
    (θCoeffs : Fin m → Fin 2 → ℝ) : (Fin m × Fin 3) ⊕ (Fin m × Fin 2) → ℝ :=
  Sum.elim (fun p ↦ uCoeffs p.1 p.2) (fun p ↦ θCoeffs p.1 p.2)

@[simp, grind =]
theorem shellDofVec_inl {m : ℕ} (uCoeffs : Fin m → EuclideanSpace ℝ (Fin 3))
    (θCoeffs : Fin m → Fin 2 → ℝ) (i : Fin m) (k : Fin 3) :
    shellDofVec uCoeffs θCoeffs (Sum.inl (i, k)) = uCoeffs i k := by rfl

@[simp, grind =]
theorem shellDofVec_inr {m : ℕ} (uCoeffs : Fin m → EuclideanSpace ℝ (Fin 3))
    (θCoeffs : Fin m → Fin 2 → ℝ) (i : Fin m) (α : Fin 2) :
    shellDofVec uCoeffs θCoeffs (Sum.inr (i, α)) = θCoeffs i α := by rfl

/-- **Consistent mass assembly identity (`\eqref{eq: Mu_M_theta}`, `Article.tex:355-368`):**
evaluating `rmInertiaBilinear` on semi-discrete displacement/rotation expansions `(u_h, θ_h)`
and `(v_h, φ_h)` recovers the exact matrix pairing with `consistentMassMatrix`. -/
theorem rmInertiaBilinear_discrete_eq {m : ℕ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hmS : MeasurableSet S)
    (hnc : ∀ ξ ∈ S, normalCross F ξ ≠ 0)
    (rhou rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (B : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hintU : ∀ i j, IntegrableOn (fun ξ ↦ rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) S)
    (hintT : ∀ α β i j, IntegrableOn
      (fun ξ ↦ rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β * surfaceAreaElement F ξ)
      S)
    (uCoeffs vCoeffs : Fin m → EuclideanSpace ℝ (Fin 3))
    (θCoeffs φCoeffs : Fin m → Fin 2 → ℝ) :
    rmInertiaBilinear rhou rhotheta S F
        (discreteDisplacement B uCoeffs) (discreteRotation F B θCoeffs)
        (discreteDisplacement B vCoeffs) (discreteRotation F B φCoeffs) =
      shellDofVec uCoeffs θCoeffs ⬝ᵥ
        (consistentMassMatrix F S rhou rhotheta B *ᵥ shellDofVec vCoeffs φCoeffs) := by
  let fU : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    rhou ξ * ⟪discreteDisplacement B uCoeffs ξ, discreteDisplacement B vCoeffs ξ⟫_ℝ *
      surfaceAreaElement F ξ
  let fT : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    rhotheta ξ * ⟪discreteRotation F B θCoeffs ξ, discreteRotation F B φCoeffs ξ⟫_ℝ *
      surfaceAreaElement F ξ
  have hU_pt : ∀ ξ,
      fU ξ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin 3,
        (uCoeffs i k * vCoeffs j k) * (rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) := by
    intro ξ
    have hdisp : ⟪discreteDisplacement B uCoeffs ξ, discreteDisplacement B vCoeffs ξ⟫_ℝ =
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin 3,
          (B i ξ * B j ξ) * (uCoeffs i k * vCoeffs j k) := by
      rw [discreteDisplacement_def, discreteDisplacement_def, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp only [fU, hdisp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hT_pt : ∀ ξ ∈ S,
      fT ξ = ∑ α : Fin 2, ∑ β : Fin 2, ∑ i : Fin m, ∑ j : Fin m,
        (θCoeffs i α * φCoeffs j β) *
          (rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β * surfaceAreaElement F ξ) := by
    intro ξ hξ
    have hrot : ⟪discreteRotation F B θCoeffs ξ, discreteRotation F B φCoeffs ξ⟫_ℝ =
        ∑ α : Fin 2, ∑ β : Fin 2, ∑ i : Fin m, ∑ j : Fin m,
          (θCoeffs i α * φCoeffs j β) * (B i ξ * B j ξ * invFirstFundForm F ξ α β) := by
      rw [discreteRotation_def, discreteRotation_def, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      rw [inner_contravariantBasis_contravariantBasis (hnc ξ hξ) α β]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [show fT ξ = rhotheta ξ *
        ⟪discreteRotation F B θCoeffs ξ, discreteRotation F B φCoeffs ξ⟫_ℝ *
        surfaceAreaElement F ξ from rfl, hrot]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hfU_int : IntegrableOn fU S := by
    have hfun : fU = fun ξ ↦ ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin 3,
        (uCoeffs i k * vCoeffs j k) * (rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) :=
      funext hU_pt
    rw [hfun]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ (hintU i j).const_mul _
  have hfT_int : IntegrableOn fT S := by
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ i : Fin m, ∑ j : Fin m,
        (θCoeffs i α * φCoeffs j β) *
          (rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β * surfaceAreaElement F ξ)
    have hg_int : IntegrableOn g S :=
      integrable_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦
        integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          (hintT α β i j).const_mul _
    exact hg_int.congr_fun (fun ξ hξ ↦ (hT_pt ξ hξ).symm) hmS
  have hsplit : rmInertiaBilinear rhou rhotheta S F
      (discreteDisplacement B uCoeffs) (discreteRotation F B θCoeffs)
      (discreteDisplacement B vCoeffs) (discreteRotation F B φCoeffs) =
      (∫ ξ in S, fU ξ) + ∫ ξ in S, fT ξ := by
    rw [rmInertiaBilinear_def]
    have hfun : (fun ξ ↦
        (rhou ξ * ⟪discreteDisplacement B uCoeffs ξ, discreteDisplacement B vCoeffs ξ⟫_ℝ +
          rhotheta ξ * ⟪discreteRotation F B θCoeffs ξ, discreteRotation F B φCoeffs ξ⟫_ℝ) *
          surfaceAreaElement F ξ) = fun ξ ↦ fU ξ + fT ξ := by
      ext ξ; simp only [fU, fT]; ring
    rw [hfun, integral_add hfU_int hfT_int]
  have hIU : (∫ ξ in S, fU ξ) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin 3,
        uCoeffs i k * dispMassBlock F S rhou B i j * vCoeffs j k := by
    rw [show (fun ξ ↦ fU ξ) = fun ξ ↦ ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin 3,
        (uCoeffs i k * vCoeffs j k) * (rhou ξ * B i ξ * B j ξ * surfaceAreaElement F ξ) from
      funext hU_pt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ (hintU i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ (hintU i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hintU i j).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, ← dispMassBlock_apply]
    ring
  have hIT : (∫ ξ in S, fT ξ) =
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ i : Fin m, ∑ j : Fin m,
        θCoeffs i α * rotMassBlock F S rhotheta B α β i j * φCoeffs j β := by
    have hcongr : (∫ ξ in S, fT ξ) = ∫ ξ in S,
        ∑ α : Fin 2, ∑ β : Fin 2, ∑ i : Fin m, ∑ j : Fin m,
          (θCoeffs i α * φCoeffs j β) *
            (rhotheta ξ * B i ξ * B j ξ * invFirstFundForm F ξ α β * surfaceAreaElement F ξ) :=
      setIntegral_congr_fun hmS hT_pt
    rw [hcongr]
    rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hintT α β i j).const_mul _]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_finsetSum _ fun β _ ↦ integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hintT α β i j).const_mul _]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hintT α β i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hintT α β i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, ← rotMassBlock_apply]
    ring
  have hRHS :
      shellDofVec uCoeffs θCoeffs ⬝ᵥ
          (consistentMassMatrix F S rhou rhotheta B *ᵥ shellDofVec vCoeffs φCoeffs) =
        (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin 3,
          uCoeffs i k * dispMassBlock F S rhou B i j * vCoeffs j k) +
        (∑ α : Fin 2, ∑ β : Fin 2, ∑ i : Fin m, ∑ j : Fin m,
          θCoeffs i α * rotMassBlock F S rhotheta B α β i j * φCoeffs j β) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, consistentMassMatrix_def,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, Fintype.sum_prod_type, dispMassMatrix_apply, rotMassMatrix_apply,
      shellDofVec_inl, shellDofVec_inr]
    congr 1
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hswap : (∑ i : Fin m, ∑ j : Fin m, ∑ β : Fin 2,
            θCoeffs i α * (rotMassBlock F S rhotheta B α β i j * φCoeffs j β)) =
          ∑ i : Fin m, ∑ β : Fin 2, ∑ j : Fin m,
            θCoeffs i α * (rotMassBlock F S rhotheta B α β i j * φCoeffs j β) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  rw [hsplit, hIU, hIT, hRHS]

/-- Non-vacuity witness for `IsSemiDiscreteSolution` and `SatisfiesCFLCondition` via a
single-mode undamped harmonic oscillator `ü + ω² u = 0`. -/
theorem exists_semiDiscreteSolution_and_cfl :
    let ω : ℝ := 2
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ ω ^ 2)
    let u : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.sin (ω * t)
    let udot : ℝ → Fin 1 → ℝ := fun t _ ↦ ω * Real.cos (ω * t)
    let uddot : ℝ → Fin 1 → ℝ := fun t _ ↦ -(ω ^ 2 * Real.sin (ω * t))
    IsSemiDiscreteSolution M K u udot uddot 0 0 1 (fun _ ↦ 0) (fun _ ↦ ω) ∧
      SatisfiesCFLCondition (1 / 2) 2 ω := by
  intro ω M K u udot uddot
  refine ⟨?_, ?_⟩
  · rw [isSemiDiscreteSolution_iff]
    refine ⟨fun t _ i ↦ ⟨?_, ?_⟩, fun t _ ↦ ?_, ?_, ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have h2 : HasDerivAt (fun s ↦ u s i) (udot t i) t := by
        have h := (Real.hasDerivAt_sin (ω * t)).comp t h1
        rwa [mul_comm (Real.cos (ω * t)) ω] at h
      exact h2
    · have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have h2 := ((Real.hasDerivAt_cos (ω * t)).comp t h1).const_mul ω
      have hdeq : ω * (-Real.sin (ω * t) * ω) = -(ω ^ 2 * Real.sin (ω * t)) := by ring
      rwa [hdeq] at h2
    · ext i
      fin_cases i
      simp [M, K, u, uddot]
    · ext i; simp [u]
    · ext i; simp [udot]
  · rw [satisfiesCFLCondition_iff]
    norm_num [ω]

end AssemblyAndODE

/-! ### 2. General Kirchhoff–Love zero-shear rotation -/

section KirchhoffShearZero

/-- Kirchhoff–Love rotation vector field `θ_K(p) = -∑_α (a₃(p) · u_{,α}(p)) a^α(p)`
(`Article.tex:473, 693, 813`). -/
def kirchhoffRotation (F u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  -∑ α : Fin 2, ⟪unitNormal F p, surfPartialDeriv u p α⟫_ℝ • contravariantBasis F p α

theorem kirchhoffRotation_def (F u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    kirchhoffRotation F u p =
      -∑ α : Fin 2, ⟪unitNormal F p, surfPartialDeriv u p α⟫_ℝ • contravariantBasis F p α := by
  rfl

/-- The Kirchhoff rotation satisfies the Reissner–Mindlin orthogonality constraint
`a₃ · θ_K = 0`. -/
theorem inner_unitNormal_kirchhoffRotation
    (F u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitNormal F p, kirchhoffRotation F u p⟫_ℝ = 0 := by
  rw [kirchhoffRotation_def, inner_neg_right, inner_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have h := inner_contravariantBasis_unitNormal F p α
  rw [real_inner_comm] at h
  rw [real_inner_smul_right, h, mul_zero]

/-- **Kirchhoff zero-shear identity (`Article.tex:473, 693, 813`):**
at every regular point (`normalCross F p ≠ 0`), the Kirchhoff rotation `θ_K` makes all
transverse shear strains vanish identically (`γ_β = 0`). -/
theorem rmShearStrain_kirchhoffRotation_eq_zero
    {F u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F p ≠ 0) (β : Fin 2) :
    rmShearStrain F u (kirchhoffRotation F u) p β = 0 := by
  rw [rmShearStrain_def, kirchhoffRotation_def, inner_neg_right, inner_sum]
  have hsum : (∑ α : Fin 2, ⟪paramTangent F p β,
      ⟪unitNormal F p, surfPartialDeriv u p α⟫_ℝ • contravariantBasis F p α⟫_ℝ) =
      ⟪unitNormal F p, surfPartialDeriv u p β⟫_ℝ := by
    have hterm : ∀ α : Fin 2, ⟪paramTangent F p β,
        ⟪unitNormal F p, surfPartialDeriv u p α⟫_ℝ • contravariantBasis F p α⟫_ℝ =
        if α = β then ⟪unitNormal F p, surfPartialDeriv u p β⟫_ℝ else 0 := fun α ↦ by
      have hdual := inner_contravariantBasis_paramTangent hnc α β
      rw [real_inner_comm] at hdual
      rw [real_inner_smul_right, hdual]
      split_ifs with h
      · subst h; simp
      · simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum, add_neg_cancel]

/-- Consequently, the generalized transverse shear stress vanishes for `θ_K`. -/
theorem generalizedShearStress_kirchhoffRotation_eq_zero (alphas τ mu : ℝ)
    {F u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F p ≠ 0) (α : Fin 2) :
    generalizedShearStress alphas τ mu F u (kirchhoffRotation F u) p α = 0 := by
  rw [generalizedShearStress_apply]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [rmShearStrain_kirchhoffRotation_eq_zero hnc β, mul_zero]

/-- On a flat plate `F(ξ) = (ξ₁, ξ₂, 0)` with purely transverse displacement `u(ξ) = w(ξ) e₃`,
`kirchhoffRotation` reduces to `-∑_α w_{,α}(p) a^α` (`Article.tex:473, 693`). -/
theorem kirchhoffRotation_planarPlate {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hw : DifferentiableAt ℝ w p) :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun ξ ↦ toLp 2 ![ξ 0, ξ 1, 0]
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun ξ ↦ w ξ • EuclideanSpace.single 2 1
    kirchhoffRotation F u p =
      -∑ α : Fin 2, fderiv ℝ w p (EuclideanSpace.single α 1) • contravariantBasis F p α := by
  intro F u
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hF_fun : F = fun ξ ↦ P0 ξ • e0 + P1 ξ • e1 := by
    ext ξ k; fin_cases k <;> simp [F, P0, P1, e0, e1]
  have hfderivF : fderiv ℝ F p = P0.smulRight e0 + P1.smulRight e1 := by
    rw [hF_fun, ((P0.hasFDerivAt (x := p)).smul_const e0).fun_add
      ((P1.hasFDerivAt (x := p)).smul_const e1) |>.fderiv]
  have htan0 : paramTangent F p 0 = e0 := by
    rw [paramTangent_def, hfderivF]; ext k; fin_cases k <;> simp [P0, P1, e0, e1]
  have htan1 : paramTangent F p 1 = e1 := by
    rw [paramTangent_def, hfderivF]; ext k; fin_cases k <;> simp [P0, P1, e0, e1]
  have hnc_eq : normalCross F p = e2 := by
    rw [normalCross_def, htan0, htan1]; ext k; fin_cases k <;> simp [cross_apply, e0, e1, e2]
  have hnorm : ‖e2‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖e2 i‖ ^ 2 = 1 := by
      simp [e2, EuclideanSpace.single]
    rw [hsum, Real.sqrt_one]
  have hun : unitNormal F p = e2 := by
    rw [unitNormal_def, hnc_eq, hnorm, inv_one, one_smul]
  have hu_deriv : ∀ α : Fin 2,
      surfPartialDeriv u p α = fderiv ℝ w p (EuclideanSpace.single α 1) • e2 := fun α ↦ by
    rw [surfPartialDeriv_def, show u = fun ξ ↦ w ξ • e2 from rfl,
      (hw.hasFDerivAt.smul_const e2).fderiv]
    simp
  have he22 : ⟪e2, e2⟫_ℝ = 1 := by
    simp [e2, EuclideanSpace.single]
  rw [kirchhoffRotation_def]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hun, hu_deriv α, real_inner_smul_right, he22, mul_one]

end KirchhoffShearZero

/-! ### 3. Example 4: Cylindrical fuselage shell geometry and joint non-vacuity -/

section FuselageShell

/-- Cylindrical fuselage mid-surface parameterization
`F(ξ₁, ξ₂) = (ξ₁ - 1/2, R sin(ξ₂ - 1/2), R cos(ξ₂ - 1/2))` (`Article.tex:803-809`). -/
def fuselageParam (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![ξ 0 - 1 / 2, R * Real.sin (ξ 1 - 1 / 2), R * Real.cos (ξ 1 - 1 / 2)]

theorem fuselageParam_def (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    fuselageParam R ξ =
      toLp 2 ![ξ 0 - 1 / 2, R * Real.sin (ξ 1 - 1 / 2), R * Real.cos (ξ 1 - 1 / 2)] := by rfl

private lemma fuselageParam_eq_linComb (R : ℝ) :
    fuselageParam R = fun q ↦
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) q - 1 / 2) •
          EuclideanSpace.single 0 (1 : ℝ) +
        (R * Real.sin ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) q - 1 / 2)) •
          EuclideanSpace.single 1 (1 : ℝ) +
        (R * Real.cos ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) q - 1 / 2)) •
          EuclideanSpace.single 2 (1 : ℝ) := by
  ext q k
  fin_cases k <;> simp [fuselageParam_def, EuclideanSpace.single]

private lemma fuselageParam_hasFDerivAt (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    HasFDerivAt (fuselageParam R)
      (P0.smulRight (EuclideanSpace.single 0 1) +
        ((R * Real.cos (ξ 1 - 1 / 2)) • P1).smulRight (EuclideanSpace.single 1 1) +
        (-(R * Real.sin (ξ 1 - 1 / 2)) • P1).smulRight (EuclideanSpace.single 2 1)) ξ := by
  intro P0 P1
  rw [fuselageParam_eq_linComb R]
  have hd0 : HasFDerivAt (fun q ↦ P0 q - 1 / 2) P0 ξ :=
    P0.hasFDerivAt.sub_const (1 / 2)
  have hd_arg : HasFDerivAt (fun q ↦ P1 q - 1 / 2) P1 ξ :=
    P1.hasFDerivAt.sub_const (1 / 2)
  have hd_sin : HasFDerivAt (fun q ↦ R * Real.sin (P1 q - 1 / 2))
      ((R * Real.cos (ξ 1 - 1 / 2)) • P1) ξ := by
    have hs := (Real.hasDerivAt_sin (P1 ξ - 1 / 2)).comp_hasFDerivAt ξ hd_arg
    have hsm := hs.const_mul R
    rwa [show R • (Real.cos (P1 ξ - 1 / 2) • P1) = (R * Real.cos (ξ 1 - 1 / 2)) • P1 by
      ext v; simp [P1]; ring] at hsm
  have hd_cos : HasFDerivAt (fun q ↦ R * Real.cos (P1 q - 1 / 2))
      (-(R * Real.sin (ξ 1 - 1 / 2)) • P1) ξ := by
    have hc := (Real.hasDerivAt_cos (P1 ξ - 1 / 2)).comp_hasFDerivAt ξ hd_arg
    have hcm := hc.const_mul R
    rwa [show R • (-Real.sin (P1 ξ - 1 / 2) • P1) = (-(R * Real.sin (ξ 1 - 1 / 2))) • P1 by
      ext v; simp [P1]; ring] at hcm
  exact ((hd0.smul_const (EuclideanSpace.single 0 1)).fun_add
    (hd_sin.smul_const (EuclideanSpace.single 1 1))).fun_add
    (hd_cos.smul_const (EuclideanSpace.single 2 1))

/-- Smoothness (`C^2`) of the fuselage parameterization everywhere on `ℝ²`. -/
theorem fuselageParam_contDiff (R : ℝ) : ContDiff ℝ 2 (fuselageParam R) := by
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  rw [fuselageParam_eq_linComb R]
  have h0 : ContDiff ℝ 2 (fun q ↦ P0 q - 1 / 2) := P0.contDiff.sub contDiff_const
  have ha : ContDiff ℝ 2 (fun q ↦ P1 q - 1 / 2) := P1.contDiff.sub contDiff_const
  have h1 : ContDiff ℝ 2 (fun q ↦ R * Real.sin (P1 q - 1 / 2)) :=
    contDiff_const.mul (Real.contDiff_sin.comp ha)
  have h2 : ContDiff ℝ 2 (fun q ↦ R * Real.cos (P1 q - 1 / 2)) :=
    contDiff_const.mul (Real.contDiff_cos.comp ha)
  exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).add (h2.smul contDiff_const)

/-- Covariant tangent vectors of `fuselageParam R`. -/
theorem fuselageParam_paramTangent (R : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    paramTangent (fuselageParam R) ξ 0 = toLp 2 ![1, 0, 0] ∧
      paramTangent (fuselageParam R) ξ 1 =
        toLp 2 ![0, R * Real.cos (ξ 1 - 1 / 2), -(R * Real.sin (ξ 1 - 1 / 2))] := by
  have hf := (fuselageParam_hasFDerivAt R ξ).fderiv
  constructor <;> · rw [paramTangent_def, hf]; ext k; fin_cases k <;> simp [EuclideanSpace.single]

/-- Cross product `a₁ × a₂` and surface unit normal of `fuselageParam R` (`0 < R`). -/
theorem fuselageParam_normal_and_area {R : ℝ} (hR : 0 < R) (ξ : EuclideanSpace ℝ (Fin 2)) :
    normalCross (fuselageParam R) ξ =
        toLp 2 ![0, R * Real.sin (ξ 1 - 1 / 2), R * Real.cos (ξ 1 - 1 / 2)] ∧
      normalCross (fuselageParam R) ξ ≠ 0 ∧
      unitNormal (fuselageParam R) ξ =
        toLp 2 ![0, Real.sin (ξ 1 - 1 / 2), Real.cos (ξ 1 - 1 / 2)] ∧
      surfaceAreaElement (fuselageParam R) ξ = R := by
  obtain ⟨ht0, ht1⟩ := fuselageParam_paramTangent R ξ
  have hnc_eq : normalCross (fuselageParam R) ξ =
      toLp 2 ![0, R * Real.sin (ξ 1 - 1 / 2), R * Real.cos (ξ 1 - 1 / 2)] := by
    rw [normalCross_def, ht0, ht1]
    ext k; fin_cases k <;> simp [cross_apply]
  have hnorm_sq : ‖normalCross (fuselageParam R) ξ‖ ^ 2 = R ^ 2 := by
    rw [hnc_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖(0 : ℝ)‖ ^ 2 + ‖R * Real.sin (ξ 1 - 1 / 2)‖ ^ 2 +
      ‖R * Real.cos (ξ 1 - 1 / 2)‖ ^ 2 = R ^ 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.norm_eq_abs, sq_abs]
    have hsc := Real.sin_sq_add_cos_sq (ξ 1 - 1 / 2)
    nlinarith
  have hnorm : ‖normalCross (fuselageParam R) ξ‖ = R := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq, Real.sqrt_sq hR.le]
  have harea : surfaceAreaElement (fuselageParam R) ξ = R := by
    rw [surfaceAreaElement_def, hnorm]
  have hnc_ne : normalCross (fuselageParam R) ξ ≠ 0 :=
    (surfaceAreaElement_ne_zero_iff (fuselageParam R) ξ).mp (by rw [harea]; exact hR.ne')
  have hun : unitNormal (fuselageParam R) ξ =
      toLp 2 ![0, Real.sin (ξ 1 - 1 / 2), Real.cos (ξ 1 - 1 / 2)] := by
    rw [unitNormal_def, hnorm, hnc_eq]
    ext k; fin_cases k <;> simp [hR.ne']
  exact ⟨hnc_eq, hnc_ne, hun, harea⟩

/-- First fundamental form and contravariant metric of `fuselageParam R` (`0 < R`). -/
theorem fuselageParam_metric {R : ℝ} (hR : 0 < R) (ξ : EuclideanSpace ℝ (Fin 2)) :
    firstFundForm (fuselageParam R) ξ = Matrix.diagonal ![1, R ^ 2] ∧
      invFirstFundForm (fuselageParam R) ξ = Matrix.diagonal ![1, (R ^ 2)⁻¹] := by
  obtain ⟨ht0, ht1⟩ := fuselageParam_paramTangent R ξ
  have hsc := Real.sin_sq_add_cos_sq (ξ 1 - 1 / 2)
  have hI : firstFundForm (fuselageParam R) ξ = Matrix.diagonal ![1, R ^ 2] := by
    ext α β
    rw [firstFundForm_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three]
    rcases (by fin_cases α <;> simp : α = 0 ∨ α = 1) with rfl | rfl <;>
      rcases (by fin_cases β <;> simp : β = 0 ∨ β = 1) with rfl | rfl
    · simp [ht0]
    · simp [ht0, ht1]
    · simp [ht0, ht1]
    · rw [ht1]
      change 0 * 0 + (R * Real.cos (ξ 1 - 1 / 2)) * (R * Real.cos (ξ 1 - 1 / 2)) +
        (-(R * Real.sin (ξ 1 - 1 / 2))) * (-(R * Real.sin (ξ 1 - 1 / 2))) = R ^ 2
      nlinarith
  have hInv : invFirstFundForm (fuselageParam R) ξ = Matrix.diagonal ![1, (R ^ 2)⁻¹] := by
    rw [invFirstFundForm_def, hI]
    refine Matrix.inv_eq_right_inv ?_
    ext α β
    fin_cases α <;> fin_cases β <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hR.ne']
  exact ⟨hI, hInv⟩

/-- The orthogonal cylindrical coordinates of `fuselageParam R` satisfy `SatisfiesAngleCond`
everywhere for every `R > 0`. -/
theorem fuselageParam_satisfiesAngleCond {R : ℝ} (hR : 0 < R) (ξ : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesAngleCond (fuselageParam R) ξ := by
  have hnc := (fuselageParam_normal_and_area hR ξ).2.1
  rw [satisfiesAngleCond_iff_metricDiagGt hnc, (fuselageParam_metric hR ξ).1]
  simp [hR]

/-- Second fundamental form, normal curvature, and minimum radius of curvature `R_min = R`
of `fuselageParam R` (`Article.tex:810`: *"where $R = 1$ m is the radius of curvature"*). -/
theorem fuselageParam_curvature_and_radius {R : ℝ} (hR : 0 < R) (ξ : EuclideanSpace ℝ (Fin 2)) :
    secondFundFormMat (fuselageParam R) ξ = Matrix.diagonal ![0, -R] ∧
      secondFundFormMat (fuselageParam R) ξ ≠ 0 ∧
      maxAbsNormalCurvature (fuselageParam R) ξ = R⁻¹ ∧
      minRadiusOfCurvature (fuselageParam R) ξ = R := by
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hd_arg : HasFDerivAt (fun q ↦ P1 q - 1 / 2) P1 ξ := P1.hasFDerivAt.sub_const (1 / 2)
  have ht1_fun : (fun q ↦ paramTangent (fuselageParam R) q 1) =
      fun q ↦ (R * Real.cos (P1 q - 1 / 2)) • e1 + (-(R * Real.sin (P1 q - 1 / 2))) • e2 := by
    ext q k
    rw [(fuselageParam_paramTangent R q).2]
    fin_cases k <;> simp [P1, e1, e2]
  have hd_cos : HasFDerivAt (fun q ↦ R * Real.cos (P1 q - 1 / 2))
      (-(R * Real.sin (ξ 1 - 1 / 2)) • P1) ξ := by
    have hc := (Real.hasDerivAt_cos (P1 ξ - 1 / 2)).comp_hasFDerivAt ξ hd_arg
    have hcm := hc.const_mul R
    rwa [show R • (-Real.sin (P1 ξ - 1 / 2) • P1) = (-(R * Real.sin (ξ 1 - 1 / 2))) • P1 by
      ext v; simp [P1]; ring] at hcm
  have hd_sin : HasFDerivAt (fun q ↦ -(R * Real.sin (P1 q - 1 / 2)))
      (-(R * Real.cos (ξ 1 - 1 / 2)) • P1) ξ := by
    have hs := (Real.hasDerivAt_sin (P1 ξ - 1 / 2)).comp_hasFDerivAt ξ hd_arg
    have hsm := (hs.const_mul R).neg
    rwa [show -(R • (Real.cos (P1 ξ - 1 / 2) • P1)) = (-(R * Real.cos (ξ 1 - 1 / 2))) • P1 by
      ext v; simp [P1]; ring] at hsm
  have hfderiv1 : fderiv ℝ (fun q ↦ paramTangent (fuselageParam R) q 1) ξ =
      (-(R * Real.sin (ξ 1 - 1 / 2)) • P1).smulRight e1 +
        (-(R * Real.cos (ξ 1 - 1 / 2)) • P1).smulRight e2 := by
    rw [ht1_fun, ((hd_cos.smul_const e1).fun_add (hd_sin.smul_const e2)).fderiv]
  have hfderiv0 : fderiv ℝ (fun q ↦ paramTangent (fuselageParam R) q 0) ξ = 0 := by
    have hconst : (fun q ↦ paramTangent (fuselageParam R) q 0) = fun _ ↦ toLp 2 ![1, 0, 0] :=
      funext fun q ↦ (fuselageParam_paramTangent R q).1
    rw [hconst, fderiv_const_apply]
  have hderiv10 :
      fderiv ℝ (fun q ↦ paramTangent (fuselageParam R) q 1) ξ (EuclideanSpace.single 0 1) = 0 := by
    rw [hfderiv1]
    ext k; fin_cases k <;> simp [P1, e1, e2, EuclideanSpace.single]
  have hderiv11 :
      fderiv ℝ (fun q ↦ paramTangent (fuselageParam R) q 1) ξ (EuclideanSpace.single 1 1) =
        toLp 2 ![0, -(R * Real.sin (ξ 1 - 1 / 2)), -(R * Real.cos (ξ 1 - 1 / 2))] := by
    rw [hfderiv1]
    ext k; fin_cases k <;> simp [P1, e1, e2, EuclideanSpace.single]
  have hhun := (fuselageParam_normal_and_area hR ξ).2.2.1
  have hsc := Real.sin_sq_add_cos_sq (ξ 1 - 1 / 2)
  have hII : secondFundFormMat (fuselageParam R) ξ = Matrix.diagonal ![0, -R] := by
    ext α β
    rw [secondFundFormMat_apply, paramSecondDeriv_def]
    rcases (by fin_cases α <;> simp : α = 0 ∨ α = 1) with rfl | rfl <;>
      rcases (by fin_cases β <;> simp : β = 0 ∨ β = 1) with rfl | rfl
    · simp [hfderiv0]
    · simp [hderiv10]
    · simp [hfderiv0]
    · rw [hderiv11, hhun, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three]
      change 0 * 0 + Real.sin (ξ 1 - 1 / 2) * -(R * Real.sin (ξ 1 - 1 / 2)) +
        Real.cos (ξ 1 - 1 / 2) * -(R * Real.cos (ξ 1 - 1 / 2)) = -R
      nlinarith
  have hII_ne : secondFundFormMat (fuselageParam R) ξ ≠ 0 := by
    intro h0
    have h11 := congrFun (congrFun h0 1) 1
    rw [hII] at h11
    simp [hR.ne'] at h11
  have hκ_eq : ∀ u : Fin 2 → ℝ,
      normalCurvature (fuselageParam R) ξ u =
        -(R * u 1 ^ 2) / (u 0 ^ 2 + R ^ 2 * u 1 ^ 2) := fun u ↦ by
    rw [normalCurvature_def, secondFundBilin_apply, firstFundBilin_apply, hII,
      (fuselageParam_metric hR ξ).1]
    simp [Fin.sum_univ_two]
    ring
  have hle : ∀ u : Fin 2 → ℝ, u ≠ 0 → |normalCurvature (fuselageParam R) ξ u| ≤ R⁻¹ := by
    intro u hu
    rw [hκ_eq u, abs_div, abs_neg, abs_of_nonneg (mul_nonneg hR.le (sq_nonneg _)),
      abs_of_pos (by
        rcases Function.ne_iff.mp hu with ⟨i, hi⟩
        fin_cases i
        · have : 0 < u 0 ^ 2 := sq_pos_of_ne_zero hi
          nlinarith [sq_nonneg (R * u 1)]
        · have : 0 < R ^ 2 * u 1 ^ 2 := mul_pos (pow_pos hR 2) (sq_pos_of_ne_zero hi)
          nlinarith [sq_nonneg (u 0)])]
    by_cases hu1 : u 1 = 0
    · simp [hu1, hR.le]
    · have hden : R ^ 2 * u 1 ^ 2 ≤ u 0 ^ 2 + R ^ 2 * u 1 ^ 2 := by linarith [sq_nonneg (u 0)]
      have hpos : 0 < R ^ 2 * u 1 ^ 2 := mul_pos (pow_pos hR 2) (sq_pos_of_ne_zero hu1)
      calc
        (R * u 1 ^ 2) / (u 0 ^ 2 + R ^ 2 * u 1 ^ 2)
          ≤ (R * u 1 ^ 2) / (R ^ 2 * u 1 ^ 2) :=
            div_le_div_of_nonneg_left (mul_nonneg hR.le (sq_nonneg _)) hpos hden
        _ = R⁻¹ := by field_simp [hR.ne', hu1]
  have hsup : maxAbsNormalCurvature (fuselageParam R) ξ = R⁻¹ := by
    rw [maxAbsNormalCurvature_def]
    let e1_2 : Fin 2 → ℝ := Pi.single 1 1
    have hwS : e1_2 ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 := by simp [e1_2, Pi.norm_single]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨|normalCurvature (fuselageParam R) ξ e1_2|, ⟨e1_2, hwS, rfl⟩⟩ ?_
      rintro _ ⟨w, hwS', rfl⟩
      exact hle w fun h0 ↦ by simp [h0] at hwS'
    · have hw_val : |normalCurvature (fuselageParam R) ξ e1_2| = R⁻¹ := by
        rw [hκ_eq e1_2]
        simp only [e1_2, Pi.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, mul_one, zero_add]
        rw [abs_div, abs_neg, abs_of_pos hR, abs_of_pos (pow_pos hR 2)]
        field_simp [hR.ne']
      have hnc := (fuselageParam_normal_and_area hR ξ).2.1
      rw [← hw_val, ← maxAbsNormalCurvature_def]
      exact abs_normalCurvature_le_maxAbs hnc (by simp [e1_2])
  have hrad : minRadiusOfCurvature (fuselageParam R) ξ = R := by
    rw [minRadiusOfCurvature_def, hsup, inv_inv]
  exact ⟨hII, hII_ne, hsup, hrad⟩

/-- Admissible slenderness `η = R / τ > 1/2` holds on the cylindrical shell `fuselageParam R`
for every `0 < τ < 2 R` (in particular, `R = 1` and `τ ∈ {0.01, 0.05, 0.1}` in Example 4). -/
theorem fuselageParam_admissibleSlenderness {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    (hτR : τ < 2 * R) (ξ : EuclideanSpace ℝ (Fin 2)) :
    IsAdmissibleSlenderness (minRadiusOfCurvature (fuselageParam R) ξ) τ := by
  rw [isAdmissibleSlenderness_iff, (fuselageParam_curvature_and_radius hR ξ).2.2.2,
    lt_div_iff₀ hτ]
  linarith

/-- **Joint intended-domain non-vacuity (`Example 4`):** on the curved non-flat cylindrical
fuselage shell `F = fuselageParam 1` over `S = (0, 1)²` with `τ = 1/10`, `E = 1`, `ν = 1/4`,
repaired Lamé constants `(λ_{3D}, μ)`, and the active non-constant linear B-spline basis
`B₀(ξ) = ξ₁`, `B₁(ξ) = 1 - ξ₁`, all main geometric, elasticity, consistent-mass, and
row-sum lumping theorems hold simultaneously. -/
theorem fuselage_shell_joint_witness :
    let F := fuselageParam 1
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {ξ | ξ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ ξ 1 ∈ Set.Ioo (0 : ℝ) 1}
    let B : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i ξ ↦ if i = 0 then ξ 0 else 1 - ξ 0
    let eps : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsOpen S ∧
      (∀ ξ ∈ S, normalCross F ξ ≠ 0 ∧ secondFundFormMat F ξ ≠ 0 ∧
        IsAdmissibleSlenderness (minRadiusOfCurvature F ξ) (1 / 10) ∧
        SatisfiesAngleCond F ξ) ∧
      (∀ ξ ∈ S, 0 < quadContract
        (shellElasticityTensor (lameFirstParam 1 (1 / 4)) (shearModulus 1 (1 / 4)) F ξ)
        (outerProd eps eps)) ∧
      (consistentMassMatrix F S (fun _ ↦ 1 / 10) (fun _ ↦ (1 / 10) ^ 3 / 12) B).PosDef ∧
      (rowSumLump (consistentMassMatrix F S
        (fun _ ↦ 1 / 10) (fun _ ↦ (1 / 10) ^ 3 / 12) B)).PosDef := by
  intro F S B eps
  have hS_open : IsOpen S :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  have hF_c1 : ContDiffOn ℝ 1 F S := ((fuselageParam_contDiff 1).of_le (by norm_num)).contDiffOn
  have hnc : ∀ ξ ∈ S, normalCross F ξ ≠ 0 := fun ξ _ ↦
    (fuselageParam_normal_and_area one_pos ξ).2.1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hB_nn : ∀ i, ∀ ξ ∈ S, 0 ≤ B i ξ := fun i ξ hξ ↦ by
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · exact hξ.1.1.le
    · simp only [B, h10, ↓reduceIte]
      linarith [hξ.1.2]
  have hB_cont : ∀ i, ContinuousOn (B i) S := fun i ↦ by
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).continuousOn
    · exact (continuous_const.sub (PiLp.continuous_apply 2 _ 0)).continuousOn
  have hB_act : ∀ i, ∃ ξ ∈ S, B i ξ ≠ 0 := fun i ↦ by
    refine ⟨toLp 2 ![1 / 2, 1 / 2], ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    fin_cases i <;> norm_num [B]
  have hB_li : ∀ c : Fin 2 → ℝ, (∀ ξ ∈ S, ∑ i, c i * B i ξ = 0) → c = 0 := fun c hc ↦ by
    have h1 := hc (toLp 2 ![1 / 3, 1 / 2])
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have h2 := hc (toLp 2 ![2 / 3, 1 / 2])
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    simp only [Fin.sum_univ_two, B, ↓reduceIte, h10, Matrix.cons_val_zero] at h1 h2
    ext i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
      · simp only [Pi.zero_apply]; linarith
  have hint_prod : ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous g → IntegrableOn g S := by
    intro g hg
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ''
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
    have hK_cpt : IsCompact K :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
    have hSK : S ⊆ K := fun ξ hξ ↦ ⟨ξ.ofLp, fun i _ ↦ by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · exact Set.Ioo_subset_Icc_self hξ.1
      · exact Set.Ioo_subset_Icc_self hξ.2, rfl⟩
    exact (hg.continuousOn.integrableOn_compact hK_cpt).mono_set hSK
  have hB_cont_full : ∀ i, Continuous (B i) := fun i ↦ by
    fin_cases i
    · exact PiLp.continuous_apply 2 _ 0
    · exact continuous_const.sub (PiLp.continuous_apply 2 _ 0)
  have hintU : ∀ i j, IntegrableOn
      (fun ξ ↦ (1 / 10 : ℝ) * B i ξ * B j ξ * surfaceAreaElement F ξ) S := fun i j ↦ by
    have hfun : (fun ξ ↦ (1 / 10 : ℝ) * B i ξ * B j ξ * surfaceAreaElement F ξ) =
        fun ξ ↦ (1 / 10 : ℝ) * B i ξ * B j ξ * 1 := by
      ext ξ; rw [(fuselageParam_normal_and_area one_pos ξ).2.2.2]
    rw [hfun]
    exact hint_prod _ (((continuous_const.mul (hB_cont_full i)).mul (hB_cont_full j)).mul
      continuous_const)
  have hintT : ∀ α β i j, IntegrableOn
      (fun ξ ↦ ((1 / 10 : ℝ) ^ 3 / 12) * B i ξ * B j ξ *
        invFirstFundForm F ξ α β * surfaceAreaElement F ξ) S := fun α β i j ↦ by
    have hfun : (fun ξ ↦ ((1 / 10 : ℝ) ^ 3 / 12) * B i ξ * B j ξ *
        invFirstFundForm F ξ α β * surfaceAreaElement F ξ) =
        fun ξ ↦ ((1 / 10 : ℝ) ^ 3 / 12) * B i ξ * B j ξ *
          (Matrix.diagonal (![(1 : ℝ), (1 ^ 2)⁻¹]) α β) * 1 := by
      ext ξ
      rw [(fuselageParam_metric one_pos ξ).2, (fuselageParam_normal_and_area one_pos ξ).2.2.2]
    rw [hfun]
    exact hint_prod _ ((((continuous_const.mul (hB_cont_full i)).mul (hB_cont_full j)).mul
      continuous_const).mul continuous_const)
  refine ⟨hS_open, fun ξ _ ↦ ?_, fun ξ hξ ↦ ?_, ?_, ?_⟩
  · exact ⟨(fuselageParam_normal_and_area one_pos ξ).2.1,
      (fuselageParam_curvature_and_radius one_pos ξ).2.1,
      fuselageParam_admissibleSlenderness one_pos (by norm_num) (by norm_num) ξ,
      fuselageParam_satisfiesAngleCond one_pos ξ⟩
  · exact quadContract_shellElasticityTensor_pos_of_youngPoisson (hnc ξ hξ) one_pos (by norm_num)
      (by norm_num) Matrix.isSymm_one one_ne_zero
  · exact posDef_consistentMassMatrix hS_open hF_c1 hnc (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) hB_cont hB_li hintU hintT
  · exact posDef_lumpedMassMatrix_of_angleCond hS_open hnc (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) hB_nn hB_cont hB_act hintU hintT
      fun ξ _ ↦ fuselageParam_satisfiesAngleCond one_pos ξ

end FuselageShell

/-! ### 4. Examples 1, 2, 3, and 5 manufactured profiles and potential-load identities -/

section BenchmarkLoadsAndProfiles

/-- Example 1 manufactured spatial profile `w(x) = a₀ w₁(x₁) w₂(x₂) w_n(x)`
(`Article.tex:477-483`). -/
def trimmedPlateSpatial (a0 b0 : ℝ) (n0 : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a0 *
    (Real.exp ((2 * x 0 - 1) / b0) + Real.exp ((-2 * x 0 - 1) / b0)) *
    (Real.exp ((2 * x 1 - 1) / b0) + Real.exp ((-2 * x 1 - 1) / b0)) *
    Real.cos (4 * Real.pi * (n0 : ℝ) * (x 0 ^ 2 + x 1 ^ 2))

/-- Even symmetry `w(-x) = w(x)` of Example 1's manufactured displacement profile. -/
theorem trimmedPlateSpatial_neg (a0 b0 : ℝ) (n0 : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    trimmedPlateSpatial a0 b0 n0 (-x) = trimmedPlateSpatial a0 b0 n0 x := by
  simp only [trimmedPlateSpatial, PiLp.neg_apply]
  have he0 : Real.exp ((2 * -x 0 - 1) / b0) + Real.exp ((-2 * -x 0 - 1) / b0) =
      Real.exp ((2 * x 0 - 1) / b0) + Real.exp ((-2 * x 0 - 1) / b0) := by
    rw [show (2 * -x 0 - 1) / b0 = (-2 * x 0 - 1) / b0 by ring,
      show (-2 * -x 0 - 1) / b0 = (2 * x 0 - 1) / b0 by ring, add_comm]
  have he1 : Real.exp ((2 * -x 1 - 1) / b0) + Real.exp ((-2 * -x 1 - 1) / b0) =
      Real.exp ((2 * x 1 - 1) / b0) + Real.exp ((-2 * x 1 - 1) / b0) := by
    rw [show (2 * -x 1 - 1) / b0 = (-2 * x 1 - 1) / b0 by ring,
      show (-2 * -x 1 - 1) / b0 = (2 * x 1 - 1) / b0 by ring, add_comm]
  rw [he0, he1, neg_sq, neg_sq]

/-- Example 3 radial coordinate `R(ξ)` (`Article.tex:706`). -/
def cutoutPlateRadius (a : ℝ) (n : ℕ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((1 / 2 : ℝ) * (((ξ 0 + ξ 1) / a) ^ n + ((ξ 0 - ξ 1) / a) ^ n)) ^ (1 / (n : ℝ))

/-- Nonnegativity of `cutoutPlateRadius` for even exponents `n = 2 k`. -/
theorem cutoutPlateRadius_nonneg (a : ℝ) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ cutoutPlateRadius a (2 * k) ξ := by
  rw [cutoutPlateRadius]
  refine Real.rpow_nonneg (mul_nonneg (by norm_num) (add_nonneg ?_ ?_)) _
  · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _

/-- Example 3 manufactured spatial profile `w(ξ) = a₀ w₀(R(ξ)) w_n(R(ξ))`
(`Article.tex:697-703`). -/
def cutoutPlateSpatial (a0 a : ℝ) (n0 n : ℕ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let R := cutoutPlateRadius a n ξ
  a0 * Real.exp (1 - R ^ 2) * Real.cos (2 * Real.pi * (n0 : ℝ) * R)

/-- Example 4 manufactured spatial profile `w(ξ) = a₀ w₁ w₂ w_n ∘ l(ξ)` on the shifted
coordinates `l(ξ) = (ξ₁ - 1/2, ξ₂ - 1/2)` (`Article.tex:817-832`). -/
def fuselageManufacturedSpatial (a0 a b beta : ℝ) (n0 n : ℕ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let y0 := ξ 0 - 1 / 2
  let y1 := ξ 1 - 1 / 2
  let w1 := Real.exp (1 - (y0 / a) ^ 2)
  let w2 := (1 + Real.exp (beta * (y1 / a - 1)))⁻¹ *
    (1 + Real.exp (beta * (-y1 / a - 1)))⁻¹
  let R := ((1 / 2 : ℝ) * (((y0 / a + y1 / b) ^ n) + ((y0 / a - y1 / b) ^ n))) ^ (1 / (n : ℝ))
  let wn := Real.cos (2 * Real.pi * (n0 : ℝ) * R)
  a0 * w1 * w2 * wn

/-- **Example 4 (`\eqref{eq: manufactured_sol_fuselage}`, `Article.tex:811-814`):** pairing the
manufactured fuselage displacement `u(ξ, t) = w(ξ) sin(ω t) e₃` with its Kirchhoff rotation on
`fuselageParam R` (`0 < R`) yields identically zero transverse shear strain `γ_β = 0`. -/
theorem fuselageManufactured_kirchhoff_shear_zero {R : ℝ} (hR : 0 < R)
    (a0 a b beta omega t : ℝ) (n0 n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) (β : Fin 2) :
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun ξ ↦
      (fuselageManufacturedSpatial a0 a b beta n0 n ξ * Real.sin (omega * t)) •
        EuclideanSpace.single 2 1
    rmShearStrain (fuselageParam R) u (kirchhoffRotation (fuselageParam R) u) p β = 0 :=
  rmShearStrain_kirchhoffRotation_eq_zero (fuselageParam_normal_and_area hR p).2.1 β

/-- Example 2 exponential-oscillatory antiderivative `ψ(x₁)` (`Article.tex:617`):
`ψ(x₁) = exp(b₀ x₁) (b₀ sin(π n₀ x₁) - n₀ π cos(π n₀ x₁)) / (b₀² + n₀² π²)`. -/
def rotatedPlatePotential (b0 : ℝ) (n0 : ℕ) (x1 : ℝ) : ℝ :=
  Real.exp (b0 * x1) *
    (b0 * Real.sin (Real.pi * (n0 : ℝ) * x1) -
      (n0 : ℝ) * Real.pi * Real.cos (Real.pi * (n0 : ℝ) * x1)) /
    (b0 ^ 2 + (n0 : ℝ) ^ 2 * Real.pi ^ 2)

/-- **Example 2 (`ex: rotated_square`) exact potential derivative (`Article.tex:616-617`):**
when `b₀ ≠ 0 ∨ n₀ ≠ 0`, `ψ'(x₁) = exp(b₀ x₁) sin(π n₀ x₁)`. -/
theorem rotatedPlatePotential_hasDerivAt {b0 : ℝ} {n0 : ℕ} (hne : b0 ≠ 0 ∨ n0 ≠ 0) (x1 : ℝ) :
    HasDerivAt (rotatedPlatePotential b0 n0)
      (Real.exp (b0 * x1) * Real.sin (Real.pi * (n0 : ℝ) * x1)) x1 := by
  have hden : b0 ^ 2 + (n0 : ℝ) ^ 2 * Real.pi ^ 2 ≠ 0 := by
    have hpos : 0 < b0 ^ 2 + (n0 : ℝ) ^ 2 * Real.pi ^ 2 := by
      rcases hne with hb | hn
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hb) (by positivity)
      · have hn' : (n0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos (sq_pos_of_ne_zero hn') (sq_pos_of_pos Real.pi_pos))
    exact hpos.ne'
  have he : HasDerivAt (fun t ↦ Real.exp (b0 * t)) (Real.exp (b0 * x1) * b0) x1 := by
    have harg : HasDerivAt (fun t : ℝ ↦ b0 * t) b0 x1 := by
      simpa using (hasDerivAt_id x1).const_mul b0
    exact (Real.hasDerivAt_exp (b0 * x1)).comp x1 harg
  have harg : HasDerivAt (fun t : ℝ ↦ Real.pi * (n0 : ℝ) * t) (Real.pi * (n0 : ℝ)) x1 := by
    simpa using (hasDerivAt_id x1).const_mul (Real.pi * (n0 : ℝ))
  have hs : HasDerivAt (fun t ↦ b0 * Real.sin (Real.pi * (n0 : ℝ) * t))
      (b0 * (Real.cos (Real.pi * (n0 : ℝ) * x1) * (Real.pi * (n0 : ℝ)))) x1 :=
    ((Real.hasDerivAt_sin (Real.pi * (n0 : ℝ) * x1)).comp x1 harg).const_mul b0
  have hc : HasDerivAt (fun t ↦ (n0 : ℝ) * Real.pi * Real.cos (Real.pi * (n0 : ℝ) * t))
      ((n0 : ℝ) * Real.pi *
        (-(Real.sin (Real.pi * (n0 : ℝ) * x1)) * (Real.pi * (n0 : ℝ)))) x1 :=
    ((Real.hasDerivAt_cos (Real.pi * (n0 : ℝ) * x1)).comp x1 harg).const_mul
      ((n0 : ℝ) * Real.pi)
  have hfull : HasDerivAt (rotatedPlatePotential b0 n0)
      ((Real.exp (b0 * x1) * b0 *
          (b0 * Real.sin (Real.pi * (n0 : ℝ) * x1) -
            (n0 : ℝ) * Real.pi * Real.cos (Real.pi * (n0 : ℝ) * x1)) +
          Real.exp (b0 * x1) *
            (b0 * (Real.cos (Real.pi * (n0 : ℝ) * x1) * (Real.pi * (n0 : ℝ))) -
              (n0 : ℝ) * Real.pi *
                (-(Real.sin (Real.pi * (n0 : ℝ) * x1)) * (Real.pi * (n0 : ℝ))))) /
        (b0 ^ 2 + (n0 : ℝ) ^ 2 * Real.pi ^ 2)) x1 :=
    (he.mul (hs.sub hc)).div_const (b0 ^ 2 + (n0 : ℝ) ^ 2 * Real.pi ^ 2)
  have hderiv_eq :
      (Real.exp (b0 * x1) * b0 *
          (b0 * Real.sin (Real.pi * (n0 : ℝ) * x1) -
            (n0 : ℝ) * Real.pi * Real.cos (Real.pi * (n0 : ℝ) * x1)) +
          Real.exp (b0 * x1) *
            (b0 * (Real.cos (Real.pi * (n0 : ℝ) * x1) * (Real.pi * (n0 : ℝ))) -
              (n0 : ℝ) * Real.pi *
                (-(Real.sin (Real.pi * (n0 : ℝ) * x1)) * (Real.pi * (n0 : ℝ))))) /
        (b0 ^ 2 + (n0 : ℝ) ^ 2 * Real.pi ^ 2) =
      Real.exp (b0 * x1) * Real.sin (Real.pi * (n0 : ℝ) * x1) := by
    rw [div_eq_iff hden]
    ring
  rwa [hderiv_eq] at hfull

/-- **Example 2 Kirchhoff-mode orthogonality density (`Article.tex:616-622`):**
for `f₀ = m₀`, pairing `f(x, t) = f₀ ψ'(x₁) φ(t) e₃` and `m(x, t) = -m₀ ψ(x₁) φ(t) e₁`
against a Kirchhoff virtual field `(v e₃, -(∂₁ v) e₁ - (∂₂ v) e₂)` collapses to an exact
divergence `f₀ φ(t) ∂₁(ψ(x₁) v(x))`, which cancels the boundary traction `h` on `∂S_N`. -/
theorem rotatedPlate_kirchhoff_work_density_eq_deriv (f0 b0 omega : ℝ) (n0 : ℕ)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v x) (t : ℝ)
    (hne : b0 ≠ 0 ∨ n0 ≠ 0) :
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let phi : ℝ := Real.sin (omega * t)
    let fVec : EuclideanSpace ℝ (Fin 3) :=
      (f0 * Real.exp (b0 * x 0) * Real.sin (Real.pi * (n0 : ℝ) * x 0) * phi) • e2
    let mVec : EuclideanSpace ℝ (Fin 3) :=
      (-f0 * rotatedPlatePotential b0 n0 (x 0) * phi) • e0
    let gradV : EuclideanSpace ℝ (Fin 3) :=
      fderiv ℝ v x (EuclideanSpace.single 0 1) • e0 +
        fderiv ℝ v x (EuclideanSpace.single 1 1) • e1
    let s1 : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ toLp 2 ![s, x 1]
    ⟪fVec, v x • e2⟫_ℝ + ⟪mVec, -gradV⟫_ℝ =
      f0 * phi * deriv (fun s ↦ rotatedPlatePotential b0 n0 s * v (s1 s)) (x 0) := by
  intro e0 e1 e2 phi fVec mVec gradV s1
  have hs1 : HasDerivAt s1 (EuclideanSpace.single 0 1) (x 0) := by
    let u0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hs1_eq : s1 = fun s : ℝ ↦ s • u0 + x 1 • u1 := by
      ext s i; fin_cases i <;> simp [s1, u0, u1, EuclideanSpace.single]
    have hd0 : HasDerivAt (fun s : ℝ ↦ s • u0 + x 1 • u1) ((1 : ℝ) • u0) (x 0) :=
      ((hasDerivAt_id (x 0)).smul_const u0).add_const (x 1 • u1)
    rw [hs1_eq]
    simpa [u0] using hd0
  have hx_eq : s1 (x 0) = x := by
    ext i; fin_cases i <;> rfl
  have hv_comp : HasDerivAt (fun s ↦ v (s1 s))
      (fderiv ℝ v x (EuclideanSpace.single 0 1)) (x 0) := by
    have hv' : DifferentiableAt ℝ v (s1 (x 0)) := hx_eq.symm ▸ hv
    have hd : HasDerivAt (fun s ↦ v (s1 s))
        (fderiv ℝ v (s1 (x 0)) (EuclideanSpace.single 0 1)) (x 0) :=
      hv'.hasFDerivAt.comp_hasDerivAt (x 0) hs1
    rwa [hx_eq] at hd
  have hprod : HasDerivAt (fun s ↦ rotatedPlatePotential b0 n0 s * v (s1 s))
      (Real.exp (b0 * x 0) * Real.sin (Real.pi * (n0 : ℝ) * x 0) * v x +
        rotatedPlatePotential b0 n0 (x 0) * fderiv ℝ v x (EuclideanSpace.single 0 1)) (x 0) := by
    have hm := (rotatedPlatePotential_hasDerivAt hne (x 0)).mul hv_comp
    rwa [hx_eq] at hm
  rw [hprod.deriv]
  have he00 : ⟪e0, e0⟫_ℝ = 1 := by simp [e0, EuclideanSpace.single]
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single]
  have he22 : ⟪e2, e2⟫_ℝ = 1 := by simp [e2, EuclideanSpace.single]
  simp only [fVec, mVec, gradV, inner_neg_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, he00, he01, he22]
  ring

/-- Example 5 B-pillar perturbation base profile `g(η) = exp(-b₀ / η) sin(n₀ π η)`
(`Article.tex:953`). -/
def bPillarTimeBase (b0 : ℝ) (n0 : ℕ) (eta : ℝ) : ℝ :=
  Real.exp (-b0 / eta) * Real.sin ((n0 : ℝ) * Real.pi * eta)

/-- Example 5 B-pillar first-derivative factor appearing in `m(η, t)` and `h(η, t)`
(`Article.tex:944, 948`). -/
def bPillarMomentCoeff (b0 : ℝ) (n0 : ℕ) (eta : ℝ) : ℝ :=
  Real.exp (-b0 / eta) *
    (b0 * Real.sin ((n0 : ℝ) * Real.pi * eta) +
      eta ^ 2 * (n0 : ℝ) * Real.pi * Real.cos ((n0 : ℝ) * Real.pi * eta)) / eta ^ 2

/-- Example 5 B-pillar second-derivative factor appearing in `f(η, t) = -f₀ f_c φ(t) e₃`
(`Article.tex:943`). -/
def bPillarForceCoeff (b0 : ℝ) (n0 : ℕ) (eta : ℝ) : ℝ :=
  -(Real.exp (-b0 / eta) *
    ((b0 ^ 2 - 2 * b0 * eta - (n0 : ℝ) ^ 2 * Real.pi ^ 2 * eta ^ 4) *
        Real.sin ((n0 : ℝ) * Real.pi * eta) +
      2 * b0 * (n0 : ℝ) * Real.pi * eta ^ 2 * Real.cos ((n0 : ℝ) * Real.pi * eta)) / eta ^ 4)

/-- **Example 5 (`ex: B-Pillar`) exact first derivative (`Article.tex:944, 948, 953`):**
`d/dη (exp(-b₀/η) sin(n₀ π η)) = bPillarMomentCoeff b0 n0 η` for `η ≠ 0`. -/
theorem bPillar_hasDerivAt_first (b0 : ℝ) (n0 : ℕ) {eta : ℝ} (heta : eta ≠ 0) :
    HasDerivAt (bPillarTimeBase b0 n0) (bPillarMomentCoeff b0 n0 eta) eta := by
  have hrecip : HasDerivAt (fun t : ℝ ↦ -b0 / t) (b0 / eta ^ 2) eta := by
    have hinv : HasDerivAt Inv.inv (-(eta ^ 2)⁻¹) eta := hasDerivAt_inv heta
    have hm : HasDerivAt (fun t : ℝ ↦ -b0 * t⁻¹) (-b0 * -(eta ^ 2)⁻¹) eta := hinv.const_mul (-b0)
    have heq : (fun t : ℝ ↦ -b0 * t⁻¹) = fun t : ℝ ↦ -b0 / t := by
      ext t; rw [div_eq_mul_inv]
    have hdeq : -b0 * -(eta ^ 2)⁻¹ = b0 / eta ^ 2 := by ring
    rw [heq, hdeq] at hm
    exact hm
  have hexp : HasDerivAt (fun t ↦ Real.exp (-b0 / t))
      (Real.exp (-b0 / eta) * (b0 / eta ^ 2)) eta :=
    (Real.hasDerivAt_exp (-b0 / eta)).comp eta hrecip
  have harg : HasDerivAt (fun t : ℝ ↦ (n0 : ℝ) * Real.pi * t) ((n0 : ℝ) * Real.pi) eta := by
    simpa using (hasDerivAt_id eta).const_mul ((n0 : ℝ) * Real.pi)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((n0 : ℝ) * Real.pi * t))
      (Real.cos ((n0 : ℝ) * Real.pi * eta) * ((n0 : ℝ) * Real.pi)) eta :=
    (Real.hasDerivAt_sin ((n0 : ℝ) * Real.pi * eta)).comp eta harg
  have hprod : HasDerivAt (bPillarTimeBase b0 n0)
      (Real.exp (-b0 / eta) * (b0 / eta ^ 2) * Real.sin ((n0 : ℝ) * Real.pi * eta) +
        Real.exp (-b0 / eta) * (Real.cos ((n0 : ℝ) * Real.pi * eta) * ((n0 : ℝ) * Real.pi)))
      eta := hexp.mul hsin
  have hdeq :
      Real.exp (-b0 / eta) * (b0 / eta ^ 2) * Real.sin ((n0 : ℝ) * Real.pi * eta) +
          Real.exp (-b0 / eta) * (Real.cos ((n0 : ℝ) * Real.pi * eta) * ((n0 : ℝ) * Real.pi)) =
        bPillarMomentCoeff b0 n0 eta := by
    simp only [bPillarMomentCoeff]
    field_simp [heta]
  rwa [hdeq] at hprod

/-- **Example 5 (`ex: B-Pillar`) exact second derivative (`Article.tex:943-944`):**
`d/dη (bPillarMomentCoeff b0 n0 η) = -bPillarForceCoeff b0 n0 η` for `η ≠ 0`, confirming
`f(η, t) = -f₀ g''(η) φ(t) e₃` and `m(η, t) = m₀ g'(η) φ(t) η`. -/
theorem bPillar_hasDerivAt_second (b0 : ℝ) (n0 : ℕ) {eta : ℝ} (heta : eta ≠ 0) :
    HasDerivAt (bPillarMomentCoeff b0 n0) (-bPillarForceCoeff b0 n0 eta) eta := by
  have hrecip : HasDerivAt (fun t : ℝ ↦ -b0 / t) (b0 / eta ^ 2) eta := by
    have hinv : HasDerivAt Inv.inv (-(eta ^ 2)⁻¹) eta := hasDerivAt_inv heta
    have hm : HasDerivAt (fun t : ℝ ↦ -b0 * t⁻¹) (-b0 * -(eta ^ 2)⁻¹) eta := hinv.const_mul (-b0)
    have heq : (fun t : ℝ ↦ -b0 * t⁻¹) = fun t : ℝ ↦ -b0 / t := by
      ext t; rw [div_eq_mul_inv]
    have hdeq : -b0 * -(eta ^ 2)⁻¹ = b0 / eta ^ 2 := by ring
    rw [heq, hdeq] at hm
    exact hm
  have hexp : HasDerivAt (fun t ↦ Real.exp (-b0 / t))
      (Real.exp (-b0 / eta) * (b0 / eta ^ 2)) eta :=
    (Real.hasDerivAt_exp (-b0 / eta)).comp eta hrecip
  have harg : HasDerivAt (fun t : ℝ ↦ (n0 : ℝ) * Real.pi * t) ((n0 : ℝ) * Real.pi) eta := by
    simpa using (hasDerivAt_id eta).const_mul ((n0 : ℝ) * Real.pi)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((n0 : ℝ) * Real.pi * t))
      (Real.cos ((n0 : ℝ) * Real.pi * eta) * ((n0 : ℝ) * Real.pi)) eta :=
    (Real.hasDerivAt_sin ((n0 : ℝ) * Real.pi * eta)).comp eta harg
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos ((n0 : ℝ) * Real.pi * t))
      (-(Real.sin ((n0 : ℝ) * Real.pi * eta)) * ((n0 : ℝ) * Real.pi)) eta :=
    (Real.hasDerivAt_cos ((n0 : ℝ) * Real.pi * eta)).comp eta harg
  have hinv2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * eta) / (eta ^ 2) ^ 2) eta := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * eta) eta := by
      simpa using hasDerivAt_pow 2 eta
    exact hsq.inv (pow_ne_zero 2 heta)
  have hterm1 : HasDerivAt (fun t : ℝ ↦ b0 * Real.sin ((n0 : ℝ) * Real.pi * t) * (t ^ 2)⁻¹)
      (b0 * (Real.cos ((n0 : ℝ) * Real.pi * eta) * ((n0 : ℝ) * Real.pi)) * (eta ^ 2)⁻¹ +
        b0 * Real.sin ((n0 : ℝ) * Real.pi * eta) * (-(2 * eta) / (eta ^ 2) ^ 2)) eta :=
    (hsin.const_mul b0).mul hinv2
  have hinner : HasDerivAt
      (fun t : ℝ ↦ b0 * Real.sin ((n0 : ℝ) * Real.pi * t) * (t ^ 2)⁻¹ +
        (n0 : ℝ) * Real.pi * Real.cos ((n0 : ℝ) * Real.pi * t))
      ((b0 * (Real.cos ((n0 : ℝ) * Real.pi * eta) * ((n0 : ℝ) * Real.pi)) * (eta ^ 2)⁻¹ +
        b0 * Real.sin ((n0 : ℝ) * Real.pi * eta) * (-(2 * eta) / (eta ^ 2) ^ 2)) +
        (n0 : ℝ) * Real.pi * (-(Real.sin ((n0 : ℝ) * Real.pi * eta)) * ((n0 : ℝ) * Real.pi))) eta :=
    hterm1.add (hcos.const_mul ((n0 : ℝ) * Real.pi))
  have hfull := hexp.mul hinner
  have hne : ∀ᶠ t in 𝓝 eta, t ≠ 0 := isOpen_ne.mem_nhds heta
  have hEq : ∀ᶠ t in 𝓝 eta,
      bPillarMomentCoeff b0 n0 t =
        Real.exp (-b0 / t) *
          (b0 * Real.sin ((n0 : ℝ) * Real.pi * t) * (t ^ 2)⁻¹ +
            (n0 : ℝ) * Real.pi * Real.cos ((n0 : ℝ) * Real.pi * t)) :=
    hne.mono fun t ht ↦ by
      simp only [bPillarMomentCoeff]
      field_simp [ht]
  have hfull' : HasDerivAt (bPillarMomentCoeff b0 n0)
      (Real.exp (-b0 / eta) * (b0 / eta ^ 2) *
          (b0 * Real.sin ((n0 : ℝ) * Real.pi * eta) * (eta ^ 2)⁻¹ +
            (n0 : ℝ) * Real.pi * Real.cos ((n0 : ℝ) * Real.pi * eta)) +
        Real.exp (-b0 / eta) *
          ((b0 * (Real.cos ((n0 : ℝ) * Real.pi * eta) * ((n0 : ℝ) * Real.pi)) * (eta ^ 2)⁻¹ +
              b0 * Real.sin ((n0 : ℝ) * Real.pi * eta) * (-(2 * eta) / (eta ^ 2) ^ 2)) +
            (n0 : ℝ) * Real.pi *
              (-(Real.sin ((n0 : ℝ) * Real.pi * eta)) * ((n0 : ℝ) * Real.pi)))) eta :=
    hfull.congr_of_eventuallyEq hEq
  have hdeq :
      Real.exp (-b0 / eta) * (b0 / eta ^ 2) *
          (b0 * Real.sin ((n0 : ℝ) * Real.pi * eta) * (eta ^ 2)⁻¹ +
            (n0 : ℝ) * Real.pi * Real.cos ((n0 : ℝ) * Real.pi * eta)) +
        Real.exp (-b0 / eta) *
          ((b0 * (Real.cos ((n0 : ℝ) * Real.pi * eta) * ((n0 : ℝ) * Real.pi)) * (eta ^ 2)⁻¹ +
              b0 * Real.sin ((n0 : ℝ) * Real.pi * eta) * (-(2 * eta) / (eta ^ 2) ^ 2)) +
            (n0 : ℝ) * Real.pi *
              (-(Real.sin ((n0 : ℝ) * Real.pi * eta)) * ((n0 : ℝ) * Real.pi))) =
        -bPillarForceCoeff b0 n0 eta := by
    simp only [bPillarForceCoeff]
    field_simp [heta]
    ring
  rwa [hdeq] at hfull'

end BenchmarkLoadsAndProfiles

end Papers.arxiv_2509_00522
