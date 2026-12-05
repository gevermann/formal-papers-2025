module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Duan, Yi Guo, Jack Yang, Ming Yin,
   "Causal Discovery in Symmetric Dynamic Systems with Convergent Cross Mapping",
   arXiv:2505.04815 (v1), https://arxiv.org/abs/2505.04815. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2505_04815.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Benchmark Dynamical Systems, Induced Systems, and Symmetry Analysis

Formalization of the concrete dynamical systems, symmetry analyses, differential coordinate maps,
invariant image equations, and counterexamples to inaccurate claims in the paper, developed under
standard Lean axioms.

## Main declarations

* `lorenz63Vec`, `isLinearEquivariant_lorenz63Vec`, `lorenz63_equilibria_eq`,
  `lorenz63_canonical_three_equilibria`: Lorenz63 vector field, `z`-axis `π`-rotation
  equivariance, exact equilibria classification, and count of canonical equilibria.
* `chenUetaVec`, `isLinearEquivariant_chenUetaVec`, `chenUeta_canonical_three_equilibria`,
  `burkeShawVec`, `isLinearEquivariant_burkeShawVec`, `threeScrollVec`,
  `isLinearEquivariant_threeScrollVec`: Chen & Ueta, Burke & Shaw, and three-scroll chaotic
  systems and their two-fold rotational equivariance.
* `reflectX`, `sprottReflectionVec`, `isLinearEquivariant_sprottReflectionVec`,
  `sprottReflectionVec_plane_zero`, `sprottReflection_no_crossing_pos`,
  `sprottReflection_no_crossing_neg`: Sprott reflection-equivariant system and non-crossing of the
  reflection plane `x = 0`.
* `lorenz63DiffMapX`, `normalOutputCoord_lorenz63_x`, `lorenz63DiffMapXInv`,
  `lorenz63DiffMapX_leftInv`, `lorenz63DiffMapX_rightInv`, `inducedLorenzTop`, `inducedLorenzVec`,
  `fderiv_lorenz63DiffMapX_apply`, `inducedLorenzVec_inversion`, `not_linear_inducedLorenzTop`:
  `x`-observable differential coordinate map and induced Lorenz system.
* `gilmoreInvariantMap`, `gilmoreInvariantMap_rotPiZ`, `gilmoreInvariantMap_eq_iff`,
  `invariantBurkeShawVec`, `fderiv_gilmoreInvariantMap_burkeShaw`,
  `invariantBurkeShawVec_not_companion`, `burkeShaw_diffMapZ_not_conjugate_invariant`: Gilmore
  invariant-coordinate conjugation for Burke & Shaw and non-conjugacy with the `z`-Lie map.
* `rotPi4DZ`, `rotPi4DZClaimed`, `dissipative4DVec`, `isLinearEquivariant_dissipative4DVec`,
  `hyperchaotic4DLorenzVec`, `not_isLinearEquivariant_hyperchaotic4DLorenzVec_claimed`,
  `isLinearEquivariant_hyperchaotic4DLorenzVec`, `rotPi5DZ`, `hyperchaotic5DLorenzVec`,
  `isLinearEquivariant_hyperchaotic5DLorenzVec`, `rotHalfPiZ`, `fourFoldBurkeShawVec`,
  `isLinearEquivariant_fourFoldBurkeShawVec`: high-dimensional two-fold and four-fold rotationally
  equivariant systems.
-/

public section

open Filter Set

namespace Papers.arxiv_2505_04815

/-! ### Private Helpers -/

private def diagSignEquiv {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) where
  toFun x i := s i * x i
  invFun x i := s i * x i
  map_add' x y := by ext i; dsimp; ring
  map_smul' c x := by ext i; dsimp; ring
  left_inv x := by ext i; dsimp; rw [← mul_assoc, hs i, one_mul]
  right_inv x := by ext i; dsimp; rw [← mul_assoc, hs i, one_mul]
  continuous_toFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

private def proj3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private lemma hasFDerivAt_proj3 (i : Fin 3) (p : Fin 3 → ℝ) :
    HasFDerivAt (fun q : Fin 3 → ℝ ↦ q i) (proj3 i) p := (proj3 i).hasFDerivAt

private lemma vec3_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma vec3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma fderiv_vec3_apply {f₀ f₁ f₂ : (Fin 3 → ℝ) → ℝ}
    {f₀' f₁' f₂' : (Fin 3 → ℝ) →L[ℝ] ℝ} {p v : Fin 3 → ℝ}
    (h₀ : HasFDerivAt f₀ f₀' p) (h₁ : HasFDerivAt f₁ f₁' p) (h₂ : HasFDerivAt f₂ f₂' p) :
    fderiv ℝ (fun q ↦ ![f₀ q, f₁ q, f₂ q]) p v = ![f₀' v, f₁' v, f₂' v] := by
  have h : HasFDerivAt (fun q ↦ ![f₀ q, f₁ q, f₂ q])
      (ContinuousLinearMap.pi ![f₀', f₁', f₂']) p := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  rw [h.fderiv]; exact vec3_ext (by simp) (by simp) (by simp)

private lemma ncard_triple_eq_three {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Set.ncard ({a, b, c} : Set α) = 3 := by
  have ha : a ∉ ({b, c} : Set α) := by simp [hab, hac]
  have hb : b ∉ ({c} : Set α) := by simp [hbc]
  rw [Set.ncard_insert_of_notMem ha (by simp), Set.ncard_insert_of_notMem hb (by simp),
    Set.ncard_singleton]

private lemma lorenzLike_equilibria_eq {a b c d : ℝ} (ha : a ≠ 0) (hc : 0 < c) (hd : 0 < d) :
    {x : Fin 3 → ℝ |
      ![a * (x 1 - x 0), b * x 0 - x 0 * x 2 + (d - b) * x 1, x 0 * x 1 - c * x 2] = 0} =
      {![0, 0, 0], ![Real.sqrt (c * d), Real.sqrt (c * d), d],
       ![-Real.sqrt (c * d), -Real.sqrt (c * d), d]} := by
  have hnonneg : 0 ≤ c * d := mul_nonneg hc.le hd.le
  ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hx
    have h0 : a * (x 1 - x 0) = 0 := by simpa using congr_fun hx 0
    have h1 : b * x 0 - x 0 * x 2 + (d - b) * x 1 = 0 := by simpa using congr_fun hx 1
    have h2 : x 0 * x 1 - c * x 2 = 0 := by simpa using congr_fun hx 2
    have hxy : x 1 = x 0 := by have := (mul_eq_zero.mp h0).resolve_left ha; linarith
    by_cases hx0 : x 0 = 0
    · left
      have hx1 : x 1 = 0 := by linarith
      have hx2 : x 2 = 0 := by
        have : c * x 2 = 0 := by rw [hx0, zero_mul, zero_sub, neg_eq_zero] at h2; exact h2
        exact (mul_eq_zero.mp this).resolve_left hc.ne'
      exact vec3_ext (by simpa using hx0) (by simpa using hx1) (by simpa using hx2)
    · right
      have hx2 : x 2 = d := by
        have hfac : x 0 * (d - x 2) = 0 := by rw [hxy] at h1; linarith
        linarith [(mul_eq_zero.mp hfac).resolve_left hx0]
      have hsq : x 0 ^ 2 = Real.sqrt (c * d) ^ 2 := by
        rw [Real.sq_sqrt hnonneg]; rw [hxy, hx2] at h2; nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · left
        exact vec3_ext (by simpa using hpos) (by simpa [hxy] using hpos) (by simpa using hx2)
      · right
        exact vec3_ext (by simpa using hneg) (by simpa [hxy] using hneg) (by simpa using hx2)
  · rintro (rfl | rfl | rfl)
    · refine vec3_ext ?_ ?_ ?_ <;> simp
    · refine vec3_ext (by simp) (by simp; ring) ?_
      change Real.sqrt (c * d) * Real.sqrt (c * d) - c * d = 0
      rw [Real.mul_self_sqrt hnonneg, sub_self]
    · refine vec3_ext (by simp) (by simp; ring) ?_
      change (-Real.sqrt (c * d)) * (-Real.sqrt (c * d)) - c * d = 0
      rw [neg_mul_neg, Real.mul_self_sqrt hnonneg, sub_self]

/-! ### 1. Three-Dimensional Two-Fold Rotation-Symmetric Benchmark Systems -/

section BenchmarkSystems

/-- Vector field of the classical Lorenz63 chaotic system with parameters `σ`, `ρ`, and `β`. -/
def lorenz63Vec (σ ρ β : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![σ * (x 1 - x 0), ρ * x 0 - x 1 - x 0 * x 2, x 0 * x 1 - β * x 2]

theorem lorenz63Vec_def (σ ρ β : ℝ) :
    lorenz63Vec σ ρ β =
      fun x ↦ ![σ * (x 1 - x 0), ρ * x 0 - x 1 - x 0 * x 2, x 0 * x 1 - β * x 2] := (rfl)

@[simp]
theorem lorenz63Vec_apply (σ ρ β : ℝ) (x : Fin 3 → ℝ) :
    lorenz63Vec σ ρ β x =
      ![σ * (x 1 - x 0), ρ * x 0 - x 1 - x 0 * x 2, x 0 * x 1 - β * x 2] := (rfl)

/-- The Lorenz63 vector field is equivariant under rotation by `π` about the `z`-axis. -/
theorem isLinearEquivariant_lorenz63Vec (σ ρ β : ℝ) :
    IsLinearEquivariant rotPiZ (lorenz63Vec σ ρ β) := by
  rw [isLinearEquivariant_iff]; intro x
  refine vec3_ext ?_ ?_ ?_ <;> simp [lorenz63Vec_apply] <;> ring

/-- For `σ ≠ 0`, `0 < β`, and `1 < ρ`, the Lorenz63 system has precisely three equilibria:
the origin and the symmetric pair `(±√(β(ρ - 1)), ±√(β(ρ - 1)), ρ - 1)`. -/
theorem lorenz63_equilibria_eq {σ ρ β : ℝ} (hσ : σ ≠ 0) (hβ : 0 < β) (hρ : 1 < ρ) :
    {x : Fin 3 → ℝ | lorenz63Vec σ ρ β x = 0} =
      {![0, 0, 0],
       ![Real.sqrt (β * (ρ - 1)), Real.sqrt (β * (ρ - 1)), ρ - 1],
       ![-Real.sqrt (β * (ρ - 1)), -Real.sqrt (β * (ρ - 1)), ρ - 1]} := by
  have heq : ∀ x : Fin 3 → ℝ, lorenz63Vec σ ρ β x =
      ![σ * (x 1 - x 0), ρ * x 0 - x 0 * x 2 + (ρ - 1 - ρ) * x 1, x 0 * x 1 - β * x 2] :=
    fun x ↦ vec3_ext rfl (by simp [lorenz63Vec_apply]; ring) rfl
  simpa only [heq] using lorenzLike_equilibria_eq (b := ρ) hσ hβ (by linarith)

/-- At the canonical parameters `(σ, ρ, β) = (10, 28, 8 / 3)`, the Lorenz63 equilibria are
precisely `![0, 0, 0]`, `![6 * √2, 6 * √2, 27]`, and `![-6 * √2, -6 * √2, 27]`. -/
theorem lorenz63_canonical_equilibria_eq :
    {x : Fin 3 → ℝ | lorenz63Vec 10 28 (8 / 3) x = 0} =
      {![0, 0, 0], ![6 * Real.sqrt 2, 6 * Real.sqrt 2, 27],
       ![-6 * Real.sqrt 2, -6 * Real.sqrt 2, 27]} := by
  have hsqrt : Real.sqrt ((8 / 3 : ℝ) * (28 - 1)) = 6 * Real.sqrt 2 := by
    have h72 : (8 / 3 : ℝ) * (28 - 1) = (6 : ℝ) ^ 2 * 2 := by norm_num
    rw [h72, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h27 : (28 : ℝ) - 1 = 27 := by norm_num
  rw [lorenz63_equilibria_eq (by norm_num) (by norm_num) (by norm_num), hsqrt, h27]
  simp only [neg_mul]

/-- At the canonical parameters `(σ, ρ, β) = (10, 28, 8 / 3)`, the Lorenz63 system has three
distinct equilibria (not two). -/
theorem lorenz63_canonical_three_equilibria :
    Set.ncard {x : Fin 3 → ℝ | lorenz63Vec 10 28 (8 / 3) x = 0} = 3 := by
  rw [lorenz63_canonical_equilibria_eq]
  have hpos : 0 < 6 * Real.sqrt 2 := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  refine ncard_triple_eq_three ?_ ?_ ?_
  · intro h; have := congr_fun h 2; norm_num at this
  · intro h; have := congr_fun h 2; norm_num at this
  · intro h; have := congr_fun h 0; simp only [vec3_zero] at this; linarith

/-- Vector field of the Chen & Ueta chaotic system with parameters `α`, `β`, and `γ`. -/
def chenUetaVec (α β γ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![α * (x 1 - x 0), (γ - α) * x 0 - x 0 * x 2 + γ * x 1, x 0 * x 1 - β * x 2]

theorem chenUetaVec_def (α β γ : ℝ) :
    chenUetaVec α β γ =
      fun x ↦ ![α * (x 1 - x 0), (γ - α) * x 0 - x 0 * x 2 + γ * x 1, x 0 * x 1 - β * x 2] :=
  (rfl)

@[simp]
theorem chenUetaVec_apply (α β γ : ℝ) (x : Fin 3 → ℝ) :
    chenUetaVec α β γ x =
      ![α * (x 1 - x 0), (γ - α) * x 0 - x 0 * x 2 + γ * x 1, x 0 * x 1 - β * x 2] := (rfl)

/-- The Chen & Ueta vector field is equivariant under rotation by `π` about the `z`-axis. -/
theorem isLinearEquivariant_chenUetaVec (α β γ : ℝ) :
    IsLinearEquivariant rotPiZ (chenUetaVec α β γ) := by
  rw [isLinearEquivariant_iff]; intro x
  refine vec3_ext ?_ ?_ ?_ <;> simp [chenUetaVec_apply] <;> ring

/-- At the canonical parameters `(α, β, γ) = (35, 3, 28)`, the Chen & Ueta system has precisely
three equilibria: `![0, 0, 0]`, `![√63, √63, 21]`, and `![-√63, -√63, 21]`. -/
theorem chenUeta_canonical_equilibria_eq :
    {x : Fin 3 → ℝ | chenUetaVec 35 3 28 x = 0} =
      {![0, 0, 0], ![Real.sqrt 63, Real.sqrt 63, 21], ![-Real.sqrt 63, -Real.sqrt 63, 21]} := by
  have heq : ∀ x : Fin 3 → ℝ, chenUetaVec 35 3 28 x =
      ![35 * (x 1 - x 0), (-7) * x 0 - x 0 * x 2 + (21 - (-7)) * x 1, x 0 * x 1 - 3 * x 2] :=
    fun x ↦ vec3_ext rfl (by simp [chenUetaVec_apply]; ring) rfl
  have h63 : (3 : ℝ) * 21 = 63 := by norm_num
  simpa only [heq, h63] using lorenzLike_equilibria_eq (a := 35) (b := -7) (c := 3) (d := 21)
    (by norm_num) (by norm_num) (by norm_num)

/-- At the canonical parameters `(α, β, γ) = (35, 3, 28)`, the Chen & Ueta system has three
distinct equilibria. -/
theorem chenUeta_canonical_three_equilibria :
    Set.ncard {x : Fin 3 → ℝ | chenUetaVec 35 3 28 x = 0} = 3 := by
  rw [chenUeta_canonical_equilibria_eq]
  have hpos : 0 < Real.sqrt 63 := Real.sqrt_pos.mpr (by norm_num)
  refine ncard_triple_eq_three ?_ ?_ ?_
  · intro h; have := congr_fun h 2; norm_num at this
  · intro h; have := congr_fun h 2; norm_num at this
  · intro h; have := congr_fun h 0; simp only [vec3_zero] at this; linarith

/-- Vector field of the Burke & Shaw chaotic system with parameters `α` and `β`. -/
def burkeShawVec (α β : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-α * (x 0 + x 1), -x 1 - α * x 0 * x 2, β + α * x 0 * x 1]

theorem burkeShawVec_def (α β : ℝ) :
    burkeShawVec α β =
      fun x ↦ ![-α * (x 0 + x 1), -x 1 - α * x 0 * x 2, β + α * x 0 * x 1] := (rfl)

@[simp]
theorem burkeShawVec_apply (α β : ℝ) (x : Fin 3 → ℝ) :
    burkeShawVec α β x =
      ![-α * (x 0 + x 1), -x 1 - α * x 0 * x 2, β + α * x 0 * x 1] := (rfl)

/-- The Burke & Shaw vector field is equivariant under rotation by `π` about the `z`-axis. -/
theorem isLinearEquivariant_burkeShawVec (α β : ℝ) :
    IsLinearEquivariant rotPiZ (burkeShawVec α β) := by
  rw [isLinearEquivariant_iff]; intro x
  refine vec3_ext ?_ ?_ ?_ <;> simp [burkeShawVec_apply] <;> ring

/-- Vector field of the three-scroll chaotic system. -/
noncomputable def threeScrollVec (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![40 * (x 1 - x 0) + (16 / 100) * x 0 * x 2,
    55 * x 0 + 20 * x 1 - x 0 * x 2,
    -(65 / 100) * x 0 ^ 2 + x 0 * x 1 + (11 / 6) * x 2]

theorem threeScrollVec_def :
    threeScrollVec =
      fun x ↦ ![40 * (x 1 - x 0) + (16 / 100) * x 0 * x 2,
        55 * x 0 + 20 * x 1 - x 0 * x 2,
        -(65 / 100) * x 0 ^ 2 + x 0 * x 1 + (11 / 6) * x 2] := (rfl)

@[simp]
theorem threeScrollVec_apply (x : Fin 3 → ℝ) :
    threeScrollVec x =
      ![40 * (x 1 - x 0) + (16 / 100) * x 0 * x 2,
        55 * x 0 + 20 * x 1 - x 0 * x 2,
        -(65 / 100) * x 0 ^ 2 + x 0 * x 1 + (11 / 6) * x 2] := (rfl)

/-- The three-scroll chaotic vector field is equivariant under rotation by `π` about the
`z`-axis. -/
theorem isLinearEquivariant_threeScrollVec :
    IsLinearEquivariant rotPiZ threeScrollVec := by
  rw [isLinearEquivariant_iff]; intro x
  refine vec3_ext ?_ ?_ ?_ <;> simp [threeScrollVec_apply] <;> ring

end BenchmarkSystems

/-! ### 2. Sprott Reflection-Symmetric System -/

section SprottReflection

/-- Reflection across the plane `x = 0` in `ℝ³`, sending `(x, y, z)` to `(-x, y, z)`. -/
def reflectX : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  diagSignEquiv ![-1, 1, 1] fun i ↦ by fin_cases i <;> norm_num

theorem reflectX_def :
    (reflectX : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = fun x ↦ ![-x 0, x 1, x 2] := by
  funext x; exact vec3_ext (by simp [reflectX, diagSignEquiv])
    (by simp [reflectX, diagSignEquiv]) (by simp [reflectX, diagSignEquiv])

@[simp]
theorem reflectX_apply (x : Fin 3 → ℝ) : reflectX x = ![-x 0, x 1, x 2] :=
  vec3_ext (by simp [reflectX, diagSignEquiv]) (by simp [reflectX, diagSignEquiv])
    (by simp [reflectX, diagSignEquiv])

theorem reflectX_involutive (x : Fin 3 → ℝ) : reflectX (reflectX x) = x :=
  vec3_ext (by simp) (by simp) (by simp)

@[simp]
theorem reflectX_symm : reflectX.symm = reflectX := by ext x i; rfl

/-- Vector field of the Sprott reflection-equivariant system with parameter `a`. -/
def sprottReflectionVec (a : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 - x 0 * x 1, x 2, -x 1 - a * x 2 + x 0 ^ 2]

theorem sprottReflectionVec_def (a : ℝ) :
    sprottReflectionVec a =
      fun x ↦ ![x 0 - x 0 * x 1, x 2, -x 1 - a * x 2 + x 0 ^ 2] := (rfl)

@[simp]
theorem sprottReflectionVec_apply (a : ℝ) (x : Fin 3 → ℝ) :
    sprottReflectionVec a x = ![x 0 - x 0 * x 1, x 2, -x 1 - a * x 2 + x 0 ^ 2] := (rfl)

/-- The Sprott reflection vector field is equivariant under reflection across `x = 0`. -/
theorem isLinearEquivariant_sprottReflectionVec (a : ℝ) :
    IsLinearEquivariant reflectX (sprottReflectionVec a) := by
  rw [isLinearEquivariant_iff]; intro x
  refine vec3_ext ?_ ?_ ?_ <;> simp [sprottReflectionVec_apply]; ring

/-- On the reflection plane `x = 0`, the `x`-component of the Sprott vector field vanishes. -/
theorem sprottReflectionVec_plane_zero (a : ℝ) {x : Fin 3 → ℝ} (hx : x 0 = 0) :
    sprottReflectionVec a x 0 = 0 := by simp [sprottReflectionVec_apply, hx]

private lemma sprottReflection_x_formula {a : ℝ} {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ t, HasDerivAt γ (sprottReflectionVec a (γ t)) t) (t : ℝ) :
    γ t 0 = γ 0 0 * Real.exp (∫ s in (0 : ℝ)..t, (1 - γ s 1)) := by
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt
  have h1_cont : Continuous (fun s ↦ 1 - γ s 1) :=
    continuous_const.sub ((continuous_apply 1).comp hγ_cont)
  let F : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, (1 - γ s 1)
  have hF : ∀ u, HasDerivAt F (1 - γ u 1) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (h1_cont.intervalIntegrable 0 u)
      (h1_cont.stronglyMeasurableAtFilter _ _) h1_cont.continuousAt
  let g : ℝ → ℝ := fun u ↦ γ u 0 * Real.exp (-F u)
  have hg : ∀ u, HasDerivAt g 0 u := by
    intro u
    have hx : HasDerivAt (fun s ↦ γ s 0) (γ u 0 - γ u 0 * γ u 1) u := by
      have h0 : HasDerivAt (fun s ↦ proj3 0 (γ s)) (proj3 0 (sprottReflectionVec a (γ u))) u :=
        (proj3 0).hasFDerivAt.comp_hasDerivAt u (hγ u)
      exact h0
    have hexp : HasDerivAt (fun s ↦ Real.exp (-F s)) (Real.exp (-F u) * -(1 - γ u 1)) u :=
      (hF u).neg.exp
    convert hx.mul hexp using 1; ring
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hg u).differentiableAt) (fun u ↦ (hg u).deriv) t 0
  have hgt : γ t 0 * Real.exp (-F t) = γ 0 0 := by
    simpa [g, F, intervalIntegral.integral_same] using hg_const
  calc
    γ t 0 = (γ t 0 * Real.exp (-F t)) * Real.exp (F t) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = γ 0 0 * Real.exp (F t) := by rw [hgt]

/-- Every solution of the Sprott reflection-equivariant system starting with `x(0) > 0` remains
strictly in the half-space `x > 0` for all real time. -/
theorem sprottReflection_no_crossing_pos {a : ℝ} {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ t, HasDerivAt γ (sprottReflectionVec a (γ t)) t)
    (h0 : 0 < γ 0 0) (t : ℝ) : 0 < γ t 0 := by
  rw [sprottReflection_x_formula hγ t]; exact mul_pos h0 (Real.exp_pos _)

/-- Every solution of the Sprott reflection-equivariant system starting with `x(0) < 0` remains
strictly in the half-space `x < 0` for all real time. -/
theorem sprottReflection_no_crossing_neg {a : ℝ} {γ : ℝ → Fin 3 → ℝ}
    (hγ : ∀ t, HasDerivAt γ (sprottReflectionVec a (γ t)) t)
    (h0 : γ 0 0 < 0) (t : ℝ) : γ t 0 < 0 := by
  rw [sprottReflection_x_formula hγ t]; exact mul_neg_of_neg_of_pos h0 (Real.exp_pos _)

end SprottReflection

/-! ### 3. Lorenz63 Differential Coordinate Map and Induced System -/

section InducedLorenz

/-- The differential coordinate map `F_{x,3}` of the Lorenz63 system for the `x`-coordinate
observable. -/
def lorenz63DiffMapX (σ ρ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0, σ * (p 1 - p 0), σ * ((ρ + σ) * p 0 - (σ + 1) * p 1 - p 0 * p 2)]

theorem lorenz63DiffMapX_def (σ ρ : ℝ) :
    lorenz63DiffMapX σ ρ =
      fun p ↦ ![p 0, σ * (p 1 - p 0), σ * ((ρ + σ) * p 0 - (σ + 1) * p 1 - p 0 * p 2)] := (rfl)

@[simp]
theorem lorenz63DiffMapX_apply (σ ρ : ℝ) (p : Fin 3 → ℝ) :
    lorenz63DiffMapX σ ρ p =
      ![p 0, σ * (p 1 - p 0), σ * ((ρ + σ) * p 0 - (σ + 1) * p 1 - p 0 * p 2)] := (rfl)

/-- The three-dimensional Lie-derivative differential map of the Lorenz63 vector field with
observable `x` equals `lorenz63DiffMapX`. -/
theorem normalOutputCoord_lorenz63_x (σ ρ β : ℝ) :
    Dynamics.normalOutputCoord (lorenz63Vec σ ρ β) (fun p ↦ p 0) 3 = lorenz63DiffMapX σ ρ := by
  have hiter1 : Dynamics.iteratedLieDeriv (lorenz63Vec σ ρ β) 1 (fun p ↦ p 0) =
      fun p ↦ σ * (p 1 - p 0) := by
    funext p
    rw [Dynamics.iteratedLieDeriv_one, Dynamics.lieDeriv_def, (hasFDerivAt_proj3 0 p).fderiv]
    simp [proj3, lorenz63Vec_apply]
  have hiter2 : Dynamics.iteratedLieDeriv (lorenz63Vec σ ρ β) 2 (fun p ↦ p 0) =
      fun p ↦ σ * ((ρ + σ) * p 0 - (σ + 1) * p 1 - p 0 * p 2) := by
    funext p
    rw [Dynamics.iteratedLieDeriv_succ, hiter1, Dynamics.lieDeriv_def]
    have hd : HasFDerivAt (fun q : Fin 3 → ℝ ↦ σ * (q 1 - q 0))
        (σ • (proj3 1 - proj3 0)) p :=
      ((hasFDerivAt_proj3 1 p).sub (hasFDerivAt_proj3 0 p)).const_mul σ
    rw [hd.fderiv]
    simp only [smul_apply, sub_apply, proj3, ContinuousLinearMap.proj_apply,
      lorenz63Vec_apply, vec3_zero, vec3_one, smul_eq_mul]
    ring
  funext p; refine vec3_ext (by simp [lorenz63DiffMapX_apply]) ?_ ?_
  · simp only [Dynamics.normalOutputCoord_def, lorenz63DiffMapX_apply, Fin.val_one, hiter1,
      vec3_one]
  · simp only [Dynamics.normalOutputCoord_def, lorenz63DiffMapX_apply, Fin.val_two, hiter2,
      vec3_two]

/-- Explicit inverse of the `x`-observable differential coordinate map `lorenz63DiffMapX` on the
open domain `{u | u 0 ≠ 0}` for `σ ≠ 0`. -/
noncomputable def lorenz63DiffMapXInv (σ ρ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 0, u 0 + u 1 / σ, ρ - 1 - (σ + 1) * u 1 / (σ * u 0) - u 2 / (σ * u 0)]

theorem lorenz63DiffMapXInv_def (σ ρ : ℝ) :
    lorenz63DiffMapXInv σ ρ =
      fun u ↦ ![u 0, u 0 + u 1 / σ, ρ - 1 - (σ + 1) * u 1 / (σ * u 0) - u 2 / (σ * u 0)] := (rfl)

@[simp]
theorem lorenz63DiffMapXInv_apply (σ ρ : ℝ) (u : Fin 3 → ℝ) :
    lorenz63DiffMapXInv σ ρ u =
      ![u 0, u 0 + u 1 / σ, ρ - 1 - (σ + 1) * u 1 / (σ * u 0) - u 2 / (σ * u 0)] := (rfl)

/-- Left inverse identity for `lorenz63DiffMapX` off the plane `x = 0`. -/
theorem lorenz63DiffMapX_leftInv {σ ρ : ℝ} (hσ : σ ≠ 0) {p : Fin 3 → ℝ} (hp : p 0 ≠ 0) :
    lorenz63DiffMapXInv σ ρ (lorenz63DiffMapX σ ρ p) = p := by
  refine vec3_ext (by simp [lorenz63DiffMapXInv_apply, lorenz63DiffMapX_apply]) ?_ ?_
  · simp only [lorenz63DiffMapXInv_apply, lorenz63DiffMapX_apply, vec3_zero, vec3_one]
    field_simp; ring
  · simp only [lorenz63DiffMapXInv_apply, lorenz63DiffMapX_apply, vec3_zero, vec3_one, vec3_two]
    field_simp; ring

/-- Right inverse identity for `lorenz63DiffMapX` off the plane `u = 0`. -/
theorem lorenz63DiffMapX_rightInv {σ ρ : ℝ} (hσ : σ ≠ 0) {u : Fin 3 → ℝ} (hu : u 0 ≠ 0) :
    lorenz63DiffMapX σ ρ (lorenz63DiffMapXInv σ ρ u) = u := by
  refine vec3_ext (by simp [lorenz63DiffMapXInv_apply, lorenz63DiffMapX_apply]) ?_ ?_
  · simp only [lorenz63DiffMapXInv_apply, lorenz63DiffMapX_apply, vec3_zero, vec3_one]
    field_simp; ring
  · simp only [lorenz63DiffMapXInv_apply, lorenz63DiffMapX_apply, vec3_zero, vec3_one, vec3_two]
    field_simp; ring

/-- Top-order scalar function of the `x`-induced Lorenz63 companion vector field. -/
noncomputable def inducedLorenzTop (σ ρ β : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  β * σ * (ρ - 1) * u 0 - β * (σ + 1) * u 1 - (1 + β + σ) * u 2 -
    u 0 ^ 2 * u 1 - σ * u 0 ^ 3 + (u 1 / u 0) * (u 2 + (1 + σ) * u 1)

theorem inducedLorenzTop_def (σ ρ β : ℝ) :
    inducedLorenzTop σ ρ β = fun u ↦
      β * σ * (ρ - 1) * u 0 - β * (σ + 1) * u 1 - (1 + β + σ) * u 2 -
        u 0 ^ 2 * u 1 - σ * u 0 ^ 3 + (u 1 / u 0) * (u 2 + (1 + σ) * u 1) := (rfl)

@[simp]
theorem inducedLorenzTop_apply (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    inducedLorenzTop σ ρ β u =
      β * σ * (ρ - 1) * u 0 - β * (σ + 1) * u 1 - (1 + β + σ) * u 2 -
        u 0 ^ 2 * u 1 - σ * u 0 ^ 3 + (u 1 / u 0) * (u 2 + (1 + σ) * u 1) := (rfl)

/-- Companion vector field of the `x`-induced Lorenz63 system on `ℝ³`. -/
noncomputable def inducedLorenzVec (σ ρ β : ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  companionVectorField (inducedLorenzTop σ ρ β)

theorem inducedLorenzVec_def (σ ρ β : ℝ) :
    inducedLorenzVec σ ρ β = companionVectorField (inducedLorenzTop σ ρ β) := (rfl)

@[simp]
theorem inducedLorenzVec_apply (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    inducedLorenzVec σ ρ β u = ![u 1, u 2, inducedLorenzTop σ ρ β u] :=
  vec3_ext (companionVectorField_castSucc (inducedLorenzTop σ ρ β) u 0)
    (companionVectorField_castSucc (inducedLorenzTop σ ρ β) u 1)
    (companionVectorField_last (inducedLorenzTop σ ρ β) u)

/-- The differential map `lorenz63DiffMapX` pushes the Lorenz63 vector field forward to
`inducedLorenzVec` at every point off the plane `x = 0`. -/
theorem fderiv_lorenz63DiffMapX_apply (σ ρ β : ℝ) {p : Fin 3 → ℝ} (hp : p 0 ≠ 0) :
    fderiv ℝ (lorenz63DiffMapX σ ρ) p (lorenz63Vec σ ρ β p) =
      inducedLorenzVec σ ρ β (lorenz63DiffMapX σ ρ p) := by
  have h0 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0) (proj3 0) p := hasFDerivAt_proj3 0 p
  have h1 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ σ * (q 1 - q 0))
      (σ • (proj3 1 - proj3 0)) p :=
    ((hasFDerivAt_proj3 1 p).sub (hasFDerivAt_proj3 0 p)).const_mul σ
  have h2 : HasFDerivAt
      (fun q : Fin 3 → ℝ ↦ σ * ((ρ + σ) * q 0 - (σ + 1) * q 1 - q 0 * q 2))
      (σ • (((ρ + σ) • proj3 0 - (σ + 1) • proj3 1) -
        (p 0 • proj3 2 + p 2 • proj3 0))) p := by
    have ha := ((hasFDerivAt_proj3 0 p).const_mul (ρ + σ)).sub
      ((hasFDerivAt_proj3 1 p).const_mul (σ + 1))
    exact (ha.sub ((hasFDerivAt_proj3 0 p).mul (hasFDerivAt_proj3 2 p))).const_mul σ
  rw [lorenz63DiffMapX_def, fderiv_vec3_apply h0 h1 h2]
  refine vec3_ext (by simp [proj3, lorenz63Vec_apply, inducedLorenzVec_apply]) ?_ ?_
  · simp only [proj3, lorenz63Vec_apply, inducedLorenzVec_apply, smul_apply, sub_apply,
      ContinuousLinearMap.proj_apply, vec3_zero, vec3_one, vec3_two, smul_eq_mul]; ring
  · simp only [proj3, lorenz63Vec_apply, inducedLorenzVec_apply, inducedLorenzTop_apply,
      smul_apply, sub_apply, add_apply, ContinuousLinearMap.proj_apply, vec3_zero, vec3_one,
      vec3_two, smul_eq_mul]
    field_simp; ring

/-- The induced Lorenz63 vector field is odd, i.e., equivariant under spatial inversion. -/
theorem inducedLorenzVec_inversion (σ ρ β : ℝ) (u : Fin 3 → ℝ) :
    inducedLorenzVec σ ρ β (-u) = -inducedLorenzVec σ ρ β u := by
  refine vec3_ext (by simp [inducedLorenzVec_apply]) (by simp [inducedLorenzVec_apply]) ?_
  simp only [inducedLorenzVec_apply, inducedLorenzTop_apply, Pi.neg_apply, vec3_two,
    neg_div_neg_eq]
  ring

/-- Whenever `σ ≠ 0`, the top-order term of the induced Lorenz63 system does not agree with any
linear functional on the domain `{u | u 0 ≠ 0}`. -/
theorem not_linear_inducedLorenzTop {σ ρ β : ℝ} (hσ : σ ≠ 0) :
    ¬ ∃ L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, Set.EqOn (inducedLorenzTop σ ρ β) L {u | u 0 ≠ 0} := by
  rintro ⟨L, hL⟩
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  have h1 : inducedLorenzTop σ ρ β e₀ = L e₀ := hL (by simp [e₀])
  have h2 : inducedLorenzTop σ ρ β ((2 : ℝ) • e₀) = L ((2 : ℝ) • e₀) := hL (by simp [e₀])
  rw [map_smul, smul_eq_mul, ← h1] at h2
  simp only [inducedLorenzTop_apply, e₀, Pi.smul_apply, vec3_zero, vec3_one, vec3_two,
    smul_eq_mul] at h2
  exact hσ (by linarith)

end InducedLorenz

/-! ### 4. Burke & Shaw Invariant System and Gilmore Invariant Map -/

section InvariantBurkeShaw

/-- The two-to-one Gilmore quadratic invariant map `(x, y, z) ↦ (x² - y², 2xy, z)` modding out
rotation by `π` about the `z`-axis. -/
def gilmoreInvariantMap (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 ^ 2 - p 1 ^ 2, 2 * p 0 * p 1, p 2]

theorem gilmoreInvariantMap_def :
    gilmoreInvariantMap = fun p ↦ ![p 0 ^ 2 - p 1 ^ 2, 2 * p 0 * p 1, p 2] := (rfl)

@[simp]
theorem gilmoreInvariantMap_apply (p : Fin 3 → ℝ) :
    gilmoreInvariantMap p = ![p 0 ^ 2 - p 1 ^ 2, 2 * p 0 * p 1, p 2] := (rfl)

/-- `gilmoreInvariantMap` is invariant under rotation by `π` about the `z`-axis. -/
theorem gilmoreInvariantMap_rotPiZ (p : Fin 3 → ℝ) :
    gilmoreInvariantMap (rotPiZ p) = gilmoreInvariantMap p := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [gilmoreInvariantMap_apply]

/-- Two points in `ℝ³` have the same Gilmore invariant image if and only if they lie in the same
orbit of `rotPiZ`. -/
theorem gilmoreInvariantMap_eq_iff (p q : Fin 3 → ℝ) :
    gilmoreInvariantMap p = gilmoreInvariantMap q ↔ q = p ∨ q = rotPiZ p := by
  constructor
  · intro h
    have h0 : p 0 ^ 2 - p 1 ^ 2 = q 0 ^ 2 - q 1 ^ 2 := by
      simpa [gilmoreInvariantMap_apply] using congr_fun h 0
    have h1 : 2 * p 0 * p 1 = 2 * q 0 * q 1 := by
      simpa [gilmoreInvariantMap_apply] using congr_fun h 1
    have h2 : p 2 = q 2 := by simpa [gilmoreInvariantMap_apply] using congr_fun h 2
    have hsum_sq : (q 0 ^ 2 + q 1 ^ 2) ^ 2 = (p 0 ^ 2 + p 1 ^ 2) ^ 2 := by
      calc
        (q 0 ^ 2 + q 1 ^ 2) ^ 2 = (q 0 ^ 2 - q 1 ^ 2) ^ 2 + (2 * q 0 * q 1) ^ 2 := by ring
        _ = (p 0 ^ 2 - p 1 ^ 2) ^ 2 + (2 * p 0 * p 1) ^ 2 := by rw [← h0, ← h1]
        _ = (p 0 ^ 2 + p 1 ^ 2) ^ 2 := by ring
    have hsum : q 0 ^ 2 + q 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsum_sq with heq | hneg
      · exact heq
      · nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (p 0), sq_nonneg (p 1)]
    have hq0_sq : q 0 ^ 2 = p 0 ^ 2 := by linarith
    have hq1_sq : q 1 ^ 2 = p 1 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq0_sq with hq0 | hq0 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq1_sq with hq1 | hq1
    · left; exact vec3_ext hq0 hq1 h2.symm
    · rcases mul_eq_zero.mp (by rw [hq0, hq1] at h1; linarith : p 0 * p 1 = 0) with hp0 | hp1
      · right; exact vec3_ext (by simp [hq0, hp0]) (by simp [hq1]) (by simp [h2])
      · left; exact vec3_ext hq0 (by simp [hq1, hp1]) h2.symm
    · rcases mul_eq_zero.mp (by rw [hq0, hq1] at h1; linarith : p 0 * p 1 = 0) with hp0 | hp1
      · left; exact vec3_ext (by simp [hq0, hp0]) hq1 h2.symm
      · right; exact vec3_ext (by simp [hq0]) (by simp [hq1, hp1]) (by simp [h2])
    · right; exact vec3_ext (by simp [hq0]) (by simp [hq1]) (by simp [h2])
  · rintro (rfl | rfl)
    · rfl
    · exact (gilmoreInvariantMap_rotPiZ p).symm

/-- Vector field of the invariant Burke & Shaw system with radial norm `ρ = √(u² + v²)`. -/
noncomputable def invariantBurkeShawVec (α β : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let ρ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
  ![-(α + 1) * u 0 - α * (1 - u 2) * u 1 + (1 - α) * ρ,
    α * (1 - u 2) * u 0 - α * (1 + u 2) * ρ - (α + 1) * u 1,
    (α / 2) * u 1 + β]

theorem invariantBurkeShawVec_def (α β : ℝ) :
    invariantBurkeShawVec α β = fun u ↦
      let ρ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
      ![-(α + 1) * u 0 - α * (1 - u 2) * u 1 + (1 - α) * ρ,
        α * (1 - u 2) * u 0 - α * (1 + u 2) * ρ - (α + 1) * u 1,
        (α / 2) * u 1 + β] := (rfl)

@[simp]
theorem invariantBurkeShawVec_apply (α β : ℝ) (u : Fin 3 → ℝ) :
    invariantBurkeShawVec α β u =
      ![-(α + 1) * u 0 - α * (1 - u 2) * u 1 + (1 - α) * Real.sqrt (u 0 ^ 2 + u 1 ^ 2),
        α * (1 - u 2) * u 0 - α * (1 + u 2) * Real.sqrt (u 0 ^ 2 + u 1 ^ 2) - (α + 1) * u 1,
        (α / 2) * u 1 + β] := (rfl)

/-- The Gilmore quadratic invariant map conjugates the Burke & Shaw vector field to
`invariantBurkeShawVec` everywhere on `ℝ³`. -/
theorem fderiv_gilmoreInvariantMap_burkeShaw (α β : ℝ) (p : Fin 3 → ℝ) :
    fderiv ℝ gilmoreInvariantMap p (burkeShawVec α β p) =
      invariantBurkeShawVec α β (gilmoreInvariantMap p) := by
  have h0 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0 ^ 2 - q 1 ^ 2)
      ((2 * p 0) • proj3 0 - (2 * p 1) • proj3 1) p := by
    have ha : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0 ^ 2) ((2 * p 0) • proj3 0) p := by
      convert (hasFDerivAt_proj3 0 p).pow 2 using 1; ext v; simp [pow_one, mul_assoc]
    have hb : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 1 ^ 2) ((2 * p 1) • proj3 1) p := by
      convert (hasFDerivAt_proj3 1 p).pow 2 using 1; ext v; simp [pow_one, mul_assoc]
    exact ha.sub hb
  have h1 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ 2 * q 0 * q 1)
      ((2 * p 0) • proj3 1 + p 1 • ((2 : ℝ) • proj3 0)) p :=
    ((hasFDerivAt_proj3 0 p).const_mul 2).mul (hasFDerivAt_proj3 1 p)
  have h2 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 2) (proj3 2) p := hasFDerivAt_proj3 2 p
  have hsqrt : Real.sqrt ((p 0 ^ 2 - p 1 ^ 2) ^ 2 + (2 * p 0 * p 1) ^ 2) =
      p 0 ^ 2 + p 1 ^ 2 := by
    have hsq : (p 0 ^ 2 - p 1 ^ 2) ^ 2 + (2 * p 0 * p 1) ^ 2 = (p 0 ^ 2 + p 1 ^ 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [gilmoreInvariantMap_def, fderiv_vec3_apply h0 h1 h2]
  refine vec3_ext ?_ ?_ ?_
  · simp only [invariantBurkeShawVec_apply, burkeShawVec_apply, proj3, sub_apply, smul_apply,
      ContinuousLinearMap.proj_apply, vec3_zero, vec3_one, vec3_two, smul_eq_mul]
    rw [hsqrt]; ring
  · simp only [invariantBurkeShawVec_apply, burkeShawVec_apply, proj3, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, vec3_zero, vec3_one, vec3_two, smul_eq_mul]
    rw [hsqrt]; ring
  · simp only [invariantBurkeShawVec_apply, burkeShawVec_apply, proj3,
      ContinuousLinearMap.proj_apply, vec3_zero, vec3_one, vec3_two]
    ring

/-- The invariant Burke & Shaw vector field is not in companion form `u' = v` at `![1, 0, 0]`. -/
theorem invariantBurkeShawVec_not_companion :
    invariantBurkeShawVec (-10) (4272 / 1000) ![1, 0, 0] 0 ≠ (![1, 0, 0] : Fin 3 → ℝ) 1 := by
  simp [invariantBurkeShawVec_apply]; norm_num

/-- The `z`-observable Lie-derivative differential map of the Burke & Shaw system is not
conjugate to `invariantBurkeShawVec` at `![1, 0, 0]` with canonical parameters. -/
theorem burkeShaw_diffMapZ_not_conjugate_invariant :
    let v := burkeShawVec (-10) (4272 / 1000)
    let F := Dynamics.normalOutputCoord v (fun q ↦ q 2) 3
    let p : Fin 3 → ℝ := ![1, 0, 0]
    fderiv ℝ F p (v p) ≠ invariantBurkeShawVec (-10) (4272 / 1000) (F p) := by
  intro v F p hEq
  have h1 : Dynamics.iteratedLieDeriv v 1 (fun q ↦ q 2) =
      fun q ↦ (4272 / 1000 : ℝ) + (-10) * q 0 * q 1 := by
    funext q
    rw [Dynamics.iteratedLieDeriv_one, Dynamics.lieDeriv_def, (hasFDerivAt_proj3 2 q).fderiv]
    simp [proj3, v, burkeShawVec_apply]
  have h2 : Dynamics.iteratedLieDeriv v 2 (fun q ↦ q 2) =
      fun q ↦ (-10 : ℝ) * q 0 * (-q 1 - (-10) * q 0 * q 2) +
        q 1 * ((-10) * (-(-10) * (q 0 + q 1))) := by
    funext q; rw [Dynamics.iteratedLieDeriv_succ, h1, Dynamics.lieDeriv_def]
    have hd : HasFDerivAt (fun r : Fin 3 → ℝ ↦ (4272 / 1000 : ℝ) + (-10) * r 0 * r 1)
        (((-10 : ℝ) * q 0) • proj3 1 + q 1 • ((-10 : ℝ) • proj3 0)) q := by
      have hm := ((hasFDerivAt_proj3 0 q).const_mul (-10)).mul (hasFDerivAt_proj3 1 q)
      have ha := (hasFDerivAt_const (4272 / 1000 : ℝ) q).add hm
      rwa [zero_add] at ha
    rw [hd.fderiv]; simp [proj3, v, burkeShawVec_apply]
  have hF_eq : F = fun q ↦ ![q 2, (4272 / 1000 : ℝ) + (-10) * q 0 * q 1,
      (-10 : ℝ) * q 0 * (-q 1 - (-10) * q 0 * q 2) +
        q 1 * ((-10) * (-(-10) * (q 0 + q 1)))] := by
    funext q; refine vec3_ext (by simp [F]) ?_ ?_
    · simp only [F, Dynamics.normalOutputCoord_def, Fin.val_one, h1, vec3_one]
    · simp only [F, Dynamics.normalOutputCoord_def, Fin.val_two, h2, vec3_two]
  have hdiff : ∀ i : Fin 3, DifferentiableAt ℝ (fun q ↦ F q i) p := by
    have hp0 := (hasFDerivAt_proj3 0 p).differentiableAt
    have hp1 := (hasFDerivAt_proj3 1 p).differentiableAt
    have hp2 := (hasFDerivAt_proj3 2 p).differentiableAt
    intro i; fin_cases i
    · simp only [hF_eq]; exact hp2
    · simp only [hF_eq]
      exact (differentiableAt_const _).add ((hp0.const_mul _).mul hp1)
    · simp only [hF_eq]
      exact ((hp0.const_mul _).mul (hp1.neg.sub ((hp0.const_mul _).mul hp2))).add
        (hp1.mul (((hp0.add hp1).const_mul _).const_mul _))
  have hcoord0 : fderiv ℝ F p (v p) 0 = 4272 / 1000 := by
    rw [fderiv_pi hdiff, ContinuousLinearMap.pi_apply]
    have hF0 : (fun q : Fin 3 → ℝ ↦ F q 0) = fun q ↦ q 2 := by funext q; simp [hF_eq]
    rw [hF0, (hasFDerivAt_proj3 2 p).fderiv]; simp [proj3, v, p, burkeShawVec_apply]
  have hFp : F p = ![0, 4272 / 1000, 0] := by
    rw [hF_eq]; exact vec3_ext (by simp [p]) (by simp [p]) (by simp [p])
  have hrhs0 : invariantBurkeShawVec (-10) (4272 / 1000) (F p) 0 = 21 * (4272 / 1000) := by
    rw [hFp]
    change -((-10 : ℝ) + 1) * 0 - (-10) * (1 - 0) * (4272 / 1000) +
        (1 - (-10)) * Real.sqrt (0 ^ 2 + (4272 / 1000) ^ 2) = 21 * (4272 / 1000)
    rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (by norm_num)]; ring
  have h0 := congr_fun hEq 0
  rw [hcoord0, hrhs0] at h0; norm_num at h0

end InvariantBurkeShaw

/-! ### 5. High-Dimensional Two-Fold and Four-Fold Rotation-Symmetric Systems -/

section HighDimAndFourFold

/-- Order-two linear involution on `ℝ⁴` sending `(x, y, z, w)` to `(-x, -y, z, -w)`. -/
def rotPi4DZ : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  diagSignEquiv ![-1, -1, 1, -1] fun i ↦ by fin_cases i <;> norm_num

theorem rotPi4DZ_def :
    (rotPi4DZ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) = fun x ↦ ![-x 0, -x 1, x 2, -x 3] := by
  funext x; ext i; fin_cases i <;> simp [rotPi4DZ, diagSignEquiv]

@[simp]
theorem rotPi4DZ_apply (x : Fin 4 → ℝ) : rotPi4DZ x = ![-x 0, -x 1, x 2, -x 3] := by
  ext i; fin_cases i <;> simp [rotPi4DZ, diagSignEquiv]

/-- Order-two linear involution on `ℝ⁴` sending `(x, y, z, w)` to `(-x, -y, z, w)`. -/
def rotPi4DZClaimed : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  diagSignEquiv ![-1, -1, 1, 1] fun i ↦ by fin_cases i <;> norm_num

theorem rotPi4DZClaimed_def :
    (rotPi4DZClaimed : (Fin 4 → ℝ) → (Fin 4 → ℝ)) = fun x ↦ ![-x 0, -x 1, x 2, x 3] := by
  funext x; ext i; fin_cases i <;> simp [rotPi4DZClaimed, diagSignEquiv]

@[simp]
theorem rotPi4DZClaimed_apply (x : Fin 4 → ℝ) : rotPi4DZClaimed x = ![-x 0, -x 1, x 2, x 3] := by
  ext i; fin_cases i <;> simp [rotPi4DZClaimed, diagSignEquiv]

/-- Vector field of the four-dimensional dissipative Lorenz-like system with parameters `a`, `b`,
and `c`. -/
def dissipative4DVec (a b c : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![a * (x 1 - x 0), x 0 * x 2 + x 3, b - x 0 * x 1, x 1 * x 2 - c * x 3]

theorem dissipative4DVec_def (a b c : ℝ) :
    dissipative4DVec a b c =
      fun x ↦ ![a * (x 1 - x 0), x 0 * x 2 + x 3, b - x 0 * x 1, x 1 * x 2 - c * x 3] := (rfl)

@[simp]
theorem dissipative4DVec_apply (a b c : ℝ) (x : Fin 4 → ℝ) :
    dissipative4DVec a b c x =
      ![a * (x 1 - x 0), x 0 * x 2 + x 3, b - x 0 * x 1, x 1 * x 2 - c * x 3] := (rfl)

/-- The four-dimensional dissipative Lorenz-like vector field is equivariant under
`(x, y, z, w) ↦ (-x, -y, z, -w)`. -/
theorem isLinearEquivariant_dissipative4DVec (a b c : ℝ) :
    IsLinearEquivariant rotPi4DZ (dissipative4DVec a b c) := by
  rw [isLinearEquivariant_iff]; intro x; ext i
  fin_cases i <;> simp [dissipative4DVec_apply] <;> ring

/-- Vector field of the four-dimensional hyperchaotic Lorenz-like system with controller gains
`k₁` and `k₂`. -/
noncomputable def hyperchaotic4DLorenzVec (k₁ k₂ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![10 * (x 1 - x 0), 28 * x 0 - x 1 - x 0 * x 2 + x 3,
    -(8 / 3) * x 2 + x 0 * x 1, -k₁ * x 0 - k₂ * x 1]

theorem hyperchaotic4DLorenzVec_def (k₁ k₂ : ℝ) :
    hyperchaotic4DLorenzVec k₁ k₂ = fun x ↦
      ![10 * (x 1 - x 0), 28 * x 0 - x 1 - x 0 * x 2 + x 3,
        -(8 / 3) * x 2 + x 0 * x 1, -k₁ * x 0 - k₂ * x 1] := (rfl)

@[simp]
theorem hyperchaotic4DLorenzVec_apply (k₁ k₂ : ℝ) (x : Fin 4 → ℝ) :
    hyperchaotic4DLorenzVec k₁ k₂ x =
      ![10 * (x 1 - x 0), 28 * x 0 - x 1 - x 0 * x 2 + x 3,
        -(8 / 3) * x 2 + x 0 * x 1, -k₁ * x 0 - k₂ * x 1] := (rfl)

/-- The four-dimensional hyperchaotic Lorenz-like system is not equivariant under
`(x, y, z, w) ↦ (-x, -y, z, w)` for any `k₁, k₂ : ℝ`. -/
theorem not_isLinearEquivariant_hyperchaotic4DLorenzVec_claimed (k₁ k₂ : ℝ) :
    ¬ IsLinearEquivariant rotPi4DZClaimed (hyperchaotic4DLorenzVec k₁ k₂) := by
  rw [isLinearEquivariant_iff]; intro h
  have h1 := congr_fun (h ![0, 0, 0, 1]) 1
  simp [hyperchaotic4DLorenzVec_apply] at h1; norm_num at h1

/-- The four-dimensional hyperchaotic Lorenz-like system is equivariant under the sign-flipping
symmetry `(x, y, z, w) ↦ (-x, -y, z, -w)` for all `k₁, k₂ : ℝ`. -/
theorem isLinearEquivariant_hyperchaotic4DLorenzVec (k₁ k₂ : ℝ) :
    IsLinearEquivariant rotPi4DZ (hyperchaotic4DLorenzVec k₁ k₂) := by
  rw [isLinearEquivariant_iff]; intro x; ext i
  fin_cases i <;> simp [hyperchaotic4DLorenzVec_apply] <;> ring

/-- Order-two linear involution on `ℝ⁵` sending `(x, y, z, u, v)` to `(-x, -y, z, -u, -v)`. -/
def rotPi5DZ : (Fin 5 → ℝ) ≃L[ℝ] (Fin 5 → ℝ) :=
  diagSignEquiv ![-1, -1, 1, -1, -1] fun i ↦ by fin_cases i <;> norm_num

theorem rotPi5DZ_def :
    (rotPi5DZ : (Fin 5 → ℝ) → (Fin 5 → ℝ)) = fun x ↦ ![-x 0, -x 1, x 2, -x 3, -x 4] := by
  funext x; ext i; fin_cases i <;> simp [rotPi5DZ, diagSignEquiv]

@[simp]
theorem rotPi5DZ_apply (x : Fin 5 → ℝ) : rotPi5DZ x = ![-x 0, -x 1, x 2, -x 3, -x 4] := by
  ext i; fin_cases i <;> simp [rotPi5DZ, diagSignEquiv]

/-- Vector field of the five-dimensional hyperchaotic Lorenz-like system with controller gains
`k₁` and `k₂`. -/
noncomputable def hyperchaotic5DLorenzVec (k₁ k₂ : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![10 * (x 1 - x 0) + x 3, 28 * x 0 - x 1 - x 0 * x 2 - x 4,
    -(8 / 3) * x 2 + x 0 * x 1, -x 0 * x 2 + k₁ * x 3, k₂ * x 1]

theorem hyperchaotic5DLorenzVec_def (k₁ k₂ : ℝ) :
    hyperchaotic5DLorenzVec k₁ k₂ = fun x ↦
      ![10 * (x 1 - x 0) + x 3, 28 * x 0 - x 1 - x 0 * x 2 - x 4,
        -(8 / 3) * x 2 + x 0 * x 1, -x 0 * x 2 + k₁ * x 3, k₂ * x 1] := (rfl)

@[simp]
theorem hyperchaotic5DLorenzVec_apply (k₁ k₂ : ℝ) (x : Fin 5 → ℝ) :
    hyperchaotic5DLorenzVec k₁ k₂ x =
      ![10 * (x 1 - x 0) + x 3, 28 * x 0 - x 1 - x 0 * x 2 - x 4,
        -(8 / 3) * x 2 + x 0 * x 1, -x 0 * x 2 + k₁ * x 3, k₂ * x 1] := (rfl)

/-- The five-dimensional hyperchaotic Lorenz-like vector field is equivariant under
`(x, y, z, u, v) ↦ (-x, -y, z, -u, -v)`. -/
theorem isLinearEquivariant_hyperchaotic5DLorenzVec (k₁ k₂ : ℝ) :
    IsLinearEquivariant rotPi5DZ (hyperchaotic5DLorenzVec k₁ k₂) := by
  rw [isLinearEquivariant_iff]; intro x; ext i
  fin_cases i <;> simp [hyperchaotic5DLorenzVec_apply] <;> ring

/-- Rotation by `π / 2` about the `z`-axis on `ℝ³`, sending `(x, y, z)` to `(-y, x, z)`. -/
def rotHalfPiZ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) where
  toFun p := ![-p 1, p 0, p 2]
  invFun p := ![p 1, -p 0, p 2]
  map_add' p q := vec3_ext (by simp; ring) (by simp) (by simp)
  map_smul' c p := vec3_ext (by simp) (by simp) (by simp)
  left_inv p := vec3_ext (by simp) (by simp) (by simp)
  right_inv p := vec3_ext (by simp) (by simp) (by simp)
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact (continuous_apply 1).neg
    · exact continuous_apply 0
    · exact continuous_apply 2
  continuous_invFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_apply 1
    · exact (continuous_apply 0).neg
    · exact continuous_apply 2

theorem rotHalfPiZ_def :
    (rotHalfPiZ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = fun p ↦ ![-p 1, p 0, p 2] := (rfl)

@[simp]
theorem rotHalfPiZ_apply (p : Fin 3 → ℝ) : rotHalfPiZ p = ![-p 1, p 0, p 2] := (rfl)

/-- Applying `rotHalfPiZ` twice yields rotation by `π` about the `z`-axis. -/
theorem rotHalfPiZ_sq (p : Fin 3 → ℝ) : rotHalfPiZ (rotHalfPiZ p) = rotPiZ p :=
  vec3_ext (by simp) (by simp) (by simp)

/-- `rotHalfPiZ` has fourth power equal to the identity. -/
theorem rotHalfPiZ_pow_four (p : Fin 3 → ℝ) : rotHalfPiZ^[4] p = p := by
  change rotHalfPiZ (rotHalfPiZ (rotHalfPiZ (rotHalfPiZ p))) = p
  rw [rotHalfPiZ_sq, rotHalfPiZ_sq, rotPiZ_involutive]

/-- `rotHalfPiZ` is not the identity transformation. -/
theorem rotHalfPiZ_ne_id : rotHalfPiZ ≠ ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ) := by
  intro h; have h1 := congr_fun (congr_arg (fun L ↦ L ![1, 0, 0]) h) 0; norm_num at h1

/-- The square of `rotHalfPiZ` is not the identity transformation. -/
theorem rotHalfPiZ_sq_ne_id :
    rotHalfPiZ.trans rotHalfPiZ ≠ ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ) := by
  intro h; have h1 := congr_fun (congr_arg (fun L ↦ L ![1, 0, 0]) h) 0; norm_num at h1

/-- Vector field of the four-fold rotation-symmetric Burke & Shaw system with parameters `S`
and `V`. -/
noncomputable def fourFoldBurkeShawVec (S V : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let x := p 0; let y := p 1; let z := p 2; let R2 := x ^ 2 + y ^ 2
  let u3 := x ^ 3 - 3 * x * y ^ 2; let v3 := 3 * x ^ 2 * y - y ^ 3
  let v4 := 4 * x ^ 3 * y - 4 * x * y ^ 3
  ![-(S + 1) * x / 4 - S * (1 - z) * y / 4 + (u3 * (1 - S) - v3 * S * (1 + z)) / (4 * R2),
    S * (1 - z) * x / 4 - (S + 1) * y / 4 - (v3 * (1 - S) + u3 * S * (1 + z)) / (4 * R2),
    V + (S / 2) * v4]

theorem fourFoldBurkeShawVec_def (S V : ℝ) :
    fourFoldBurkeShawVec S V = fun p ↦
      let x := p 0; let y := p 1; let z := p 2; let R2 := x ^ 2 + y ^ 2
      let u3 := x ^ 3 - 3 * x * y ^ 2; let v3 := 3 * x ^ 2 * y - y ^ 3
      let v4 := 4 * x ^ 3 * y - 4 * x * y ^ 3
      ![-(S + 1) * x / 4 - S * (1 - z) * y / 4 + (u3 * (1 - S) - v3 * S * (1 + z)) / (4 * R2),
        S * (1 - z) * x / 4 - (S + 1) * y / 4 - (v3 * (1 - S) + u3 * S * (1 + z)) / (4 * R2),
        V + (S / 2) * v4] := (rfl)

@[simp]
theorem fourFoldBurkeShawVec_apply (S V : ℝ) (p : Fin 3 → ℝ) :
    fourFoldBurkeShawVec S V p =
      ![-(S + 1) * p 0 / 4 - S * (1 - p 2) * p 1 / 4 +
          ((p 0 ^ 3 - 3 * p 0 * p 1 ^ 2) * (1 - S) -
            (3 * p 0 ^ 2 * p 1 - p 1 ^ 3) * S * (1 + p 2)) / (4 * (p 0 ^ 2 + p 1 ^ 2)),
        S * (1 - p 2) * p 0 / 4 - (S + 1) * p 1 / 4 -
          ((3 * p 0 ^ 2 * p 1 - p 1 ^ 3) * (1 - S) +
            (p 0 ^ 3 - 3 * p 0 * p 1 ^ 2) * S * (1 + p 2)) / (4 * (p 0 ^ 2 + p 1 ^ 2)),
        V + (S / 2) * (4 * p 0 ^ 3 * p 1 - 4 * p 0 * p 1 ^ 3)] := (rfl)

/-- The four-fold Burke & Shaw vector field is equivariant under rotation by `π / 2` about the
`z`-axis everywhere on `ℝ³`. -/
theorem isLinearEquivariant_fourFoldBurkeShawVec (S V : ℝ) :
    IsLinearEquivariant rotHalfPiZ (fourFoldBurkeShawVec S V) := by
  rw [isLinearEquivariant_iff]; intro p
  refine vec3_ext ?_ ?_ ?_
  · simp only [rotHalfPiZ_apply, fourFoldBurkeShawVec_apply, vec3_zero, vec3_one, vec3_two]
    have hd : 4 * ((-p 1) ^ 2 + p 0 ^ 2) = 4 * (p 0 ^ 2 + p 1 ^ 2) := by ring
    have hn : ((-p 1) ^ 3 - 3 * (-p 1) * p 0 ^ 2) * (1 - S) -
        (3 * (-p 1) ^ 2 * p 0 - p 0 ^ 3) * S * (1 + p 2) =
        (3 * p 0 ^ 2 * p 1 - p 1 ^ 3) * (1 - S) +
        (p 0 ^ 3 - 3 * p 0 * p 1 ^ 2) * S * (1 + p 2) := by ring
    rw [hd, hn]; ring
  · simp only [rotHalfPiZ_apply, fourFoldBurkeShawVec_apply, vec3_zero, vec3_one, vec3_two]
    have hd : 4 * ((-p 1) ^ 2 + p 0 ^ 2) = 4 * (p 0 ^ 2 + p 1 ^ 2) := by ring
    have hn : (3 * (-p 1) ^ 2 * p 0 - p 0 ^ 3) * (1 - S) +
        ((-p 1) ^ 3 - 3 * (-p 1) * p 0 ^ 2) * S * (1 + p 2) =
        -((p 0 ^ 3 - 3 * p 0 * p 1 ^ 2) * (1 - S) -
          (3 * p 0 ^ 2 * p 1 - p 1 ^ 3) * S * (1 + p 2)) := by ring
    rw [hd, hn, neg_div]; ring
  · simp only [rotHalfPiZ_apply, fourFoldBurkeShawVec_apply, vec3_zero, vec3_one, vec3_two]; ring

end HighDimAndFourFold

end Papers.arxiv_2505_04815
