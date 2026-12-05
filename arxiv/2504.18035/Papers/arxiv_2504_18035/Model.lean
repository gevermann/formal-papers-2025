module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: D
Bhanu Prakash and D K K Vamsi, "Dynamics and Control of Additional Food Provided Prey-Predator
Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition among
Predators", arXiv:2504.18035 (v1), https://arxiv.org/abs/2504.18035. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Additional-Food Holling Type-III Predator–Prey Model, Scaling, Positivity, and Boundedness

Formalization of Sections 2 and 3 of D Bhanu Prakash and D K K Vamsi, *Dynamics and Control of
Additional Food Provided Prey-Predator Systems exhibiting Holling Type-III Functional Response and
Intra-specific Competition among Predators* (`arXiv:2504.18035v1`):

- Unscaled dimensional systems with and without additional food (`unscaledNoAddFoodField`,
  `unscaledField`) and nondimensional rescaled vector field (`rescaledField`);
- Exact equivalence of ODE trajectories under the nondimensional coordinate and time rescaling
  $N = a x$, $P = \frac{a r}{c} y$, $t = r T$ (`rescaledSol_iff_unscaledSol`);
- Invariant boundary axes $x = 0$ and $y = 0$, strict positivity persistence of the first
  quadrant (`mem_posQuad_of_isLocalForwardODESol`), local Lipschitzness on `Set.univ`
  (`locallyLipschitzOn_rescaledField`), and Theorem `\ref{3iscdbound}`: global existence,
  uniqueness, and ultimate boundedness `W(t) = x(t) + y(t)/δ ≤ M/K + (W(0) - M/K)e^{-Kt}`
  (`existsUnique_globalForwardODESol_posQuad`, `lyapunovSum_le_exp_bound`,
  `eventually_lyapunovSum_le`).

## Main declarations

- `Papers.arxiv_2504_18035.unscaledNoAddFoodField`, `Papers.arxiv_2504_18035.unscaledField`,
  `Papers.arxiv_2504_18035.rescaledField`, `Papers.arxiv_2504_18035.rescaledFst`,
  `Papers.arxiv_2504_18035.rescaledSnd`: ODE vector fields.
- `Papers.arxiv_2504_18035.rescaledSol_iff_unscaledSol`: scaling equivalence between dimensional
  and nondimensional ODE trajectories.
- `Papers.arxiv_2504_18035.eq_zero_fst_of_zero`, `Papers.arxiv_2504_18035.eq_zero_snd_of_zero`,
  `Papers.arxiv_2504_18035.pos_fst_of_pos`, `Papers.arxiv_2504_18035.pos_snd_of_pos`,
  `Papers.arxiv_2504_18035.mem_posQuad_of_isLocalForwardODESol`,
  `Papers.arxiv_2504_18035.isPositivelyInvariant_posQuad`: axis invariance and positive-quadrant
  persistence.
- `Papers.arxiv_2504_18035.locallyLipschitzOn_rescaledField`,
  `Papers.arxiv_2504_18035.lyapunovSum_le_exp_bound`,
  `Papers.arxiv_2504_18035.existsUnique_globalForwardODESol_posQuad`,
  `Papers.arxiv_2504_18035.eventually_lyapunovSum_le`: global existence, uniqueness, and
  ultimate boundedness.

## Source correspondence (`arXiv:2504.18035v1`)

- Section 2 (`sec:3iscdmodel`), Equations `\eqref{3iscdnoa}`, `\eqref{3iscda}`, `\eqref{3iscd}`:
  `unscaledNoAddFoodField`, `unscaledField`, `rescaledField`, `rescaledSol_iff_unscaledSol`.
- Section 3 (`sec:3iscdposi`), Subsection 3.1: `eq_zero_fst_of_zero`, `eq_zero_snd_of_zero`,
  `pos_fst_of_pos`, `pos_snd_of_pos`, `mem_posQuad_of_isLocalForwardODESol`,
  `isPositivelyInvariant_posQuad`.
- Section 3 (`sec:3iscdposi`), Theorem `\ref{3iscdbound}`:
  `lyapunovSum_le_exp_bound`, `existsUnique_globalForwardODESol_posQuad`,
  `eventually_lyapunovSum_le`.

## Formalization Notes

None in theorem statements. Note that in the proof of Theorem `\ref{3iscdbound}`, line 171 of
`main.tex` bounds `\xi y / (1 + x^2 + \alpha\xi) + ((K - m)/\delta) y - (\epsilon/\delta) y^2`
by `\frac{\xi}{\epsilon} + \frac{(K-m)^2}{4\epsilon}`, whereas the exact bound on positive states is
`\frac{(\xi\delta + K - m)^2}{4 \delta \epsilon}`; the formal proof uses the sharp bound.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2504_18035

/-! ### 1. Dimensional and Nondimensional Vector Fields and Scaling Equivalence -/

section VectorFields

/-- Positive open first quadrant `{(x, y) ∈ ℝ × ℝ | 0 < x ∧ 0 < y}`. -/
def posQuad : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}

theorem posQuad_def : posQuad = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := rfl

@[simp, grind =]
theorem mem_posQuad_iff {p : ℝ × ℝ} : p ∈ posQuad ↔ 0 < p.1 ∧ 0 < p.2 := Iff.rfl

theorem isOpen_posQuad : IsOpen posQuad :=
  isOpen_Ioi.preimage continuous_fst |>.inter (isOpen_Ioi.preimage continuous_snd)

/-- Closed first quadrant `{(x, y) ∈ ℝ × ℝ | 0 ≤ x ∧ 0 ≤ y}`. -/
def nonnegQuad : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

theorem nonnegQuad_def : nonnegQuad = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := rfl

@[simp, grind =]
theorem mem_nonnegQuad_iff {p : ℝ × ℝ} : p ∈ nonnegQuad ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := Iff.rfl

theorem isClosed_nonnegQuad : IsClosed nonnegQuad :=
  isClosed_Ici.preimage continuous_fst |>.inter (isClosed_Ici.preimage continuous_snd)

/-- Unscaled dimensional vector field in the absence of additional food. -/
noncomputable def unscaledNoAddFoodField (r K c a δ₁ m₁ d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (r * p.1 * (1 - p.1 / K) - c * p.1 ^ 2 * p.2 / (a ^ 2 + p.1 ^ 2),
   δ₁ * (p.1 ^ 2 / (a ^ 2 + p.1 ^ 2)) * p.2 - m₁ * p.2 - d * p.2 ^ 2)

theorem unscaledNoAddFoodField_def (r K c a δ₁ m₁ d : ℝ) (p : ℝ × ℝ) :
    unscaledNoAddFoodField r K c a δ₁ m₁ d p =
      (r * p.1 * (1 - p.1 / K) - c * p.1 ^ 2 * p.2 / (a ^ 2 + p.1 ^ 2),
       δ₁ * (p.1 ^ 2 / (a ^ 2 + p.1 ^ 2)) * p.2 - m₁ * p.2 - d * p.2 ^ 2) := rfl

@[simp, grind =]
theorem unscaledNoAddFoodField_apply (r K c a δ₁ m₁ d N P : ℝ) :
    unscaledNoAddFoodField r K c a δ₁ m₁ d (N, P) =
      (r * N * (1 - N / K) - c * N ^ 2 * P / (a ^ 2 + N ^ 2),
       δ₁ * (N ^ 2 / (a ^ 2 + N ^ 2)) * P - m₁ * P - d * P ^ 2) := rfl

/-- Unscaled dimensional vector field with additional food `A`, quality `α`, search ratio `η`, and
intra-specific predator competition `d`. -/
noncomputable def unscaledField (r K c a δ₁ m₁ d α η A : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (r * p.1 * (1 - p.1 / K) - c * p.1 ^ 2 * p.2 / (a ^ 2 + p.1 ^ 2 + α * η * A ^ 2),
   δ₁ * ((p.1 ^ 2 + η * A ^ 2) / (a ^ 2 + p.1 ^ 2 + α * η * A ^ 2)) * p.2 - m₁ * p.2 - d * p.2 ^ 2)

theorem unscaledField_def (r K c a δ₁ m₁ d α η A : ℝ) (p : ℝ × ℝ) :
    unscaledField r K c a δ₁ m₁ d α η A p =
      (r * p.1 * (1 - p.1 / K) - c * p.1 ^ 2 * p.2 / (a ^ 2 + p.1 ^ 2 + α * η * A ^ 2),
       δ₁ * ((p.1 ^ 2 + η * A ^ 2) / (a ^ 2 + p.1 ^ 2 + α * η * A ^ 2)) * p.2 -
         m₁ * p.2 - d * p.2 ^ 2) := rfl

@[simp, grind =]
theorem unscaledField_apply (r K c a δ₁ m₁ d α η A N P : ℝ) :
    unscaledField r K c a δ₁ m₁ d α η A (N, P) =
      (r * N * (1 - N / K) - c * N ^ 2 * P / (a ^ 2 + N ^ 2 + α * η * A ^ 2),
       δ₁ * ((N ^ 2 + η * A ^ 2) / (a ^ 2 + N ^ 2 + α * η * A ^ 2)) * P -
         m₁ * P - d * P ^ 2) := rfl

/-- When additional food `A = 0`, `unscaledField` reduces to `unscaledNoAddFoodField`. -/
@[simp]
theorem unscaledField_zero_addFood (r K c a δ₁ m₁ d α η : ℝ) :
    unscaledField r K c a δ₁ m₁ d α η 0 = unscaledNoAddFoodField r K c a δ₁ m₁ d := by
  ext ⟨N, P⟩ <;> simp

/-- First component `f(x, y)` of the nondimensional system:
`x * (1 - x / γ) - x ^ 2 * y / (1 + x ^ 2 + α * ξ)`. -/
noncomputable def rescaledFst (γ α ξ x y : ℝ) : ℝ :=
  x * (1 - x / γ) - x ^ 2 * y / (1 + x ^ 2 + α * ξ)

theorem rescaledFst_def (γ α ξ x y : ℝ) :
    rescaledFst γ α ξ x y = x * (1 - x / γ) - x ^ 2 * y / (1 + x ^ 2 + α * ξ) := rfl

/-- Second component `g(x, y)` of the nondimensional system:
`δ * (x ^ 2 + ξ) * y / (1 + x ^ 2 + α * ξ) - m * y - ε * y ^ 2`. -/
noncomputable def rescaledSnd (δ m ε α ξ x y : ℝ) : ℝ :=
  δ * (x ^ 2 + ξ) * y / (1 + x ^ 2 + α * ξ) - m * y - ε * y ^ 2

theorem rescaledSnd_def (δ m ε α ξ x y : ℝ) :
    rescaledSnd δ m ε α ξ x y =
      δ * (x ^ 2 + ξ) * y / (1 + x ^ 2 + α * ξ) - m * y - ε * y ^ 2 := rfl

/-- Nondimensional vector field `(f(x, y), g(x, y))` with carrying capacity ratio `γ`,
conversion-to-growth ratio `δ`, predator mortality ratio `m`, intra-specific competition `ε`,
additional-food quality `α`, and additional-food quantity `ξ`. -/
noncomputable def rescaledField (γ δ m ε α ξ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (rescaledFst γ α ξ p.1 p.2, rescaledSnd δ m ε α ξ p.1 p.2)

theorem rescaledField_def (γ δ m ε α ξ : ℝ) (p : ℝ × ℝ) :
    rescaledField γ δ m ε α ξ p =
      (rescaledFst γ α ξ p.1 p.2, rescaledSnd δ m ε α ξ p.1 p.2) := rfl

@[simp, grind =]
theorem rescaledField_apply (γ δ m ε α ξ x y : ℝ) :
    rescaledField γ δ m ε α ξ (x, y) =
      (rescaledFst γ α ξ x y, rescaledSnd δ m ε α ξ x y) := rfl

@[simp]
theorem rescaledFst_zero_left (γ α ξ y : ℝ) : rescaledFst γ α ξ 0 y = 0 := by
  simp [rescaledFst]

@[simp]
theorem rescaledSnd_zero_right (δ m ε α ξ x : ℝ) : rescaledSnd δ m ε α ξ x 0 = 0 := by
  simp [rescaledSnd]

/-- Exact algebraic identity relating the unscaled vector field at `(a * x, (a * r / c) * y)` and
the nondimensional vector field at `(x, y)` under the parameter map
`γ = K / a`, `ξ = η * (A / a)^2`, `ε = d * a / c`, `m = m₁ / r`, `δ = δ₁ / r`. -/
theorem unscaledField_scaling_eq {r K c a δ₁ m₁ d α η A : ℝ}
    (hr : r ≠ 0) (hc : c ≠ 0) (ha : a ≠ 0) (hK : K ≠ 0) (x y : ℝ) :
    let γ := K / a
    let ξ := η * (A / a) ^ 2
    let ε := d * a / c
    let m := m₁ / r
    let δ := δ₁ / r
    unscaledField r K c a δ₁ m₁ d α η A (a * x, (a * r / c) * y) =
      (a * r * (rescaledField γ δ m ε α ξ (x, y)).1,
       (a * r ^ 2 / c) * (rescaledField γ δ m ε α ξ (x, y)).2) := by
  intro γ ξ ε m δ
  ext <;> dsimp [unscaledField, rescaledField, rescaledFst, rescaledSnd, γ, ξ, ε, m, δ]
  · have hden : a ^ 2 + (a * x) ^ 2 + α * η * A ^ 2 =
        a ^ 2 * (1 + x ^ 2 + α * (η * (A / a) ^ 2)) := by
      field_simp [ha]
    rw [hden]
    by_cases h0 : 1 + x ^ 2 + α * (η * (A / a) ^ 2) = 0
    · simp only [h0, mul_zero, div_zero, sub_zero]
      field_simp [ha, hK]
    · field_simp [ha, hK, hc, h0]
  · have hden : a ^ 2 + (a * x) ^ 2 + α * η * A ^ 2 =
        a ^ 2 * (1 + x ^ 2 + α * (η * (A / a) ^ 2)) := by
      field_simp [ha]
    rw [hden]
    by_cases h0 : 1 + x ^ 2 + α * (η * (A / a) ^ 2) = 0
    · simp only [h0, mul_zero, div_zero, zero_mul, zero_sub]
      field_simp [hc, hr]
    · field_simp [ha, hc, hr, h0]

/-- Equivalence of ODE solutions between the dimensional system and the nondimensional system
under `N(T) = a * x(r * T)`, `P(T) = (a * r / c) * y(r * T)`, `t = r * T` on any time set `S`
and transformed time set `(fun T ↦ r * T) '' S` (`r > 0`, `a ≠ 0`, `c ≠ 0`, `K ≠ 0`). -/
theorem rescaledSol_iff_unscaledSol {r K c a δ₁ m₁ d α η A : ℝ}
    (hr : 0 < r) (hc : c ≠ 0) (ha : a ≠ 0) (hK : K ≠ 0)
    {S : Set ℝ} {x y : ℝ → ℝ} :
    let γ := K / a
    let ξ := η * (A / a) ^ 2
    let ε := d * a / c
    let m := m₁ / r
    let δ := δ₁ / r
    let N : ℝ → ℝ := fun T ↦ a * x (r * T)
    let P : ℝ → ℝ := fun T ↦ (a * r / c) * y (r * T)
    (∀ t ∈ (fun T ↦ r * T) '' S,
      HasDerivWithinAt (fun s ↦ (x s, y s))
        (rescaledField γ δ m ε α ξ (x t, y t)) ((fun T ↦ r * T) '' S) t) ↔
    (∀ T ∈ S,
      HasDerivWithinAt (fun τ ↦ (N τ, P τ))
        (unscaledField r K c a δ₁ m₁ d α η A (N T, P T)) S T) := by
  intro γ ξ ε m δ N P
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ((Units.mk0 a ha • ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (Units.mk0 (a * r / c) (div_ne_zero (mul_ne_zero ha hr.ne') hc) •
        ContinuousLinearEquiv.refl ℝ ℝ))
  have hL_apply : ∀ p : ℝ × ℝ, L p = (a * p.1, (a * r / c) * p.2) := fun p ↦ rfl
  let τMap : ℝ → ℝ := fun T ↦ r * T
  constructor
  · intro hsol T hT
    have hcomp : HasDerivWithinAt (fun τ ↦ L (x (r * τ), y (r * τ)))
        (L (r • rescaledField γ δ m ε α ξ (x (r * T), y (r * T)))) S T := by
      have hdτ : HasDerivWithinAt τMap r S T := by
        simpa [τMap] using ((hasDerivAt_id T).const_mul r).hasDerivWithinAt (s := S)
      have hxy := (hsol (r * T) ⟨T, hT, rfl⟩).scomp T hdτ (mapsTo_image τMap S)
      exact L.hasFDerivAt.comp_hasDerivWithinAt T hxy
    refine hcomp.congr_deriv ?_
    have hsc := unscaledField_scaling_eq (r := r) (K := K) (c := c) (a := a)
      (δ₁ := δ₁) (m₁ := m₁) (d := d) (α := α) (η := η) (A := A) hr.ne' hc ha hK
      (x (r * T)) (y (r * T))
    dsimp [N, P]
    have hsc1 : unscaledField r K c a δ₁ m₁ d α η A (a * x (r * T), a * r / c * y (r * T)) =
        (a * r * (rescaledField γ δ m ε α ξ (x (r * T), y (r * T))).1,
         a * r ^ 2 / c * (rescaledField γ δ m ε α ξ (x (r * T), y (r * T))).2) := hsc
    calc
      L (r • rescaledField γ δ m ε α ξ (x (r * T), y (r * T)))
          = (a * (r * (rescaledField γ δ m ε α ξ (x (r * T), y (r * T))).1),
             (a * r / c) * (r * (rescaledField γ δ m ε α ξ (x (r * T), y (r * T))).2)) := rfl
      _ = (a * r * (rescaledField γ δ m ε α ξ (x (r * T), y (r * T))).1,
           a * r ^ 2 / c * (rescaledField γ δ m ε α ξ (x (r * T), y (r * T))).2) := by
          ext <;> simp <;> ring
      _ = unscaledField r K c a δ₁ m₁ d α η A (a * x (r * T), a * r / c * y (r * T)) := hsc1.symm
  · intro hsol t ht
    obtain ⟨T, hT, rfl⟩ := ht
    have hinv_maps : MapsTo (fun s ↦ r⁻¹ * s) (τMap '' S) S := by
      rintro s ⟨T', hT', rfl⟩
      dsimp only [τMap]
      simpa [hr.ne'] using hT'
    have hdinv : HasDerivWithinAt (fun s ↦ r⁻¹ * s) r⁻¹ (τMap '' S) (r * T) := by
      simpa using ((hasDerivAt_id (r * T)).const_mul r⁻¹).hasDerivWithinAt (s := τMap '' S)
    have hNP0 : HasDerivWithinAt (fun τ ↦ (N τ, P τ))
        (unscaledField r K c a δ₁ m₁ d α η A (N T, P T)) S (r⁻¹ * (r * T)) := by
      simpa [hr.ne'] using hsol T hT
    have hLsol : HasDerivWithinAt (fun s ↦ L.symm (N (r⁻¹ * s), P (r⁻¹ * s)))
        (L.symm (r⁻¹ • unscaledField r K c a δ₁ m₁ d α η A (N T, P T)))
        (τMap '' S) (r * T) :=
      L.symm.hasFDerivAt.comp_hasDerivWithinAt (r * T) (hNP0.scomp (r * T) hdinv hinv_maps)
    have hfun : (fun s ↦ L.symm (N (r⁻¹ * s), P (r⁻¹ * s))) = fun s ↦ (x s, y s) := by
      ext s <;> dsimp [L, N, P] <;> simp [hr.ne', ha] ; field_simp [hr.ne', ha, hc]
    rw [hfun] at hLsol
    refine hLsol.congr_deriv ?_
    have hsc := unscaledField_scaling_eq (r := r) (K := K) (c := c) (a := a)
      (δ₁ := δ₁) (m₁ := m₁) (d := d) (α := α) (η := η) (A := A) hr.ne' hc ha hK
      (x (r * T)) (y (r * T))
    dsimp [N, P]
    have hsc1 : unscaledField r K c a δ₁ m₁ d α η A (a * x (r * T), a * r / c * y (r * T)) =
        (a * r * (rescaledField γ δ m ε α ξ (x (r * T), y (r * T))).1,
         a * r ^ 2 / c * (rescaledField γ δ m ε α ξ (x (r * T), y (r * T))).2) := hsc
    apply L.injective
    rw [L.apply_symm_apply, hL_apply]
    change r⁻¹ • unscaledField r K c a δ₁ m₁ d α η A (a * x (r * T), a * r / c * y (r * T)) = _
    rw [hsc1]
    ext <;> simp <;> field_simp [hr.ne', ha, hc]

end VectorFields

/-! ### 2. Regularity and Local Lipschitzness of the Nondimensional System -/

section Regularity

private lemma denom_pos {α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (x : ℝ) :
    0 < 1 + x ^ 2 + α * ξ := by
  nlinarith [sq_nonneg x, mul_nonneg hα hξ]

private lemma rescaledField_congr_smooth {γ δ m ε α ξ : ℝ} :
    rescaledField γ δ m ε α ξ = fun p : ℝ × ℝ ↦
      (p.1 * (1 - p.1 / γ) - p.1 ^ 2 * p.2 / (1 + p.1 ^ 2 + α * ξ),
       δ * (p.1 ^ 2 + ξ) * p.2 / (1 + p.1 ^ 2 + α * ξ) - (m * p.2 + ε * p.2 ^ 2)) := by
  ext p <;> simp [rescaledField, rescaledFst, rescaledSnd]
  ring

/-- For `0 ≤ α` and `0 ≤ ξ`, `rescaledField γ δ m ε α ξ` is `C^∞` on `ℝ × ℝ`. -/
theorem smooth_rescaledField {γ δ m ε α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ) :
    ContDiff ℝ (⊤ : ℕ∞) (rescaledField γ δ m ε α ξ) := by
  have hden_ne : ∀ p : ℝ × ℝ, 1 + p.1 ^ 2 + α * ξ ≠ 0 :=
    fun p ↦ (denom_pos hα hξ p.1).ne'
  rw [rescaledField_congr_smooth]
  refine ContDiff.prodMk ?_ ?_
  · exact (contDiff_fst.mul (contDiff_const.sub (contDiff_fst.div_const γ))).sub
      (((contDiff_fst.pow 2).mul contDiff_snd).div
        ((contDiff_const.add (contDiff_fst.pow 2)).add contDiff_const) hden_ne)
  · exact (((contDiff_const.mul ((contDiff_fst.pow 2).add contDiff_const)).mul
      contDiff_snd).div ((contDiff_const.add (contDiff_fst.pow 2)).add contDiff_const)
        hden_ne).sub ((contDiff_const.mul contDiff_snd).add
          (contDiff_const.mul (contDiff_snd.pow 2)))

/-- For `0 ≤ α` and `0 ≤ ξ`, `rescaledField γ δ m ε α ξ` is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_rescaledField {γ δ m ε α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ) :
    LocallyLipschitzOn univ (rescaledField γ δ m ε α ξ) := by
  have hc1 : ContDiff ℝ 1 (rescaledField γ δ m ε α ξ) :=
    (smooth_rescaledField hα hξ).of_le (WithTop.coe_le_coe.mpr le_top)
  intro p _
  obtain ⟨K, U, hU, hK⟩ := hc1.contDiffAt.exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

end Regularity

/-! ### 3. Coordinate Axis Invariance and Positivity Persistence (Section 3.1) -/

section Positivity

private lemma continuous_rescaledSnd_coeff {δ m ε α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    {x y : ℝ → ℝ} {I : Set ℝ} (hx : ContinuousOn x I) (hy : ContinuousOn y I) :
    ContinuousOn (fun t ↦ δ * (x t ^ 2 + ξ) / (1 + x t ^ 2 + α * ξ) - m - ε * y t) I :=
  ((continuousOn_const.mul ((hx.pow 2).add continuousOn_const)).div
    ((continuousOn_const.add (hx.pow 2)).add continuousOn_const)
    (fun t _ ↦ (denom_pos hα hξ (x t)).ne')).sub continuousOn_const |>.sub
    (continuousOn_const.mul hy)

private lemma rescaledFst_eq_mul_rate {γ α ξ x y : ℝ} :
    rescaledFst γ α ξ x y = x * (1 - x / γ - x * y / (1 + x ^ 2 + α * ξ)) := by
  simp [rescaledFst]; ring

private lemma rescaledSnd_eq_mul_rate {δ m ε α ξ x y : ℝ} :
    rescaledSnd δ m ε α ξ x y = y * (δ * (x ^ 2 + ξ) / (1 + x ^ 2 + α * ξ) - m - ε * y) := by
  simp [rescaledSnd]; ring

/-- Exponential representation of the first component `x(t)` along any solution on an interval
`J` (`OrdConnected`) for `0 ≤ α, 0 ≤ ξ`: `x t = exp(∫ₛᵗ ...) * x s`. -/
theorem eq_fst_mul_exp_of_ordConnected {γ δ m ε α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    {J : Set ℝ} (hJ : J.OrdConnected) {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ J, HasDerivWithinAt z (rescaledField γ δ m ε α ξ (z t)) J t)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    (z t).1 = Real.exp (∫ u in s..t,
      (1 - (z u).1 / γ - (z u).1 * (z u).2 / (1 + (z u).1 ^ 2 + α * ξ))) * (z s).1 := by
  have hcont : ContinuousOn z J := fun u hu ↦ (hz u hu).continuousWithinAt
  have hx_cont : ContinuousOn (fun u ↦ (z u).1) J := continuous_fst.comp_continuousOn hcont
  have hy_cont : ContinuousOn (fun u ↦ (z u).2) J := continuous_snd.comp_continuousOn hcont
  have hg_cont : ContinuousOn (fun u ↦
      1 - (z u).1 / γ - (z u).1 * (z u).2 / (1 + (z u).1 ^ 2 + α * ξ)) J :=
    (continuousOn_const.sub (hx_cont.div_const γ)).sub
      ((hx_cont.mul hy_cont).div ((continuousOn_const.add (hx_cont.pow 2)).add continuousOn_const)
        fun u _ ↦ (denom_pos hα hξ (z u).1).ne')
  have hx_d : ∀ u ∈ J, HasDerivWithinAt (fun r ↦ (z r).1)
      ((1 - (z u).1 / γ - (z u).1 * (z u).2 / (1 + (z u).1 ^ 2 + α * ξ)) • (z u).1) J u :=
    fun u hu ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
      (hz u hu)).congr_deriv (by
      change rescaledFst γ α ξ (z u).1 (z u).2 = _
      rw [rescaledFst_eq_mul_rate, smul_eq_mul, mul_comm])
  simpa only [smul_eq_mul] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJ hg_cont hx_d hs ht

/-- Exponential representation of the second component `y(t)` along any solution on an interval
`J` (`OrdConnected`) for `0 ≤ α, 0 ≤ ξ`: `y t = exp(∫ₛᵗ ...) * y s`. -/
theorem eq_snd_mul_exp_of_ordConnected {γ δ m ε α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    {J : Set ℝ} (hJ : J.OrdConnected) {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ J, HasDerivWithinAt z (rescaledField γ δ m ε α ξ (z t)) J t)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    (z t).2 = Real.exp (∫ u in s..t,
      (δ * ((z u).1 ^ 2 + ξ) / (1 + (z u).1 ^ 2 + α * ξ) - m - ε * (z u).2)) * (z s).2 := by
  have hcont : ContinuousOn z J := fun u hu ↦ (hz u hu).continuousWithinAt
  have hx_cont : ContinuousOn (fun u ↦ (z u).1) J := continuous_fst.comp_continuousOn hcont
  have hy_cont : ContinuousOn (fun u ↦ (z u).2) J := continuous_snd.comp_continuousOn hcont
  have hg_cont : ContinuousOn (fun u ↦
      δ * ((z u).1 ^ 2 + ξ) / (1 + (z u).1 ^ 2 + α * ξ) - m - ε * (z u).2) J :=
    continuous_rescaledSnd_coeff hα hξ hx_cont hy_cont
  have hy_d : ∀ u ∈ J, HasDerivWithinAt (fun r ↦ (z r).2)
      ((δ * ((z u).1 ^ 2 + ξ) / (1 + (z u).1 ^ 2 + α * ξ) - m - ε * (z u).2) • (z u).2) J u :=
    fun u hu ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
      (hz u hu)).congr_deriv (by
      change rescaledSnd δ m ε α ξ (z u).1 (z u).2 = _
      rw [rescaledSnd_eq_mul_rate, smul_eq_mul, mul_comm])
  simpa only [smul_eq_mul] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJ hg_cont hy_d hs ht

/-- Coordinate axis invariance for `x = 0`: if `(z t₀).1 = 0`, then `(z t).1 = 0` everywhere on
the interval `J`. -/
theorem eq_zero_fst_of_zero {γ δ m ε α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    {J : Set ℝ} (hJ : J.OrdConnected) {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ J, HasDerivWithinAt z (rescaledField γ δ m ε α ξ (z t)) J t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hx₀ : (z t₀).1 = 0) :
    ∀ t ∈ J, (z t).1 = 0 := fun t ht ↦ by
  rw [eq_fst_mul_exp_of_ordConnected hα hξ hJ hz ht₀ ht, hx₀, mul_zero]

/-- Coordinate axis invariance for `y = 0`: if `(z t₀).2 = 0`, then `(z t).2 = 0` everywhere on
the interval `J`. -/
theorem eq_zero_snd_of_zero {γ δ m ε α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    {J : Set ℝ} (hJ : J.OrdConnected) {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ J, HasDerivWithinAt z (rescaledField γ δ m ε α ξ (z t)) J t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hy₀ : (z t₀).2 = 0) :
    ∀ t ∈ J, (z t).2 = 0 := fun t ht ↦ by
  rw [eq_snd_mul_exp_of_ordConnected hα hξ hJ hz ht₀ ht, hy₀, mul_zero]

/-- Strict positivity persistence of `x(t)` when `0 < (z t₀).1`. -/
theorem pos_fst_of_pos {γ δ m ε α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    {J : Set ℝ} (hJ : J.OrdConnected) {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ J, HasDerivWithinAt z (rescaledField γ δ m ε α ξ (z t)) J t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hx₀ : 0 < (z t₀).1) :
    ∀ t ∈ J, 0 < (z t).1 := fun t ht ↦ by
  rw [eq_fst_mul_exp_of_ordConnected hα hξ hJ hz ht₀ ht]
  exact mul_pos (Real.exp_pos _) hx₀

/-- Strict positivity persistence of `y(t)` when `0 < (z t₀).2`. -/
theorem pos_snd_of_pos {γ δ m ε α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    {J : Set ℝ} (hJ : J.OrdConnected) {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ J, HasDerivWithinAt z (rescaledField γ δ m ε α ξ (z t)) J t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hy₀ : 0 < (z t₀).2) :
    ∀ t ∈ J, 0 < (z t).2 := fun t ht ↦ by
  rw [eq_snd_mul_exp_of_ordConnected hα hξ hJ hz ht₀ ht]
  exact mul_pos (Real.exp_pos _) hy₀

/-- Nonnegativity persistence of `(x(t), y(t))` in `nonnegQuad`. -/
theorem mem_nonnegQuad_of_ordConnected {γ δ m ε α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    {J : Set ℝ} (hJ : J.OrdConnected) {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ J, HasDerivWithinAt z (rescaledField γ δ m ε α ξ (z t)) J t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hz₀ : z t₀ ∈ nonnegQuad) :
    ∀ t ∈ J, z t ∈ nonnegQuad := fun t ht ↦
  ⟨by rw [eq_fst_mul_exp_of_ordConnected hα hξ hJ hz ht₀ ht]
      exact mul_nonneg (Real.exp_pos _).le hz₀.1,
   by rw [eq_snd_mul_exp_of_ordConnected hα hξ hJ hz ht₀ ht]
      exact mul_nonneg (Real.exp_pos _).le hz₀.2⟩

/-- Any local forward ODE solution of `rescaledField` starting in `posQuad` remains in `posQuad`
for all `t ∈ [0, T]`. -/
theorem mem_posQuad_of_isLocalForwardODESol {γ δ m ε α ξ T : ℝ} {z₀ : ℝ × ℝ}
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hz₀ : z₀ ∈ posQuad) {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsLocalForwardODESol (rescaledField γ δ m ε α ξ) univ z₀ T z) :
    ∀ t ∈ Icc 0 T, z t ∈ posQuad := fun t ht ↦
  ⟨pos_fst_of_pos hα hξ ordConnected_Icc (fun _ hs ↦ hz.hasDerivWithinAt hs)
      ⟨le_rfl, hz.nonneg⟩ (hz.apply_zero ▸ hz₀.1) t ht,
   pos_snd_of_pos hα hξ ordConnected_Icc (fun _ hs ↦ hz.hasDerivWithinAt hs)
      ⟨le_rfl, hz.nonneg⟩ (hz.apply_zero ▸ hz₀.2) t ht⟩

/-- The positive first quadrant `posQuad` is positively invariant for `rescaledField` when
`0 ≤ α` and `0 ≤ ξ`. -/
theorem isPositivelyInvariant_posQuad {γ δ m ε α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ) :
    ODE.IsPositivelyInvariant (rescaledField γ δ m ε α ξ) posQuad := fun _ hz hz₀ t ht ↦
  ⟨pos_fst_of_pos hα hξ ordConnected_Ici (fun _ hs ↦ hz.hasDerivWithinAt hs)
      le_rfl hz₀.1 t ht,
   pos_snd_of_pos hα hξ ordConnected_Ici (fun _ hs ↦ hz.hasDerivWithinAt hs)
      le_rfl hz₀.2 t ht⟩

/-- The closed first quadrant `nonnegQuad` is positively invariant for `rescaledField` when
`0 ≤ α` and `0 ≤ ξ`. -/
theorem isPositivelyInvariant_nonnegQuad {γ δ m ε α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ) :
    ODE.IsPositivelyInvariant (rescaledField γ δ m ε α ξ) nonnegQuad := fun _ hz hz₀ t ht ↦
  mem_nonnegQuad_of_ordConnected hα hξ ordConnected_Ici
    (fun _ hs ↦ hz.hasDerivWithinAt hs) le_rfl hz₀ t ht

end Positivity

/-! ### 4. Boundedness and Global Existence in the Positive Quadrant (Theorem `\ref{3iscdbound}`) -/

section Boundedness

/-- Lyapunov sum `W(x, y) = x + y / δ` used in the boundedness proof of
Theorem `\ref{3iscdbound}`. -/
noncomputable def lyapunovSum (δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 + p.2 / δ

theorem lyapunovSum_def (δ : ℝ) (p : ℝ × ℝ) : lyapunovSum δ p = p.1 + p.2 / δ := rfl

@[simp, grind =]
theorem lyapunovSum_apply (δ x y : ℝ) : lyapunovSum δ (x, y) = x + y / δ := rfl

/-- Sharp dissipative upper bound `M(K)` for `dW/dt + K W` on `nonnegQuad`:
`(γ * (1 + K)^2) / 4 + (ξ * δ + K - m)^2 / (4 * δ * ε)`. -/
noncomputable def lyapunovBound (γ δ m ε ξ K : ℝ) : ℝ :=
  γ * (1 + K) ^ 2 / 4 + (ξ * δ + K - m) ^ 2 / (4 * δ * ε)

theorem lyapunovBound_def (γ δ m ε ξ K : ℝ) :
    lyapunovBound γ δ m ε ξ K = γ * (1 + K) ^ 2 / 4 + (ξ * δ + K - m) ^ 2 / (4 * δ * ε) := rfl

/-- Pointwise quadratic dissipation inequality along `rescaledField`:
for `0 ≤ y`, `0 < γ, δ, ε` and `0 ≤ α, ξ`,
`f(x, y) + g(x, y)/δ + K(x + y/δ) ≤ lyapunovBound γ δ m ε ξ K`. -/
theorem lyapunovSum_dissipation_le {γ δ m ε α ξ K : ℝ} (x : ℝ) {y : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hy : 0 ≤ y) :
    rescaledFst γ α ξ x y + rescaledSnd δ m ε α ξ x y / δ + K * (x + y / δ) ≤
      lyapunovBound γ δ m ε ξ K := by
  have hden1 : 1 ≤ 1 + x ^ 2 + α * ξ := by nlinarith [sq_nonneg x, mul_nonneg hα hξ]
  have hden0 : 0 < 1 + x ^ 2 + α * ξ := by linarith
  have hid : rescaledFst γ α ξ x y + rescaledSnd δ m ε α ξ x y / δ + K * (x + y / δ) =
      (1 + K) * x - x ^ 2 / γ +
        (ξ * y / (1 + x ^ 2 + α * ξ) + (K - m) / δ * y - ε / δ * y ^ 2) := by
    simp only [rescaledFst, rescaledSnd]
    field_simp [hδ.ne', hden0.ne']
    ring
  rw [hid, lyapunovBound]
  have hx_quad : (1 + K) * x - x ^ 2 / γ ≤ γ * (1 + K) ^ 2 / 4 := by
    have hsq : 0 ≤ (x - γ * (1 + K) / 2) ^ 2 := sq_nonneg _
    have hexp : γ * (1 + K) ^ 2 / 4 - ((1 + K) * x - x ^ 2 / γ) =
        (x - γ * (1 + K) / 2) ^ 2 / γ := by
      field_simp [hγ.ne']
      ring
    linarith [div_nonneg hsq hγ.le]
  have hfrac : ξ * y / (1 + x ^ 2 + α * ξ) ≤ ξ * y := by
    rw [div_le_iff₀ hden0]
    exact le_mul_of_one_le_right (mul_nonneg hξ hy) hden1
  have hy_quad : ξ * y + (K - m) / δ * y - ε / δ * y ^ 2 ≤
      (ξ * δ + K - m) ^ 2 / (4 * δ * ε) := by
    have hsq : 0 ≤ (y - (ξ * δ + K - m) / (2 * ε)) ^ 2 := sq_nonneg _
    have hexp : (ξ * δ + K - m) ^ 2 / (4 * δ * ε) -
        (ξ * y + (K - m) / δ * y - ε / δ * y ^ 2) =
        (ε / δ) * (y - (ξ * δ + K - m) / (2 * ε)) ^ 2 := by
      field_simp [hδ.ne', hε.ne']
      ring
    linarith [mul_nonneg (div_pos hε hδ).le hsq]
  linarith

/-- Explicit Gronwall exponential bound on any interval `[0, T]` for `W(t) = x(t) + y(t) / δ`
along a local forward solution starting in `nonnegQuad`:
`W(t) ≤ (M / K) * (1 - e^{-K t}) + W(0) * e^{-K t}` for all `t ∈ [0, T]`. -/
theorem lyapunovSum_le_exp_bound {γ δ m ε α ξ K T : ℝ} {z₀ : ℝ × ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hK : 0 < K)
    (hz₀ : z₀ ∈ nonnegQuad) {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsLocalForwardODESol (rescaledField γ δ m ε α ξ) univ z₀ T z)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let M := lyapunovBound γ δ m ε ξ K
    lyapunovSum δ (z t) ≤
      (M / K) * (1 - Real.exp (-K * t)) + lyapunovSum δ z₀ * Real.exp (-K * t) := by
  intro M
  let W : ℝ → ℝ := fun s ↦ lyapunovSum δ (z s)
  let V : ℝ → ℝ := fun s ↦ W s - M / K
  have hnonneg : ∀ s ∈ Icc 0 T, z s ∈ nonnegQuad :=
    mem_nonnegQuad_of_ordConnected hα hξ ordConnected_Icc
      (fun s hs ↦ hz.hasDerivWithinAt hs) ⟨le_rfl, hz.nonneg⟩ (hz.apply_zero ▸ hz₀)
  have hW_cont : ContinuousOn W (Icc 0 T) :=
    (continuous_fst.comp_continuousOn hz.continuousOn).add
      ((continuous_snd.comp_continuousOn hz.continuousOn).div_const δ)
  have hV_cont : ContinuousOn V (Icc 0 t) :=
    (hW_cont.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const
  have hV_d : ∀ s ∈ Ioo 0 t,
      HasDerivAt V (rescaledFst γ α ξ (z s).1 (z s).2 +
        rescaledSnd δ m ε α ξ (z s).1 (z s).2 / δ) s := fun s hs ↦ by
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hzs := hz.hasDerivAt hsT
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hzs
    have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hzs).div_const δ
    exact (h1.fun_add h2).sub_const (M / K)
  have hineq : ∀ s ∈ Ioo 0 t,
      rescaledFst γ α ξ (z s).1 (z s).2 + rescaledSnd δ m ε α ξ (z s).1 (z s).2 / δ ≤
        (-K) * V s := fun s hs ↦ by
    have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hdiss := lyapunovSum_dissipation_le (m := m) (K := K) (z s).1 hγ hδ hε hα hξ
      (hnonneg s hsIcc).2
    have hKV : (-K) * V s = M - K * W s := by
      dsimp [V, W, M]
      field_simp [hK.ne']
      ring
    change _ ≤ (-K) * V s
    rw [hKV]
    dsimp [W, lyapunovSum] at hdiss ⊢
    linarith
  have hcmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 hV_cont
    continuousOn_const intervalIntegrable_const hV_d hineq
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show V 0 = lyapunovSum δ z₀ - M / K by simp [V, W, hz.apply_zero],
    show V t = lyapunovSum δ (z t) - M / K by rfl,
    show t * -K = -K * t by ring] at hcmp
  linarith

/-- Concrete compact trap rectangle `[0, B] × [0, δ * B]` containing all trajectories starting in
`nonnegQuad` when `0 < γ, δ, ε, K` and `0 ≤ α, ξ`. -/
theorem localForwardODESol_mem_trap {γ δ m ε α ξ K T : ℝ} {z₀ : ℝ × ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hK : 0 < K)
    (hz₀ : z₀ ∈ nonnegQuad) {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsLocalForwardODESol (rescaledField γ δ m ε α ξ) univ z₀ T z)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let B := max (lyapunovBound γ δ m ε ξ K / K) (lyapunovSum δ z₀)
    z t ∈ Icc 0 B ×ˢ Icc 0 (δ * B) := by
  intro B
  have hnonneg : z t ∈ nonnegQuad :=
    mem_nonnegQuad_of_ordConnected hα hξ ordConnected_Icc
      (fun s hs ↦ hz.hasDerivWithinAt hs) ⟨le_rfl, hz.nonneg⟩ (hz.apply_zero ▸ hz₀) t ht
  have hW := lyapunovSum_le_exp_bound hγ hδ hε hα hξ hK hz₀ hz ht
  have hexp_pos : 0 < Real.exp (-K * t) := Real.exp_pos _
  have hexp_le : Real.exp (-K * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK.le) ht.1)
  have hconv : (lyapunovBound γ δ m ε ξ K / K) * (1 - Real.exp (-K * t)) +
      lyapunovSum δ z₀ * Real.exp (-K * t) ≤ B := by
    have h1 : lyapunovBound γ δ m ε ξ K / K ≤ B := le_max_left _ _
    have h2 : lyapunovSum δ z₀ ≤ B := le_max_right _ _
    nlinarith [sub_nonneg.mpr hexp_le]
  have hWB : (z t).1 + (z t).2 / δ ≤ B := hW.trans hconv
  refine ⟨⟨hnonneg.1, by linarith [div_nonneg hnonneg.2 hδ.le]⟩, ⟨hnonneg.2, ?_⟩⟩
  rw [mul_comm]
  rw [← div_le_iff₀ hδ]
  linarith [hnonneg.1]

/-- **Theorem `\ref{3iscdbound}` (Global existence, uniqueness, positivity, and boundedness)**:
for positive parameters `γ, δ, ε > 0` and nonnegative additional food parameters `α, ξ ≥ 0`, every
initial state `(x₀, y₀)` in `posQuad` (`x₀ > 0, y₀ > 0`) admits a unique global forward solution on
`[0, ∞)` remaining in `posQuad` and uniformly bounded in `[0, B] × [0, δ * B]`. -/
theorem existsUnique_globalForwardODESol_posQuad {γ δ m ε α ξ : ℝ} {z₀ : ℝ × ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hz₀ : z₀ ∈ posQuad) :
    let B := max (lyapunovBound γ δ m ε ξ 1) (lyapunovSum δ z₀)
    ∃ z : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (rescaledField γ δ m ε α ξ) posQuad z₀ z ∧
      (∀ t ∈ Ici 0, z t ∈ Icc 0 B ×ˢ Icc 0 (δ * B)) ∧
      (∀ t ∈ Ici 0,
        lyapunovSum δ (z t) ≤
          lyapunovBound γ δ m ε ξ 1 * (1 - Real.exp (-t)) + lyapunovSum δ z₀ * Real.exp (-t)) ∧
      ∀ w : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (rescaledField γ δ m ε α ξ) univ z₀ w → EqOn w z (Ici 0) := by
  intro B
  let C : Set (ℝ × ℝ) := Icc 0 B ×ˢ Icc 0 (δ * B)
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hz₀_nn : z₀ ∈ nonnegQuad := ⟨hz₀.1.le, hz₀.2.le⟩
  have htrap : ∀ T ≥ 0, ∀ z : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (rescaledField γ δ m ε α ξ) univ z₀ T z →
      ∀ t ∈ Icc 0 T, z t ∈ C := fun T _ z hz t ht ↦ by
    have h := localForwardODESol_mem_trap hγ hδ hε hα hξ one_pos hz₀_nn hz ht
    simpa only [div_one] using h
  have hz₀_C : z₀ ∈ C := htrap 0 le_rfl (fun _ ↦ z₀)
    (ODE.IsLocalForwardODESol.of_zero rfl (mem_univ z₀)) 0 ⟨le_rfl, le_rfl⟩
  obtain ⟨z, hz_univ, hz_C, hz_uniq⟩ :=
    ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
      (locallyLipschitzOn_rescaledField hα hξ) hC (subset_univ C) hz₀_C htrap
  have hz_pos : ODE.IsGlobalForwardODESol (rescaledField γ δ m ε α ξ) posQuad z₀ z :=
    ⟨hz_univ.apply_zero, fun t ht ↦ by
      have hinv := isPositivelyInvariant_posQuad (γ := γ) (δ := δ) (m := m) (ε := ε) hα hξ z
        (hz_univ.apply_zero.symm ▸ hz_univ) (hz_univ.apply_zero ▸ hz₀) t ht
      exact hinv,
      fun t ht ↦ hz_univ.hasDerivWithinAt ht⟩
  have hbd : ∀ t ∈ Ici 0,
      lyapunovSum δ (z t) ≤
        lyapunovBound γ δ m ε ξ 1 * (1 - Real.exp (-t)) + lyapunovSum δ z₀ * Real.exp (-t) :=
    fun t ht ↦ by
      have h := lyapunovSum_le_exp_bound hγ hδ hε hα hξ one_pos hz₀_nn
        (hz_univ.restrict_Icc ht) ⟨ht, le_rfl⟩
      simpa only [div_one, neg_mul, one_mul] using h
  exact ⟨z, hz_pos, hz_C, hbd, hz_uniq⟩

/-- Asymptotic ultimate bound as `t → ∞`: for any `η > 0`, eventually `W(t) ≤ M/K + η`, and if
`W(0) ≤ M/K` then `W(t) ≤ M/K` for all `t ≥ 0`. -/
theorem eventually_lyapunovSum_le {γ δ m ε α ξ K : ℝ} {z₀ : ℝ × ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hK : 0 < K)
    (hz₀ : z₀ ∈ nonnegQuad) {z : ℝ → ℝ × ℝ}
    (hz : ODE.IsGlobalForwardODESol (rescaledField γ δ m ε α ξ) univ z₀ z) :
    let M := lyapunovBound γ δ m ε ξ K
    (∀ η > 0, ∀ᶠ t in atTop, lyapunovSum δ (z t) ≤ M / K + η) ∧
    (lyapunovSum δ z₀ ≤ M / K → ∀ t ≥ 0, lyapunovSum δ (z t) ≤ M / K) := by
  intro M
  constructor
  · intro η hη
    have hexp_lim : Tendsto (fun t : ℝ ↦ (lyapunovSum δ z₀ - M / K) * Real.exp (-K * t))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(K * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hK)
      simpa only [mul_zero, neg_mul] using tendsto_const_nhds.mul hexp
    filter_upwards [eventually_ge_atTop (0 : ℝ), hexp_lim.eventually (gt_mem_nhds hη)] with
      t ht hlt
    have hbd := lyapunovSum_le_exp_bound hγ hδ hε hα hξ hK hz₀ (hz.restrict_Icc ht) ⟨ht, le_rfl⟩
    dsimp [M] at hbd hlt ⊢
    linarith
  · intro hinit t ht
    have hbd := lyapunovSum_le_exp_bound hγ hδ hε hα hξ hK hz₀ (hz.restrict_Icc ht) ⟨ht, le_rfl⟩
    have hexp_pos : 0 < Real.exp (-K * t) := Real.exp_pos _
    dsimp [M] at hbd hinit ⊢
    nlinarith

end Boundedness

end Papers.arxiv_2504_18035

end
