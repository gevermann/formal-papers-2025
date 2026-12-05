module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12631.GeodesicExp

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Third-Order Approximation of the Exponential Map

This module formalizes the uniform bound on the second fundamental form (Lemma 1), the Lipschitz
bound along geodesics for the second fundamental form evaluated on the velocity field (Lemma 4),
and the third-order Taylor approximation of the Riemannian exponential map `geoExp` (Theorem 1) on
a regular zero locus `zeroLocus h`.

## Main declarations

* `approxConstC2`, `approxConstC3`, `repairedApproxConstC3`,
  `repairedApproxConstC3_le_three_mul_approxConstC3`,
  `repairedApproxConstC3_div_six_le_approxConstC3`: approximation constants `C₂`, `C₃`, and the
  repaired Lipschitz constant `C₃'` satisfying `C₃' / 6 ≤ C₃`.
* `HasNormalCoercivity.mem_fullRankLocus`, `norm_secondFundamentalForm_le_of_normalCoercivity`,
  `norm_secondFundamentalForm_le_of_one`: Lemma 1 uniform bound `‖Π_x(u, v)‖ ≤ C₂ ‖u‖ ‖v‖`.
* `differentiable_secondFundamentalForm_along_geodesic`,
  `norm_tangentProj_deriv_secondFundamentalForm_along_geodesic_le`,
  `norm_normalProj_deriv_secondFundamentalForm_along_geodesic_le`,
  `norm_deriv_secondFundamentalForm_along_geodesic_le`,
  `norm_deriv_secondFundamentalForm_along_geoCurve_le`: Lemma 4 bound
  `‖(d/dt) Π_{γ(t)}(γ'(t), γ'(t))‖ ≤ C₃' ‖γ'(0)‖³` along geodesics, together with codimension-one
  variants.
* `norm_geoExp_sub_taylor_le_repaired_of_normalCoercivity`,
  `norm_geoExp_sub_taylor_le_of_normalCoercivity`,
  `norm_geoExp_sub_taylor_le_repaired_of_one`,
  `norm_geoExp_sub_taylor_le_of_one`: Theorem 1 third-order exponential approximation
  `‖exp_x(v) - x - v - (1/2) Π_x(v, v)‖ ≤ (C₃' / 6) ‖v‖³ ≤ C₃ ‖v‖³`.

## Source correspondence

* Section 4 (Lemma 1, Theorem 1) and Appendices A--B (proof of Lemma 1, Lemma 4, proof of
  Theorem 1) of Wang and Solo (arXiv:2504.12631v1).

## Formalization Notes

* For codimension `m ≥ 2`, Lemma 1 and Theorem 1 are formalized under `HasNormalCoercivity h L₁`
  (automatically implied by `HasGradLowerBound h L₁` when `m = 1` via
  `HasGradLowerBound.hasNormalCoercivity_of_one`).
* Differentiating `Π_{γ(t)}(γ'(t), γ'(t))` along a geodesic produces `- 3 D²h^l(γ'(t), Π)` in the
  normal pairing rather than `- D²h^l(γ'(t), Π)`, giving the repaired constant
  `repairedApproxConstC3`; since `repairedApproxConstC3 / 6 ≤ approxConstC3`, Theorem 1 remains
  valid with `approxConstC3`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2504_12631

/-! ### 1. Approximation constants -/

section Constants

/-- Second-order constant `C₂ := √m * (L₂ / L₁)` bounding the second fundamental form. -/
def approxConstC2 (m : ℕ) (L₁ L₂ : ℝ) : ℝ :=
  Real.sqrt m * (L₂ / L₁)

/-- Definitional unfolding of `approxConstC2`. -/
theorem approxConstC2_def (m : ℕ) (L₁ L₂ : ℝ) :
    approxConstC2 m L₁ L₂ = Real.sqrt m * (L₂ / L₁) := by
  rfl

/-- Nonnegativity of `approxConstC2` when `0 ≤ L₁` and `0 ≤ L₂`. -/
theorem approxConstC2_nonneg (m : ℕ) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    0 ≤ approxConstC2 m L₁ L₂ := by
  rw [approxConstC2_def]
  positivity

/-- In codimension `m = 1`, `approxConstC2 1 L₁ L₂` simplifies to `L₂ / L₁`. -/
theorem approxConstC2_one (L₁ L₂ : ℝ) :
    approxConstC2 1 L₁ L₂ = L₂ / L₁ := by
  simp [approxConstC2_def]

/-- Paper's third-order constant `C₃ := √(C₂⁴ + m * ((L₃ + C₂ * L₂) / L₁)²)`. -/
def approxConstC3 (m : ℕ) (L₁ L₂ L₃ : ℝ) : ℝ :=
  Real.sqrt
    (approxConstC2 m L₁ L₂ ^ 4 + m * ((L₃ + approxConstC2 m L₁ L₂ * L₂) / L₁) ^ 2)

/-- Definitional unfolding of `approxConstC3`. -/
theorem approxConstC3_def (m : ℕ) (L₁ L₂ L₃ : ℝ) :
    approxConstC3 m L₁ L₂ L₃ =
      Real.sqrt
        (approxConstC2 m L₁ L₂ ^ 4 + m * ((L₃ + approxConstC2 m L₁ L₂ * L₂) / L₁) ^ 2) := by
  rfl

/-- `approxConstC3` is always nonnegative. -/
theorem approxConstC3_nonneg (m : ℕ) (L₁ L₂ L₃ : ℝ) :
    0 ≤ approxConstC3 m L₁ L₂ L₃ :=
  Real.sqrt_nonneg _

/-- Repaired geodesic derivative constant
`C₃' := √(C₂⁴ + m * ((L₃ + 3 * C₂ * L₂) / L₁)²)`, accounting for the factor of `3` in the
normal derivative identity along a geodesic. -/
def repairedApproxConstC3 (m : ℕ) (L₁ L₂ L₃ : ℝ) : ℝ :=
  Real.sqrt
    (approxConstC2 m L₁ L₂ ^ 4 + m * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) / L₁) ^ 2)

/-- Definitional unfolding of `repairedApproxConstC3`. -/
theorem repairedApproxConstC3_def (m : ℕ) (L₁ L₂ L₃ : ℝ) :
    repairedApproxConstC3 m L₁ L₂ L₃ =
      Real.sqrt
        (approxConstC2 m L₁ L₂ ^ 4 + m * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) / L₁) ^ 2) := by
  rfl

/-- `repairedApproxConstC3` is always nonnegative. -/
theorem repairedApproxConstC3_nonneg (m : ℕ) (L₁ L₂ L₃ : ℝ) :
    0 ≤ repairedApproxConstC3 m L₁ L₂ L₃ :=
  Real.sqrt_nonneg _

/-- Comparison `C₃' ≤ 3 * C₃` for nonnegative regularity constants. -/
theorem repairedApproxConstC3_le_three_mul_approxConstC3 (m : ℕ) {L₁ L₂ L₃ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) :
    repairedApproxConstC3 m L₁ L₂ L₃ ≤ 3 * approxConstC3 m L₁ L₂ L₃ := by
  have hC2 := approxConstC2_nonneg m hL₁ hL₂
  have hnum_sq : (L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) ^ 2 ≤
      (3 * (L₃ + approxConstC2 m L₁ L₂ * L₂)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 (by linarith)
  have hdiv_sq : ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) / L₁) ^ 2 ≤
      9 * ((L₃ + approxConstC2 m L₁ L₂ * L₂) / L₁) ^ 2 := by
    rw [div_pow, div_pow, show 9 * ((L₃ + approxConstC2 m L₁ L₂ * L₂) ^ 2 / L₁ ^ 2) =
      (3 * (L₃ + approxConstC2 m L₁ L₂ * L₂)) ^ 2 / L₁ ^ 2 by ring]
    exact div_le_div_of_nonneg_right hnum_sq (sq_nonneg L₁)
  have hC2_pow : approxConstC2 m L₁ L₂ ^ 4 ≤ 9 * approxConstC2 m L₁ L₂ ^ 4 := by
    nlinarith [sq_nonneg (approxConstC2 m L₁ L₂ ^ 2)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [repairedApproxConstC3_def, approxConstC3_def]
  calc Real.sqrt (approxConstC2 m L₁ L₂ ^ 4 + m * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) / L₁) ^ 2)
      ≤ Real.sqrt (9 * (approxConstC2 m L₁ L₂ ^ 4 +
          m * ((L₃ + approxConstC2 m L₁ L₂ * L₂) / L₁) ^ 2)) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hdiv_sq hm])
    _ = 3 * Real.sqrt (approxConstC2 m L₁ L₂ ^ 4 +
          m * ((L₃ + approxConstC2 m L₁ L₂ * L₂) / L₁) ^ 2) := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]

/-- Sharpness bridge `C₃' / 6 ≤ C₃` showing that the `1 / 6` Taylor factor absorbs the factor of
`3` repair in Theorem 1. -/
theorem repairedApproxConstC3_div_six_le_approxConstC3 {m : ℕ} {L₁ L₂ L₃ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 < L₃) :
    repairedApproxConstC3 m L₁ L₂ L₃ / 6 ≤ approxConstC3 m L₁ L₂ L₃ := by
  have h3 := repairedApproxConstC3_le_three_mul_approxConstC3 m hL₁.le hL₂ hL₃.le
  have hC3 := approxConstC3_nonneg m L₁ L₂ L₃
  linarith

end Constants

/-! ### 2. Uniform bound on the second fundamental form (Lemma 1) -/

section SecondFundamentalFormBound

variable {n m : ℕ}

/-- Under normal coercivity `HasNormalCoercivity h L₁`, every point of `zeroLocus h` lies in
`fullRankLocus h`. -/
theorem HasNormalCoercivity.mem_fullRankLocus
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {L₁ : ℝ}
    (hc : HasNormalCoercivity h L₁) {x : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) :
    x ∈ fullRankLocus h := by
  obtain ⟨hL₁, hcoerc⟩ := (hasNormalCoercivity_iff h L₁).1 hc
  rw [mem_fullRankLocus_iff, Fintype.linearIndependent_iff]
  intro c hsum l
  let c' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 c
  have hbound := hcoerc x hx c'
  have hsum' : ∑ i : Fin m, c' i • gradient (fun y ↦ h y i) x = 0 := hsum
  rw [hsum', norm_zero] at hbound
  have hzero_norm : ‖c'‖ = 0 := by nlinarith [hL₁, norm_nonneg c']
  exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v l) (norm_eq_zero.1 hzero_norm)

/-- **Lemma 1** (`lem:sec-fun`): under `HasNormalCoercivity h L₁` and
`HasHigherDerivBounds h L₂ L₃`, for every `x ∈ zeroLocus h` and `u, v ∈ ℝ^{n + m}`,
`‖Π_x(u, v)‖ ≤ C₂ ‖u‖ ‖v‖` where `C₂ = √m * (L₂ / L₁)`. -/
theorem norm_secondFundamentalForm_le_of_normalCoercivity
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {L₁ L₂ L₃ : ℝ}
    (hc : HasNormalCoercivity h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    {x : EuclideanSpace ℝ (Fin (n + m))} (hx : x ∈ zeroLocus h)
    (u v : EuclideanSpace ℝ (Fin (n + m))) :
    ‖secondFundamentalForm h x u v‖ ≤ approxConstC2 m L₁ L₂ * ‖u‖ * ‖v‖ := by
  obtain ⟨hL₁, _⟩ := (hasNormalCoercivity_iff h L₁).1 hc
  obtain ⟨hL₂, _, hD2, _⟩ := (hasHigherDerivBounds_iff h L₂ L₃).1 hb
  have hx_full := hc.mem_fullRankLocus hx
  have hnorm_le := hc.norm_le_sqrt_sum_inner_sq hx (secondFundamentalForm_mem_normalSpace h x u v)
  have hcomp_sq : ∀ l : Fin m,
      inner ℝ (secondFundamentalForm h x u v) (gradient (fun y ↦ h y l) x) ^ 2 ≤
        (L₂ * ‖u‖ * ‖v‖) ^ 2 := fun l ↦ by
    rw [inner_secondFundamentalForm_gradient hx_full l u v, neg_sq]
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hD2 x hx l u v)
  have hsum_le :
      ∑ l : Fin m, inner ℝ (secondFundamentalForm h x u v) (gradient (fun y ↦ h y l) x) ^ 2 ≤
        (m : ℝ) * (L₂ * ‖u‖ * ‖v‖) ^ 2 := by
    simpa using Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hcomp_sq l
  have hsqrt_le :
      Real.sqrt
          (∑ l : Fin m,
            inner ℝ (secondFundamentalForm h x u v) (gradient (fun y ↦ h y l) x) ^ 2) ≤
        Real.sqrt m * (L₂ * ‖u‖ * ‖v‖) := by
    calc
      Real.sqrt
          (∑ l : Fin m,
            inner ℝ (secondFundamentalForm h x u v) (gradient (fun y ↦ h y l) x) ^ 2)
        ≤ Real.sqrt ((m : ℝ) * (L₂ * ‖u‖ * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt m * (L₂ * ‖u‖ * ‖v‖) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
  calc ‖secondFundamentalForm h x u v‖
      ≤ Real.sqrt
            (∑ l : Fin m,
              inner ℝ (secondFundamentalForm h x u v) (gradient (fun y ↦ h y l) x) ^ 2) /
          L₁ := hnorm_le
    _ ≤ (Real.sqrt m * (L₂ * ‖u‖ * ‖v‖)) / L₁ := div_le_div_of_nonneg_right hsqrt_le hL₁.le
    _ = approxConstC2 m L₁ L₂ * ‖u‖ * ‖v‖ := by rw [approxConstC2_def]; ring

/-- Codimension-one (`m = 1`) specialization of Lemma 1 under `HasGradLowerBound h L₁`. -/
theorem norm_secondFundamentalForm_le_of_one {n : ℕ}
    {h : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ} {L₁ L₂ L₃ : ℝ}
    (hg : HasGradLowerBound h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ zeroLocus h)
    (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖secondFundamentalForm h x u v‖ ≤ approxConstC2 1 L₁ L₂ * ‖u‖ * ‖v‖ :=
  norm_secondFundamentalForm_le_of_normalCoercivity hg.hasNormalCoercivity_of_one hb hx u v

end SecondFundamentalFormBound

/-! ### 3. Derivative bound along a geodesic (Lemma 4) -/

section SecondFundamentalFormLip

variable {n m : ℕ}

/-- Along any geodesic `γ` on a regular zero locus `zeroLocus h`, the curve
`t ↦ Π_{γ(t)}(γ'(t), γ'(t))` is everywhere differentiable. -/
theorem differentiable_secondFundamentalForm_along_geodesic
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h)
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ) :
    Differentiable ℝ (fun t ↦ secondFundamentalForm h (γ t) (deriv γ t) (deriv γ t)) := by
  intro t
  let Q : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) →
      EuclideanSpace ℝ (Fin (n + m)) := fun p ↦ secondFundamentalForm h p.1 p.2 p.2
  have hopen : IsOpen (fullRankLocus h ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (n + m))))) :=
    hr.isOpen_fullRankLocus.prod isOpen_univ
  have hmem :
      (γ t, deriv γ t) ∈ fullRankLocus h ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin (n + m)))) :=
    ⟨hr.zeroLocus_subset_fullRankLocus (hγ.mem_zeroLocus t), Set.mem_univ _⟩
  have hQ_diff : DifferentiableAt ℝ Q (γ t, deriv γ t) :=
    ((hr.contDiffOn_secondFundamentalForm).contDiffAt (hopen.mem_nhds hmem)).differentiableAt
      (by norm_num)
  exact hQ_diff.comp t ((hγ.differentiable t).prodMk (hγ.differentiable_deriv t))

/-- Tangential component bound in Lemma 4 along a geodesic `γ`:
`‖((d/dt) Π_{γ(t)}(γ'(t), γ'(t)))^⊤‖ ≤ C₂² ‖γ'(t)‖³`. -/
theorem norm_tangentProj_deriv_secondFundamentalForm_along_geodesic_le
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {L₁ L₂ L₃ : ℝ}
    (hr : IsRegularZeroLocus h) (hc : HasNormalCoercivity h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))}
    (hγ : IsGeodesicCurve h γ) (t : ℝ) :
    ‖tangentProj h (γ t)
        (deriv (fun s ↦ secondFundamentalForm h (γ s) (deriv γ s) (deriv γ s)) t)‖ ≤
      approxConstC2 m L₁ L₂ ^ 2 * ‖deriv γ t‖ ^ 3 := by
  obtain ⟨hL₁, _⟩ := (hasNormalCoercivity_iff h L₁).1 hc
  obtain ⟨hL₂, _, _, _⟩ := (hasHigherDerivBounds_iff h L₂ L₃).1 hb
  have hC2_nonneg := approxConstC2_nonneg m hL₁.le hL₂.le
  let F : ℝ → EuclideanSpace ℝ (Fin (n + m)) :=
    fun s ↦ secondFundamentalForm h (γ s) (deriv γ s) (deriv γ s)
  let w : EuclideanSpace ℝ (Fin (n + m)) := tangentProj h (γ t) (deriv F t)
  let W : ℝ → EuclideanSpace ℝ (Fin (n + m)) := fun s ↦ tangentProj h (γ s) w
  have hF_deriv : HasDerivAt F (deriv F t) t :=
    (differentiable_secondFundamentalForm_along_geodesic hr hγ t).hasDerivAt
  have hW_diff : DifferentiableAt ℝ W t := by
    have htproj_at : ContDiffAt ℝ 2 (tangentProj h) (γ t) :=
      (contDiffOn_tangentProj hr.contDiff).contDiffAt
        (hr.isOpen_fullRankLocus.mem_nhds (hr.zeroLocus_subset_fullRankLocus (hγ.mem_zeroLocus t)))
    exact ((htproj_at.differentiableAt (by norm_num)).comp t (hγ.differentiable t)).clm_apply
      (differentiableAt_const w)
  have hW_deriv : HasDerivAt W (deriv W t) t := hW_diff.hasDerivAt
  have hinner_deriv := hF_deriv.inner ℝ hW_deriv
  have hinner_zero : (fun s ↦ inner ℝ (F s) (W s)) = fun _ ↦ (0 : ℝ) := funext fun s ↦ by
    have hWmem : W s ∈ (normalSpace h (γ s))ᗮ := by
      rw [← tangentSpace_def]
      exact tangentProj_mem h (γ s) w
    exact Submodule.inner_right_of_mem_orthogonal
      (secondFundamentalForm_mem_normalSpace h (γ s) (deriv γ s) (deriv γ s)) hWmem
  have hderiv_zero : inner ℝ (F t) (deriv W t) + inner ℝ (deriv F t) (W t) = 0 := by
    have hconst : HasDerivAt (fun s ↦ inner ℝ (F s) (W s)) 0 t := by
      rw [hinner_zero]
      exact hasDerivAt_const t (0 : ℝ)
    exact hinner_deriv.unique hconst
  have hWt : W t = w := tangentProj_of_mem (tangentProj_mem h (γ t) (deriv F t))
  have hnorm_sq_eq : inner ℝ (deriv F t) (W t) = ‖w‖ ^ 2 := by
    rw [hWt]
    calc inner ℝ (deriv F t) w
        = inner ℝ (w + normalProj h (γ t) (deriv F t)) w := by
          dsimp [w]; rw [tangentProj_add_normalProj]
      _ = ‖w‖ ^ 2 + inner ℝ (normalProj h (γ t) (deriv F t)) w := by
          rw [inner_add_left, real_inner_self_eq_norm_sq]
      _ = ‖w‖ ^ 2 := by
          rw [show inner ℝ (normalProj h (γ t) (deriv F t)) w = 0 from
            inner_normalProj_tangentProj h (γ t) (deriv F t) (deriv F t), add_zero]
  have hnormProj_W :
      normalProj h (γ t) (deriv W t) = secondFundamentalForm h (γ t) (deriv γ t) w := by
    have heq := secondFundamentalForm_eq_normalProj_alongCurveAt
      (hr.contDiff.contDiffAt.of_le (by norm_num))
      (hr.zeroLocus_subset_fullRankLocus (hγ.mem_zeroLocus t))
      rfl (hγ.hasDerivAt t) hW_deriv
      (Filter.Eventually.of_forall fun s ↦ tangentProj_mem h (γ s) w)
    simpa [hWt] using heq
  have hinner_F_W :
      inner ℝ (F t) (deriv W t) = inner ℝ (F t) (secondFundamentalForm h (γ t) (deriv γ t) w) := by
    calc inner ℝ (F t) (deriv W t)
        = inner ℝ (deriv W t) (F t) := real_inner_comm _ _
      _ = inner ℝ (normalProj h (γ t) (deriv W t)) (F t) :=
          (inner_normalProj_eq_of_mem_normalSpace
            (secondFundamentalForm_mem_normalSpace h (γ t) (deriv γ t) (deriv γ t))).symm
      _ = inner ℝ (F t) (secondFundamentalForm h (γ t) (deriv γ t) w) := by
          rw [hnormProj_W, real_inner_comm]
  have hw_sq : ‖w‖ ^ 2 ≤ approxConstC2 m L₁ L₂ ^ 2 * ‖deriv γ t‖ ^ 3 * ‖w‖ := by
    have hw_eq : ‖w‖ ^ 2 = - inner ℝ (F t) (secondFundamentalForm h (γ t) (deriv γ t) w) := by
      linarith [hderiv_zero, hnorm_sq_eq, hinner_F_W]
    have hF_bd := norm_secondFundamentalForm_le_of_normalCoercivity hc hb (hγ.mem_zeroLocus t)
      (deriv γ t) (deriv γ t)
    have hPi_bd := norm_secondFundamentalForm_le_of_normalCoercivity hc hb (hγ.mem_zeroLocus t)
      (deriv γ t) w
    calc ‖w‖ ^ 2
        ≤ |inner ℝ (F t) (secondFundamentalForm h (γ t) (deriv γ t) w)| := by
          rw [hw_eq, ← abs_neg]; exact le_abs_self _
      _ ≤ ‖F t‖ * ‖secondFundamentalForm h (γ t) (deriv γ t) w‖ := abs_real_inner_le_norm _ _
      _ ≤ (approxConstC2 m L₁ L₂ * ‖deriv γ t‖ * ‖deriv γ t‖) *
            (approxConstC2 m L₁ L₂ * ‖deriv γ t‖ * ‖w‖) :=
          mul_le_mul hF_bd hPi_bd (norm_nonneg _) (by positivity)
      _ = approxConstC2 m L₁ L₂ ^ 2 * ‖deriv γ t‖ ^ 3 * ‖w‖ := by ring
  by_cases hw0 : w = 0
  · change ‖w‖ ≤ _; rw [hw0, norm_zero]; positivity
  · have hw_mul : ‖w‖ * ‖w‖ ≤ (approxConstC2 m L₁ L₂ ^ 2 * ‖deriv γ t‖ ^ 3) * ‖w‖ := by
      simpa only [sq] using hw_sq
    exact le_of_mul_le_mul_right hw_mul (norm_pos_iff.2 hw0)

private lemma hasDerivAt_sndFDeriv_along_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {γ : ℝ → E} {u' : E} {t : ℝ} (hφ : ContDiff ℝ 3 φ)
    (hγ : HasDerivAt γ (deriv γ t) t) (hγ' : HasDerivAt (deriv γ) u' t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun y' ↦ fderiv ℝ φ y') (γ s) (deriv γ s) (deriv γ s))
      ((fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ fderiv ℝ φ y') y) (γ t) (deriv γ t) (deriv γ t) +
          fderiv ℝ (fun y' ↦ fderiv ℝ φ y') (γ t) u') (deriv γ t) +
        fderiv ℝ (fun y' ↦ fderiv ℝ φ y') (γ t) (deriv γ t) u') t := by
  have hD2 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ (fun y' ↦ fderiv ℝ φ y') y) :=
    (hφ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hD2γ := (hD2.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  exact (hD2γ.clm_apply hγ').clm_apply hγ'

/-- Exact normal pairing identity along a geodesic `γ`:
`⟪(d/dt) Π_{γ(t)}(γ'(t), γ'(t)), ∇ h^l(γ(t))⟫ = - D³h^l(γ'(t), γ'(t), γ'(t)) - 3 D²h^l(γ'(t), Π)`.
-/
theorem inner_deriv_secondFundamentalForm_gradient_along_geodesic
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} (hr : IsRegularZeroLocus h)
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))} (hγ : IsGeodesicCurve h γ)
    (l : Fin m) (t : ℝ) :
    inner ℝ (deriv (fun s ↦ secondFundamentalForm h (γ s) (deriv γ s) (deriv γ s)) t)
        (gradient (fun y ↦ h y l) (γ t)) =
      - iteratedFDeriv ℝ 3 (fun z ↦ h z l) (γ t) ![deriv γ t, deriv γ t, deriv γ t] -
        3 * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) (γ t) (deriv γ t)
          (secondFundamentalForm h (γ t) (deriv γ t) (deriv γ t)) := by
  let F : ℝ → EuclideanSpace ℝ (Fin (n + m)) :=
    fun s ↦ secondFundamentalForm h (γ s) (deriv γ s) (deriv γ s)
  have hF_deriv : HasDerivAt F (deriv F t) t :=
    (differentiable_secondFundamentalForm_along_geodesic hr hγ t).hasDerivAt
  have hc3 : ContDiffAt ℝ 3 (fun z ↦ h z l) (γ t) :=
    (contDiff_component hr.contDiff l).contDiffAt
  have hg_at : HasFDerivAt (gradient (fun y ↦ h y l))
      (fderiv ℝ (gradient (fun y ↦ h y l)) (γ t)) (γ t) :=
    ((hc3.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hwayA := hF_deriv.inner ℝ (hg_at.comp_hasDerivAt t (hγ.hasDerivAt t))
  have hD2_eval := hasDerivAt_sndFDeriv_along_curve (contDiff_component hr.contDiff l)
    (hγ.hasDerivAt t) (hγ.hasDerivAt_deriv t)
  have hψ_eq : ∀ s, inner ℝ (F s) (gradient (fun y ↦ h y l) (γ s)) =
      - fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ h z l) y') (γ s) (deriv γ s) (deriv γ s) :=
    fun s ↦ inner_secondFundamentalForm_gradient
      (hr.zeroLocus_subset_fullRankLocus (hγ.mem_zeroLocus s)) l (deriv γ s) (deriv γ s)
  have hwayB := hD2_eval.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall hψ_eq)
  have heq := hwayA.unique hwayB
  have hsymm :
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ h z l) y') (γ t) (F t) (deriv γ t) =
        fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ h z l) y') (γ t) (deriv γ t) (F t) :=
    (hc3.isSymmSndFDerivAt (by simp; norm_num)).eq (F t) (deriv γ t)
  have hgrad_inner :
      inner ℝ (F t) (fderiv ℝ (fun y ↦ gradient (fun z ↦ h z l) y) (γ t) (deriv γ t)) =
        fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ h z l) y') (γ t) (deriv γ t) (F t) := by
    rw [real_inner_comm]
    exact inner_fderiv_gradient_eq_fderiv_fderiv (fun z ↦ h z l) (γ t) (deriv γ t) (F t)
  have hD3_eq :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ h z l) y') y)
          (γ t) (deriv γ t) (deriv γ t) (deriv γ t) =
        iteratedFDeriv ℝ 3 (fun z ↦ h z l) (γ t) ![deriv γ t, deriv γ t, deriv γ t] :=
    (iteratedFDeriv_three_eq_fderiv_fderiv_fderiv (fun z ↦ h z l) (γ t)
      (deriv γ t) (deriv γ t) (deriv γ t)).symm
  dsimp only [Function.comp_apply] at heq
  rw [add_apply, hsymm, hD3_eq, hgrad_inner] at heq
  change inner ℝ (deriv F t) (gradient (fun y ↦ h y l) (γ t)) =
    - iteratedFDeriv ℝ 3 (fun z ↦ h z l) (γ t) ![deriv γ t, deriv γ t, deriv γ t] -
      3 * fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ h z l) y') (γ t) (deriv γ t) (F t)
  linarith

/-- Normal component bound in Lemma 4 along a geodesic `γ` with repaired constant:
`‖((d/dt) Π_{γ(t)}(γ'(t), γ'(t)))^⊥‖ ≤ √m * ((L₃ + 3 C₂ L₂) / L₁) * ‖γ'(t)‖³`. -/
theorem norm_normalProj_deriv_secondFundamentalForm_along_geodesic_le
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {L₁ L₂ L₃ : ℝ}
    (hr : IsRegularZeroLocus h) (hc : HasNormalCoercivity h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))}
    (hγ : IsGeodesicCurve h γ) (t : ℝ) :
    ‖normalProj h (γ t)
        (deriv (fun s ↦ secondFundamentalForm h (γ s) (deriv γ s) (deriv γ s)) t)‖ ≤
      Real.sqrt m * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) / L₁) * ‖deriv γ t‖ ^ 3 := by
  obtain ⟨hL₁, _⟩ := (hasNormalCoercivity_iff h L₁).1 hc
  obtain ⟨hL₂, hL₃, hD2, hD3⟩ := (hasHigherDerivBounds_iff h L₂ L₃).1 hb
  have hC2_nonneg := approxConstC2_nonneg m hL₁.le hL₂.le
  let F : ℝ → EuclideanSpace ℝ (Fin (n + m)) :=
    fun s ↦ secondFundamentalForm h (γ s) (deriv γ s) (deriv γ s)
  let Nv : EuclideanSpace ℝ (Fin (n + m)) := normalProj h (γ t) (deriv F t)
  have hnorm_le := hc.norm_le_sqrt_sum_inner_sq (hγ.mem_zeroLocus t)
    (normalProj_mem h (γ t) (deriv F t))
  have hF_bd := norm_secondFundamentalForm_le_of_normalCoercivity hc hb (hγ.mem_zeroLocus t)
    (deriv γ t) (deriv γ t)
  have hcomp_sq : ∀ l : Fin m,
      inner ℝ Nv (gradient (fun y ↦ h y l) (γ t)) ^ 2 ≤
        ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) * ‖deriv γ t‖ ^ 3) ^ 2 := fun l ↦ by
    have hinner :
        inner ℝ Nv (gradient (fun y ↦ h y l) (γ t)) =
          - iteratedFDeriv ℝ 3 (fun z ↦ h z l) (γ t) ![deriv γ t, deriv γ t, deriv γ t] -
            3 * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) (γ t) (deriv γ t) (F t) := by
      dsimp [Nv]; rw [inner_normalProj_gradient]
      exact inner_deriv_secondFundamentalForm_gradient_along_geodesic hr hγ l t
    have h3 := hD3 (γ t) (hγ.mem_zeroLocus t) l (deriv γ t)
    have h2 :
        |fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) (γ t) (deriv γ t) (F t)| ≤
          L₂ * ‖deriv γ t‖ * (approxConstC2 m L₁ L₂ * ‖deriv γ t‖ * ‖deriv γ t‖) :=
      (hD2 (γ t) (hγ.mem_zeroLocus t) l (deriv γ t) (F t)).trans
        (mul_le_mul_of_nonneg_left hF_bd (by positivity))
    have habs :
        |inner ℝ Nv (gradient (fun y ↦ h y l) (γ t))| ≤
          (L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) * ‖deriv γ t‖ ^ 3 := by
      rw [hinner]
      calc |- iteratedFDeriv ℝ 3 (fun z ↦ h z l) (γ t) ![deriv γ t, deriv γ t, deriv γ t] -
              3 * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) (γ t) (deriv γ t) (F t)|
          ≤ |- iteratedFDeriv ℝ 3 (fun z ↦ h z l) (γ t) ![deriv γ t, deriv γ t, deriv γ t]| +
              |3 * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) (γ t) (deriv γ t) (F t)| :=
            abs_sub _ _
        _ = |iteratedFDeriv ℝ 3 (fun z ↦ h z l) (γ t) ![deriv γ t, deriv γ t, deriv γ t]| +
              3 * |fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ h z l) y) (γ t) (deriv γ t) (F t)| := by
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        _ ≤ L₃ * ‖deriv γ t‖ ^ 3 +
              3 * (L₂ * ‖deriv γ t‖ * (approxConstC2 m L₁ L₂ * ‖deriv γ t‖ * ‖deriv γ t‖)) := by
            gcongr
        _ = (L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) * ‖deriv γ t‖ ^ 3 := by ring
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 habs
  have hsum_le :
      ∑ l : Fin m, inner ℝ Nv (gradient (fun y ↦ h y l) (γ t)) ^ 2 ≤
        (m : ℝ) * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) * ‖deriv γ t‖ ^ 3) ^ 2 := by
    simpa using Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hcomp_sq l
  have hsqrt_le :
      Real.sqrt (∑ l : Fin m, inner ℝ Nv (gradient (fun y ↦ h y l) (γ t)) ^ 2) ≤
        Real.sqrt m * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) * ‖deriv γ t‖ ^ 3) := by
    calc Real.sqrt (∑ l : Fin m, inner ℝ Nv (gradient (fun y ↦ h y l) (γ t)) ^ 2)
        ≤ Real.sqrt ((m : ℝ) * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) * ‖deriv γ t‖ ^ 3) ^ 2) :=
          Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt m * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) * ‖deriv γ t‖ ^ 3) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
  calc ‖Nv‖
      ≤ Real.sqrt (∑ l : Fin m, inner ℝ Nv (gradient (fun y ↦ h y l) (γ t)) ^ 2) / L₁ := hnorm_le
    _ ≤ (Real.sqrt m * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) * ‖deriv γ t‖ ^ 3)) / L₁ :=
        div_le_div_of_nonneg_right hsqrt_le hL₁.le
    _ = Real.sqrt m * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) / L₁) * ‖deriv γ t‖ ^ 3 := by ring

/-- **Lemma 4** (`lemma:sec-lip`) along a geodesic `γ`:
`‖(d/dt) Π_{γ(t)}(γ'(t), γ'(t))‖ ≤ C₃' ‖γ'(0)‖³`. -/
theorem norm_deriv_secondFundamentalForm_along_geodesic_le
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {L₁ L₂ L₃ : ℝ}
    (hr : IsRegularZeroLocus h) (hc : HasNormalCoercivity h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) {γ : ℝ → EuclideanSpace ℝ (Fin (n + m))}
    (hγ : IsGeodesicCurve h γ) (t : ℝ) :
    ‖deriv (fun s ↦ secondFundamentalForm h (γ s) (deriv γ s) (deriv γ s)) t‖ ≤
      repairedApproxConstC3 m L₁ L₂ L₃ * ‖deriv γ 0‖ ^ 3 := by
  obtain ⟨hL₁, _⟩ := (hasNormalCoercivity_iff h L₁).1 hc
  obtain ⟨hL₂, hL₃, _, _⟩ := (hasHigherDerivBounds_iff h L₂ L₃).1 hb
  have hC2 := approxConstC2_nonneg m hL₁.le hL₂.le
  let dF := deriv (fun s ↦ secondFundamentalForm h (γ s) (deriv γ s) (deriv γ s)) t
  have htan_sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
    (norm_tangentProj_deriv_secondFundamentalForm_along_geodesic_le hr hc hb hγ t)
  have hnor_sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
    (norm_normalProj_deriv_secondFundamentalForm_along_geodesic_le hr hc hb hγ t)
  have hsq_sum : ‖dF‖ ^ 2 ≤
      (approxConstC2 m L₁ L₂ ^ 4 + m * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) / L₁) ^ 2) *
        (‖deriv γ t‖ ^ 3) ^ 2 := by
    calc ‖dF‖ ^ 2
        = ‖tangentProj h (γ t) dF‖ ^ 2 + ‖normalProj h (γ t) dF‖ ^ 2 :=
          (norm_sq_tangentProj_add_norm_sq_normalProj h (γ t) dF).symm
      _ ≤ (approxConstC2 m L₁ L₂ ^ 2 * ‖deriv γ t‖ ^ 3) ^ 2 +
            (Real.sqrt m * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) / L₁) *
              ‖deriv γ t‖ ^ 3) ^ 2 := add_le_add htan_sq hnor_sq
      _ = (approxConstC2 m L₁ L₂ ^ 4 +
              Real.sqrt m ^ 2 * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) / L₁) ^ 2) *
            (‖deriv γ t‖ ^ 3) ^ 2 := by ring
      _ = (approxConstC2 m L₁ L₂ ^ 4 + m * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) / L₁) ^ 2) *
            (‖deriv γ t‖ ^ 3) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg m)]
  have hsqrt : ‖dF‖ ≤ repairedApproxConstC3 m L₁ L₂ L₃ * ‖deriv γ t‖ ^ 3 := by
    calc ‖dF‖ = Real.sqrt (‖dF‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((approxConstC2 m L₁ L₂ ^ 4 +
            m * ((L₃ + 3 * approxConstC2 m L₁ L₂ * L₂) / L₁) ^ 2) * (‖deriv γ t‖ ^ 3) ^ 2) :=
          Real.sqrt_le_sqrt hsq_sum
      _ = repairedApproxConstC3 m L₁ L₂ L₃ * ‖deriv γ t‖ ^ 3 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
            repairedApproxConstC3_def]
  simpa [dF, hγ.norm_deriv_eq_const t] using hsqrt

/-- Codimension-one (`m = 1`) specialization of Lemma 4 along a geodesic `γ` under
`HasGradLowerBound h L₁`. -/
theorem norm_deriv_secondFundamentalForm_along_geodesic_le_of_one {n : ℕ}
    {h : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ} {L₁ L₂ L₃ : ℝ}
    (hr : IsRegularZeroLocus h) (hg : HasGradLowerBound h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    (hγ : IsGeodesicCurve h γ) (t : ℝ) :
    ‖deriv (fun s ↦ secondFundamentalForm h (γ s) (deriv γ s) (deriv γ s)) t‖ ≤
      repairedApproxConstC3 1 L₁ L₂ L₃ * ‖deriv γ 0‖ ^ 3 :=
  norm_deriv_secondFundamentalForm_along_geodesic_le hr hg.hasNormalCoercivity_of_one hb hγ t

/-- Lemma 4 specialized to the canonical geodesic `geoCurve h x v`. -/
theorem norm_deriv_secondFundamentalForm_along_geoCurve_le
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {L₁ L₂ L₃ : ℝ}
    (hr : IsRegularZeroLocus h) (hc : HasNormalCoercivity h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) {x v : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) (hv : v ∈ tangentSpace h x) (t : ℝ) :
    ‖deriv (fun s ↦
        secondFundamentalForm h (geoCurve h x v s) (deriv (geoCurve h x v) s)
          (deriv (geoCurve h x v) s)) t‖ ≤
      repairedApproxConstC3 m L₁ L₂ L₃ * ‖v‖ ^ 3 := by
  have hbd := norm_deriv_secondFundamentalForm_along_geodesic_le hr hc hb
    (hr.isGeodesicCurve_geoCurve hx hv) t
  simpa [deriv_geoCurve_zero hr hx hv] using hbd

/-- Codimension-one (`m = 1`) specialization of Lemma 4 along `geoCurve h x v`. -/
theorem norm_deriv_secondFundamentalForm_along_geoCurve_le_of_one {n : ℕ}
    {h : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ} {L₁ L₂ L₃ : ℝ}
    (hr : IsRegularZeroLocus h) (hg : HasGradLowerBound h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) {x v : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus h) (hv : v ∈ tangentSpace h x) (t : ℝ) :
    ‖deriv (fun s ↦
        secondFundamentalForm h (geoCurve h x v s) (deriv (geoCurve h x v) s)
          (deriv (geoCurve h x v) s)) t‖ ≤
      repairedApproxConstC3 1 L₁ L₂ L₃ * ‖v‖ ^ 3 :=
  norm_deriv_secondFundamentalForm_along_geoCurve_le hr hg.hasNormalCoercivity_of_one hb hx hv t

end SecondFundamentalFormLip

/-! ### 4. Third-order approximation of the exponential map (Theorem 1) -/

section ExpApproximation

variable {n m : ℕ}

/-- **Theorem 1** (`thm:exp`, repaired constant with `1 / 6` Taylor factor): under
`IsRegularZeroLocus h`, `HasNormalCoercivity h L₁`, and `HasHigherDerivBounds h L₂ L₃`, for any
`x ∈ zeroLocus h` and `v ∈ tangentSpace h x`,
`‖exp_x(v) - x - v - (1/2) Π_x(v, v)‖ ≤ (C₃' / 6) ‖v‖³`. -/
theorem norm_geoExp_sub_taylor_le_repaired_of_normalCoercivity
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {L₁ L₂ L₃ : ℝ}
    (hr : IsRegularZeroLocus h) (hc : HasNormalCoercivity h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) {x v : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) (hv : v ∈ tangentSpace h x) :
    ‖geoExp h x v - x - v - (1 / 2 : ℝ) • secondFundamentalForm h x v v‖ ≤
      (repairedApproxConstC3 m L₁ L₂ L₃ / 6) * ‖v‖ ^ 3 := by
  let E := EuclideanSpace ℝ (Fin (n + m))
  let γ : ℝ → E := geoCurve h x v
  let u : ℝ → E := deriv γ
  let F : ℝ → E := fun s ↦ secondFundamentalForm h (γ s) (u s) (u s)
  let K : ℝ := repairedApproxConstC3 m L₁ L₂ L₃ * ‖v‖ ^ 3
  have hK_nonneg : 0 ≤ K :=
    mul_nonneg (repairedApproxConstC3_nonneg m L₁ L₂ L₃) (pow_nonneg (norm_nonneg v) 3)
  have hγ := hr.isGeodesicCurve_geoCurve hx hv
  have hγ0 : γ 0 = x := geoCurve_zero h x v
  have hu0 : u 0 = v := deriv_geoCurve_zero hr hx hv
  have hF0 : F 0 = secondFundamentalForm h x v v := by simp [F, hγ0, hu0]
  have hF_diff := differentiable_secondFundamentalForm_along_geodesic hr hγ
  have hF_mvt : ∀ s, 0 ≤ s → ‖F s - F 0‖ ≤ K * s := fun s hs ↦ by
    have hbd := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun τ _ ↦ hF_diff τ)
      (fun τ _ ↦ norm_deriv_secondFundamentalForm_along_geoCurve_le hr hc hb hx hv τ)
      (Set.mem_univ 0) (Set.mem_univ s)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs] at hbd
    exact hbd
  let g : ℝ → E := fun s ↦ u s - u 0 - s • F 0
  have hg_deriv : ∀ s, HasDerivAt g (F s - F 0) s := fun s ↦ by
    have hd := ((hγ.hasDerivAt_deriv s).sub (hasDerivAt_const s (u 0))).sub
      ((hasDerivAt_id s).smul_const (F 0))
    rw [sub_zero, one_smul] at hd
    exact hd
  have hg_cont : Continuous g :=
    (hγ.continuous_deriv.sub continuous_const).sub (continuous_id.smul continuous_const)
  have hF_cont : Continuous (fun s ↦ F s - F 0) := hF_diff.continuous.sub continuous_const
  have hg_bd : ∀ t, 0 ≤ t → ‖g t‖ ≤ K * t ^ 2 / 2 := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
      (hF_cont.intervalIntegrable 0 t)
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero] at hftc
    have hpoly_deriv : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ K * τ ^ 2 / 2) (K * s) s := fun s ↦ by
      have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      convert (hsq.const_mul K).div_const 2 using 1; ring
    have hpoly_int : ∫ s in (0 : ℝ)..t, K * s = K * t ^ 2 / 2 := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hpoly_deriv s)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 t)
    rw [← hftc, ← hpoly_int]
    refine intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall fun s hs ↦ hF_mvt s hs.1.le)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 t)
  let R : ℝ → E := fun t ↦ γ t - γ 0 - t • u 0 - (t ^ 2 / 2) • F 0
  have hR_deriv : ∀ t, HasDerivAt R (g t) t := fun t ↦ by
    have hd4 : HasDerivAt (fun τ : ℝ ↦ (τ ^ 2 / 2) • F 0) (t • F 0) t := by
      have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      exact hsq.smul_const (F 0)
    have hd := (((hγ.hasDerivAt t).sub (hasDerivAt_const t (γ 0))).sub
      ((hasDerivAt_id t).smul_const (u 0))).sub hd4
    rw [sub_zero, one_smul] at hd
    exact hd
  have hR_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hR_deriv t)
    (hg_cont.intervalIntegrable 0 1)
  have hR0 : R 0 = 0 := by simp [R]
  have hR1 : R 1 = geoExp h x v - x - v - (1 / 2 : ℝ) • secondFundamentalForm h x v v := by
    simp only [R, γ, geoExp_def, hγ0, hu0, hF0, one_smul, one_pow]
  have hcube_deriv : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ K * τ ^ 3 / 6) (K * t ^ 2 / 2) t :=
    fun t ↦ by
      have hcub : HasDerivAt (fun τ : ℝ ↦ τ ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      convert (hcub.const_mul K).div_const 6 using 1; ring
  have hcube_int : ∫ t in (0 : ℝ)..1, (K * t ^ 2 / 2) = K / 6 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcube_deriv t)
      (((continuous_const.mul (continuous_pow 2)).div_const 2).intervalIntegrable 0 1)
  have hnorm_R1 : ‖R 1‖ ≤ K / 6 := by
    rw [hR0, sub_zero] at hR_ftc
    rw [← hR_ftc, ← hcube_int]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ hg_bd t ht.1.le)
      (((continuous_const.mul (continuous_pow 2)).div_const 2).intervalIntegrable 0 1)
  rw [← hR1]
  calc ‖R 1‖ ≤ K / 6 := hnorm_R1
    _ = (repairedApproxConstC3 m L₁ L₂ L₃ / 6) * ‖v‖ ^ 3 := by dsimp [K]; ring

/-- **Theorem 1** (`thm:exp`): under `IsRegularZeroLocus h`, `HasNormalCoercivity h L₁`, and
`HasHigherDerivBounds h L₂ L₃`, for any `x ∈ zeroLocus h` and `v ∈ tangentSpace h x`,
`‖exp_x(v) - x - v - (1/2) Π_x(v, v)‖ ≤ C₃ ‖v‖³`. -/
theorem norm_geoExp_sub_taylor_le_of_normalCoercivity
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ} {L₁ L₂ L₃ : ℝ}
    (hr : IsRegularZeroLocus h) (hc : HasNormalCoercivity h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) {x v : EuclideanSpace ℝ (Fin (n + m))}
    (hx : x ∈ zeroLocus h) (hv : v ∈ tangentSpace h x) :
    ‖geoExp h x v - x - v - (1 / 2 : ℝ) • secondFundamentalForm h x v v‖ ≤
      approxConstC3 m L₁ L₂ L₃ * ‖v‖ ^ 3 := by
  obtain ⟨hL₁, _⟩ := (hasNormalCoercivity_iff h L₁).1 hc
  obtain ⟨hL₂, hL₃, _, _⟩ := (hasHigherDerivBounds_iff h L₂ L₃).1 hb
  have h1 := norm_geoExp_sub_taylor_le_repaired_of_normalCoercivity hr hc hb hx hv
  have h2 := repairedApproxConstC3_div_six_le_approxConstC3 (m := m) hL₁ hL₂.le hL₃
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

/-- Codimension-one (`m = 1`) specialization of Theorem 1 with repaired constant under
`HasGradLowerBound h L₁`. -/
theorem norm_geoExp_sub_taylor_le_repaired_of_one {n : ℕ}
    {h : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ} {L₁ L₂ L₃ : ℝ}
    (hr : IsRegularZeroLocus h) (hg : HasGradLowerBound h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) {x v : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus h) (hv : v ∈ tangentSpace h x) :
    ‖geoExp h x v - x - v - (1 / 2 : ℝ) • secondFundamentalForm h x v v‖ ≤
      (repairedApproxConstC3 1 L₁ L₂ L₃ / 6) * ‖v‖ ^ 3 :=
  norm_geoExp_sub_taylor_le_repaired_of_normalCoercivity hr hg.hasNormalCoercivity_of_one hb hx hv

/-- Codimension-one (`m = 1`) specialization of Theorem 1 under `HasGradLowerBound h L₁`. -/
theorem norm_geoExp_sub_taylor_le_of_one {n : ℕ}
    {h : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ} {L₁ L₂ L₃ : ℝ}
    (hr : IsRegularZeroLocus h) (hg : HasGradLowerBound h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) {x v : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ zeroLocus h) (hv : v ∈ tangentSpace h x) :
    ‖geoExp h x v - x - v - (1 / 2 : ℝ) • secondFundamentalForm h x v v‖ ≤
      approxConstC3 1 L₁ L₂ L₃ * ‖v‖ ^ 3 :=
  norm_geoExp_sub_taylor_le_of_normalCoercivity hr hg.hasNormalCoercivity_of_one hb hx hv

end ExpApproximation

end Papers.arxiv_2504_12631
