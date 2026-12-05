module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
   Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
   https://arxiv.org/abs/2512.24218, DOI: https://doi.org/10.23952/cot.2027.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_24218.Defs
public import Papers.arxiv_2512_24218.EuclideanDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2512_24218.JacobiIntegrability
import Papers.arxiv_2512_24218.NormalSolutionLemmas
import Papers.arxiv_2512_24218.SubmanifoldDefs
import TauCeti.Analysis.Calculus.Gradient

/-!
# Debreu Counterexample (Appendix A.1)

Formalization of Appendix A.1 (Debreu's `C^1` vector field with no `C^2` normal solution) for
Yuhki Hosoya's "An Equivalence Result on the Order of Differentiability in Frobenius' Theorem"
(`arXiv:2512.24218v3`). All results are proved under standard Lean axioms.

## Main declarations

- **Normal-solution constancy helper**:
  `TotalDiffEq.constOn_comp_of_isNormalSolution_of_inner_deriv_eq_zero`.
- **Appendix A.1 (Debreu's counterexample)**: `TotalDiffEq.debreuField`, `TotalDiffEq.debreuSol`,
  `TotalDiffEq.debreuDomain`, `TotalDiffEq.contDiff_debreuField`,
  `TotalDiffEq.debreuField_ne_zero`, `TotalDiffEq.satisfiesJacobi_debreuField`,
  `TotalDiffEq.contDiffOn_debreuSol`, `TotalDiffEq.isRegularSolutionAround_zero_debreuSol`, and
  `TotalDiffEq.not_exists_contDiffOn_two_isNormalSolutionAround_debreuField`.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Appendix A.1 (lines 664-682): Debreu's counterexample (`debreuField`, `debreuSol`,
  `not_exists_contDiffOn_two_isNormalSolutionAround_debreuField`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

/-! ### Private Two-Dimensional Euclidean and Normal-Solution Helpers -/

section Helpers

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

@[simp]
private theorem vec2_apply_zero (a b : ℝ) : vec2 a b 0 = a := rfl

@[simp]
private theorem vec2_apply_one (a b : ℝ) : vec2 a b 1 = b := rfl

private theorem ext_vec2 {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i <;> assumption

private theorem inner_vec2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem add_smul_eVec0 (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    x + t • eVec 0 = vec2 (x 0 + t) (x 1) := by
  apply ext_vec2 <;> simp

private theorem add_smul_eVec1 (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    x + t • eVec 1 = vec2 (x 0) (x 1 + t) := by
  apply ext_vec2 <;> simp

private theorem gradient_vec2_eq {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {d₀ d₁ : ℝ}
    (hdiff : DifferentiableAt ℝ u x)
    (hd₀ : HasDerivAt (fun t : ℝ ↦ u (vec2 t (x 1))) d₀ (x 0))
    (hd₁ : HasDerivAt (fun t : ℝ ↦ u (vec2 (x 0) t)) d₁ (x 1)) :
    gradient u x = vec2 d₀ d₁ := by
  apply ext_vec2
  · rw [vec2_apply_zero, gradient_apply_eq_fderiv_eVec]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • eVec 0) (eVec 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec (n := 2) 0)).const_add x
    have hf : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • eVec 0) := by
      simpa using hdiff.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ u (x + t • eVec 0)) (fderiv ℝ u x (eVec 0)) 0 :=
      hf.comp_hasDerivAt (0 : ℝ) hline
    have hg : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) (x 0)).fun_add (hasDerivAt_id' (0 : ℝ))).congr_deriv
        (zero_add 1)
    have hshift : HasDerivAt (fun t : ℝ ↦ u (vec2 (x 0 + t) (x 1))) d₀ 0 :=
      (hd₀.scomp_of_eq 0 hg (add_zero _).symm).congr_deriv (one_smul _ _)
    have h2 : HasDerivAt (fun t : ℝ ↦ u (x + t • eVec 0)) d₀ 0 :=
      hshift.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only; rw [add_smul_eVec0])
    exact h1.unique h2
  · rw [vec2_apply_one, gradient_apply_eq_fderiv_eVec]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • eVec 1) (eVec 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec (n := 2) 1)).const_add x
    have hf : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • eVec 1) := by
      simpa using hdiff.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ u (x + t • eVec 1)) (fderiv ℝ u x (eVec 1)) 0 :=
      hf.comp_hasDerivAt (0 : ℝ) hline
    have hg : HasDerivAt (fun t : ℝ ↦ x 1 + t) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) (x 1)).fun_add (hasDerivAt_id' (0 : ℝ))).congr_deriv
        (zero_add 1)
    have hshift : HasDerivAt (fun t : ℝ ↦ u (vec2 (x 0) (x 1 + t))) d₁ 0 :=
      (hd₁.scomp_of_eq 0 hg (add_zero _).symm).congr_deriv (one_smul _ _)
    have h2 : HasDerivAt (fun t : ℝ ↦ u (x + t • eVec 1)) d₁ 0 :=
      hshift.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only; rw [add_smul_eVec1])
    exact h1.unique h2

private theorem contDiffOn_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} {s : Set E} {f₀ f₁ : E → ℝ}
    (hf₀ : ContDiffOn ℝ r f₀ s) (hf₁ : ContDiffOn ℝ r f₁ s) :
    ContDiffOn ℝ r (fun x ↦ vec2 (f₀ x) (f₁ x)) s := by
  have hpi : ContDiffOn ℝ r (fun x ↦ (![f₀ x, f₁ x] : Fin 2 → ℝ)) s := by
    refine contDiffOn_pi.2 fun i ↦ ?_
    fin_cases i
    · exact hf₀
    · exact hf₁
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    hpi

/-- Any normal solution `w` is constant along any `C^1` curve `γ` staying in `V` whose tangent
velocity is everywhere orthogonal to the nowhere-vanishing vector field `g`. -/
theorem constOn_comp_of_isNormalSolution_of_inner_deriv_eq_zero {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg0 : ∀ x ∈ U, g x ≠ 0) (hw : IsNormalSolution U g V w)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ_cd : ContDiffOn ℝ 1 γ I)
    (hγ_mem : MapsTo γ I V)
    (hγ_orth : ∀ t ∈ I, ⟪g (γ t), deriv γ t⟫ = 0) :
    ∀ t₁ ∈ I, ∀ t₂ ∈ I, w (γ t₁) = w (γ t₂) := by
  rcases isNormalSolution_iff.1 hw with ⟨-, hVU, hLip, hman, hnorm, -, -⟩
  intro t₁ ht₁ t₂ ht₂
  have hderiv0 : ∀ t ∈ I, HasDerivAt (fun s : ℝ ↦ w (γ s)) 0 t := by
    intro t ht
    have ht_nhds : I ∈ 𝓝 t := hI_open.mem_nhds ht
    have hγ_at : HasDerivAt γ (deriv γ t) t :=
      ((hγ_cd.contDiffAt ht_nhds).differentiableAt one_ne_zero).hasDerivAt
    let x₀ := γ t
    have hx₀V : x₀ ∈ V := hγ_mem ht
    have hgx₀ : g x₀ ≠ 0 := hg0 x₀ (hVU hx₀V)
    let X := {y ∈ V | w y = w x₀}
    have hX_man : IsEuclideanSubmanifold 1 (n - 1) X := hman (w x₀)
    have hX_orth : ∀ v ∈ euclideanTangentSpace X x₀, ⟪g x₀, v⟫ = 0 :=
      isNormalVectorField_iff.1 (hnorm (w x₀)) x₀ ⟨hx₀V, rfl⟩
    have hle_orth : euclideanTangentSpace X x₀ ≤ (ℝ ∙ g x₀)ᗮ := fun v hv ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hX_orth v hv)
    have hdim_eq : Module.finrank ℝ (euclideanTangentSpace X x₀) =
        Module.finrank ℝ (ℝ ∙ g x₀)ᗮ := by
      have h1 : Module.finrank ℝ (euclideanTangentSpace X x₀) = n - 1 :=
        hX_man.finrank_euclideanTangentSpace le_rfl ⟨hx₀V, rfl⟩
      have h2 : Module.finrank ℝ (ℝ ∙ g x₀) + Module.finrank ℝ (ℝ ∙ g x₀)ᗮ = n := by
        rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
      have h3 : Module.finrank ℝ (ℝ ∙ g x₀) = 1 := finrank_span_singleton hgx₀
      omega
    have htan_eq : euclideanTangentSpace X x₀ = (ℝ ∙ g x₀)ᗮ :=
      Submodule.eq_of_le_of_finrank_eq hle_orth hdim_eq
    have hv_mem : deriv γ t ∈ euclideanTangentSpace X x₀ := by
      rw [htan_eq]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hγ_orth t ht)
    obtain ⟨ε, c, hε, hc_cd, hc_maps, hc0, hc_deriv⟩ :=
      exists_c1_curve_of_mem_euclideanTangentSpace hX_man ⟨hx₀V, rfl⟩ hv_mem
    have hc_at : HasDerivAt c (deriv γ t) 0 := by
      rw [← hc_deriv]
      exact ((hc_cd.contDiffAt (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)).differentiableAt
        one_ne_zero).hasDerivAt
    obtain ⟨L, N, hN_within, hLN⟩ := hLip hx₀V
    have hN : N ∈ 𝓝 x₀ := nhdsWithin_eq_nhds.2 (hw.isOpen.mem_nhds hx₀V) ▸ hN_within
    have hγ_cont : ContinuousAt γ t := hγ_at.continuousAt
    have hc_cont : ContinuousAt c 0 := hc_at.continuousAt
    have hev_γ : ∀ᶠ s in 𝓝 (0 : ℝ), γ (t + s) ∈ N := by
      have hshift : Tendsto (fun s : ℝ ↦ t + s) (𝓝 0) (𝓝 t) := by
        have hc : ContinuousAt (fun s : ℝ ↦ t + s) 0 :=
          ((hasDerivAt_const (0 : ℝ) t).fun_add (hasDerivAt_id' (0 : ℝ))).continuousAt
        convert hc.tendsto
        exact (add_zero t).symm
      exact (hγ_cont.tendsto.comp hshift).eventually hN
    have hev_c : ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ N :=
      hc_cont.tendsto.eventually (by simpa [hc0] using hN)
    have hev_s : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Ioo (-ε) ε :=
      Ioo_mem_nhds (neg_lt_zero.2 hε) hε
    have hdiff0 : HasDerivAt (fun s : ℝ ↦ γ (t + s) - c s) 0 0 := by
      have hg : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 :=
        ((hasDerivAt_const (0 : ℝ) t).fun_add (hasDerivAt_id' (0 : ℝ))).congr_deriv (zero_add 1)
      have h1 : HasDerivAt (fun s : ℝ ↦ γ (t + s)) (deriv γ t) 0 :=
        (hγ_at.scomp_of_eq 0 hg (add_zero _).symm).congr_deriv (one_smul _ _)
      exact (h1.fun_sub hc_at).congr_deriv (sub_self _)
    have ho_diff : (fun s : ℝ ↦ γ (t + s) - c s) =o[𝓝 (0 : ℝ)] (fun s : ℝ ↦ s) := by
      simpa [hc0, x₀] using hdiff0.isLittleO
    have hbound :
        ∀ᶠ s in 𝓝 (0 : ℝ), ‖w (γ (t + s)) - w (γ t)‖ ≤ (L : ℝ) * ‖γ (t + s) - c s‖ := by
      filter_upwards [hev_γ, hev_c, hev_s] with s hsγ hsc hsε
      have hwc : w (c s) = w x₀ := (hc_maps hsε).2
      rw [show γ t = x₀ from rfl, ← hwc, Real.norm_eq_abs, ← Real.dist_eq]
      exact hLN.dist_le_mul _ hsγ _ hsc
    have ho_w : (fun s : ℝ ↦ w (γ (t + s)) - w (γ t)) =o[𝓝 (0 : ℝ)] (fun s : ℝ ↦ s) :=
      (Asymptotics.IsBigO.of_bound (L : ℝ) hbound).trans_isLittleO ho_diff
    have hw_shift : HasDerivAt (fun s : ℝ ↦ w (γ (t + s))) 0 0 := by
      rw [hasDerivAt_iff_isLittleO]
      simpa using ho_w
    have hw_at : HasDerivAt (fun s : ℝ ↦ w (γ s)) 0 t := by
      have hg : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id' t).sub_const t
      have h : HasDerivAt (fun s : ℝ ↦ w (γ (t + (s - t)))) 0 t :=
        (hw_shift.scomp_of_eq t hg (sub_self t).symm).congr_deriv (one_smul _ _)
      exact h.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; rw [add_sub_cancel])
    exact hw_at
  exact hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
    (fun t ht ↦ (hderiv0 t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv0 t ht).deriv) ht₁ ht₂

end Helpers

/-! ### 1. Appendix A.1: Debreu's Counterexample -/

section DebreuCounterexample

/-- Debreu's `C^1` vector field (`LI4.tex` lines 668-671):
`g(x₁, x₂) = (x₂^2 / √(1 + x₂^4), 1 / √(1 + x₂^4))` for `x₂ ≥ 0`, and `(0, 1)` for `x₂ < 0`. -/
def debreuField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if 0 ≤ x 1 then
    WithLp.toLp 2 ![x 1 ^ 2 / √(1 + x 1 ^ 4), 1 / √(1 + x 1 ^ 4)]
  else
    WithLp.toLp 2 ![0, 1]

/-- Unfolding formula for `TotalDiffEq.debreuField`. -/
theorem debreuField_def (x : EuclideanSpace ℝ (Fin 2)) :
    debreuField x =
      if 0 ≤ x 1 then
        WithLp.toLp 2 ![x 1 ^ 2 / √(1 + x 1 ^ 4), 1 / √(1 + x 1 ^ 4)]
      else
        WithLp.toLp 2 ![0, 1] := by
  rfl

@[simp, grind =]
theorem debreuField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    debreuField x 0 = if 0 ≤ x 1 then x 1 ^ 2 / √(1 + x 1 ^ 4) else 0 := by
  rw [debreuField_def]
  split_ifs <;> rfl

@[simp, grind =]
theorem debreuField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    debreuField x 1 = if 0 ≤ x 1 then 1 / √(1 + x 1 ^ 4) else 1 := by
  rw [debreuField_def]
  split_ifs <;> rfl

/-- Debreu's `C^1` normal solution (`LI4.tex` lines 673-676):
`u(x₁, x₂) = x₂ / (1 - x₁ x₂)` for `x₂ ≥ 0`, and `x₂` for `x₂ < 0`. -/
def debreuSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ x 1 then x 1 / (1 - x 0 * x 1) else x 1

/-- Unfolding formula for `TotalDiffEq.debreuSol`. -/
theorem debreuSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    debreuSol x = if 0 ≤ x 1 then x 1 / (1 - x 0 * x 1) else x 1 := by
  rfl

@[simp, grind =]
theorem debreuSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    debreuSol x = if 0 ≤ x 1 then x 1 / (1 - x 0 * x 1) else x 1 := by
  rfl

/-- Natural domain `V₀ = {x | x₁ x₂ < 1}` of `debreuSol` around `0`. -/
def debreuDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 * x 1 < 1}

/-- Unfolding formula for `TotalDiffEq.debreuDomain`. -/
theorem debreuDomain_def :
    debreuDomain = {x : EuclideanSpace ℝ (Fin 2) | x 0 * x 1 < 1} := by
  rfl

@[simp, grind =]
theorem mem_debreuDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ debreuDomain ↔ x 0 * x 1 < 1 := by
  rfl

private theorem hasDerivAt_piecewise_zero {f fPos fNeg dfPos dfNeg : ℝ → ℝ}
    (hf_nonneg : ∀ y, 0 ≤ y → f y = fPos y) (hf_neg : ∀ y, y < 0 → f y = fNeg y)
    (h0_eq : fPos 0 = fNeg 0) (hd0_eq : dfPos 0 = dfNeg 0)
    (hdPos : ∀ y, HasDerivAt fPos (dfPos y) y)
    (hdNeg : ∀ y, HasDerivAt fNeg (dfNeg y) y) :
    ∀ y, HasDerivAt f (if 0 ≤ y then dfPos y else dfNeg y) y := by
  intro y
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · simp only [not_le.2 hy_neg, ↓reduceIte]
    refine (hdNeg y).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy_neg] with z hz
    exact hf_neg z hz
  · simp only [le_rfl, ↓reduceIte]
    have h1 : HasDerivWithinAt f (dfPos 0) (Ici 0) 0 :=
      (hdPos 0).hasDerivWithinAt.congr (fun z hz ↦ hf_nonneg z hz) (hf_nonneg 0 le_rfl)
    have h2 : HasDerivWithinAt f (dfPos 0) (Iic 0) 0 := by
      rw [hd0_eq]
      refine (hdNeg 0).hasDerivWithinAt.congr (fun z hz ↦ ?_) ?_
      · rcases eq_or_lt_of_le hz with rfl | hz'
        · rw [hf_nonneg 0 le_rfl, h0_eq]
        · exact hf_neg z hz'
      · rw [hf_nonneg 0 le_rfl, h0_eq]
    have hunion : Ici (0 : ℝ) ∪ Iic 0 = univ := by ext x; simp
    simpa [hunion, hasDerivWithinAt_univ] using h1.union h2
  · simp only [hy_pos.le, ↓reduceIte]
    refine (hdPos y).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy_pos] with z hz
    exact hf_nonneg z hz.le

private theorem contDiff_piecewise_zero {f fPos fNeg dfPos dfNeg : ℝ → ℝ}
    (hf_nonneg : ∀ y, 0 ≤ y → f y = fPos y) (hf_neg : ∀ y, y < 0 → f y = fNeg y)
    (h0_eq : fPos 0 = fNeg 0) (hd0_eq : dfPos 0 = dfNeg 0)
    (hdPos : ∀ y, HasDerivAt fPos (dfPos y) y)
    (hdNeg : ∀ y, HasDerivAt fNeg (dfNeg y) y)
    (hcPos : Continuous dfPos) (hcNeg : Continuous dfNeg) :
    ContDiff ℝ 1 f := by
  have hd := hasDerivAt_piecewise_zero hf_nonneg hf_neg h0_eq hd0_eq hdPos hdNeg
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hd y).differentiableAt, ?_⟩
  have hderiv_eq : deriv f = fun y ↦ if 0 ≤ y then dfPos y else dfNeg y :=
    funext fun y ↦ (hd y).deriv
  rw [hderiv_eq]
  refine hcPos.if ?_ hcNeg
  intro y hy
  have hy0 : y = 0 := by
    change y ∈ frontier (Ici (0 : ℝ)) at hy
    rw [frontier_Ici] at hy
    exact mem_singleton_iff.1 hy
  subst hy0
  exact hd0_eq

private theorem hasDerivAt_one_add_pow4_sqrt (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 4)) (2 * y ^ 3 / √(1 + y ^ 4)) y := by
  have hpos : 0 < 1 + y ^ 4 := by positivity
  have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 4) (4 * y ^ 3) y := by
    simpa using ((hasDerivAt_pow 4 y).const_add (1 : ℝ))
  convert (hpoly.sqrt hpos.ne') using 1
  field_simp
  ring

/-- `debreuField` is `C^1` on all of `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_debreuField : ContDiff ℝ 1 debreuField := by
  let α : ℝ → ℝ := fun y ↦ if 0 ≤ y then y ^ 2 / √(1 + y ^ 4) else 0
  let β : ℝ → ℝ := fun y ↦ if 0 ≤ y then 1 / √(1 + y ^ 4) else 1
  have hα : ContDiff ℝ 1 α := by
    refine contDiff_piecewise_zero
      (fPos := fun y ↦ y ^ 2 / √(1 + y ^ 4)) (fNeg := fun _ ↦ 0)
      (dfPos := fun y ↦ 2 * y / √(1 + y ^ 4) ^ 3) (dfNeg := fun _ ↦ 0)
      (fun y hy ↦ by simp [α, hy]) (fun y hy ↦ by simp [α, not_le.2 hy])
      (by norm_num) (by norm_num) (fun y ↦ ?_) (fun y ↦ hasDerivAt_const y (0 : ℝ))
      ?_ continuous_const
    · have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      have hrt := hasDerivAt_one_add_pow4_sqrt y
      have hrt_ne : √(1 + y ^ 4) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      convert hsq.div hrt hrt_ne using 1
      have hsq_rt : √(1 + y ^ 4) ^ 2 = 1 + y ^ 4 := Real.sq_sqrt (by positivity)
      field_simp
      rw [hsq_rt]
      ring
    · have hrt_cont : Continuous (fun y : ℝ ↦ √(1 + y ^ 4)) := by fun_prop
      have hne : ∀ y : ℝ, √(1 + y ^ 4) ^ 3 ≠ 0 := fun y ↦
        pow_ne_zero 3 (Real.sqrt_pos.2 (by positivity)).ne'
      exact (continuous_const.mul continuous_id).div (hrt_cont.pow 3) hne
  have hβ : ContDiff ℝ 1 β := by
    refine contDiff_piecewise_zero
      (fPos := fun y ↦ 1 / √(1 + y ^ 4)) (fNeg := fun _ ↦ 1)
      (dfPos := fun y ↦ (-2) * y ^ 3 / √(1 + y ^ 4) ^ 3) (dfNeg := fun _ ↦ 0)
      (fun y hy ↦ by simp [β, hy]) (fun y hy ↦ by simp [β, not_le.2 hy])
      (by norm_num) (by norm_num) (fun y ↦ ?_) (fun y ↦ hasDerivAt_const y (1 : ℝ))
      ?_ continuous_const
    · have hrt := hasDerivAt_one_add_pow4_sqrt y
      have hrt_ne : √(1 + y ^ 4) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      convert (hasDerivAt_const y (1 : ℝ)).div hrt hrt_ne using 1
      have hsq_rt : √(1 + y ^ 4) ^ 2 = 1 + y ^ 4 := Real.sq_sqrt (by positivity)
      field_simp
      rw [hsq_rt]
      ring
    · have hrt_cont : Continuous (fun y : ℝ ↦ √(1 + y ^ 4)) := by fun_prop
      have hne : ∀ y : ℝ, √(1 + y ^ 4) ^ 3 ≠ 0 := fun y ↦
        pow_ne_zero 3 (Real.sqrt_pos.2 (by positivity)).ne'
      exact (continuous_const.mul (continuous_id.pow 3)).div (hrt_cont.pow 3) hne
  have hcoord1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hαx : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ α (x 1)) := hα.comp hcoord1
  have hβx : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ β (x 1)) := hβ.comp hcoord1
  have heq : debreuField = fun x ↦ vec2 (α (x 1)) (β (x 1)) := by
    funext x
    apply ext_vec2 <;> simp [α, β]
  rw [heq, ← contDiffOn_univ]
  exact contDiffOn_vec2 hαx.contDiffOn hβx.contDiffOn

/-- `debreuField` is nowhere vanishing on `ℝ^2`. -/
theorem debreuField_ne_zero (x : EuclideanSpace ℝ (Fin 2)) :
    debreuField x ≠ 0 := by
  intro h0
  have h1 : debreuField x 1 = 0 := congrArg (fun v ↦ v 1) h0
  rw [debreuField_apply_one] at h1
  split_ifs at h1 with hy
  · have hpos : 0 < 1 / √(1 + x 1 ^ 4) := by positivity
    linarith
  · exact one_ne_zero h1

/-- `debreuField` satisfies Jacobi's integrability condition on `ℝ^2`. -/
theorem satisfiesJacobi_debreuField : SatisfiesJacobi univ debreuField :=
  satisfiesJacobi_of_le_two (by decide) univ debreuField

private theorem hasFDerivAt_debreuSol {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ debreuDomain) :
    HasFDerivAt debreuSol
      ((if 0 ≤ x 1 then x 1 ^ 2 / (1 - x 0 * x 1) ^ 2 else 0) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (if 0 ≤ x 1 then 1 / (1 - x 0 * x 1) ^ 2 else 1) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hden_pos : 0 < 1 - x 0 * x 1 := sub_pos.2 hx
  rcases lt_trichotomy (x 1) 0 with hy_neg | hy_zero | hy_pos
  · simp only [not_le.2 hy_neg, ↓reduceIte, zero_smul, one_smul, zero_add]
    refine (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 1 < 0} :=
      isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const
    filter_upwards [hopen.mem_nhds hy_neg] with z hz
    simp [debreuSol_apply, not_le.2 hz]
  · have hdebreu_x : debreuSol x = 0 := by simp [debreuSol_apply, hy_zero]
    simp only [hy_zero, le_rfl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero, one_pow, div_one, zero_smul, one_smul, zero_add]
    rw [hasFDerivAt_iff_isLittleO]
    have hball : ∀ᶠ z in 𝓝 x, |z 0 - x 0| ≤ 1 ∧ |z 1| * (|x 0| + 1) ≤ 1 / 2 := by
      have hc0 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0 - x 0|) x :=
        ((PiLp.continuous_apply 2 _ 0).sub continuous_const).abs.continuousAt
      have hc1 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 1| * (|x 0| + 1)) x :=
        ((PiLp.continuous_apply 2 _ 1).abs.mul continuous_const).continuousAt
      have h0 : ∀ᶠ z in 𝓝 x, |z 0 - x 0| ≤ 1 :=
        hc0.preimage_mem_nhds (Iic_mem_nhds (by simp : |x 0 - x 0| < 1))
      have h1 : ∀ᶠ z in 𝓝 x, |z 1| * (|x 0| + 1) ≤ 1 / 2 :=
        hc1.preimage_mem_nhds
          (Iic_mem_nhds (by simp [hy_zero] : |x 1| * (|x 0| + 1) < 1 / 2))
      exact h0.and h1
    refine (Asymptotics.IsBigO.of_bound (2 * (|x 0| + 1)) ?_).trans_isLittleO
      (((Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto
        (tendsto_norm_sub_self x)).of_norm_right)
    filter_upwards [hball] with z ⟨hz0, hz1⟩
    have hz0_bound : |z 0| ≤ |x 0| + 1 := by
      have := abs_add_le (z 0 - x 0) (x 0)
      simp only [sub_add_cancel] at this
      linarith
    have hz1_norm : |z 1| ≤ ‖z - x‖ := by
      simpa [hy_zero] using PiLp.norm_apply_le (z - x) (1 : Fin 2)
    have hprod_le : |z 0 * z 1| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hz0_bound (abs_nonneg _)).trans
        (by simpa [mul_comm] using hz1)
    have hden_ge : 1 / 2 ≤ 1 - z 0 * z 1 := by linarith [(abs_le.1 hprod_le).2]
    rw [hdebreu_x]
    simp only [debreuSol_apply, PiLp.sub_apply, hy_zero, sub_zero,
      EuclideanSpace.coe_proj, Function.comp_apply, Real.norm_eq_abs]
    split_ifs with hz_nonneg
    · have heq : z 1 / (1 - z 0 * z 1) - z 1 = z 0 * z 1 ^ 2 / (1 - z 0 * z 1) := by
        have hne : 1 - z 0 * z 1 ≠ 0 := by linarith
        have hne' : 1 - z 1 * z 0 ≠ 0 := by linarith
        field_simp [hne, hne']
        ring
      rw [heq, abs_div, abs_of_pos (by linarith : 0 < 1 - z 0 * z 1), abs_mul, abs_sq,
        abs_of_nonneg (sq_nonneg ‖z - x‖)]
      have hnum : |z 0| * |z 1| ^ 2 ≤ (|x 0| + 1) * ‖z - x‖ ^ 2 :=
        mul_le_mul hz0_bound
          (sq_le_sq.2 (by simpa [abs_of_nonneg (norm_nonneg _)] using hz1_norm))
          (sq_nonneg _) (by positivity)
      calc |z 0| * z 1 ^ 2 / (1 - z 0 * z 1)
          = |z 0| * |z 1| ^ 2 / (1 - z 0 * z 1) := by rw [sq_abs (z 1)]
        _ ≤ ((|x 0| + 1) * ‖z - x‖ ^ 2) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hden_ge
        _ = 2 * (|x 0| + 1) * ‖z - x‖ ^ 2 := by ring
    · simp only [sub_self, abs_zero]
      positivity
  · simp only [hy_pos.le, ↓reduceIte]
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < z 1 ∧ z 0 * z 1 < 1} :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isOpen_lt ((PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 1))
          continuous_const)
    have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hden_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 - z 0 * z 1)
        (-(x 1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          x 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
      convert (hasFDerivAt_const (1 : ℝ) x).fun_sub (hp0.fun_mul hp1) using 1
      ext v
      simp
      ring
    have hinv_fd := (hasDerivAt_inv hden_pos.ne').comp_hasFDerivAt x hden_fd
    have hmul_fd := hp1.mul hinv_fd
    have hquot : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 / (1 - z 0 * z 1))
        ((x 1 ^ 2 / (1 - x 0 * x 1) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (1 / (1 - x 0 * x 1) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
      refine (hmul_fd.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)).congr_fderiv ?_
      · simp [div_eq_mul_inv]
      · ext v
        simp only [add_apply, smul_apply, neg_apply, EuclideanSpace.coe_proj, smul_eq_mul,
          Function.comp_apply]
        have hne : 1 - x 0 * x 1 ≠ 0 := hden_pos.ne'
        field_simp [hne]
        ring
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨hy_pos, hx⟩] with z hz
    simp [debreuSol_apply, hz.1.le]

/-- `debreuSol` is `C^1` on `debreuDomain` (`LI4.tex` line 677). -/
theorem contDiffOn_debreuSol : ContDiffOn ℝ 1 debreuSol debreuDomain := by
  have hdom_open : IsOpen debreuDomain :=
    isOpen_lt ((PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 1)) continuous_const
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hdom_open]
  refine ⟨fun x hx ↦ (hasFDerivAt_debreuSol hx).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by decide), contDiffOn_zero.2 ?_⟩
  have hfderiv_eq : EqOn (fderiv ℝ debreuSol)
      (fun x ↦ (if 0 ≤ x 1 then x 1 ^ 2 / (1 - x 0 * x 1) ^ 2 else 0) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (if 0 ≤ x 1 then 1 / (1 - x 0 * x 1) ^ 2 else 1) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) debreuDomain :=
    fun x hx ↦ (hasFDerivAt_debreuSol hx).fderiv
  refine ContinuousOn.congr ?_ hfderiv_eq
  have hfr_sub : frontier {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} ⊆ {z | z 1 = 0} := by
    have heq : {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} =
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ⁻¹' Ici 0 := rfl
    rw [heq]
    exact ((PiLp.continuous_apply 2 _ 1).frontier_preimage_subset (Ici 0)).trans
      (by rw [frontier_Ici]; rfl)
  have hc0 : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        if 0 ≤ x 1 then x 1 ^ 2 / (1 - x 0 * x 1) ^ 2 else 0) debreuDomain := by
    have hnum0 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2 / (1 - x 0 * x 1) ^ 2)
        debreuDomain :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
        pow_ne_zero 2 (sub_pos.2 hx).ne'
    refine ContinuousOn.if (fun x hx ↦ ?_) (hnum0.mono inter_subset_left) continuousOn_const
    have hx1 : x 1 = 0 := hfr_sub hx.2
    simp [hx1]
  have hc1 : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        if 0 ≤ x 1 then 1 / (1 - x 0 * x 1) ^ 2 else 1) debreuDomain := by
    have hnum1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 / (1 - x 0 * x 1) ^ 2)
        debreuDomain :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun x hx ↦
        pow_ne_zero 2 (sub_pos.2 hx).ne'
    refine ContinuousOn.if (fun x hx ↦ ?_) (hnum1.mono inter_subset_left) continuousOn_const
    have hx1 : x 1 = 0 := hfr_sub hx.2
    simp [hx1]
  exact (hc0.smul continuousOn_const).add (hc1.smul continuousOn_const)

/-- `debreuSol` is a `C^1` regular solution to the total differential equation for `debreuField`
on `debreuDomain` around `0` (`LI4.tex` lines 673-677). -/
theorem isRegularSolutionAround_zero_debreuSol :
    IsRegularSolutionAround univ debreuField 0 debreuDomain debreuSol := by
  have hdom_open : IsOpen debreuDomain :=
    isOpen_lt ((PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 1)) continuous_const
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ debreuDomain := by simp
  let lam : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    if 0 ≤ x 1 then √(1 + x 1 ^ 4) / (1 - x 0 * x 1) ^ 2 else 1
  have hlam_cont : ContinuousOn lam debreuDomain := by
    have hcont_pos : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ √(1 + x 1 ^ 4) / (1 - x 0 * x 1) ^ 2)
        debreuDomain := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
      exact pow_ne_zero 2 (sub_pos.2 hx).ne'
    refine ContinuousOn.if (fun x hx ↦ ?_) (hcont_pos.mono inter_subset_left) continuousOn_const
    have hfr : frontier {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} ⊆ {z | z 1 = 0} := by
      have heq : {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} =
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ⁻¹' Ici 0 := rfl
      rw [heq]
      exact ((PiLp.continuous_apply 2 _ 1).frontier_preimage_subset (Ici 0)).trans
        (by rw [frontier_Ici]; rfl)
    have hx1 : x 1 = 0 := hfr hx.2
    simp [hx1]
  have hlam_pos : ∀ x ∈ debreuDomain, 0 < lam x := by
    intro x hx
    simp only [lam]
    split_ifs with hx1
    · have hden : 0 < 1 - x 0 * x 1 := sub_pos.2 hx
      positivity
    · exact zero_lt_one
  have hu_cd : ContDiffOn ℝ 1 debreuSol debreuDomain := contDiffOn_debreuSol
  have hgrad_eq : ∀ x ∈ debreuDomain, gradient debreuSol x = lam x • debreuField x := by
    intro x hx
    have hfd := (hasFDerivAt_debreuSol hx).fderiv
    apply ext_vec2
    · rw [gradient_apply_eq_fderiv_eVec, hfd]
      simp only [lam, debreuField_apply_zero, PiLp.smul_apply, smul_eq_mul, add_apply,
        smul_apply, EuclideanSpace.coe_proj, eVec_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
        mul_zero, add_zero, mul_one]
      split_ifs with hx1
      · have hrt_ne : √(1 + x 1 ^ 4) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        have hden_ne : 1 - x 0 * x 1 ≠ 0 := (sub_pos.2 hx).ne'
        field_simp
      · ring
    · rw [gradient_apply_eq_fderiv_eVec, hfd]
      simp only [lam, debreuField_apply_one, PiLp.smul_apply, smul_eq_mul, add_apply,
        smul_apply, EuclideanSpace.coe_proj, eVec_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
        mul_zero, zero_add, mul_one]
      split_ifs with hx1
      · have hrt_ne : √(1 + x 1 ^ 4) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        have hden_ne : 1 - x 0 * x 1 ≠ 0 := (sub_pos.2 hx).ne'
        field_simp
      · ring
  have hnorm : IsNormalSolution univ debreuField debreuDomain debreuSol := by
    refine isNormalSolution_of_isClassicalTDESolution (lam := lam) ?_
    rw [isClassicalTDESolution_iff]
    exact ⟨hdom_open, subset_univ _, hu_cd, hlam_cont,
      fun x hx ↦ by
        rw [hgrad_eq x hx]; exact smul_ne_zero (hlam_pos x hx).ne' (debreuField_ne_zero x),
      fun x hx ↦ (hlam_pos x hx).ne', hgrad_eq⟩
  have hconn : IsConnected debreuDomain := by
    refine (StarConvex.isPathConnected (a := 0) ?_ h0_mem).isConnected
    intro x hx a b ha hb hab
    simp only [mem_debreuDomain_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, mul_zero, zero_add] at hx ⊢
    have hb_le : b ^ 2 ≤ 1 := by
      have : b ≤ 1 := by linarith
      nlinarith
    rcases le_or_gt (x 0 * x 1) 0 with hle | hpos
    · have : (b * x 0) * (b * x 1) = b ^ 2 * (x 0 * x 1) := by ring
      nlinarith [sq_nonneg b]
    · have : (b * x 0) * (b * x 1) = b ^ 2 * (x 0 * x 1) := by ring
      nlinarith
  refine isRegularSolutionAround_iff.2 ⟨h0_mem, isRegularSolution_iff.2 ⟨hnorm, hconn, ?_⟩⟩
  intro x hx
  have hx_inner : 0 < ⟪gradient debreuSol x, debreuField x⟫ := by
    rw [hgrad_eq x hx, real_inner_smul_left]
    exact mul_pos (hlam_pos x hx) (real_inner_self_pos.2 (debreuField_ne_zero x))
  have hline_cont : Continuous (fun t : ℝ ↦ x + t • debreuField x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hgrad_cont : ContinuousOn (gradient debreuSol) debreuDomain := fun _ hx' ↦
    ((hu_cd.contDiffAt (hdom_open.mem_nhds hx')).gradient_right
      (show (0 : ℕ∞ω) + 1 ≤ 1 from le_rfl)).continuousAt.continuousWithinAt
  have hinner_cont : ContinuousAt
      (fun t : ℝ ↦ ⟪gradient debreuSol (x + t • debreuField x), debreuField x⟫) 0 := by
    have h1 : ContinuousWithinAt
        (fun t : ℝ ↦ ⟪gradient debreuSol (x + t • debreuField x), debreuField x⟫)
        ((fun t : ℝ ↦ x + t • debreuField x) ⁻¹' debreuDomain) 0 :=
      (hgrad_cont.comp hline_cont.continuousOn (mapsTo_preimage _ _)).inner continuousOn_const 0
        (by simpa using hx)
    exact h1.continuousAt (hline_cont.continuousAt.preimage_mem_nhds
      (hdom_open.mem_nhds (by simpa using hx)))
  have hev_mem : ∀ᶠ t : ℝ in 𝓝 0, x + t • debreuField x ∈ debreuDomain :=
    hline_cont.continuousAt.preimage_mem_nhds (hdom_open.mem_nhds (by simpa using hx))
  have hev_pos : ∀ᶠ t : ℝ in 𝓝 0,
      0 < ⟪gradient debreuSol (x + t • debreuField x), debreuField x⟫ :=
    hinner_cont.eventually (Ioi_mem_nhds (by simpa using hx_inner))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hev_mem.and hev_pos)
  refine ⟨δ, hδ, strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ) ?_ ?_⟩
  · refine hu_cd.continuousOn.comp hline_cont.continuousOn fun t ht ↦ ?_
    exact (hball (by simpa [Real.dist_eq, abs_lt] using ht)).1
  · intro t ht
    rw [interior_Ioo] at ht
    obtain ⟨ht_mem, ht_pos⟩ := hball (by simpa [Real.dist_eq, abs_lt] using ht)
    have hu_at : DifferentiableAt ℝ debreuSol (x + t • debreuField x) :=
      (hu_cd.contDiffAt (hdom_open.mem_nhds ht_mem)).differentiableAt one_ne_zero
    have hl_at : HasDerivAt (fun s : ℝ ↦ x + s • debreuField x) (debreuField x) t := by
      simpa using ((hasDerivAt_id t).smul_const (debreuField x)).const_add x
    have hcomp := (hu_at.hasFDerivAt.comp_hasDerivAt t hl_at).deriv
    rw [← inner_gradient_left] at hcomp
    change deriv (fun s : ℝ ↦ debreuSol (x + s • debreuField x)) t = _ at hcomp
    rwa [hcomp]

/-- Debreu's counterexample (`LI4.tex` lines 677-682): there exists no `C^2` normal solution `v`
around `0` to the total differential equation for `debreuField`. -/
theorem not_exists_contDiffOn_two_isNormalSolutionAround_debreuField :
    ¬ ∃ (V : Set (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsNormalSolutionAround univ debreuField 0 V v ∧ ContDiffOn ℝ 2 v V := by
  rintro ⟨V, v, ⟨h0V, hv_norm⟩, hv_cd2⟩
  obtain ⟨r₀, hr₀, hbox_sub⟩ := exists_closedBox_subset_of_isOpen hv_norm.isOpen h0V
  let ε : ℝ := min r₀ (1 / 2)
  have hε : 0 < ε := lt_min hr₀ (by norm_num)
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  let W : Set (EuclideanSpace ℝ (Fin 2)) := openBox 0 ε
  have hW_open : IsOpen W := isOpen_openBox 0 ε
  have hWV : W ⊆ V := (openBox_subset_closedBox 0 ε).trans
    ((closedBox_subset_closedBox (min_le_left _ _)).trans hbox_sub)
  have hW_dom : W ⊆ debreuDomain := by
    intro x hx
    rw [mem_debreuDomain_iff]
    have hx0 : |x 0| < 1 / 2 := by
      have := mem_openBox_iff.1 hx 0
      simp only [PiLp.zero_apply, zero_sub, zero_add, mem_Ioo] at this
      rw [abs_lt]
      constructor <;> linarith
    have hx1 : |x 1| < 1 / 2 := by
      have := mem_openBox_iff.1 hx 1
      simp only [PiLp.zero_apply, zero_sub, zero_add, mem_Ioo] at this
      rw [abs_lt]
      constructor <;> linarith
    have hmul : |x 0 * x 1| ≤ 1 / 4 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    linarith [(abs_le.1 hmul).2]
  have hvW : IsNormalSolution univ debreuField W v := hv_norm.restrict_isOpen hW_open hWV
  have hvW_cd2 : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) v W := by
    convert hv_cd2.mono hWV using 1
    norm_num
  obtain ⟨μ, hμ_cd, hμ_ne, hgrad_v⟩ := exists_contDiffOn_multiplier_of_isNormalSolution
    contDiff_debreuField.contDiffOn (fun x _ ↦ debreuField_ne_zero x) hvW hvW_cd2
  let φ : ℝ → ℝ := fun c ↦ v (vec2 0 c)
  have haxis_maps : MapsTo (fun c : ℝ ↦ vec2 0 c) (Ioo (-ε) ε) W := by
    intro c hc i
    fin_cases i
    · change 0 ∈ Ioo (0 - ε) (0 + ε)
      exact ⟨by linarith, by linarith⟩
    · change c ∈ Ioo (0 - ε) (0 + ε)
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have haxis_cd : ContDiff ℝ 2 (fun c : ℝ ↦ vec2 0 c) := by
    rw [← contDiffOn_univ]
    exact contDiffOn_vec2 contDiffOn_const contDiffOn_id
  have hφ_cd2 : ContDiffOn ℝ 2 φ (Ioo (-ε) ε) :=
    (hv_cd2.mono hWV).comp haxis_cd.contDiffOn haxis_maps
  have hφ_deriv_ne : ∀ c ∈ Ioo (-ε) ε, deriv φ c ≠ 0 := by
    intro c hc
    have hcW : vec2 0 c ∈ W := haxis_maps hc
    have hv_at : DifferentiableAt ℝ v (vec2 0 c) :=
      ((hv_cd2.mono hWV).contDiffAt (hW_open.mem_nhds hcW)).differentiableAt (by decide)
    have hline : HasDerivAt (fun t : ℝ ↦ vec2 0 t) (eVec 1) c := by
      have h1 : HasDerivAt (fun t : ℝ ↦ vec2 0 0 + t • eVec 1) (eVec 1) c := by
        simpa using ((hasDerivAt_id c).smul_const (eVec (n := 2) 1)).const_add (vec2 0 0)
      convert h1 using 1
      ext t
      rw [add_smul_eVec1]
      simp
    have hcomp := (hv_at.hasFDerivAt.comp_hasDerivAt c hline).deriv
    rw [← inner_gradient_left, inner_eVec_right, hgrad_v (vec2 0 c) hcW] at hcomp
    change deriv φ c = μ (vec2 0 c) * debreuField (vec2 0 c) 1 at hcomp
    rw [hcomp]
    refine mul_ne_zero (hμ_ne (vec2 0 c) hcW) ?_
    rw [debreuField_apply_one, vec2_apply_one]
    split_ifs <;> positivity
  let δ : ℝ := ε / 2
  have hδ_eq : δ = ε / 2 := rfl
  have hδ : 0 < δ := half_pos hε
  have hδ_le : δ ≤ 1 / 4 := by simp only [δ]; linarith
  have hv_comp : ∀ x ∈ openBox 0 δ, v x = φ (debreuSol x) := by
    intro x hx
    have hx0 : |x 0| < δ := by
      have := mem_openBox_iff.1 hx 0
      simp only [PiLp.zero_apply, zero_sub, zero_add, mem_Ioo] at this
      exact abs_lt.2 this
    have hx1 : |x 1| < δ := by
      have := mem_openBox_iff.1 hx 1
      simp only [PiLp.zero_apply, zero_sub, zero_add, mem_Ioo] at this
      exact abs_lt.2 this
    have hx0_le : |x 0| ≤ 1 / 4 := hx0.le.trans hδ_le
    have hx1_le : |x 1| ≤ 1 / 4 := hx1.le.trans hδ_le
    rcases le_or_gt 0 (x 1) with hx1_nonneg | hx1_neg
    · let c : ℝ := x 1 / (1 - x 0 * x 1)
      have hc_eq : debreuSol x = c := by simp [debreuSol_apply, hx1_nonneg, c]
      have hprod : |x 0 * x 1| ≤ 1 / 16 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
      have hden_ge : 3 / 4 ≤ 1 - x 0 * x 1 := by linarith [(abs_le.1 hprod).2]
      have hc_nonneg : 0 ≤ c := div_nonneg hx1_nonneg (by linarith)
      have hc_lt : c < 2 * ε / 3 := by
        have hx1_lt : x 1 < δ := (abs_lt.1 hx1).2
        calc x 1 / (1 - x 0 * x 1) ≤ x 1 / (3 / 4) :=
              div_le_div_of_nonneg_left hx1_nonneg (by norm_num) hden_ge
          _ < δ / (3 / 4) := div_lt_div_of_pos_right hx1_lt (by norm_num)
          _ = 2 * ε / 3 := by simp [δ]; ring
      have hc_lt_third : c < 1 / 3 := by linarith
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2 t (c / (1 + c * t))
      have hγ_den : ∀ t ∈ Ioo (-δ) δ, 3 / 4 ≤ 1 + c * t := by
        intro t ht
        have ht_abs : |t| < δ := abs_lt.2 ht
        have ht_le : |t| ≤ 1 / 4 := ht_abs.le.trans hδ_le
        have hct : |c * t| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_nonneg hc_nonneg]
          nlinarith [abs_nonneg t]
        linarith [(abs_le.1 hct).1]
      have hγ_maps : MapsTo γ (Ioo (-δ) δ) W := by
        intro t ht i
        fin_cases i
        · change t ∈ Ioo (0 - ε) (0 + ε)
          rw [zero_sub, zero_add]
          exact ⟨by linarith [ht.1, hδ_eq], by linarith [ht.2, hδ_eq]⟩
        · change c / (1 + c * t) ∈ Ioo (0 - ε) (0 + ε)
          have hd := hγ_den t ht
          have hnonneg : 0 ≤ c / (1 + c * t) := div_nonneg hc_nonneg (by linarith)
          rw [zero_sub, zero_add]
          refine ⟨by linarith, ?_⟩
          calc c / (1 + c * t) ≤ (2 * ε / 3) / (3 / 4) :=
                div_le_div₀ (by positivity) hc_lt.le (by norm_num) hd
            _ < ε := by linarith
      have hγ_cd : ContDiffOn ℝ 1 γ (Ioo (-δ) δ) := by
        refine contDiffOn_vec2 contDiffOn_id ?_
        refine ContDiffOn.div contDiffOn_const (contDiffOn_const.add (contDiffOn_const.mul
          contDiffOn_id)) fun t ht ↦ by linarith [hγ_den t ht]
      have hγ_orth : ∀ t ∈ Ioo (-δ) δ, ⟪debreuField (γ t), deriv γ t⟫ = 0 := by
        intro t ht
        have hd := hγ_den t ht
        have hden_ne : 1 + c * t ≠ 0 := by linarith
        have h2_nonneg : 0 ≤ c / (1 + c * t) := div_nonneg hc_nonneg (by linarith)
        have hder2 : HasDerivAt (fun s : ℝ ↦ c / (1 + c * s)) (-c ^ 2 / (1 + c * t) ^ 2) t := by
          have h1 := (hasDerivAt_const t c).fun_div
            ((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul c)) hden_ne
          convert h1 using 1
          ring
        have hder_γ : HasDerivAt γ (vec2 1 (-c ^ 2 / (1 + c * t) ^ 2)) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℝ) • eVec 0 + (c / (1 + c * s)) • eVec 1)
              ((1 : ℝ) • eVec 0 + (-c ^ 2 / (1 + c * t) ^ 2) • eVec 1) t :=
            ((hasDerivAt_id t).smul_const (eVec (n := 2) 0)).add
              (hder2.smul_const (eVec (n := 2) 1))
          convert h1 using 1
          · funext s
            apply ext_vec2 <;> simp [γ]
          · apply ext_vec2 <;> simp
        rw [hder_γ.deriv, inner_vec2]
        simp only [γ, debreuField_apply_zero, debreuField_apply_one, vec2_apply_zero,
          vec2_apply_one, h2_nonneg, ↓reduceIte]
        field_simp
        ring
      have hconst := constOn_comp_of_isNormalSolution_of_inner_deriv_eq_zero
        (fun z _ ↦ debreuField_ne_zero z) hvW isOpen_Ioo (convex_Ioo (-δ) δ) hγ_cd hγ_maps hγ_orth
      have h0_mem_I : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
      have hx0_mem_I : x 0 ∈ Ioo (-δ) δ := abs_lt.1 hx0
      have heq_pts := hconst (x 0) hx0_mem_I 0 h0_mem_I
      have hγx0 : γ (x 0) = x := by
        apply ext_vec2
        · simp [γ]
        · dsimp only [γ]
          rw [vec2_apply_one]
          have hden1 : 1 - x 0 * x 1 ≠ 0 := by linarith
          have hden1' : 1 - x 1 * x 0 ≠ 0 := by linarith
          have hc_val : 1 + c * x 0 = (1 - x 0 * x 1)⁻¹ := by
            simp only [c]
            field_simp [hden1, hden1']
            ring
          rw [hc_val]
          simp only [c, div_inv_eq_mul, div_mul_cancel₀ _ hden1]
      have hγ0 : γ 0 = vec2 0 c := by simp [γ]
      rw [hγx0, hγ0] at heq_pts
      simpa [← hc_eq, φ] using heq_pts
    · let c : ℝ := x 1
      have hc_eq : debreuSol x = c := by simp [debreuSol_apply, not_le.2 hx1_neg, c]
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2 t c
      have hγ_maps : MapsTo γ (Ioo (-δ) δ) W := by
        intro t ht i
        fin_cases i
        · change t ∈ Ioo (0 - ε) (0 + ε)
          rw [zero_sub, zero_add]
          exact ⟨by linarith [ht.1, hδ_eq], by linarith [ht.2, hδ_eq]⟩
        · change c ∈ Ioo (0 - ε) (0 + ε)
          have := abs_lt.1 hx1
          rw [zero_sub, zero_add]
          exact ⟨by linarith [hδ_eq], by linarith [hδ_eq]⟩
      have hγ_cd : ContDiffOn ℝ 1 γ (Ioo (-δ) δ) := contDiffOn_vec2 contDiffOn_id contDiffOn_const
      have hγ_orth : ∀ t ∈ Ioo (-δ) δ, ⟪debreuField (γ t), deriv γ t⟫ = 0 := by
        intro t _
        have hder_γ : HasDerivAt γ (vec2 1 0) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℝ) • eVec 0 + c • eVec 1)
              ((1 : ℝ) • eVec 0 + 0) t :=
            ((hasDerivAt_id t).smul_const (eVec (n := 2) 0)).add
              (hasDerivAt_const t (c • eVec (n := 2) 1))
          convert h1 using 1
          · funext s
            apply ext_vec2 <;> simp [γ]
          · apply ext_vec2 <;> simp
        rw [hder_γ.deriv, inner_vec2]
        have hc_neg : ¬ 0 ≤ c := not_le.2 hx1_neg
        simp [γ, hc_neg]
      have hconst := constOn_comp_of_isNormalSolution_of_inner_deriv_eq_zero
        (fun z _ ↦ debreuField_ne_zero z) hvW isOpen_Ioo (convex_Ioo (-δ) δ) hγ_cd hγ_maps hγ_orth
      have heq_pts := hconst (x 0) (abs_lt.1 hx0) 0 ⟨neg_lt_zero.2 hδ, hδ⟩
      have hγx0 : γ (x 0) = x := by apply ext_vec2 <;> simp [γ, c]
      have hγ0 : γ 0 = vec2 0 c := rfl
      rw [hγx0, hγ0] at heq_pts
      simpa [← hc_eq, φ] using heq_pts
  -- Evaluate along `y ↦ vec2 x₀ y` for `x₀ = δ / 2 > 0` and differentiate at `y = 0`
  let x₀ : ℝ := δ / 2
  have hx₀_pos : 0 < x₀ := half_pos hδ
  have hx₀_lt : x₀ < δ := half_lt_self hδ
  let ψ : ℝ → ℝ := fun y ↦ debreuSol (vec2 x₀ y)
  let ψ' : ℝ → ℝ := fun y ↦ if 0 ≤ y then 1 / (1 - x₀ * y) ^ 2 else 1
  have hψ_deriv : ∀ y ∈ Ioo (-δ) δ, HasDerivAt ψ (ψ' y) y := by
    intro y hy
    have hy_box : vec2 x₀ y ∈ openBox 0 δ := by
      intro i
      fin_cases i
      · change x₀ ∈ Ioo (0 - δ) (0 + δ)
        exact ⟨by linarith, by linarith⟩
      · change y ∈ Ioo (0 - δ) (0 + δ)
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hy_dom : vec2 x₀ y ∈ debreuDomain :=
      hW_dom (openBox_subset_openBox (c := 0) (by linarith [hδ_eq] : δ ≤ ε) hy_box)
    have hfd := hasFDerivAt_debreuSol hy_dom
    have hline : HasDerivAt (fun t : ℝ ↦ vec2 x₀ t) (eVec 1) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ vec2 x₀ 0 + t • eVec 1) (eVec 1) y := by
        simpa using ((hasDerivAt_id y).smul_const (eVec (n := 2) 1)).const_add (vec2 x₀ 0)
      convert h1 using 1
      ext t
      rw [add_smul_eVec1]
      simp
    refine (hfd.comp_hasDerivAt y hline).congr_deriv ?_
    by_cases hy0 : 0 ≤ y
    · simp [ψ', hy0, add_apply, smul_apply, eVec_apply]
    · simp [ψ', hy0, eVec_apply]
  -- On `Ioo (-δ) δ`, `ψ' y = (gradient v (vec2 x₀ y) 1) / deriv φ (ψ y)`,
  -- which is differentiable at `0`
  have hψ'_diff : DifferentiableAt ℝ ψ' 0 := by
    let num : ℝ → ℝ := fun y ↦ gradient v (vec2 x₀ y) 1
    let den : ℝ → ℝ := fun y ↦ deriv φ (ψ y)
    have hnum_diff : DifferentiableAt ℝ num 0 := by
      have hgv_cd : ContDiffOn ℝ 1 (gradient v) W := fun _ hx ↦
        ((hvW_cd2.contDiffAt (hW_open.mem_nhds hx)).gradient_right le_rfl).contDiffWithinAt
      have h0W' : vec2 x₀ 0 ∈ W := by
        intro i
        fin_cases i
        · change x₀ ∈ Ioo (0 - ε) (0 + ε)
          rw [zero_sub, zero_add]
          exact ⟨by linarith, by linarith [hx₀_lt, hδ_eq]⟩
        · change (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε)
          exact ⟨by linarith, by linarith⟩
      have hgv_at : DifferentiableAt ℝ (gradient v) (vec2 x₀ 0) :=
        (hgv_cd.contDiffAt (hW_open.mem_nhds h0W')).differentiableAt one_ne_zero
      have hline_at : DifferentiableAt ℝ (fun y : ℝ ↦ vec2 x₀ y) 0 :=
        ((contDiffOn_univ.1
          (contDiffOn_vec2 contDiffOn_const contDiffOn_id)).differentiable one_ne_zero) 0
      have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).differentiableAt.comp 0
        (hgv_at.comp 0 hline_at)
      exact (differentiableAt_pi.1 hcomp) 1
    have hden_diff : DifferentiableAt ℝ den 0 := by
      have hdφ_cd : ContDiffOn ℝ 1 (deriv φ) (Ioo (-ε) ε) :=
        hφ_cd2.deriv_of_isOpen isOpen_Ioo (by norm_num)
      have h0I : ψ 0 ∈ Ioo (-ε) ε := by simp [ψ, debreuSol_apply, hε]
      have hdφ_at : DifferentiableAt ℝ (deriv φ) (ψ 0) :=
        (hdφ_cd.contDiffAt (isOpen_Ioo.mem_nhds h0I)).differentiableAt one_ne_zero
      exact hdφ_at.comp 0 (hψ_deriv 0 ⟨neg_lt_zero.2 hδ, hδ⟩).differentiableAt
    have hden_ne : den 0 ≠ 0 := by
      have h0I : ψ 0 ∈ Ioo (-ε) ε := by simp [ψ, debreuSol_apply, hε]
      exact hφ_deriv_ne (ψ 0) h0I
    have hev_eq : ψ' =ᶠ[𝓝 0] fun y ↦ num y / den y := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with y hy
      have hy_box : vec2 x₀ y ∈ openBox 0 δ := by
        intro i
        fin_cases i
        · change x₀ ∈ Ioo (0 - δ) (0 + δ)
          exact ⟨by linarith, by linarith⟩
        · change y ∈ Ioo (0 - δ) (0 + δ)
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hyW : vec2 x₀ y ∈ W :=
        openBox_subset_openBox (c := 0) (by linarith [hδ_eq] : δ ≤ ε) hy_box
      have hψ_mem : ψ y ∈ Ioo (-ε) ε := by
        have hdom_y := hW_dom hyW
        by_cases hy0 : 0 ≤ y
        · have hy_le : |y| ≤ 1 / 4 := (abs_lt.2 hy).le.trans hδ_le
          have hx₀_le : x₀ ≤ 1 / 4 := hx₀_lt.le.trans hδ_le
          have hprod : |x₀ * y| ≤ 1 / 16 := by
            rw [abs_mul, abs_of_pos hx₀_pos]
            nlinarith [abs_nonneg y]
          have hden_ge : 3 / 4 ≤ 1 - x₀ * y := by linarith [(abs_le.1 hprod).2]
          simp only [ψ, debreuSol_apply, vec2_apply_zero, vec2_apply_one, hy0, ↓reduceIte,
            mem_Ioo]
          refine ⟨by linarith [div_nonneg hy0 (by linarith : 0 ≤ 1 - x₀ * y)], ?_⟩
          calc y / (1 - x₀ * y) ≤ y / (3 / 4) :=
                div_le_div_of_nonneg_left hy0 (by norm_num) hden_ge
            _ < δ / (3 / 4) := div_lt_div_of_pos_right hy.2 (by norm_num)
            _ < ε := by simp only [δ]; linarith
        · simp only [ψ, debreuSol_apply, vec2_apply_zero, vec2_apply_one, hy0, ↓reduceIte,
            mem_Ioo]
          exact ⟨by linarith [hy.1, hδ_eq], by linarith [hy.2, hδ_eq]⟩
      have hv_eq_fn : ∀ᶠ t in 𝓝 y, v (vec2 x₀ t) = φ (ψ t) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
        refine hv_comp (vec2 x₀ t) fun i ↦ ?_
        fin_cases i
        · change x₀ ∈ Ioo (0 - δ) (0 + δ)
          exact ⟨by linarith, by linarith⟩
        · change t ∈ Ioo (0 - δ) (0 + δ)
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hv_at : DifferentiableAt ℝ v (vec2 x₀ y) :=
        ((hv_cd2.mono hWV).contDiffAt (hW_open.mem_nhds hyW)).differentiableAt (by decide)
      have hline : HasDerivAt (fun t : ℝ ↦ vec2 x₀ t) (eVec 1) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ vec2 x₀ 0 + t • eVec 1) (eVec 1) y := by
          simpa using ((hasDerivAt_id y).smul_const (eVec (n := 2) 1)).const_add (vec2 x₀ 0)
        convert h1 using 1
        ext t
        rw [add_smul_eVec1]
        simp
      have hlhs : HasDerivAt (fun t : ℝ ↦ v (vec2 x₀ t)) (num y) y := by
        have h1 := hv_at.hasFDerivAt.comp_hasDerivAt y hline
        rw [← inner_gradient_left, inner_eVec_right] at h1
        exact h1
      have hφ_at : HasDerivAt φ (deriv φ (ψ y)) (ψ y) :=
        ((hφ_cd2.contDiffAt (isOpen_Ioo.mem_nhds hψ_mem)).differentiableAt
          (by decide)).hasDerivAt
      have hrhs : HasDerivAt (fun t : ℝ ↦ φ (ψ t)) (den y * ψ' y) y :=
        hφ_at.comp y (hψ_deriv y hy)
      have hderiv_eq : num y = den y * ψ' y :=
        (hlhs.congr_of_eventuallyEq (hv_eq_fn.mono fun _ h ↦ h.symm)).unique hrhs
      rw [hderiv_eq, mul_div_cancel_left₀ _ (hφ_deriv_ne (ψ y) hψ_mem)]
    exact (hnum_diff.div hden_diff hden_ne).congr_of_eventuallyEq hev_eq
  -- Yet `ψ'` has left derivative `0` and right derivative `2 * x₀ ≠ 0` at `0`
  have hleft : HasDerivWithinAt ψ' 0 (Iio 0) 0 := by
    have h0 : ψ' 0 = 1 := by simp [ψ']
    refine (hasDerivWithinAt_const (0 : ℝ) (Iio 0) (1 : ℝ)).congr (fun y hy ↦ ?_) h0
    simp [ψ', not_le.2 hy]
  have hright : HasDerivWithinAt ψ' (2 * x₀) (Ioi 0) 0 := by
    have hsmooth : HasDerivAt (fun y : ℝ ↦ 1 / (1 - x₀ * y) ^ 2) (2 * x₀) 0 := by
      have hden : HasDerivAt (fun y : ℝ ↦ (1 - x₀ * y) ^ 2) (-2 * x₀) 0 := by
        have h1 : HasDerivAt (fun y : ℝ ↦ 1 - x₀ * y) (-x₀) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul x₀).const_sub (1 : ℝ)
        convert h1.pow 2 using 1
        ring
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hden (by norm_num) using 1
      ring
    refine hsmooth.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [ψ'])
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [ψ', hy.le]
  have h1 : deriv ψ' 0 = 0 :=
    (uniqueDiffWithinAt_Iio 0).eq_deriv (Iio 0)
      (hψ'_diff.hasDerivAt.hasDerivWithinAt (s := Iio 0)) hleft
  have h2 : deriv ψ' 0 = 2 * x₀ :=
    (uniqueDiffWithinAt_Ioi 0).eq_deriv (Ioi 0)
      (hψ'_diff.hasDerivAt.hasDerivWithinAt (s := Ioi 0)) hright
  linarith

end DebreuCounterexample

end TotalDiffEq

end Papers.arxiv_2512_24218
