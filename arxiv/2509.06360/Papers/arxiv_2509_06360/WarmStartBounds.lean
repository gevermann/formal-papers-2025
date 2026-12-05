module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Dongkeun Lee, Jeongho Bang,
   Hoon Ryu, Kyunghyun Baek, "Subspace Variational Quantum Simulation: Fidelity Lower Bounds as
   Measures of Training Success", arXiv:2509.06360, https://arxiv.org/abs/2509.06360. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06360.WarmStart

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Barren-Plateau-Free Variance Lower Bound and Polynomial Scaling (Theorem 2)

This module proves **Theorem 2** (`thm:var`, Eq. (505)–(516)) of Appendix B (`sec:ws_statement`)
of `arXiv:2509.06360`, building on `WarmStart.prop_var` and `TrigBounds.cPlus_sub_kPlus_sq_ge`:

* `deltaBar_ge`: first- and second-order Taylor remainder lower bound on `Δ_{φ̄}` (`main.tex:555`).
* `thm_var` and `thm_var_of_lt_div`: **Theorem 2** (`thm:var`), giving the explicit
  barren-plateau-free variance lower bound over `𝒱(φ̄, r)`.
* `thm_var_poly_scaling` and `thm_var_const_gap_poly_scaling`: the polynomial-scaling "Furthermore"
  consequence of Theorem 2 (`main.tex:516`).
-/

public section

namespace Papers.arxiv_2509_06360

open Matrix MeasureTheory ProbabilityTheory Cslib.Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Taylor remainder bounds on `Δ_{φ̄}` -/

/-- Nonnegativity on `[0, ∞)` from `f 0 ≥ 0` and `f' ≥ 0`. -/
private theorem nonneg_of_hasDerivAt_nonneg' {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv x).deriv]
        exact hpos x (interior_subset hx))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) ht ht)

/-- First and second derivatives of `s ↦ ⟨u, exp(-i s H) v⟩`. -/
private theorem hasDerivAt_inner_timeEvol {H : Matrix ι ι ℂ} (u v : EuclideanSpace ℂ ι) :
    let Hc := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
    let Ac := (-Complex.I) • Hc
    let γ : ℝ → EuclideanSpace ℂ ι :=
      fun s ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (timeEvol H s) v
    let φ : ℝ → ℂ := fun s ↦ inner ℂ u (γ s)
    let φ' : ℝ → ℂ := fun s ↦ inner ℂ u (Ac (γ s))
    let φ'' : ℝ → ℂ := fun s ↦ inner ℂ u (Ac (Ac (γ s)))
    (∀ s : ℝ, HasDerivAt φ (φ' s) s) ∧ (∀ s : ℝ, HasDerivAt φ' (φ'' s) s) := by
  intro Hc Ac γ φ φ' φ''
  have hγ_eq : ∀ s : ℝ, γ s = NormedSpace.exp (s • Ac) v := fun s ↦ by
    dsimp only [γ, Ac, Hc]
    rw [toEuclideanCLM_timeEvol]
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (Ac (γ s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Ac))
        (Ac * NormedSpace.exp (s • Ac)) s := hasDerivAt_exp_smul_const' Ac s
    let ev : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℝ] EuclideanSpace ℂ ι :=
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) v).restrictScalars ℝ
    have h2 := ev.hasFDerivAt.comp_hasDerivAt s h1
    convert h2 using 1
    · funext t; exact hγ_eq t
    · rw [hγ_eq s]; rfl
  let Lu : EuclideanSpace ℂ ι →L[ℝ] ℂ := (innerSL ℂ u).restrictScalars ℝ
  let LA : EuclideanSpace ℂ ι →L[ℝ] ℂ := ((innerSL ℂ u).comp Ac).restrictScalars ℝ
  constructor
  · intro s
    exact Lu.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
  · intro s
    exact LA.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)

/-- First-order Taylor upper bound (`main.tex:547–551`): for Hermitian `H`, unit vectors `v, w`,
and `δt ≥ 0`,
`Re Tr[|w⟩⟨w| 𝒯(δt) |v⟩⟨v| 𝒯(δt)†] ≤ Re Tr[|w⟩⟨w| |v⟩⟨v|] + 2 |E_m| δt`. -/
private theorem trace_pureState_timeEvol_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {v w : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {δt : ℝ} (hδt : 0 ≤ δt) :
    ((pureState w * (timeEvol H δt * pureState v * (timeEvol H δt)ᴴ)).trace).re ≤
      ((pureState w * pureState v).trace).re + 2 * maxAbsEigenvalue H hH * δt := by
  set Hc := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
  set Ac := (-Complex.I) • Hc
  set Em := maxAbsEigenvalue H hH
  have hAc_norm : ‖Ac‖ = Em := by
    dsimp only [Ac, Hc, Em]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul,
      opNorm_toEuclideanCLM_eq_maxAbsEigenvalue H hH]
  let γ : ℝ → EuclideanSpace ℂ ι :=
    fun s ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (timeEvol H s) v
  let χ : ℝ → ℂ := fun s ↦ inner ℂ w (γ s)
  let χ' : ℝ → ℂ := fun s ↦ inner ℂ w (Ac (γ s))
  have hχ : ∀ s, HasDerivAt χ (χ' s) s := (hasDerivAt_inner_timeEvol (H := H) w v).1
  let g : ℝ → ℝ := fun s ↦ ‖χ s‖ ^ 2
  have hg_eq : ∀ s : ℝ, g s =
      ((pureState w * (timeEvol H s * pureState v * (timeEvol H s)ᴴ)).trace).re := by
    intro s
    rw [mul_pureState_mul_conjTranspose, trace_pureState_mul_pureState, Complex.ofReal_re]
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (2 * inner ℝ (χ s) (χ' s)) s := fun s ↦ by
    have heq : g = fun t ↦ inner ℝ (χ t) (χ t) := by
      ext t; simp [g]
    rw [heq]
    have hd := (hχ s).inner ℝ (hχ s)
    have hcomm : inner ℝ (χ s) (χ' s) + inner ℝ (χ' s) (χ s) = 2 * inner ℝ (χ s) (χ' s) := by
      rw [real_inner_comm (χ' s) (χ s)]; ring
    rwa [hcomm] at hd
  have hγ_norm : ∀ s : ℝ, ‖γ s‖ = 1 := fun s ↦ by
    dsimp only [γ]
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (timeEvol H s)).mp
      (timeEvol_mem_unitaryGroup hH s) v, hv]
  have hderiv_le : ∀ s : ℝ, 2 * inner ℝ (χ s) (χ' s) ≤ 2 * Em := fun s ↦ by
    have h1 : inner ℝ (χ s) (χ' s) ≤ ‖χ s‖ * ‖χ' s‖ := real_inner_le_norm (χ s) (χ' s)
    have h2 : ‖χ s‖ ≤ 1 := by
      calc ‖χ s‖ ≤ ‖w‖ * ‖γ s‖ := norm_inner_le_norm w (γ s)
        _ = 1 := by rw [hw, hγ_norm s, mul_one]
    have h3 : ‖χ' s‖ ≤ Em := by
      calc ‖χ' s‖ ≤ ‖w‖ * ‖Ac (γ s)‖ := norm_inner_le_norm w (Ac (γ s))
        _ ≤ 1 * (‖Ac‖ * ‖γ s‖) := by
            rw [hw]; exact mul_le_mul_of_nonneg_left (Ac.le_opNorm _) (by norm_num)
        _ = Em := by rw [hAc_norm, hγ_norm s, mul_one, one_mul]
    have h4 : ‖χ s‖ * ‖χ' s‖ ≤ Em := by
      calc ‖χ s‖ * ‖χ' s‖ ≤ 1 * Em := mul_le_mul h2 h3 (norm_nonneg _) (by norm_num)
        _ = Em := one_mul Em
    linarith
  have hk := nonneg_of_hasDerivAt_nonneg'
    (f := fun s ↦ g 0 + 2 * Em * s - g s)
    (f' := fun s ↦ 2 * Em - 2 * inner ℝ (χ s) (χ' s))
    (by ring_nf; exact le_rfl)
    (fun s ↦ by
      have ha : HasDerivAt (fun t : ℝ ↦ g 0 + 2 * Em * t) (2 * Em) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (2 * Em)).const_add (g 0)
      exact ha.sub (hg_deriv s))
    (fun s _ ↦ by linarith [hderiv_le s]) hδt
  have hg0 : g 0 = ((pureState w * pureState v).trace).re := by
    rw [hg_eq 0, timeEvol_zero, conjTranspose_one, one_mul, mul_one]
  rw [← hg_eq δt, ← hg0]
  linarith

/-- Second-order Taylor lower bound (`main.tex:547–552`): for Hermitian `H`, unit vector `v`,
and `δt ≥ 0`,
`1 - 2 E_m² δt² ≤ Re Tr[|v⟩⟨v| 𝒯(δt) |v⟩⟨v| 𝒯(δt)†]`. -/
private theorem trace_pureState_timeEvol_ge {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) {δt : ℝ} (hδt : 0 ≤ δt) :
    1 - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2 ≤
      ((pureState v * (timeEvol H δt * pureState v * (timeEvol H δt)ᴴ)).trace).re := by
  set Hc := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
  set Ac := (-Complex.I) • Hc
  set Em := maxAbsEigenvalue H hH
  have hAc_norm : ‖Ac‖ = Em := by
    dsimp only [Ac, Hc, Em]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul,
      opNorm_toEuclideanCLM_eq_maxAbsEigenvalue H hH]
  let γ : ℝ → EuclideanSpace ℂ ι :=
    fun s ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (timeEvol H s) v
  let φ : ℝ → ℂ := fun s ↦ inner ℂ v (γ s)
  let φ' : ℝ → ℂ := fun s ↦ inner ℂ v (Ac (γ s))
  let φ'' : ℝ → ℂ := fun s ↦ inner ℂ v (Ac (Ac (γ s)))
  obtain ⟨hφ, hφ'⟩ := hasDerivAt_inner_timeEvol (H := H) v v
  let f : ℝ → ℝ := fun s ↦ ‖φ s‖ ^ 2
  let f' : ℝ → ℝ := fun s ↦ 2 * inner ℝ (φ s) (φ' s)
  let f'' : ℝ → ℝ := fun s ↦ 2 * (inner ℝ (φ' s) (φ' s) + inner ℝ (φ s) (φ'' s))
  have hf_eq : ∀ s : ℝ, f s =
      ((pureState v * (timeEvol H s * pureState v * (timeEvol H s)ᴴ)).trace).re := by
    intro s
    rw [mul_pureState_mul_conjTranspose, trace_pureState_mul_pureState, Complex.ofReal_re]
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s ↦ by
    have heq : f = fun t ↦ inner ℝ (φ t) (φ t) := by
      ext t; simp [f]
    rw [heq]
    have hd := (hφ s).inner ℝ (hφ s)
    have hcomm : inner ℝ (φ s) (φ' s) + inner ℝ (φ' s) (φ s) = f' s := by
      dsimp only [f']
      rw [real_inner_comm (φ' s) (φ s)]
      ring
    rwa [hcomm] at hd
  have hf'_deriv : ∀ s : ℝ, HasDerivAt f' (f'' s) s := fun s ↦ by
    have hd := ((hφ s).inner ℝ (hφ' s)).const_mul 2
    have hcomm : 2 * (inner ℝ (φ s) (φ'' s) + inner ℝ (φ' s) (φ' s)) = f'' s := by
      dsimp only [f'']; ring
    rwa [hcomm] at hd
  have hγ_norm : ∀ s : ℝ, ‖γ s‖ = 1 := fun s ↦ by
    dsimp only [γ]
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (timeEvol H s)).mp
      (timeEvol_mem_unitaryGroup hH s) v, hv]
  have hf0 : f 0 = 1 := by
    rw [hf_eq 0, timeEvol_zero, conjTranspose_one, one_mul, mul_one,
      trace_pureState_mul_pureState, inner_self_eq_norm_sq_to_K, hv]
    norm_num
  have hf'0 : f' 0 = 0 := by
    have hγ0 : γ 0 = v := by
      dsimp only [γ]; rw [timeEvol_zero, map_one]; rfl
    have hφ0 : φ 0 = 1 := by
      dsimp only [φ]; rw [hγ0, inner_self_eq_norm_sq_to_K, hv]; norm_num
    have hre : (inner ℂ v (Hc v)).im = 0 := by
      have hsym : star (inner ℂ v (Hc v)) = inner ℂ v (Hc v) := by
        rw [Complex.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
          Matrix.adjoint_toEuclideanCLM, hH.eq]
      have hconj := congr_arg Complex.im hsym
      simp only [Complex.star_def, Complex.conj_im] at hconj
      linarith
    have hφ'0 : (φ' 0).re = 0 := by
      dsimp only [φ', Ac]
      rw [hγ0, smul_apply, inner_smul_right]
      simp [hre]
    dsimp only [f']
    rw [hφ0]
    have h1 : inner ℝ (1 : ℂ) (φ' 0) = (φ' 0).re := by
      simp [Complex.inner]
    rw [h1, hφ'0, mul_zero]
  have hf''_ge : ∀ s : ℝ, -(4 * Em ^ 2) ≤ f'' s := fun s ↦ by
    have h1 : ‖φ s‖ ≤ 1 := by
      calc ‖φ s‖ ≤ ‖v‖ * ‖γ s‖ := norm_inner_le_norm v (γ s)
        _ = 1 := by rw [hv, hγ_norm s, mul_one]
    have h2 : ‖φ' s‖ ≤ Em := by
      calc ‖φ' s‖ ≤ ‖v‖ * ‖Ac (γ s)‖ := norm_inner_le_norm v (Ac (γ s))
        _ ≤ 1 * (‖Ac‖ * ‖γ s‖) := by
            rw [hv]; exact mul_le_mul_of_nonneg_left (Ac.le_opNorm _) (by norm_num)
        _ = Em := by rw [hAc_norm, hγ_norm s, mul_one, one_mul]
    have h3 : ‖φ'' s‖ ≤ Em ^ 2 := by
      calc ‖φ'' s‖ ≤ ‖v‖ * ‖Ac (Ac (γ s))‖ := norm_inner_le_norm v (Ac (Ac (γ s)))
        _ ≤ 1 * (‖Ac‖ * ‖Ac (γ s)‖) := by
            rw [hv]; exact mul_le_mul_of_nonneg_left (Ac.le_opNorm _) (by norm_num)
        _ ≤ 1 * (‖Ac‖ * (‖Ac‖ * ‖γ s‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul_of_nonneg_left (Ac.le_opNorm _) (norm_nonneg _)
        _ = Em ^ 2 := by rw [hAc_norm, hγ_norm s]; ring
    have ha : -(Em ^ 2) ≤ inner ℝ (φ' s) (φ' s) := by
      have : 0 ≤ inner ℝ (φ' s) (φ' s) := real_inner_self_nonneg
      nlinarith
    have hb : -(Em ^ 2) ≤ inner ℝ (φ s) (φ'' s) := by
      have habs : |inner ℝ (φ s) (φ'' s)| ≤ ‖φ s‖ * ‖φ'' s‖ := abs_real_inner_le_norm _ _
      have hmul : ‖φ s‖ * ‖φ'' s‖ ≤ Em ^ 2 := by
        calc ‖φ s‖ * ‖φ'' s‖ ≤ 1 * Em ^ 2 := mul_le_mul h1 h3 (norm_nonneg _) (by norm_num)
          _ = Em ^ 2 := one_mul _
      linarith [(abs_le.mp (habs.trans hmul)).1]
    dsimp only [f'']
    linarith
  have hh1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ f' s + 4 * Em ^ 2 * s := fun s hs ↦
    nonneg_of_hasDerivAt_nonneg'
      (f := fun t ↦ f' t + 4 * Em ^ 2 * t)
      (f' := fun t ↦ f'' t + 4 * Em ^ 2)
      (by rw [hf'0]; ring_nf; exact le_rfl)
      (fun t ↦ (hf'_deriv t).add (by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (4 * Em ^ 2)))
      (fun t _ ↦ by linarith [hf''_ge t]) hs
  have hh0 : 0 ≤ f δt - (1 - 2 * Em ^ 2 * δt ^ 2) :=
    nonneg_of_hasDerivAt_nonneg'
      (f := fun t ↦ f t - (1 - 2 * Em ^ 2 * t ^ 2))
      (f' := fun t ↦ f' t + 4 * Em ^ 2 * t)
      (by rw [hf0]; ring_nf; exact le_rfl)
      (fun t ↦ by
        have hp : HasDerivAt (fun u : ℝ ↦ 1 - 2 * Em ^ 2 * u ^ 2) (-(4 * Em ^ 2 * t)) t := by
          have hsq := (hasDerivAt_pow 2 t).const_mul (2 * Em ^ 2)
          have hsub := hsq.const_sub (1 : ℝ)
          convert hsub using 1
          ring
        have htot := (hf_deriv t).sub hp
        convert htot using 1
        ring)
      hh1 hδt
  rw [← hf_eq δt]
  linarith

/-- Lower bound on `Δ_{φ̄}` (`main.tex:555`):
`1 - (1/3) ∑_j Re Tr[σ_1 ρ_j σ_1 ρ_j] - 2 |E_m| δt - 2 E_m² δt² ≤ Δ_{φ̄}`. -/
theorem deltaBar_ge {M : ℕ} (hM : 0 < M)
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {δt : ℝ} (hδt : 0 ≤ δt)
    (ψ : Fin 3 → EuclideanSpace ℂ ι) (hψ : ∀ j, ‖ψ j‖ = 1)
    (W σ : Fin M → Matrix ι ι ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup ι ℂ)
    (hσ : ∀ i, (σ i).IsHermitian) (hσ2 : ∀ i, σ i * σ i = 1)
    (φbar : Fin M → ℝ) :
    1 - sigmaOverlapAvg (σ ⟨0, hM⟩) ψ -
        2 * maxAbsEigenvalue H hH * δt - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2 ≤
      deltaBar H δt ψ W σ hM φbar := by
  set Ubar := pqcUnitary W σ φbar
  set σ1 := σ ⟨0, hM⟩
  have hUbar : Ubar ∈ Matrix.unitaryGroup ι ℂ := pqcUnitary_mem_unitaryGroup hW hσ φbar
  have hσ1U : σ1 ∈ Matrix.unitaryGroup ι ℂ :=
    (hσ ⟨0, hM⟩).mem_unitaryGroup_of_mul_self (hσ2 ⟨0, hM⟩)
  have hterm : ∀ j : Fin 3,
      1 - ((σ1 * pureState (ψ j) * σ1 * pureState (ψ j)).trace).re -
        2 * maxAbsEigenvalue H hH * δt - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2 ≤
      (((pureState (ψ j) - σ1 * pureState (ψ j) * σ1) *
        (Ubarᴴ * targetDensityMatrix H δt Ubar (ψ j) * Ubar)).trace).re := by
    intro j
    set v : EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Ubar (ψ j)
    set w : EuclideanSpace ℂ ι := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Ubar * σ1) (ψ j)
    have hv : ‖v‖ = 1 := by
      dsimp only [v]
      rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM Ubar).mp hUbar (ψ j), hψ j]
    have hw : ‖w‖ = 1 := by
      dsimp only [w]
      rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (Ubar * σ1)).mp
        (Submonoid.mul_mem _ hUbar hσ1U) (ψ j), hψ j]
    have htarget : targetDensityMatrix H δt Ubar (ψ j) =
        timeEvol H δt * pureState v * (timeEvol H δt)ᴴ := by
      calc targetDensityMatrix H δt Ubar (ψ j)
          = timeEvol H δt * (Ubar * pureState (ψ j) * Ubarᴴ) * (timeEvol H δt)ᴴ := by
              rw [targetDensityMatrix_eq, conjTranspose_mul]
              simp only [mul_assoc]
        _ = timeEvol H δt * pureState v * (timeEvol H δt)ᴴ := by
              rw [mul_pureState_mul_conjTranspose]
    have htr1 : (pureState (ψ j) * (Ubarᴴ * targetDensityMatrix H δt Ubar (ψ j) * Ubar)).trace =
        (pureState v * (timeEvol H δt * pureState v * (timeEvol H δt)ᴴ)).trace := by
      rw [htarget]
      have hcy := Matrix.trace_mul_cycle (pureState (ψ j) * Ubarᴴ)
        (timeEvol H δt * pureState v * (timeEvol H δt)ᴴ) Ubar
      have hcy2 : (pureState (ψ j) *
            (Ubarᴴ * (timeEvol H δt * pureState v * (timeEvol H δt)ᴴ) * Ubar)).trace =
          (Ubar * pureState (ψ j) * Ubarᴴ *
            (timeEvol H δt * pureState v * (timeEvol H δt)ᴴ)).trace := by
        simpa only [mul_assoc] using hcy
      rw [hcy2, mul_pureState_mul_conjTranspose]
    have htr2 : (σ1 * pureState (ψ j) * σ1 *
          (Ubarᴴ * targetDensityMatrix H δt Ubar (ψ j) * Ubar)).trace =
        (pureState w * (timeEvol H δt * pureState v * (timeEvol H δt)ᴴ)).trace := by
      rw [htarget]
      have hcy := Matrix.trace_mul_cycle (σ1 * pureState (ψ j) * σ1 * Ubarᴴ)
        (timeEvol H δt * pureState v * (timeEvol H δt)ᴴ) Ubar
      have hcy2 : (σ1 * pureState (ψ j) * σ1 *
            (Ubarᴴ * (timeEvol H δt * pureState v * (timeEvol H δt)ᴴ) * Ubar)).trace =
          (Ubar * (σ1 * pureState (ψ j) * σ1) * Ubarᴴ *
            (timeEvol H δt * pureState v * (timeEvol H δt)ᴴ)).trace := by
        simpa only [mul_assoc] using hcy
      have hw_eq : Ubar * (σ1 * pureState (ψ j) * σ1) * Ubarᴴ = pureState w := by
        have h := mul_pureState_mul_conjTranspose (Ubar * σ1) (ψ j)
        rw [conjTranspose_mul, (hσ ⟨0, hM⟩).eq] at h
        simpa only [mul_assoc, w] using h
      rw [hcy2, hw_eq]
    have h0_eq : (pureState w * pureState v).trace =
        (σ1 * pureState (ψ j) * σ1 * pureState (ψ j)).trace := by
      rw [trace_pureState_mul_pureState]
      have hσψ : σ1 * pureState (ψ j) * σ1 =
          pureState (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) σ1 (ψ j)) := by
        have h := mul_pureState_mul_conjTranspose σ1 (ψ j)
        rwa [(hσ ⟨0, hM⟩).eq] at h
      rw [hσψ, trace_pureState_mul_pureState]
      have hin : inner ℂ w v =
          inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) σ1 (ψ j)) (ψ j) := by
        have hw' : w = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Ubar
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) σ1 (ψ j)) := by
          dsimp only [w]
          rw [map_mul]
          rfl
        rw [hw']
        exact Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mp hUbar _ _
      rw [hin]
    have hge := trace_pureState_timeEvol_ge hH hv hδt
    have hle := trace_pureState_timeEvol_le hH hv hw hδt
    rw [h0_eq] at hle
    rw [sub_mul, Matrix.trace_sub, Complex.sub_re, htr1, htr2]
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  norm_num at hsum
  rw [deltaBar_eq, sigmaOverlapAvg_eq]
  change 1 - 1 / 3 * ∑ j : Fin 3, ((σ1 * pureState (ψ j) * σ1 * pureState (ψ j)).trace).re -
      2 * maxAbsEigenvalue H hH * δt - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2 ≤
    1 / 3 * ∑ j : Fin 3,
      (((pureState (ψ j) - σ1 * pureState (ψ j) * σ1) *
        (Ubarᴴ * targetDensityMatrix H δt Ubar (ψ j) * Ubar)).trace).re
  linarith

/-! ### Theorem 2 (`thm:var`) -/

/-- **Theorem 2 (`thm:var`, Eq. (505)–(515))**: Explicit barren-plateau-free variance lower bound
under `2 |E_m| δt < √(3 - 2 T) - 1` (valid for all `|E_m| ≥ 0`) and
`r² ≤ (3 r₀² / (M - 1)) * (A / (1 + A))`, where `T = (1/3) ∑_j Re Tr[σ_1 ρ_j σ_1 ρ_j]` and
`A = 1 - T - 2 |E_m| δt - 2 E_m² δt²`. -/
theorem thm_var {M : ℕ} (hM : 1 < M) {r r₀ : ℝ} (hr : 0 < r) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {δt : ℝ} (hδt_nonneg : 0 ≤ δt)
    (ψ : Fin 3 → EuclideanSpace ℂ ι) (hψ : ∀ j, ‖ψ j‖ = 1)
    (W σ : Fin M → Matrix ι ι ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup ι ℂ)
    (hσ : ∀ i, (σ i).IsHermitian) (hσ2 : ∀ i, σ i * σ i = 1)
    (φbar : Fin M → ℝ)
    (hδt : 2 * maxAbsEigenvalue H hH * δt <
      Real.sqrt (3 - 2 * sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ) - 1)
    (hr_le : r ^ 2 ≤ (3 * r₀ ^ 2 / ((M : ℝ) - 1)) *
      ((1 - sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ -
          2 * maxAbsEigenvalue H hH * δt - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2) /
       (2 - sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ -
          2 * maxAbsEigenvalue H hH * δt - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2))) :
    4 * r ^ 4 / 45 * (1 - 4 * r ^ 2 / 7) * (1 - r₀ ^ 2) ^ 2 *
      (1 - sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ -
        2 * maxAbsEigenvalue H hH * δt - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2) ^ 2 ≤
      variance (warmStartCost H δt ψ W σ φbar) (hypercubeUniform φbar r) := by
  have hM0 : 0 < M := lt_trans Nat.zero_lt_one hM
  set Em := maxAbsEigenvalue H hH
  set T := sigmaOverlapAvg (σ ⟨0, hM0⟩) ψ
  set A : ℝ := 1 - T - 2 * Em * δt - 2 * Em ^ 2 * δt ^ 2
  set Δ := deltaBar H δt ψ W σ hM0 φbar
  have hEm : 0 ≤ Em := maxAbsEigenvalue_nonneg H hH
  have hT_le : T ≤ 1 := sigmaOverlapAvg_le_one (hσ ⟨0, hM0⟩) (hσ2 ⟨0, hM0⟩) hψ
  have h3m2T : 0 ≤ 3 - 2 * T := by linarith
  have hA_pos : 0 < A := by
    have hx : 0 ≤ 2 * Em * δt := by positivity
    have h1 : 2 * Em * δt + 1 < Real.sqrt (3 - 2 * T) := by linarith
    have hsq : (2 * Em * δt + 1) ^ 2 < (Real.sqrt (3 - 2 * T)) ^ 2 :=
      pow_lt_pow_left₀ h1 (by linarith) (by norm_num)
    rw [Real.sq_sqrt h3m2T] at hsq
    dsimp only [A]
    nlinarith
  have h1A_pos : 0 < 1 + A := by linarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hM1_ge : (1 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hA_div_lt : A / (1 + A) < 1 := by
    rw [div_lt_one h1A_pos]; linarith
  have hr₀_sq_lt : r₀ ^ 2 < 1 := by nlinarith
  have hprod_le : ((M : ℝ) - 1) * r ^ 2 / 3 ≤ r₀ ^ 2 * (A / (1 + A)) := by
    have h2A : 2 - T - 2 * Em * δt - 2 * Em ^ 2 * δt ^ 2 = 1 + A := by dsimp only [A]; ring
    rw [h2A] at hr_le
    have hmul := mul_le_mul_of_nonneg_left hr_le hM1_pos.le
    have hsimp : ((M : ℝ) - 1) * (3 * r₀ ^ 2 / ((M : ℝ) - 1) * (A / (1 + A))) =
        3 * (r₀ ^ 2 * (A / (1 + A))) := by
      field_simp [hM1_pos.ne']
    rw [hsimp] at hmul
    linarith
  have hr_sq_div_lt : r ^ 2 / 3 < 1 := by
    have h1 : r ^ 2 / 3 ≤ ((M : ℝ) - 1) * r ^ 2 / 3 := by
      have : r ^ 2 ≤ ((M : ℝ) - 1) * r ^ 2 := by nlinarith [sq_nonneg r]
      linarith
    have h2 : r₀ ^ 2 * (A / (1 + A)) < 1 := by
      calc r₀ ^ 2 * (A / (1 + A)) < 1 * 1 :=
            mul_lt_mul'' hr₀_sq_lt hA_div_lt (sq_nonneg r₀) (div_nonneg hA_pos.le h1A_pos.le)
        _ = 1 := one_mul 1
    linarith
  have hkp_pow_ge : 1 - ((M : ℝ) - 1) * r ^ 2 / 3 ≤ kPlus r ^ (M - 1) := by
    have hbase : 1 - r ^ 2 / 3 ≤ kPlus r := kPlus_ge hr
    have hbase_nn : 0 ≤ 1 - r ^ 2 / 3 := by linarith
    have hbern : 1 + ((M - 1 : ℕ) : ℝ) * (-(r ^ 2 / 3)) ≤ (1 + (-(r ^ 2 / 3))) ^ (M - 1) :=
      one_add_mul_le_pow (by linarith) (M - 1)
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (le_of_lt hM), Nat.cast_one]
    rw [hcast, ← sub_eq_add_neg] at hbern
    have hpow : (1 - r ^ 2 / 3) ^ (M - 1) ≤ kPlus r ^ (M - 1) :=
      pow_le_pow_left₀ hbase_nn hbase (M - 1)
    linarith
  have hΔ_ge : A ≤ Δ := deltaBar_ge hM0 H hH hδt_nonneg ψ hψ W σ hW hσ hσ2 φbar
  have hkp_le_one : kPlus r ^ (M - 1) ≤ 1 :=
    pow_le_one₀ (kPlus_nonneg hr) (kPlus_lt_one hr).le
  have hlin_ge : (1 - r₀ ^ 2) * A ≤ kPlus r ^ (M - 1) * (1 + Δ) - 1 := by
    have h1 : (1 - ((M : ℝ) - 1) * r ^ 2 / 3) * (1 + A) ≤ kPlus r ^ (M - 1) * (1 + Δ) := by
      calc (1 - ((M : ℝ) - 1) * r ^ 2 / 3) * (1 + A)
          ≤ kPlus r ^ (M - 1) * (1 + A) :=
            mul_le_mul_of_nonneg_right hkp_pow_ge h1A_pos.le
        _ ≤ kPlus r ^ (M - 1) * (1 + Δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (kPlus_nonneg hr) _)
    have h2 : (1 - r₀ ^ 2 * (A / (1 + A))) * (1 + A) ≤
        (1 - ((M : ℝ) - 1) * r ^ 2 / 3) * (1 + A) :=
      mul_le_mul_of_nonneg_right (by linarith) h1A_pos.le
    have h3 : (1 - r₀ ^ 2 * (A / (1 + A))) * (1 + A) - 1 = (1 - r₀ ^ 2) * A := by
      field_simp [h1A_pos.ne']
      ring
    linarith
  have hinner_nn : 0 ≤ (1 - r₀ ^ 2) * A :=
    mul_nonneg (by linarith) hA_pos.le
  have hinf_ge : ((1 - r₀ ^ 2) * A) ^ 2 ≤
      sInf ((fun ξ : ℝ ↦ (kPlus r ^ (M - 1) * Δ + (1 - kPlus r ^ (M - 1)) * ξ) ^ 2) ''
        Set.Icc (-1 : ℝ) 1) := by
    refine le_csInf ⟨_, ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    have hξ_ge : (1 - r₀ ^ 2) * A ≤ kPlus r ^ (M - 1) * Δ + (1 - kPlus r ^ (M - 1)) * ξ := by
      have h1 : (1 - kPlus r ^ (M - 1)) * (-1) ≤ (1 - kPlus r ^ (M - 1)) * ξ :=
        mul_le_mul_of_nonneg_left hξ.1 (by linarith)
      linarith
    exact pow_le_pow_left₀ hinner_nn hξ_ge 2
  have hprop := prop_var hM0 hr H hH δt ψ hψ W σ hW hσ hσ2 φbar
  have hck := cPlus_sub_kPlus_sq_ge hr
  have hstep1 : 4 * r ^ 4 / 45 * (1 - 4 * r ^ 2 / 7) * ((1 - r₀ ^ 2) * A) ^ 2 ≤
      (cPlus r - kPlus r ^ 2) * ((1 - r₀ ^ 2) * A) ^ 2 :=
    mul_le_mul_of_nonneg_right hck (sq_nonneg _)
  have hstep2 : (cPlus r - kPlus r ^ 2) * ((1 - r₀ ^ 2) * A) ^ 2 ≤
      (cPlus r - kPlus r ^ 2) *
        sInf ((fun ξ : ℝ ↦ (kPlus r ^ (M - 1) * Δ + (1 - kPlus r ^ (M - 1)) * ξ) ^ 2) ''
          Set.Icc (-1 : ℝ) 1) :=
    mul_le_mul_of_nonneg_left hinf_ge (cPlus_sub_kPlus_sq_nonneg hr)
  have hfinal := (hstep1.trans hstep2).trans hprop
  have hrew : 4 * r ^ 4 / 45 * (1 - 4 * r ^ 2 / 7) * (1 - r₀ ^ 2) ^ 2 * A ^ 2 =
      4 * r ^ 4 / 45 * (1 - 4 * r ^ 2 / 7) * ((1 - r₀ ^ 2) * A) ^ 2 := by ring
  rw [hrew]
  exact hfinal

/-- **Theorem 2 (fractional time-step form, `main.tex:505`)**: Exact literal hypothesis
`δt < (√(3 - 2 T) - 1) / (2 |E_m|)` when `0 < |E_m|`. -/
theorem thm_var_of_lt_div {M : ℕ} (hM : 1 < M) {r r₀ : ℝ} (hr : 0 < r)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (hEm_pos : 0 < maxAbsEigenvalue H hH)
    {δt : ℝ} (hδt_nonneg : 0 ≤ δt)
    (ψ : Fin 3 → EuclideanSpace ℂ ι) (hψ : ∀ j, ‖ψ j‖ = 1)
    (W σ : Fin M → Matrix ι ι ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup ι ℂ)
    (hσ : ∀ i, (σ i).IsHermitian) (hσ2 : ∀ i, σ i * σ i = 1)
    (φbar : Fin M → ℝ)
    (hδt : δt <
      (Real.sqrt (3 - 2 * sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ) - 1) /
        (2 * maxAbsEigenvalue H hH))
    (hr_le : r ^ 2 ≤ (3 * r₀ ^ 2 / ((M : ℝ) - 1)) *
      ((1 - sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ -
          2 * maxAbsEigenvalue H hH * δt - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2) /
       (2 - sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ -
          2 * maxAbsEigenvalue H hH * δt - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2))) :
    4 * r ^ 4 / 45 * (1 - 4 * r ^ 2 / 7) * (1 - r₀ ^ 2) ^ 2 *
      (1 - sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ -
        2 * maxAbsEigenvalue H hH * δt - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2) ^ 2 ≤
      variance (warmStartCost H δt ψ W σ φbar) (hypercubeUniform φbar r) := by
  refine thm_var hM hr hr₀_pos hr₀_lt H hH hδt_nonneg ψ hψ W σ hW hσ hσ2 φbar ?_ hr_le
  have h2Em : 0 < 2 * maxAbsEigenvalue H hH := by linarith
  have h := (lt_div_iff₀ h2Em).mp hδt
  linarith

/-! ### Polynomial-scaling consequences of Theorem 2 (`main.tex:516`) -/

/-- Helper: an overlap gap `‖⟨ψ_{j₀}, σ_1 ψ_{j₀}⟩‖ ≤ 1 - η` gives
`η / 3 ≤ 1 - sigmaOverlapAvg`. -/
private theorem one_sub_sigmaOverlapAvg_ge_of_gap
    {σ1 : Matrix ι ι ℂ} (hσ1 : σ1.IsHermitian) (hσ12 : σ1 * σ1 = 1)
    {ψ : Fin 3 → EuclideanSpace ℂ ι} (hψ : ∀ j, ‖ψ j‖ = 1)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hgap : ∃ j₀ : Fin 3,
      ‖inner ℂ (ψ j₀) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) σ1 (ψ j₀))‖ ≤ 1 - η) :
    η / 3 ≤ 1 - sigmaOverlapAvg σ1 ψ := by
  obtain ⟨j₀, hj₀⟩ := hgap
  rw [sigmaOverlapAvg_eq_sum_norm_inner_sq hσ1]
  have hσ1U : σ1 ∈ Matrix.unitaryGroup ι ℂ := hσ1.mem_unitaryGroup_of_mul_self hσ12
  have hterm_le : ∀ j : Fin 3,
      ‖inner ℂ (ψ j) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) σ1 (ψ j))‖ ^ 2 ≤ 1 := by
    intro j
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (ψ j)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) σ1 (ψ j))
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM σ1).mp hσ1U (ψ j),
      hψ j, mul_one] at hcs
    nlinarith [norm_nonneg (inner ℂ (ψ j) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) σ1 (ψ j)))]
  have hj₀_sq :
      ‖inner ℂ (ψ j₀) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) σ1 (ψ j₀))‖ ^ 2 ≤ 1 - η := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hj₀ 2
    nlinarith
  have hsum : ∑ j : Fin 3,
      ‖inner ℂ (ψ j) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) σ1 (ψ j))‖ ^ 2 ≤ 3 - η := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have herase : ∑ j ∈ Finset.univ.erase j₀,
        ‖inner ℂ (ψ j) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) σ1 (ψ j))‖ ^ 2 ≤ 2 := by
      calc _ ≤ ∑ _j ∈ Finset.univ.erase j₀, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
              Finset.card_univ, Fintype.card_fin]
            norm_num
    linarith
  linarith

/-- **Theorem 2 ("Furthermore" polynomial scaling, `main.tex:516`)**: If at least one initial
state has overlap gap `‖⟨ψ_{j₀}, σ_1 ψ_{j₀}⟩‖ ≤ 1 - η` (`0 < η ≤ 1`, representing
`η = 1 / poly(n)`) and `δt` satisfies `2 |E_m| δt + 2 E_m² δt² ≤ (1 - T) / 2`, then choosing any
radius `r` in `[c_r * r_max, r_max]` with `r_0 = 1/2` gives an explicit polynomial lower bound
`Var[C(φ)] ≥ (11 / 2580480) * c_r⁴ * η⁴ / M²` with `r_max ∈ [√(η / (16 M)), √(3 / (8 (M - 1)))]`.
-/
theorem thm_var_poly_scaling {M : ℕ} (hM : 1 < M)
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {δt η c_r : ℝ}
    (hδt_nonneg : 0 ≤ δt) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hcr_pos : 0 < c_r)
    (ψ : Fin 3 → EuclideanSpace ℂ ι) (hψ : ∀ j, ‖ψ j‖ = 1)
    (W σ : Fin M → Matrix ι ι ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup ι ℂ)
    (hσ : ∀ i, (σ i).IsHermitian) (hσ2 : ∀ i, σ i * σ i = 1)
    (φbar : Fin M → ℝ)
    (hgap : ∃ j₀ : Fin 3,
      ‖inner ℂ (ψ j₀)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) (ψ j₀))‖ ≤
        1 - η)
    (hδt_small : 2 * maxAbsEigenvalue H hH * δt + 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2 ≤
      (1 - sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ) / 2)
    {r : ℝ}
    (hr_lo : c_r * Real.sqrt ((3 / 4 / ((M : ℝ) - 1)) *
      ((1 - sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ -
          2 * maxAbsEigenvalue H hH * δt - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2) /
       (2 - sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ -
          2 * maxAbsEigenvalue H hH * δt - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2))) ≤ r)
    (hr_hi : r ≤ Real.sqrt ((3 / 4 / ((M : ℝ) - 1)) *
      ((1 - sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ -
          2 * maxAbsEigenvalue H hH * δt - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2) /
       (2 - sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ -
          2 * maxAbsEigenvalue H hH * δt - 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2)))) :
    Real.sqrt (η / (16 * (M : ℝ))) * c_r ≤ r ∧
      r ≤ Real.sqrt (3 / (8 * ((M : ℝ) - 1))) ∧
      (11 / 2580480 : ℝ) * c_r ^ 4 * η ^ 4 / (M : ℝ) ^ 2 ≤
        variance (warmStartCost H δt ψ W σ φbar) (hypercubeUniform φbar r) := by
  have hM0 : 0 < M := lt_trans Nat.zero_lt_one hM
  set Em := maxAbsEigenvalue H hH
  set σ1 := σ ⟨0, hM0⟩
  set T := sigmaOverlapAvg σ1 ψ
  set A : ℝ := 1 - T - 2 * Em * δt - 2 * Em ^ 2 * δt ^ 2
  have hEm : 0 ≤ Em := maxAbsEigenvalue_nonneg H hH
  have hT_nonneg : 0 ≤ T := sigmaOverlapAvg_nonneg (hσ ⟨0, hM0⟩) ψ
  have h1mT_ge : η / 3 ≤ 1 - T :=
    one_sub_sigmaOverlapAvg_ge_of_gap (hσ ⟨0, hM0⟩) (hσ2 ⟨0, hM0⟩) hψ hη_pos hη_le hgap
  have hA_ge : η / 6 ≤ A := by dsimp only [A]; linarith
  have hA_pos : 0 < A := by linarith
  have hA_le_one : A ≤ 1 := by
    have hnn : 0 ≤ 2 * Em * δt + 2 * Em ^ 2 * δt ^ 2 := by positivity
    dsimp only [A]; linarith
  have h1A_eq : 2 - T - 2 * Em * δt - 2 * Em ^ 2 * δt ^ 2 = 1 + A := by dsimp only [A]; ring
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM0
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hM1_ge : (1 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  set R2 : ℝ := (3 / 4 / ((M : ℝ) - 1)) * (A / (1 + A))
  have hR2_lo : η / (16 * (M : ℝ)) ≤ R2 := by
    have hA_frac : η / 12 ≤ A / (1 + A) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have h34 : 3 / 4 / (M : ℝ) ≤ 3 / 4 / ((M : ℝ) - 1) := by
      rw [div_le_div_iff₀ hM_pos hM1_pos]; linarith
    have h1 : (3 / 4 / (M : ℝ)) * (η / 12) ≤ R2 :=
      mul_le_mul h34 hA_frac (by positivity) (by positivity)
    have h2 : η / (16 * (M : ℝ)) = (3 / 4 / (M : ℝ)) * (η / 12) := by
      field_simp [hM_pos.ne']
      ring
    linarith
  have hR2_hi : R2 ≤ 3 / (8 * ((M : ℝ) - 1)) := by
    have hA_frac : A / (1 + A) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    dsimp only [R2]
    have h1 := mul_le_mul_of_nonneg_left hA_frac (show 0 ≤ 3 / 4 / ((M : ℝ) - 1) by positivity)
    have h2 : 3 / 4 / ((M : ℝ) - 1) * (1 / 2) = 3 / (8 * ((M : ℝ) - 1)) := by
      field_simp [hM1_pos.ne']
      ring
    linarith
  have hR2_pos : 0 < R2 := lt_of_lt_of_le (by positivity) hR2_lo
  have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos hcr_pos (Real.sqrt_pos.mpr hR2_pos))
    (by simpa only [h1A_eq] using hr_lo)
  have hr_lo' : Real.sqrt (η / (16 * (M : ℝ))) * c_r ≤ r := by
    calc Real.sqrt (η / (16 * (M : ℝ))) * c_r
        = c_r * Real.sqrt (η / (16 * (M : ℝ))) := mul_comm _ _
      _ ≤ c_r * Real.sqrt R2 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR2_lo) hcr_pos.le
      _ ≤ r := by simpa only [h1A_eq] using hr_lo
  have hr_hi' : r ≤ Real.sqrt (3 / (8 * ((M : ℝ) - 1))) := by
    calc r ≤ Real.sqrt R2 := by simpa only [h1A_eq] using hr_hi
      _ ≤ Real.sqrt (3 / (8 * ((M : ℝ) - 1))) := Real.sqrt_le_sqrt hR2_hi
  refine ⟨hr_lo', hr_hi', ?_⟩
  have hδt_thm : 2 * Em * δt < Real.sqrt (3 - 2 * T) - 1 := by
    have hsq : (2 * Em * δt + 1) ^ 2 < 3 - 2 * T := by
      have : (2 * Em * δt + 1) ^ 2 = 1 + 4 * Em * δt + 4 * Em ^ 2 * δt ^ 2 := by ring
      linarith
    have hlt : 2 * Em * δt + 1 < Real.sqrt (3 - 2 * T) := by
      rw [← Real.sqrt_sq (show 0 ≤ 2 * Em * δt + 1 by positivity)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith
  have hr_sq_le : r ^ 2 ≤ (3 * (1 / 2 : ℝ) ^ 2 / ((M : ℝ) - 1)) * (A / (1 + A)) := by
    have hsq : r ^ 2 ≤ (Real.sqrt R2) ^ 2 :=
      pow_le_pow_left₀ hr_pos.le (by simpa only [h1A_eq] using hr_hi) 2
    rw [Real.sq_sqrt hR2_pos.le] at hsq
    have heq : (3 * (1 / 2 : ℝ) ^ 2 / ((M : ℝ) - 1)) * (A / (1 + A)) = R2 := by
      dsimp only [R2]; ring
    linarith
  have hthm := thm_var hM hr_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    H hH hδt_nonneg ψ hψ W σ hW hσ hσ2 φbar hδt_thm (by rwa [h1A_eq])
  have hr_sq_ge : c_r ^ 2 * (η / (16 * (M : ℝ))) ≤ r ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hr_lo' 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hr_pow4_ge : c_r ^ 4 * η ^ 2 / (256 * (M : ℝ) ^ 2) ≤ r ^ 4 := by
    have hsq := pow_le_pow_left₀ (by positivity) hr_sq_ge 2
    have hrew1 : (c_r ^ 2 * (η / (16 * (M : ℝ)))) ^ 2 =
        c_r ^ 4 * η ^ 2 / (256 * (M : ℝ) ^ 2) := by ring
    have hrew2 : (r ^ 2) ^ 2 = r ^ 4 := by ring
    linarith
  have h1m4r2_ge : (11 / 14 : ℝ) ≤ 1 - 4 * r ^ 2 / 7 := by
    have hr_sq_le38 : r ^ 2 ≤ 3 / 8 := by
      have h1 : r ^ 2 ≤ 3 / (8 * ((M : ℝ) - 1)) := by
        have hsq := pow_le_pow_left₀ hr_pos.le hr_hi' 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have h2 : 3 / (8 * ((M : ℝ) - 1)) ≤ 3 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    linarith
  have hA_sq_ge : η ^ 2 / 36 ≤ A ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hA_ge 2
    have hrew : (η / 6) ^ 2 = η ^ 2 / 36 := by ring
    linarith
  have hfactor : (11 / 2580480 : ℝ) * c_r ^ 4 * η ^ 4 / (M : ℝ) ^ 2 ≤
      4 * r ^ 4 / 45 * (1 - 4 * r ^ 2 / 7) * (1 - (1 / 2 : ℝ) ^ 2) ^ 2 * A ^ 2 := by
    have h1 : 4 * (c_r ^ 4 * η ^ 2 / (256 * (M : ℝ) ^ 2)) / 45 * (11 / 14) *
        (1 - (1 / 2 : ℝ) ^ 2) ^ 2 * (η ^ 2 / 36) ≤
        4 * r ^ 4 / 45 * (1 - 4 * r ^ 2 / 7) * (1 - (1 / 2 : ℝ) ^ 2) ^ 2 * A ^ 2 := by
      have ha : 4 * (c_r ^ 4 * η ^ 2 / (256 * (M : ℝ) ^ 2)) / 45 ≤ 4 * r ^ 4 / 45 := by linarith
      have hb : 4 * (c_r ^ 4 * η ^ 2 / (256 * (M : ℝ) ^ 2)) / 45 * (11 / 14) ≤
          4 * r ^ 4 / 45 * (1 - 4 * r ^ 2 / 7) :=
        mul_le_mul ha h1m4r2_ge (by norm_num) (by positivity)
      have hc : 4 * (c_r ^ 4 * η ^ 2 / (256 * (M : ℝ) ^ 2)) / 45 * (11 / 14) *
          (1 - (1 / 2 : ℝ) ^ 2) ^ 2 ≤
          4 * r ^ 4 / 45 * (1 - 4 * r ^ 2 / 7) * (1 - (1 / 2 : ℝ) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      exact mul_le_mul hc hA_sq_ge (by positivity) (by positivity)
    have hconst : 4 * (c_r ^ 4 * η ^ 2 / (256 * (M : ℝ) ^ 2)) / 45 * (11 / 14) *
        (1 - (1 / 2 : ℝ) ^ 2) ^ 2 * (η ^ 2 / 36) =
        (11 / 2580480 : ℝ) * c_r ^ 4 * η ^ 4 / (M : ℝ) ^ 2 := by
      ring
    linarith
  exact hfactor.trans hthm

/-- **Theorem 2 (fixed-gap `Θ(1/√M)` perturbation scaling, `main.tex:516, 574`)**: When a constant
gap `η₀ ∈ (0, 1]` holds, the explicit radius `r = √(η₀ / (16 M))` (`∈ Θ(1/√M)`) satisfies Theorem 2
for every `M ≥ 2` and yields `Var[C(φ)] ≥ (11 / 2580480) * η₀⁴ / M²` (`∈ Ω(1/M²)`). -/
theorem thm_var_const_gap_poly_scaling {M : ℕ} (hM : 1 < M)
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {δt η₀ : ℝ}
    (hδt_nonneg : 0 ≤ δt) (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ 1)
    (ψ : Fin 3 → EuclideanSpace ℂ ι) (hψ : ∀ j, ‖ψ j‖ = 1)
    (W σ : Fin M → Matrix ι ι ℂ)
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup ι ℂ)
    (hσ : ∀ i, (σ i).IsHermitian) (hσ2 : ∀ i, σ i * σ i = 1)
    (φbar : Fin M → ℝ)
    (hgap : ∃ j₀ : Fin 3,
      ‖inner ℂ (ψ j₀)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) (ψ j₀))‖ ≤
        1 - η₀)
    (hδt_small : 2 * maxAbsEigenvalue H hH * δt + 2 * maxAbsEigenvalue H hH ^ 2 * δt ^ 2 ≤
      (1 - sigmaOverlapAvg (σ ⟨0, lt_trans Nat.zero_lt_one hM⟩) ψ) / 2) :
    (11 / 2580480 : ℝ) * η₀ ^ 4 / (M : ℝ) ^ 2 ≤
      variance (warmStartCost H δt ψ W σ φbar)
        (hypercubeUniform φbar (Real.sqrt (η₀ / (16 * (M : ℝ))))) := by
  have hM0 : 0 < M := lt_trans Nat.zero_lt_one hM
  set Em := maxAbsEigenvalue H hH
  set σ1 := σ ⟨0, hM0⟩
  set T := sigmaOverlapAvg σ1 ψ
  set A : ℝ := 1 - T - 2 * Em * δt - 2 * Em ^ 2 * δt ^ 2
  set R2 : ℝ := (3 / 4 / ((M : ℝ) - 1)) * (A / (1 + A))
  set r : ℝ := Real.sqrt (η₀ / (16 * (M : ℝ)))
  have hEm : 0 ≤ Em := maxAbsEigenvalue_nonneg H hH
  have hT_nonneg : 0 ≤ T := sigmaOverlapAvg_nonneg (hσ ⟨0, hM0⟩) ψ
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM0
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have h1mT_ge : η₀ / 3 ≤ 1 - T :=
    one_sub_sigmaOverlapAvg_ge_of_gap (hσ ⟨0, hM0⟩) (hσ2 ⟨0, hM0⟩) hψ hη₀_pos hη₀_le hgap
  have hA_ge : η₀ / 6 ≤ A := by dsimp only [A]; linarith
  have hA_pos : 0 < A := by linarith
  have hA_le_one : A ≤ 1 := by
    have hnn : 0 ≤ 2 * Em * δt + 2 * Em ^ 2 * δt ^ 2 := by positivity
    dsimp only [A]; linarith
  have hR2_lo : η₀ / (16 * (M : ℝ)) ≤ R2 := by
    have hA_frac : η₀ / 12 ≤ A / (1 + A) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have h34 : 3 / 4 / (M : ℝ) ≤ 3 / 4 / ((M : ℝ) - 1) := by
      rw [div_le_div_iff₀ hM_pos hM1_pos]; linarith
    have h1 : (3 / 4 / (M : ℝ)) * (η₀ / 12) ≤ R2 :=
      mul_le_mul h34 hA_frac (by positivity) (by positivity)
    have h2 : η₀ / (16 * (M : ℝ)) = (3 / 4 / (M : ℝ)) * (η₀ / 12) := by
      field_simp [hM_pos.ne']
      ring
    linarith
  have h1A_eq : 2 - T - 2 * Em * δt - 2 * Em ^ 2 * δt ^ 2 = 1 + A := by dsimp only [A]; ring
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hδt_thm : 2 * Em * δt < Real.sqrt (3 - 2 * T) - 1 := by
    have hsq : (2 * Em * δt + 1) ^ 2 < 3 - 2 * T := by
      have : (2 * Em * δt + 1) ^ 2 = 1 + 4 * Em * δt + 4 * Em ^ 2 * δt ^ 2 := by ring
      linarith
    have hlt : 2 * Em * δt + 1 < Real.sqrt (3 - 2 * T) := by
      rw [← Real.sqrt_sq (show 0 ≤ 2 * Em * δt + 1 by positivity)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    linarith
  have hr_sq_eq : r ^ 2 = η₀ / (16 * (M : ℝ)) := Real.sq_sqrt (by positivity)
  have hr_le : r ^ 2 ≤ (3 * (1 / 2 : ℝ) ^ 2 / ((M : ℝ) - 1)) * (A / (1 + A)) := by
    have heq : (3 * (1 / 2 : ℝ) ^ 2 / ((M : ℝ) - 1)) * (A / (1 + A)) = R2 := by
      dsimp only [R2]; ring
    linarith
  have hthm := thm_var hM hr_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    H hH hδt_nonneg ψ hψ W σ hW hσ hσ2 φbar hδt_thm (by rwa [h1A_eq])
  have hr_pow4 : r ^ 4 = η₀ ^ 2 / (256 * (M : ℝ) ^ 2) := by
    have : r ^ 4 = (r ^ 2) ^ 2 := by ring
    rw [this, hr_sq_eq]; ring
  have h1m4r2 : (11 / 14 : ℝ) ≤ 1 - 4 * r ^ 2 / 7 := by
    have hr_le38 : r ^ 2 ≤ 3 / 8 := by
      rw [hr_sq_eq]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith
    linarith
  have hA_sq : η₀ ^ 2 / 36 ≤ A ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hA_ge 2
    have hrew : (η₀ / 6) ^ 2 = η₀ ^ 2 / 36 := by ring
    linarith
  have hfactor : (11 / 2580480 : ℝ) * η₀ ^ 4 / (M : ℝ) ^ 2 ≤
      4 * r ^ 4 / 45 * (1 - 4 * r ^ 2 / 7) * (1 - (1 / 2 : ℝ) ^ 2) ^ 2 * A ^ 2 := by
    rw [hr_pow4]
    have h1 : 4 * (η₀ ^ 2 / (256 * (M : ℝ) ^ 2)) / 45 * (11 / 14) *
        (1 - (1 / 2 : ℝ) ^ 2) ^ 2 * (η₀ ^ 2 / 36) ≤
        4 * (η₀ ^ 2 / (256 * (M : ℝ) ^ 2)) / 45 * (1 - 4 * r ^ 2 / 7) *
          (1 - (1 / 2 : ℝ) ^ 2) ^ 2 * A ^ 2 := by
      have ha : 4 * (η₀ ^ 2 / (256 * (M : ℝ) ^ 2)) / 45 * (11 / 14) ≤
          4 * (η₀ ^ 2 / (256 * (M : ℝ) ^ 2)) / 45 * (1 - 4 * r ^ 2 / 7) :=
        mul_le_mul_of_nonneg_left h1m4r2 (by positivity)
      have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg (1 - (1 / 2 : ℝ) ^ 2))
      exact mul_le_mul hb hA_sq (by positivity) (by positivity)
    have hconst : 4 * (η₀ ^ 2 / (256 * (M : ℝ) ^ 2)) / 45 * (11 / 14) *
        (1 - (1 / 2 : ℝ) ^ 2) ^ 2 * (η₀ ^ 2 / 36) =
        (11 / 2580480 : ℝ) * η₀ ^ 4 / (M : ℝ) ^ 2 := by
      ring
    linarith
  exact hfactor.trans hthm

end Papers.arxiv_2509_06360
