module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Cacace, Alessio Oliviero, Mario
   Pezzella, "Modified Patankar Semi-Lagrangian Scheme for the Optimal Control of
   Production-Destruction Systems", arXiv:2501.13085v1, https://arxiv.org/abs/2501.13085v1, DOI:
   https://doi.org/10.1007/s10915-025-03167-7. Original paper copyright (c) 2025-2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13085.DynamicProgramming
public import Papers.arxiv_2501_13085.PatankarIntegrator

/-!
# Modified Patankar Semi-Lagrangian Convergence, Sharpness, and Case-Study Bounds

Formalizes Theorem 5 (Eq. (3.19)), its concrete Kuhn simplicial and multilinear box grid
instantiations, the Hölder-terminal sharpness counterexample demonstrating necessity of Lipschitz
terminal cost for the $O(\sqrt{\Delta t} + \Delta x / \sqrt{\Delta t})$ rate, and end-to-end
MPSL convergence bounds for the enzyme-reaction (Table 1) and SIRD epidemic (Table 3) case studies
of S. Cacace, A. Oliviero, and M. Pezzella, *"Modified Patankar Semi-Lagrangian Scheme for the
Optimal Control of Production-Destruction Systems"* (`arXiv:2501.13085v1`) in
`namespace Papers.arxiv_2501_13085` under standard Lean axioms.

## Main declarations

- General MPSL convergence & HJB viscosity estimate: `cpdsMPSL_error_le_valueFunction`,
  `cpdsMPSL_error_estimate`.
- Concrete spatial mesh instantiations: `cpdsMPSL_kuhnSimplex_error_estimate`,
  `cpdsMPSL_multilinearBox_error_estimate`.
- Sharpness / erratum counterexample for non-Lipschitz Hölder terminal cost:
  `erratum_thm5_holder_terminal_breaks_sqrt_rate`.
- End-to-end case-study MPSL convergence: `table1_enzyme_mpsl_convergence`,
  `table3_sird_mpsl_convergence`.

## Source correspondence

`Pezzella_Cacace_Oliviero.tex` (`arXiv:2501.13085v1`), Section 3 (lines 422–434) and
Section 4 (lines 652–721, 828–893):
- Theorem 5, Eq. (3.19) (lines 422–429):
  `cpdsMPSL_error_le_valueFunction`, `cpdsMPSL_error_estimate`,
  `cpdsMPSL_kuhnSimplex_error_estimate`, `cpdsMPSL_multilinearBox_error_estimate`.
- Lipschitz-cost sharpness beyond Remark 3.1 (lines 431–433):
  `erratum_thm5_holder_terminal_breaks_sqrt_rate`.
- Table 1, Table 3: `table1_enzyme_mpsl_convergence`, `table3_sird_mpsl_convergence`.

## Formalization notes

Documented in `README.md#formalization-notes`:
- Theorem 5 (lines 423–429): the theorem statement omits explicit global Lipschitz / boundedness
  assumptions on $\ell$ and $\varphi$ (and nonnegativity $\mathcal{P}(\bm{a}) \ge 0$ on $A$);
  `erratum_thm5_holder_terminal_breaks_sqrt_rate` exhibits a bounded $1/4$-Hölder terminal cost
  satisfying all Section 2.1 uniform-continuity assumptions whose error is $\Omega(\Delta t^{1/4})$
  along $\Delta x = 2\Delta t$, breaking any $O(\sqrt{\Delta t} + \Delta x/\sqrt{\Delta t})$ bound.
  The repaired theorems also strengthen trace-zero Eq. (2.10) to transpose balance
  $\mathcal{P}(\bm{a}) = \mathcal{D}(\bm{a})^\top$ on $A$ and hold unconditionally on
  `invariantSubsimplex y₀` (or on `omegaBox` under explicit box-invariance hypotheses).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Elementwise NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2501_13085

/-! ### 1. MPSL convergence on `invariantSubsimplex y₀` and backward HJB viscosity uniqueness -/

section MPSLConvergence

private lemma coord_sub_le_norm {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    |x i - y i| ≤ ‖x - y‖ := by
  simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i

private lemma clamp01_sub_le (a b : ℝ) :
    |max 0 (min a 1) - max 0 (min b 1)| ≤ |a - b| := by
  simpa [Real.dist_eq] using ((LipschitzWith.const (0 : ℝ)).max
    (LipschitzWith.id.min (LipschitzWith.const (1 : ℝ)))).dist_le_mul a b

private lemma gridTime_mem_Icc {t₀ tf : ℝ} (ht : t₀ < tf) (ht₀ : 0 ≤ t₀)
    {nBar n : ℕ} (hnBar : 1 ≤ nBar) (hn : n ≤ nBar) :
    t₀ + (n : ℝ) * ((tf - t₀) / (nBar : ℝ)) ∈ Icc 0 tf := by
  have hnBar_pos : (0 : ℝ) < (nBar : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔt_pos : 0 ≤ (tf - t₀) / (nBar : ℝ) := div_nonneg (sub_nonneg.mpr ht.le) hnBar_pos.le
  have hmul : (n : ℝ) * ((tf - t₀) / (nBar : ℝ)) ≤ tf - t₀ :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hΔt_pos).trans_eq
      (mul_div_cancel₀ (tf - t₀) hnBar_pos.ne')
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg n) hΔt_pos], by linarith⟩

/-- **MPSL value-function convergence on `invariantSubsimplex y₀`**: under standing PDS rate
assumptions, Lipschitz `P, D`, nonempty compact `A`, continuous nonnegative transpose-balanced
`Pc, Dc`, bounded Lipschitz `ℓ, φ`, and `C_I ≥ 0`, there exists `C > 0` independent of `nBar ≥ 1`,
`Δx > 0`, `nodes`, and `interp` such that every monotone quadratic-accurate interpolator satisfies
`|cpdsValueFunction ... (nodes i) (t₀ + n * Δt) - cpdsMPSLGrid ... n i| ≤ C * (√Δt + Δx / √Δt)`.
-/
theorem cpdsMPSL_error_le_valueFunction {N M : ℕ} {t₀ tf : ℝ} (ht : t₀ < tf) (ht₀ : 0 ≤ t₀)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin N))
    {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ} (hPDS : IsPDSRateSystem P D)
    {LP LD : ℝ≥0} (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    {A : Set (EuclideanSpace ℝ (Fin M))} (hA_ne : A.Nonempty) (hA : IsCompact A)
    {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
    (hPc_cont : ContinuousOn Pc A) (hDc_cont : ContinuousOn Dc A)
    (hPc_nn : ∀ a ∈ A, (Pc a).IsEntrywiseNonneg) (hPcDc : ∀ a ∈ A, Pc a = (Dc a)ᵀ)
    {ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {C_I M_ℓ L_ℓ M_φ L_φ : ℝ}
    (hCI : 0 ≤ C_I) (hLℓ : 0 ≤ L_ℓ)
    (hℓ_cont : ContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd_all : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hℓ_bnd : ∀ x ∈ invariantSubsimplex y₀, ∀ a ∈ A, ∀ t ∈ Icc t₀ tf, |ℓ x a t| ≤ M_ℓ)
    (hℓ_lip : ∀ x ∈ invariantSubsimplex y₀, ∀ y ∈ invariantSubsimplex y₀, ∀ a ∈ A,
      ∀ s ∈ Icc t₀ tf, ∀ t ∈ Icc t₀ tf, |ℓ x a s - ℓ y a t| ≤ L_ℓ * (‖x - y‖ + |s - t|))
    (hφ_bdd_all : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ)
    (hφ_bnd : ∀ x ∈ invariantSubsimplex y₀, |φ x| ≤ M_φ)
    (hφ_lip : ∀ x ∈ invariantSubsimplex y₀, ∀ y ∈ invariantSubsimplex y₀,
      |φ x - φ y| ≤ L_φ * ‖x - y‖) :
    ∃ C > 0, ∀ {nBar : ℕ} (_hnBar : 1 ≤ nBar) {Δx : ℝ} (_hΔx : 0 < Δx)
      {κ : Type*} {nodes : κ → EuclideanSpace ℝ (Fin N)}
      {interp : (κ → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ}
      (_hI : NumericalAnalysis.IsMonotoneQuadraticInterpolatorOn (invariantSubsimplex y₀)
        nodes Δx C_I interp)
      {n : ℕ} (_hn : n ≤ nBar) (i : κ),
      let Δt := (tf - t₀) / (nBar : ℝ)
      |cpdsValueFunction P D Pc Dc A ℓ φ tf (nodes i) (t₀ + (n : ℝ) * Δt) -
        cpdsMPSLGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ n i| ≤
        C * (Real.sqrt Δt + Δx / Real.sqrt Δt) := by
  obtain ⟨Mc_raw, hMc_raw⟩ := hA.exists_bound_of_continuousOn hPc_cont
  have hPc_bnd : ∀ a ∈ A, ∀ i j : Fin N, |Pc a i j| ≤ max Mc_raw 0 := fun a ha i j ↦ by
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_apply_le_norm (Pc a)).trans ((hMc_raw a ha).trans (le_max_left _ _))
  have hP_lip : ∀ x ∈ invariantSubsimplex y₀, ∀ y ∈ invariantSubsimplex y₀, ∀ i j : Fin N,
      |P x i j - P y i j| ≤ (LP : ℝ) * ‖x - y‖ := fun x _ y _ i j ↦ by
    rw [← Real.norm_eq_abs, ← Matrix.sub_apply]
    exact (Matrix.norm_apply_le_norm (P x - P y)).trans
      (by simpa only [dist_eq_norm] using hLP.dist_le_mul x y)
  have hPc_nn' : ∀ a ∈ A, ∀ i j : Fin N, i ≠ j → 0 ≤ Pc a i j :=
    fun a ha i j _ ↦ (hPc_nn a ha).apply i j
  have h_trace : ∀ x ∈ ODE.nonnegOrthant (Fin N), ∀ a ∈ A,
      (P x * ((Pc a)ᵀ - Dc a)).trace = 0 := fun _ _ a ha ↦ by
    rw [hPcDc a ha, Matrix.transpose_transpose, sub_self, Matrix.mul_zero, Matrix.trace_zero]
  have h_sub : ∀ x ∈ invariantSubsimplex y₀, x ∈ ODE.nonnegOrthant (Fin N) :=
    fun _ hx ↦ invariantSubsimplex_subset_nonnegOrthant y₀ hx
  exact NumericalAnalysis.mpslGrid_error_le (M := totalMass y₀) ht (totalMass_nonneg hy₀) hA_ne
    (C_I := C_I) (L_P := (LP : ℝ)) (M_c := max Mc_raw 0) (M_ℓ := M_ℓ) (L_ℓ := L_ℓ) (M_φ := M_φ)
    (L_φ := L_φ) hCI LP.2 (le_max_right _ _) hLℓ (fun x hx ↦ (hPDS.1.1 x (h_sub x hx)).1)
    (fun x hx i ↦ hPDS.diag_zero_P (h_sub x hx) i) (fun x hx ↦ hPDS.transpose_eq (h_sub x hx))
    (fun x hx i j hxj ↦ hPDS.P_eq_zero_of_coord_zero (h_sub x hx) i hxj)
    hP_lip hPc_nn hPcDc hPc_bnd hℓ_bnd hℓ_lip hφ_bnd hφ_lip
    (fun y _ ↦ cpdsValueFunction_terminal hA_ne ℓ φ tf y)
    (fun t₁ ht₁ t₂ ht₂ ht₁₂ y hy a ha ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := cpds_dpp_subsimplex_upper hPDS hLP hLD hA hPc_cont hDc_cont
        hPc_nn' h_trace hℓ_cont hℓ_bdd_all hφ_bdd_all ht₀ ht₁ ht₂ ht₁₂.le hy ha
      exact ⟨_, h1, h2, h3, h4⟩)
    (fun t₁ ht₁ t₂ ht₂ ht₁₂ y hy η hη ↦ by
      obtain ⟨α, _, h1, h2, h3, h4⟩ := cpds_dpp_subsimplex_lower hPDS hLP hLD hA_ne hA hPc_cont
        hDc_cont hPc_nn' h_trace hℓ_cont hℓ_bdd_all hφ_bdd_all ht₀ ht₁ ht₂ ht₁₂.le hy hη
      exact ⟨α, _, h1, h2, h3, h4⟩)

/-- **MPSL HJB viscosity convergence**: when in addition `ℓ` is uniformly continuous on
`univ ×ˢ A ×ˢ Icc 0 tf` and `φ` is uniformly continuous on `EuclideanSpace ℝ (Fin N)`, there exists
`C > 0` independent of `nBar ≥ 1`, `Δx > 0`, `nodes`, `interp`, and `u` such that for **every**
bounded continuous backward HJB viscosity solution `u` on `Ioo 0 tf ×ˢ univ` with `u tf x = φ x`,
`|u (t₀ + n * Δt) (nodes i) - cpdsMPSLGrid ... n i| ≤ C * (√Δt + Δx / √Δt)`. -/
theorem cpdsMPSL_error_estimate {N M : ℕ} {t₀ tf : ℝ} (ht : t₀ < tf) (ht₀ : 0 ≤ t₀)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin N))
    {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ} (hPDS : IsPDSRateSystem P D)
    {LP LD : ℝ≥0} (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    {A : Set (EuclideanSpace ℝ (Fin M))} (hA_ne : A.Nonempty) (hA : IsCompact A)
    {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
    (hPc_cont : ContinuousOn Pc A) (hDc_cont : ContinuousOn Dc A)
    (hPc_nn : ∀ a ∈ A, (Pc a).IsEntrywiseNonneg) (hPcDc : ∀ a ∈ A, Pc a = (Dc a)ᵀ)
    {ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {C_I M_ℓ L_ℓ M_φ L_φ : ℝ}
    (hCI : 0 ≤ C_I) (hLℓ : 0 ≤ L_ℓ)
    (hℓ_uc : UniformContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd_all : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hℓ_bnd : ∀ x ∈ invariantSubsimplex y₀, ∀ a ∈ A, ∀ t ∈ Icc t₀ tf, |ℓ x a t| ≤ M_ℓ)
    (hℓ_lip : ∀ x ∈ invariantSubsimplex y₀, ∀ y ∈ invariantSubsimplex y₀, ∀ a ∈ A,
      ∀ s ∈ Icc t₀ tf, ∀ t ∈ Icc t₀ tf, |ℓ x a s - ℓ y a t| ≤ L_ℓ * (‖x - y‖ + |s - t|))
    (hφ_uc : UniformContinuous φ) (hφ_bdd_all : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ)
    (hφ_bnd : ∀ x ∈ invariantSubsimplex y₀, |φ x| ≤ M_φ)
    (hφ_lip : ∀ x ∈ invariantSubsimplex y₀, ∀ y ∈ invariantSubsimplex y₀,
      |φ x - φ y| ≤ L_φ * ‖x - y‖) :
    ∃ C > 0, ∀ {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      ContinuousOn (Function.uncurry u) (Icc 0 tf ×ˢ univ) →
      (∃ Mu, ∀ t ∈ Icc 0 tf, ∀ x : EuclideanSpace ℝ (Fin N), |u t x| ≤ Mu) →
      Dynamics.IsBackwardHJSolutionOn (cpdsHamiltonian P D Pc Dc A ℓ) (Ioo 0 tf) univ u →
      (∀ x : EuclideanSpace ℝ (Fin N), u tf x = φ x) →
      ∀ {nBar : ℕ} (_hnBar : 1 ≤ nBar) {Δx : ℝ} (_hΔx : 0 < Δx)
        {κ : Type*} {nodes : κ → EuclideanSpace ℝ (Fin N)}
        {interp : (κ → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ}
        (_hI : NumericalAnalysis.IsMonotoneQuadraticInterpolatorOn (invariantSubsimplex y₀)
          nodes Δx C_I interp)
        {n : ℕ} (_hn : n ≤ nBar) (i : κ),
        let Δt := (tf - t₀) / (nBar : ℝ)
        |u (t₀ + (n : ℝ) * Δt) (nodes i) -
          cpdsMPSLGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ n i| ≤
          C * (Real.sqrt Δt + Δx / Real.sqrt Δt) := by
  obtain ⟨C, hC, hbound⟩ := cpdsMPSL_error_le_valueFunction ht ht₀ hy₀ hPDS hLP hLD hA_ne hA
    hPc_cont hDc_cont hPc_nn hPcDc hCI hLℓ hℓ_uc.continuousOn hℓ_bdd_all hℓ_bnd hℓ_lip
    hφ_bdd_all hφ_bnd hφ_lip
  refine ⟨C, hC, fun {u} hu_cont hu_bdd hu_sol hu_term nBar hnBar Δx hΔx κ nodes interp
      hI n hn i ↦ ?_⟩
  have heq := eq_cpdsValueFunction_of_isBackwardHJSolutionOn (lt_of_le_of_lt ht₀ ht) hLP hLD hA_ne
    hA hPc_cont hDc_cont hℓ_uc hℓ_bdd_all hφ_uc hφ_bdd_all hu_cont hu_bdd hu_sol hu_term
    (t₀ + (n : ℝ) * ((tf - t₀) / (nBar : ℝ))) (gridTime_mem_Icc ht ht₀ hnBar hn) (nodes i)
  simpa only [← heq] using hbound hnBar hΔx hI hn i

/-- **Kuhn simplicial $\mathbb{P}_1$ MPSL convergence**: specializes `cpdsMPSL_error_estimate` to
`simplexGridNode (Fin N) (totalMass y₀) m` (`1 ≤ m`, `0 < totalMass y₀`, `Δx = totalMass y₀ / m`)
and `kuhnSimplexInterp (totalMass y₀) m` on `invariantSubsimplex y₀`. -/
theorem cpdsMPSL_kuhnSimplex_error_estimate {N M : ℕ} {t₀ tf : ℝ} (ht : t₀ < tf) (ht₀ : 0 ≤ t₀)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin N))
    (hmass : 0 < totalMass y₀)
    {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ} (hPDS : IsPDSRateSystem P D)
    {LP LD : ℝ≥0} (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    {A : Set (EuclideanSpace ℝ (Fin M))} (hA_ne : A.Nonempty) (hA : IsCompact A)
    {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
    (hPc_cont : ContinuousOn Pc A) (hDc_cont : ContinuousOn Dc A)
    (hPc_nn : ∀ a ∈ A, (Pc a).IsEntrywiseNonneg) (hPcDc : ∀ a ∈ A, Pc a = (Dc a)ᵀ)
    {ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {M_ℓ L_ℓ M_φ L_φ : ℝ} (hLℓ : 0 ≤ L_ℓ)
    (hℓ_uc : UniformContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd_all : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hℓ_bnd : ∀ x ∈ invariantSubsimplex y₀, ∀ a ∈ A, ∀ t ∈ Icc t₀ tf, |ℓ x a t| ≤ M_ℓ)
    (hℓ_lip : ∀ x ∈ invariantSubsimplex y₀, ∀ y ∈ invariantSubsimplex y₀, ∀ a ∈ A,
      ∀ s ∈ Icc t₀ tf, ∀ t ∈ Icc t₀ tf, |ℓ x a s - ℓ y a t| ≤ L_ℓ * (‖x - y‖ + |s - t|))
    (hφ_uc : UniformContinuous φ) (hφ_bdd_all : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ)
    (hφ_bnd : ∀ x ∈ invariantSubsimplex y₀, |φ x| ≤ M_φ)
    (hφ_lip : ∀ x ∈ invariantSubsimplex y₀, ∀ y ∈ invariantSubsimplex y₀,
      |φ x - φ y| ≤ L_φ * ‖x - y‖) :
    ∃ C > 0, ∀ {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      ContinuousOn (Function.uncurry u) (Icc 0 tf ×ˢ univ) →
      (∃ Mu, ∀ t ∈ Icc 0 tf, ∀ x : EuclideanSpace ℝ (Fin N), |u t x| ≤ Mu) →
      Dynamics.IsBackwardHJSolutionOn (cpdsHamiltonian P D Pc Dc A ℓ) (Ioo 0 tf) univ u →
      (∀ x : EuclideanSpace ℝ (Fin N), u tf x = φ x) →
      ∀ {nBar m : ℕ} (_hnBar : 1 ≤ nBar) (_hm : 1 ≤ m) {n : ℕ} (_hn : n ≤ nBar)
        (i : NumericalAnalysis.SimplexGridIndex (Fin N) m),
        let Δt := (tf - t₀) / (nBar : ℝ)
        let Δx := totalMass y₀ / (m : ℝ)
        |u (t₀ + (n : ℝ) * Δt) (NumericalAnalysis.simplexGridNode (Fin N) (totalMass y₀) m i) -
          cpdsMPSLGrid t₀ tf nBar A (NumericalAnalysis.simplexGridNode (Fin N) (totalMass y₀) m)
            P D Pc Dc (NumericalAnalysis.kuhnSimplexInterp (totalMass y₀) m) ℓ φ n i| ≤
          C * (Real.sqrt Δt + Δx / Real.sqrt Δt) := by
  obtain ⟨C, hC, hbound⟩ := cpdsMPSL_error_estimate ht ht₀ hy₀ hPDS hLP hLD hA_ne hA
    hPc_cont hDc_cont hPc_nn hPcDc (C_I := (N : ℝ)) (Nat.cast_nonneg N) hLℓ hℓ_uc hℓ_bdd_all
    hℓ_bnd hℓ_lip hφ_uc hφ_bdd_all hφ_bnd hφ_lip
  refine ⟨C, hC, fun {u} hu_cont hu_bdd hu_sol hu_term nBar m hnBar hm n hn i ↦ ?_⟩
  have hI : NumericalAnalysis.IsMonotoneQuadraticInterpolatorOn (invariantSubsimplex y₀)
      (NumericalAnalysis.simplexGridNode (Fin N) (totalMass y₀) m) (totalMass y₀ / (m : ℝ))
      (N : ℝ) (NumericalAnalysis.kuhnSimplexInterp (totalMass y₀) m) := by
    rw [invariantSubsimplex_eq_subsimplex]
    simpa only [Fintype.card_fin] using
      NumericalAnalysis.isMonotoneQuadraticInterpolatorOn_kuhnSimplexInterp (ι := Fin N) hmass hm
  exact hbound hu_cont hu_bdd hu_sol hu_term hnBar
    (div_pos hmass (Nat.cast_pos.mpr (by omega))) hI hn i

/-- **Multilinear $\mathbb{Q}_1$ box MPSL convergence**: on any hypercube `omegaBox (Fin N) M_box`
(`M_box > 0`) with `boxGridNode (Fin N) M_box m` (`1 ≤ m`, `Δx = M_box / m`) and
`multilinearBoxInterp M_box m`, provided `P, D` are Lipschitz, `cpdsMpeFoot` leaves `omegaBox`
invariant, `cpdsField` is bounded Lipschitz on `omegaBox` with $O(\Delta t^2)$ MPE consistency,
and the box-restricted DPP holds, `u` and `cpdsMPSLGrid` converge at rate
$O(\sqrt{\Delta t} + \Delta x / \sqrt{\Delta t})$. -/
theorem cpdsMPSL_multilinearBox_error_estimate {N M : ℕ} {t₀ tf M_box : ℝ}
    (ht : t₀ < tf) (ht₀ : 0 ≤ t₀) (hM : 0 < M_box)
    {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {LP LD : ℝ≥0} (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D)
    {A : Set (EuclideanSpace ℝ (Fin M))} (hA_ne : A.Nonempty) (hA : IsCompact A)
    {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
    (hPc_cont : ContinuousOn Pc A) (hDc_cont : ContinuousOn Dc A)
    (hstep_box : ∀ Δt ∈ Ioc 0 (tf - t₀), ∀ x ∈ NumericalAnalysis.omegaBox (Fin N) M_box,
      ∀ a ∈ A, cpdsMpeFoot Δt P D Pc Dc x a ∈ NumericalAnalysis.omegaBox (Fin N) M_box)
    {ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {M_ℓ L_ℓ M_φ L_φ M_F L_F C_S : ℝ}
    (hMF : 0 ≤ M_F) (hLF : 0 ≤ L_F) (hCS : 0 ≤ C_S) (hLℓ : 0 ≤ L_ℓ)
    (hF_bnd : ∀ x ∈ NumericalAnalysis.omegaBox (Fin N) M_box, ∀ a ∈ A,
      ‖cpdsField P D Pc Dc x a‖ ≤ M_F)
    (hF_lip : ∀ x ∈ NumericalAnalysis.omegaBox (Fin N) M_box,
      ∀ y ∈ NumericalAnalysis.omegaBox (Fin N) M_box, ∀ a ∈ A,
      ‖cpdsField P D Pc Dc x a - cpdsField P D Pc Dc y a‖ ≤ L_F * ‖x - y‖)
    (hstep_cons : ∀ Δt ∈ Ioc 0 (tf - t₀), ∀ x ∈ NumericalAnalysis.omegaBox (Fin N) M_box,
      ∀ a ∈ A,
      ‖cpdsMpeFoot Δt P D Pc Dc x a - (x + Δt • cpdsField P D Pc Dc x a)‖ ≤ C_S * Δt ^ 2)
    (hℓ_uc : UniformContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd_all : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hℓ_bnd : ∀ x ∈ NumericalAnalysis.omegaBox (Fin N) M_box, ∀ a ∈ A, ∀ t ∈ Icc t₀ tf,
      |ℓ x a t| ≤ M_ℓ)
    (hℓ_lip : ∀ x ∈ NumericalAnalysis.omegaBox (Fin N) M_box,
      ∀ y ∈ NumericalAnalysis.omegaBox (Fin N) M_box, ∀ a ∈ A,
      ∀ s ∈ Icc t₀ tf, ∀ t ∈ Icc t₀ tf, |ℓ x a s - ℓ y a t| ≤ L_ℓ * (‖x - y‖ + |s - t|))
    (hφ_uc : UniformContinuous φ) (hφ_bdd_all : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ)
    (hφ_bnd : ∀ x ∈ NumericalAnalysis.omegaBox (Fin N) M_box, |φ x| ≤ M_φ)
    (hφ_lip : ∀ x ∈ NumericalAnalysis.omegaBox (Fin N) M_box,
      ∀ y ∈ NumericalAnalysis.omegaBox (Fin N) M_box, |φ x - φ y| ≤ L_φ * ‖x - y‖)
    (hbox_dpp_upper : ∀ t₁ ∈ Icc t₀ tf, ∀ t₂ ∈ Icc t₀ tf, t₁ < t₂ →
      ∀ y ∈ NumericalAnalysis.omegaBox (Fin N) M_box, ∀ a ∈ A,
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin N),
        (∀ s ∈ Icc t₁ t₂, γ s ∈ NumericalAnalysis.omegaBox (Fin N) M_box) ∧
        (∀ s ∈ Icc t₁ t₂,
          IntervalIntegrable (fun τ ↦ cpdsField P D Pc Dc (γ τ) a) volume t₁ s ∧
          γ s = y + ∫ τ in t₁..s, cpdsField P D Pc Dc (γ τ) a) ∧
        IntervalIntegrable (fun τ ↦ ℓ (γ τ) a τ) volume t₁ t₂ ∧
        cpdsValueFunction P D Pc Dc A ℓ φ tf y t₁ ≤
          (∫ s in t₁..t₂, ℓ (γ s) a s) +
          cpdsValueFunction P D Pc Dc A ℓ φ tf (γ t₂) t₂)
    (hbox_dpp_lower : ∀ t₁ ∈ Icc t₀ tf, ∀ t₂ ∈ Icc t₀ tf, t₁ < t₂ →
      ∀ y ∈ NumericalAnalysis.omegaBox (Fin N) M_box, ∀ η > 0,
      ∃ (α : ℝ → EuclideanSpace ℝ (Fin M)) (γ : ℝ → EuclideanSpace ℝ (Fin N)),
        (∀ s ∈ Icc t₁ t₂, α s ∈ A ∧ γ s ∈ NumericalAnalysis.omegaBox (Fin N) M_box) ∧
        (∀ s ∈ Icc t₁ t₂,
          IntervalIntegrable (fun τ ↦ cpdsField P D Pc Dc (γ τ) (α τ)) volume t₁ s ∧
          γ s = y + ∫ τ in t₁..s, cpdsField P D Pc Dc (γ τ) (α τ)) ∧
        IntervalIntegrable (fun τ ↦ ℓ (γ τ) (α τ) τ) volume t₁ t₂ ∧
        (∫ s in t₁..t₂, ℓ (γ s) (α s) s) +
          cpdsValueFunction P D Pc Dc A ℓ φ tf (γ t₂) t₂ ≤
          cpdsValueFunction P D Pc Dc A ℓ φ tf y t₁ + η) :
    ∃ C > 0, ∀ {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      ContinuousOn (Function.uncurry u) (Icc 0 tf ×ˢ univ) →
      (∃ Mu, ∀ t ∈ Icc 0 tf, ∀ x : EuclideanSpace ℝ (Fin N), |u t x| ≤ Mu) →
      Dynamics.IsBackwardHJSolutionOn (cpdsHamiltonian P D Pc Dc A ℓ) (Ioo 0 tf) univ u →
      (∀ x : EuclideanSpace ℝ (Fin N), u tf x = φ x) →
      ∀ {nBar m : ℕ} (_hnBar : 1 ≤ nBar) (_hm : 1 ≤ m) {n : ℕ} (_hn : n ≤ nBar)
        (i : Fin N → Fin (m + 1)),
        let Δt := (tf - t₀) / (nBar : ℝ)
        let Δx := M_box / (m : ℝ)
        |u (t₀ + (n : ℝ) * Δt) (NumericalAnalysis.boxGridNode (Fin N) M_box m i) -
          cpdsMPSLGrid t₀ tf nBar A (NumericalAnalysis.boxGridNode (Fin N) M_box m)
            P D Pc Dc (NumericalAnalysis.multilinearBoxInterp M_box m) ℓ φ n i| ≤
          C * (Real.sqrt Δt + Δx / Real.sqrt Δt) := by
  obtain ⟨C, hC, hbound⟩ := NumericalAnalysis.slBellmanGrid_error_le (ι := Fin N)
    (U := EuclideanSpace ℝ (Fin M)) (D := NumericalAnalysis.omegaBox (Fin N) M_box)
    (F := cpdsField P D Pc Dc) (step := fun Δt x a ↦ cpdsMpeFoot Δt P D Pc Dc x a)
    (v := cpdsValueFunction P D Pc Dc A ℓ φ tf) ht hA_ne (C_I := (N : ℝ))
    (Nat.cast_nonneg N) hMF hLF hCS hLℓ hF_bnd hF_lip hstep_box hstep_cons
    hℓ_bnd hℓ_lip hφ_bnd hφ_lip (fun y _ ↦ cpdsValueFunction_terminal hA_ne ℓ φ tf y)
    hbox_dpp_upper hbox_dpp_lower
  refine ⟨C, hC, fun {u} hu_cont hu_bdd hu_sol hu_term nBar m hnBar hm n hn i ↦ ?_⟩
  have heq := eq_cpdsValueFunction_of_isBackwardHJSolutionOn (lt_of_le_of_lt ht₀ ht) hLP hLD hA_ne
    hA hPc_cont hDc_cont hℓ_uc hℓ_bdd_all hφ_uc hφ_bdd_all hu_cont hu_bdd hu_sol hu_term
    (t₀ + (n : ℝ) * ((tf - t₀) / (nBar : ℝ))) (gridTime_mem_Icc ht ht₀ hnBar hn)
    (NumericalAnalysis.boxGridNode (Fin N) M_box m i)
  have hI : NumericalAnalysis.IsMonotoneQuadraticInterpolatorOn
      (NumericalAnalysis.omegaBox (Fin N) M_box) (NumericalAnalysis.boxGridNode (Fin N) M_box m)
      (M_box / (m : ℝ)) (N : ℝ) (NumericalAnalysis.multilinearBoxInterp M_box m) := by
    simpa only [Fintype.card_fin] using
      NumericalAnalysis.isMonotoneQuadraticInterpolatorOn_multilinearBoxInterp (ι := Fin N) hM hm
  have hb := hbound hnBar (div_pos hM (Nat.cast_pos.mpr (by omega))) hI hn i
  simpa only [← heq, cpdsMPSLGrid_def, NumericalAnalysis.mpslGrid_def, cpdsMpeFoot_def] using hb

end MPSLConvergence

/-! ### 2. Theorem 5 sharpness / erratum counterexample (non-Lipschitz Hölder terminal cost) -/

section HolderSharpnessCounterexample

private noncomputable def clampTwoS5 (r : ℝ) : ℝ := max 0 (min r 2)
private lemma clampTwoS5_nonneg (r : ℝ) : 0 ≤ clampTwoS5 r := le_max_left 0 _
private lemma clampTwoS5_of_mem {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) : clampTwoS5 r = r := by
  simp [clampTwoS5, min_eq_left h2, max_eq_right h0]
private lemma abs_clampTwoS5_sub_le (a b : ℝ) : |clampTwoS5 a - clampTwoS5 b| ≤ |a - b| := by
  simpa [clampTwoS5, Real.dist_eq] using ((LipschitzWith.const (0 : ℝ)).max
    (LipschitzWith.id.min (LipschitzWith.const (2 : ℝ)))).dist_le_mul a b

private noncomputable def sharpP (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then clampTwoS5 (x 0) else 0
private noncomputable def sharpD (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (sharpP x)ᵀ
private noncomputable def sharpUnit (_ : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1
private noncomputable def sharpPhi (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (max 0 (min |x 0 - 1 / 2| 1)) ^ (1 / 4 : ℝ)

private lemma rpow_quarter_pow_four {r : ℝ} (hr : 0 ≤ r) : (r ^ (1 / 4 : ℝ)) ^ 4 = r := by
  rw [← Real.rpow_natCast (r ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hr]; norm_num

private lemma one_sub_exp_neg_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have habs : |-x| ≤ 1 := by rw [abs_neg, abs_of_nonneg hx0]; linarith
  have hb := Real.exp_bound habs (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat] at hb
  have h1 : Real.exp (-x) - (1 - x) ≤ x ^ 2 * (3 / 2) := by
    have htri := (abs_le.mp hb).2; rw [abs_neg, sq_abs] at htri
    nlinarith [show x ^ 2 * (3 / (2 : ℝ)) = x ^ 2 * (3 / 2) by ring]
  nlinarith [sq_nonneg x]

private lemma sharpPhi_uniformContinuous_and_bdd :
    UniformContinuous sharpPhi ∧ (∃ Mφ ≥ 0, ∀ x, |sharpPhi x| ≤ Mφ) := by
  let g : ℝ → ℝ := fun r ↦ (max 0 (min r 1)) ^ (1 / 4 : ℝ)
  have hg_cont : Continuous g :=
    (continuous_const.max (continuous_id.min continuous_const)).rpow_const fun _ ↦
      Or.inr (by norm_num)
  have hg_uc : UniformContinuous g := by
    have hcomp := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      hg_cont.continuousOn
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hcomp ε hε
    refine ⟨δ, hδ, fun a b hab ↦ ?_⟩
    set ca := max 0 (min a 1); set cb := max 0 (min b 1)
    have hca : ca ∈ Icc 0 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have hcb : cb ∈ Icc 0 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have hdiff : dist ca cb < δ := by
      rw [Real.dist_eq] at hab ⊢; exact (clamp01_sub_le a b).trans_lt hab
    simpa only [g, ca, cb, max_eq_right hca.1, min_eq_left hca.2, max_eq_right hcb.1,
      min_eq_left hcb.2] using huc ca hca cb hcb hdiff
  have hinner_uc : UniformContinuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 - 1 / 2|) := by
    refine LipschitzWith.uniformContinuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans <| by
      rw [show (x 0 - 1 / 2) - (y 0 - 1 / 2) = x 0 - y 0 by ring]
      exact coord_sub_le_norm x y 0
  refine ⟨hg_uc.comp hinner_uc, 1, zero_le_one, fun x ↦ ?_⟩
  have h0 : 0 ≤ max 0 (min |x 0 - 1 / 2| 1) := le_max_left _ _
  rw [sharpPhi, abs_of_nonneg (Real.rpow_nonneg h0 _)]
  exact Real.rpow_le_one h0 (max_le zero_le_one (min_le_right _ _)) (by norm_num)

private lemma kuhn_interp_sharpPhi_le_at_z {k : ℕ} (hk : 1 ≤ k) :
    let m : ℕ := 2 * k; let Δt : ℝ := (1 : ℝ) / ((4 * k : ℕ) : ℝ)
    let z : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![1 / (2 * (1 + Δt)), 1 - 1 / (2 * (1 + Δt))]
    NumericalAnalysis.kuhnSimplexInterp 1 m
        (fun j ↦ sharpPhi (NumericalAnalysis.simplexGridNode (Fin 2) 1 m j)) z ≤
      (1 / (4 * (1 + Δt))) * (2 * Δt) ^ (1 / 4 : ℝ) := by
  intro m Δt z
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔt_pos : 0 < Δt := by dsimp [Δt]; positivity
  have h1Δ_pos : 0 < 1 + Δt := by linarith
  have hΔx_pos : 0 < (1 : ℝ) / (m : ℝ) := div_pos zero_lt_one hm_pos
  let w : ℝ := 1 / (4 * (1 + Δt))
  have hw_eq_k : w = (k : ℝ) * Δt / (1 + Δt) := by dsimp [w, Δt]; push_cast; field_simp
  have hw0 : 0 < w := by dsimp [w]; positivity
  have hw1 : w < 1 := by dsimp [w]; rw [div_lt_one (by positivity)]; linarith
  have hz0_mem : z ∈ NumericalAnalysis.subsimplex (Fin 2) 1 := by
    rw [NumericalAnalysis.mem_subsimplex_iff, Fin.sum_univ_two]
    refine ⟨fun i ↦ ?_, by change 1 / (2 * (1 + Δt)) + (1 - 1 / (2 * (1 + Δt))) ≤ 1; linarith⟩
    fin_cases i
    · change (0 : ℝ) ≤ 1 / (2 * (1 + Δt)); positivity
    · change (0 : ℝ) ≤ 1 - 1 / (2 * (1 + Δt)); rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hz0_coord : z 0 / (1 / (m : ℝ)) = (k : ℝ) - w := by
    have hkΔt : (k : ℝ) / (1 + Δt) = (k : ℝ) - w := by
      rw [hw_eq_k, eq_sub_iff_add_eq, ← add_div, div_eq_iff h1Δ_pos.ne']; ring
    have hmul : (1 / (2 * (1 + Δt))) / (1 / (m : ℝ)) = (k : ℝ) / (1 + Δt) := by
      dsimp [m]; push_cast; field_simp
    simpa [z] using hmul.trans hkΔt
  have hI := NumericalAnalysis.isMonotoneQuadraticInterpolatorOn_kuhnSimplexInterp
    (ι := Fin 2) (M := 1) zero_lt_one (by omega : 1 ≤ m)
  have hlin_exact : NumericalAnalysis.kuhnSimplexInterp 1 m
      (fun j ↦ NumericalAnalysis.simplexGridNode (Fin 2) 1 m j 0) z = z 0 := by
    by_contra hne
    set a := NumericalAnalysis.kuhnSimplexInterp 1 m
      (fun j ↦ NumericalAnalysis.simplexGridNode (Fin 2) 1 m j 0) z - z 0
    have ha0 : a ≠ 0 := sub_ne_zero.mpr hne
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let C0 : ℝ := |NumericalAnalysis.kuhnSimplexInterp 1 m
        (fun j ↦ ‖NumericalAnalysis.simplexGridNode (Fin 2) 1 m j‖ ^ 2) z - ‖z‖ ^ 2| +
      2 * (1 / (m : ℝ)) ^ 2
    let t : ℝ := (C0 + 1) / (2 * a)
    have hquad := hI.2.2.2.2 (t • e0) z hz0_mem
    have he0_inner (v : EuclideanSpace ℝ (Fin 2)) : @inner ℝ _ _ v e0 = v 0 := by
      simp [e0, PiLp.inner_apply]
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hnorm_node (j : NumericalAnalysis.SimplexGridIndex (Fin 2) m) :
        ‖NumericalAnalysis.simplexGridNode (Fin 2) 1 m j - t • e0‖ ^ 2 =
          ((-2 * t) * NumericalAnalysis.simplexGridNode (Fin 2) 1 m j 0 + t ^ 2) +
            ‖NumericalAnalysis.simplexGridNode (Fin 2) 1 m j‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, he0_inner, norm_smul, Real.norm_eq_abs,
        he0_norm, mul_one, sq_abs]; ring
    have hnorm_z : ‖z - t • e0‖ ^ 2 = (-2 * t) * z 0 + (‖z‖ ^ 2 + t ^ 2) := by
      rw [norm_sub_sq_real, real_inner_smul_right, he0_inner, norm_smul, Real.norm_eq_abs,
        he0_norm, mul_one, sq_abs]; ring
    have hsplit : ∀ W₁ W₂ : NumericalAnalysis.SimplexGridIndex (Fin 2) m → ℝ,
        NumericalAnalysis.kuhnSimplexInterp 1 m (fun j ↦ W₁ j + W₂ j) z =
          NumericalAnalysis.kuhnSimplexInterp 1 m W₁ z +
            NumericalAnalysis.kuhnSimplexInterp 1 m W₂ z := fun _ _ ↦ by
      simp only [NumericalAnalysis.kuhnSimplexInterp_def, mul_add, Finset.sum_add_distrib]
    rw [show (fun j ↦ ‖NumericalAnalysis.simplexGridNode (Fin 2) 1 m j - t • e0‖ ^ 2) =
        fun j ↦ ((-2 * t) * NumericalAnalysis.simplexGridNode (Fin 2) 1 m j 0 + t ^ 2) +
          ‖NumericalAnalysis.simplexGridNode (Fin 2) 1 m j‖ ^ 2 from funext hnorm_node,
      hsplit, hI.2.2.2.1 (-2 * t) (t ^ 2) _ z hz0_mem, hnorm_z] at hquad
    have hcard2 : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
    have hlin_id : ((-2 * t) * NumericalAnalysis.kuhnSimplexInterp 1 m
          (fun j ↦ NumericalAnalysis.simplexGridNode (Fin 2) 1 m j 0) z + t ^ 2 +
        NumericalAnalysis.kuhnSimplexInterp 1 m
          (fun j ↦ ‖NumericalAnalysis.simplexGridNode (Fin 2) 1 m j‖ ^ 2) z) -
        ((-2 * t) * z 0 + (‖z‖ ^ 2 + t ^ 2)) =
      (NumericalAnalysis.kuhnSimplexInterp 1 m
          (fun j ↦ ‖NumericalAnalysis.simplexGridNode (Fin 2) 1 m j‖ ^ 2) z - ‖z‖ ^ 2) -
        2 * t * a := by dsimp [a]; ring
    rw [hcard2, hlin_id] at hquad
    have h2ta : 2 * t * a = C0 + 1 := by dsimp [t]; field_simp [ha0]
    set S := NumericalAnalysis.kuhnSimplexInterp 1 m
        (fun j ↦ ‖NumericalAnalysis.simplexGridNode (Fin 2) 1 m j‖ ^ 2) z - ‖z‖ ^ 2
    have htri : |2 * t * a| - |S| ≤ 2 * (1 / (m : ℝ)) ^ 2 := by
      rw [abs_sub_comm] at hquad
      exact (abs_sub_abs_le_abs_sub (2 * t * a) S).trans hquad
    rw [h2ta, abs_of_pos (by dsimp [C0]; positivity)] at htri
    dsimp [C0] at htri
    linarith [abs_nonneg S]
  have hweight_nn : ∀ j, 0 ≤ NumericalAnalysis.simplexGridWeight 1 m z j :=
    NumericalAnalysis.simplexGridWeight_nonneg 1 m z
  have hsupp_coord : ∀ j : NumericalAnalysis.SimplexGridIndex (Fin 2) m,
      NumericalAnalysis.simplexGridWeight 1 m z j ≠ 0 →
      (j.1 0 : ℕ) = k - 1 ∨ (j.1 0 : ℕ) = k := by
    intro j hjw
    have habs := NumericalAnalysis.abs_sub_div_lt_one_of_simplexGridWeight_ne_zero hjw 0
    rw [hz0_coord, abs_lt] at habs
    have hlo_n : (k : ℤ) - 1 ≤ (j.1 0 : ℕ) := by
      by_contra hlt; push Not at hlt
      have : ((j.1 0 : ℕ) : ℝ) ≤ (k : ℝ) - 2 := by
        exact_mod_cast (show ((j.1 0 : ℕ) : ℤ) ≤ k - 2 by omega)
      linarith [habs.1]
    have hhi_n : (j.1 0 : ℕ) ≤ k := by
      by_contra hgt; push Not at hgt
      have : (k : ℝ) + 1 ≤ ((j.1 0 : ℕ) : ℝ) := by
        exact_mod_cast (show k + 1 ≤ (j.1 0 : ℕ) by omega)
      linarith [habs.2]
    omega
  have hterm_le : ∀ j : NumericalAnalysis.SimplexGridIndex (Fin 2) m,
      NumericalAnalysis.simplexGridWeight 1 m z j *
          sharpPhi (NumericalAnalysis.simplexGridNode (Fin 2) 1 m j) ≤
        NumericalAnalysis.simplexGridWeight 1 m z j *
          ((((k : ℝ) - (NumericalAnalysis.simplexGridNode (Fin 2) 1 m j 0) / (1 / (m : ℝ)))) *
            (2 * Δt) ^ (1 / 4 : ℝ)) := by
    intro j; by_cases hwj : NumericalAnalysis.simplexGridWeight 1 m z j = 0
    · simp [hwj]
    · rw [NumericalAnalysis.simplexGridNode_apply, mul_div_cancel_right₀ _ hΔx_pos.ne']
      refine mul_le_mul_of_nonneg_left ?_ (hweight_nn j)
      rcases hsupp_coord j hwj with hkm1 | hk0
      · have hnode_val : NumericalAnalysis.simplexGridNode (Fin 2) 1 m j 0 = 1 / 2 - 2 * Δt := by
          rw [NumericalAnalysis.simplexGridNode_apply, hkm1, Nat.cast_sub hk]
          dsimp [m, Δt]; push_cast; field_simp; ring
        have hdiff_2 : |NumericalAnalysis.simplexGridNode (Fin 2) 1 m j 0 - 1 / 2| = 2 * Δt := by
          rw [hnode_val, show (1 / 2 - 2 * Δt) - 1 / 2 = -(2 * Δt) by ring, abs_neg,
            abs_of_pos (by positivity)]
        have hdiff_2' : |((j.1 0 : ℕ) : ℝ) * (1 / (m : ℝ)) - 1 / 2| = 2 * Δt := by
          simpa only [NumericalAnalysis.simplexGridNode_apply] using hdiff_2
        have h2Δ_le1 : 2 * Δt ≤ 1 := by
          dsimp [Δt]; rw [show 2 * ((1 : ℝ) / ((4 * k : ℕ) : ℝ)) = 1 / (2 * (k : ℝ)) by
            push_cast; ring]
          exact div_le_one_of_le₀ (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
            (by positivity)
        have hphi_eq : sharpPhi (NumericalAnalysis.simplexGridNode (Fin 2) 1 m j) =
            (2 * Δt) ^ (1 / 4 : ℝ) := by
          dsimp [sharpPhi]; rw [hdiff_2', min_eq_left h2Δ_le1, max_eq_right (by positivity)]
        have hcoeff : ((k : ℝ) - ((j.1 0 : ℕ) : ℝ)) = 1 := by
          rw [hkm1, Nat.cast_sub hk]; push_cast; ring
        rw [hphi_eq, hcoeff, one_mul]
      · have hnode_val : NumericalAnalysis.simplexGridNode (Fin 2) 1 m j 0 = 1 / 2 := by
          rw [NumericalAnalysis.simplexGridNode_apply, hk0]; dsimp [m]; push_cast; field_simp
        have hnode_val' : ((j.1 0 : ℕ) : ℝ) * (1 / (m : ℝ)) = 1 / 2 := by
          simpa only [NumericalAnalysis.simplexGridNode_apply] using hnode_val
        have hphi_eq : sharpPhi (NumericalAnalysis.simplexGridNode (Fin 2) 1 m j) = 0 := by
          dsimp [sharpPhi]; rw [hnode_val', sub_self, abs_zero, min_eq_left zero_le_one,
            max_self, Real.zero_rpow (by norm_num)]
        rw [hphi_eq, hk0, sub_self, zero_mul]
  calc NumericalAnalysis.kuhnSimplexInterp 1 m
        (fun j ↦ sharpPhi (NumericalAnalysis.simplexGridNode (Fin 2) 1 m j)) z
      = ∑ j, NumericalAnalysis.simplexGridWeight 1 m z j *
          sharpPhi (NumericalAnalysis.simplexGridNode (Fin 2) 1 m j) :=
        NumericalAnalysis.kuhnSimplexInterp_def ..
    _ ≤ ∑ j, NumericalAnalysis.simplexGridWeight 1 m z j *
          ((((k : ℝ) - NumericalAnalysis.simplexGridNode (Fin 2) 1 m j 0 / (1 / (m : ℝ)))) *
            (2 * Δt) ^ (1 / 4 : ℝ)) := Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = ((k : ℝ) * NumericalAnalysis.kuhnSimplexInterp 1 m (fun _ ↦ (1 : ℝ)) z -
          NumericalAnalysis.kuhnSimplexInterp 1 m
            (fun j ↦ NumericalAnalysis.simplexGridNode (Fin 2) 1 m j 0) z / (1 / (m : ℝ))) *
          (2 * Δt) ^ (1 / 4 : ℝ) := by
        rw [NumericalAnalysis.kuhnSimplexInterp_def, NumericalAnalysis.kuhnSimplexInterp_def,
          sub_mul, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = w * (2 * Δt) ^ (1 / 4 : ℝ) := by
        rw [hI.interp_const 1 hz0_mem, mul_one, hlin_exact, hz0_coord]; ring

/-- **Theorem 5 sharpness / erratum counterexample**: even when all Section 2.1 standing
assumptions hold (`N = 2 > 1`, `M = 1 ≤ N`, `y₀ = (1, 0) ≥ 0`, `IsPDSRateSystem P D`,
`LipschitzWith 1 P`, `LipschitzWith 1 D`, `A = {0}` compact nonempty, `Pc = Dc = 1` nonnegative and
transpose-balanced, `ℓ ≡ 0` bounded uniformly continuous, and `φ` bounded uniformly continuous with
`1/4`-Hölder modulus at `x₀ = 1/2`), there exists **no** constant `C > 0` yielding the
`C * (√Δt + Δx / √Δt)` error bound on `simplexGridNode (Fin 2) 1 (2*k)` (`Δx = 1/(2k)`,
`Δt = 1/(4k)`). -/
theorem erratum_thm5_holder_terminal_breaks_sqrt_rate :
    ∃ (P D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (Pc Dc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (A : Set (EuclideanSpace ℝ (Fin 1))) (y₀ : EuclideanSpace ℝ (Fin 2))
      (ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      y₀ ∈ ODE.nonnegOrthant (Fin 2) ∧ 0 < totalMass y₀ ∧
      IsPDSRateSystem P D ∧ LipschitzWith 1 P ∧ LipschitzWith 1 D ∧
      IsCompact A ∧ A.Nonempty ∧ ContinuousOn Pc A ∧ ContinuousOn Dc A ∧
      (∀ a ∈ A, (Pc a).IsEntrywiseNonneg) ∧ (∀ a ∈ A, Pc a = (Dc a)ᵀ) ∧
      UniformContinuousOn (fun p ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 1) ∧
      (∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 1, |ℓ z a s| ≤ Mℓ) ∧
      UniformContinuous φ ∧ (∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) ∧
      (∃ u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
        ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ univ) ∧
        (∃ Mu, ∀ t ∈ Icc 0 1, ∀ x : EuclideanSpace ℝ (Fin 2), |u t x| ≤ Mu) ∧
        Dynamics.IsBackwardHJSolutionOn (cpdsHamiltonian P D Pc Dc A ℓ) (Ioo 0 1) univ u ∧
        (∀ x : EuclideanSpace ℝ (Fin 2), u 1 x = φ x)) ∧
      ¬ ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∀ n ≤ 4 * k,
        ∀ idx : NumericalAnalysis.SimplexGridIndex (Fin 2) (2 * k),
          let Δt := (1 : ℝ) / ((4 * k : ℕ) : ℝ)
          let Δx := totalMass y₀ / ((2 * k : ℕ) : ℝ)
          |cpdsValueFunction P D Pc Dc A ℓ φ 1
              (NumericalAnalysis.simplexGridNode (Fin 2) (totalMass y₀) (2 * k) idx)
              ((n : ℝ) * Δt) -
            cpdsMPSLGrid 0 1 (4 * k) A
              (NumericalAnalysis.simplexGridNode (Fin 2) (totalMass y₀) (2 * k))
              P D Pc Dc (NumericalAnalysis.kuhnSimplexInterp (totalMass y₀) (2 * k)) ℓ φ n idx| ≤
            C * (Real.sqrt Δt + Δx / Real.sqrt Δt) := by
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ _ _ ↦ 0
  have hy₀_nn : y₀ ∈ ODE.nonnegOrthant (Fin 2) := ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by
    fin_cases i <;> (change (0 : ℝ) ≤ _; norm_num [y₀])
  have hy₀_mass : totalMass y₀ = 1 := by simp [y₀, totalMass_toLp, Fin.sum_univ_two]
  have hLP : LipschitzWith 1 sharpP := LipschitzWith.of_dist_le_mul fun x z ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Matrix.norm_le_iff (norm_nonneg _)]
    intro i j; simp only [sharpP, Matrix.sub_apply, Matrix.of_apply]; split_ifs
    · rw [Real.norm_eq_abs]
      exact (abs_clampTwoS5_sub_le (x 0) (z 0)).trans (coord_sub_le_norm x z 0)
    · simp [norm_nonneg]
  have hLD : LipschitzWith 1 sharpD := LipschitzWith.of_dist_le_mul fun x z ↦ by
    rw [dist_eq_norm, show sharpD x - sharpD z = (sharpP x - sharpP z)ᵀ by ext; simp [sharpD],
      Matrix.norm_transpose, ← dist_eq_norm]
    exact hLP.dist_le_mul x z
  have hP_nn (x : EuclideanSpace ℝ (Fin 2)) : (sharpP x).IsEntrywiseNonneg :=
    Matrix.isEntrywiseNonneg_iff.mpr fun _ _ ↦ by
      simp only [sharpP, Matrix.of_apply]; split_ifs <;> [exact clampTwoS5_nonneg _; exact le_rfl]
  have hPDS : IsPDSRateSystem sharpP sharpD := by
    refine ⟨⟨fun x _ ↦ ⟨hP_nn x, (hP_nn x).transpose⟩,
        hLP.continuous.continuousOn, hLD.continuous.continuousOn⟩,
      fun _ _ ↦ by simp [sharpD],
      fun _ _ i ↦ by fin_cases i <;> simp [sharpP, sharpD],
      fun _ _ _ _ hxj ↦ ?_⟩
    simp only [sharpP, Matrix.of_apply]; split_ifs with h
    · rw [h.2] at hxj; simp [hxj, clampTwoS5]
    · rfl
  have hPc_nn : ∀ a ∈ A, (sharpUnit a).IsEntrywiseNonneg := fun _ _ ↦
    Matrix.isEntrywiseNonneg_iff.mpr fun _ _ ↦ zero_le_one
  have hPcDc : ∀ a ∈ A, sharpUnit a = (sharpUnit a)ᵀ :=
    fun _ _ ↦ by ext; simp [sharpUnit]
  obtain ⟨hφ_uc, hφ_bdd⟩ := sharpPhi_uniformContinuous_and_bdd
  have hℓ_uc : UniformContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) × ℝ ↦ ℓ p.1 p.2.1 p.2.2)
      (univ ×ˢ A ×ˢ Icc 0 1) := uniformContinuous_const.uniformContinuousOn
  have hℓ_bnd : ∀ z, ∀ a ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, |ℓ z a s| ≤ (0 : ℝ) :=
    fun _ _ _ _ _ ↦ by simp [ℓ]
  have hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, |ℓ z a s| ≤ Mℓ := ⟨0, le_rfl, hℓ_bnd⟩
  let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t x ↦ cpdsValueFunction sharpP sharpD sharpUnit sharpUnit A ℓ sharpPhi 1 x t
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ univ) :=
    continuousOn_cpdsValueFunction (singleton_nonempty 0) hLP hLD isCompact_singleton
      continuousOn_const continuousOn_const hℓ_uc hℓ_bdd hφ_uc hφ_bdd
  have hu_bdd : ∃ Mu, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |u t x| ≤ Mu := by
    obtain ⟨Mφ, hMφ0, hMφ⟩ := hφ_bdd
    refine ⟨Mφ, fun t ht x ↦ ?_⟩
    exact (abs_cpdsValueFunction_le (P := sharpP) (D := sharpD) (Pc := sharpUnit) (Dc := sharpUnit)
      (singleton_nonempty 0) hLP hLD isCompact_singleton continuousOn_const
      continuousOn_const continuousOn_const le_rfl hℓ_bnd hMφ0 hMφ ht.1 ht.2 x).trans_eq
      (by ring)
  refine ⟨sharpP, sharpD, sharpUnit, sharpUnit, A, y₀, ℓ, sharpPhi, hy₀_nn,
    by rw [hy₀_mass]; exact zero_lt_one, hPDS, hLP, hLD, isCompact_singleton, singleton_nonempty 0,
    continuousOn_const, continuousOn_const, hPc_nn, hPcDc, hℓ_uc, hℓ_bdd,
    hφ_uc, hφ_bdd, ⟨u, hu_cont, hu_bdd, isBackwardHJSolutionOn_cpdsValueFunction hLP hLD
      (singleton_nonempty 0) isCompact_singleton continuousOn_const continuousOn_const hℓ_uc hℓ_bdd
      hφ_bdd, fun x ↦ cpdsValueFunction_terminal (singleton_nonempty 0) ℓ sharpPhi 1 x⟩, ?_⟩
  rintro ⟨C, hC, hbound⟩
  obtain ⟨k, hk_ge⟩ := exists_nat_gt (max (1 : ℝ) ((15 * C) ^ 4))
  have hk1 : 1 ≤ k := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hk_ge).le
  let nBar : ℕ := 4 * k; let m : ℕ := 2 * k; let n : ℕ := 4 * k - 1
  have hn_lt : n < nBar := by omega
  have hn_succ : n + 1 = nBar := by omega
  let Δt : ℝ := (1 : ℝ) / (nBar : ℝ)
  have hΔt_pos : 0 < Δt := by dsimp [Δt, nBar]; positivity
  have hΔt_le : Δt ≤ 1 / 4 := by
    dsimp [Δt, nBar]; rw [one_div_le_one_div (by positivity) (by norm_num)]
    exact_mod_cast (by omega : 4 ≤ 4 * k)
  let xMid : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let idxMid : NumericalAnalysis.SimplexGridIndex (Fin 2) m :=
    ⟨![⟨k, by dsimp [m]; omega⟩, ⟨k, by dsimp [m]; omega⟩], by simp [Fin.sum_univ_two, m]; omega⟩
  have hxMid_eq : NumericalAnalysis.simplexGridNode (Fin 2) (totalMass y₀) m idxMid = xMid := by
    rw [hy₀_mass]; ext j; rw [NumericalAnalysis.simplexGridNode_apply]
    fin_cases j <;> (change (k : ℝ) * (1 / ((2 * k : ℕ) : ℝ)) = 1 / 2; push_cast; field_simp)
  have htime_n : (n : ℝ) * Δt = 1 - Δt := by
    have hn_r : (n : ℝ) = (nBar : ℝ) - 1 := by
      have : (nBar : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hn_succ.symm
      linarith
    have hnBar_pos : (0 : ℝ) < (nBar : ℝ) := by dsimp [nBar]; positivity
    dsimp [Δt] at hn_r ⊢; rw [hn_r]; field_simp [hnBar_pos.ne']
  have hval_exact : cpdsValueFunction sharpP sharpD sharpUnit sharpUnit A ℓ sharpPhi 1 xMid
      ((n : ℝ) * Δt) = ((1 - Real.exp (-Δt)) / 2) ^ (1 / 4 : ℝ) := by
    have ht_n0 : 0 ≤ (n : ℝ) * Δt := mul_nonneg (Nat.cast_nonneg n) hΔt_pos.le
    have ht_n1 : (n : ℝ) * Δt ≤ 1 := by rw [htime_n]; linarith
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      WithLp.toLp 2 ![(1 / 2) * Real.exp (-(t - (n : ℝ) * Δt)),
        1 - (1 / 2) * Real.exp (-(t - (n : ℝ) * Δt))]
    have hy_sol : IsCPDSSolutionOn sharpP sharpD sharpUnit sharpUnit (fun _ ↦ 0) ((n : ℝ) * Δt)
        xMid y := by
      have hy_cd : ContDiff ℝ 1 y := (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun i ↦ by
          fin_cases i
          · exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const).neg)
          · exact contDiff_const.sub
              (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const).neg)))
      refine ⟨by ext i; fin_cases i <;> simp [y, xMid]; norm_num, fun T hT ↦
        ⟨hy_cd.contDiffOn.absolutelyContinuousOnInterval, ?_⟩⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht_mem
      have hexp0 : 0 ≤ (1 / 2 : ℝ) * Real.exp (-(t - (n : ℝ) * Δt)) := by positivity
      have hexp1 : (1 / 2 : ℝ) * Real.exp (-(t - (n : ℝ) * Δt)) ≤ 2 := by
        have := Real.exp_le_one_iff.mpr (show -(t - (n : ℝ) * Δt) ≤ 0 by linarith [ht_mem.1])
        linarith
      have hcl : clampTwoS5 (y t 0) = (1 / 2 : ℝ) * Real.exp (-(t - (n : ℝ) * Δt)) :=
        clampTwoS5_of_mem hexp0 hexp1
      have hd_exp : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(s - (n : ℝ) * Δt)))
          (-(1 / 2 : ℝ) * Real.exp (-(t - (n : ℝ) * Δt))) t := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          ((((hasDerivAt_id t).sub_const ((n : ℝ) * Δt)).neg).exp).const_mul (1 / 2 : ℝ)
      have hy_d : HasDerivAt y
          (WithLp.toLp 2 ![-(1 / 2 : ℝ) * Real.exp (-(t - (n : ℝ) * Δt)),
            (1 / 2 : ℝ) * Real.exp (-(t - (n : ℝ) * Δt))]) t := by
        have hcoord : ∀ i : Fin 2, HasDerivAt (fun s ↦ y s i)
            ((WithLp.toLp 2 ![-(1 / 2 : ℝ) * Real.exp (-(t - (n : ℝ) * Δt)),
              (1 / 2 : ℝ) * Real.exp (-(t - (n : ℝ) * Δt))] :
              EuclideanSpace ℝ (Fin 2)) i) t := fun i ↦ by
          fin_cases i
          · exact hd_exp
          · convert hd_exp.const_sub 1 using 1
            · funext s; simp [y]
            · simp [neg_neg]
        have hf_eq : y = fun s ↦ ∑ i : Fin 2, y s i • EuclideanSpace.single i (1 : ℝ) :=
          funext fun s ↦ by ext i; fin_cases i <;> simp
        have hsum := HasDerivAt.fun_sum (u := Finset.univ)
          fun i _ ↦ (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))
        rw [← hf_eq] at hsum; convert hsum using 1; ext i; fin_cases i <;> simp
      convert hy_d using 1
      ext i; fin_cases i
      · simp [cpdsField_apply, sharpP, sharpD, sharpUnit, hcl]
      · simp [cpdsField_apply, sharpP, sharpD, sharpUnit, hcl]
    have hconst_le : ∀ α ∈ Dynamics.admissibleControls A,
        cpdsCostFunctional sharpP sharpD sharpUnit sharpUnit ℓ sharpPhi 1 xMid ((n : ℝ) * Δt) α =
          ((1 - Real.exp (-Δt)) / 2) ^ (1 / 4 : ℝ) := fun α hα ↦ by
      have hy_sol' : IsCPDSSolutionOn sharpP sharpD sharpUnit sharpUnit α
          ((n : ℝ) * Δt) xMid y := by
        refine ⟨hy_sol.1, fun T hT ↦ ⟨hy_sol.absolutelyContinuousOnInterval hT, ?_⟩⟩
        filter_upwards [hy_sol.ae_hasDerivAt hT, ae_restrict_mem measurableSet_Icc] with t hyt ht
        simpa only [mem_singleton_iff.mp (hα.2 t (ht_n0.trans ht.1))] using hyt
      rw [cpdsCostFunctional_eq_of_isCPDSSolutionOn (A := A) (Pc := sharpUnit) (Dc := sharpUnit)
        hLP hLD isCompact_singleton continuousOn_const continuousOn_const ht_n0 ht_n1 hα hy_sol']
      simp only [ℓ, intervalIntegral.integral_zero, zero_add, sharpPhi]
      have hy1_eq : y 1 0 = (1 / 2) * Real.exp (-Δt) := by
        change (1 / 2 : ℝ) * Real.exp (-(1 - (n : ℝ) * Δt)) = _; rw [htime_n]; ring_nf
      have he1 : Real.exp (-Δt) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hdiff_abs : |(1 / 2 : ℝ) * Real.exp (-Δt) - 1 / 2| = (1 - Real.exp (-Δt)) / 2 := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [hy1_eq, hdiff_abs, min_eq_left (by have := Real.exp_pos (-Δt); linarith),
        max_eq_right (by linarith)]
    have h0_mem :=
      Dynamics.const_mem_admissibleControls (mem_singleton (0 : EuclideanSpace ℝ (Fin 1)))
    refine le_antisymm
      ((cpdsValueFunction_le_cpdsCostFunctional hLP hLD isCompact_singleton continuousOn_const
        continuousOn_const continuousOn_const hℓ_bdd hφ_bdd ht_n0 ht_n1 xMid h0_mem).trans_eq
        (hconst_le _ h0_mem)) ?_
    rw [le_cpdsValueFunction_iff (A := A) (Pc := sharpUnit) (Dc := sharpUnit)
      (singleton_nonempty 0) hLP hLD isCompact_singleton continuousOn_const continuousOn_const
      continuousOn_const hℓ_bdd hφ_bdd ht_n0 ht_n1 xMid]
    exact fun α hα ↦ (hconst_le α hα).ge
  have hmpsl_le :
      cpdsMPSLGrid 0 1 nBar A (NumericalAnalysis.simplexGridNode (Fin 2) (totalMass y₀) m)
        sharpP sharpD sharpUnit sharpUnit (NumericalAnalysis.kuhnSimplexInterp (totalMass y₀) m)
        ℓ sharpPhi n idxMid ≤ (3 / 10 : ℝ) * Δt ^ (1 / 4 : ℝ) := by
    rw [cpdsMPSLGrid_step 0 1 hn_lt, hn_succ, hy₀_mass]
    have hA_eq :
        ((fun a ↦ NumericalAnalysis.kuhnSimplexInterp 1 m
            (cpdsMPSLGrid 0 1 nBar A (NumericalAnalysis.simplexGridNode (Fin 2) 1 m) sharpP sharpD
              sharpUnit sharpUnit (NumericalAnalysis.kuhnSimplexInterp 1 m) ℓ sharpPhi nBar)
            (cpdsMpeFoot ((1 - 0) / (nBar : ℝ)) sharpP sharpD sharpUnit sharpUnit
              (NumericalAnalysis.simplexGridNode (Fin 2) 1 m idxMid) a) +
          ((1 - 0) / (nBar : ℝ)) * ℓ (NumericalAnalysis.simplexGridNode (Fin 2) 1 m idxMid) a
            (0 + ((nBar : ℕ) : ℝ) * ((1 - 0) / (nBar : ℝ)))) '' A) =
        {NumericalAnalysis.kuhnSimplexInterp 1 m
          (fun j ↦ sharpPhi (NumericalAnalysis.simplexGridNode (Fin 2) 1 m j))
          (cpdsMpeFoot Δt sharpP sharpD sharpUnit sharpUnit xMid 0)} := by
      ext r; simp only [A, mem_image, mem_singleton_iff, exists_eq_left]
      have hterm : cpdsMPSLGrid 0 1 nBar {0} (NumericalAnalysis.simplexGridNode (Fin 2) 1 m)
          sharpP sharpD sharpUnit sharpUnit (NumericalAnalysis.kuhnSimplexInterp 1 m)
          ℓ sharpPhi nBar =
          fun j ↦ sharpPhi (NumericalAnalysis.simplexGridNode (Fin 2) 1 m j) :=
        funext fun j ↦ cpdsMPSLGrid_terminal ..
      have hfoot : NumericalAnalysis.simplexGridNode (Fin 2) 1 m idxMid = xMid := by
        simpa [hy₀_mass] using hxMid_eq
      simp only [sub_zero, ℓ, mul_zero, add_zero, hterm, hfoot, Δt]
      exact eq_comm
    rw [hA_eq, csInf_singleton]
    let z : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![1 / (2 * (1 + Δt)), 1 - 1 / (2 * (1 + Δt))]
    have h1Δ_pos : 0 < 1 + Δt := by linarith
    have hz_eq : cpdsMpeFoot Δt sharpP sharpD sharpUnit sharpUnit xMid 0 = z := by
      have hxMid_nn : xMid ∈ ODE.nonnegOrthant (Fin 2) := ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by
        fin_cases i <;> (change (0 : ℝ) ≤ 1 / 2; norm_num)
      refine (eq_cpdsMpeFoot_of_mulVec_eq hΔt_pos.le hPDS hxMid_nn (hPc_nn 0 (mem_singleton 0))
        (hPcDc 0 (mem_singleton 0)) ?_).symm
      have hcl : clampTwoS5 (xMid 0) = 1 / 2 :=
        clampTwoS5_of_mem
          (by change (0 : ℝ) ≤ 1 / 2; norm_num) (by change (1 / 2 : ℝ) ≤ 2; norm_num)
      ext i; fin_cases i
      · change ∑ j : Fin 2, (1 - Δt • cpdsPatankarMatrix sharpP sharpD sharpUnit sharpUnit xMid 0)
            0 j * z j = 1 / 2
        rw [Fin.sum_univ_two]
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
          cpdsPatankarMatrix_apply, Matrix.hadamard_apply, sharpP, sharpD, sharpUnit,
          Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcl]
        change (1 - Δt * ((0 * 1 - (0 * 1 * 1 + 1 / 2 * 1 * 1)) * (1 / 2 : ℝ)⁻¹)) *
            (1 / (2 * (1 + Δt))) + (0 - Δt * ((0 * 1 - 0) * (1 / 2 : ℝ)⁻¹)) *
            (1 - 1 / (2 * (1 + Δt))) = 1 / 2
        field_simp [h1Δ_pos.ne']; ring
      · change ∑ j : Fin 2, (1 - Δt • cpdsPatankarMatrix sharpP sharpD sharpUnit sharpUnit xMid 0)
            1 j * z j = 1 / 2
        rw [Fin.sum_univ_two]
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
          cpdsPatankarMatrix_apply, Matrix.hadamard_apply, sharpP, sharpD, sharpUnit,
          Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcl]
        change (0 - Δt * ((1 / 2 * 1 - 0) * (1 / 2 : ℝ)⁻¹)) * (1 / (2 * (1 + Δt))) +
            (1 - Δt * ((0 * 1 - (0 * 1 * 1 + 0 * 1 * 1)) * (1 / 2 : ℝ)⁻¹)) *
            (1 - 1 / (2 * (1 + Δt))) = 1 / 2
        field_simp [h1Δ_pos.ne']; ring
    rw [hz_eq]
    have h2_le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 6 / 5 := by
      rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0 : ℝ) ≤ 6 / 5)
        (by norm_num : 4 ≠ 0), rpow_quarter_pow_four (by norm_num)]; norm_num
    have hcoeff : 1 / (4 * (1 + Δt)) ≤ 1 / 4 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    refine (kuhn_interp_sharpPhi_le_at_z hk1).trans ?_
    rw [Real.mul_rpow (by norm_num) hΔt_pos.le]
    calc (1 / (4 * (1 + Δt))) * ((2 : ℝ) ^ (1 / 4 : ℝ) * Δt ^ (1 / 4 : ℝ))
        ≤ (1 / 4) * ((6 / 5) * Δt ^ (1 / 4 : ℝ)) := by gcongr
      _ = (3 / 10 : ℝ) * Δt ^ (1 / 4 : ℝ) := by ring
  have hval_ge : (7 / 10 : ℝ) * Δt ^ (1 / 4 : ℝ) ≤
      cpdsValueFunction sharpP sharpD sharpUnit sharpUnit A ℓ sharpPhi 1 xMid ((n : ℝ) * Δt) := by
    rw [hval_exact]
    have h1me : Δt / 2 ≤ 1 - Real.exp (-Δt) := one_sub_exp_neg_ge_half hΔt_pos.le hΔt_le
    have h7_le : (7 / 10 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 10)
        (Real.rpow_nonneg (by norm_num) _) (by norm_num : 4 ≠ 0),
        rpow_quarter_pow_four (by norm_num)]; norm_num
    have hmul4 : (Δt / 4) ^ (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * Δt ^ (1 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hΔt_pos.le]; ring_nf
    calc (7 / 10 : ℝ) * Δt ^ (1 / 4 : ℝ)
        ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * Δt ^ (1 / 4 : ℝ) := by gcongr
      _ = (Δt / 4) ^ (1 / 4 : ℝ) := hmul4.symm
      _ ≤ ((1 - Real.exp (-Δt)) / 2) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hb := hbound k hk1 n hn_lt.le idxMid
  rw [hxMid_eq] at hb
  have hdiff_ge : (2 / 5 : ℝ) * Δt ^ (1 / 4 : ℝ) ≤ 3 * C * Real.sqrt Δt := by
    have hΔx_eq : totalMass y₀ / (m : ℝ) = 2 * Δt := by
      rw [hy₀_mass]; dsimp [m, Δt, nBar]; push_cast; field_simp; ring
    have hrhs_le : C * (Real.sqrt Δt + (totalMass y₀ / (m : ℝ)) / Real.sqrt Δt) =
        3 * C * Real.sqrt Δt := by
      rw [hΔx_eq, show (2 * Δt) / Real.sqrt Δt = 2 * Real.sqrt Δt by
        calc (2 * Δt) / Real.sqrt Δt = 2 * (Real.sqrt Δt * Real.sqrt Δt) / Real.sqrt Δt := by
              rw [Real.mul_self_sqrt hΔt_pos.le]
          _ = 2 * Real.sqrt Δt := by field_simp [(Real.sqrt_pos.mpr hΔt_pos).ne']]
      ring
    dsimp only at hb; rw [hrhs_le] at hb
    exact (show (2 / 5 : ℝ) * Δt ^ (1 / 4 : ℝ) ≤ _ by linarith).trans ((le_abs_self _).trans hb)
  have hsqrt_pow : Real.sqrt Δt = (Δt ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast (Δt ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hΔt_pos.le,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hq_pos : 0 < Δt ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hΔt_pos _
  rw [hsqrt_pow, sq, ← mul_assoc] at hdiff_ge
  have hdiv : 2 / 5 ≤ 3 * C * Δt ^ (1 / 4 : ℝ) := le_of_mul_le_mul_right (by linarith) hq_pos
  have hk_lt : (15 * C) ^ 4 < (k : ℝ) := lt_of_le_of_lt (le_max_right 1 _) hk_ge
  have hΔt_lt : Δt < 1 / (4 * (15 * C) ^ 4) := by
    dsimp [Δt, nBar]; push_cast; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hrhs4 : (1 / (4 * (15 * C) ^ 4)) ^ (1 / 4 : ℝ) ≤ 1 / (15 * C) := by
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by positivity) _) (by positivity)
      (by norm_num : 4 ≠ 0), rpow_quarter_pow_four (by positivity), div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (by linarith [pow_nonneg (by positivity : 0 ≤ 15 * C) 4])
  have hlt15 : 3 * C * Δt ^ (1 / 4 : ℝ) < 1 / 5 := by
    have hmul := mul_lt_mul_of_pos_left
      ((Real.rpow_lt_rpow hΔt_pos.le hΔt_lt (by norm_num)).trans_le hrhs4)
      (by positivity : 0 < 3 * C)
    have heq15 : 3 * C * (1 / (15 * C)) = 1 / 5 := by field_simp [hC.ne']; ring
    linarith
  linarith

end HolderSharpnessCounterexample

/-! ### 3. End-to-end Table 1 enzyme & Table 3 SIRD MPSL convergence theorems -/

section CaseStudyConvergence

/-- **End-to-end Table 1 enzyme-reaction MPSL convergence**: for any `R > 0`, the concrete
Michaelis–Menten + modified Arrhenius CPDS (`t₀ = 0, tf = 30, y₀ = (0.7, 0, 0)`) converges at rate
$O(\sqrt{\Delta t} + \Delta x / \sqrt{\Delta t})$ on `simplexGridNode (Fin 3) (7/10) m` (`1 ≤ m`)
against any bounded continuous backward HJB viscosity solution `u` with terminal trace
`table1EnzymeTerminalCost`. -/
theorem table1_enzyme_mpsl_convergence {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ {u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ},
      ContinuousOn (Function.uncurry u) (Icc 0 30 ×ˢ univ) →
      (∃ Mu, ∀ t ∈ Icc 0 30, ∀ x : EuclideanSpace ℝ (Fin 3), |u t x| ≤ Mu) →
      Dynamics.IsBackwardHJSolutionOn
        (cpdsHamiltonian table1EnzymeP table1EnzymeD (table1EnzymePc R) (table1EnzymeDc R)
          table1EnzymeControlSet table1EnzymeRunningCost) (Ioo 0 30) univ u →
      (∀ x : EuclideanSpace ℝ (Fin 3), u 30 x = table1EnzymeTerminalCost x) →
      ∀ {nBar m : ℕ} (_hnBar : 1 ≤ nBar) (_hm : 1 ≤ m) {n : ℕ} (_hn : n ≤ nBar)
        (i : NumericalAnalysis.SimplexGridIndex (Fin 3) m),
        let Δt := (30 : ℝ) / (nBar : ℝ)
        let Δx := (7 / 10 : ℝ) / (m : ℝ)
        |u ((n : ℝ) * Δt) (NumericalAnalysis.simplexGridNode (Fin 3) (7 / 10) m i) -
          cpdsMPSLGrid 0 30 nBar table1EnzymeControlSet
            (NumericalAnalysis.simplexGridNode (Fin 3) (7 / 10) m)
            table1EnzymeP table1EnzymeD (table1EnzymePc R) (table1EnzymeDc R)
            (NumericalAnalysis.kuhnSimplexInterp (7 / 10) m)
            table1EnzymeRunningCost table1EnzymeTerminalCost n i| ≤
          C * (Real.sqrt Δt + Δx / Real.sqrt Δt) := by
  have hTmin : (0 : ℝ) < 26315 / 100 := by norm_num
  have hPDS := isPDSRateSystem_michaelisMentenP (by norm_num : (0 : ℝ) ≤ 4 / 100)
    (by norm_num : (0 : ℝ) ≤ 3 / 100) (by norm_num : (0 : ℝ) ≤ 35 / 1000)
    (by norm_num : (0 : ℝ) ≤ 3 / 10) zero_le_one
  have hLP := lipschitzWith_michaelisMentenP (by norm_num : (0 : ℝ) ≤ 4 / 100)
    (by norm_num : (0 : ℝ) ≤ 3 / 100) (by norm_num : (0 : ℝ) ≤ 35 / 1000)
    (by norm_num : (0 : ℝ) ≤ 3 / 10) zero_le_one
  have hLD := lipschitzWith_michaelisMentenD (by norm_num : (0 : ℝ) ≤ 4 / 100)
    (by norm_num : (0 : ℝ) ≤ 3 / 100) (by norm_num : (0 : ℝ) ≤ 35 / 1000)
    (by norm_num : (0 : ℝ) ≤ 3 / 10) zero_le_one
  have hA := isCompact_temperatureControlSet (26315 / 100) (37315 / 100)
  have hA_ne := nonempty_temperatureControlSet (by norm_num : (26315 / 100 : ℝ) ≤ 37315 / 100)
  have hPc := continuousOn_michaelisMentenPc (200 * R) (220 * R) (190 * R) (37315 / 100) hR hTmin
  have hDc := continuousOn_michaelisMentenDc (200 * R) (220 * R) (190 * R) (37315 / 100) hR hTmin
  have hPc_nn : ∀ a ∈ table1EnzymeControlSet, (table1EnzymePc R a).IsEntrywiseNonneg :=
    fun _ ha ↦ Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦
      michaelisMentenPc_nonneg (200 * R) (220 * R) (190 * R) R hTmin ha i j
  have hPcDc : ∀ a ∈ table1EnzymeControlSet, table1EnzymePc R a = (table1EnzymeDc R a)ᵀ :=
    fun _ _ ↦ by rw [table1EnzymePc_def, table1EnzymeDc_def, michaelisMentenDc_def,
      Matrix.transpose_transpose]
  have hy₀_nn : table1EnzymeInitial ∈ ODE.nonnegOrthant (Fin 3) := by
    rw [table1EnzymeInitial_def]
    exact ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i <;> (change (0 : ℝ) ≤ _; norm_num)
  have hg_cont : Continuous (fun a : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * ((a 0 - 29315 / 100) / (37315 / 100)) ^ 2) := by
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous; fun_prop
  obtain ⟨B, hB⟩ := hA.exists_bound_of_continuousOn hg_cont.continuousOn
  have hℓ_uc : UniformContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 1) × ℝ ↦ table1EnzymeRunningCost p.1 p.2.1 p.2.2)
      (univ ×ˢ table1EnzymeControlSet ×ˢ Icc 0 30) :=
    (hA.uniformContinuousOn_of_continuous hg_cont.continuousOn).comp
      (uniformContinuous_fst.comp uniformContinuous_snd).uniformContinuousOn fun _ hp ↦ hp.2.1
  have hℓ_bnd : ∀ x : EuclideanSpace ℝ (Fin 3), ∀ a ∈ table1EnzymeControlSet,
      ∀ t ∈ Icc (0 : ℝ) 30, |table1EnzymeRunningCost x a t| ≤ max B 0 := fun _ a ha _ _ ↦ by
    simpa only [table1EnzymeRunningCost_def, enzymeRunningCost_apply, Real.norm_eq_abs] using
      (hB a ha).trans (le_max_left B 0)
  have hφ_lip : LipschitzWith 40 table1EnzymeTerminalCost := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_ofNat, Real.dist_eq, dist_eq_norm, table1EnzymeTerminalCost_def,
      enzymeTerminalCost_apply, enzymeTerminalCost_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20)]
    set cx := max 0 (min (x 2) 1); set cy := max 0 (min (y 2) 1)
    have hsum2 : |2 - cx - cy| ≤ 2 := abs_le.mpr
      ⟨by linarith [max_le zero_le_one (min_le_right (x 2) 1),
          max_le zero_le_one (min_le_right (y 2) 1)],
       by linarith [le_max_left (0 : ℝ) (min (x 2) 1), le_max_left (0 : ℝ) (min (y 2) 1)]⟩
    have hdiff : |cy - cx| ≤ ‖x - y‖ :=
      abs_sub_comm cx cy ▸ (clamp01_sub_le (x 2) (y 2)).trans (coord_sub_le_norm x y 2)
    rw [show (1 - cx) ^ 2 - (1 - cy) ^ 2 = (cy - cx) * (2 - cx - cy) by ring, abs_mul]
    nlinarith [abs_nonneg (cy - cx), norm_nonneg (x - y)]
  have hφ_bdd : ∀ x : EuclideanSpace ℝ (Fin 3), |table1EnzymeTerminalCost x| ≤ 20 := fun x ↦ by
    rw [table1EnzymeTerminalCost_def, enzymeTerminalCost_apply, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20), abs_of_nonneg (sq_nonneg _)]
    nlinarith [le_max_left (0 : ℝ) (min (x 2) 1), max_le zero_le_one (min_le_right (x 2) 1)]
  have hconv := cpdsMPSL_kuhnSimplex_error_estimate (t₀ := 0) (tf := 30) (by norm_num) le_rfl
    hy₀_nn (by rw [totalMass_table1EnzymeInitial]; norm_num) hPDS hLP hLD hA_ne hA hPc hDc hPc_nn
    hPcDc (M_ℓ := max B 0) (L_ℓ := 0) (M_φ := 20) (L_φ := 40) le_rfl hℓ_uc
    ⟨max B 0, le_max_right B 0, hℓ_bnd⟩ (fun x _ a ha t ht ↦ hℓ_bnd x a ha t ht)
    (fun _ _ _ _ _ _ _ _ _ _ ↦ by simp [table1EnzymeRunningCost_def]) hφ_lip.uniformContinuous
    ⟨20, by norm_num, hφ_bdd⟩ (fun x _ ↦ hφ_bdd x) fun x _ y _ ↦ by
      simpa only [Real.dist_eq, Real.norm_eq_abs, dist_eq_norm, NNReal.coe_ofNat] using
        hφ_lip.dist_le_mul x y
  simpa only [totalMass_table1EnzymeInitial, zero_add, sub_zero, table1EnzymeP_def,
    table1EnzymeD_def, table1EnzymePc_def, table1EnzymeDc_def, table1EnzymeControlSet_def]
    using hconv

/-- **End-to-end Table 3 SIRD epidemic MPSL convergence**: the concrete psychological SIRD + NPI
CPDS (`t₀ = 0, tf = 90, y₀ = (0.985, 0.007, 0.006, 0.002)`) converges at rate
$O(\sqrt{\Delta t} + \Delta x / \sqrt{\Delta t})$ on `simplexGridNode (Fin 4) 1 m` (`1 ≤ m`) against
any bounded continuous backward HJB viscosity solution `u` with terminal trace
`table3SirdTerminalCost`. -/
theorem table3_sird_mpsl_convergence :
    ∃ C > 0, ∀ {u : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ},
      ContinuousOn (Function.uncurry u) (Icc 0 90 ×ˢ univ) →
      (∃ Mu, ∀ t ∈ Icc 0 90, ∀ x : EuclideanSpace ℝ (Fin 4), |u t x| ≤ Mu) →
      Dynamics.IsBackwardHJSolutionOn
        (cpdsHamiltonian table3SirdP table3SirdD sirdPc sirdDc
          npiControlSet table3SirdRunningCost) (Ioo 0 90) univ u →
      (∀ x : EuclideanSpace ℝ (Fin 4), u 90 x = table3SirdTerminalCost x) →
      ∀ {nBar m : ℕ} (_hnBar : 1 ≤ nBar) (_hm : 1 ≤ m) {n : ℕ} (_hn : n ≤ nBar)
        (i : NumericalAnalysis.SimplexGridIndex (Fin 4) m),
        let Δt := (90 : ℝ) / (nBar : ℝ)
        let Δx := (1 : ℝ) / (m : ℝ)
        |u ((n : ℝ) * Δt) (NumericalAnalysis.simplexGridNode (Fin 4) 1 m i) -
          cpdsMPSLGrid 0 90 nBar npiControlSet
            (NumericalAnalysis.simplexGridNode (Fin 4) 1 m)
            table3SirdP table3SirdD sirdPc sirdDc
            (NumericalAnalysis.kuhnSimplexInterp 1 m)
            table3SirdRunningCost table3SirdTerminalCost n i| ≤
          C * (Real.sqrt Δt + Δx / Real.sqrt Δt) := by
  have hPDS := isPDSRateSystem_sirdP 1 (2 / 1000) (by norm_num : (0 : ℝ) ≤ 32 / 100)
    (zero_le_one : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 12 / 100)
    (by norm_num : (0 : ℝ) ≤ 294 / 10000) (by norm_num : (0 : ℝ) ≤ 94 / 10000)
  obtain ⟨LP, hLP, hLD⟩ := lipschitzWith_sirdP_of_dMin_pos
    (by norm_num : (0 : ℝ) ≤ 32 / 100) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 12 / 100) (by norm_num : (0 : ℝ) ≤ 294 / 10000)
    (by norm_num : (0 : ℝ) ≤ 94 / 10000) zero_le_one (by norm_num : (0 : ℝ) < 2 / 1000)
    (by norm_num)
  obtain ⟨hPc_c, hDc_c⟩ := continuous_sirdPc_and_sirdDc
  have hPc_nn : ∀ a ∈ npiControlSet, (sirdPc a).IsEntrywiseNonneg :=
    fun _ ha ↦ sirdPc_isEntrywiseNonneg ha
  have hPcDc : ∀ a ∈ npiControlSet, sirdPc a = (sirdDc a)ᵀ := fun _ _ ↦ by
    rw [sirdDc_def, Matrix.transpose_transpose]
  obtain ⟨-, hy₀_sim⟩ := table3SirdInitial_mem_massSimplex
  have hy₀_nn : table3SirdInitial ∈ ODE.nonnegOrthant (Fin 4) :=
    ODE.mem_nonnegOrthant_iff.mpr (ODE.mem_massSimplex_iff.mp hy₀_sim).1
  have hℓ_lip_pt : LipschitzOnWith (2 * (1 / 1000 : ℝ) + 1).toNNReal
      (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        table3SirdRunningCost p.1 p.2.1 p.2.2)
      (univ ×ˢ npiControlSet ×ˢ Icc 0 90) := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    rw [Real.coe_toNNReal _ (by norm_num), Real.dist_eq, table3SirdRunningCost_def,
      sirdRunningCost_apply, sirdRunningCost_apply]
    have hp1 : |p.1 1 - q.1 1| ≤ dist p q :=
      (coord_sub_le_norm p.1 q.1 1).trans ((dist_eq_norm p.1 q.1).symm ▸ le_max_left _ _)
    have hpu : |p.2.1 0 - q.2.1 0| ≤ dist p q :=
      (coord_sub_le_norm p.2.1 q.2.1 0).trans
        (((dist_eq_norm p.2.1 q.2.1).symm ▸ le_max_left (dist p.2.1 q.2.1) (dist p.2.2 q.2.2)).trans
          (le_max_right _ _))
    have hsq_diff : |(p.2.1 0) ^ 2 - (q.2.1 0) ^ 2| ≤ 2 * dist p q := by
      have hsum_u : |p.2.1 0 + q.2.1 0| ≤ 2 :=
        abs_le.mpr ⟨by linarith [hp.2.1.1, hq.2.1.1], by linarith [hp.2.1.2, hq.2.1.2]⟩
      rw [show (p.2.1 0) ^ 2 - (q.2.1 0) ^ 2 = (p.2.1 0 - q.2.1 0) * (p.2.1 0 + q.2.1 0) by ring,
        abs_mul]
      exact (mul_le_mul hpu hsum_u (abs_nonneg _) dist_nonneg).trans_eq (mul_comm _ _)
    have hcl_diff := (clamp01_sub_le (p.1 1) (q.1 1)).trans hp1
    rw [show (1 / 1000 : ℝ) * (p.2.1 0) ^ 2 + 1 * max 0 (min (p.1 1) 1) -
        ((1 / 1000 : ℝ) * (q.2.1 0) ^ 2 + 1 * max 0 (min (q.1 1) 1)) =
        (1 / 1000 : ℝ) * ((p.2.1 0) ^ 2 - (q.2.1 0) ^ 2) +
          (max 0 (min (p.1 1) 1) - max 0 (min (q.1 1) 1)) by ring]
    have htri := abs_add_le ((1 / 1000 : ℝ) * ((p.2.1 0) ^ 2 - (q.2.1 0) ^ 2))
      (max 0 (min (p.1 1) 1) - max 0 (min (q.1 1) 1))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000)] at htri
    linarith
  have hℓ_bnd : ∀ z : EuclideanSpace ℝ (Fin 4), ∀ u ∈ npiControlSet, ∀ s ∈ Icc (0 : ℝ) 90,
      |table3SirdRunningCost z u s| ≤ 1001 / 1000 := fun z u hu _ _ ↦ by
    rw [table3SirdRunningCost_def, sirdRunningCost_apply, abs_of_nonneg (by positivity)]
    nlinarith [hu.1, hu.2, le_max_left (0 : ℝ) (min (z 1) 1),
      max_le zero_le_one (min_le_right (z 1) 1)]
  have hℓ_lip : ∀ x ∈ invariantSubsimplex table3SirdInitial,
      ∀ y ∈ invariantSubsimplex table3SirdInitial, ∀ a ∈ npiControlSet,
      ∀ s ∈ Icc (0 : ℝ) 90, ∀ t ∈ Icc (0 : ℝ) 90,
      |table3SirdRunningCost x a s - table3SirdRunningCost y a t| ≤ 1 * (‖x - y‖ + |s - t|) :=
    fun x _ y _ a _ s _ t _ ↦ by
      rw [table3SirdRunningCost_def, sirdRunningCost_apply, sirdRunningCost_apply,
        show (1 / 1000 : ℝ) * (a 0) ^ 2 + 1 * max 0 (min (x 1) 1) -
          ((1 / 1000 : ℝ) * (a 0) ^ 2 + 1 * max 0 (min (y 1) 1)) =
          max 0 (min (x 1) 1) - max 0 (min (y 1) 1) by ring]
      linarith [(clamp01_sub_le (x 1) (y 1)).trans (coord_sub_le_norm x y 1), abs_nonneg (s - t)]
  have hφ_lip : LipschitzWith 10000 table3SirdTerminalCost := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_ofNat, Real.dist_eq, dist_eq_norm, table3SirdTerminalCost_def,
      sirdTerminalCost_apply, sirdTerminalCost_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10000)]
    exact mul_le_mul_of_nonneg_left
      ((clamp01_sub_le (x 3) (y 3)).trans (coord_sub_le_norm x y 3)) (by norm_num)
  have hφ_bdd : ∀ x : EuclideanSpace ℝ (Fin 4), |table3SirdTerminalCost x| ≤ 10000 := fun x ↦ by
    rw [table3SirdTerminalCost_def, sirdTerminalCost_apply, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10000),
      abs_of_nonneg (le_max_left 0 (min (x 3) 1))]
    exact mul_le_of_le_one_right (by norm_num) (max_le zero_le_one (min_le_right _ _))
  have hconv := cpdsMPSL_kuhnSimplex_error_estimate (t₀ := 0) (tf := 90) (by norm_num) le_rfl
    hy₀_nn (by rw [totalMass_table3SirdInitial]; exact zero_lt_one) hPDS hLP hLD
    nonempty_npiControlSet isCompact_npiControlSet hPc_c.continuousOn hDc_c.continuousOn hPc_nn
    hPcDc (M_ℓ := 1001 / 1000) (L_ℓ := 1) (M_φ := 10000) (L_φ := 10000) zero_le_one
    hℓ_lip_pt.uniformContinuousOn ⟨1001 / 1000, by norm_num, hℓ_bnd⟩
    (fun x _ a ha t ht ↦ hℓ_bnd x a ha t ht) hℓ_lip hφ_lip.uniformContinuous
    ⟨10000, by norm_num, hφ_bdd⟩ (fun x _ ↦ hφ_bdd x) fun x _ y _ ↦ by
      simpa only [Real.dist_eq, Real.norm_eq_abs, dist_eq_norm, NNReal.coe_ofNat] using
        hφ_lip.dist_le_mul x y
  simpa only [totalMass_table3SirdInitial, zero_add, sub_zero, table3SirdP_def,
    table3SirdD_def] using hconv

end CaseStudyConvergence

end Papers.arxiv_2501_13085
