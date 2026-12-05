module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Le Corre, Adrien Séguret, Ana Bušić, "Mean Field Control of Thermostatically Controlled
Loads as Piecewise Deterministic Markov Processes", arXiv:2511.01500 (2025-11-03),
https://arxiv.org/abs/2511.01500. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2511_01500.HJBOperator

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Well-Posedness and Stability of the HJB Mild Integral Equation

This module establishes global existence, uniqueness, uniform a priori bounds, and $L^2([0, T])$
Lipschitz stability for the mild HJB integral equation (`\eqref{e:PhiInt}`, lines 298–309) in
`main.tex` (under standard Lean axioms):

1. **Exponentially weighted contraction**: conjugates the globally Lipschitz-truncated operator
   `hjbTruncOp h R lam` by `expScaleUp γ` / `expScaleDown γ` to obtain a `1 / 2`-contraction on
   `C(HJBStateDomain I T θ₀ θ₁, ℝ)` for arbitrary finite horizons `T ≥ 0`.
2. **A priori uniform $L^\infty$ bound**: uses a slice minimum argument along characteristics and a
   backward exponential Gronwall estimate (`backward_exp_sup_bound`) to bound any fixed point of
   `hjbTruncOp` independently of the truncation radius `R`.
3. **Unique HJB value function**: deduces `existsUnique_hjbIntegralOp`, defines `hjbValueFn h lam`,
   and proves the fixed-point identity `hjbIntegralOp_hjbValueFn`, uniqueness
   `eq_hjbValueFn_of_fixedPoint`, terminal condition `hjbValueFn_terminal`, uniform norm bounds
   `exists_norm_hjbValueFn_le` / `norm_hjbValueFn_le`, and $L^2([0, T])$ Lipschitz continuity
   `exists_lipschitz_hjbValueFn` / `norm_hjbValueFn_sub_le`.

## Source correspondence

- `main.tex`, Section III.D (`\label{s:Prob}`, lines 298–309):
  existence, uniqueness, and stability of `\varphi[\lambda]` solving `\eqref{e:PhiInt}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_01500.MeanFieldPDMP

/-! ### 2. Local Lipschitz Bound, A Priori Estimates, and Unique Value Function -/

section WellPosedness

private def expScaleUp {I : Type*} {T θ₀ θ₁ : ℝ} (γ : ℝ)
    (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) : C(HJBStateDomain I T θ₀ θ₁, ℝ) :=
  ⟨fun q ↦ Real.exp (-γ * (T - (q.1 : ℝ))) * φ q,
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).mul φ.continuous)⟩

private def expScaleDown {I : Type*} {T θ₀ θ₁ : ℝ} (γ : ℝ)
    (ψ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) : C(HJBStateDomain I T θ₀ θ₁, ℝ) :=
  ⟨fun q ↦ Real.exp (γ * (T - (q.1 : ℝ))) * ψ q,
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).mul ψ.continuous)⟩

private theorem expScaleDown_expScaleUp {I : Type*} {T θ₀ θ₁ : ℝ} (γ : ℝ)
    (φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) :
    expScaleDown γ (expScaleUp γ φ) = φ := by
  ext q
  simp only [expScaleDown, expScaleUp, ContinuousMap.coe_mk]
  rw [← mul_assoc, ← Real.exp_add]
  have hzero : γ * (T - (q.1 : ℝ)) + -γ * (T - (q.1 : ℝ)) = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul]

private noncomputable def hjbContractionRate {I : Type*} [Fintype I] {T : ℝ}
    (l : ℝ → ℝ) (αHat : ControlMap I T) (R : ℝ) : ℝ :=
  4 * (Fintype.card I : ℝ) * (jumpOptRate l (2 * R) + ‖αHat‖) + 1

private theorem abs_hjbJumpTerm_sub_le {I : Type*} [Fintype I] [DecidableEq I] {T θ₀ θ₁ : ℝ}
    {H : ℝ → ℝ} (αHat : ControlMap I T) (φ₁ φ₂ : C(HJBStateDomain I T θ₀ θ₁, ℝ))
    (τ' : Set.Icc (0 : ℝ) T) (i : I) (x : Set.Icc θ₀ θ₁) {L_H M : ℝ}
    (hL_nn : 0 ≤ L_H) (hM_nn : 0 ≤ M)
    (hH_lip : ∀ j ∈ Finset.univ.erase i,
      |H (φ₁ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₁ ⟨τ', equivDiscreteIdx I j, x⟩) -
          H (φ₂ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I j, x⟩)| ≤
        L_H * |(φ₁ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₁ ⟨τ', equivDiscreteIdx I j, x⟩) -
          (φ₂ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I j, x⟩)|)
    (hdiff : ∀ j ∈ Finset.univ.erase i,
      |(φ₁ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₁ ⟨τ', equivDiscreteIdx I j, x⟩) -
        (φ₂ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I j, x⟩)| ≤ M) :
    |hjbJumpTerm H αHat φ₁ τ' i x - hjbJumpTerm H αHat φ₂ τ' i x| ≤
      (Fintype.card I : ℝ) * (L_H + ‖αHat‖) * M := by
  have hterm_j : ∀ j ∈ Finset.univ.erase i,
      |(-H (φ₁ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₁ ⟨τ', equivDiscreteIdx I j, x⟩) -
          αHat (τ', (x : ℝ)) i j *
            (φ₁ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₁ ⟨τ', equivDiscreteIdx I j, x⟩)) -
        (-H (φ₂ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I j, x⟩) -
          αHat (τ', (x : ℝ)) i j *
            (φ₂ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I j, x⟩))| ≤
        (L_H + ‖αHat‖) * M := fun j hj ↦ by
    set d₁ := φ₁ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₁ ⟨τ', equivDiscreteIdx I j, x⟩
    set d₂ := φ₂ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I j, x⟩
    have hrew : (-H d₁ - αHat (τ', (x : ℝ)) i j * d₁) -
        (-H d₂ - αHat (τ', (x : ℝ)) i j * d₂) =
        -(H d₁ - H d₂) - αHat (τ', (x : ℝ)) i j * (d₁ - d₂) := by ring
    rw [hrew]
    calc |-(H d₁ - H d₂) - αHat (τ', (x : ℝ)) i j * (d₁ - d₂)|
        ≤ |-(H d₁ - H d₂)| + |αHat (τ', (x : ℝ)) i j * (d₁ - d₂)| := by
          simpa using abs_sub_le (-(H d₁ - H d₂)) 0 (αHat (τ', (x : ℝ)) i j * (d₁ - d₂))
      _ = |H d₁ - H d₂| + |αHat (τ', (x : ℝ)) i j| * |d₁ - d₂| := by rw [abs_neg, abs_mul]
      _ ≤ L_H * |d₁ - d₂| + ‖αHat‖ * |d₁ - d₂| :=
          add_le_add (hH_lip j hj)
            (mul_le_mul_of_nonneg_right (abs_controlMap_le_norm αHat _ i j) (abs_nonneg _))
      _ = (L_H + ‖αHat‖) * |d₁ - d₂| := by ring
      _ ≤ (L_H + ‖αHat‖) * M :=
          mul_le_mul_of_nonneg_left (hdiff j hj) (add_nonneg hL_nn (norm_nonneg _))
  simp only [hjbJumpTerm_def, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.univ.erase i, _|
      ≤ ∑ j ∈ Finset.univ.erase i, _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, (L_H + ‖αHat‖) * M := Finset.sum_le_sum hterm_j
    _ = ((Finset.univ.erase i).card : ℝ) * ((L_H + ‖αHat‖) * M) := by simp
    _ ≤ (Fintype.card I : ℝ) * ((L_H + ‖αHat‖) * M) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _))
          (mul_nonneg (add_nonneg hL_nn (norm_nonneg _)) hM_nn)
    _ = (Fintype.card I : ℝ) * (L_H + ‖αHat‖) * M := by ring

private theorem contractingWith_conj_hjbTruncOp {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {R : ℝ} (hR : 0 ≤ R) (lam : L2Interval T) :
    ContractingWith (1 / 2)
      (fun ψ : C(HJBStateDomain I T θ₀ θ₁, ℝ) ↦
        expScaleUp (hjbContractionRate l αHat R)
          (hjbTruncOp h R lam (expScaleDown (hjbContractionRate l αHat R) ψ))) := by
  set γ : ℝ := hjbContractionRate l αHat R
  set L_H : ℝ := jumpOptRate l (2 * R)
  have hL_nn : 0 ≤ L_H := jumpOptRate_nonneg h.jumpCost (2 * R)
  have hγ_pos : 0 < γ := by
    simp only [γ, hjbContractionRate]
    have : 0 ≤ (Fintype.card I : ℝ) * (L_H + ‖αHat‖) := by positivity
    linarith
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    ContinuousMap.dist_le (by positivity)]
  intro q
  let i : I := (equivDiscreteIdx I).symm q.2.1
  let φ₁ : C(HJBStateDomain I T θ₀ θ₁, ℝ) := expScaleDown γ ψ₁
  let φ₂ : C(HJBStateDomain I T θ₀ θ₁, ℝ) := expScaleDown γ ψ₂
  have hH_cont : Continuous (truncJumpHamiltonian l R) := continuous_truncJumpHamiltonian h hR
  have hsub_q : Set.uIcc (q.1 : ℝ) T ⊆ Set.uIcc 0 T := by
    rw [Set.uIcc_of_le h.nonneg_T]
    exact Set.uIcc_subset_Icc q.1.2 (right_mem_Icc.2 h.nonneg_T)
  have hint1 := (intervalIntegrable_hjbMildOp h hH_cont lam φ₁ i (q.1, q.2.2)).mono_set hsub_q
  have hint2 := (intervalIntegrable_hjbMildOp h hH_cont lam φ₂ i (q.1, q.2.2)).mono_set hsub_q
  have hsub_eval :
      hjbTruncOp h R lam φ₁ q - hjbTruncOp h R lam φ₂ q =
        ∫ τ in (q.1 : ℝ)..T,
          (hjbJumpTerm (truncJumpHamiltonian l R) αHat φ₁ (Set.projIcc 0 T h.nonneg_T τ) i
              (projCharFlow T h.theta_le b i q.1 q.2.2 τ) -
            hjbJumpTerm (truncJumpHamiltonian l R) αHat φ₂ (Set.projIcc 0 T h.nonneg_T τ) i
              (projCharFlow T h.theta_le b i q.1 q.2.2 τ)) := by
    change hjbMildOpEval h.nonneg_T h.theta_le b c p g (truncJumpHamiltonian l R) αHat lam φ₁ q -
      hjbMildOpEval h.nonneg_T h.theta_le b c p g (truncJumpHamiltonian l R) αHat lam φ₂ q = _
    simp only [hjbMildOpEval_def]
    rw [add_sub_add_right_eq_sub, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    ring
  let B_ker : ℝ → ℝ := fun τ ↦
    2 * (Fintype.card I : ℝ) * (L_H + ‖αHat‖) * Real.exp (-γ * (τ - (q.1 : ℝ))) * dist ψ₁ ψ₂
  have hB_int : IntervalIntegrable B_ker volume (q.1 : ℝ) T :=
    (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).mul
      continuous_const)).intervalIntegrable _ _
  have hpt_bound : ∀ τ ∈ Set.Ioc (q.1 : ℝ) T,
      ‖Real.exp (-γ * (T - (q.1 : ℝ))) *
        (hjbJumpTerm (truncJumpHamiltonian l R) αHat φ₁ (Set.projIcc 0 T h.nonneg_T τ) i
            (projCharFlow T h.theta_le b i q.1 q.2.2 τ) -
          hjbJumpTerm (truncJumpHamiltonian l R) αHat φ₂ (Set.projIcc 0 T h.nonneg_T τ) i
            (projCharFlow T h.theta_le b i q.1 q.2.2 τ))‖ ≤ B_ker τ := by
    intro τ hτ
    have hτ0T : τ ∈ Set.Icc 0 T := ⟨q.1.2.1.trans hτ.1.le, hτ.2⟩
    set τ' : Set.Icc (0 : ℝ) T := ⟨τ, hτ0T⟩
    set x : Set.Icc θ₀ θ₁ := projCharFlow T h.theta_le b i q.1 q.2.2 τ
    have hprojτ : Set.projIcc 0 T h.nonneg_T τ = τ' := Set.projIcc_of_mem h.nonneg_T hτ0T
    have hφ_pt : ∀ k : I,
        |φ₁ ⟨τ', equivDiscreteIdx I k, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I k, x⟩| ≤
          Real.exp (γ * (T - τ)) * dist ψ₁ ψ₂ := fun k ↦ by
      simp only [φ₁, φ₂, expScaleDown, ContinuousMap.coe_mk, ← mul_sub, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm (ψ₁ - ψ₂) _
    have hsum_le :
        |hjbJumpTerm (truncJumpHamiltonian l R) αHat φ₁ τ' i x -
          hjbJumpTerm (truncJumpHamiltonian l R) αHat φ₂ τ' i x| ≤
          2 * (Fintype.card I : ℝ) * (L_H + ‖αHat‖) * Real.exp (γ * (T - τ)) * dist ψ₁ ψ₂ := by
      have hbase := abs_hjbJumpTerm_sub_le (H := truncJumpHamiltonian l R) αHat φ₁ φ₂ τ' i x
        (M := 2 * Real.exp (γ * (T - τ)) * dist ψ₁ ψ₂) hL_nn (by positivity)
        (fun j _ ↦ lipschitz_truncJumpHamiltonian h.jumpCost hR _ _)
        (fun j _ ↦ by
          have htri := abs_sub_le
            (φ₁ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I i, x⟩) 0
            (φ₁ ⟨τ', equivDiscreteIdx I j, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I j, x⟩)
          simp only [sub_zero, zero_sub, abs_neg] at htri
          have hrew :
              (φ₁ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₁ ⟨τ', equivDiscreteIdx I j, x⟩) -
              (φ₂ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I j, x⟩) =
              (φ₁ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I i, x⟩) -
              (φ₁ ⟨τ', equivDiscreteIdx I j, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I j, x⟩) := by ring
          rw [hrew]
          linarith [hφ_pt i, hφ_pt j])
      exact hbase.trans_eq (by ring)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hprojτ]
    calc Real.exp (-γ * (T - (q.1 : ℝ))) *
          |hjbJumpTerm (truncJumpHamiltonian l R) αHat φ₁ τ' i x -
            hjbJumpTerm (truncJumpHamiltonian l R) αHat φ₂ τ' i x|
        ≤ Real.exp (-γ * (T - (q.1 : ℝ))) *
            (2 * (Fintype.card I : ℝ) * (L_H + ‖αHat‖) *
              Real.exp (γ * (T - τ)) * dist ψ₁ ψ₂) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
      _ = B_ker τ := by
          simp only [B_ker]
          have hexp_eq : Real.exp (-γ * (T - (q.1 : ℝ))) * Real.exp (γ * (T - τ)) =
              Real.exp (-γ * (τ - (q.1 : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (-γ * (T - (q.1 : ℝ))) *
                (2 * (Fintype.card I : ℝ) * (L_H + ‖αHat‖) *
                  Real.exp (γ * (T - τ)) * dist ψ₁ ψ₂)
              = 2 * (Fintype.card I : ℝ) * (L_H + ‖αHat‖) *
                  (Real.exp (-γ * (T - (q.1 : ℝ))) * Real.exp (γ * (T - τ))) * dist ψ₁ ψ₂ := by
                  ring
            _ = B_ker τ := by rw [hexp_eq]
  rw [Real.dist_eq]
  simp only [expScaleUp, ContinuousMap.coe_mk, ← mul_sub]
  rw [hsub_eval, ← intervalIntegral.integral_const_mul]
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le q.1.2.2
    (ae_of_all _ hpt_bound) hB_int
  rw [Real.norm_eq_abs] at hnorm_int
  have hB_eval : ∫ τ in (q.1 : ℝ)..T, B_ker τ ≤ (1 / 2) * dist ψ₁ ψ₂ := by
    have heq_B : B_ker = fun τ ↦
        (2 * (Fintype.card I : ℝ) * (L_H + ‖αHat‖) * dist ψ₁ ψ₂) *
          Real.exp (-γ * (τ - (q.1 : ℝ))) := by
      ext τ; simp only [B_ker]; ring
    rw [heq_B, intervalIntegral.integral_const_mul]
    calc (2 * (Fintype.card I : ℝ) * (L_H + ‖αHat‖) * dist ψ₁ ψ₂) *
          ∫ τ in (q.1 : ℝ)..T, Real.exp (-γ * (τ - (q.1 : ℝ)))
        ≤ (2 * (Fintype.card I : ℝ) * (L_H + ‖αHat‖) * dist ψ₁ ψ₂) * (1 / γ) :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le hγ_pos) (by positivity)
      _ = ((2 * (Fintype.card I : ℝ) * (L_H + ‖αHat‖)) / γ) * dist ψ₁ ψ₂ := by ring
      _ ≤ (1 / 2) * dist ψ₁ ψ₂ := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          rw [div_le_div_iff₀ hγ_pos (by norm_num)]
          simp only [γ, hjbContractionRate, L_H]
          linarith
  exact hnorm_int.trans hB_eval

private theorem existsUnique_hjbTruncOp {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {R : ℝ} (hR : 0 ≤ R) (lam : L2Interval T) :
    ∃! φ : C(HJBStateDomain I T θ₀ θ₁, ℝ), hjbTruncOp h R lam φ = φ := by
  set γ : ℝ := hjbContractionRate l αHat R
  let Tγ : C(HJBStateDomain I T θ₀ θ₁, ℝ) → C(HJBStateDomain I T θ₀ θ₁, ℝ) :=
    fun ψ ↦ expScaleUp γ (hjbTruncOp h R lam (expScaleDown γ ψ))
  have hcontr : ContractingWith (1 / 2) Tγ := contractingWith_conj_hjbTruncOp h hR lam
  refine ⟨expScaleDown γ (hcontr.fixedPoint Tγ), ?_, fun φ hφ ↦ ?_⟩
  · have hfp := hcontr.fixedPoint_isFixedPt
    change expScaleUp γ (hjbTruncOp h R lam (expScaleDown γ (hcontr.fixedPoint Tγ))) =
      hcontr.fixedPoint Tγ at hfp
    calc hjbTruncOp h R lam (expScaleDown γ (hcontr.fixedPoint Tγ))
        = expScaleDown γ (expScaleUp γ
            (hjbTruncOp h R lam (expScaleDown γ (hcontr.fixedPoint Tγ)))) :=
          (expScaleDown_expScaleUp γ _).symm
      _ = expScaleDown γ (hcontr.fixedPoint Tγ) := by rw [hfp]
  · have hfp_up : Function.IsFixedPt Tγ (expScaleUp γ φ) := by
      change expScaleUp γ (hjbTruncOp h R lam (expScaleDown γ (expScaleUp γ φ))) = expScaleUp γ φ
      rw [expScaleDown_expScaleUp, hφ]
    have heq := hcontr.fixedPoint_unique hfp_up
    calc φ = expScaleDown γ (expScaleUp γ φ) := (expScaleDown_expScaleUp γ φ).symm
      _ = expScaleDown γ (hcontr.fixedPoint Tγ) := by rw [heq]

private noncomputable def hjbSliceSup {I : Type*} {T θ₀ θ₁ : ℝ}
    (ψ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) (τ : Set.Icc (0 : ℝ) T) : ℝ :=
  ⨆ u : DiscreteIdx I × Set.Icc θ₀ θ₁, |ψ ⟨τ, u.1, u.2⟩|

private theorem abs_apply_le_hjbSliceSup {I : Type*} [Finite (DiscreteIdx I)] {T θ₀ θ₁ : ℝ}
    (ψ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) (τ : Set.Icc (0 : ℝ) T)
    (k : I) (x : Set.Icc θ₀ θ₁) :
    |ψ ⟨τ, equivDiscreteIdx I k, x⟩| ≤ hjbSliceSup ψ τ := by
  refine le_ciSup (f := fun u : DiscreteIdx I × Set.Icc θ₀ θ₁ ↦ |ψ ⟨τ, u.1, u.2⟩|) ?_
    ⟨equivDiscreteIdx I k, x⟩
  exact ⟨‖ψ‖, by rintro _ ⟨u, rfl⟩; exact ContinuousMap.norm_coe_le_norm ψ _⟩

private theorem hjbSliceSup_nonneg {I : Type*} [Finite (DiscreteIdx I)] [Nonempty I]
    {T θ₀ θ₁ : ℝ} (hθ : θ₀ ≤ θ₁) (ψ : C(HJBStateDomain I T θ₀ θ₁, ℝ))
    (τ : Set.Icc (0 : ℝ) T) :
    0 ≤ hjbSliceSup ψ τ := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact (abs_nonneg _).trans (abs_apply_le_hjbSliceSup ψ τ i₀ ⟨θ₀, left_mem_Icc.2 hθ⟩)

private theorem continuous_hjbSliceSup {I : Type*} [Finite (DiscreteIdx I)] [Finite I]
    [Nonempty I] {T θ₀ θ₁ : ℝ}
    (hθ : θ₀ ≤ θ₁) (ψ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) :
    Continuous (hjbSliceSup ψ) := by
  let _ := Fintype.ofFinite I
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have : Nonempty (DiscreteIdx I × Set.Icc θ₀ θ₁) :=
    ⟨⟨equivDiscreteIdx I i₀, ⟨θ₀, left_mem_Icc.2 hθ⟩⟩⟩
  have hbdd : ∀ τ : Set.Icc (0 : ℝ) T,
      BddAbove (Set.range fun u : DiscreteIdx I × Set.Icc θ₀ θ₁ ↦ |ψ ⟨τ, u.1, u.2⟩|) :=
    fun τ ↦ ⟨‖ψ‖, by rintro _ ⟨u, rfl⟩; exact ContinuousMap.norm_coe_le_norm ψ _⟩
  refine Metric.continuous_iff.2 fun τ₀ ε hε ↦ ?_
  have hunif_i : ∀ i : I, ∃ δ_i : ℝ, 0 < δ_i ∧
      ∀ (τ₁ τ₂ : Set.Icc (0 : ℝ) T) (x : Set.Icc θ₀ θ₁), dist τ₁ τ₂ < δ_i →
        abs (abs (ψ ⟨τ₁, equivDiscreteIdx I i, x⟩) -
          abs (ψ ⟨τ₂, equivDiscreteIdx I i, x⟩)) ≤ ε / 2 := by
    intro i
    let F_i : Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁ → ℝ := fun p ↦ |ψ ⟨p.1, equivDiscreteIdx I i, p.2⟩|
    have hFi_cont : Continuous F_i :=
      continuous_abs.comp (ψ.continuous.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    obtain ⟨δ_i, hδi_pos, hδi⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hFi_cont) (ε / 2) (half_pos hε)
    refine ⟨δ_i, hδi_pos, fun τ₁ τ₂ x hd ↦ ?_⟩
    have hdu : dist (τ₁, x) (τ₂, x) < δ_i := by simpa [Prod.dist_eq] using hd
    simpa only [F_i, Real.dist_eq] using (hδi hdu).le
  choose δ_fn hδ_fn_pos hδ_fn using hunif_i
  have hne_u : (Finset.univ : Finset I).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  set δ := (Finset.univ : Finset I).inf' hne_u δ_fn
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne_u).2 fun i _ ↦ hδ_fn_pos i
  refine ⟨δ, hδ_pos, fun τ hτ ↦ ?_⟩
  have hstep : ∀ τ₁ τ₂ : Set.Icc (0 : ℝ) T, dist τ₁ τ₂ < δ →
      hjbSliceSup ψ τ₁ ≤ hjbSliceSup ψ τ₂ + ε / 2 := fun τ₁ τ₂ hd ↦ by
    refine ciSup_le fun u ↦ ?_
    let i : I := (equivDiscreteIdx I).symm u.1
    have hu_eq : u.1 = equivDiscreteIdx I i := (Equiv.apply_symm_apply _ _).symm
    have hdi : dist τ₁ τ₂ < δ_fn i := hd.trans_le (Finset.inf'_le δ_fn (Finset.mem_univ i))
    have hval := hδ_fn i τ₁ τ₂ u.2 hdi
    have hle2 : |ψ ⟨τ₂, u.1, u.2⟩| ≤ hjbSliceSup ψ τ₂ := le_ciSup (hbdd τ₂) u
    rw [hu_eq] at hle2 ⊢
    linarith [(abs_le.1 hval).2]
  have h1 := hstep τ τ₀ hτ
  have h2 := hstep τ₀ τ (dist_comm τ τ₀ ▸ hτ)
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

private theorem intervalIntegrable_hjbSliceSup {I : Type*} [Finite (DiscreteIdx I)] [Finite I]
    [Nonempty I] {T θ₀ θ₁ : ℝ} (hT : 0 ≤ T) (hθ : θ₀ ≤ θ₁)
    (ψ : C(HJBStateDomain I T θ₀ θ₁, ℝ)) :
    IntervalIntegrable (fun τ : ℝ ↦ hjbSliceSup ψ (Set.projIcc 0 T hT τ)) volume 0 T :=
  ((continuous_hjbSliceSup hθ ψ).comp continuous_projIcc).intervalIntegrable 0 T

private theorem backward_exp_sup_bound {I : Type*} [Finite (DiscreteIdx I)] [Finite I]
    {T θ₀ θ₁ : ℝ} (hT : 0 ≤ T) (hθ : θ₀ ≤ θ₁) (ψ : C(HJBStateDomain I T θ₀ θ₁, ℝ))
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hgronwall : ∀ q : HJBStateDomain I T θ₀ θ₁,
      |ψ q| ≤ A + K * ∫ τ in (q.1 : ℝ)..T, hjbSliceSup ψ (Set.projIcc 0 T hT τ)) :
    ‖ψ‖ ≤ (K + 1) * A * Real.exp ((K + 1) * T) := by
  set γ : ℝ := K + 1
  have hγ_pos : 0 < γ := by linarith
  have hbound_nn : 0 ≤ γ * A * Real.exp (γ * T) := by positivity
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · exact (ContinuousMap.norm_le _ hbound_nn).2 fun q ↦
      False.elim (hEmpty.false ((equivDiscreteIdx I).symm q.2.1))
  · obtain ⟨i₀⟩ := hNonempty
    have : Nonempty I := ⟨i₀⟩
    have : Nonempty (DiscreteIdx I × Set.Icc θ₀ θ₁) :=
      ⟨⟨equivDiscreteIdx I i₀, ⟨θ₀, left_mem_Icc.2 hθ⟩⟩⟩
    have hdom_ne : Nonempty (HJBStateDomain I T θ₀ θ₁) :=
      ⟨hjbStatePt (left_mem_Icc.2 hT) i₀ (left_mem_Icc.2 hθ)⟩
    let wFn : HJBStateDomain I T θ₀ θ₁ → ℝ :=
      fun q ↦ Real.exp (-γ * (T - (q.1 : ℝ))) * |ψ q|
    have hw_cont : Continuous wFn :=
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).mul
        (continuous_abs.comp ψ.continuous))
    obtain ⟨q₀, _, hq₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hw_cont.continuousOn
    set W_max := wFn q₀
    have hW_nn : 0 ≤ W_max := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    have hsup_le : ∀ τ ∈ Set.Icc (q₀.1 : ℝ) T,
        hjbSliceSup ψ (Set.projIcc 0 T hT τ) ≤ W_max * Real.exp (γ * (T - τ)) := by
      intro τ hτ
      have hτ0T : τ ∈ Set.Icc 0 T := ⟨q₀.1.2.1.trans hτ.1, hτ.2⟩
      rw [Set.projIcc_of_mem hT hτ0T]
      refine ciSup_le fun u ↦ ?_
      have hw_u := hq₀ (mem_univ ⟨⟨τ, hτ0T⟩, u.1, u.2⟩)
      simp only [wFn] at hw_u
      calc |ψ ⟨⟨τ, hτ0T⟩, u.1, u.2⟩|
          = (Real.exp (-γ * (T - τ)) * |ψ ⟨⟨τ, hτ0T⟩, u.1, u.2⟩|) *
              Real.exp (γ * (T - τ)) := by
            rw [mul_right_comm, ← Real.exp_add]
            have h0 : -γ * (T - τ) + γ * (T - τ) = 0 := by ring
            rw [h0, Real.exp_zero, one_mul]
        _ ≤ W_max * Real.exp (γ * (T - τ)) :=
            mul_le_mul_of_nonneg_right hw_u (Real.exp_pos _).le
    have hint_sup :
        (∫ τ in (q₀.1 : ℝ)..T, hjbSliceSup ψ (Set.projIcc 0 T hT τ)) ≤
        W_max * (Real.exp (γ * (T - (q₀.1 : ℝ))) / γ) := by
      have hi_exp : IntervalIntegrable (fun τ : ℝ ↦ W_max * Real.exp (γ * (T - τ)))
          volume (q₀.1 : ℝ) T :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable _ _
      calc ∫ τ in (q₀.1 : ℝ)..T, hjbSliceSup ψ (Set.projIcc 0 T hT τ)
          ≤ ∫ τ in (q₀.1 : ℝ)..T, W_max * Real.exp (γ * (T - τ)) :=
            intervalIntegral.integral_mono_on q₀.1.2.2
              ((intervalIntegrable_hjbSliceSup hT hθ ψ).mono_set
                (by rw [Set.uIcc_of_le hT]; exact Set.uIcc_subset_Icc q₀.1.2 (right_mem_Icc.2 hT)))
              hi_exp hsup_le
        _ = W_max * ∫ τ in (q₀.1 : ℝ)..T, Real.exp (γ * (T - τ)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ W_max * (Real.exp (γ * (T - (q₀.1 : ℝ))) / γ) :=
            mul_le_mul_of_nonneg_left (integral_exp_sub_mul_le hγ_pos) hW_nn
    have hW_step : W_max ≤ A + (K / γ) * W_max := by
      have hexp_le1 : Real.exp (-γ * (T - (q₀.1 : ℝ))) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sub_nonneg.2 q₀.1.2.2]
      calc W_max = Real.exp (-γ * (T - (q₀.1 : ℝ))) * |ψ q₀| := rfl
        _ ≤ Real.exp (-γ * (T - (q₀.1 : ℝ))) *
              (A + K * (W_max * (Real.exp (γ * (T - (q₀.1 : ℝ))) / γ))) :=
            mul_le_mul_of_nonneg_left
              ((hgronwall q₀).trans
                (add_le_add_right (mul_le_mul_of_nonneg_left hint_sup hK) _))
              (Real.exp_pos _).le
        _ = Real.exp (-γ * (T - (q₀.1 : ℝ))) * A +
              (K / γ) * W_max *
                (Real.exp (-γ * (T - (q₀.1 : ℝ))) * Real.exp (γ * (T - (q₀.1 : ℝ)))) := by ring
        _ ≤ 1 * A + (K / γ) * W_max * 1 := by
            have h0 : Real.exp (-γ * (T - (q₀.1 : ℝ))) * Real.exp (γ * (T - (q₀.1 : ℝ))) = 1 := by
              rw [← Real.exp_add]
              have hz : -γ * (T - (q₀.1 : ℝ)) + γ * (T - (q₀.1 : ℝ)) = 0 := by ring
              rw [hz, Real.exp_zero]
            rw [h0]
            exact add_le_add_left (mul_le_mul_of_nonneg_right hexp_le1 hA) _
        _ = A + (K / γ) * W_max := by ring
    have hW_le : W_max ≤ γ * A := by
      have hmul := mul_le_mul_of_nonneg_left hW_step hγ_pos.le
      have hdiv : γ * ((K / γ) * W_max) = K * W_max := by field_simp [hγ_pos.ne']
      linarith
    refine (ContinuousMap.norm_le _ hbound_nn).2 fun q ↦ ?_
    rw [Real.norm_eq_abs]
    have hw_q := hq₀ (mem_univ q)
    have hexp_leT : Real.exp (γ * (T - (q.1 : ℝ))) ≤ Real.exp (γ * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [q.1.2.1]) hγ_pos.le)
    calc |ψ q| = wFn q * Real.exp (γ * (T - (q.1 : ℝ))) := by
          simp only [wFn]
          rw [mul_right_comm, ← Real.exp_add]
          have hz : -γ * (T - (q.1 : ℝ)) + γ * (T - (q.1 : ℝ)) = 0 := by ring
          rw [hz, Real.exp_zero, one_mul]
      _ ≤ W_max * Real.exp (γ * T) :=
          mul_le_mul hw_q hexp_leT (Real.exp_pos _).le hW_nn
      _ ≤ (γ * A) * Real.exp (γ * T) :=
          mul_le_mul_of_nonneg_right hW_le (Real.exp_pos _).le
      _ = (K + 1) * A * Real.exp ((K + 1) * T) := rfl

private theorem exists_apriori_bound_hjbTruncOp {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) {R_lam : ℝ} (hR_lam : 0 ≤ R_lam) :
    ∃ M_φ : ℝ, 0 ≤ M_φ ∧ ∀ {lam : L2Interval T}, ‖lam‖ ≤ R_lam → ∀ {R : ℝ}, 0 ≤ R →
      ∀ {φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)}, hjbTruncOp h R lam φ = φ → ‖φ‖ ≤ M_φ := by
  obtain ⟨M_c, M_p, M_g, hMc0, hMp0, hMg0, hMc, hMp, hMg⟩ := exists_hjb_bounds h
  set K : ℝ := 2 * (Fintype.card I : ℝ) * ‖αHat‖
  set H2 : ℝ := max (jumpHamiltonian l 2) 0
  set B₀ : ℝ :=
    M_g + (M_c + (Fintype.card I : ℝ) * H2) * T + M_p * Real.sqrt (max T 0) * R_lam
  set M_φ : ℝ := (K + 1) * B₀ * Real.exp ((K + 1) * T)
  have hK_nn : 0 ≤ K := by positivity
  have hH2 : 0 ≤ H2 := le_max_right _ _
  have hB₀_nn : 0 ≤ B₀ := by
    have hT := h.nonneg_T
    positivity
  have hM_nn : 0 ≤ M_φ := by positivity
  refine ⟨M_φ, hM_nn, fun {lam} hlam {R} hR {φ} hφ ↦ ?_⟩
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · exact (ContinuousMap.norm_le _ hM_nn).2 fun q ↦
      False.elim (hEmpty.false ((equivDiscreteIdx I).symm q.2.1))
  · obtain ⟨i₀⟩ := hNonempty
    have : Nonempty I := ⟨i₀⟩
    let slice : Type _ := DiscreteIdx I × Set.Icc θ₀ θ₁
    have hslice_ne : Nonempty slice :=
      ⟨⟨equivDiscreteIdx I i₀, ⟨θ₀, left_mem_Icc.2 h.theta_le⟩⟩⟩
    have hmin_exists : ∀ s : Set.Icc (0 : ℝ) T,
        ∃ u₀ : slice, ∀ u : slice, φ ⟨s, u₀.1, u₀.2⟩ ≤ φ ⟨s, u.1, u.2⟩ := fun s ↦ by
      have hcont : Continuous (fun u : slice ↦ φ ⟨s, u.1, u.2⟩) :=
        φ.continuous.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
      obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
      exact ⟨u₀, fun u ↦ hu₀ (mem_univ u)⟩
    choose uMin huMin using hmin_exists
    have hint_dom : IntervalIntegrable
        (fun τ : ℝ ↦ M_c + M_p * |(lam : ℝ → ℝ) τ| + (Fintype.card I : ℝ) * H2 +
          K * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) volume 0 T := by
      have hi1 : IntervalIntegrable (fun τ : ℝ ↦ M_c + M_p * |(lam : ℝ → ℝ) τ|) volume 0 T :=
        intervalIntegrable_const.add ((intervalIntegrable_lam h.nonneg_T lam).norm.const_mul M_p)
      have hi2 : IntervalIntegrable
          (fun τ : ℝ ↦ (Fintype.card I : ℝ) * H2 +
            K * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) volume 0 T :=
        intervalIntegrable_const.add
          ((intervalIntegrable_hjbSliceSup h.nonneg_T h.theta_le φ).const_mul K)
      exact (hi1.add hi2).congr fun τ _ ↦ by ring
    have hdom_split : ∀ {t : ℝ} (ht : t ∈ Set.Icc 0 T),
        (∫ τ in t..T,
          (M_c + M_p * |(lam : ℝ → ℝ) τ| + (Fintype.card I : ℝ) * H2 +
            K * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ))) ≤
        B₀ - M_g + K * ∫ τ in t..T, hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
      intro t ht
      have hi0 : IntervalIntegrable
          (fun τ : ℝ ↦ M_c + M_p * |(lam : ℝ → ℝ) τ| + (Fintype.card I : ℝ) * H2) volume 0 T :=
        (intervalIntegrable_const.add
          ((intervalIntegrable_lam h.nonneg_T lam).norm.const_mul M_p)).add
          intervalIntegrable_const
      have hi_c1 : IntervalIntegrable
          (fun τ : ℝ ↦ M_c + M_p * |(lam : ℝ → ℝ) τ| + (Fintype.card I : ℝ) * H2) volume t T :=
        hi0.mono_set (by
          rw [Set.uIcc_of_le h.nonneg_T]; exact Set.uIcc_subset_Icc ht (right_mem_Icc.2 h.nonneg_T))
      have hi_c2 : IntervalIntegrable
          (fun τ : ℝ ↦ K * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) volume t T :=
        ((intervalIntegrable_hjbSliceSup h.nonneg_T h.theta_le φ).const_mul K).mono_set (by
          rw [Set.uIcc_of_le h.nonneg_T]; exact Set.uIcc_subset_Icc ht (right_mem_Icc.2 h.nonneg_T))
      have hdom_mono :
          (∫ τ in t..T, (M_c + M_p * |(lam : ℝ → ℝ) τ| + (Fintype.card I : ℝ) * H2)) ≤
          ∫ τ in (0 : ℝ)..T, (M_c + M_p * |(lam : ℝ → ℝ) τ| + (Fintype.card I : ℝ) * H2) := by
        have hsub := intervalIntegral.integral_add_adjacent_intervals
          (hi0.mono_set (by
            rw [Set.uIcc_of_le h.nonneg_T]
            exact Set.uIcc_subset_Icc (left_mem_Icc.2 h.nonneg_T) ht)) hi_c1
        have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t,
            (M_c + M_p * |(lam : ℝ → ℝ) τ| + (Fintype.card I : ℝ) * H2) :=
          intervalIntegral.integral_nonneg_of_forall ht.1 fun τ ↦ by positivity
        linarith
      have hdom_0T :
          (∫ τ in (0 : ℝ)..T, (M_c + M_p * |(lam : ℝ → ℝ) τ| + (Fintype.card I : ℝ) * H2)) ≤
          (M_c + (Fintype.card I : ℝ) * H2) * T + M_p * Real.sqrt (max T 0) * R_lam := by
        have hi_lam : IntervalIntegrable (fun τ : ℝ ↦ M_p * |(lam : ℝ → ℝ) τ|) volume 0 T :=
          (intervalIntegrable_lam h.nonneg_T lam).norm.const_mul M_p
        rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi_lam)
            intervalIntegrable_const,
          intervalIntegral.integral_add intervalIntegrable_const hi_lam,
          intervalIntegral.integral_const, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul]
        simp only [smul_eq_mul, sub_zero]
        have hmul : M_p * ∫ τ in (0 : ℝ)..T, |(lam : ℝ → ℝ) τ| ≤
            M_p * (Real.sqrt (max T 0) * R_lam) :=
          mul_le_mul_of_nonneg_left
            ((integral_abs_lam_le h.nonneg_T lam).trans
              (mul_le_mul_of_nonneg_left hlam (Real.sqrt_nonneg _))) hMp0
        linarith [show (M_c + (Fintype.card I : ℝ) * H2) * T =
            T * M_c + T * ((Fintype.card I : ℝ) * H2) by ring,
          show M_p * Real.sqrt (max T 0) * R_lam = M_p * (Real.sqrt (max T 0) * R_lam) by ring]
      rw [intervalIntegral.integral_add hi_c1 hi_c2, intervalIntegral.integral_const_mul]
      simp only [B₀]
      linarith
    have hupper : ∀ q : HJBStateDomain I T θ₀ θ₁,
        φ q ≤ B₀ + K * ∫ τ in (q.1 : ℝ)..T, hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
      intro q
      let i : I := (equivDiscreteIdx I).symm q.2.1
      have hq_eq : q = hjbStatePt q.1.2 i q.2.2.2 := by
        rcases q with ⟨t, d, x⟩; simp [hjbStatePt_def, i]
      rw [hq_eq, hjbTruncOp_char_seg h hR lam hφ q.1.2 (right_mem_Icc.2 h.nonneg_T)
        q.1.2.2 i q.2.2.2]
      set θ_T := charFlow b T i q.1 q.2.2 T
      have hθ_T : θ_T ∈ Set.Icc θ₀ θ₁ :=
        charFlow_mem_Icc h.driftField i (fun r hr ↦ h.bdry hr i)
          q.1.2 (right_mem_Icc.2 h.nonneg_T) q.1.2.2 q.2.2.2
      have hterm_T : φ (hjbStatePt (right_mem_Icc.2 h.nonneg_T) i hθ_T) = g i θ_T := by
        rw [← hφ]
        change hjbMildOpEval h.nonneg_T h.theta_le b c p g (truncJumpHamiltonian l R) αHat lam φ
          (hjbStatePt (right_mem_Icc.2 h.nonneg_T) i hθ_T) = _
        simp [hjbMildOpEval_def, hjbStatePt_def, projCharFlow_coe_eq h.theta_le h.driftField
          (fun r hr j ↦ h.bdry hr j) i (right_mem_Icc.2 h.nonneg_T)
          (right_mem_Icc.2 h.nonneg_T) le_rfl hθ_T,
          charFlow_init b (right_mem_Icc.2 h.nonneg_T)]
      rw [hterm_T]
      have hg_le : g i θ_T ≤ M_g := (le_abs_self _).trans (hMg i θ_T hθ_T)
      have hint_le :
          (∫ τ in (q.1 : ℝ)..T,
            (c τ i (charFlow b T i q.1 q.2.2 τ) + p τ i (charFlow b T i q.1 q.2.2 τ) * lam τ +
              ∑ j ∈ Finset.univ.erase i,
                (-truncJumpHamiltonian l R
                  (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i q.1 q.2.2 τ) -
                    extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i q.1 q.2.2 τ)) -
                  αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i q.1 q.2.2 τ) i j *
                    (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i q.1 q.2.2 τ) -
                      extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i q.1 q.2.2 τ))))) ≤
          ∫ τ in (q.1 : ℝ)..T,
            (M_c + M_p * |(lam : ℝ → ℝ) τ| + (Fintype.card I : ℝ) * H2 +
              K * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) := by
        refine intervalIntegral.integral_mono_on q.1.2.2
          ((intervalIntegrable_hjbMildOp h (continuous_truncJumpHamiltonian h hR)
            lam φ i (q.1, q.2.2)).mono_set (by
              rw [Set.uIcc_of_le h.nonneg_T]
              exact Set.uIcc_subset_Icc q.1.2 (right_mem_Icc.2 h.nonneg_T))
            |>.congr fun τ hτ ↦ by
              rw [Set.uIoc_of_le q.1.2.2] at hτ
              have hτ0T : τ ∈ Set.Icc 0 T := ⟨q.1.2.1.trans hτ.1.le, hτ.2⟩
              have hx_eq : (projCharFlow T h.theta_le b i q.1 q.2.2 τ : ℝ) =
                  charFlow b T i q.1 q.2.2 τ :=
                projCharFlow_coe_eq h.theta_le h.driftField (fun r hr j ↦ h.bdry hr j) i
                  q.1.2 hτ0T hτ.1.le q.2.2.2
              have hx_mem : charFlow b T i q.1 q.2.2 τ ∈ Set.Icc θ₀ θ₁ :=
                charFlow_mem_Icc h.driftField i (fun r hr ↦ h.bdry hr i)
                  q.1.2 hτ0T hτ.1.le q.2.2.2
              have hx_sub : projCharFlow T h.theta_le b i q.1 q.2.2 τ =
                  ⟨charFlow b T i q.1 q.2.2 τ, hx_mem⟩ := Subtype.ext hx_eq
              simp only [hjbJumpTerm_def, extendHJBValue_def, hx_sub,
                Set.projIcc_of_mem h.theta_le hx_mem])
          (hint_dom.mono_set (by
            rw [Set.uIcc_of_le h.nonneg_T]
            exact Set.uIcc_subset_Icc q.1.2 (right_mem_Icc.2 h.nonneg_T)))
          fun τ hτ ↦ ?_
        have hτ0T : τ ∈ Set.Icc 0 T := ⟨q.1.2.1.trans hτ.1, hτ.2⟩
        have hx_mem : charFlow b T i q.1 q.2.2 τ ∈ Set.Icc θ₀ θ₁ :=
          charFlow_mem_Icc h.driftField i (fun r hr ↦ h.bdry hr i) q.1.2 hτ0T hτ.1 q.2.2.2
        have hc_le : c τ i (charFlow b T i q.1 q.2.2 τ) ≤ M_c :=
          (le_abs_self _).trans (hMc τ hτ0T i _ hx_mem)
        have hp_le : p τ i (charFlow b T i q.1 q.2.2 τ) * lam τ ≤ M_p * |(lam : ℝ → ℝ) τ| := by
          calc p τ i (charFlow b T i q.1 q.2.2 τ) * lam τ
              ≤ |p τ i (charFlow b T i q.1 q.2.2 τ) * lam τ| := le_abs_self _
            _ = |p τ i (charFlow b T i q.1 q.2.2 τ)| * |(lam : ℝ → ℝ) τ| := abs_mul _ _
            _ ≤ M_p * |(lam : ℝ → ℝ) τ| :=
                mul_le_mul_of_nonneg_right (hMp τ hτ0T i _ hx_mem) (abs_nonneg _)
        have hsum_le :
            (∑ j ∈ Finset.univ.erase i,
              (-truncJumpHamiltonian l R
                (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i q.1 q.2.2 τ) -
                  extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i q.1 q.2.2 τ)) -
                αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i q.1 q.2.2 τ) i j *
                  (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i q.1 q.2.2 τ) -
                    extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i q.1 q.2.2 τ)))) ≤
            (Fintype.card I : ℝ) * H2 + K * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
          calc ∑ j ∈ Finset.univ.erase i, _
              ≤ ∑ _j ∈ Finset.univ.erase i,
                  (H2 + 2 * ‖αHat‖ * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                set d := extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i q.1 q.2.2 τ) -
                  extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i q.1 q.2.2 τ)
                have htr_nonpos : -truncJumpHamiltonian l R d ≤ 0 :=
                  neg_nonpos.2 (truncJumpHamiltonian_nonneg h.jumpCost R d)
                have hd_le : |d| ≤ 2 * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
                  have h1 : |extendHJBValue h.nonneg_T h.theta_le φ τ i
                      (charFlow b T i q.1 q.2.2 τ)| ≤
                      hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
                    simp only [extendHJBValue_def, Set.projIcc_of_mem h.theta_le hx_mem]
                    exact abs_apply_le_hjbSliceSup φ _ i ⟨_, hx_mem⟩
                  have h2 : |extendHJBValue h.nonneg_T h.theta_le φ τ j
                      (charFlow b T i q.1 q.2.2 τ)| ≤
                      hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
                    simp only [extendHJBValue_def, Set.projIcc_of_mem h.theta_le hx_mem]
                    exact abs_apply_le_hjbSliceSup φ _ j ⟨_, hx_mem⟩
                  have htri := abs_sub_le
                    (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i q.1 q.2.2 τ)) 0
                    (extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i q.1 q.2.2 τ))
                  simp only [sub_zero, zero_sub, abs_neg] at htri
                  linarith
                have ha_le :
                    -(αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i q.1 q.2.2 τ) i j * d) ≤
                    2 * ‖αHat‖ * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
                  calc -(αHat _ i j * d) ≤ |-(αHat _ i j * d)| := le_abs_self _
                    _ = |αHat _ i j| * |d| := by rw [abs_neg, abs_mul]
                    _ ≤ ‖αHat‖ * (2 * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) :=
                        mul_le_mul (abs_controlMap_le_norm αHat _ i j) hd_le
                          (abs_nonneg _) (norm_nonneg _)
                    _ = 2 * ‖αHat‖ * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by ring
                linarith
            _ ≤ (Fintype.card I : ℝ) *
                  (H2 + 2 * ‖αHat‖ * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hsup_nn : 0 ≤ hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) :=
                  hjbSliceSup_nonneg h.theta_le φ _
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _))
                  (by positivity)
            _ = (Fintype.card I : ℝ) * H2 + K * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
                simp only [K]; ring
        linarith
      have hds := hdom_split q.1.2
      simp only [hjbStatePt_def] at *
      linarith
    obtain ⟨δ, hδ_pos, hδ_unif⟩ : ∃ δ : ℝ, 0 < δ ∧
        ∀ (k j : I) {t τ θ : ℝ} (ht : t ∈ Set.Icc 0 T) (hτ : τ ∈ Set.Icc 0 T)
          (hθ : θ ∈ Set.Icc θ₀ θ₁) (htτ : t ≤ τ), τ - t ≤ δ →
          |φ (hjbStatePt hτ j
              (charFlow_mem_Icc h.driftField k (fun r hr ↦ h.bdry hr k) ht hτ htτ hθ)) -
            φ (hjbStatePt ht j hθ)| ≤ 1 := by
      let pairType := I × I
      have hunif_kj : ∀ p : pairType, ∃ δ_p : ℝ, 0 < δ_p ∧
          ∀ {t τ θ : ℝ} (ht : t ∈ Set.Icc 0 T) (hτ : τ ∈ Set.Icc 0 T)
            (hθ : θ ∈ Set.Icc θ₀ θ₁) (htτ : t ≤ τ), τ - t < δ_p →
            |φ (hjbStatePt hτ p.2
                (charFlow_mem_Icc h.driftField p.1 (fun r hr ↦ h.bdry hr p.1) ht hτ htτ hθ)) -
              φ (hjbStatePt ht p.2 hθ)| ≤ 1 := by
        rintro ⟨k, j⟩
        let G_kj : (Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁) × Set.Icc (0 : ℝ) T → ℝ := fun z ↦
          φ ⟨z.2, equivDiscreteIdx I j, projCharFlow T h.theta_le b k z.1.1 z.1.2 z.2⟩
        have hG_cont : Continuous G_kj := by
          have harg : Continuous
              (fun z : (Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁) × Set.Icc (0 : ℝ) T ↦
                (((z.1.1 : ℝ), (z.2 : ℝ)), (z.1.2 : ℝ))) := by fun_prop
          have hp_cont := (continuousOn_projCharFlow h.theta_le h.driftField k).comp_continuous harg
            fun z ↦ ⟨⟨z.1.1.2, z.2.2⟩, mem_univ _⟩
          exact φ.continuous.comp
            (continuous_snd.prodMk (continuous_const.prodMk hp_cont))
        obtain ⟨δ_p, hδp_pos, hδp⟩ := Metric.uniformContinuous_iff.1
          (CompactSpace.uniformContinuous_of_continuous hG_cont) 1 zero_lt_one
        refine ⟨δ_p, hδp_pos, fun {t τ θ} ht hτ hθ htτ hdiff ↦ ?_⟩
        let z₁ : (Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁) × Set.Icc (0 : ℝ) T :=
          ((⟨t, ht⟩, ⟨θ, hθ⟩), ⟨τ, hτ⟩)
        let z₀ : (Set.Icc (0 : ℝ) T × Set.Icc θ₀ θ₁) × Set.Icc (0 : ℝ) T :=
          ((⟨t, ht⟩, ⟨θ, hθ⟩), ⟨t, ht⟩)
        have hd_z : dist z₁ z₀ < δ_p := by
          have h1 : dist z₁ z₀ = |τ - t| := by
            simp [z₁, z₀, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]
          rw [h1, abs_of_nonneg (sub_nonneg.2 htτ)]
          exact hdiff
        have hval := (hδp hd_z).le
        rw [Real.dist_eq] at hval
        have hsub1 : projCharFlow T h.theta_le b k t θ τ =
            ⟨charFlow b T k t θ τ,
              charFlow_mem_Icc h.driftField k (fun r hr ↦ h.bdry hr k) ht hτ htτ hθ⟩ :=
          Subtype.ext (projCharFlow_coe_eq h.theta_le h.driftField (fun r hr m ↦ h.bdry hr m)
            k ht hτ htτ hθ)
        have hsub0 : projCharFlow T h.theta_le b k t θ t = ⟨θ, hθ⟩ :=
          Subtype.ext (by
            simp [projCharFlow_def, charFlow_init b ht, Set.projIcc_of_mem h.theta_le hθ])
        simpa only [G_kj, z₁, z₀, hsub1, hsub0, hjbStatePt_def] using hval
      choose δ_fn hδ_fn_pos hδ_fn using hunif_kj
      have hne_univ : (Finset.univ : Finset pairType).Nonempty := ⟨(i₀, i₀), Finset.mem_univ _⟩
      set δ₀ := (Finset.univ : Finset pairType).inf' hne_univ δ_fn
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne_univ).2 fun p _ ↦ hδ_fn_pos p
      refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun k j {t τ θ} ht hτ hθ htτ hle ↦ ?_⟩
      have hlt_p : τ - t < δ_fn (k, j) := by
        have hle_inf : δ₀ ≤ δ_fn (k, j) := Finset.inf'_le δ_fn (Finset.mem_univ (k, j))
        linarith
      exact hδ_fn (k, j) ht hτ hθ htτ hlt_p
    have hstep_min : ∀ {t s : ℝ} (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T)
        (hts : t ≤ s) (hdiff : s - t ≤ δ),
        φ ⟨⟨s, hs⟩, (uMin ⟨s, hs⟩).1, (uMin ⟨s, hs⟩).2⟩ -
          φ ⟨⟨t, ht⟩, (uMin ⟨t, ht⟩).1, (uMin ⟨t, ht⟩).2⟩ ≤
        ∫ τ in t..s,
          (M_c + M_p * |(lam : ℝ → ℝ) τ| + (Fintype.card I : ℝ) * H2 +
            K * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) := by
      intro t s ht hs hts hdiff
      set u₀ := uMin ⟨t, ht⟩
      let i : I := (equivDiscreteIdx I).symm u₀.1
      set θ : ℝ := (u₀.2 : ℝ)
      have hθ : θ ∈ Set.Icc θ₀ θ₁ := u₀.2.2
      have hu₀_pt : (⟨⟨t, ht⟩, u₀.1, u₀.2⟩ : HJBStateDomain I T θ₀ θ₁) = hjbStatePt ht i hθ := by
        rcases u₀ with ⟨d, x⟩; simp [hjbStatePt_def, i, θ]
      set θ_s := charFlow b T i t θ s
      have hθ_s : θ_s ∈ Set.Icc θ₀ θ₁ :=
        charFlow_mem_Icc h.driftField i (fun r hr ↦ h.bdry hr i) ht hs hts hθ
      have hmin_s : φ ⟨⟨s, hs⟩, (uMin ⟨s, hs⟩).1, (uMin ⟨s, hs⟩).2⟩ ≤
          φ (hjbStatePt hs i hθ_s) :=
        huMin ⟨s, hs⟩ ⟨equivDiscreteIdx I i, ⟨θ_s, hθ_s⟩⟩
      rw [hu₀_pt, hjbTruncOp_char_seg h hR lam hφ ht hs hts i hθ]
      refine (sub_le_sub_left (add_le_add_right hmin_s _) _).trans ?_
      rw [sub_add_cancel_right, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_mono_on hts
        (((intervalIntegrable_hjbMildOp h (continuous_truncJumpHamiltonian h hR)
          lam φ i (⟨t, ht⟩, ⟨θ, hθ⟩)).mono_set (by
            rw [Set.uIcc_of_le h.nonneg_T]; exact Set.uIcc_subset_Icc ht hs)
          |>.congr fun τ hτ ↦ by
            rw [Set.uIoc_of_le hts] at hτ
            have hτ0T : τ ∈ Set.Icc 0 T := ⟨ht.1.trans hτ.1.le, hτ.2.trans hs.2⟩
            have hx_eq : (projCharFlow T h.theta_le b i t θ τ : ℝ) =
                charFlow b T i t θ τ :=
              projCharFlow_coe_eq h.theta_le h.driftField (fun r hr j ↦ h.bdry hr j) i
                ht hτ0T hτ.1.le hθ
            have hx_mem : charFlow b T i t θ τ ∈ Set.Icc θ₀ θ₁ :=
              charFlow_mem_Icc h.driftField i (fun r hr ↦ h.bdry hr i) ht hτ0T hτ.1.le hθ
            have hx_sub : projCharFlow T h.theta_le b i t θ τ =
                ⟨charFlow b T i t θ τ, hx_mem⟩ := Subtype.ext hx_eq
            simp only [hjbJumpTerm_def, extendHJBValue_def, hx_sub,
              Set.projIcc_of_mem h.theta_le hx_mem]).neg)
        (hint_dom.mono_set (by
          rw [Set.uIcc_of_le h.nonneg_T]; exact Set.uIcc_subset_Icc ht hs))
        fun τ hτ ↦ ?_
      have hτ0T : τ ∈ Set.Icc 0 T := ⟨ht.1.trans hτ.1, hτ.2.trans hs.2⟩
      have hx_mem : charFlow b T i t θ τ ∈ Set.Icc θ₀ θ₁ :=
        charFlow_mem_Icc h.driftField i (fun r hr ↦ h.bdry hr i) ht hτ0T hτ.1 hθ
      have hc_ge : -M_c ≤ c τ i (charFlow b T i t θ τ) := (abs_le.1 (hMc τ hτ0T i _ hx_mem)).1
      have hp_ge : -(M_p * |(lam : ℝ → ℝ) τ|) ≤ p τ i (charFlow b T i t θ τ) * lam τ := by
        have habs : |p τ i (charFlow b T i t θ τ) * lam τ| ≤ M_p * |(lam : ℝ → ℝ) τ| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hMp τ hτ0T i _ hx_mem) (abs_nonneg _)
        exact (abs_le.1 habs).1
      have hsum_ge :
          -((Fintype.card I : ℝ) * H2 + K * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) ≤
          ∑ j ∈ Finset.univ.erase i,
            (-truncJumpHamiltonian l R
              (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)) -
              αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i t θ τ) i j *
                (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                  extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ))) := by
        have hterm_ge : ∀ j ∈ Finset.univ.erase i,
            -(H2 + 2 * ‖αHat‖ * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) ≤
              -truncJumpHamiltonian l R
                (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                  extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)) -
                αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i t θ τ) i j *
                  (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                    extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)) := by
          intro j _
          have hd_unif_i := hδ_unif i i ht hτ0T hθ hτ.1 (by linarith [hτ.2])
          have hd_unif_j := hδ_unif i j ht hτ0T hθ hτ.1 (by linarith [hτ.2])
          have hmin_ij : φ (hjbStatePt ht i hθ) ≤ φ (hjbStatePt ht j hθ) := by
            rw [← hu₀_pt]
            exact huMin ⟨t, ht⟩ ⟨equivDiscreteIdx I j, u₀.2⟩
          have hd_le2 :
              extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ) ≤ 2 := by
            simp only [extendHJBValue_def, Set.projIcc_of_mem h.nonneg_T hτ0T,
              Set.projIcc_of_mem h.theta_le hx_mem]
            change φ (hjbStatePt hτ0T i hx_mem) - φ (hjbStatePt hτ0T j hx_mem) ≤ 2
            linarith [(abs_le.1 hd_unif_i).2, (abs_le.1 hd_unif_j).1]
          have htr_le_H2 :
              truncJumpHamiltonian l R
                (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
                  extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)) ≤ H2 := by
            set x := extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
              extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)
            have hclamp_le : max (-2 * R) (min (2 * R) x) ≤ 2 :=
              max_le (by linarith) ((min_le_right _ _).trans hd_le2)
            exact (monotone_jumpHamiltonian h.jumpCost hclamp_le).trans (le_max_left _ _)
          set d := extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ) -
            extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ)
          have hd_abs : |d| ≤ 2 * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
            have h1 : |extendHJBValue h.nonneg_T h.theta_le φ τ i
                (charFlow b T i t θ τ)| ≤ hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
              simp only [extendHJBValue_def, Set.projIcc_of_mem h.theta_le hx_mem]
              exact abs_apply_le_hjbSliceSup φ _ i ⟨_, hx_mem⟩
            have h2 : |extendHJBValue h.nonneg_T h.theta_le φ τ j
                (charFlow b T i t θ τ)| ≤ hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
              simp only [extendHJBValue_def, Set.projIcc_of_mem h.theta_le hx_mem]
              exact abs_apply_le_hjbSliceSup φ _ j ⟨_, hx_mem⟩
            have htri := abs_sub_le
              (extendHJBValue h.nonneg_T h.theta_le φ τ i (charFlow b T i t θ τ)) 0
              (extendHJBValue h.nonneg_T h.theta_le φ τ j (charFlow b T i t θ τ))
            simp only [sub_zero, zero_sub, abs_neg] at htri
            linarith
          have ha_abs : |αHat (Set.projIcc 0 T h.nonneg_T τ, charFlow b T i t θ τ) i j * d| ≤
              2 * ‖αHat‖ * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
            rw [abs_mul]
            calc |αHat _ i j| * |d| ≤ ‖αHat‖ * (2 * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) :=
                  mul_le_mul (abs_controlMap_le_norm αHat _ i j) hd_abs
                    (abs_nonneg _) (norm_nonneg _)
              _ = 2 * ‖αHat‖ * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by ring
          linarith [(abs_le.1 ha_abs).2]
        have hsum_bound := Finset.sum_le_sum hterm_ge
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_bound
        have hcard_le : ((Finset.univ.erase i).card : ℝ) *
            (H2 + 2 * ‖αHat‖ * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) ≤
            (Fintype.card I : ℝ) * H2 + K * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
          have hnn : 0 ≤ H2 + 2 * ‖αHat‖ * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
            have hsup_nn := hjbSliceSup_nonneg h.theta_le φ (Set.projIcc 0 T h.nonneg_T τ)
            positivity
          calc ((Finset.univ.erase i).card : ℝ) *
                (H2 + 2 * ‖αHat‖ * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ))
              ≤ (Fintype.card I : ℝ) *
                  (H2 + 2 * ‖αHat‖ * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hnn
            _ = (Fintype.card I : ℝ) * H2 + K * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
                simp only [K]; ring
        linarith
      linarith
    have hlower : ∀ q : HJBStateDomain I T θ₀ θ₁,
        -φ q ≤ B₀ + K * ∫ τ in (q.1 : ℝ)..T, hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ) := by
      intro q
      set t : ℝ := (q.1 : ℝ)
      have ht : t ∈ Set.Icc 0 T := q.1.2
      set N : ℕ := Nat.ceil (T / δ) + 1
      have hN_pos : (0 : ℝ) < N := by positivity
      have hstep_le : (T - t) / (N : ℝ) ≤ δ := by
        have hceil : T / δ ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_succ _))
        rw [div_le_iff₀ hN_pos]
        linarith [(div_le_iff₀ hδ_pos).1 hceil, ht.1]
      let tk : ℕ → ℝ := fun k ↦ t + (k : ℝ) * ((T - t) / (N : ℝ))
      have htk_mem : ∀ k ≤ N, tk k ∈ Set.Icc 0 T := fun k hk ↦ by
        simp only [tk, Set.mem_Icc]
        constructor
        · have : 0 ≤ (k : ℝ) * ((T - t) / (N : ℝ)) :=
            mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.2 ht.2) hN_pos.le)
          linarith [ht.1]
        · have h1 : (k : ℝ) * ((T - t) / (N : ℝ)) ≤ (N : ℝ) * ((T - t) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk)
              (div_nonneg (sub_nonneg.2 ht.2) hN_pos.le)
          have h2 : (N : ℝ) * ((T - t) / (N : ℝ)) = T - t := mul_div_cancel₀ _ hN_pos.ne'
          linarith
      have hind : ∀ (k : ℕ) (hk : k ≤ N),
          φ ⟨⟨tk k, htk_mem k hk⟩, (uMin ⟨tk k, htk_mem k hk⟩).1,
              (uMin ⟨tk k, htk_mem k hk⟩).2⟩ -
            φ ⟨⟨t, ht⟩, (uMin ⟨t, ht⟩).1, (uMin ⟨t, ht⟩).2⟩ ≤
          ∫ τ in t..(tk k),
            (M_c + M_p * |(lam : ℝ → ℝ) τ| + (Fintype.card I : ℝ) * H2 +
              K * hjbSliceSup φ (Set.projIcc 0 T h.nonneg_T τ)) := by
        intro k
        induction k with
        | zero =>
          intro _
          have htk0 : tk 0 = t := by simp [tk]
          simp [htk0]
        | succ m ih =>
          intro hm1
          have hm : m ≤ N := Nat.le_of_succ_le hm1
          have hle_m : t ≤ tk m := by
            simp only [tk]
            have : 0 ≤ (m : ℝ) * ((T - t) / (N : ℝ)) :=
              mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.2 ht.2) hN_pos.le)
            linarith
          have hle_m1 : tk m ≤ tk (m + 1) := by
            simp only [tk, Nat.cast_add, Nat.cast_one]
            have : 0 ≤ (T - t) / (N : ℝ) := div_nonneg (sub_nonneg.2 ht.2) hN_pos.le
            linarith
          have hdiff_m : tk (m + 1) - tk m ≤ δ := by
            have heq : tk (m + 1) - tk m = (T - t) / (N : ℝ) := by
              simp only [tk, Nat.cast_add, Nat.cast_one]; ring
            rw [heq]; exact hstep_le
          have hs1 := hstep_min (htk_mem m hm) (htk_mem (m + 1) hm1) hle_m1 hdiff_m
          have hs0 := ih hm
          have hsub1 : Set.uIcc t (tk m) ⊆ Set.uIcc 0 T := by
            rw [Set.uIcc_of_le h.nonneg_T]
            exact Set.uIcc_subset_Icc ht (htk_mem m hm)
          have hsub2 : Set.uIcc (tk m) (tk (m + 1)) ⊆ Set.uIcc 0 T := by
            rw [Set.uIcc_of_le h.nonneg_T]
            exact Set.uIcc_subset_Icc (htk_mem m hm) (htk_mem (m + 1) hm1)
          have hadd_int := intervalIntegral.integral_add_adjacent_intervals
            (hint_dom.mono_set hsub1) (hint_dom.mono_set hsub2)
          linarith
      have hN_eq : tk N = T := by
        simp only [tk]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
      have htot := hind N le_rfl
      have hT_pt : (⟨tk N, htk_mem N le_rfl⟩ : Set.Icc (0 : ℝ) T) =
          ⟨T, right_mem_Icc.2 h.nonneg_T⟩ := Subtype.ext hN_eq
      simp only [hT_pt] at htot
      rw [hN_eq] at htot
      set uT := uMin ⟨T, right_mem_Icc.2 h.nonneg_T⟩
      let iT : I := (equivDiscreteIdx I).symm uT.1
      have hφT : φ ⟨⟨T, right_mem_Icc.2 h.nonneg_T⟩, uT.1, uT.2⟩ = g iT uT.2 := by
        have hptT : (⟨⟨T, right_mem_Icc.2 h.nonneg_T⟩, uT.1, uT.2⟩ : HJBStateDomain I T θ₀ θ₁) =
            hjbStatePt (right_mem_Icc.2 h.nonneg_T) iT uT.2.2 := by
          rcases uT with ⟨d, x⟩; simp [hjbStatePt_def, iT]
        rw [hptT, ← hφ]
        change hjbMildOpEval h.nonneg_T h.theta_le b c p g (truncJumpHamiltonian l R) αHat lam φ
          (hjbStatePt (right_mem_Icc.2 h.nonneg_T) iT uT.2.2) = _
        simp [hjbMildOpEval_def, hjbStatePt_def, projCharFlow_coe_eq h.theta_le h.driftField
          (fun r hr j ↦ h.bdry hr j) iT (right_mem_Icc.2 h.nonneg_T)
          (right_mem_Icc.2 h.nonneg_T) le_rfl uT.2.2,
          charFlow_init b (right_mem_Icc.2 h.nonneg_T)]
      have hgT_ge : -M_g ≤ g iT uT.2 := (abs_le.1 (hMg iT uT.2 uT.2.2)).1
      have hmin_q : φ ⟨⟨t, ht⟩, (uMin ⟨t, ht⟩).1, (uMin ⟨t, ht⟩).2⟩ ≤ φ q :=
        huMin ⟨t, ht⟩ ⟨q.2.1, q.2.2⟩
      have hds := hdom_split ht
      linarith
    exact backward_exp_sup_bound h.nonneg_T h.theta_le φ hB₀_nn hK_nn fun q ↦
      abs_le.2 ⟨by linarith [hlower q], hupper q⟩

/-- **Existence and uniqueness of the HJB mild solution (`\eqref{e:PhiInt}`, lines 298–309)**:
for any `IsHJBData` and any dual multiplier `lam : L2Interval T`, there exists a unique continuous
function `φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)` satisfying `hjbIntegralOp h lam φ = φ`. -/
theorem existsUnique_hjbIntegralOp {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T) :
    ∃! φ : C(HJBStateDomain I T θ₀ θ₁, ℝ), hjbIntegralOp h lam φ = φ := by
  obtain ⟨M_φ, hM_nn, hbound⟩ := exists_apriori_bound_hjbTruncOp h (norm_nonneg lam)
  obtain ⟨φ₀, hfp₀, _⟩ := existsUnique_hjbTruncOp h hM_nn lam
  have hnorm₀ : ‖φ₀‖ ≤ M_φ := hbound le_rfl hM_nn hfp₀
  refine ⟨φ₀, ?_, fun φ hφ ↦ ?_⟩
  · dsimp only
    rw [← hjbTruncOp_eq_hjbIntegralOp_of_norm_le h lam hnorm₀]
    exact hfp₀
  · set R := max M_φ ‖φ‖
    have hR : 0 ≤ R := hM_nn.trans (le_max_left _ _)
    obtain ⟨φ_R, _, hunique_R⟩ := existsUnique_hjbTruncOp h hR lam
    have hfp_φ₀ : hjbTruncOp h R lam φ₀ = φ₀ := by
      rw [hjbTruncOp_eq_hjbIntegralOp_of_norm_le h lam (hnorm₀.trans (le_max_left _ _)),
        ← hjbTruncOp_eq_hjbIntegralOp_of_norm_le h lam hnorm₀]
      exact hfp₀
    have hfp_φ : hjbTruncOp h R lam φ = φ := by
      rw [hjbTruncOp_eq_hjbIntegralOp_of_norm_le h lam (le_max_right _ _)]
      exact hφ
    rw [hunique_R φ hfp_φ, hunique_R φ₀ hfp_φ₀]

/-- The unique continuous HJB value function `φ[λ]` solving `\eqref{e:PhiInt}`. -/
noncomputable def hjbValueFn {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T) :
    C(HJBStateDomain I T θ₀ θ₁, ℝ) :=
  (existsUnique_hjbIntegralOp h lam).choose

/-- Fixed-point equation `hjbIntegralOp h lam (hjbValueFn h lam) = hjbValueFn h lam`. -/
theorem hjbIntegralOp_hjbValueFn {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T) :
    hjbIntegralOp h lam (hjbValueFn h lam) = hjbValueFn h lam :=
  (existsUnique_hjbIntegralOp h lam).choose_spec.1

/-- Uniqueness characterization: any fixed point `φ` of `hjbIntegralOp h lam` equals
`hjbValueFn h lam`. -/
theorem eq_hjbValueFn_of_fixedPoint {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    {φ : C(HJBStateDomain I T θ₀ θ₁, ℝ)} (hφ : hjbIntegralOp h lam φ = φ) :
    φ = hjbValueFn h lam :=
  (existsUnique_hjbIntegralOp h lam).choose_spec.2 φ hφ

/-- Terminal condition `φ[λ](T, i, θ) = g i θ` at `t = T`. -/
@[simp, grind =]
theorem hjbValueFn_terminal {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T)
    (i : I) {θ : ℝ} (hθ : θ ∈ Set.Icc θ₀ θ₁) :
    hjbValueFn h lam (hjbStatePt (right_mem_Icc.2 h.nonneg_T) i hθ) = g i θ := by
  rw [← hjbIntegralOp_hjbValueFn h lam, hjbIntegralOp_apply]
  simp [charFlow_init b (right_mem_Icc.2 h.nonneg_T)]

/-- Uniform a priori supremum bound on `hjbValueFn h lam` over bounded `L²([0, T])` balls. -/
theorem exists_norm_hjbValueFn_le {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {R_lam : ℝ} (hR : 0 ≤ R_lam) :
    ∃ M_φ : ℝ, 0 ≤ M_φ ∧ ∀ {lam : L2Interval T}, ‖lam‖ ≤ R_lam → ‖hjbValueFn h lam‖ ≤ M_φ := by
  obtain ⟨M_φ, hM_nn, hbound⟩ := exists_apriori_bound_hjbTruncOp h hR
  refine ⟨M_φ, hM_nn, fun {lam} hlam ↦ ?_⟩
  have hfp : hjbTruncOp h ‖hjbValueFn h lam‖ lam (hjbValueFn h lam) = hjbValueFn h lam := by
    rw [hjbTruncOp_eq_hjbIntegralOp_of_norm_le h lam le_rfl]
    exact hjbIntegralOp_hjbValueFn h lam
  exact hbound hlam (norm_nonneg _) hfp

/-- Pointwise a priori supremum bound on `‖hjbValueFn h lam‖`. -/
theorem norm_hjbValueFn_le {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat) (lam : L2Interval T) :
    ∃ M_φ : ℝ, 0 ≤ M_φ ∧ ‖hjbValueFn h lam‖ ≤ M_φ := by
  obtain ⟨M_φ, hM_nn, hle⟩ := exists_norm_hjbValueFn_le h (norm_nonneg lam)
  exact ⟨M_φ, hM_nn, hle le_rfl⟩

/-- Uniform `L²([0, T])`-Lipschitz continuity of `lam ↦ hjbValueFn h lam` on bounded balls
`{lam | ‖lam‖ ≤ R_lam}`. -/
theorem exists_lipschitz_hjbValueFn {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    {R_lam : ℝ} (hR : 0 ≤ R_lam) :
    ∃ C_lip : ℝ, 0 ≤ C_lip ∧ ∀ {lam₁ lam₂ : L2Interval T},
      ‖lam₁‖ ≤ R_lam → ‖lam₂‖ ≤ R_lam →
      ‖hjbValueFn h lam₁ - hjbValueFn h lam₂‖ ≤ C_lip * ‖lam₁ - lam₂‖ := by
  obtain ⟨_, M_p, _, _, hMp0, _, _, hMp, _⟩ := exists_hjb_bounds h
  obtain ⟨M_φ, _, hM_bound⟩ := exists_norm_hjbValueFn_le h hR
  set L_H : ℝ := jumpOptRate l (2 * M_φ)
  set K : ℝ := 2 * (Fintype.card I : ℝ) * (L_H + ‖αHat‖)
  set C_lip : ℝ := (K + 1) * (M_p * Real.sqrt (max T 0)) * Real.exp ((K + 1) * T)
  have hL_nn : 0 ≤ L_H := jumpOptRate_nonneg h.jumpCost (2 * M_φ)
  have hK_nn : 0 ≤ K := by positivity
  have hC_nn : 0 ≤ C_lip := by positivity
  refine ⟨C_lip, hC_nn, fun {lam₁ lam₂} hlam₁ hlam₂ ↦ ?_⟩
  set φ₁ := hjbValueFn h lam₁
  set φ₂ := hjbValueFn h lam₂
  have hφ₁_le : ‖φ₁‖ ≤ M_φ := hM_bound hlam₁
  have hφ₂_le : ‖φ₂‖ ≤ M_φ := hM_bound hlam₂
  set A : ℝ := M_p * Real.sqrt (max T 0) * ‖lam₁ - lam₂‖
  have hA_nn : 0 ≤ A := by positivity
  have hH_cont : Continuous (jumpHamiltonian l) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_jumpHamiltonian h.jumpCost x).continuousAt
  have hgronwall : ∀ q : HJBStateDomain I T θ₀ θ₁,
      |(φ₁ - φ₂) q| ≤
        A + K * ∫ τ in (q.1 : ℝ)..T, hjbSliceSup (φ₁ - φ₂) (Set.projIcc 0 T h.nonneg_T τ) := by
    intro q
    let i : I := (equivDiscreteIdx I).symm q.2.1
    have hsub_q : Set.uIcc (q.1 : ℝ) T ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le h.nonneg_T]
      exact Set.uIcc_subset_Icc q.1.2 (right_mem_Icc.2 h.nonneg_T)
    have hint1 := (intervalIntegrable_hjbMildOp h hH_cont lam₁ φ₁ i (q.1, q.2.2)).mono_set hsub_q
    have hint2 := (intervalIntegrable_hjbMildOp h hH_cont lam₂ φ₂ i (q.1, q.2.2)).mono_set hsub_q
    have hdiff_q : φ₁ q - φ₂ q =
        ∫ τ in (q.1 : ℝ)..T,
          (p τ i (projCharFlow T h.theta_le b i q.1 q.2.2 τ : ℝ) *
              ((lam₁ - lam₂ : L2Interval T) τ) +
            (hjbJumpTerm (jumpHamiltonian l) αHat φ₁ (Set.projIcc 0 T h.nonneg_T τ) i
                (projCharFlow T h.theta_le b i q.1 q.2.2 τ) -
              hjbJumpTerm (jumpHamiltonian l) αHat φ₂ (Set.projIcc 0 T h.nonneg_T τ) i
                (projCharFlow T h.theta_le b i q.1 q.2.2 τ))) := by
      have hfp1 : hjbIntegralOp h lam₁ φ₁ q = φ₁ q :=
        congrFun (congrArg DFunLike.coe (hjbIntegralOp_hjbValueFn h lam₁)) q
      have hfp2 : hjbIntegralOp h lam₂ φ₂ q = φ₂ q :=
        congrFun (congrArg DFunLike.coe (hjbIntegralOp_hjbValueFn h lam₂)) q
      rw [← hfp1, ← hfp2]
      change hjbMildOpEval h.nonneg_T h.theta_le b c p g (jumpHamiltonian l) αHat lam₁ φ₁ q -
        hjbMildOpEval h.nonneg_T h.theta_le b c p g (jumpHamiltonian l) αHat lam₂ φ₂ q = _
      simp only [hjbMildOpEval_def]
      rw [add_sub_add_right_eq_sub, ← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr_ae ?_
      have hsub_ioc : Set.uIoc (q.1 : ℝ) T ⊆ Set.Icc 0 T := by
        rw [Set.uIoc_of_le q.1.2.2]
        exact Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc q.1.2.1 le_rfl)
      have hae_sub := ae_imp_of_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset hsub_ioc (Lp.coeFn_sub lam₁ lam₂))
      filter_upwards [hae_sub] with τ hτ hτ_mem
      rw [hτ hτ_mem, Pi.sub_apply]
      ring
    let B_diff : ℝ → ℝ := fun τ ↦
      M_p * |((lam₁ - lam₂ : L2Interval T) : ℝ → ℝ) τ| +
        K * hjbSliceSup (φ₁ - φ₂) (Set.projIcc 0 T h.nonneg_T τ)
    have hB_diff_int : IntervalIntegrable B_diff volume (q.1 : ℝ) T := by
      have hi_l : IntervalIntegrable
          (fun τ ↦ M_p * |((lam₁ - lam₂ : L2Interval T) : ℝ → ℝ) τ|) volume (q.1 : ℝ) T :=
        ((intervalIntegrable_lam h.nonneg_T (lam₁ - lam₂)).norm.const_mul M_p).mono_set hsub_q
      have hi_s : IntervalIntegrable
          (fun τ ↦ K * hjbSliceSup (φ₁ - φ₂) (Set.projIcc 0 T h.nonneg_T τ))
          volume (q.1 : ℝ) T := by
        rcases isEmpty_or_nonempty I with hEmpty | hNonempty
        · have : IsEmpty (DiscreteIdx I × Set.Icc θ₀ θ₁) :=
            ⟨fun u ↦ hEmpty.false ((equivDiscreteIdx I).symm u.1)⟩
          have hzero : (fun τ : ℝ ↦ K * hjbSliceSup (φ₁ - φ₂) (Set.projIcc 0 T h.nonneg_T τ)) =
              fun _ ↦ 0 := by
            ext τ; simp [hjbSliceSup]
          rw [hzero]
          exact intervalIntegrable_const
        · have : Nonempty I := hNonempty
          exact ((intervalIntegrable_hjbSliceSup h.nonneg_T h.theta_le (φ₁ - φ₂)).const_mul
            K).mono_set hsub_q
      exact hi_l.add hi_s
    have hpt_diff : ∀ τ ∈ Set.Ioc (q.1 : ℝ) T,
        ‖p τ i (projCharFlow T h.theta_le b i q.1 q.2.2 τ : ℝ) *
            ((lam₁ - lam₂ : L2Interval T) τ) +
          (hjbJumpTerm (jumpHamiltonian l) αHat φ₁ (Set.projIcc 0 T h.nonneg_T τ) i
              (projCharFlow T h.theta_le b i q.1 q.2.2 τ) -
            hjbJumpTerm (jumpHamiltonian l) αHat φ₂ (Set.projIcc 0 T h.nonneg_T τ) i
              (projCharFlow T h.theta_le b i q.1 q.2.2 τ))‖ ≤ B_diff τ := by
      intro τ hτ
      have hτ0T : τ ∈ Set.Icc 0 T := ⟨q.1.2.1.trans hτ.1.le, hτ.2⟩
      set τ' : Set.Icc (0 : ℝ) T := ⟨τ, hτ0T⟩
      set x : Set.Icc θ₀ θ₁ := projCharFlow T h.theta_le b i q.1 q.2.2 τ
      have hprojτ : Set.projIcc 0 T h.nonneg_T τ = τ' := Set.projIcc_of_mem h.nonneg_T hτ0T
      have hp_bound : |p τ i (x : ℝ) * ((lam₁ - lam₂ : L2Interval T) τ)| ≤
          M_p * |((lam₁ - lam₂ : L2Interval T) : ℝ → ℝ) τ| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hMp τ hτ0T i (x : ℝ) x.2) (abs_nonneg _)
      have hj_bound :
          |hjbJumpTerm (jumpHamiltonian l) αHat φ₁ τ' i x -
            hjbJumpTerm (jumpHamiltonian l) αHat φ₂ τ' i x| ≤
            K * hjbSliceSup (φ₁ - φ₂) τ' := by
        have hsup_nn : 0 ≤ hjbSliceSup (φ₁ - φ₂) τ' :=
          (abs_nonneg _).trans (abs_apply_le_hjbSliceSup (φ₁ - φ₂) τ' i x)
        have hbase := abs_hjbJumpTerm_sub_le (H := jumpHamiltonian l) αHat φ₁ φ₂ τ' i x
          (M := 2 * hjbSliceSup (φ₁ - φ₂) τ') hL_nn (by positivity)
          (fun j _ ↦ by
            have hd₁_le : φ₁ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₁ ⟨τ', equivDiscreteIdx I j, x⟩ ≤
                2 * M_φ := by
              have h1 := (ContinuousMap.norm_coe_le_norm φ₁
                ⟨τ', equivDiscreteIdx I i, x⟩).trans hφ₁_le
              have h2 := (ContinuousMap.norm_coe_le_norm φ₁
                ⟨τ', equivDiscreteIdx I j, x⟩).trans hφ₁_le
              linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]
            have hd₂_le : φ₂ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I j, x⟩ ≤
                2 * M_φ := by
              have h1 := (ContinuousMap.norm_coe_le_norm φ₂
                ⟨τ', equivDiscreteIdx I i, x⟩).trans hφ₂_le
              have h2 := (ContinuousMap.norm_coe_le_norm φ₂
                ⟨τ', equivDiscreteIdx I j, x⟩).trans hφ₂_le
              linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]
            exact abs_jumpHamiltonian_sub_le h.jumpCost hd₁_le hd₂_le)
          (fun j _ ↦ by
            have h1 : |(φ₁ - φ₂) ⟨τ', equivDiscreteIdx I i, x⟩| ≤
                hjbSliceSup (φ₁ - φ₂) τ' := abs_apply_le_hjbSliceSup (φ₁ - φ₂) τ' i x
            have h2 : |(φ₁ - φ₂) ⟨τ', equivDiscreteIdx I j, x⟩| ≤
                hjbSliceSup (φ₁ - φ₂) τ' := abs_apply_le_hjbSliceSup (φ₁ - φ₂) τ' j x
            have htri := abs_sub_le ((φ₁ - φ₂) ⟨τ', equivDiscreteIdx I i, x⟩) 0
              ((φ₁ - φ₂) ⟨τ', equivDiscreteIdx I j, x⟩)
            simp only [sub_zero, zero_sub, abs_neg, ContinuousMap.sub_apply] at htri h1 h2
            have hrew :
                (φ₁ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₁ ⟨τ', equivDiscreteIdx I j, x⟩) -
                (φ₂ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I j, x⟩) =
                (φ₁ ⟨τ', equivDiscreteIdx I i, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I i, x⟩) -
                (φ₁ ⟨τ', equivDiscreteIdx I j, x⟩ - φ₂ ⟨τ', equivDiscreteIdx I j, x⟩) := by ring
            rw [hrew]
            linarith)
        exact hbase.trans_eq (by simp only [K]; ring)
      dsimp only [B_diff]
      rw [Real.norm_eq_abs, hprojτ]
      exact (abs_add_le _ _).trans (add_le_add hp_bound hj_bound)
    have hnorm_q := intervalIntegral.norm_integral_le_of_norm_le q.1.2.2
      (ae_of_all _ hpt_diff) hB_diff_int
    rw [Real.norm_eq_abs, ← hdiff_q] at hnorm_q
    have hi_l0 : IntervalIntegrable
        (fun τ ↦ M_p * |((lam₁ - lam₂ : L2Interval T) : ℝ → ℝ) τ|) volume 0 T :=
      (intervalIntegrable_lam h.nonneg_T (lam₁ - lam₂)).norm.const_mul M_p
    have hi_l : IntervalIntegrable
        (fun τ ↦ M_p * |((lam₁ - lam₂ : L2Interval T) : ℝ → ℝ) τ|) volume (q.1 : ℝ) T :=
      hi_l0.mono_set hsub_q
    have hi_s : IntervalIntegrable
        (fun τ ↦ K * hjbSliceSup (φ₁ - φ₂) (Set.projIcc 0 T h.nonneg_T τ))
        volume (q.1 : ℝ) T := by
      rcases isEmpty_or_nonempty I with hEmpty | hNonempty
      · have : IsEmpty (DiscreteIdx I × Set.Icc θ₀ θ₁) :=
          ⟨fun u ↦ hEmpty.false ((equivDiscreteIdx I).symm u.1)⟩
        have hzero : (fun τ : ℝ ↦ K * hjbSliceSup (φ₁ - φ₂) (Set.projIcc 0 T h.nonneg_T τ)) =
            fun _ ↦ 0 := by
          ext τ; simp [hjbSliceSup]
        rw [hzero]
        exact intervalIntegrable_const
      · have : Nonempty I := hNonempty
        exact ((intervalIntegrable_hjbSliceSup h.nonneg_T h.theta_le (φ₁ - φ₂)).const_mul
          K).mono_set hsub_q
    have hl_le_A :
        (∫ τ in (q.1 : ℝ)..T, M_p * |((lam₁ - lam₂ : L2Interval T) : ℝ → ℝ) τ|) ≤ A := by
      have hsub := intervalIntegral.integral_add_adjacent_intervals
        (hi_l0.mono_set (by
          rw [Set.uIcc_of_le h.nonneg_T]
          exact Set.uIcc_subset_Icc (left_mem_Icc.2 h.nonneg_T) q.1.2)) hi_l
      have hnn : 0 ≤ ∫ τ in (0 : ℝ)..(q.1 : ℝ),
          M_p * |((lam₁ - lam₂ : L2Interval T) : ℝ → ℝ) τ| :=
        intervalIntegral.integral_nonneg_of_forall q.1.2.1 fun τ ↦ by positivity
      have h0T : (∫ τ in (0 : ℝ)..T, M_p * |((lam₁ - lam₂ : L2Interval T) : ℝ → ℝ) τ|) ≤ A := by
        rw [intervalIntegral.integral_const_mul]
        calc M_p * ∫ τ in (0 : ℝ)..T, |((lam₁ - lam₂ : L2Interval T) : ℝ → ℝ) τ|
            ≤ M_p * (Real.sqrt (max T 0) * ‖lam₁ - lam₂‖) :=
              mul_le_mul_of_nonneg_left (integral_abs_lam_le h.nonneg_T (lam₁ - lam₂)) hMp0
          _ = A := by simp only [A]; ring
      linarith
    simp only [ContinuousMap.sub_apply]
    dsimp only [B_diff] at hnorm_q
    rw [intervalIntegral.integral_add hi_l hi_s, intervalIntegral.integral_const_mul K] at hnorm_q
    exact hnorm_q.trans (add_le_add hl_le_A le_rfl)
  exact (backward_exp_sup_bound h.nonneg_T h.theta_le (φ₁ - φ₂) hA_nn hK_nn hgronwall).trans_eq
    (by simp only [C_lip, A]; ring)

/-- Pointwise `L²([0, T])`-Lipschitz bound
`‖hjbValueFn h lam₁ - hjbValueFn h lam₂‖ ≤ C_lip * ‖lam₁ - lam₂‖`. -/
theorem norm_hjbValueFn_sub_le {I : Type*} [Fintype I] [DecidableEq I]
    {T θ₀ θ₁ K_b μ_l C_l : ℝ}
    {b : ℝ → I → ℝ → ℝ} {c p : ℝ → I → ℝ → ℝ} {g : I → ℝ → ℝ}
    {l : ℝ → ℝ} {αHat : ControlMap I T}
    (h : IsHJBData T θ₀ θ₁ K_b μ_l C_l b c p g l αHat)
    (lam₁ lam₂ : L2Interval T) :
    ∃ C_lip : ℝ, 0 ≤ C_lip ∧ ‖hjbValueFn h lam₁ - hjbValueFn h lam₂‖ ≤ C_lip * ‖lam₁ - lam₂‖ := by
  obtain ⟨C_lip, hC, hlip⟩ := exists_lipschitz_hjbValueFn h
    ((norm_nonneg lam₁).trans (le_max_left _ _))
  exact ⟨C_lip, hC, hlip (le_max_left _ _) (le_max_right _ _)⟩

end WellPosedness

end Papers.arxiv_2511_01500.MeanFieldPDMP
