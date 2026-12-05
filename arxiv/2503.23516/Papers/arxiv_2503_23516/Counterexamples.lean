module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natasha S. Sharma, Giordano Tierra,
   "Unconditionally Energy Stable Second-Order Numerical Scheme for a Microemulsion Model",
   arXiv:2503.23516v1, https://arxiv.org/abs/2503.23516v1, DOI: https://doi.org/10.1137/24m168060x.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23516.PolyInterval

/-!
# Counterexamples to Unrepaired Stability Claims in Section 3.2

Explicit Sobolev and polynomial counterexamples refuting the unrepaired statements of Lemma 3.2
and Corollary 3.3 in `ME_GTCNSS.tex`, together with shared
`unitBox1D` evaluation and steady-state helpers. The `σ`-sum counterexample (and FEM
finite-dimensionality check) for Lemma 3.5 live in
`Papers.«arxiv-2503.23516».CounterexamplesExistence`, and hypothesis-necessity checks for
the iterative algorithm (Lemma 3.6 and Remark 3) live in
`Papers.«arxiv-2503.23516».CounterexamplesIterative`.

## Main declarations

All public declarations below live in `namespace Papers.«arxiv-2503.23516»`:
- **Unit-box and steady-state helpers**: `unitBox1D_pos_vol`, `unitBox1D_measure_ne_zero`,
  `unitBox1D_value_const_ae`, `steady_const_step_abstract`.
- **Formalization note 1 (Lemma 3.2 without step-`n` compatibility)**:
  `not_fullyDiscrete_energy_law_without_compat`.
- **Formalization note 2 (Corollary 3.3 missing hypotheses)**:
  `not_fullyDiscrete_l2_bound_without_zeroMean`,
  `not_fullyDiscrete_l2_bound_without_phi_le_sigma`,
  `not_fullyDiscrete_l2_bound_with_neg_g0`.

## Source correspondence

`ME_GTCNSS.tex` (`arXiv:2503.23516v1`):
- **Section 3.2, Lemma 3.2 (`\label{lem:stabilityandconservation}`, lines 478--550)**:
  `not_fullyDiscrete_energy_law_without_compat`.
- **Section 3.2, Corollary 3.3 (`\label{eq:uni-bd}`, lines 557--590)**:
  `not_fullyDiscrete_l2_bound_without_zeroMean`,
  `not_fullyDiscrete_l2_bound_without_phi_le_sigma`,
  `not_fullyDiscrete_l2_bound_with_neg_g0`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Sobolev.PoincareQuotient TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2503_23516

local instance instIsFiniteMeasureUnitIntervalCounterexamples :
    IsFiniteMeasure (volume.restrict (unitIntervalOpens : Set ℝ)) :=
  unitIntervalOpens_coe.symm ▸ Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### Unit box `unitBox1D` and steady-state helpers -/

section UnitBox1DHelpers

/-- Positivity of the real Lebesgue volume of `unitBox1D`. -/
theorem unitBox1D_pos_vol :
    0 < volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
  have hbd : Bornology.IsBounded (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [unitBox1D_def]; exact isBounded_polyhedronBox _ _
  have hfin : volume (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) < ∞ :=
    (measure_mono subset_closure).trans_lt hbd.isCompact_closure.measure_lt_top
  have hne : (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := by
    rw [unitBox1D_def]; exact nonempty_polyhedronBox fun _ ↦ zero_lt_one
  exact ENNReal.toReal_pos (unitBox1D.isOpen.measure_pos volume hne).ne' hfin.ne

/-- Non-vanishing of the Lebesgue measure of `unitBox1D`. -/
theorem unitBox1D_measure_ne_zero :
    volume (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) ≠ 0 := fun h0 ↦ by
  have hp := unitBox1D_pos_vol
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hp; exact lt_irrefl 0 hp

/-- Almost-everywhere constant-value identity for `W1p.const c` on `unitBox1D`. -/
theorem unitBox1D_value_const_ae (c : ℝ) :
    ∀ᵐ x ∂volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) c) x = c := by
  rw [W1p.value_const]
  filter_upwards [Lp.coeFn_const 2
    (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) c] with x hx
  rw [hx, Function.const_apply]

private lemma unitBox1D_gradient_const_ae (c : ℝ) :
    ∀ᵐ x ∂volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))),
      W1p.gradient (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) c) x = 0 := by
  rw [W1p.gradient_const]
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2
    (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))))] with x hx
  rw [hx, Pi.zero_apply]

private lemma unitBox1D_norm_sq_const_one :
    ‖W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1)‖ ^ 2 =
      volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [← l2Inner_self_eq_norm_sq, l2Inner_const_left, one_mul,
    integral_congr_ae (unitBox1D_value_const_ae 1), setIntegral_const, smul_eq_mul, mul_one]

private lemma freeEnergyW1p_unitBox1D_zero_zero :
    freeEnergyW1p 1 1 1 1 1 volume unitBox1D (0 : W1p volume unitBox1D 2) 0 =
      volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [freeEnergyW1p_def, ← const_zero]
  have hae : (fun x ↦ energyDensity 1 1 1 1 1
      (W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 0) x)
      (W1p.gradient (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 0) x)
      (W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 0) x)) =ᵐ[
      volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))] fun _ ↦ (1 : ℝ) := by
    filter_upwards [unitBox1D_value_const_ae 0, unitBox1D_gradient_const_ae 0] with x hv hg
    rw [hv, hg, energyDensity_zero, mul_one]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]

private lemma freeEnergyW1p_unitBox1D_zero_const_one :
    freeEnergyW1p 1 1 1 1 1 volume unitBox1D (0 : W1p volume unitBox1D 2) (W1p.const 1) =
      (3 / 2 : ℝ) * volume.real (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [freeEnergyW1p_def, ← const_zero]
  have hae : (fun x ↦ energyDensity 1 1 1 1 1
      (W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 0) x)
      (W1p.gradient (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 0) x)
      (W1p.value (W1p.const (mu := volume) (Omega := unitBox1D) (p := 2) 1) x)) =ᵐ[
      volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))] fun _ ↦ (3 / 2 : ℝ) := by
    filter_upwards [unitBox1D_value_const_ae 0, unitBox1D_gradient_const_ae 0,
      unitBox1D_value_const_ae 1] with x hv hg hs
    rw [hv, hg, hs, energyDensity_def, f0_zero]; norm_num
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_comm]

/-- Steady constant-state step solver for `SolvesFullyDiscreteStep` with unit parameters:
if `f0Deriv 1 c = 0`, then `(W1p.const c, 0, W1p.const d)` steps to `(W1p.const c, 0, 0)`. -/
theorem steady_const_step_abstract
    {F : Type*} [MeasurableSpace F] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure]
    {Omega : Opens F} [IsFiniteMeasure (mu.restrict (Omega : Set F))]
    (Phi_h M_h Sigma_h : Submodule ℝ (W1p mu Omega 2))
    {c : ℝ} (hc_f0 : f0Deriv 1 c = 0)
    (φc : Phi_h) (hφc : (φc : W1p mu Omega 2) = W1p.const c)
    (σ_n σ_next : Sigma_h) {d : ℝ} (hσn : (σ_n : W1p mu Omega 2) = W1p.const d)
    (hσnext : (σ_next : W1p mu Omega 2) = 0) :
    SolvesFullyDiscreteStep 1 1 1 1 1 1 1 Phi_h M_h Sigma_h φc 0 σ_n φc 0 σ_next := by
  rw [solvesFullyDiscreteStep_def]
  have h0M : ((0 : M_h) : W1p mu Omega 2) = 0 := rfl
  have hc_val : ∀ᵐ x ∂mu.restrict (Omega : Set F), W1p.value (φc : W1p mu Omega 2) x = c := by
    rw [hφc, W1p.value_const]
    filter_upwards [Lp.coeFn_const 2 (mu.restrict (Omega : Set F)) c] with x hx
    rw [hx, Function.const_apply]
  have hc_grad : ∀ᵐ x ∂mu.restrict (Omega : Set F),
      W1p.gradient (φc : W1p mu Omega 2) x = 0 := by
    rw [hφc, W1p.gradient_const]
    filter_upwards [Lp.coeFn_zero F 2 (mu.restrict (Omega : Set F))] with x hx
    rw [hx, Pi.zero_apply]
  refine ⟨fun μbar ↦ ?_, fun φbar ↦ ?_, fun σbar ↦ ?_⟩
  · rw [sub_self, h0M, halfAvg_self, l2Inner_zero_left, l2GradInner_zero_left]; norm_num
  · have hi1 : ∫ x in (Omega : Set F),
        f0Secant 1 (W1p.value (φc : W1p mu Omega 2) x) (W1p.value (φc : W1p mu Omega 2) x) *
          W1p.value (φbar : W1p mu Omega 2) x ∂mu = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hc_val] with x hx; rw [hx, f0Secant_self, hc_f0, zero_mul]; rfl
    have hi2 : ∫ x in (Omega : Set F),
        gCoeffDeriv 1 (W1p.value (halfAvg (φc : W1p mu Omega 2) φc) x) *
          ((‖W1p.gradient (φc : W1p mu Omega 2) x‖ ^ 2 +
            ‖W1p.gradient (φc : W1p mu Omega 2) x‖ ^ 2) / 2) *
          W1p.value (φbar : W1p mu Omega 2) x ∂mu = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hc_grad] with x hx
      rw [hx, norm_zero, zero_pow two_ne_zero, add_zero, zero_div, mul_zero, zero_mul]; rfl
    have hi3 : ∫ x in (Omega : Set F),
        ((gCoeff 1 1 (W1p.value (φc : W1p mu Omega 2) x) +
          gCoeff 1 1 (W1p.value (φc : W1p mu Omega 2) x)) / 2) *
          ⟪W1p.gradient (halfAvg (φc : W1p mu Omega 2) φc) x,
            W1p.gradient (φbar : W1p mu Omega 2) x⟫_ℝ ∂mu = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hc_grad] with x hx; rw [halfAvg_self, hx, inner_zero_left, mul_zero]; rfl
    rw [hi1, hi2, hi3, hσnext, hσn, halfAvg_def, zero_add, l2GradInner_smul_left,
      l2GradInner_const_left, h0M, halfAvg_self, l2Inner_zero_left]; norm_num
  · rw [hσnext, hφc, l2Inner_zero_left, l2GradInner_const_left]

end UnitBox1DHelpers

/-! ### Formalization note 1: Counterexample to Lemma 3.2 without step-`n` compatibility -/

section Erratum1

/-- **Counterexample to the discrete energy law without step-`n` compatibility**:
on `unitBox1D = (0, 1)` with `Phi_h = M_h = Sigma_h = constSubmodule volume unitBox1D 2`
(containing `W1p.const 1`) and all model and step parameters equal to `1 > 0`, the initial state
`(0, 0, W1p.const 1)` and next state `(0, 0, 0)` satisfy `SolvesFullyDiscreteStep`, yet the
discrete energy-law expression is strictly negative and hence nonzero. -/
theorem not_fullyDiscrete_energy_law_without_compat :
    let S : Submodule ℝ (W1p volume unitBox1D 2) := constSubmodule volume unitBox1D 2
    let σ_n : S := ⟨W1p.const 1, const_mem_constSubmodule 1⟩
    (W1p.const 1 : W1p volume unitBox1D 2) ∈ S ∧
      SolvesFullyDiscreteStep 1 1 1 1 1 1 1 S S S 0 0 σ_n 0 0 0 ∧
      (1 / 1 : ℝ) * (freeEnergyW1p 1 1 1 1 1 volume unitBox1D (0 : S) (0 : S) -
          freeEnergyW1p 1 1 1 1 1 volume unitBox1D (0 : S) (σ_n : W1p volume unitBox1D 2)) +
        1 * ‖W1p.gradient (halfAvg ((0 : S) : W1p volume unitBox1D 2) (0 : S))‖ ^ 2 < 0 ∧
      (1 / 1 : ℝ) * (freeEnergyW1p 1 1 1 1 1 volume unitBox1D (0 : S) (0 : S) -
          freeEnergyW1p 1 1 1 1 1 volume unitBox1D (0 : S) (σ_n : W1p volume unitBox1D 2)) +
        1 * ‖W1p.gradient (halfAvg ((0 : S) : W1p volume unitBox1D 2) (0 : S))‖ ^ 2 ≠ 0 := by
  intro S σ_n
  have hstep : SolvesFullyDiscreteStep 1 1 1 1 1 1 1 S S S 0 0 σ_n 0 0 0 :=
    steady_const_step_abstract S S S (f0Deriv_zero 1) 0 const_zero.symm σ_n 0 rfl rfl
  have hlt :
      (1 / 1 : ℝ) * (freeEnergyW1p 1 1 1 1 1 volume unitBox1D (0 : S) (0 : S) -
          freeEnergyW1p 1 1 1 1 1 volume unitBox1D (0 : S) (σ_n : W1p volume unitBox1D 2)) +
        1 * ‖W1p.gradient (halfAvg ((0 : S) : W1p volume unitBox1D 2) (0 : S))‖ ^ 2 < 0 := by
    have h0S : ((0 : S) : W1p volume unitBox1D 2) = 0 := rfl
    have hσcoe : (σ_n : W1p volume unitBox1D 2) = W1p.const 1 := rfl
    rw [h0S, hσcoe, halfAvg_self, ← W1p.gradientL_apply, map_zero, norm_zero,
      zero_pow two_ne_zero, mul_zero, add_zero, freeEnergyW1p_unitBox1D_zero_zero,
      freeEnergyW1p_unitBox1D_zero_const_one]
    linarith [unitBox1D_pos_vol]
  exact ⟨const_mem_constSubmodule 1, hstep, hlt, hlt.ne⟩

end Erratum1

/-! ### Formalization note 2: Counterexamples to Corollary 3.3 for all three missing hypotheses -/

section Erratum2

/-- **Counterexample 1 to the uniform `L²` bound without zero initial mean**:
on `unitBox1D = (0, 1)` with `Phi_h = M_h = Sigma_h = constSubmodule volume unitBox1D 2` and
all parameters equal to `1 > 0`, the constant steady sequence `(W1p.const 1, 0, 0)` satisfies
`SolvesFullyDiscreteSeq`, step-0 compatibility, `Phi_h ≤ Sigma_h`, `Phi_h ⊆ L^∞`, and zero free
energy `E_h(φ 0, σ 0) = 0 ≤ 0`, yet `0 < ‖W1p.value (φ (n + 1))‖²` for every `C_P ≥ 0` and `n`. -/
theorem not_fullyDiscrete_l2_bound_without_zeroMean :
    let S : Submodule ℝ (W1p volume unitBox1D 2) := constSubmodule volume unitBox1D 2
    let φ : ℕ → S := fun _ ↦ ⟨W1p.const 1, const_mem_constSubmodule 1⟩
    (W1p.const 1 : W1p volume unitBox1D 2) ∈ S ∧
      S ≤ S ∧
      (∀ u ∈ S, MemLp (W1p.value u) ∞
        (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1))))) ∧
      SolvesFullyDiscreteSeq 1 1 1 1 1 1 1 S S S φ 0 0 ∧
      (∀ σbar : S, l2Inner ((0 : ℕ → S) 0 : W1p volume unitBox1D 2) σbar =
        l2GradInner (φ 0 : W1p volume unitBox1D 2) σbar) ∧
      freeEnergyW1p 1 1 1 1 1 volume unitBox1D (φ 0) (0 : S) ≤ (0 : ℝ) ∧
      ∀ C_P : ℝ, 0 ≤ C_P → ∀ n : ℕ,
        2 * C_P ^ 4 * (1 : ℝ)⁻¹ * (0 : ℝ) <
          ‖W1p.value (φ (n + 1) : W1p volume unitBox1D 2)‖ ^ 2 := by
  intro S φ
  have hseq : SolvesFullyDiscreteSeq 1 1 1 1 1 1 1 S S S φ 0 0 := fun _ ↦
    steady_const_step_abstract S S S (f0Deriv_one 1) (φ 0) rfl 0 0 const_zero.symm rfl
  have hcompat0 : ∀ σbar : S,
      l2Inner ((0 : ℕ → S) 0 : W1p volume unitBox1D 2) σbar =
        l2GradInner (φ 0 : W1p volume unitBox1D 2) σbar := fun σbar ↦ by
    have h0S : ((0 : ℕ → S) 0 : W1p volume unitBox1D 2) = 0 := rfl
    have hφcoe : (φ 0 : W1p volume unitBox1D 2) = W1p.const 1 := rfl
    rw [h0S, hφcoe, l2Inner_zero_left, l2GradInner_const_left]
  have hE0 : freeEnergyW1p 1 1 1 1 1 volume unitBox1D (φ 0) (0 : S) = 0 := by
    have hφcoe : (φ 0 : W1p volume unitBox1D 2) = W1p.const 1 := rfl
    have h0S : ((0 : S) : W1p volume unitBox1D 2) = 0 := rfl
    rw [freeEnergyW1p_def, hφcoe, h0S, ← const_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [unitBox1D_value_const_ae 1, unitBox1D_gradient_const_ae 1,
      unitBox1D_value_const_ae 0] with x h1 hg h0
    rw [h1, hg, h0, energyDensity_def]; simp [f0_one]
  refine ⟨const_mem_constSubmodule 1, le_rfl, fun u hu ↦ ?_, hseq, hcompat0, hE0.le,
    fun C_P _ n ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff u).mp hu
    rw [W1p.value_const]
    exact (memLp_top_const c).ae_eq
      (Lp.coeFn_const 2 (volume.restrict (unitBox1D : Set (EuclideanSpace ℝ (Fin 1)))) c).symm
  · have hφcoe : (φ (n + 1) : W1p volume unitBox1D 2) = W1p.const 1 := rfl
    rw [hφcoe, unitBox1D_norm_sq_const_one]
    simpa only [mul_zero] using unitBox1D_pos_vol

private lemma unitInterval_affine_steady (h0 β g2 g0 lam c s : ℝ)
    (hbal : β * (6 * c ^ 6 / 448 + 4 * (h0 - 2) * c ^ 4 / 80 +
        2 * (1 - 2 * h0) * c ^ 2 / 12) + g2 * c ^ 4 / 6 + g0 * c ^ 2 + lam * s * c ^ 2 = 0) :
    let p : Polynomial ℝ := c • (Polynomial.X - Polynomial.C (1 / 2 : ℝ))
    let φ : W1p volume unitIntervalOpens 2 := w1pOfPoly p
    meanL φ = 0 ∧
      ‖W1p.value φ‖ ^ 2 = c ^ 2 / 12 ∧
      l2GradInner φ φ = c ^ 2 ∧
      (∀ a b : ℝ,
        β * ∫ x in (unitIntervalOpens : Set ℝ),
            f0Secant h0 (W1p.value φ x) (W1p.value φ x) *
              W1p.value (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) x ∂volume +
          (1 / 2 : ℝ) * ∫ x in (unitIntervalOpens : Set ℝ),
            gCoeffDeriv g2 (W1p.value φ x) *
              ((‖W1p.gradient φ x‖ ^ 2 + ‖W1p.gradient φ x‖ ^ 2) / 2) *
              W1p.value (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) x ∂volume +
          ∫ x in (unitIntervalOpens : Set ℝ),
            ((gCoeff g2 g0 (W1p.value φ x) + gCoeff g2 g0 (W1p.value φ x)) / 2) *
              ⟪W1p.gradient φ x,
                W1p.gradient (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) x⟫_ℝ
                ∂volume +
          lam * l2GradInner (s • φ)
            (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) =
        l2Inner (0 : W1p volume unitIntervalOpens 2)
          (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ)) ∧
      freeEnergyW1p h0 β g2 g0 lam volume unitIntervalOpens φ (s • φ) =
        β * (c ^ 6 / 448 + (h0 - 2) * c ^ 4 / 80 + (1 - 2 * h0) * c ^ 2 / 12 + h0) +
          (1 / 2 : ℝ) * (g2 * c ^ 4 / 12 + g0 * c ^ 2) +
          (lam / 2) * (s ^ 2 * c ^ 2 / 12) := by
  dsimp only
  let p : Polynomial ℝ := c • (Polynomial.X - Polynomial.C (1 / 2 : ℝ))
  let φ : W1p volume unitIntervalOpens 2 := w1pOfPoly p
  have hpd : p.derivative = Polynomial.C c := by simp [p, Polynomial.smul_eq_C_mul]
  have hval : W1p.value φ =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)]
      fun x ↦ c * (x - 1 / 2) := by
    filter_upwards [value_w1pOfPoly_ae p] with x hx; rw [hx]; simp [p]
  have hgrad : W1p.gradient φ =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)] fun _ ↦ c := by
    filter_upwards [gradient_w1pOfPoly_ae p] with x hx; rw [hx, hpd, Polynomial.eval_C]
  have hmean : meanL φ = 0 := by
    rw [meanL_w1pOfPoly]
    have heq : ∫ x in (0 : ℝ)..1, p.eval x =
        ∫ x in (0 : ℝ)..1, (0 * (x - 1 / 2) ^ 6 + 0 * (x - 1 / 2) ^ 5 + 0 * (x - 1 / 2) ^ 4 +
          0 * (x - 1 / 2) ^ 3 + 0 * (x - 1 / 2) ^ 2 + c * (x - 1 / 2) + 0) :=
      intervalIntegral.integral_congr fun x _ ↦ by simp [p]
    rw [heq, intervalIntegral_poly_sub_half]; norm_num
  have hnorm : ‖W1p.value φ‖ ^ 2 = c ^ 2 / 12 := by
    rw [← l2Inner_self_eq_norm_sq, l2Inner_w1pOfPoly]
    have heq : ∫ x in (0 : ℝ)..1, (p * p).eval x =
        ∫ x in (0 : ℝ)..1, (0 * (x - 1 / 2) ^ 6 + 0 * (x - 1 / 2) ^ 5 + 0 * (x - 1 / 2) ^ 4 +
          0 * (x - 1 / 2) ^ 3 + c ^ 2 * (x - 1 / 2) ^ 2 + 0 * (x - 1 / 2) + 0) :=
      intervalIntegral.integral_congr fun x _ ↦ by simp [p]; ring
    rw [heq, intervalIntegral_poly_sub_half]; ring
  have hgrad_sq : l2GradInner φ φ = c ^ 2 := by
    rw [l2GradInner_w1pOfPoly]
    have heq : ∫ x in (0 : ℝ)..1, (p.derivative * p.derivative).eval x =
        ∫ _ in (0 : ℝ)..1, c ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ by simp [hpd]; ring
    rw [heq, intervalIntegral.integral_const]; norm_num
  have heq2 : ∀ a b : ℝ,
      β * ∫ x in (unitIntervalOpens : Set ℝ),
          f0Secant h0 (W1p.value φ x) (W1p.value φ x) *
            W1p.value (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) x ∂volume +
        (1 / 2 : ℝ) * ∫ x in (unitIntervalOpens : Set ℝ),
          gCoeffDeriv g2 (W1p.value φ x) *
            ((‖W1p.gradient φ x‖ ^ 2 + ‖W1p.gradient φ x‖ ^ 2) / 2) *
            W1p.value (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) x ∂volume +
        ∫ x in (unitIntervalOpens : Set ℝ),
          ((gCoeff g2 g0 (W1p.value φ x) + gCoeff g2 g0 (W1p.value φ x)) / 2) *
            ⟪W1p.gradient φ x,
              W1p.gradient (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) x⟫_ℝ
              ∂volume +
        lam * l2GradInner (s • φ)
          (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) =
      l2Inner (0 : W1p volume unitIntervalOpens 2)
        (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) := by
    intro a b
    have hvc1 : W1p.value (W1p.const (mu := volume) (Omega := unitIntervalOpens) (p := 2) 1) =ᵐ[
        volume.restrict (unitIntervalOpens : Set ℝ)] fun _ ↦ (1 : ℝ) := by
      rw [W1p.value_const]
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (unitIntervalOpens : Set ℝ)) (1 : ℝ)]
        with x hx; rw [hx, Function.const_apply]
    have hvab :
        W1p.value (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) =ᵐ[
          volume.restrict (unitIntervalOpens : Set ℝ)] fun x ↦ a + b * c * (x - 1 / 2) := by
      filter_upwards [W1p.value_add_ae
          (a • (W1p.const 1 : W1p volume unitIntervalOpens 2)) (b • φ),
        W1p.value_smul_ae a
          (W1p.const (mu := volume) (Omega := unitIntervalOpens) (p := 2) 1),
        W1p.value_smul_ae b φ, hvc1, hval] with x ha hsa hsb hc1 hv
      rw [ha, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hc1, hv]
      ring
    have hgab :
        W1p.gradient (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) =ᵐ[
          volume.restrict (unitIntervalOpens : Set ℝ)] fun _ ↦ b * c := by
      rw [W1p.gradient_add, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply,
        W1p.gradient_const, smul_zero, zero_add, ← W1p.gradientL_apply, map_smul,
        W1p.gradientL_apply]
      filter_upwards [Lp.coeFn_smul b (W1p.gradient φ), hgrad] with x hs hg
      rw [hs, Pi.smul_apply, smul_eq_mul, hg]
    have hi1 : ∫ x in (unitIntervalOpens : Set ℝ),
        f0Secant h0 (W1p.value φ x) (W1p.value φ x) *
          W1p.value (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) x ∂volume =
        b * (6 * c ^ 6 / 448 + 4 * (h0 - 2) * c ^ 4 / 80 + 2 * (1 - 2 * h0) * c ^ 2 / 12) := by
      rw [unitInterval_integral_poly6 (b * 6 * c ^ 6) (a * 6 * c ^ 5)
        (b * 4 * (h0 - 2) * c ^ 4) (a * 4 * (h0 - 2) * c ^ 3)
        (b * 2 * (1 - 2 * h0) * c ^ 2) (a * 2 * (1 - 2 * h0) * c) 0
        (by filter_upwards [hval, hvab] with x hv1 hv2
            rw [hv1, hv2, f0Secant_self, f0Deriv_expanded]; ring)]; ring
    have hi2 : ∫ x in (unitIntervalOpens : Set ℝ),
        gCoeffDeriv g2 (W1p.value φ x) *
          ((‖W1p.gradient φ x‖ ^ 2 + ‖W1p.gradient φ x‖ ^ 2) / 2) *
          W1p.value (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) x ∂volume =
        b * (g2 * c ^ 4 / 6) := by
      rw [unitInterval_integral_poly6 0 0 0 0 (b * 2 * g2 * c ^ 4) (a * 2 * g2 * c ^ 3) 0
        (by filter_upwards [hval, hgrad, hvab] with x hv hg hvb
            rw [hv, hg, hvb, gCoeffDeriv_def]
            simp only [Real.norm_eq_abs, sq_abs]
            ring)]
      ring
    have hi3 : ∫ x in (unitIntervalOpens : Set ℝ),
        ((gCoeff g2 g0 (W1p.value φ x) + gCoeff g2 g0 (W1p.value φ x)) / 2) *
          ⟪W1p.gradient φ x,
            W1p.gradient (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) x⟫_ℝ
            ∂volume =
        b * (g2 * c ^ 4 / 12 + g0 * c ^ 2) := by
      rw [unitInterval_integral_poly6 0 0 0 0 (b * g2 * c ^ 4) 0 (b * g0 * c ^ 2)
        (by filter_upwards [hval, hgrad, hgab] with x hv hg hgb
            rw [hv, hg, hgb, gCoeff_def]
            simp only [RCLike.inner_apply, conj_trivial]
            ring)]
      ring
    have hi4 :
        l2GradInner (s • φ) (a • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ) =
          b * (s * c ^ 2) := by
      rw [l2GradInner_smul_left, l2GradInner_add_right, l2GradInner_smul_right,
        l2GradInner_smul_right, l2GradInner_const_right, hgrad_sq]; ring
    rw [hi1, hi2, hi3, hi4, l2Inner_zero_left]
    have hzero : b * (β * (6 * c ^ 6 / 448 + 4 * (h0 - 2) * c ^ 4 / 80 +
        2 * (1 - 2 * h0) * c ^ 2 / 12) + g2 * c ^ 4 / 6 + g0 * c ^ 2 +
        lam * s * c ^ 2) = 0 := by
      rw [hbal, mul_zero]
    linarith
  have hE : freeEnergyW1p h0 β g2 g0 lam volume unitIntervalOpens φ (s • φ) =
      β * (c ^ 6 / 448 + (h0 - 2) * c ^ 4 / 80 + (1 - 2 * h0) * c ^ 2 / 12 + h0) +
        (1 / 2 : ℝ) * (g2 * c ^ 4 / 12 + g0 * c ^ 2) + (lam / 2) * (s ^ 2 * c ^ 2 / 12) := by
    rw [freeEnergyW1p_def]
    have hvals : W1p.value (s • φ) =ᵐ[volume.restrict (unitIntervalOpens : Set ℝ)]
        fun x ↦ s * c * (x - 1 / 2) := by
      filter_upwards [W1p.value_smul_ae s φ, hval] with x hs hv
      rw [hs, Pi.smul_apply, smul_eq_mul, hv]; ring
    rw [unitInterval_integral_poly6 (β * c ^ 6) 0 (β * (h0 - 2) * c ^ 4) 0
      (β * (1 - 2 * h0) * c ^ 2 + (1 / 2 : ℝ) * g2 * c ^ 4 + (lam / 2) * s ^ 2 * c ^ 2) 0
      (β * h0 + (1 / 2 : ℝ) * g0 * c ^ 2)
      (by filter_upwards [hval, hgrad, hvals] with x hv hg hvs
          rw [hv, hg, hvs, energyDensity_def, f0_expanded, gCoeff_def]
          simp only [Real.norm_eq_abs, sq_abs]; ring)]
    ring
  exact ⟨hmean, hnorm, hgrad_sq, heq2, hE⟩

/-- **Counterexample 2 to the uniform `L²` bound without `Phi_h ≤ Sigma_h`**:
on `(0, 1) ⊆ ℝ` with `φ_0(x) = x - 1/2` (zero mean), `Phi_h = span{φ_0}`,
`M_h = span{W1p.const 1, φ_0}` (containing `W1p.const 1` and `Phi_h`), and `Sigma_h = ⊥`, the
constant trajectory `(φ_0, 0, 0)` solves `SolvesFullyDiscreteSeq` for every `lam > 0` with step-0
compatibility and constant initial energy `E0` independent of `lam`. Consequently, for every
`C_P ≥ 0`, choosing `lam > 0` large enough forces
`2 * C_P⁴ * lam⁻¹ * E0 < 1 / 12 = ‖W1p.value φ_0‖²`. -/
theorem not_fullyDiscrete_l2_bound_without_phi_le_sigma :
    ∃ (Phi_h M_h Sigma_h : Submodule ℝ (W1p volume unitIntervalOpens 2))
      (φ : ℕ → Phi_h) (μ : ℕ → M_h) (σ : ℕ → Sigma_h) (E0 : ℝ),
      (W1p.const 1 : W1p volume unitIntervalOpens 2) ∈ M_h ∧
      Phi_h ≤ M_h ∧
      (∀ u ∈ Phi_h, MemLp (W1p.value u) ∞ (volume.restrict (unitIntervalOpens : Set ℝ))) ∧
      (∀ σbar : Sigma_h,
        l2Inner (σ 0 : W1p volume unitIntervalOpens 2) σbar =
          l2GradInner (φ 0 : W1p volume unitIntervalOpens 2) σbar) ∧
      meanL (φ 0 : W1p volume unitIntervalOpens 2) = 0 ∧
      (∀ lam : ℝ, 0 < lam →
        SolvesFullyDiscreteSeq 2 1 1 (215 / 672 : ℝ) lam 1 1 Phi_h M_h Sigma_h φ μ σ ∧
        freeEnergyW1p 2 1 1 (215 / 672 : ℝ) lam volume unitIntervalOpens (φ 0) (σ 0) ≤ E0) ∧
      ∀ C_P : ℝ, 0 ≤ C_P → ∃ lam : ℝ, 0 < lam ∧ ∀ n : ℕ,
        2 * C_P ^ 4 * lam⁻¹ * E0 <
          ‖W1p.value (φ (n + 1) : W1p volume unitIntervalOpens 2)‖ ^ 2 := by
  let φ0 : W1p volume unitIntervalOpens 2 :=
    w1pOfPoly ((1 : ℝ) • (Polynomial.X - Polynomial.C (1 / 2 : ℝ)))
  let Phi_h : Submodule ℝ (W1p volume unitIntervalOpens 2) := Submodule.span ℝ {φ0}
  let M_h : Submodule ℝ (W1p volume unitIntervalOpens 2) :=
    Submodule.span ℝ {W1p.const 1, φ0}
  let Sigma_h : Submodule ℝ (W1p volume unitIntervalOpens 2) := ⊥
  let φ : ℕ → Phi_h := fun _ ↦ ⟨φ0, Submodule.subset_span rfl⟩
  let E0 : ℝ := freeEnergyW1p 2 1 1 (215 / 672 : ℝ) 1 volume unitIntervalOpens φ0 0
  have h0_aff (lam : ℝ) :=
    unitInterval_affine_steady 2 1 1 (215 / 672 : ℝ) lam 1 0 (by norm_num)
  obtain ⟨hmean, hnorm, -, -, _⟩ := h0_aff 1
  refine ⟨Phi_h, M_h, Sigma_h, φ, 0, 0, E0, Submodule.subset_span (Set.mem_insert _ _), ?_,
    ?_, ?_, hmean, ?_, ?_⟩
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact polySubmodule_memLp_top _ (polySubmodule.smul_mem c (w1pOfPoly_mem_polySubmodule _))
  · intro σbar; obtain rfl : σbar = 0 := Subsingleton.elim σbar 0
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, l2Inner_zero_left, l2GradInner_zero_right]
  · intro lam _
    obtain ⟨-, -, -, heq2, hE⟩ := h0_aff lam
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [solvesFullyDiscreteStep_def]
      have hφcoe (m : ℕ) : (φ m : W1p volume unitIntervalOpens 2) = φ0 := rfl
      refine ⟨fun μbar ↦ ?_, fun φbar ↦ ?_, fun σbar ↦ ?_⟩
      · simp only [hφcoe, sub_self, Pi.zero_apply, ZeroMemClass.coe_zero, halfAvg_self,
          l2Inner_zero_left, l2GradInner_zero_left, mul_zero, add_zero]
      · obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp φbar.2
        have hbar : (φbar : W1p volume unitIntervalOpens 2) =
            (0 : ℝ) • (W1p.const 1 : W1p volume unitIntervalOpens 2) + b • φ0 := by
          rw [zero_smul, zero_add, hb]
        simp only [hφcoe, Pi.zero_apply, ZeroMemClass.coe_zero, halfAvg_self,
          l2GradInner_zero_left, mul_zero, add_zero]
        rw [hbar]; have h2 := heq2 0 b; dsimp only [φ0] at *
        simpa only [zero_smul, zero_add, l2GradInner_zero_left, mul_zero, add_zero] using h2
      · obtain rfl : σbar = 0 := Subsingleton.elim σbar 0
        simp only [ZeroMemClass.coe_zero, l2Inner_zero_right, l2GradInner_zero_right]
    · have h0S : ((0 : ℕ → Sigma_h) 0 : W1p volume unitIntervalOpens 2) = 0 := rfl
      have hφ0coe : (φ 0 : W1p volume unitIntervalOpens 2) = φ0 := rfl
      have hE1 := (h0_aff 1).2.2.2.2
      rw [zero_smul] at hE hE1
      rw [hφ0coe, h0S, hE,
        show E0 = freeEnergyW1p 2 1 1 (215 / 672) 1 volume unitIntervalOpens φ0 0 from rfl,
        hE1]
      norm_num
  · intro C_P _
    have hE0_nonneg : 0 ≤ E0 := freeEnergyW1p_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) volume unitIntervalOpens φ0 0
    let A : ℝ := 2 * C_P ^ 4 * E0
    let lam : ℝ := 24 * A + 1
    have hlam : 0 < lam := by positivity
    refine ⟨lam, hlam, fun n ↦ ?_⟩
    have hφcoe : (φ (n + 1) : W1p volume unitIntervalOpens 2) = φ0 := rfl
    rw [hφcoe, hnorm]
    have hlt : A * lam⁻¹ < (1 / 12 : ℝ) := by
      rw [inv_eq_one_div, mul_one_div, div_lt_iff₀ hlam]; dsimp only [lam]; linarith
    calc 2 * C_P ^ 4 * lam⁻¹ * E0 = A * lam⁻¹ := by dsimp only [A]; ring
      _ < 1 ^ 2 / 12 := by simpa using hlt

/-- **Counterexample 3 to the uniform `L²` bound when `g_0 < 0`**:
on `(0, 1) ⊆ ℝ` with `S = span{W1p.const 1, φ_1}` where `φ_1(x) = 4 * (x - 1/2)` (zero mean),
`h0 = 1/100 > 0`, `β = 10 > 0`, `g2 = 1 > 0`, `lam = 1 > 0`, `M = 1 > 0`, `dt = 1 > 0`, and
`g0 = -12133 / 350 < 0`, the steady sequence `(φ_1, 0, 12 • φ_1)` satisfies
`SolvesFullyDiscreteSeq`, step-0 compatibility, `W1p.const 1 ∈ S`, `S ≤ S`, `S ⊆ L^∞`, and
strictly negative initial free energy `E_h(φ_1, 12 • φ_1) < 0 ≤ 0`, yet
`2 * C_P⁴ * 1⁻¹ * 0 = 0 < 4 / 3 = ‖W1p.value φ_1‖²` for every `C_P ≥ 0` and every `n : ℕ`. -/
theorem not_fullyDiscrete_l2_bound_with_neg_g0 :
    ∃ (g0 : ℝ) (S : Submodule ℝ (W1p volume unitIntervalOpens 2))
      (φ μ σ : ℕ → S),
      g0 < 0 ∧
      (W1p.const 1 : W1p volume unitIntervalOpens 2) ∈ S ∧
      S ≤ S ∧
      (∀ u ∈ S, MemLp (W1p.value u) ∞ (volume.restrict (unitIntervalOpens : Set ℝ))) ∧
      (∀ σbar : S,
        l2Inner (σ 0 : W1p volume unitIntervalOpens 2) σbar =
          l2GradInner (φ 0 : W1p volume unitIntervalOpens 2) σbar) ∧
      meanL (φ 0 : W1p volume unitIntervalOpens 2) = 0 ∧
      SolvesFullyDiscreteSeq (1 / 100 : ℝ) 10 1 g0 1 1 1 S S S φ μ σ ∧
      freeEnergyW1p (1 / 100 : ℝ) 10 1 g0 1 volume unitIntervalOpens (φ 0) (σ 0) < 0 ∧
      ∀ C_P : ℝ, 0 ≤ C_P → ∀ n : ℕ,
        2 * C_P ^ 4 * (1 : ℝ)⁻¹ * (0 : ℝ) <
          ‖W1p.value (φ (n + 1) : W1p volume unitIntervalOpens 2)‖ ^ 2 := by
  let g0 : ℝ := -12133 / 350
  let p1 : Polynomial ℝ := (4 : ℝ) • (Polynomial.X - Polynomial.C (1 / 2 : ℝ))
  let φ1 : W1p volume unitIntervalOpens 2 := w1pOfPoly p1
  let S : Submodule ℝ (W1p volume unitIntervalOpens 2) := Submodule.span ℝ {W1p.const 1, φ1}
  let φ : ℕ → S := fun _ ↦ ⟨φ1, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
  let σ : ℕ → S := fun _ ↦
    ⟨(12 : ℝ) • φ1,
      Submodule.smul_mem _ 12 (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))⟩
  obtain ⟨hmean, hnorm, hgrad_sq, heq2, hE⟩ :=
    unitInterval_affine_steady (1 / 100 : ℝ) 10 1 g0 1 4 12
      (by dsimp only [g0]; norm_num)
  have hmean_int : ∫ x in (unitIntervalOpens : Set ℝ), W1p.value φ1 x ∂volume = 0 := by
    have h0 := hmean
    rw [meanL_apply, setAverage_eq, smul_eq_mul, unitIntervalOpens_real_vol, inv_one,
      one_mul] at h0; exact h0
  have hcompat : ∀ σbar : S,
      l2Inner (σ 0 : W1p volume unitIntervalOpens 2) σbar =
        l2GradInner (φ 0 : W1p volume unitIntervalOpens 2) σbar := fun σbar ↦ by
    have hmem := σbar.2; rw [Submodule.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    have hφcoe : (φ 0 : W1p volume unitIntervalOpens 2) = φ1 := rfl
    have hσcoe : (σ 0 : W1p volume unitIntervalOpens 2) = (12 : ℝ) • φ1 := rfl
    rw [hφcoe, hσcoe, ← hab, l2Inner_add_right, l2Inner_smul_right, l2Inner_smul_right,
      l2Inner_smul_left, l2Inner_smul_left, l2Inner_const_right, hmean_int, mul_zero,
      l2Inner_self_eq_norm_sq, hnorm, l2GradInner_add_right, l2GradInner_smul_right,
      l2GradInner_smul_right, l2GradInner_const_right, hgrad_sq]
    norm_num
  refine ⟨g0, S, φ, 0, σ, by norm_num [g0], Submodule.subset_span (Set.mem_insert _ _),
    le_rfl, fun u hu ↦ ?_, hcompat, hmean, fun _ ↦ ?_, ?_, fun C_P _ n ↦ ?_⟩
  · rw [Submodule.mem_span_pair] at hu; obtain ⟨a, b, rfl⟩ := hu
    refine polySubmodule_memLp_top _ (polySubmodule.add_mem ?_ ?_)
    · rw [← const_smul, mul_one]; exact const_mem_polySubmodule a
    · exact polySubmodule.smul_mem b (w1pOfPoly_mem_polySubmodule _)
  · rw [solvesFullyDiscreteStep_def]
    have hφcoe (m : ℕ) : (φ m : W1p volume unitIntervalOpens 2) = φ1 := rfl
    have hσcoe (m : ℕ) : (σ m : W1p volume unitIntervalOpens 2) = (12 : ℝ) • φ1 := rfl
    refine ⟨fun μbar ↦ ?_, fun φbar ↦ ?_, fun σbar ↦ hcompat σbar⟩
    · simp only [hφcoe, sub_self, Pi.zero_apply, ZeroMemClass.coe_zero, halfAvg_self,
        l2Inner_zero_left, l2GradInner_zero_left, mul_zero, add_zero]
    · have hmem := φbar.2; rw [Submodule.mem_span_pair] at hmem; obtain ⟨a, b, hab⟩ := hmem
      simp only [hφcoe, hσcoe, Pi.zero_apply, ZeroMemClass.coe_zero, halfAvg_self, ← hab, one_mul]
      have h2 := heq2 a b; dsimp only [φ1] at *; simpa only [one_mul] using h2
  · have hφcoe : (φ 0 : W1p volume unitIntervalOpens 2) = φ1 := rfl
    have hσcoe : (σ 0 : W1p volume unitIntervalOpens 2) = (12 : ℝ) • φ1 := rfl
    rw [hφcoe, hσcoe, hE]; norm_num
  · have hφcoe : (φ (n + 1) : W1p volume unitIntervalOpens 2) = φ1 := rfl
    rw [hφcoe, hnorm]; norm_num

end Erratum2

end Papers.arxiv_2503_23516

end
