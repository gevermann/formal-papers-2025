module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damola Ajeyemi, Saber Jafarpour, Emiliano
   Dall'Anese, "Neural Network-assisted Interval Reachability for Systems with Control Barrier
   Function-Based Safe Controllers", arXiv:2504.08249 (v1), https://arxiv.org/abs/2504.08249.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08249.FilterRegularity
public import Papers.arxiv_2504_08249.MixedMonotoneEmbedding

/-!
# Scenario 2: Double-Integrator Dynamics with Circular and Half-Plane Obstacles

Formalization in Lean under standard Lean axioms of the planar double-integrator benchmark
control-affine safety-filter system with multiple obstacles from Section 4 (`Numerical Experiments`,
Scenario 2) of Ajeyemi, Jafarpour, and Dall'Anese, *Neural Network-assisted Interval Reachability
for Systems with Control Barrier Function-Based Safe Controllers* (`arXiv:2504.08249v1`).

## Main declarations

- **System, nominal controller, and barrier pair**: `scen2Sys`, `scen2Kappa`, `scen2H`.
- **Regularity, quadratic-Lyapunov nominal stabilization, CBF certificates, and boundary
  regularity**: `scen2Sys_isC1`, `scen2_isNominalStabilizing`, `scen2H0_isCBF`, `scen2H1_isCBF`,
  `scen2_assumption1`.
- **Two-barrier QP feasibility characterization, MFCQ, CRCQ, forward invariance, and mixed-monotone
  embedding**: `scen2_feasibleSet_iff`, `scen2_feasibleSet_nonempty_iff`,
  `scen2_satisfiesMFCQAt_of_pos`, `scen2_satisfiesCRCQAt_of_pos`, `scen2_feasible_on_upper_safe`,
  `scen2_origin_mem_and_isOpen_feasibleNbhd`, `scen2_isForwardInvariantOn`,
  `scen2_constMatrixEmbedding_isMixedMonotone`.

## Source correspondence

- `main.tex` (`arXiv:2504.08249v1`), Section 4 (Numerical
  Experiments, Scenario 2, lines 362–373):
  - Double integrator $\dot{x}_1 = x_2$, $\dot{x}_2 = u$ (`scen2Sys`), nominal controller
    $\kappa(x) = -x_1 - 2 x_2$ (`scen2Kappa`), and circular and velocity-lower-bound CBFs $h_1, h_2$
    (`scen2H`).
  - Quadratic Lyapunov stabilization (`scen2_isNominalStabilizing`), Assumption 1
    (`scen2_assumption1`), algebraic QP feasibility region (`scen2_feasibleSet_iff`,
    `scen2_feasibleSet_nonempty_iff`), joint feasibility with MFCQ and CRCQ on
    $\{x \in \mathcal{S} \mid 0 \le x_2\}$ and an open neighborhood of the origin
    (`scen2_feasible_on_upper_safe`), safe-set forward invariance (`scen2_isForwardInvariantOn`),
    and FNN mixed-monotone embedding (`scen2_constMatrixEmbedding_isMixedMonotone`).

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2504_08249

/-! ### 1. Planar Calculus and Boundary Helpers -/

section PlanarHelpers

private lemma fin2_forall_iff (P : Fin 2 → Prop) : (∀ i : Fin 2, P i) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma fin2_cases (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i
  · exact h0
  · exact h1

private lemma fin2_ext_iff (u v : Fin 2 → ℝ) : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
    fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

private lemma fin2_norm_sq_le_max_coord_sq (z : Fin 2 → ℝ) :
    ‖z‖ ^ 2 ≤ (z 0) ^ 2 ∨ ‖z‖ ^ 2 ≤ (z 1) ^ 2 := by
  rcases le_total |z 0| |z 1| with h01 | h10
  · right
    have hle : ‖z‖ ≤ |z 1| := by
      rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      exact fin2_cases (fun j ↦ ‖z j‖ ≤ |z 1|) h01 le_rfl
    simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  · left
    have hle : ‖z‖ ≤ |z 0| := by
      rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      exact fin2_cases (fun j ↦ ‖z j‖ ≤ |z 0|) le_rfl h10
    simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma fin2_norm_sq_le_sum_sq (z : Fin 2 → ℝ) :
    ‖z‖ ^ 2 ≤ (z 0) ^ 2 + (z 1) ^ 2 := by
  rcases fin2_norm_sq_le_max_coord_sq z with h0 | h1
  · exact h0.trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact h1.trans (le_add_of_nonneg_left (sq_nonneg _))

private lemma fin2_coord_sq_le_norm_sq (z : Fin 2 → ℝ) (i : Fin 2) :
    (z i) ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z i) 2

private lemma contDiff_planarQuad (a b c : ℝ) :
    ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ (z 0 - a) ^ 2 + (z 1 - b) ^ 2 + c) := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  exact (((p₀.contDiff.sub contDiff_const).pow 2).add
    ((p₁.contDiff.sub contDiff_const).pow 2)).add contDiff_const

private lemma hasFDerivAt_planarQuad (a b c : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 0 - a) ^ 2 + (z 1 - b) ^ 2 + c)
      (((x 0 - a) • (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) +
          (x 0 - a) • (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ)) +
        ((x 1 - b) • (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ) +
          (x 1 - b) • (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ))) x := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 - a) p₀ x := p₀.hasFDerivAt.sub_const a
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1 - b) p₁ x := p₁.hasFDerivAt.sub_const b
  have h0sq : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 0 - a) ^ 2)
      ((x 0 - a) • p₀ + (x 0 - a) • p₀) x := by
    convert h0.mul h0 using 1
    ext z
    simp [sq]
  have h1sq : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 1 - b) ^ 2)
      ((x 1 - b) • p₁ + (x 1 - b) • p₁) x := by
    convert h1.mul h1 using 1
    ext z
    simp [sq]
  exact (h0sq.add h1sq).add_const c

private lemma fderiv_planarQuad_apply (a b c : ℝ) (x v : Fin 2 → ℝ) :
    fderiv ℝ (fun z : Fin 2 → ℝ ↦ (z 0 - a) ^ 2 + (z 1 - b) ^ 2 + c) x v =
      2 * (x 0 - a) * v 0 + 2 * (x 1 - b) * v 1 := by
  rw [(hasFDerivAt_planarQuad a b c x).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private lemma frontier_nonneg_eq_zero_and_fderiv_ne_zero {n : ℕ}
    {h : (Fin n → ℝ) → ℝ} (hh : ContDiff ℝ 1 h)
    (hgrad : ∀ x, h x = 0 → fderiv ℝ h x ≠ 0) :
    frontier {x | 0 ≤ h x} = {x | h x = 0} ∧
      ∀ x ∈ frontier {x | 0 ≤ h x}, fderiv ℝ h x ≠ 0 := by
  have hcont : Continuous h := hh.continuous
  have hcl : closure {x | 0 ≤ h x} = {x | 0 ≤ h x} :=
    (isClosed_Ici.preimage hcont).closure_eq
  have hint : interior {x | 0 ≤ h x} = {x | 0 < h x} := by
    apply Subset.antisymm
    · intro x hx
      have hx_nonneg : 0 ≤ h x := interior_subset hx
      refine lt_of_le_of_ne hx_nonneg fun hx0 ↦ ?_
      have hx0' : h x = 0 := hx0.symm
      have hex_w : ∃ w : Fin n → ℝ, fderiv ℝ h x w ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hgrad x hx0' (ContinuousLinearMap.ext hall)
      obtain ⟨w, hw⟩ := hex_w
      let v : Fin n → ℝ := if 0 < fderiv ℝ h x w then -w else w
      have hv : fderiv ℝ h x v < 0 := by
        dsimp only [v]
        split_ifs with hpos
        · rw [map_neg]; linarith
        · exact lt_of_le_of_ne (not_lt.mp hpos) hw
      let g : ℝ → ℝ := fun t ↦ h (x + t • v)
      have hg_deriv : HasDerivAt g (fderiv ℝ h x v) 0 := by
        have hd_line : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        have hd_h : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • v) := by
          simpa using (hh.differentiable one_ne_zero x).hasFDerivAt
        exact hd_h.comp_hasDerivAt 0 hd_line
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] (0 : ℝ))
          (𝓝 (fderiv ℝ h x v)) := by
        refine ((hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv).mono_left
          (nhdsWithin_mono (0 : ℝ) hsub)).congr' (Eventually.of_forall fun t ↦ ?_)
        simp [smul_eq_mul]
      have hline_cont : Continuous (fun t : ℝ ↦ x + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ g t := by
        have ht0 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
          simpa only [zero_smul, add_zero] using
            (hline_cont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        exact ht0.eventually (mem_interior_iff_mem_nhds.mp hx)
      have hIoi : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ⟨ht_pos, ht_neg⟩, ht_nonneg⟩ :=
        ((hIoi.and (hslope.eventually (Iio_mem_nhds hv))).and hev_mem).exists
      have hg0 : g 0 = 0 := by simp [g, hx0']
      rw [hg0, sub_zero] at ht_neg
      exact not_lt_of_ge (mul_nonneg (inv_nonneg.mpr ht_pos.le) ht_nonneg) ht_neg
    · exact interior_maximal (fun _ (hx : 0 < h _) ↦ le_of_lt hx) (isOpen_Ioi.preimage hcont)
  have hfr : frontier {x | 0 ≤ h x} = {x | h x = 0} := by
    ext x
    simp only [frontier, hcl, hint, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h0 ↦ ⟨le_of_eq h0.symm, le_of_eq h0⟩⟩
  refine ⟨hfr, fun x hx ↦ ?_⟩
  rw [hfr] at hx
  exact hgrad x hx

private lemma zero_mem_interior_cbfSafeSet {n N : ℕ} {h : Fin N → (Fin n → ℝ) → ℝ}
    (hcont : ∀ i, Continuous (h i)) (hpos : ∀ i, 0 < h i 0) :
    (0 : Fin n → ℝ) ∈ interior (cbfSafeSet h) := by
  let U : Set (Fin n → ℝ) := ⋂ i : Fin N, {x | 0 < h i x}
  refine mem_interior.mpr ⟨U, fun x hx ↦ ?_,
    isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (hcont i), Set.mem_iInter.mpr hpos⟩
  rw [mem_cbfSafeSet_iff]
  exact fun i ↦ le_of_lt (Set.mem_iInter.mp hx i)

end PlanarHelpers

/-! ### 2. Double-Integrator Dynamics with Circular and Half-Plane Obstacles -/

section Scenario2

/-- Planar double-integrator control-affine system $\dot{x}_1 = x_2$, $\dot{x}_2 = u$ on
$\mathbb{R}^2$. -/
def scen2Sys : ControlAffineSystem 2 1 where
  drift x i := if i = 0 then x 1 else 0
  inputMatrix _ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1

/-- Definitional unfolding of `scen2Sys`. -/
theorem scen2Sys_def :
    scen2Sys =
      { drift := fun x i ↦ if i = 0 then x 1 else 0
        inputMatrix := fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 0 else 1 } := by rfl

@[simp, grind =]
theorem scen2Sys_drift_zero (x : Fin 2 → ℝ) : scen2Sys.drift x 0 = x 1 := by rfl

@[simp, grind =]
theorem scen2Sys_drift_one (x : Fin 2 → ℝ) : scen2Sys.drift x 1 = 0 := by rfl

@[simp, grind =]
theorem scen2Sys_field_zero (u : Fin 1 → ℝ) (x : Fin 2 → ℝ) :
    scen2Sys.field u x 0 = x 1 := by
  rw [ControlAffineSystem.field_apply]
  simp [scen2Sys, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem scen2Sys_field_one (u : Fin 1 → ℝ) (x : Fin 2 → ℝ) :
    scen2Sys.field u x 1 = u 0 := by
  rw [ControlAffineSystem.field_apply]
  simp [scen2Sys, Matrix.mulVec, dotProduct]

/-- Nominal linear state-feedback controller $\kappa(x) = -x_1 - 2 x_2$ for the double
integrator. -/
def scen2Kappa (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ -x 0 - 2 * x 1

/-- Definitional unfolding of `scen2Kappa`. -/
theorem scen2Kappa_def (x : Fin 2 → ℝ) :
    scen2Kappa x = fun _ ↦ -x 0 - 2 * x 1 := by rfl

@[simp, grind =]
theorem scen2Kappa_apply (x : Fin 2 → ℝ) (i : Fin 1) :
    scen2Kappa x i = -x 0 - 2 * x 1 := by rfl

@[simp, grind =]
theorem scen2Sys_nominalField_zero (x : Fin 2 → ℝ) :
    scen2Sys.nominalField scen2Kappa x 0 = x 1 := by
  rw [ControlAffineSystem.nominalField_apply, scen2Sys_field_zero]

@[simp, grind =]
theorem scen2Sys_nominalField_one (x : Fin 2 → ℝ) :
    scen2Sys.nominalField scen2Kappa x 1 = -x 0 - 2 * x 1 := by
  rw [ControlAffineSystem.nominalField_apply, scen2Sys_field_one, scen2Kappa_apply]

/-- Two-barrier family for the double integrator: $h_1(x) = (x_1 - 2)^2 + x_2^2 - 1$ (circular
obstacle) and $h_2(x) = x_2 + 2$ (velocity lower bound $x_2 \ge -2$). -/
def scen2H (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if i = 0 then (x 0 - 2) ^ 2 + (x 1) ^ 2 - 1 else x 1 + 2

/-- Definitional unfolding of `scen2H`. -/
theorem scen2H_def (i : Fin 2) (x : Fin 2 → ℝ) :
    scen2H i x = if i = 0 then (x 0 - 2) ^ 2 + (x 1) ^ 2 - 1 else x 1 + 2 := by rfl

@[simp, grind =]
theorem scen2H_zero (x : Fin 2 → ℝ) :
    scen2H 0 x = (x 0 - 2) ^ 2 + (x 1) ^ 2 - 1 := by rfl

@[simp, grind =]
theorem scen2H_one (x : Fin 2 → ℝ) :
    scen2H 1 x = x 1 + 2 := by rfl

/-- Continuous differentiability of `scen2Sys`. -/
theorem scen2Sys_isC1 : scen2Sys.IsC1 := by
  rw [ControlAffineSystem.isC1_iff_entries]
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  refine ⟨contDiff_pi.mpr fun i ↦ ?_, fun _ _ ↦ contDiff_const⟩
  exact fin2_cases (fun j ↦ ContDiff ℝ 1 (fun x ↦ scen2Sys.drift x j))
    p₁.contDiff contDiff_const i

/-- Global exponential and asymptotic stabilization of the origin for `scen2Sys` under
`scen2Kappa` via the quadratic Lyapunov function $V(x) = 3 x_1^2 + 2 x_1 x_2 + x_2^2$. -/
theorem scen2_isNominalStabilizing : IsNominalStabilizing scen2Sys scen2Kappa := by
  have hlip : LipschitzWith 3 scen2Kappa := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_ofNat, dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq, dist_eq_norm, scen2Kappa_apply, scen2Kappa_apply]
    have hdiff : (-x 0 - 2 * x 1) - (-y 0 - 2 * y 1) = (y 0 - x 0) + 2 * (y 1 - x 1) := by ring
    rw [hdiff]
    have h0 : |y 0 - x 0| ≤ ‖x - y‖ := by
      rw [abs_sub_comm]
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) 0
    have h1 : |y 1 - x 1| ≤ ‖x - y‖ := by
      rw [abs_sub_comm]
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) 1
    calc |(y 0 - x 0) + 2 * (y 1 - x 1)|
      _ ≤ |y 0 - x 0| + |2 * (y 1 - x 1)| := abs_add_le _ _
      _ = |y 0 - x 0| + 2 * |y 1 - x 1| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ ‖x - y‖ + 2 * ‖x - y‖ := by linarith
      _ = 3 * ‖x - y‖ := by ring
  let V : (Fin 2 → ℝ) → ℝ := fun z ↦ 3 * (z 0) ^ 2 + 2 * z 0 * z 1 + (z 1) ^ 2
  have hV_cont : Continuous V := by
    change Continuous (fun z : Fin 2 → ℝ ↦ 3 * (z 0) ^ 2 + 2 * z 0 * z 1 + (z 1) ^ 2); fun_prop
  refine isNominalStabilizing_of_quadratic_lyapunov hlip.locallyLipschitz (fun x ↦ ?_) V
    (c₁ := 1 / 2) (c₂ := 6) (c₃ := 2) (by norm_num) (by norm_num) zero_lt_two hV_cont
    (fun z ↦ ?_) (fun x₀ x hx t ht ↦ ?_)
  · constructor
    · intro hx
      have h0 : x 1 = 0 := by
        simpa only [scen2Sys_nominalField_zero, Pi.zero_apply] using congrFun hx 0
      have h1 : -x 0 - 2 * x 1 = 0 := by
        simpa only [scen2Sys_nominalField_one, Pi.zero_apply] using congrFun hx 1
      rw [fin2_ext_iff]; simp only [Pi.zero_apply]; exact ⟨by linarith, h0⟩
    · rintro rfl; rw [fin2_ext_iff]; simp
  · have h0 := fin2_coord_sq_le_norm_sq z 0
    have h1 := fin2_coord_sq_le_norm_sq z 1
    have hlow0 : (1 / 2 : ℝ) * (z 0) ^ 2 ≤ V z := by
      dsimp only [V]; nlinarith [sq_nonneg (z 0 + z 1), sq_nonneg (z 0)]
    have hlow1 : (1 / 2 : ℝ) * (z 1) ^ 2 ≤ V z := by
      dsimp only [V]; nlinarith [sq_nonneg (2 * z 0 + z 1), sq_nonneg (z 0)]
    have hlow_norm : (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ V z := by
      rcases fin2_norm_sq_le_max_coord_sq z with hsq0 | hsq1 <;> linarith
    exact ⟨hlow_norm, by dsimp only [V]; nlinarith [sq_nonneg (z 0 - z 1)]⟩
  · have hd : HasDerivWithinAt x (scen2Sys.nominalField scen2Kappa (x t)) (Set.Ici t) t :=
      hx.hasDerivWithinAt_Ici ht
    let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
    let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
    have hd0 : HasDerivWithinAt (fun s ↦ x s 0) (x t 1) (Set.Ici t) t := by
      convert p₀.hasFDerivAt.comp_hasDerivWithinAt t hd using 1
      · rfl
      · exact (scen2Sys_nominalField_zero (x t)).symm
    have hd1 : HasDerivWithinAt (fun s ↦ x s 1) (-x t 0 - 2 * x t 1) (Set.Ici t) t := by
      convert p₁.hasFDerivAt.comp_hasDerivWithinAt t hd using 1
      · rfl
      · exact (scen2Sys_nominalField_one (x t)).symm
    have h00 : HasDerivWithinAt (fun s ↦ 3 * (x s 0) ^ 2) (6 * x t 0 * x t 1) (Set.Ici t) t := by
      convert (hd0.pow 2).const_mul (3 : ℝ) using 1; ring
    have h01 : HasDerivWithinAt (fun s ↦ 2 * x s 0 * x s 1)
        (2 * (x t 1 * x t 1 + x t 0 * (-x t 0 - 2 * x t 1))) (Set.Ici t) t := by
      have hm : (fun s ↦ 2 * x s 0 * x s 1) = fun s ↦ 2 * (x s 0 * x s 1) := by ext s; ring
      rw [hm]; convert (hd0.mul hd1).const_mul (2 : ℝ) using 1
    have h11 : HasDerivWithinAt (fun s ↦ (x s 1) ^ 2)
        (2 * x t 1 * (-x t 0 - 2 * x t 1)) (Set.Ici t) t := by
      convert hd1.pow 2 using 1; ring
    exact ⟨-2 * (x t 0) ^ 2 - 2 * (x t 1) ^ 2, ((h00.add h01).add h11).congr_deriv (by ring),
      by linarith [fin2_norm_sq_le_sum_sq (x t)]⟩

private lemma scen2H_zero_eq_planarQuad :
    scen2H 0 = fun z : Fin 2 → ℝ ↦ (z 0 - 2) ^ 2 + (z 1 - 0) ^ 2 + (-1) := by
  ext z; rw [scen2H_zero]; ring

private lemma scen2H_zero_contDiff : ContDiff ℝ 1 (scen2H 0) := by
  rw [scen2H_zero_eq_planarQuad]; exact contDiff_planarQuad 2 0 (-1)

private lemma scen2H_one_contDiff : ContDiff ℝ 1 (scen2H 1) := by
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have heq : scen2H 1 = fun z : Fin 2 → ℝ ↦ p₁ z + 2 := rfl
  rw [heq]; exact p₁.contDiff.add contDiff_const

private lemma fderiv_scen2H_zero_apply (x v : Fin 2 → ℝ) :
    fderiv ℝ (scen2H 0) x v = 2 * (x 0 - 2) * v 0 + 2 * x 1 * v 1 := by
  rw [scen2H_zero_eq_planarQuad, fderiv_planarQuad_apply]; ring

private lemma fderiv_scen2H_one_apply (x v : Fin 2 → ℝ) :
    fderiv ℝ (scen2H 1) x v = v 1 := by
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have heq : scen2H 1 = fun z : Fin 2 → ℝ ↦ p₁ z + 2 := rfl
  rw [heq, (p₁.hasFDerivAt.add_const (2 : ℝ)).fderiv]
  rfl

private lemma scen2H_zero_fderiv_ne_zero {x : Fin 2 → ℝ} (hx : scen2H 0 x = 0) :
    fderiv ℝ (scen2H 0) x ≠ 0 := by
  intro h0
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then x 0 - 2 else x 1
  have hv := DFunLike.congr_fun h0 v
  rw [zero_apply, fderiv_scen2H_zero_apply] at hv
  simp only [v, ↓reduceIte, one_ne_zero] at hv
  rw [scen2H_zero] at hx
  linarith

private lemma scen2H_one_fderiv_ne_zero (x : Fin 2 → ℝ) :
    fderiv ℝ (scen2H 1) x ≠ 0 := by
  intro h0
  have hv := DFunLike.congr_fun h0 (fun _ ↦ 1)
  rw [zero_apply, fderiv_scen2H_one_apply] at hv
  norm_num at hv

/-- Certification that the circular-obstacle barrier `scen2H 0` is a valid control barrier
function for the double integrator `scen2Sys`. -/
theorem scen2H0_isCBF : IsControlBarrierFunction scen2Sys {x | 0 ≤ scen2H 0 x} (scen2H 0) := by
  rw [isControlBarrierFunction_iff]
  have hfr := (frontier_nonneg_eq_zero_and_fderiv_ne_zero scen2H_zero_contDiff
    fun _ hx0 ↦ scen2H_zero_fderiv_ne_zero hx0).1
  refine ⟨scen2H_zero_contDiff, rfl, hfr, id, isExtendedClassKInf_id, fun x hx ↦ ?_⟩
  refine ⟨fun _ ↦ -(x 0 - 2), ?_⟩
  rw [fderiv_scen2H_zero_apply, scen2Sys_field_zero, scen2Sys_field_one, id_eq]
  have h1 : 0 ≤ scen2H 0 x := hx
  linarith

/-- Certification that the velocity half-plane barrier `scen2H 1` is a valid control barrier
function for the double integrator `scen2Sys`. -/
theorem scen2H1_isCBF : IsControlBarrierFunction scen2Sys {x | 0 ≤ scen2H 1 x} (scen2H 1) := by
  rw [isControlBarrierFunction_iff]
  have hfr := (frontier_nonneg_eq_zero_and_fderiv_ne_zero scen2H_one_contDiff
    fun x _ ↦ scen2H_one_fderiv_ne_zero x).1
  refine ⟨scen2H_one_contDiff, rfl, hfr, id, isExtendedClassKInf_id, fun x hx ↦ ?_⟩
  refine ⟨0, ?_⟩
  rw [fderiv_scen2H_one_apply, scen2Sys_field_one, Pi.zero_apply, zero_add, id_eq]
  exact hx

/-- Non-degeneracy of boundary gradients, safe-set nonemptiness, and interiority of the origin
for the two-barrier double-integrator system `scen2H`. -/
theorem scen2_assumption1 : SatisfiesAssumption1 scen2H := by
  rw [satisfiesAssumption1_iff]
  have hfr0 := frontier_nonneg_eq_zero_and_fderiv_ne_zero scen2H_zero_contDiff
    fun _ hx0 ↦ scen2H_zero_fderiv_ne_zero hx0
  have hfr1 := frontier_nonneg_eq_zero_and_fderiv_ne_zero scen2H_one_contDiff
    fun x _ ↦ scen2H_one_fderiv_ne_zero x
  refine ⟨fun i ↦ fin2_cases (fun j ↦ ∀ x ∈ frontier {x | 0 ≤ scen2H j x},
    fderiv ℝ (scen2H j) x ≠ 0) hfr0.2 hfr1.2 i, ⟨0, ?_⟩, ?_⟩
  · rw [mem_cbfSafeSet_iff, fin2_forall_iff, scen2H_zero, scen2H_one]
    norm_num
  · refine zero_mem_interior_cbfSafeSet
      (fin2_cases (fun j ↦ Continuous (scen2H j))
        scen2H_zero_contDiff.continuous scen2H_one_contDiff.continuous) ?_
    rw [fin2_forall_iff, scen2H_zero, scen2H_one]
    norm_num

/-- Explicit algebraic characterization of the two-barrier double-integrator safety-filter
feasible set at state `x`. -/
theorem scen2_feasibleSet_iff (x : Fin 2 → ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    θ ∈ cbfFeasibleSet scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 x ↔
      4 * (x 1) ^ 2 + 4 * x 1 - ((x 0 - 2) ^ 2 + (x 1) ^ 2 - 1) ≤ 2 * x 1 * θ.ofLp 0 ∧
        x 0 + x 1 - 2 ≤ θ.ofLp 0 := by
  simp only [mem_cbfFeasibleSet_iff, fin2_forall_iff, fderiv_scen2H_zero_apply,
    scen2Sys_field_zero, scen2Sys_field_one, fderiv_scen2H_one_apply, Pi.add_apply,
    scen2Kappa_apply, id_eq, scen2H_zero, scen2H_one]
  exact ⟨fun ⟨_, hc0, hc1⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h0, h1⟩ ↦ ⟨fun j ↦ Fin.elim0 j, by linarith, by linarith⟩⟩

/-- Exact algebraic characterization of states `x` at which the two-barrier double-integrator
safety-filter QP is feasible. -/
theorem scen2_feasibleSet_nonempty_iff (x : Fin 2 → ℝ) :
    (cbfFeasibleSet scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 x).Nonempty ↔
      0 < x 1 ∨ (x 1 = 0 ∧ 1 ≤ (x 0 - 2) ^ 2) ∨
        (x 1 < 0 ∧
          4 * (x 1) ^ 2 + 4 * x 1 - ((x 0 - 2) ^ 2 + (x 1) ^ 2 - 1) ≤
            2 * x 1 * (x 0 + x 1 - 2)) := by
  let A : ℝ := 4 * (x 1) ^ 2 + 4 * x 1 - ((x 0 - 2) ^ 2 + (x 1) ^ 2 - 1)
  let B : ℝ := x 0 + x 1 - 2
  constructor
  · rintro ⟨θ, hθ⟩
    obtain ⟨h0, h1⟩ := (scen2_feasibleSet_iff x θ).mp hθ
    rcases lt_trichotomy (x 1) 0 with hneg | hzero | hpos
    · right; right
      refine ⟨hneg, h0.trans (mul_le_mul_of_nonpos_left h1 (by linarith))⟩
    · right; left
      refine ⟨hzero, ?_⟩
      rw [hzero] at h0; linarith
    · exact Or.inl hpos
  · rintro (hpos | ⟨hzero, hrad⟩ | ⟨_, hineq⟩)
    · let u : ℝ := max (A / (2 * x 1)) B
      refine ⟨WithLp.toLp 2 (fun _ ↦ u),
        (scen2_feasibleSet_iff x _).mpr ⟨?_, le_max_right _ _⟩⟩
      have hmul := (div_le_iff₀ (by linarith : 0 < 2 * x 1)).mp (le_max_left (A / (2 * x 1)) B)
      change A ≤ 2 * x 1 * u
      linarith
    · refine ⟨WithLp.toLp 2 (fun _ ↦ B), (scen2_feasibleSet_iff x _).mpr ⟨?_, le_rfl⟩⟩
      rw [hzero]; linarith
    · exact ⟨WithLp.toLp 2 (fun _ ↦ B), (scen2_feasibleSet_iff x _).mpr ⟨hineq, le_rfl⟩⟩

private lemma scen2Sys_inputMatrix_mulVec (x : Fin 2 → ℝ) (d : Fin 1 → ℝ) :
    (scen2Sys.inputMatrix x *ᵥ d) 0 = 0 ∧ (scen2Sys.inputMatrix x *ᵥ d) 1 = d 0 := by
  constructor <;> simp [scen2Sys, Matrix.mulVec, dotProduct]

private lemma scen2_grad_inr_zero (θ₀ d₁ : Fin 1 → ℝ) (x : Fin 2 → ℝ) :
    constraintGradTheta scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 (Sum.inr 0) θ₀ x d₁ =
      -(2 * x 1 * d₁ 0) := by
  rw [constraintGradTheta_inr_apply, fderiv_scen2H_zero_apply,
    (scen2Sys_inputMatrix_mulVec x d₁).1, (scen2Sys_inputMatrix_mulVec x d₁).2]
  ring

private lemma scen2_grad_inr_one (θ₀ d₁ : Fin 1 → ℝ) (x : Fin 2 → ℝ) :
    constraintGradTheta scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 (Sum.inr 1) θ₀ x d₁ =
      -d₁ 0 := by
  rw [constraintGradTheta_inr_apply, fderiv_scen2H_one_apply,
    (scen2Sys_inputMatrix_mulVec x d₁).2]

/-- Satisfaction of the Mangasarian–Fromovitz constraint qualification (MFCQ) for the two-barrier
double-integrator safety filter whenever `0 < x 1`. -/
theorem scen2_satisfiesMFCQAt_of_pos {x : Fin 2 → ℝ} (hx : 0 < x 1) (θ : Fin 1 → ℝ) :
    SatisfiesMFCQAt scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 θ x := by
  rw [satisfiesMFCQAt_iff]
  refine ⟨fun _ ↦ 1, fun k _ ↦ ?_⟩
  rcases k with j | i
  · exact Fin.elim0 j
  · refine fin2_cases (fun r ↦ constraintGradTheta scen2Sys scen2Kappa scen2H (fun _ ↦ id)
      Fin.elim0 (Sum.inr r) θ x (fun _ ↦ 1) < 0) ?_ ?_ i
    · rw [scen2_grad_inr_zero]
      simp only [mul_one]
      linarith
    · rw [scen2_grad_inr_one]
      norm_num

/-- Satisfaction of the constant-rank constraint qualification (CRCQ) for the two-barrier
double-integrator safety filter whenever `0 < x 1`. -/
theorem scen2_satisfiesCRCQAt_of_pos {x : Fin 2 → ℝ} (hx : 0 < x 1) (θ : Fin 1 → ℝ) :
    SatisfiesCRCQAt scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 θ x := by
  rw [satisfiesCRCQAt_iff]
  let U : Set ((Fin 1 → ℝ) × (Fin 2 → ℝ)) := {p | 0 < p.2 1}
  have hU_mem : U ∈ 𝓝 (θ, x) :=
    (isOpen_Ioi.preimage ((continuous_apply 1).comp continuous_snd)).mem_nhds hx
  refine ⟨U, hU_mem, fun J _ p hp ↦ ?_⟩
  by_cases hJ : Nonempty J
  · have hspan_top : ∀ q : (Fin 1 → ℝ) × (Fin 2 → ℝ), 0 < q.2 1 →
        Submodule.span ℝ (Set.range fun k : J ↦
          constraintGradTheta scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 k q.1 q.2) =
          ⊤ := by
      intro q hq
      obtain ⟨k₀⟩ := hJ
      let v₀ : (Fin 1 → ℝ) →L[ℝ] ℝ :=
        constraintGradTheta scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 k₀.1 q.1 q.2
      let e₁ : Fin 1 → ℝ := fun _ ↦ 1
      let c : ℝ := v₀ e₁
      have hc : c ≠ 0 := by
        dsimp only [c, v₀]
        rcases k₀.1 with j | i
        · exact Fin.elim0 j
        · refine fin2_cases (fun r ↦ constraintGradTheta scen2Sys scen2Kappa scen2H (fun _ ↦ id)
            Fin.elim0 (Sum.inr r) q.1 q.2 e₁ ≠ 0) ?_ ?_ i
          · dsimp only [e₁]; rw [scen2_grad_inr_zero]; simp only [mul_one]; linarith
          · dsimp only [e₁]; rw [scen2_grad_inr_one]; norm_num
      rw [eq_top_iff]
      intro L _
      have hL : L = (L e₁ / c) • v₀ := by
        ext d
        have hd : d = d 0 • e₁ := by ext i; rw [Subsingleton.elim i 0]; simp [e₁]
        conv_lhs => rw [hd]
        rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
        conv_rhs => rw [hd, map_smul, smul_eq_mul]
        change d 0 * L e₁ = (L e₁ / c) * (d 0 * c)
        field_simp [hc]
      rw [hL]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k₀, rfl⟩)
    rw [hspan_top p hp, hspan_top (θ, x) hx]
  · have hempty : ∀ q : (Fin 1 → ℝ) × (Fin 2 → ℝ),
        (Set.range fun k : J ↦
          constraintGradTheta scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 k q.1 q.2) =
          ∅ := by
      intro q; ext y
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun k ↦ False.elim (hJ ⟨k⟩)
    rw [hempty p, hempty (θ, x)]

/-- Joint feasibility on `{x ∈ cbfSafeSet scen2H | 0 ≤ x 1}` and on the open origin neighborhood
`{x | -(1 / 2) < x 1 ∧ 2 < (x 0 - 2) ^ 2 + (x 1) ^ 2}`, together with MFCQ and CRCQ on the
strict upper region `0 < x 1`. -/
theorem scen2_feasible_on_upper_safe :
    (∀ x ∈ cbfSafeSet scen2H, 0 ≤ x 1 →
      (cbfFeasibleSet scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 x).Nonempty) ∧
    (∀ x ∈ {x : Fin 2 → ℝ | -(1 / 2) < x 1 ∧ 2 < (x 0 - 2) ^ 2 + (x 1) ^ 2},
      (cbfFeasibleSet scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 x).Nonempty) ∧
    (∀ x : Fin 2 → ℝ, 0 < x 1 → ∀ θ : Fin 1 → ℝ,
      WithLp.toLp 2 θ ∈ cbfFeasibleSet scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 x →
        SatisfiesMFCQAt scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 θ x ∧
          SatisfiesCRCQAt scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 θ x) := by
  refine ⟨fun x hx hx1 ↦ ?_, fun x hx ↦ ?_, fun x hx1 θ _ ↦ ?_⟩
  · rw [scen2_feasibleSet_nonempty_iff]
    rcases hx1.eq_or_lt with hzero | hpos
    · right; left; refine ⟨hzero.symm, ?_⟩
      have h0 : 0 ≤ scen2H 0 x := mem_cbfSafeSet_iff.mp hx 0
      rw [scen2H_zero, ← hzero] at h0; linarith
    · exact Or.inl hpos
  · rw [scen2_feasibleSet_nonempty_iff]
    obtain ⟨hx1_lo, hrad⟩ := hx
    rcases lt_trichotomy (x 1) 0 with hneg | hzero | hpos
    · right; right; refine ⟨hneg, ?_⟩
      have hprod : 0 < (-x 1) * (8 + 7 * x 1) := mul_pos (by linarith) (by linarith)
      nlinarith [sq_nonneg (x 0 - 2 + 2 * x 1)]
    · right; left; refine ⟨hzero, ?_⟩; rw [hzero] at hrad; linarith
    · exact Or.inl hpos
  · exact ⟨scen2_satisfiesMFCQAt_of_pos hx1 θ, scen2_satisfiesCRCQAt_of_pos hx1 θ⟩

/-- Openness of the origin neighborhood `{x | -(1 / 2) < x 1 ∧ 2 < (x 0 - 2) ^ 2 + (x 1) ^ 2}`
and containment of the origin `0`. -/
theorem scen2_origin_mem_and_isOpen_feasibleNbhd :
    (0 : Fin 2 → ℝ) ∈ {x : Fin 2 → ℝ | -(1 / 2) < x 1 ∧ 2 < (x 0 - 2) ^ 2 + (x 1) ^ 2} ∧
      IsOpen {x : Fin 2 → ℝ | -(1 / 2) < x 1 ∧ 2 < (x 0 - 2) ^ 2 + (x 1) ^ 2} := by
  refine ⟨by simp only [Set.mem_ofPred_eq, Pi.zero_apply]; norm_num, ?_⟩
  exact (isOpen_Ioi.preimage (continuous_apply 1)).inter (isOpen_Ioi.preimage
    ((((continuous_apply 0).sub continuous_const).pow 2).add ((continuous_apply 1).pow 2)))

/-- Forward invariance of the composite safe set `cbfSafeSet scen2H` on the double-integrator
QP feasibility domain. -/
theorem scen2_isForwardInvariantOn :
    ODE.IsForwardInvariantOn
      (filteredField scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0)
      {x : Fin 2 → ℝ |
        (cbfFeasibleSet scen2Sys scen2Kappa scen2H (fun _ ↦ id) Fin.elim0 x).Nonempty}
      (cbfSafeSet scen2H) :=
  isForwardInvariantOn_cbfSafeSet _ _ _ _ _ _
    (fin2_cases (fun j ↦ ContDiff ℝ 1 (scen2H j)) scen2H_zero_contDiff scen2H_one_contDiff)
    (fun _ ↦ isExtendedClassKInf_id) fun _ h ↦ h

/-- Mixed-monotone embedding certificate for a three-hidden-layer FNN controller approximating
the double-integrator safety filter on `[Y_lo, Y_hi]`. -/
theorem scen2_constMatrixEmbedding_isMixedMonotone {Y_lo Y_hi : Fin 2 → ℝ}
    {nn : FeedforwardNN 2 1 3} {F_tilde : InclusionMap 2 2} {A : AffineEnclosure 2 1}
    (hF : IsInclusionOn F_tilde (scen2Sys.nominalField scen2Kappa) Y_lo Y_hi)
    (hA : IsAffineEnclosureOn A nn.eval Y_lo Y_hi) :
    IsMixedMonotoneEmbeddingOn
      (nnControlledField (scen2Sys.nominalField scen2Kappa) scen2Sys.inputMatrix nn.eval)
      (constMatrixEmbeddingLo F_tilde (scen2Sys.inputMatrix 0) A)
      (constMatrixEmbeddingHi F_tilde (scen2Sys.inputMatrix 0) A)
      (Set.Icc Y_lo Y_hi) :=
  constMatrixEmbedding_isMixedMonotone (scen2Sys.inputMatrix 0) hF hA

end Scenario2

end Papers.arxiv_2504_08249
