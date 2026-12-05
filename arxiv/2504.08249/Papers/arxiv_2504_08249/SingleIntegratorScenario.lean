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
# Scenario 1: Planar Single-Integrator Dynamics with Circular Obstacle

Formalization in Lean under standard Lean axioms of the planar single-integrator benchmark
control-affine safety-filter system from Section 4 (`Numerical Experiments`, Scenario 1) of
Ajeyemi, Jafarpour, and Dall'Anese, *Neural Network-assisted Interval Reachability for Systems
with Control Barrier Function-Based Safe Controllers* (`arXiv:2504.08249v1`).

## Main declarations

- **System, nominal controller, and barrier functions**: `scen1Sys`, `scen1Kappa`, `scen1H1`,
  `scen1Weight`, `scen1H2`, `scen1Alpha`, `scen1Ell`.
- **Regularity, nominal stabilization, CBF certificates, safe-set equivalence, and forward
  invariance**: `scen1Sys_isC1`, `scen1_isNominalStabilizing`, `scen1H1_isCBF`, `scen1H2_isCBF`,
  `scen1H1_assumption1`, `scen1H2_assumption1`, `scen1_safeSet_eq`, `scen1H1_isForwardInvariantOn`,
  `scen1H2_nonCritical_isOpen`, `scen1H2_safeSet_ssubset_nonCritical`,
  `scen1H2_isForwardInvariantOn`.
- **Closed-form safety filter, undesirable equilibria, and mixed-monotone embedding**:
  `scen1FilterClosedForm`, `scen1_cbfFilter_eq_closedForm_of_ne`, `scen1_cbfFilter_eq_closedForm`,
  `scen1EqRight`, `scen1EqUpper`, `scen1EqLower`, `scen1_undesirableEquilibrium_iff`,
  `scen1H2_undesirableEquilibrium_mem_boundary`, `scen1H2_cbfFilter_eq_of_boundary`,
  `scen1H2_undesirableEquilibrium_iff`, `scen1_constMatrixEmbedding_isMixedMonotone`.

## Source correspondence

- `main.tex` (`arXiv:2504.08249v1`), Section 4 (Numerical
  Experiments, Scenario 1, lines 332–357):
  - Integrator dynamics $\dot{x} = u$ (`scen1Sys`), nominal feedback
    $\kappa(x) = [-x_1, -5 x_2]^\top$ (`scen1Kappa`), circular obstacle CBF
    $h_1(x) = \|x - [2, 0]^\top\|^2 - 1$ (`scen1H1`), and scaled CBF
    $h_2(x) = (\|x - [5, 1]^\top\|^2 + 1) h_1(x)$ (`scen1H2`) with $\alpha(s) = s$ (`scen1Alpha`).
  - Closed-form safety filter $v(x)$ (`scen1FilterClosedForm`, `scen1_cbfFilter_eq_closedForm`),
    exact undesirable equilibria $\{[3, 0]^\top, (\frac{5}{2}, \pm \frac{\sqrt{3}}{2})^\top\}$
    (`scen1_undesirableEquilibrium_iff`, `scen1H2_undesirableEquilibrium_iff`), safe-set forward
    invariance (`scen1H1_isForwardInvariantOn`, `scen1H2_isForwardInvariantOn`), and FNN
    mixed-monotone embedding (`scen1_constMatrixEmbedding_isMixedMonotone`).
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2504_08249

/-! ### 1. Planar Calculus and Boundary Helpers -/

section PlanarHelpers

private lemma fin1_forall_iff (P : Fin 1 → Prop) : (∀ i : Fin 1, P i) ↔ P 0 :=
  ⟨fun h ↦ h 0, fun h0 i ↦ by rw [Subsingleton.elim i 0]; exact h0⟩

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

/-! ### 2. Planar Single-Integrator Dynamics with Circular Obstacle -/

section Scenario1

/-- Planar single-integrator control-affine system $\dot{x} = u$ on $\mathbb{R}^2$. -/
def scen1Sys : ControlAffineSystem 2 2 where
  drift _ := 0
  inputMatrix _ := 1

/-- Definitional unfolding of `scen1Sys`. -/
theorem scen1Sys_def :
    scen1Sys = { drift := fun _ ↦ 0, inputMatrix := fun _ ↦ 1 } := by rfl

@[simp, grind =]
theorem scen1Sys_drift (x : Fin 2 → ℝ) : scen1Sys.drift x = 0 := by rfl

@[simp, grind =]
theorem scen1Sys_inputMatrix (x : Fin 2 → ℝ) : scen1Sys.inputMatrix x = 1 := by rfl

/-- Evaluation of the controlled vector field `scen1Sys.field u x = u`. -/
@[grind =]
theorem scen1Sys_field (u x : Fin 2 → ℝ) : scen1Sys.field u x = u := by
  rw [ControlAffineSystem.field_apply, scen1Sys_drift, scen1Sys_inputMatrix,
    Matrix.one_mulVec, zero_add]

/-- Linear stabilizing nominal feedback controller $\kappa(x) = [-x_1, -5 x_2]^\top$ on
$\mathbb{R}^2$. -/
def scen1Kappa (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then -x 0 else -5 * x 1

/-- Definitional unfolding of `scen1Kappa`. -/
theorem scen1Kappa_def (x : Fin 2 → ℝ) :
    scen1Kappa x = fun i ↦ if i = 0 then -x 0 else -5 * x 1 := by rfl

@[simp, grind =]
theorem scen1Kappa_apply_zero (x : Fin 2 → ℝ) : scen1Kappa x 0 = -x 0 := by rfl

@[simp, grind =]
theorem scen1Kappa_apply_one (x : Fin 2 → ℝ) : scen1Kappa x 1 = -5 * x 1 := by rfl

/-- Evaluation of the nominal closed-loop vector field `scen1Sys.nominalField scen1Kappa`. -/
@[grind =]
theorem scen1Sys_nominalField (x : Fin 2 → ℝ) :
    scen1Sys.nominalField scen1Kappa x = scen1Kappa x := by
  rw [ControlAffineSystem.nominalField_apply, scen1Sys_field]

/-- Primary circular-obstacle control barrier function $h_1(x) = (x_1 - 2)^2 + x_2^2 - 1$. -/
def scen1H1 (x : Fin 2 → ℝ) : ℝ :=
  (x 0 - 2) ^ 2 + (x 1) ^ 2 - 1

/-- Definitional unfolding of `scen1H1`. -/
theorem scen1H1_def (x : Fin 2 → ℝ) :
    scen1H1 x = (x 0 - 2) ^ 2 + (x 1) ^ 2 - 1 := by rfl

/-- Positive quadratic scaling factor $w(x) = (x_1 - 5)^2 + (x_2 - 1)^2 + 1$. -/
def scen1Weight (x : Fin 2 → ℝ) : ℝ :=
  (x 0 - 5) ^ 2 + (x 1 - 1) ^ 2 + 1

/-- Definitional unfolding of `scen1Weight`. -/
theorem scen1Weight_def (x : Fin 2 → ℝ) :
    scen1Weight x = (x 0 - 5) ^ 2 + (x 1 - 1) ^ 2 + 1 := by rfl

/-- Equivalent scaled control barrier function $h_2(x) = (\|x - [5, 1]^\top\|^2 + 1) h_1(x)$. -/
def scen1H2 (x : Fin 2 → ℝ) : ℝ :=
  ((x 0 - 5) ^ 2 + (x 1 - 1) ^ 2 + 1) * scen1H1 x

/-- Definitional unfolding of `scen1H2`. -/
theorem scen1H2_def (x : Fin 2 → ℝ) :
    scen1H2 x = ((x 0 - 5) ^ 2 + (x 1 - 1) ^ 2 + 1) * scen1H1 x := by rfl

/-- Linear extended class-$\mathcal{K}_\infty$ comparison function $\alpha(s) = s$. -/
def scen1Alpha : ℝ → ℝ := id

/-- Definitional unfolding of `scen1Alpha`. -/
theorem scen1Alpha_def : scen1Alpha = (id : ℝ → ℝ) := by rfl

@[simp, grind =]
theorem scen1Alpha_apply (s : ℝ) : scen1Alpha s = s := by rfl

/-- Empty performance-constraint family for the unconstrained single-integrator safety filter. -/
def scen1Ell : Fin 0 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := Fin.elim0

/-- Definitional unfolding of `scen1Ell`. -/
theorem scen1Ell_def : scen1Ell = Fin.elim0 := by rfl

/-- Continuous differentiability of `scen1Sys`. -/
theorem scen1Sys_isC1 : scen1Sys.IsC1 := by
  rw [ControlAffineSystem.isC1_iff_entries]
  exact ⟨contDiff_const, fun _ _ ↦ contDiff_const⟩

/-- Global exponential and asymptotic stabilization of the origin by `scen1Kappa`. -/
theorem scen1_isNominalStabilizing : IsNominalStabilizing scen1Sys scen1Kappa := by
  have hlip : LipschitzWith 5 scen1Kappa := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_ofNat, dist_pi_le_iff (by positivity)]
    refine fin2_cases
      (fun j ↦ dist (scen1Kappa x j) (scen1Kappa y j) ≤ 5 * dist x y) ?_ ?_
    · rw [scen1Kappa_apply_zero, scen1Kappa_apply_zero, Real.dist_eq, neg_sub_neg]
      have h0 : |y 0 - x 0| ≤ dist x y := by
        rw [abs_sub_comm, ← Real.dist_eq]; exact dist_le_pi_dist x y 0
      linarith [dist_nonneg (x := x) (y := y)]
    · rw [scen1Kappa_apply_one, scen1Kappa_apply_one, Real.dist_eq]
      have h1 : |-5 * x 1 - -5 * y 1| = 5 * |x 1 - y 1| := by
        rw [show -5 * x 1 - -5 * y 1 = (-5) * (x 1 - y 1) by ring, abs_mul]; norm_num
      have h1' : |x 1 - y 1| ≤ dist x y := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist x y 1
      linarith
  let V : (Fin 2 → ℝ) → ℝ := fun z ↦ (z 0) ^ 2 + (z 1) ^ 2
  have hV_cont : Continuous V := by
    change Continuous (fun z : Fin 2 → ℝ ↦ (z 0) ^ 2 + (z 1) ^ 2); fun_prop
  refine isNominalStabilizing_of_quadratic_lyapunov hlip.locallyLipschitz (fun x ↦ ?_) V
    (c₁ := 1) (c₂ := 2) (c₃ := 2) zero_lt_one zero_lt_two zero_lt_two hV_cont
    (fun z ↦ ⟨by rw [one_mul]; exact fin2_norm_sq_le_sum_sq z,
      by dsimp only [V]; linarith [fin2_coord_sq_le_norm_sq z 0, fin2_coord_sq_le_norm_sq z 1]⟩)
    (fun x₀ x hx t ht ↦ ?_)
  · constructor
    · intro hx; rw [scen1Sys_nominalField] at hx
      have h0 : -x 0 = 0 := congrFun hx 0
      have h1 : -5 * x 1 = 0 := congrFun hx 1
      rw [fin2_ext_iff]; simp only [Pi.zero_apply]; exact ⟨by linarith, by linarith⟩
    · rintro rfl; rw [scen1Sys_nominalField, fin2_ext_iff]; simp
  · have hd : HasDerivWithinAt x (scen1Kappa (x t)) (Set.Ici t) t := by
      simpa only [scen1Sys_nominalField] using hx.hasDerivWithinAt_Ici ht
    let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
    let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
    have hd0 : HasDerivWithinAt (fun s ↦ x s 0) (-(x t 0)) (Set.Ici t) t :=
      p₀.hasFDerivAt.comp_hasDerivWithinAt t hd
    have hd1 : HasDerivWithinAt (fun s ↦ x s 1) (-5 * x t 1) (Set.Ici t) t :=
      p₁.hasFDerivAt.comp_hasDerivWithinAt t hd
    have hsq0 : HasDerivWithinAt (fun s ↦ (x s 0) ^ 2) (-2 * (x t 0) ^ 2) (Set.Ici t) t := by
      convert hd0.pow 2 using 1; ring
    have hsq1 : HasDerivWithinAt (fun s ↦ (x s 1) ^ 2) (-10 * (x t 1) ^ 2) (Set.Ici t) t := by
      convert hd1.pow 2 using 1; ring
    exact ⟨-2 * (x t 0) ^ 2 + -10 * (x t 1) ^ 2, hsq0.add hsq1,
      by linarith [fin2_norm_sq_le_sum_sq (x t), sq_nonneg (x t 1)]⟩

private lemma scen1H1_eq_planarQuad :
    scen1H1 = fun z : Fin 2 → ℝ ↦ (z 0 - 2) ^ 2 + (z 1 - 0) ^ 2 + (-1) := by
  ext z; rw [scen1H1_def]; ring

private lemma scen1H1_contDiff : ContDiff ℝ 1 scen1H1 := by
  rw [scen1H1_eq_planarQuad]; exact contDiff_planarQuad 2 0 (-1)

private lemma scen1Weight_contDiff : ContDiff ℝ 1 scen1Weight :=
  contDiff_planarQuad 5 1 1

private lemma scen1H2_contDiff : ContDiff ℝ 1 scen1H2 :=
  scen1Weight_contDiff.mul scen1H1_contDiff

private lemma scen1Weight_ge_one (x : Fin 2 → ℝ) : 1 ≤ scen1Weight x := by
  rw [scen1Weight_def]; linarith [sq_nonneg (x 0 - 5), sq_nonneg (x 1 - 1)]

private lemma scen1Weight_pos (x : Fin 2 → ℝ) : 0 < scen1Weight x := by
  linarith [scen1Weight_ge_one x]

private lemma fderiv_scen1H1_apply (x v : Fin 2 → ℝ) :
    fderiv ℝ scen1H1 x v = 2 * (x 0 - 2) * v 0 + 2 * x 1 * v 1 := by
  rw [scen1H1_eq_planarQuad, fderiv_planarQuad_apply]; ring

private lemma fderiv_scen1H2_of_eq_zero {x : Fin 2 → ℝ} (hx : scen1H1 x = 0) :
    fderiv ℝ scen1H2 x = scen1Weight x • fderiv ℝ scen1H1 x := by
  have hw := hasFDerivAt_planarQuad 5 1 1 x
  have hh1 : HasFDerivAt scen1H1 (fderiv ℝ scen1H1 x) x :=
    (scen1H1_contDiff.differentiable one_ne_zero x).hasFDerivAt
  have heq : scen1H2 = (fun z ↦ (z 0 - 5) ^ 2 + (z 1 - 1) ^ 2 + 1) * scen1H1 := rfl
  rw [heq, (hw.mul hh1).fderiv, hx, zero_smul, add_zero]
  rfl

private lemma scen1H1_fderiv_ne_zero_of_ne {x : Fin 2 → ℝ} (hx : x ≠ ![2, 0]) :
    fderiv ℝ scen1H1 x ≠ 0 := by
  intro h0
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then x 0 - 2 else x 1
  have hv := DFunLike.congr_fun h0 v
  rw [zero_apply, fderiv_scen1H1_apply] at hv
  simp only [v, ↓reduceIte, one_ne_zero] at hv
  have hx0 : x 0 = 2 := by nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1)]
  apply hx
  rw [fin2_ext_iff]
  exact ⟨hx0, hx1⟩

private lemma scen1H1_ne_center_of_nonneg {x : Fin 2 → ℝ} (hx : 0 ≤ scen1H1 x) :
    x ≠ ![2, 0] := by
  rintro rfl
  rw [scen1H1_def] at hx
  norm_num at hx

private lemma scen1H2_cbf_witness {x : Fin 2 → ℝ} (hx : 0 ≤ scen1H1 x) :
    ∃ u : Fin 2 → ℝ, fderiv ℝ scen1H2 x (scen1Sys.field u x) + scen1Alpha (scen1H2 x) ≥ 0 := by
  rcases hx.lt_or_eq with hpos | heq
  · refine ⟨0, ?_⟩
    rw [scen1Sys_field, map_zero, zero_add, scen1Alpha_apply, scen1H2_def]
    exact mul_nonneg (by positivity) hpos.le
  · refine ⟨fun i ↦ if i = 0 then x 0 - 2 else x 1, ?_⟩
    rw [scen1Sys_field, fderiv_scen1H2_of_eq_zero heq.symm, smul_apply, smul_eq_mul,
      fderiv_scen1H1_apply, scen1Alpha_apply, scen1H2_def, ← heq, mul_zero, add_zero]
    simp only [↓reduceIte, one_ne_zero]
    have hrad : (x 0 - 2) ^ 2 + (x 1) ^ 2 = 1 := by
      have h1 := heq.symm; rw [scen1H1_def] at h1; linarith
    have hmul : 2 * (x 0 - 2) * (x 0 - 2) + 2 * x 1 * x 1 = 2 := by
      calc 2 * (x 0 - 2) * (x 0 - 2) + 2 * x 1 * x 1
        _ = 2 * ((x 0 - 2) ^ 2 + (x 1) ^ 2) := by ring
        _ = 2 := by rw [hrad]; ring
    rw [hmul]
    linarith [scen1Weight_ge_one x]

/-- Certification that `scen1H1` is a valid control barrier function for `scen1Sys`. -/
theorem scen1H1_isCBF : IsControlBarrierFunction scen1Sys {x | 0 ≤ scen1H1 x} scen1H1 := by
  rw [isControlBarrierFunction_iff]
  have hfr := (frontier_nonneg_eq_zero_and_fderiv_ne_zero scen1H1_contDiff fun x hx0 ↦
    scen1H1_fderiv_ne_zero_of_ne (scen1H1_ne_center_of_nonneg (le_of_eq hx0.symm))).1
  refine ⟨scen1H1_contDiff, rfl, hfr, scen1Alpha, isExtendedClassKInf_id, fun x hx ↦ ?_⟩
  refine ⟨fun i ↦ if i = 0 then x 0 - 2 else x 1, ?_⟩
  rw [scen1Sys_field, fderiv_scen1H1_apply, scen1Alpha_apply, scen1H1_def]
  simp only [↓reduceIte, one_ne_zero]
  have h1 : 0 ≤ (x 0 - 2) ^ 2 + (x 1) ^ 2 - 1 := hx
  linarith

/-- Certification that the scaled barrier function `scen1H2` is a valid control barrier function
for `scen1Sys`. -/
theorem scen1H2_isCBF : IsControlBarrierFunction scen1Sys {x | 0 ≤ scen1H2 x} scen1H2 := by
  rw [isControlBarrierFunction_iff]
  have hfr := (frontier_nonneg_eq_zero_and_fderiv_ne_zero scen1H2_contDiff fun x hx0 ↦ by
    have hw : 0 < scen1Weight x := scen1Weight_pos x
    have hx1 : scen1H1 x = 0 := (mul_eq_zero.mp hx0).resolve_left hw.ne'
    rw [fderiv_scen1H2_of_eq_zero hx1]
    exact smul_ne_zero hw.ne'
      (scen1H1_fderiv_ne_zero_of_ne (scen1H1_ne_center_of_nonneg hx1.ge))).1
  refine ⟨scen1H2_contDiff, rfl, hfr, scen1Alpha, isExtendedClassKInf_id, fun x hx ↦ ?_⟩
  exact scen1H2_cbf_witness (nonneg_of_mul_nonneg_right hx (by positivity))

/-- Non-degeneracy of boundary gradients, safe-set nonemptiness, and interiority of the origin
for `scen1H1`. -/
theorem scen1H1_assumption1 : SatisfiesAssumption1 (fun _ : Fin 1 ↦ scen1H1) := by
  rw [satisfiesAssumption1_iff]
  have hfr := frontier_nonneg_eq_zero_and_fderiv_ne_zero scen1H1_contDiff fun x hx0 ↦
    scen1H1_fderiv_ne_zero_of_ne (scen1H1_ne_center_of_nonneg (le_of_eq hx0.symm))
  refine ⟨fun _ x hx ↦ hfr.2 x hx, ⟨0, ?_⟩, ?_⟩
  · rw [mem_cbfSafeSet_iff, fin1_forall_iff, scen1H1_def]; norm_num
  · refine zero_mem_interior_cbfSafeSet (fun _ ↦ scen1H1_contDiff.continuous) ?_
    rw [fin1_forall_iff, scen1H1_def]; norm_num

/-- Non-degeneracy of boundary gradients, safe-set nonemptiness, and interiority of the origin
for the scaled barrier function `scen1H2`. -/
theorem scen1H2_assumption1 : SatisfiesAssumption1 (fun _ : Fin 1 ↦ scen1H2) := by
  rw [satisfiesAssumption1_iff]
  have hfr := frontier_nonneg_eq_zero_and_fderiv_ne_zero scen1H2_contDiff fun x hx0 ↦ by
    have hw : 0 < scen1Weight x := scen1Weight_pos x
    have hx1 : scen1H1 x = 0 := (mul_eq_zero.mp hx0).resolve_left hw.ne'
    rw [fderiv_scen1H2_of_eq_zero hx1]
    exact smul_ne_zero hw.ne' (scen1H1_fderiv_ne_zero_of_ne (scen1H1_ne_center_of_nonneg hx1.ge))
  refine ⟨fun _ x hx ↦ hfr.2 x hx, ⟨0, ?_⟩, ?_⟩
  · rw [mem_cbfSafeSet_iff, fin1_forall_iff, scen1H2_def, scen1H1_def]; norm_num
  · refine zero_mem_interior_cbfSafeSet (fun _ ↦ scen1H2_contDiff.continuous) ?_
    rw [fin1_forall_iff, scen1H2_def, scen1H1_def]; norm_num

/-- Equivalence of the safe sets defined by `scen1H2` and `scen1H1`. -/
theorem scen1_safeSet_eq :
    cbfSafeSet (fun _ : Fin 1 ↦ scen1H2) = cbfSafeSet (fun _ : Fin 1 ↦ scen1H1) := by
  ext x
  simp only [mem_cbfSafeSet_iff, forall_const, scen1H2_def]
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h (by positivity),
    fun h ↦ mul_nonneg (by positivity) h⟩

private lemma scen1H1_cbf_eval (x θ : Fin 2 → ℝ) :
    fderiv ℝ scen1H1 x (scen1Sys.field (scen1Kappa x + θ) x) + scen1Alpha (scen1H1 x) =
      2 * (x 0 - 2) * θ 0 + 2 * x 1 * θ 1 - ((x 0) ^ 2 + 9 * (x 1) ^ 2 - 3) := by
  rw [scen1Sys_field, fderiv_scen1H1_apply, scen1Alpha_apply, scen1H1_def]
  simp only [Pi.add_apply, scen1Kappa_apply_zero, scen1Kappa_apply_one]
  ring

private lemma scen1H1_mem_feasibleSet_iff (x : Fin 2 → ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ cbfFeasibleSet scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id) Fin.elim0 x ↔
      (x 0) ^ 2 + 9 * (x 1) ^ 2 - 3 ≤ 2 * (x 0 - 2) * θ.ofLp 0 + 2 * x 1 * θ.ofLp 1 := by
  rw [mem_cbfFeasibleSet_iff, fin1_forall_iff]
  constructor
  · intro ⟨_, h0⟩
    change fderiv ℝ scen1H1 x (scen1Sys.field (scen1Kappa x + θ.ofLp) x) +
      scen1Alpha (scen1H1 x) ≥ 0 at h0
    rw [scen1H1_cbf_eval] at h0
    linarith
  · intro hle
    refine ⟨fun j ↦ Fin.elim0 j, ?_⟩
    change fderiv ℝ scen1H1 x (scen1Sys.field (scen1Kappa x + θ.ofLp) x) +
      scen1Alpha (scen1H1 x) ≥ 0
    rw [scen1H1_cbf_eval]
    linarith

/-- Closed-form analytical expression for the single-integrator circular-obstacle safety filter. -/
def scen1FilterClosedForm (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let ψ := (x 0) ^ 2 + 9 * (x 1) ^ 2 - 3
  let den := 4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2)
  if ψ ≤ 0 then 0 else fun i ↦ (ψ / den) * (if i = 0 then 2 * (x 0 - 2) else 2 * x 1)

/-- Definitional unfolding of `scen1FilterClosedForm`. -/
theorem scen1FilterClosedForm_def (x : Fin 2 → ℝ) :
    scen1FilterClosedForm x =
      let ψ := (x 0) ^ 2 + 9 * (x 1) ^ 2 - 3
      let den := 4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2)
      if ψ ≤ 0 then 0 else fun i ↦ (ψ / den) * (if i = 0 then 2 * (x 0 - 2) else 2 * x 1) := by
  rfl

/-- Exact closed-form evaluation of `cbfFilter` for `scen1H1` at every state `x ≠ ![2, 0]`. -/
theorem scen1_cbfFilter_eq_closedForm_of_ne {x : Fin 2 → ℝ} (hx : x ≠ ![2, 0]) :
    cbfFilter scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id) Fin.elim0 x =
      scen1FilterClosedForm x := by
  have hconv : Convex ℝ
      (cbfFeasibleSet scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id) Fin.elim0 x) :=
    convex_cbfFeasibleSet _ _ _ _ _ x fun j ↦ Fin.elim0 j
  let ψ : ℝ := (x 0) ^ 2 + 9 * (x 1) ^ 2 - 3
  let den : ℝ := 4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2)
  rw [scen1FilterClosedForm_def]
  dsimp only
  split_ifs with hψ
  · refine cbfFilter_eq_of_min_half_norm_sq _ _ _ _ _ x hconv (θ := 0) ?_ ?_
    · rw [scen1H1_mem_feasibleSet_iff]
      simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero]
      exact hψ
    · intro w _
      rw [norm_zero]
      simp only [zero_pow two_ne_zero, mul_zero]
      positivity
  · push Not at hψ
    have hrad_pos : 0 < (x 0 - 2) ^ 2 + (x 1) ^ 2 := by
      refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun heq ↦ hx ?_
      have hx0 : x 0 = 2 := by nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1)]
      rw [fin2_ext_iff]
      exact ⟨hx0, hx1⟩
    have hden_pos : 0 < den := by dsimp only [den]; linarith
    let v : Fin 2 → ℝ := fun i ↦ (ψ / den) * (if i = 0 then 2 * (x 0 - 2) else 2 * x 1)
    let θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v
    change cbfFilter scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id) Fin.elim0 x =
      θStar.ofLp
    refine cbfFilter_eq_of_min_half_norm_sq _ _ _ _ _ x hconv (θ := θStar) ?_ ?_
    · rw [scen1H1_mem_feasibleSet_iff]
      have hv0 : θStar.ofLp 0 = (ψ / den) * (2 * (x 0 - 2)) := rfl
      have hv1 : θStar.ofLp 1 = (ψ / den) * (2 * x 1) := rfl
      rw [hv0, hv1]
      have hlin : 2 * (x 0 - 2) * ((ψ / den) * (2 * (x 0 - 2))) +
          2 * x 1 * ((ψ / den) * (2 * x 1)) = (ψ / den) * den := by
        dsimp only [den]; ring
      rw [hlin, div_mul_cancel₀ ψ hden_pos.ne']
    · intro w hw
      have hw_ineq := (scen1H1_mem_feasibleSet_iff x w).mp hw
      have hsq_ineq : ψ ^ 2 ≤ (2 * (x 0 - 2) * w.ofLp 0 + 2 * x 1 * w.ofLp 1) ^ 2 :=
        pow_le_pow_left₀ hψ.le hw_ineq 2
      have hnorm_w : ‖w‖ ^ 2 = (w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have hcs : (2 * (x 0 - 2) * w.ofLp 0 + 2 * x 1 * w.ofLp 1) ^ 2 ≤ den * ‖w‖ ^ 2 := by
        rw [hnorm_w]; dsimp only [den]
        nlinarith [sq_nonneg (2 * (x 0 - 2) * w.ofLp 1 - 2 * x 1 * w.ofLp 0)]
      have hnorm_star : ‖θStar‖ ^ 2 = ψ ^ 2 / den := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hv0 : θStar.ofLp 0 = (ψ / den) * (2 * (x 0 - 2)) := rfl
        have hv1 : θStar.ofLp 1 = (ψ / den) * (2 * x 1) := rfl
        simp only [Real.norm_eq_abs, sq_abs, hv0, hv1]
        field_simp [hden_pos.ne']
        dsimp only [den]
        ring
      rw [hnorm_star]
      have hdiv : ψ ^ 2 / den ≤ ‖w‖ ^ 2 := (div_le_iff₀ hden_pos).mpr (by linarith)
      linarith

/-- Exact closed-form evaluation of `cbfFilter` for `scen1H1` on its safe set. -/
theorem scen1_cbfFilter_eq_closedForm {x : Fin 2 → ℝ}
    (hx : x ∈ cbfSafeSet (fun _ : Fin 1 ↦ scen1H1)) :
    cbfFilter scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id) Fin.elim0 x =
      scen1FilterClosedForm x :=
  scen1_cbfFilter_eq_closedForm_of_ne
    (scen1H1_ne_center_of_nonneg (mem_cbfSafeSet_iff.mp hx 0))

/-- Right-side undesirable equilibrium $[3, 0]^\top$ on the circular obstacle boundary. -/
def scen1EqRight : Fin 2 → ℝ := ![3, 0]

/-- Upper undesirable equilibrium $[\frac{5}{2}, \frac{\sqrt{3}}{2}]^\top$ on the circular
obstacle boundary. -/
def scen1EqUpper : Fin 2 → ℝ := ![5 / 2, Real.sqrt 3 / 2]

/-- Lower undesirable equilibrium $[\frac{5}{2}, -\frac{\sqrt{3}}{2}]^\top$ on the circular
obstacle boundary. -/
def scen1EqLower : Fin 2 → ℝ := ![5 / 2, -(Real.sqrt 3 / 2)]

/-- Definitional unfolding of `scen1EqRight`. -/
theorem scen1EqRight_def : scen1EqRight = ![3, 0] := by rfl

/-- Definitional unfolding of `scen1EqUpper`. -/
theorem scen1EqUpper_def : scen1EqUpper = ![5 / 2, Real.sqrt 3 / 2] := by rfl

/-- Definitional unfolding of `scen1EqLower`. -/
theorem scen1EqLower_def : scen1EqLower = ![5 / 2, -(Real.sqrt 3 / 2)] := by rfl

@[simp, grind =] theorem scen1EqRight_zero : scen1EqRight 0 = 3 := by rfl
@[simp, grind =] theorem scen1EqRight_one : scen1EqRight 1 = 0 := by rfl
@[simp, grind =] theorem scen1EqUpper_zero : scen1EqUpper 0 = 5 / 2 := by rfl
@[simp, grind =] theorem scen1EqUpper_one : scen1EqUpper 1 = Real.sqrt 3 / 2 := by rfl
@[simp, grind =] theorem scen1EqLower_zero : scen1EqLower 0 = 5 / 2 := by rfl
@[simp, grind =] theorem scen1EqLower_one : scen1EqLower 1 = -(Real.sqrt 3 / 2) := by rfl

private lemma scen1Eq_mem_boundary :
    scen1H1 scen1EqRight = 0 ∧ scen1H1 scen1EqUpper = 0 ∧ scen1H1 scen1EqLower = 0 := by
  have hsqrt : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [scen1H1_def, scen1EqRight_zero, scen1EqRight_one]; norm_num
  · rw [scen1H1_def, scen1EqUpper_zero, scen1EqUpper_one]; linarith
  · rw [scen1H1_def, scen1EqLower_zero, scen1EqLower_one, neg_sq]; linarith

private lemma scen1Eq_half_isUndesirable (y : ℝ) (hy : y ^ 2 = 3 / 4) :
    IsUndesirableEquilibrium scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id)
      Fin.elim0 ![5 / 2, y] := by
  have hne : (![5 / 2, y] : Fin 2 → ℝ) ≠ ![2, 0] := fun h ↦ by
    have h0 := congrFun h 0; simp only [Matrix.cons_val_zero] at h0; norm_num at h0
  rw [isUndesirableEquilibrium_iff, filteredField_apply, scen1Sys_nominalField,
    scen1Sys_inputMatrix, Matrix.one_mulVec, scen1_cbfFilter_eq_closedForm_of_ne hne,
    scen1FilterClosedForm_def, fin2_ext_iff]
  have h0_val : (![5 / 2, y] : Fin 2 → ℝ) 0 = 5 / 2 := rfl
  have h1_val : (![5 / 2, y] : Fin 2 → ℝ) 1 = y := rfl
  have hψ_not :
      ¬ ((![5 / 2, y] : Fin 2 → ℝ) 0 ^ 2 + 9 * (![5 / 2, y] : Fin 2 → ℝ) 1 ^ 2 - 3 ≤ 0) := by
    rw [h0_val, h1_val]; linarith
  have hden_eq :
      4 * (((![5 / 2, y] : Fin 2 → ℝ) 0 - 2) ^ 2 + (![5 / 2, y] : Fin 2 → ℝ) 1 ^ 2) = 4 := by
    rw [h0_val, h1_val]; linarith
  have hψ_eq :
      (![5 / 2, y] : Fin 2 → ℝ) 0 ^ 2 + 9 * (![5 / 2, y] : Fin 2 → ℝ) 1 ^ 2 - 3 = 10 := by
    rw [h0_val, h1_val]; linarith
  refine ⟨⟨?_, ?_⟩, fun h0 ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.zero_apply, scen1Kappa_apply_zero]
    rw [ite_eq_right hψ_not, hψ_eq, hden_eq, h0_val]; norm_num
  · simp only [Pi.add_apply, Pi.zero_apply, scen1Kappa_apply_one]
    rw [ite_eq_right hψ_not, hψ_eq, hden_eq, h1_val]; simp only [one_ne_zero, ↓reduceIte]; ring
  · have h0' := congrFun h0 0; rw [scen1Kappa_apply_zero, h0_val] at h0'; norm_num at h0'

private lemma scen1Eq_isUndesirable :
    IsUndesirableEquilibrium scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id)
      Fin.elim0 scen1EqRight ∧
    IsUndesirableEquilibrium scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id)
      Fin.elim0 scen1EqUpper ∧
    IsUndesirableEquilibrium scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id)
      Fin.elim0 scen1EqLower := by
  have hsqrt : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, scen1Eq_half_isUndesirable (Real.sqrt 3 / 2) hsqrt,
    scen1Eq_half_isUndesirable (-(Real.sqrt 3 / 2)) (by rw [neg_sq]; exact hsqrt)⟩
  have hne : scen1EqRight ≠ ![2, 0] := fun h ↦ by
    have h0 := congrFun h 0; rw [scen1EqRight_zero] at h0; norm_num at h0
  rw [isUndesirableEquilibrium_iff, filteredField_apply, scen1Sys_nominalField,
    scen1Sys_inputMatrix, Matrix.one_mulVec, scen1_cbfFilter_eq_closedForm_of_ne hne,
    scen1FilterClosedForm_def, fin2_ext_iff]
  refine ⟨⟨?_, ?_⟩, fun h0 ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.zero_apply, scen1Kappa_apply_zero, scen1EqRight_zero,
      scen1EqRight_one]; norm_num
  · simp only [Pi.add_apply, Pi.zero_apply, scen1Kappa_apply_one, scen1EqRight_zero,
      scen1EqRight_one]; norm_num
  · have h0' := congrFun h0 0
    rw [scen1Kappa_apply_zero, scen1EqRight_zero] at h0'; norm_num at h0'

/-- Exact characterization of all undesirable equilibria of the `scen1H1` safety filter on its
safe set as the three boundary points `scen1EqRight`, `scen1EqUpper`, and `scen1EqLower`. -/
theorem scen1_undesirableEquilibrium_iff {x : Fin 2 → ℝ}
    (hx : x ∈ cbfSafeSet (fun _ : Fin 1 ↦ scen1H1)) :
    IsUndesirableEquilibrium scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id)
      Fin.elim0 x ↔
      x = scen1EqRight ∨ x = scen1EqUpper ∨ x = scen1EqLower := by
  constructor
  · intro hunde
    have hx_ne : x ≠ ![2, 0] := scen1H1_ne_center_of_nonneg (mem_cbfSafeSet_iff.mp hx 0)
    have hrad_pos : 0 < (x 0 - 2) ^ 2 + (x 1) ^ 2 := by
      refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun heq ↦ hx_ne ?_
      have hx0 : x 0 = 2 := by nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1)]
      rw [fin2_ext_iff]; exact ⟨hx0, hx1⟩
    rw [isUndesirableEquilibrium_iff, filteredField_apply, scen1Sys_nominalField,
      scen1Sys_inputMatrix, Matrix.one_mulVec, scen1_cbfFilter_eq_closedForm hx,
      scen1FilterClosedForm_def] at hunde
    obtain ⟨heq0, hnom⟩ := hunde
    by_cases hψ : (x 0) ^ 2 + 9 * (x 1) ^ 2 - 3 ≤ 0
    · rw [ite_eq_left hψ, add_zero] at heq0
      exact False.elim (hnom heq0)
    · rw [ite_eq_right hψ] at heq0
      push Not at hψ
      let ψ : ℝ := (x 0) ^ 2 + 9 * (x 1) ^ 2 - 3
      let den : ℝ := 4 * ((x 0 - 2) ^ 2 + (x 1) ^ 2)
      have hden_pos : 0 < den := by dsimp only [den]; linarith
      have hc0 : -x 0 + (ψ / den) * (2 * (x 0 - 2)) = 0 := by
        simpa [scen1Kappa_apply_zero, ψ, den] using congrFun heq0 0
      have hc1 : -5 * x 1 + (ψ / den) * (2 * x 1) = 0 := by
        simpa [scen1Kappa_apply_one, ψ, den] using congrFun heq0 1
      have hmul0 : 2 * (x 0 - 2) * ψ = den * x 0 := by
        have := congrArg (· * den) hc0
        have h1 : (-x 0 + ψ / den * (2 * (x 0 - 2))) * den =
            -x 0 * den + ψ * (2 * (x 0 - 2)) := by field_simp [hden_pos.ne']
        linarith
      have hmul1 : x 1 * (2 * ψ - 5 * den) = 0 := by
        have := congrArg (· * den) hc1
        have h1 : (-5 * x 1 + ψ / den * (2 * x 1)) * den =
            -5 * x 1 * den + ψ * (2 * x 1) := by field_simp [hden_pos.ne']
        linarith
      rcases mul_eq_zero.mp hmul1 with hx1 | hratio
      · left
        have hx0_ne2 : x 0 - 2 ≠ 0 := by
          intro h2
          have : x 0 = 2 := by linarith
          rw [this, hx1] at hrad_pos
          norm_num at hrad_pos
        have hquad : (x 0 - 2) * ((x 0 - 1) * (x 0 - 3)) = 0 := by
          dsimp only [ψ, den] at hmul0; rw [hx1] at hmul0; nlinarith
        rcases mul_eq_zero.mp hquad with h2 | h13
        · exact False.elim (hx0_ne2 h2)
        · rcases mul_eq_zero.mp h13 with h1 | h3
          · exfalso
            have hx0 : x 0 = 1 := by linarith
            have hψ_neg : ψ < 0 := by dsimp only [ψ]; rw [hx0, hx1]; norm_num
            linarith [show 0 < ψ from hψ]
          · rw [fin2_ext_iff, scen1EqRight_zero, scen1EqRight_one]
            exact ⟨by linarith, hx1⟩
      · right
        have hx0 : x 0 = 5 / 2 := by nlinarith
        have hx1_sq : (x 1) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]
          dsimp only [ψ, den] at hratio; rw [hx0] at hratio; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx1_sq with hx1 | hx1
        · left; rw [fin2_ext_iff, scen1EqUpper_zero, scen1EqUpper_one]; exact ⟨hx0, hx1⟩
        · right; rw [fin2_ext_iff, scen1EqLower_zero, scen1EqLower_one]; exact ⟨hx0, hx1⟩
  · rintro (rfl | rfl | rfl)
    · exact scen1Eq_isUndesirable.1
    · exact scen1Eq_isUndesirable.2.1
    · exact scen1Eq_isUndesirable.2.2

/-- Every undesirable equilibrium of the scaled `scen1H2` safety filter inside the safe set lies
on the circular obstacle boundary `{x | scen1H1 x = 0}`. -/
theorem scen1H2_undesirableEquilibrium_mem_boundary {x : Fin 2 → ℝ}
    (hx : x ∈ cbfSafeSet (fun _ : Fin 1 ↦ scen1H2))
    (hunde : IsUndesirableEquilibrium scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H2) (fun _ ↦ id)
      Fin.elim0 x) :
    scen1H1 x = 0 := by
  have hx1 : 0 ≤ scen1H1 x := mem_cbfSafeSet_iff.mp (scen1_safeSet_eq ▸ hx) 0
  refine by_contra fun hne0 ↦ ?_
  have hpos1 : 0 < scen1H1 x := lt_of_le_of_ne hx1 (Ne.symm hne0)
  have hpos2 : 0 < scen1H2 x := mul_pos (by positivity) hpos1
  let vStar : Fin 2 → ℝ :=
    cbfFilter scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H2) (fun _ ↦ id) Fin.elim0 x
  obtain ⟨hfilt, hnom⟩ := isUndesirableEquilibrium_iff.mp hunde
  rw [filteredField_apply, scen1Sys_nominalField, scen1Sys_inputMatrix, Matrix.one_mulVec]
    at hfilt
  have hvStar_eq : vStar = -scen1Kappa x := eq_neg_of_add_eq_zero_right hfilt
  have hvStar_ne : vStar ≠ 0 := by
    rw [hvStar_eq, neg_ne_zero]; rwa [scen1Sys_nominalField] at hnom
  obtain ⟨u₀, hu₀⟩ := scen1H2_cbf_witness hx1
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (u₀ - scen1Kappa x)
  have hfeas₀ : θ₀ ∈
      cbfFeasibleSet scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H2) (fun _ ↦ id) Fin.elim0 x := by
    rw [mem_cbfFeasibleSet_iff, fin1_forall_iff]
    refine ⟨fun j ↦ Fin.elim0 j, ?_⟩
    have hsum : scen1Kappa x + θ₀.ofLp = u₀ := by
      change scen1Kappa x + (u₀ - scen1Kappa x) = u₀; abel
    change fderiv ℝ scen1H2 x (scen1Sys.field (scen1Kappa x + θ₀.ofLp) x) +
      scen1Alpha (scen1H2 x) ≥ 0
    rw [hsum]
    exact hu₀
  have hconv : Convex ℝ
      (cbfFeasibleSet scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H2) (fun _ ↦ id) Fin.elim0 x) :=
    convex_cbfFeasibleSet _ _ _ _ _ x fun j ↦ Fin.elim0 j
  have hcl : IsClosed
      (cbfFeasibleSet scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H2) (fun _ ↦ id) Fin.elim0 x) :=
    isClosed_cbfFeasibleSet _ _ _ _ _ x fun j ↦ Fin.elim0 j
  have hmin := cbfFilter_half_norm_sq_le _ _ _ _ _ x ⟨θ₀, hfeas₀⟩ hconv hcl
  let D : ℝ := fderiv ℝ scen1H2 x vStar
  let M : ℝ := |D| + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min (1 / 2 : ℝ) (scen1H2 x / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hpos2 (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_bound : δ ≤ scen1H2 x / (2 * M) := min_le_right _ _
  let s : ℝ := 1 - δ
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_lt_one : s < 1 := by dsimp only [s]; linarith
  let θs : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (s • vStar)
  have hθs_feas : θs ∈
      cbfFeasibleSet scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H2) (fun _ ↦ id) Fin.elim0 x := by
    rw [mem_cbfFeasibleSet_iff, fin1_forall_iff]
    refine ⟨fun j ↦ Fin.elim0 j, ?_⟩
    have hact : scen1Kappa x + θs.ofLp = (-δ) • vStar := by
      change scen1Kappa x + s • vStar = (-δ) • vStar
      rw [hvStar_eq]
      ext j
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, s]
      ring
    rw [scen1Sys_field, hact, map_smul, smul_eq_mul, id_eq]
    have hD_le : δ * D ≤ scen1H2 x / 2 := by
      calc δ * D ≤ δ * |D| := mul_le_mul_of_nonneg_left (le_abs_self D) hδ_pos.le
        _ ≤ (scen1H2 x / (2 * M)) * M := mul_le_mul hδ_le_bound (by dsimp only [M]; linarith)
            (abs_nonneg D) (div_nonneg hpos2.le (by positivity))
        _ = scen1H2 x / 2 := by field_simp [hM.ne']
    linarith
  have hle : (1 / 2 : ℝ) * ‖WithLp.toLp 2 vStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖θs‖ ^ 2 :=
    hmin θs hθs_feas
  have hθs_eq : θs = s • WithLp.toLp 2 vStar := rfl
  have hnorm_s : ‖θs‖ = s * ‖WithLp.toLp 2 vStar‖ := by
    rw [hθs_eq, norm_smul, Real.norm_of_nonneg hs_pos.le]
  have hnorm_pos : 0 < ‖WithLp.toLp 2 vStar‖ := by
    rw [norm_pos_iff]
    intro h0
    exact hvStar_ne (congrArg WithLp.ofLp h0)
  rw [hnorm_s, mul_pow] at hle
  have hsq_pos : 0 < ‖WithLp.toLp 2 vStar‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  nlinarith

/-- Agreement of the safety filters for `scen1H2` and `scen1H1` at every point on the circular
obstacle boundary `{x | scen1H1 x = 0}`. -/
theorem scen1H2_cbfFilter_eq_of_boundary {x : Fin 2 → ℝ} (hx : scen1H1 x = 0) :
    cbfFilter scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H2) (fun _ ↦ id) Fin.elim0 x =
      cbfFilter scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id) Fin.elim0 x := by
  have hw : 0 < scen1Weight x := scen1Weight_pos x
  have hfeas_eq :
      cbfFeasibleSet scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H2) (fun _ ↦ id) Fin.elim0 x =
        cbfFeasibleSet scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id) Fin.elim0 x := by
    ext θ
    simp only [mem_cbfFeasibleSet_iff, fin1_forall_iff, and_congr_right_iff]
    intro _
    change (fderiv ℝ scen1H2 x (scen1Sys.field (scen1Kappa x + θ.ofLp) x) +
      scen1Alpha (scen1H2 x) ≥ 0) ↔
      (fderiv ℝ scen1H1 x (scen1Sys.field (scen1Kappa x + θ.ofLp) x) +
        scen1Alpha (scen1H1 x) ≥ 0)
    rw [fderiv_scen1H2_of_eq_zero hx, smul_apply, smul_eq_mul, scen1Alpha_apply,
      scen1Alpha_apply, scen1H2_def, hx, mul_zero, add_zero, add_zero]
    exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h hw, fun h ↦ mul_nonneg hw.le h⟩
  let u₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then x 0 - 2 else x 1
  have hu₁ : fderiv ℝ scen1H1 x (scen1Sys.field u₁ x) + scen1Alpha (scen1H1 x) ≥ 0 := by
    rw [scen1Sys_field, fderiv_scen1H1_apply, scen1Alpha_apply, hx, add_zero]
    simp only [u₁, ↓reduceIte, one_ne_zero]
    have h1 := hx; rw [scen1H1_def] at h1; linarith
  let θ₁_cand : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (u₁ - scen1Kappa x)
  have hne1 :
      (cbfFeasibleSet scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1)
        (fun _ ↦ id) Fin.elim0 x).Nonempty := by
    refine ⟨θ₁_cand, ?_⟩
    rw [mem_cbfFeasibleSet_iff, fin1_forall_iff]
    refine ⟨fun j ↦ Fin.elim0 j, ?_⟩
    have hsum : scen1Kappa x + θ₁_cand.ofLp = u₁ := by
      change scen1Kappa x + (u₁ - scen1Kappa x) = u₁; abel
    change fderiv ℝ scen1H1 x (scen1Sys.field (scen1Kappa x + θ₁_cand.ofLp) x) +
      scen1Alpha (scen1H1 x) ≥ 0
    rw [hsum]
    exact hu₁
  have hconv1 := convex_cbfFeasibleSet scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1)
    (fun _ ↦ id) Fin.elim0 x fun j ↦ Fin.elim0 j
  have hcl1 := isClosed_cbfFeasibleSet scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1)
    (fun _ ↦ id) Fin.elim0 x fun j ↦ Fin.elim0 j
  have hconv2 := convex_cbfFeasibleSet scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H2)
    (fun _ ↦ id) Fin.elim0 x fun j ↦ Fin.elim0 j
  exact cbfFilter_eq_of_min_half_norm_sq _ _ _ _ _ x hconv2
    (by rw [hfeas_eq]; exact cbfFilter_mem_feasibleSet _ _ _ _ _ x hne1)
    (fun θ hθ ↦ cbfFilter_half_norm_sq_le _ _ _ _ _ x hne1 hconv1 hcl1 θ (hfeas_eq ▸ hθ))

/-- Exact characterization of all undesirable equilibria of the scaled `scen1H2` safety filter on
its safe set as `scen1EqRight`, `scen1EqUpper`, and `scen1EqLower`. -/
theorem scen1H2_undesirableEquilibrium_iff {x : Fin 2 → ℝ}
    (hx : x ∈ cbfSafeSet (fun _ : Fin 1 ↦ scen1H2)) :
    IsUndesirableEquilibrium scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H2) (fun _ ↦ id)
      Fin.elim0 x ↔
      x = scen1EqRight ∨ x = scen1EqUpper ∨ x = scen1EqLower := by
  have hx1 : x ∈ cbfSafeSet (fun _ : Fin 1 ↦ scen1H1) := scen1_safeSet_eq ▸ hx
  constructor
  · intro hunde
    have hbnd : scen1H1 x = 0 := scen1H2_undesirableEquilibrium_mem_boundary hx hunde
    rw [← scen1_undesirableEquilibrium_iff hx1]
    rw [isUndesirableEquilibrium_iff, filteredField_apply, scen1H2_cbfFilter_eq_of_boundary hbnd,
      ← filteredField_apply] at hunde
    exact isUndesirableEquilibrium_iff.mpr hunde
  · intro hpts
    have hunde1 : IsUndesirableEquilibrium scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1)
        (fun _ ↦ id) Fin.elim0 x :=
      (scen1_undesirableEquilibrium_iff hx1).mpr hpts
    have hbnd : scen1H1 x = 0 := by
      rcases hpts with rfl | rfl | rfl
      · exact scen1Eq_mem_boundary.1
      · exact scen1Eq_mem_boundary.2.1
      · exact scen1Eq_mem_boundary.2.2
    rw [isUndesirableEquilibrium_iff, filteredField_apply, scen1H2_cbfFilter_eq_of_boundary hbnd,
      ← filteredField_apply]
    exact isUndesirableEquilibrium_iff.mp hunde1

/-- Forward invariance of the circular-obstacle safe set under the `scen1H1` safety-filtered
dynamics on `ℝ² \ {[2, 0]ᵀ}`. -/
theorem scen1H1_isForwardInvariantOn :
    ODE.IsForwardInvariantOn
      (filteredField scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H1) (fun _ ↦ id) Fin.elim0)
      {x : Fin 2 → ℝ | x ≠ ![2, 0]} (cbfSafeSet (fun _ : Fin 1 ↦ scen1H1)) := by
  refine isForwardInvariantOn_cbfSafeSet _ _ _ _ _ _ (fun _ ↦ scen1H1_contDiff)
    (fun _ ↦ isExtendedClassKInf_id) fun z hz ↦ ?_
  have hrad_pos : 0 < (z 0 - 2) ^ 2 + (z 1) ^ 2 := by
    refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun heq ↦ hz ?_
    have hz0 : z 0 = 2 := by nlinarith [sq_nonneg (z 0 - 2), sq_nonneg (z 1)]
    have hz1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0 - 2), sq_nonneg (z 1)]
    rw [fin2_ext_iff]; exact ⟨hz0, hz1⟩
  let ψ : ℝ := (z 0) ^ 2 + 9 * (z 1) ^ 2 - 3
  let r : ℝ := (z 0 - 2) ^ 2 + (z 1) ^ 2
  let θ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i ↦ (ψ / (2 * r)) * (if i = 0 then z 0 - 2 else z 1))
  refine ⟨θ, ?_⟩
  rw [scen1H1_mem_feasibleSet_iff]
  have hv0 : θ.ofLp 0 = (ψ / (2 * r)) * (z 0 - 2) := rfl
  have hv1 : θ.ofLp 1 = (ψ / (2 * r)) * z 1 := rfl
  rw [hv0, hv1]
  have hlin : 2 * (z 0 - 2) * ((ψ / (2 * r)) * (z 0 - 2)) +
      2 * z 1 * ((ψ / (2 * r)) * z 1) = (ψ / (2 * r)) * (2 * r) := by
    dsimp only [r]; ring
  rw [hlin, div_mul_cancel₀ ψ (by linarith)]

private lemma fderiv_scen1H2_apply (x v : Fin 2 → ℝ) :
    fderiv ℝ scen1H2 x v =
      (2 * (x 0 - 5) * v 0 + 2 * (x 1 - 1) * v 1) * scen1H1 x +
        scen1Weight x * (2 * (x 0 - 2) * v 0 + 2 * x 1 * v 1) := by
  have hw := hasFDerivAt_planarQuad 5 1 1 x
  have hh1 := hasFDerivAt_planarQuad 2 0 (-1) x
  have heq : scen1H2 =
      (fun z : Fin 2 → ℝ ↦ (z 0 - 5) ^ 2 + (z 1 - 1) ^ 2 + 1) *
        (fun z : Fin 2 → ℝ ↦ (z 0 - 2) ^ 2 + (z 1 - 0) ^ 2 + (-1)) := by
    ext z; rw [Pi.mul_apply, scen1H2_def, scen1H1_def]; ring
  rw [heq, (hw.mul hh1).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    scen1H1_def, scen1Weight_def]
  ring

private lemma scen1H2_fderiv_ne_zero_of_mem_safeSet {x : Fin 2 → ℝ}
    (hx : x ∈ cbfSafeSet (fun _ : Fin 1 ↦ scen1H2)) : fderiv ℝ scen1H2 x ≠ 0 := by
  have hx1 : 0 ≤ scen1H1 x := mem_cbfSafeSet_iff.mp (scen1_safeSet_eq ▸ hx) 0
  have hw1 : 1 ≤ scen1Weight x := scen1Weight_ge_one x
  have hsum_pos : 0 < scen1H1 x + scen1Weight x := by linarith
  intro h0
  have he0 := DFunLike.congr_fun h0 ![1, 0]
  have he1 := DFunLike.congr_fun h0 ![0, 1]
  rw [zero_apply, fderiv_scen1H2_apply] at he0 he1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    add_zero, zero_add] at he0 he1
  have hrel0 : (scen1H1 x + scen1Weight x) * (x 0 - 2) = 3 * scen1H1 x := by linarith
  have hrel1 : (scen1H1 x + scen1Weight x) * x 1 = scen1H1 x := by linarith
  have hcoord : x 0 - 2 = 3 * x 1 := by
    have hprod : (scen1H1 x + scen1Weight x) * (x 0 - 2 - 3 * x 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hsum_pos.ne')
  have hx0 : x 0 = 3 * x 1 + 2 := by linarith
  have ht_nonneg : 0 ≤ x 1 := nonneg_of_mul_nonneg_right (hrel1.symm ▸ hx1) hsum_pos
  have ht_le_one : x 1 ≤ 1 := by
    have h1 : 0 ≤ (scen1H1 x + scen1Weight x) * (1 - x 1) := by linarith
    linarith [nonneg_of_mul_nonneg_right h1 hsum_pos]
  have hh1_t : scen1H1 x = 10 * (x 1) ^ 2 - 1 := by rw [scen1H1_def, hx0]; ring
  have hw_t : scen1Weight x = 10 * (x 1 - 1) ^ 2 + 1 := by rw [scen1Weight_def, hx0]; ring
  have hcubic : 20 * (x 1) ^ 3 - 30 * (x 1) ^ 2 + 10 * x 1 + 1 = 0 := by
    have hsub : (scen1H1 x + scen1Weight x) * x 1 - scen1H1 x = 0 := sub_eq_zero.mpr hrel1
    rw [hh1_t, hw_t] at hsub
    linarith
  rcases le_or_gt (x 1) (1 / 2) with hhalf | hhalf
  · have hprod : 0 ≤ 10 * x 1 * (1 - x 1) * (1 - 2 * x 1) := by
      have : 0 ≤ 1 - x 1 := by linarith
      have : 0 ≤ 1 - 2 * x 1 := by linarith
      positivity
    linarith
  · let s : ℝ := 2 * (1 - x 1)
    have hs0 : 0 ≤ s := by dsimp only [s]; linarith
    have hs1 : 0 ≤ 1 - s := by dsimp only [s]; linarith
    have hid : 20 * (x 1) ^ 3 - 30 * (x 1) ^ 2 + 10 * x 1 + 1 =
        (5 / 2) * (1 - s) * (s - 1 / 2) ^ 2 + (5 / 2) * (s - 3 / 8) ^ 2 + 3 / 128 := by
      dsimp only [s]; ring
    nlinarith [sq_nonneg (s - 1 / 2), sq_nonneg (s - 3 / 8)]

/-- Openness of the non-critical gradient domain `{x | fderiv ℝ scen1H2 x ≠ 0}` for the scaled
barrier function `scen1H2`. -/
theorem scen1H2_nonCritical_isOpen :
    IsOpen {x : Fin 2 → ℝ | fderiv ℝ scen1H2 x ≠ 0} :=
  isOpen_compl_singleton.preimage (scen1H2_contDiff.continuous_fderiv one_ne_zero)

/-- Strict inclusion of `cbfSafeSet (fun _ : Fin 1 ↦ scen1H2)` inside the open non-critical
gradient domain `{x | fderiv ℝ scen1H2 x ≠ 0}`. -/
theorem scen1H2_safeSet_ssubset_nonCritical :
    cbfSafeSet (fun _ : Fin 1 ↦ scen1H2) ⊂ {x : Fin 2 → ℝ | fderiv ℝ scen1H2 x ≠ 0} := by
  refine ⟨fun x hx ↦ scen1H2_fderiv_ne_zero_of_mem_safeSet hx, fun hsub ↦ ?_⟩
  have hne : fderiv ℝ scen1H2 ![2, 0] ≠ 0 := by
    intro h0
    have he := DFunLike.congr_fun h0 ![1, 0]
    rw [zero_apply, fderiv_scen1H2_apply, scen1H1_def, scen1Weight_def] at he
    norm_num at he
  have hmem := mem_cbfSafeSet_iff.mp (hsub hne) 0
  change scen1H2 ![2, 0] ≥ 0 at hmem
  rw [scen1H2_def, scen1H1_def] at hmem
  norm_num at hmem

/-- Forward invariance of the safe set under the scaled `scen1H2` safety-filtered dynamics on the
open non-critical gradient domain `{x | fderiv ℝ scen1H2 x ≠ 0}`. -/
theorem scen1H2_isForwardInvariantOn :
    ODE.IsForwardInvariantOn
      (filteredField scen1Sys scen1Kappa (fun _ : Fin 1 ↦ scen1H2) (fun _ ↦ id) Fin.elim0)
      {x : Fin 2 → ℝ | fderiv ℝ scen1H2 x ≠ 0} (cbfSafeSet (fun _ : Fin 1 ↦ scen1H2)) := by
  refine isForwardInvariantOn_cbfSafeSet _ _ _ _ _ _ (fun _ ↦ scen1H2_contDiff)
    (fun _ ↦ isExtendedClassKInf_id) fun z (hz : fderiv ℝ scen1H2 z ≠ 0) ↦ ?_
  have hex : ∃ w : Fin 2 → ℝ, fderiv ℝ scen1H2 z w ≠ 0 := by
    by_contra hall; push Not at hall; exact hz (ContinuousLinearMap.ext hall)
  obtain ⟨w, hw⟩ := hex
  let u₀ : Fin 2 → ℝ := (-scen1H2 z / fderiv ℝ scen1H2 z w) • w
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (u₀ - scen1Kappa z)
  refine ⟨θ₀, ?_⟩
  rw [mem_cbfFeasibleSet_iff, fin1_forall_iff]
  refine ⟨fun j ↦ Fin.elim0 j, ?_⟩
  have hsum : scen1Kappa z + θ₀.ofLp = u₀ := by
    change scen1Kappa z + (u₀ - scen1Kappa z) = u₀; abel
  change fderiv ℝ scen1H2 z (scen1Sys.field (scen1Kappa z + θ₀.ofLp) z) +
    scen1Alpha (scen1H2 z) ≥ 0
  rw [hsum, scen1Sys_field, scen1Alpha_apply]
  dsimp only [u₀]
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  linarith

/-- Mixed-monotone embedding certificate for a three-hidden-layer FNN controller approximating
the single-integrator safety filter on `[Y_lo, Y_hi]`. -/
theorem scen1_constMatrixEmbedding_isMixedMonotone {Y_lo Y_hi : Fin 2 → ℝ}
    {nn : FeedforwardNN 2 2 3} {F_tilde : InclusionMap 2 2} {A : AffineEnclosure 2 2}
    (hF : IsInclusionOn F_tilde (scen1Sys.nominalField scen1Kappa) Y_lo Y_hi)
    (hA : IsAffineEnclosureOn A nn.eval Y_lo Y_hi) :
    IsMixedMonotoneEmbeddingOn
      (nnControlledField (scen1Sys.nominalField scen1Kappa) scen1Sys.inputMatrix nn.eval)
      (constMatrixEmbeddingLo F_tilde 1 A) (constMatrixEmbeddingHi F_tilde 1 A)
      (Set.Icc Y_lo Y_hi) :=
  constMatrixEmbedding_isMixedMonotone 1 hF hA

end Scenario1

end Papers.arxiv_2504_08249
