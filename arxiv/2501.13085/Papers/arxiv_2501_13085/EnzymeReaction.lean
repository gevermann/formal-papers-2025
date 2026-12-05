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

public import PaperLib.Optimization.Control.BellmanHJB.Verification
public import Papers.arxiv_2501_13085.PositivityConservativity

import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Enzyme-Catalyzed Biochemical Reaction CPDS (Michaelis–Menten + Modified Arrhenius Control)

Formalizes Section 4.1 (lines 520–721) of S. Cacace, A. Oliviero, and M. Pezzella, *"Modified
Patankar Semi-Lagrangian Scheme for the Optimal Control of Production-Destruction Systems"*
(`arXiv:2501.13085v1`) in `namespace Papers.arxiv_2501_13085` under standard Lean axioms.

## Main declarations

- Four-species Michaelis–Menten ODE & conservation laws: `michaelisMentenFullField`,
  `IsMMFullSolutionOn`, `mmProjectSCP`, `mmLiftSECP`, `IsMMFullSolutionOn.enzyme_sum_eq`,
  `IsMMFullSolutionOn.enzyme_eq_sub_complex`, `IsMMFullSolutionOn.lavoisier_mass_eq`.
- Three-species polynomial PDS matrix, Erratum 4 disproof & clamped realization:
  `michaelisMentenRawP`, `michaelisMentenRawD`, `isMMFullSolutionOn_iff_isPDSSolutionOn_raw`,
  `michaelisMentenRawP_props_on_orthant`,
  `erratum_sec4_michaelisMentenRawP_not_nonneg_on_orthant`, `michaelisMentenP`,
  `michaelisMentenD`, `michaelisMentenP_eq_raw`, `lipschitzWith_michaelisMentenP`,
  `lipschitzWith_michaelisMentenD`, `isPDSRateSystem_michaelisMentenP`,
  `michaelisMenten_complex_mem_Icc_and_solves_raw`.
- Modified Arrhenius temperature modulation & optimal control problem: `arrheniusFactor`,
  `temperatureControlSet`, `michaelisMentenPc`, `michaelisMentenDc`,
  `cpdsField_michaelisMentenRaw_eq`, `enzymeRunningCost`, `enzymeTerminalCost`,
  `enzymeBolzaObjective_eq_unclamped`, `monotoneOn_enzymeValueFunction`,
  `monotoneOn_enzymeValueFunction_substrateOnly`.
- Table 1 concrete benchmark & joint intended-domain satisfaction: `table1EnzymeInitial`,
  `table1EnzymeControlSet`, `table1EnzymeP`, `table1EnzymeD`, `table1EnzymePc`, `table1EnzymeDc`,
  `table1EnzymeRunningCost`, `table1EnzymeTerminalCost`, `table1_enzyme_joint_satisfaction`.

## Source correspondence

`Pezzella_Cacace_Oliviero.tex` (`arXiv:2501.13085v1`), Section 4.1 (lines 520–721):
- Eqs. (4.21)–(4.22): `michaelisMentenFullField`,
  `IsMMFullSolutionOn`, `IsMMFullSolutionOn.enzyme_eq_sub_complex`,
  `IsMMFullSolutionOn.lavoisier_mass_eq`, `isMMFullSolutionOn_iff_isPDSSolutionOn_raw`.
- Eq. (4.23): `michaelisMentenRawP`, `michaelisMentenRawD`,
  `michaelisMentenRawP_props_on_orthant`,
  `erratum_sec4_michaelisMentenRawP_not_nonneg_on_orthant`, `michaelisMentenP`,
  `michaelisMentenD`, `isPDSRateSystem_michaelisMentenP`,
  `michaelisMenten_complex_mem_Icc_and_solves_raw`.
- Eqs. (4.24)–(4.25): `arrheniusFactor`,
  `temperatureControlSet`, `michaelisMentenPc`, `michaelisMentenDc`,
  `cpdsField_michaelisMentenRaw_eq`.
- Eq. (4.26), Table 1, Section 4.1.1 (lines 652–721):
  `enzymeRunningCost`, `enzymeTerminalCost`, `enzymeBolzaObjective_eq_unclamped`,
  `monotoneOn_enzymeValueFunction`, `monotoneOn_enzymeValueFunction_substrateOnly`,
  `table1_enzyme_joint_satisfaction`.

## Formalization notes

Documented in `README.md#formalization-notes`:
- Eq. (4.23) (lines 549–555): the raw polynomial production matrix
  $P_{21}(\bm{y}) = k_1 s (e_{\mathrm{tot}} - c)$ takes negative values on the unrestricted
  nonnegative orthant $\mathbb{R}_{0^+}^3$ whenever $c > e_{\mathrm{tot}}$ and $s > 0$
  (`erratum_sec4_michaelisMentenRawP_not_nonneg_on_orthant`), violating $(A_1)$, and is quadratic
  rather than globally Lipschitz on $\mathbb{R}^3$. Clamping $s \in [0, M]$ and
  $c \in [0, e_{\mathrm{tot}}]$ (`michaelisMentenP`) satisfies `IsPDSRateSystem` and global
  Lipschitz continuity on $\mathbb{R}^3$, coincides identically with `michaelisMentenRawP` on
  $\{\bm{y} \in \text{invariantSubsimplex}(\bm{y}^0) \mid c \le e_{\mathrm{tot}}\}$, and preserves
  $0 \le c(t) \le e_{\mathrm{tot}}$ along every physical trajectory so all physical solutions solve
  the exact unclamped system Eq. (4.25)
  (`michaelisMenten_complex_mem_Icc_and_solves_raw`).
- Eq. (4.26): `enzymeTerminalCost` clamps $p$ to $[0, 1]$ so the terminal cost is globally bounded
  and globally Lipschitz on $\mathbb{R}^3$, while coinciding with $w_2(1 - p(t_f))^2$ along every
  physical trajectory (`enzymeBolzaObjective_eq_unclamped`).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Elementwise NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2501_13085

/-! ### 1. Clamping helpers and `C¹` negative-part energy derivative -/

section Helpers

private lemma clamp_nonneg (u r : ℝ) : 0 ≤ max 0 (min r u) := le_max_left 0 (min r u)
private lemma clamp_le {u : ℝ} (hu : 0 ≤ u) (r : ℝ) : max 0 (min r u) ≤ u :=
  max_le hu (min_le_right r u)
private lemma clamp_zero (u : ℝ) : max 0 (min (0 : ℝ) u) = 0 := by
  simp only [max_def, min_def]; split_ifs <;> linarith
private lemma clamp_of_mem {u r : ℝ} (hr0 : 0 ≤ r) (hru : r ≤ u) : max 0 (min r u) = r := by
  rw [min_eq_left hru, max_eq_right hr0]
private lemma clamp_of_ge {u r : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) : max 0 (min r u) = u := by
  rw [min_eq_right hur, max_eq_right hu]
private lemma abs_clamp_sub_le (u a b : ℝ) :
    |max 0 (min a u) - max 0 (min b u)| ≤ |a - b| := by
  simpa [Real.dist_eq] using ((LipschitzWith.const (0 : ℝ)).max
    (LipschitzWith.id.min (LipschitzWith.const u))).dist_le_mul a b

private lemma ac_coord_fin {N : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hy : AbsolutelyContinuousOnInterval y a b) (i : Fin N) :
    AbsolutelyContinuousOnInterval (fun s ↦ y s i) a b :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval hy

private lemma hasDerivAt_coord_fin {N : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin N)}
    {v : EuclideanSpace ℝ (Fin N)} {s : ℝ} (hy : HasDerivAt y v s) (i : Fin N) :
    HasDerivAt (fun r ↦ y r i) (v i) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hy

private lemma hasDerivAt_sq_min_zero_aux (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [min_eq_left hr.le]
    refine (by convert hasDerivAt_pow 2 r using 1; ring :
      HasDerivAt (fun s ↦ s ^ 2) (2 * r) r).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [abs_zero] using
        (continuous_abs.continuousAt.tendsto : Tendsto _ (𝓝 (0 : ℝ)) _).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hm : |min h 0| ≤ |h| := by rcases le_total h 0 with h0 | h0 <;> simp [h0]
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
        ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
            (mul_le_mul hm hm (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · rw [min_eq_right hr.le, mul_zero]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]

private lemma contDiff_sq_min_zero_aux : ContDiff ℝ 1 (fun s : ℝ ↦ (min s 0) ^ 2) :=
  contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hasDerivAt_sq_min_zero_aux r).differentiableAt, by
    rw [show deriv (fun s : ℝ ↦ (min s 0) ^ 2) = fun r ↦ 2 * min r 0 from
      funext fun r ↦ (hasDerivAt_sq_min_zero_aux r).deriv]
    exact continuous_const.mul (continuous_id.min continuous_const)⟩

end Helpers

/-! ### 2. Four-species Michaelis–Menten ODE and enzyme / Lavoisier conservation laws -/

section FourSpeciesMM

/-- Four-compartment Michaelis–Menten reaction vector field for state `z = (s, e, c, p)` on
`EuclideanSpace ℝ (Fin 4)` with kinetic rate constants `k₁, k_neg1, k₂`. -/
noncomputable def michaelisMentenFullField (k₁ k_neg1 k₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![-k₁ * z 0 * z 1 + k_neg1 * z 2, -k₁ * z 0 * z 1 + k_neg1 * z 2 + k₂ * z 2,
    k₁ * z 0 * z 1 - k_neg1 * z 2 - k₂ * z 2, k₂ * z 2]

theorem michaelisMentenFullField_def (k₁ k_neg1 k₂ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    michaelisMentenFullField k₁ k_neg1 k₂ z = WithLp.toLp 2 ![
      -k₁ * z 0 * z 1 + k_neg1 * z 2, -k₁ * z 0 * z 1 + k_neg1 * z 2 + k₂ * z 2,
      k₁ * z 0 * z 1 - k_neg1 * z 2 - k₂ * z 2, k₂ * z 2] := rfl
@[simp, grind =] theorem michaelisMentenFullField_apply_zero (k₁ k_neg1 k₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) :
    michaelisMentenFullField k₁ k_neg1 k₂ z 0 = -k₁ * z 0 * z 1 + k_neg1 * z 2 := rfl
@[simp, grind =] theorem michaelisMentenFullField_apply_one (k₁ k_neg1 k₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) :
    michaelisMentenFullField k₁ k_neg1 k₂ z 1 = -k₁ * z 0 * z 1 + k_neg1 * z 2 + k₂ * z 2 := rfl
@[simp, grind =] theorem michaelisMentenFullField_apply_two (k₁ k_neg1 k₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) :
    michaelisMentenFullField k₁ k_neg1 k₂ z 2 = k₁ * z 0 * z 1 - k_neg1 * z 2 - k₂ * z 2 := rfl
@[simp, grind =] theorem michaelisMentenFullField_apply_three (k₁ k_neg1 k₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) :
    michaelisMentenFullField k₁ k_neg1 k₂ z 3 = k₂ * z 2 := rfl

/-- Instantaneous enzyme balance `e' + c' = 0` for the four-species Michaelis–Menten field. -/
theorem michaelisMentenFullField_enzyme_sum_eq_zero (k₁ k_neg1 k₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) :
    michaelisMentenFullField k₁ k_neg1 k₂ z 1 + michaelisMentenFullField k₁ k_neg1 k₂ z 2 = 0 := by
  simp only [michaelisMentenFullField_apply_one, michaelisMentenFullField_apply_two]; ring

/-- Instantaneous Lavoisier substrate–complex–product mass balance `s' + c' + p' = 0`. -/
theorem michaelisMentenFullField_mass_sum_eq_zero (k₁ k_neg1 k₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) :
    michaelisMentenFullField k₁ k_neg1 k₂ z 0 + michaelisMentenFullField k₁ k_neg1 k₂ z 2 +
      michaelisMentenFullField k₁ k_neg1 k₂ z 3 = 0 := by
  simp only [michaelisMentenFullField_apply_zero, michaelisMentenFullField_apply_two,
    michaelisMentenFullField_apply_three]; ring

/-- Carathéodory solution of the four-species Michaelis–Menten ODE
`z'(t) = michaelisMentenFullField k₁ k_neg1 k₂ (z t)` on `[t₀, ∞)`. -/
def IsMMFullSolutionOn (k₁ k_neg1 k₂ t₀ : ℝ) (z₀ : EuclideanSpace ℝ (Fin 4))
    (z : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  z t₀ = z₀ ∧ ∀ T ≥ t₀, AbsolutelyContinuousOnInterval z t₀ T ∧
    ∀ᵐ t ∂volume.restrict (Icc t₀ T),
      HasDerivAt z (michaelisMentenFullField k₁ k_neg1 k₂ (z t)) t
theorem isMMFullSolutionOn_def (k₁ k_neg1 k₂ t₀ : ℝ) (z₀ : EuclideanSpace ℝ (Fin 4))
    (z : ℝ → EuclideanSpace ℝ (Fin 4)) :
    IsMMFullSolutionOn k₁ k_neg1 k₂ t₀ z₀ z = (z t₀ = z₀ ∧ ∀ T ≥ t₀,
      AbsolutelyContinuousOnInterval z t₀ T ∧ ∀ᵐ t ∂volume.restrict (Icc t₀ T),
        HasDerivAt z (michaelisMentenFullField k₁ k_neg1 k₂ (z t)) t) := rfl
@[simp, grind =] theorem isMMFullSolutionOn_iff {k₁ k_neg1 k₂ t₀ : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin 4)} {z : ℝ → EuclideanSpace ℝ (Fin 4)} :
    IsMMFullSolutionOn k₁ k_neg1 k₂ t₀ z₀ z ↔ z t₀ = z₀ ∧ ∀ T ≥ t₀,
      AbsolutelyContinuousOnInterval z t₀ T ∧ ∀ᵐ t ∂volume.restrict (Icc t₀ T),
        HasDerivAt z (michaelisMentenFullField k₁ k_neg1 k₂ (z t)) t := Iff.rfl

/-- Projection `(s, e, c, p) ↦ (s, c, p)` from `EuclideanSpace ℝ (Fin 4)` to
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def mmProjectSCP (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![z 0, z 2, z 3]
theorem mmProjectSCP_def (z : EuclideanSpace ℝ (Fin 4)) :
    mmProjectSCP z = WithLp.toLp 2 ![z 0, z 2, z 3] := rfl
@[simp, grind =] theorem mmProjectSCP_apply_zero (z : EuclideanSpace ℝ (Fin 4)) :
    mmProjectSCP z 0 = z 0 := rfl
@[simp, grind =] theorem mmProjectSCP_apply_one (z : EuclideanSpace ℝ (Fin 4)) :
    mmProjectSCP z 1 = z 2 := rfl
@[simp, grind =] theorem mmProjectSCP_apply_two (z : EuclideanSpace ℝ (Fin 4)) :
    mmProjectSCP z 2 = z 3 := rfl

/-- Reconstruction `(s, c, p) ↦ (s, e_tot - c, c, p)` embedding the reduced three-species state
into the four-species state space with total enzyme concentration `e_tot`. -/
noncomputable def mmLiftSECP (e_tot : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![y 0, e_tot - y 1, y 1, y 2]
theorem mmLiftSECP_def (e_tot : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    mmLiftSECP e_tot y = WithLp.toLp 2 ![y 0, e_tot - y 1, y 1, y 2] := rfl
@[simp, grind =] theorem mmLiftSECP_apply_zero (e_tot : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    mmLiftSECP e_tot y 0 = y 0 := rfl
@[simp, grind =] theorem mmLiftSECP_apply_one (e_tot : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    mmLiftSECP e_tot y 1 = e_tot - y 1 := rfl
@[simp, grind =] theorem mmLiftSECP_apply_two (e_tot : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    mmLiftSECP e_tot y 2 = y 1 := rfl
@[simp, grind =] theorem mmLiftSECP_apply_three (e_tot : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    mmLiftSECP e_tot y 3 = y 2 := rfl
@[simp, grind =] theorem mmProjectSCP_mmLiftSECP (e_tot : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    mmProjectSCP (mmLiftSECP e_tot y) = y := by ext i; fin_cases i <;> rfl

namespace IsMMFullSolutionOn

variable {k₁ k_neg1 k₂ t₀ : ℝ} {z₀ : EuclideanSpace ℝ (Fin 4)}
  {z : ℝ → EuclideanSpace ℝ (Fin 4)}

private lemma linear_inv_eq {g : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hg_ac : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval z t₀ T →
      AbsolutelyContinuousOnInterval (fun s ↦ g (z s)) t₀ T)
    (hg_d : ∀ s, ∀ v, HasDerivAt z v s → g v = 0 → HasDerivAt (fun r ↦ g (z r)) 0 s)
    (hg_field : ∀ w, g (michaelisMentenFullField k₁ k_neg1 k₂ w) = 0)
    (hz : IsMMFullSolutionOn k₁ k_neg1 k₂ t₀ z₀ z) {t : ℝ} (ht : t₀ ≤ t) :
    g (z t) = g z₀ := by
  have h_ac := hg_ac t ht (hz.2 t ht).1
  have hd0 : ∀ᵐ s, s ∈ uIoc t₀ t → deriv (fun r ↦ g (z r)) s = 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hz.2 t ht).2] with s hzs hmem
    rw [uIoc_of_le ht] at hmem
    exact (hg_d s _ (hzs ⟨hmem.1.le, hmem.2⟩) (hg_field (z s))).deriv
  have hsub : g (z t) - g (z t₀) = 0 := by
    rw [← h_ac.integral_deriv_eq_sub, intervalIntegral.integral_congr_ae hd0,
      intervalIntegral.integral_zero]
  rw [hz.1] at hsub; linarith

/-- Total enzyme conservation `e(t) + c(t) = e₀ + c₀` along solutions of the four-species
Michaelis–Menten system. -/
theorem enzyme_sum_eq (hz : IsMMFullSolutionOn k₁ k_neg1 k₂ t₀ z₀ z) {t : ℝ} (ht : t₀ ≤ t) :
    z t 1 + z t 2 = z₀ 1 + z₀ 2 :=
  linear_inv_eq (g := fun w ↦ w 1 + w 2)
    (fun _ _ hac ↦ (ac_coord_fin hac 1).add (ac_coord_fin hac 2))
    (fun _ _ hd h0 ↦ h0 ▸ (hasDerivAt_coord_fin hd 1).add (hasDerivAt_coord_fin hd 2))
    (michaelisMentenFullField_enzyme_sum_eq_zero k₁ k_neg1 k₂) hz ht

/-- Enzyme algebraic elimination `e(t) = e_tot - c(t)` with `e_tot = e₀ + c₀` along solutions of
the four-species Michaelis–Menten system. -/
theorem enzyme_eq_sub_complex (hz : IsMMFullSolutionOn k₁ k_neg1 k₂ t₀ z₀ z)
    {t : ℝ} (ht : t₀ ≤ t) : z t 1 = (z₀ 1 + z₀ 2) - z t 2 := by linarith [hz.enzyme_sum_eq ht]

/-- Lavoisier substrate–complex–product mass conservation `s(t) + c(t) + p(t) = s₀ + c₀ + p₀`
along solutions of the four-species Michaelis–Menten system. -/
theorem lavoisier_mass_eq (hz : IsMMFullSolutionOn k₁ k_neg1 k₂ t₀ z₀ z) {t : ℝ} (ht : t₀ ≤ t) :
    z t 0 + z t 2 + z t 3 = z₀ 0 + z₀ 2 + z₀ 3 :=
  linear_inv_eq (g := fun w ↦ w 0 + w 2 + w 3)
    (fun _ _ hac ↦ ((ac_coord_fin hac 0).add (ac_coord_fin hac 2)).add (ac_coord_fin hac 3))
    (fun _ _ hd h0 ↦ h0 ▸ ((hasDerivAt_coord_fin hd 0).add (hasDerivAt_coord_fin hd 2)).add
      (hasDerivAt_coord_fin hd 3))
    (michaelisMentenFullField_mass_sum_eq_zero k₁ k_neg1 k₂) hz ht

end IsMMFullSolutionOn
end FourSpeciesMM

/-! ### 3. Three-species polynomial PDS matrix, Erratum 4 disproof & 4-to-3 equivalence -/

section RawPDSAndEquivalence

/-- Raw polynomial three-species Michaelis–Menten production matrix on `EuclideanSpace ℝ (Fin 3)`
for state `y = (s, c, p)`: `P_{0,1}(y) = k_neg1 * c`, `P_{1,0}(y) = k₁ * s * (e_tot - c)`, and
`P_{2,1}(y) = k₂ * c`. -/
noncomputable def michaelisMentenRawP (k₁ k_neg1 k₂ e_tot : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then k_neg1 * y 1
    else if i = 1 ∧ j = 0 then k₁ * y 0 * (e_tot - y 1)
    else if i = 2 ∧ j = 1 then k₂ * y 1 else 0
theorem michaelisMentenRawP_def (k₁ k_neg1 k₂ e_tot : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    michaelisMentenRawP k₁ k_neg1 k₂ e_tot y = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then k_neg1 * y 1
      else if i = 1 ∧ j = 0 then k₁ * y 0 * (e_tot - y 1)
      else if i = 2 ∧ j = 1 then k₂ * y 1 else 0 := rfl

/-- Raw polynomial three-species Michaelis–Menten destruction matrix `D(y) = P(y)ᵀ`. -/
noncomputable def michaelisMentenRawD (k₁ k_neg1 k₂ e_tot : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (michaelisMentenRawP k₁ k_neg1 k₂ e_tot y)ᵀ
theorem michaelisMentenRawD_def (k₁ k_neg1 k₂ e_tot : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    michaelisMentenRawD k₁ k_neg1 k₂ e_tot y = (michaelisMentenRawP k₁ k_neg1 k₂ e_tot y)ᵀ := rfl
@[simp, grind =] theorem michaelisMentenRawP_zero_one (k₁ k_neg1 k₂ e_tot : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    michaelisMentenRawP k₁ k_neg1 k₂ e_tot y 0 1 = k_neg1 * y 1 := by simp [michaelisMentenRawP]
@[simp, grind =] theorem michaelisMentenRawP_one_zero (k₁ k_neg1 k₂ e_tot : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    michaelisMentenRawP k₁ k_neg1 k₂ e_tot y 1 0 = k₁ * y 0 * (e_tot - y 1) := by
  simp [michaelisMentenRawP]
@[simp, grind =] theorem michaelisMentenRawP_two_one (k₁ k_neg1 k₂ e_tot : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    michaelisMentenRawP k₁ k_neg1 k₂ e_tot y 2 1 = k₂ * y 1 := by simp [michaelisMentenRawP]

/-- Componentwise evaluation of the uncontrolled three-species Michaelis–Menten PDS vector field. -/
theorem pdsField_michaelisMentenRaw (k₁ k_neg1 k₂ e_tot : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    pdsField (michaelisMentenRawP k₁ k_neg1 k₂ e_tot) (michaelisMentenRawD k₁ k_neg1 k₂ e_tot) y 0 =
      -k₁ * y 0 * (e_tot - y 1) + k_neg1 * y 1 ∧
    pdsField (michaelisMentenRawP k₁ k_neg1 k₂ e_tot) (michaelisMentenRawD k₁ k_neg1 k₂ e_tot) y 1 =
      k₁ * y 0 * (e_tot - y 1) - k_neg1 * y 1 - k₂ * y 1 ∧
    pdsField (michaelisMentenRawP k₁ k_neg1 k₂ e_tot) (michaelisMentenRawD k₁ k_neg1 k₂ e_tot) y 2 =
      k₂ * y 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [pdsField_apply, Fin.sum_univ_three, michaelisMentenRawP, michaelisMentenRawD] <;> ring

private lemma euclidean_eq_sum_single {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    x = ∑ i : Fin N, x i • EuclideanSpace.single i (1 : ℝ) := by ext i; simp [Pi.single_apply]

private lemma hasDerivAt_euclidean_iff {N : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin N)}
    {v : EuclideanSpace ℝ (Fin N)} {t : ℝ} :
    HasDerivAt f v t ↔ ∀ i : Fin N, HasDerivAt (fun s ↦ f s i) (v i) t := by
  refine ⟨fun hf i ↦ hasDerivAt_coord_fin hf i, fun hcoord ↦ ?_⟩
  have hf_eq := funext fun s ↦ euclidean_eq_sum_single (f s)
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ ↦ (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))
  rwa [← hf_eq, ← euclidean_eq_sum_single v] at hd

private lemma ac_euclidean_of_coords {N : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin N)} {a b : ℝ}
    (hcoord : ∀ i : Fin N, AbsolutelyContinuousOnInterval (fun s ↦ f s i) a b) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [funext fun s ↦ euclidean_eq_sum_single (f s)]
  have hfin : ∀ s : Finset (Fin N), AbsolutelyContinuousOnInterval
      (fun t ↦ ∑ i ∈ s, f t i • EuclideanSpace.single i (1 : ℝ)) a b := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin N)))
        |>.lipschitzOnWith.absolutelyContinuousOnInterval
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
        |>.lipschitzWith.comp_absolutelyContinuousOnInterval (hcoord i)).add ih
  exact hfin Finset.univ

/-- Equivalence between four-species Michaelis–Menten solutions on `[t₀, ∞)` (with
`e(t) = e_tot - c(t)` where `e_tot = z₀ 1 + z₀ 2`) and three-species `(s, c, p)` solutions of the
raw PDS. -/
theorem isMMFullSolutionOn_iff_isPDSSolutionOn_raw {k₁ k_neg1 k₂ e_tot t₀ : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin 4)} (he_tot : z₀ 1 + z₀ 2 = e_tot)
    {z : ℝ → EuclideanSpace ℝ (Fin 4)} :
    IsMMFullSolutionOn k₁ k_neg1 k₂ t₀ z₀ z ↔
      (∀ t ≥ t₀, z t 1 = e_tot - z t 2) ∧
        IsPDSSolutionOn (michaelisMentenRawP k₁ k_neg1 k₂ e_tot)
          (michaelisMentenRawD k₁ k_neg1 k₂ e_tot) t₀ (mmProjectSCP z₀)
          (fun t ↦ mmProjectSCP (z t)) := by
  refine ⟨fun hz ↦ ?_, fun ⟨henz, hy⟩ ↦ ?_⟩
  · have henz : ∀ t ≥ t₀, z t 1 = e_tot - z t 2 := fun t ht ↦ by
      rw [← he_tot]; exact hz.enzyme_eq_sub_complex ht
    refine ⟨henz, isPDSSolutionOn_iff.mpr ⟨by rw [hz.1], fun T hT ↦ ⟨?_, ?_⟩⟩⟩
    · refine ac_euclidean_of_coords fun i ↦ ?_
      fin_cases i <;> [exact ac_coord_fin (hz.2 T hT).1 0;
        exact ac_coord_fin (hz.2 T hT).1 2; exact ac_coord_fin (hz.2 T hT).1 3]
    · filter_upwards [(hz.2 T hT).2, ae_restrict_mem measurableSet_Icc] with t hzt ht
      rw [hasDerivAt_euclidean_iff]; intro i
      obtain ⟨hf0, hf1, hf2⟩ := pdsField_michaelisMentenRaw k₁ k_neg1 k₂ e_tot (mmProjectSCP (z t))
      have he_t : z t 1 = e_tot - z t 2 := henz t ht.1
      fin_cases i
      · refine (hasDerivAt_coord_fin hzt 0).congr_deriv ?_
        change _ = pdsField _ _ (mmProjectSCP (z t)) 0
        rw [hf0, mmProjectSCP_apply_zero, mmProjectSCP_apply_one,
          michaelisMentenFullField_apply_zero, he_t]
      · refine (hasDerivAt_coord_fin hzt 2).congr_deriv ?_
        change _ = pdsField _ _ (mmProjectSCP (z t)) 1
        rw [hf1, mmProjectSCP_apply_zero, mmProjectSCP_apply_one,
          michaelisMentenFullField_apply_two, he_t]
      · refine (hasDerivAt_coord_fin hzt 3).congr_deriv ?_
        change _ = pdsField _ _ (mmProjectSCP (z t)) 2
        rw [hf2, mmProjectSCP_apply_one, michaelisMentenFullField_apply_three]
  · rw [isPDSSolutionOn_iff] at hy
    have hz0 : z t₀ = z₀ := by
      ext i; have hy0 := hy.1
      fin_cases i
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hy0
      · change z t₀ 1 = z₀ 1
        have h2 : z t₀ 2 = z₀ 2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hy0
        linarith [henz t₀ le_rfl, he_tot]
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hy0
      · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hy0
    refine ⟨hz0, fun T hT ↦ ⟨?_, ?_⟩⟩
    · have hy_ac := (hy.2 T hT).1
      refine ac_euclidean_of_coords fun i ↦ ?_
      fin_cases i
      · exact ac_coord_fin hy_ac 0
      · have hsub : EqOn (fun s ↦ z s 1) (fun s ↦ e_tot - mmProjectSCP (z s) 1) (uIcc t₀ T) := by
          intro s hs; rw [uIcc_of_le hT] at hs; exact henz s hs.1
        exact ((LipschitzWith.const e_tot).lipschitzOnWith.absolutelyContinuousOnInterval.sub
          (ac_coord_fin hy_ac 1)).congr hsub.symm
      · exact ac_coord_fin hy_ac 1
      · exact ac_coord_fin hy_ac 2
    · have hne_t0 : ∀ᵐ t ∂volume.restrict (Icc t₀ T), t ≠ t₀ :=
        ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
      filter_upwards [(hy.2 T hT).2, ae_restrict_mem measurableSet_Icc, hne_t0] with t hyt ht htne
      rw [hasDerivAt_euclidean_iff]; intro i
      obtain ⟨hf0, hf1, hf2⟩ := pdsField_michaelisMentenRaw k₁ k_neg1 k₂ e_tot (mmProjectSCP (z t))
      have he_t : z t 1 = e_tot - z t 2 := henz t ht.1
      fin_cases i
      · refine (hasDerivAt_coord_fin hyt 0).congr_deriv ?_
        change _ = michaelisMentenFullField k₁ k_neg1 k₂ (z t) 0
        rw [hf0, mmProjectSCP_apply_zero, mmProjectSCP_apply_one,
          michaelisMentenFullField_apply_zero, he_t]
      · have h_ev : (fun s ↦ z s 1) =ᶠ[𝓝 t] (fun s ↦ e_tot - mmProjectSCP (z s) 1) := by
          filter_upwards [Ioi_mem_nhds (lt_of_le_of_ne ht.1 htne.symm)] with s hs
          exact henz s hs.le
        refine (((hasDerivAt_coord_fin hyt 1).const_sub e_tot).congr_of_eventuallyEq
          h_ev).congr_deriv ?_
        change _ = michaelisMentenFullField k₁ k_neg1 k₂ (z t) 1
        rw [hf1, mmProjectSCP_apply_zero, mmProjectSCP_apply_one,
          michaelisMentenFullField_apply_one, he_t]; ring
      · refine (hasDerivAt_coord_fin hyt 1).congr_deriv ?_
        change _ = michaelisMentenFullField k₁ k_neg1 k₂ (z t) 2
        rw [hf1, mmProjectSCP_apply_zero, mmProjectSCP_apply_one,
          michaelisMentenFullField_apply_two, he_t]
      · refine (hasDerivAt_coord_fin hyt 2).congr_deriv ?_
        change _ = michaelisMentenFullField k₁ k_neg1 k₂ (z t) 3
        rw [hf2, mmProjectSCP_apply_one, michaelisMentenFullField_apply_three]

/-- Structural PDS properties of `michaelisMentenRawP`: continuity, transposition `(A₂)`, vanishing
diagonal `(A₃)`, and boundary production vanishing `(A₄)` hold on all of
`ODE.nonnegOrthant (Fin 3)`, and entrywise nonnegativity `(A₁)` holds on the physical enzyme region
`{y ≥ 0 | y 1 ≤ e_tot}`. -/
theorem michaelisMentenRawP_props_on_orthant {k₁ k_neg1 k₂ e_tot : ℝ}
    (hk₁ : 0 ≤ k₁) (hk_neg1 : 0 ≤ k_neg1) (hk₂ : 0 ≤ k₂) :
    (∀ y ∈ ODE.nonnegOrthant (Fin 3), y 1 ≤ e_tot →
      (michaelisMentenRawP k₁ k_neg1 k₂ e_tot y).IsEntrywiseNonneg ∧
        (michaelisMentenRawD k₁ k_neg1 k₂ e_tot y).IsEntrywiseNonneg) ∧
    ContinuousOn (michaelisMentenRawP k₁ k_neg1 k₂ e_tot) (ODE.nonnegOrthant (Fin 3)) ∧
    ContinuousOn (michaelisMentenRawD k₁ k_neg1 k₂ e_tot) (ODE.nonnegOrthant (Fin 3)) ∧
    (∀ y ∈ ODE.nonnegOrthant (Fin 3),
      michaelisMentenRawP k₁ k_neg1 k₂ e_tot y =
        (michaelisMentenRawD k₁ k_neg1 k₂ e_tot y)ᵀ) ∧
    (∀ y ∈ ODE.nonnegOrthant (Fin 3), ∀ i : Fin 3,
      michaelisMentenRawP k₁ k_neg1 k₂ e_tot y i i = 0 ∧
        michaelisMentenRawD k₁ k_neg1 k₂ e_tot y i i = 0) ∧
    (∀ y ∈ ODE.nonnegOrthant (Fin 3), ∀ i j : Fin 3,
      y j = 0 → michaelisMentenRawP k₁ k_neg1 k₂ e_tot y i j = 0) := by
  have hP_cont : Continuous (michaelisMentenRawP k₁ k_neg1 k₂ e_tot) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    simp only [michaelisMentenRawP, Matrix.of_apply]; split_ifs <;> fun_prop
  have hD_cont : Continuous (michaelisMentenRawD k₁ k_neg1 k₂ e_tot) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp ((continuous_apply j).comp hP_cont)
  refine ⟨fun y hy hye ↦ ?_, hP_cont.continuousOn, hD_cont.continuousOn,
    fun _ _ ↦ by simp [michaelisMentenRawD],
    fun _ _ i ↦ by fin_cases i <;> simp [michaelisMentenRawP, michaelisMentenRawD],
    fun y _ i j hyj ↦ ?_⟩
  · have hy0 := ODE.mem_nonnegOrthant_iff.mp hy 0; have hy1 := ODE.mem_nonnegOrthant_iff.mp hy 1
    have hP_nn : (michaelisMentenRawP k₁ k_neg1 k₂ e_tot y).IsEntrywiseNonneg := by
      rw [Matrix.isEntrywiseNonneg_iff]; intro i j; simp only [michaelisMentenRawP, Matrix.of_apply]
      split_ifs <;> [exact mul_nonneg hk_neg1 hy1;
        exact mul_nonneg (mul_nonneg hk₁ hy0) (sub_nonneg.mpr hye);
        exact mul_nonneg hk₂ hy1; exact le_rfl]
    exact ⟨hP_nn, hP_nn.transpose⟩
  · simp only [michaelisMentenRawP, Matrix.of_apply]; split_ifs with h1 h2 h3
    · rw [h1.2] at hyj; simp [hyj]
    · rw [h2.2] at hyj; simp [hyj]
    · rw [h3.2] at hyj; simp [hyj]
    · rfl

/-- **Erratum 4 disproof**: for any `k₁ > 0` and `e_tot ≥ 0` (including Table 1's `k₁ = 4 / 100`,
`e_tot = 3 / 10`), the state `y = (1, e_tot + 1, 0)` belongs to `ODE.nonnegOrthant (Fin 3)` yet
`michaelisMentenRawP k₁ k_neg1 k₂ e_tot y 1 0 = -k₁ < 0`, refuting `IsPDSRateSystem` on the
unrestricted nonnegative orthant. -/
theorem erratum_sec4_michaelisMentenRawP_not_nonneg_on_orthant
    {k₁ : ℝ} (hk₁ : 0 < k₁) (k_neg1 k₂ : ℝ) {e_tot : ℝ} (he_tot : 0 ≤ e_tot) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, e_tot + 1, 0]
    y ∈ ODE.nonnegOrthant (Fin 3) ∧
      michaelisMentenRawP k₁ k_neg1 k₂ e_tot y 1 0 = -k₁ ∧
      michaelisMentenRawP k₁ k_neg1 k₂ e_tot y 1 0 < 0 ∧
      ¬ IsPDSRateSystem (michaelisMentenRawP k₁ k_neg1 k₂ e_tot)
          (michaelisMentenRawD k₁ k_neg1 k₂ e_tot) := by
  intro y
  have hy_nn : y ∈ ODE.nonnegOrthant (Fin 3) := ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by
    fin_cases i <;> [norm_num [y]; (change (0 : ℝ) ≤ e_tot + 1; linarith); norm_num [y]]
  have hval : michaelisMentenRawP k₁ k_neg1 k₂ e_tot y 1 0 = -k₁ := by
    rw [michaelisMentenRawP_one_zero]; change k₁ * 1 * (e_tot - (e_tot + 1)) = -k₁; ring
  exact ⟨hy_nn, hval, by linarith, fun hPDS ↦ by linarith [hPDS.apply_nonneg_P hy_nn 1 0]⟩
end RawPDSAndEquivalence

/-! ### 4. Physically clamped globally Lipschitz realization & physical trajectory confinement -/

section ClampedMM

/-- Physically clamped Michaelis–Menten production matrix on `EuclideanSpace ℝ (Fin 3)`, clamping
`s = y 0` to `[0, M]` and `c = y 1` to `[0, e_tot]`. -/
noncomputable def michaelisMentenP (k₁ k_neg1 k₂ e_tot M : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := max 0 (min (y 0) M); let c := max 0 (min (y 1) e_tot)
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then k_neg1 * c
    else if i = 1 ∧ j = 0 then k₁ * s * (e_tot - c)
    else if i = 2 ∧ j = 1 then k₂ * c else 0
theorem michaelisMentenP_def (k₁ k_neg1 k₂ e_tot M : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    michaelisMentenP k₁ k_neg1 k₂ e_tot M y = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then k_neg1 * max 0 (min (y 1) e_tot)
      else if i = 1 ∧ j = 0 then k₁ * max 0 (min (y 0) M) * (e_tot - max 0 (min (y 1) e_tot))
      else if i = 2 ∧ j = 1 then k₂ * max 0 (min (y 1) e_tot) else 0 := rfl

/-- Physically clamped Michaelis–Menten destruction matrix `D(y) = P(y)ᵀ`. -/
noncomputable def michaelisMentenD (k₁ k_neg1 k₂ e_tot M : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (michaelisMentenP k₁ k_neg1 k₂ e_tot M y)ᵀ
theorem michaelisMentenD_def (k₁ k_neg1 k₂ e_tot M : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    michaelisMentenD k₁ k_neg1 k₂ e_tot M y = (michaelisMentenP k₁ k_neg1 k₂ e_tot M y)ᵀ := rfl
@[simp, grind =] theorem michaelisMentenP_zero_one (k₁ k_neg1 k₂ e_tot M : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    michaelisMentenP k₁ k_neg1 k₂ e_tot M y 0 1 = k_neg1 * max 0 (min (y 1) e_tot) := by
  simp [michaelisMentenP]
@[simp, grind =] theorem michaelisMentenP_one_zero (k₁ k_neg1 k₂ e_tot M : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    michaelisMentenP k₁ k_neg1 k₂ e_tot M y 1 0 =
      k₁ * max 0 (min (y 0) M) * (e_tot - max 0 (min (y 1) e_tot)) := by simp [michaelisMentenP]
@[simp, grind =] theorem michaelisMentenP_two_one (k₁ k_neg1 k₂ e_tot M : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    michaelisMentenP k₁ k_neg1 k₂ e_tot M y 2 1 = k₂ * max 0 (min (y 1) e_tot) := by
  simp [michaelisMentenP]

/-- On `{y ∈ invariantSubsimplex y₀ | y 1 ≤ e_tot}` (with `totalMass y₀ ≤ M`), `michaelisMentenP`
and `michaelisMentenD` coincide identically with the polynomial `michaelisMentenRawP` and
`michaelisMentenRawD`. -/
theorem michaelisMentenP_eq_raw {k₁ k_neg1 k₂ e_tot M : ℝ}
    {y₀ y : EuclideanSpace ℝ (Fin 3)} (hM : totalMass y₀ ≤ M)
    (hy : y ∈ invariantSubsimplex y₀) (hye : y 1 ≤ e_tot) :
    michaelisMentenP k₁ k_neg1 k₂ e_tot M y = michaelisMentenRawP k₁ k_neg1 k₂ e_tot y ∧
      michaelisMentenD k₁ k_neg1 k₂ e_tot M y = michaelisMentenRawD k₁ k_neg1 k₂ e_tot y := by
  rw [mem_invariantSubsimplex_iff] at hy
  have hs := clamp_of_mem (hy.1 0)
    ((apply_le_totalMass (ODE.mem_nonnegOrthant_iff.mpr hy.1) 0).trans (hy.2.trans hM))
  have hc := clamp_of_mem (hy.1 1) hye
  have hP : michaelisMentenP k₁ k_neg1 k₂ e_tot M y =
      michaelisMentenRawP k₁ k_neg1 k₂ e_tot y := by
    ext i j; simp [michaelisMentenP, michaelisMentenRawP, hs, hc]
  exact ⟨hP, by rw [michaelisMentenD_def, michaelisMentenRawD_def, hP]⟩

/-- Global Lipschitz continuity of `michaelisMentenP` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem lipschitzWith_michaelisMentenP {k₁ k_neg1 k₂ e_tot M : ℝ}
    (hk₁ : 0 ≤ k₁) (hk_neg1 : 0 ≤ k_neg1) (hk₂ : 0 ≤ k₂) (he_tot : 0 ≤ e_tot) (hM : 0 ≤ M) :
    LipschitzWith (max k_neg1 (max (k₁ * (e_tot + M)) k₂)).toNNReal
      (michaelisMentenP k₁ k_neg1 k₂ e_tot M) := by
  set L : ℝ := max k_neg1 (max (k₁ * (e_tot + M)) k₂)
  have hL0 : 0 ≤ L := le_max_of_le_left hk_neg1
  refine LipschitzWith.of_dist_le_mul fun x z ↦ ?_
  rw [Real.coe_toNNReal L hL0, dist_eq_norm, dist_eq_norm,
    Matrix.norm_le_iff (mul_nonneg hL0 (norm_nonneg _))]
  intro i j
  have hx (m : Fin 3) : |x m - z m| ≤ ‖x - z‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - z) m
  simp only [michaelisMentenP, Matrix.sub_apply, Matrix.of_apply]; split_ifs
  · rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hk_neg1]
    exact (mul_le_mul_of_nonneg_left ((abs_clamp_sub_le e_tot (x 1) (z 1)).trans (hx 1))
      hk_neg1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [Real.norm_eq_abs]
    set sx := max 0 (min (x 0) M); set sz := max 0 (min (z 0) M)
    set cx := max 0 (min (x 1) e_tot); set cz := max 0 (min (z 1) e_tot)
    have hsplit : k₁ * sx * (e_tot - cx) - k₁ * sz * (e_tot - cz) =
        k₁ * ((sx - sz) * (e_tot - cx) - sz * (cx - cz)) := by ring
    have he_cx : |e_tot - cx| ≤ e_tot := by
      rw [abs_of_nonneg (sub_nonneg.mpr (clamp_le he_tot (x 1)))]
      linarith [clamp_nonneg e_tot (x 1)]
    have hsz : |sz| ≤ M := by
      rw [abs_of_nonneg (clamp_nonneg M (z 0))]; exact clamp_le hM (z 0)
    have h1 : |(sx - sz) * (e_tot - cx)| ≤ ‖x - z‖ * e_tot := by
      rw [abs_mul]; exact mul_le_mul ((abs_clamp_sub_le M (x 0) (z 0)).trans (hx 0)) he_cx
        (abs_nonneg _) (norm_nonneg _)
    have h2 : |sz * (cx - cz)| ≤ M * ‖x - z‖ := by
      rw [abs_mul]; exact mul_le_mul hsz ((abs_clamp_sub_le e_tot (x 1) (z 1)).trans (hx 1))
        (abs_nonneg _) hM
    have h3 : |(sx - sz) * (e_tot - cx) - sz * (cx - cz)| ≤ (e_tot + M) * ‖x - z‖ := by
      linarith [abs_sub ((sx - sz) * (e_tot - cx)) (sz * (cx - cz))]
    rw [hsplit, abs_mul, abs_of_nonneg hk₁]
    exact (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h3 hk₁ :
      k₁ * _ ≤ k₁ * (e_tot + M) * ‖x - z‖).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hk₂]
    exact (mul_le_mul_of_nonneg_left ((abs_clamp_sub_le e_tot (x 1) (z 1)).trans (hx 1)) hk₂).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · simp only [sub_zero, norm_zero]; exact mul_nonneg hL0 (norm_nonneg _)

/-- Global Lipschitz continuity of `michaelisMentenD` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem lipschitzWith_michaelisMentenD {k₁ k_neg1 k₂ e_tot M : ℝ}
    (hk₁ : 0 ≤ k₁) (hk_neg1 : 0 ≤ k_neg1) (hk₂ : 0 ≤ k₂) (he_tot : 0 ≤ e_tot) (hM : 0 ≤ M) :
    LipschitzWith (max k_neg1 (max (k₁ * (e_tot + M)) k₂)).toNNReal
      (michaelisMentenD k₁ k_neg1 k₂ e_tot M) := by
  have hLP := lipschitzWith_michaelisMentenP hk₁ hk_neg1 hk₂ he_tot hM
  refine LipschitzWith.of_dist_le_mul fun x z ↦ ?_
  rw [dist_eq_norm, show michaelisMentenD k₁ k_neg1 k₂ e_tot M x -
    michaelisMentenD k₁ k_neg1 k₂ e_tot M z =
    (michaelisMentenP k₁ k_neg1 k₂ e_tot M x - michaelisMentenP k₁ k_neg1 k₂ e_tot M z)ᵀ by
      ext; simp [michaelisMentenD], Matrix.norm_transpose, ← dist_eq_norm]
  exact hLP.dist_le_mul x z

/-- `michaelisMentenP` and `michaelisMentenD` satisfy all standing PDS rate assumptions
`(A₁)–(A₄)` (`IsPDSRateSystem`) on `ODE.nonnegOrthant (Fin 3)`. -/
theorem isPDSRateSystem_michaelisMentenP {k₁ k_neg1 k₂ e_tot M : ℝ}
    (hk₁ : 0 ≤ k₁) (hk_neg1 : 0 ≤ k_neg1) (hk₂ : 0 ≤ k₂) (he_tot : 0 ≤ e_tot) (hM : 0 ≤ M) :
    IsPDSRateSystem (michaelisMentenP k₁ k_neg1 k₂ e_tot M)
      (michaelisMentenD k₁ k_neg1 k₂ e_tot M) := by
  have hLP := lipschitzWith_michaelisMentenP hk₁ hk_neg1 hk₂ he_tot hM
  have hLD := lipschitzWith_michaelisMentenD hk₁ hk_neg1 hk₂ he_tot hM
  have hP_nn (x : EuclideanSpace ℝ (Fin 3)) :
      (michaelisMentenP k₁ k_neg1 k₂ e_tot M x).IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]; intro i j; simp only [michaelisMentenP, Matrix.of_apply]
    split_ifs <;> [exact mul_nonneg hk_neg1 (clamp_nonneg e_tot (x 1));
      exact mul_nonneg (mul_nonneg hk₁ (clamp_nonneg M (x 0)))
        (sub_nonneg.mpr (clamp_le he_tot (x 1)));
      exact mul_nonneg hk₂ (clamp_nonneg e_tot (x 1)); exact le_rfl]
  rw [isPDSRateSystem_iff]
  refine ⟨⟨fun x _ ↦ ⟨hP_nn x, (hP_nn x).transpose⟩,
      hLP.continuous.continuousOn, hLD.continuous.continuousOn⟩,
    fun _ _ ↦ by simp [michaelisMentenD],
    fun _ _ i ↦ by fin_cases i <;> simp [michaelisMentenP, michaelisMentenD],
    fun x _ i j hxj ↦ ?_⟩
  simp only [michaelisMentenP, Matrix.of_apply]; split_ifs with h1 h2 h3
  · rw [h1.2] at hxj; rw [hxj, clamp_zero, mul_zero]
  · rw [h2.2] at hxj; rw [hxj, clamp_zero, mul_zero, zero_mul]
  · rw [h3.2] at hxj; rw [hxj, clamp_zero, mul_zero]
  · rfl

/-- Forward invariance of the physical complex bound `0 ≤ c(t) ≤ e_tot` and trajectory-level
equivalence with the unclamped polynomial CPDS: every controlled trajectory starting at
`y₀ ∈ ODE.nonnegOrthant (Fin 3)` with `y₀ 1 ≤ e_tot` and `totalMass y₀ ≤ M` satisfies
`0 ≤ y t 1 ∧ y t 1 ≤ e_tot`, remains in `invariantSubsimplex y₀`, and solves the exact unclamped
`michaelisMentenRawP` CPDS on `[t₀, ∞)`. -/
theorem michaelisMenten_complex_mem_Icc_and_solves_raw {N_ctrl : ℕ}
    {k₁ k_neg1 k₂ e_tot M : ℝ}
    (hk₁ : 0 ≤ k₁) (hk_neg1 : 0 ≤ k_neg1) (hk₂ : 0 ≤ k₂) (he_tot : 0 ≤ e_tot)
    {Pc Dc : EuclideanSpace ℝ (Fin N_ctrl) → Matrix (Fin 3) (Fin 3) ℝ}
    {A : Set (EuclideanSpace ℝ (Fin N_ctrl))}
    (hA : IsCompact A) (hPc : ContinuousOn Pc A) (hDc : ContinuousOn Dc A)
    (hPc_nn : ∀ a ∈ A, ∀ i j : Fin 3, i ≠ j → 0 ≤ Pc a i j)
    (hPcDc : ∀ a ∈ A, Pc a = (Dc a)ᵀ)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {y₀ : EuclideanSpace ℝ (Fin 3)}
    (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin 3)) (hy₀_e : y₀ 1 ≤ e_tot) (hM : totalMass y₀ ≤ M)
    {α : ℝ → EuclideanSpace ℝ (Fin N_ctrl)} (hα : α ∈ Dynamics.admissibleControls A)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hy : IsCPDSSolutionOn (michaelisMentenP k₁ k_neg1 k₂ e_tot M)
      (michaelisMentenD k₁ k_neg1 k₂ e_tot M) Pc Dc α t₀ y₀ y) :
    (∀ t ≥ t₀, y t ∈ invariantSubsimplex y₀ ∧ totalMass (y t) = totalMass y₀ ∧
      0 ≤ y t 1 ∧ y t 1 ≤ e_tot ∧
      michaelisMentenP k₁ k_neg1 k₂ e_tot M (y t) =
        michaelisMentenRawP k₁ k_neg1 k₂ e_tot (y t)) ∧
    IsCPDSSolutionOn (michaelisMentenRawP k₁ k_neg1 k₂ e_tot)
      (michaelisMentenRawD k₁ k_neg1 k₂ e_tot) Pc Dc α t₀ y₀ y := by
  have hM0 : 0 ≤ M := (totalMass_nonneg hy₀).trans hM
  let P := michaelisMentenP k₁ k_neg1 k₂ e_tot M; let D := michaelisMentenD k₁ k_neg1 k₂ e_tot M
  have hPDS := isPDSRateSystem_michaelisMentenP hk₁ hk_neg1 hk₂ he_tot hM0
  have hLP := lipschitzWith_michaelisMentenP hk₁ hk_neg1 hk₂ he_tot hM0
  have hLD := lipschitzWith_michaelisMentenD hk₁ hk_neg1 hk₂ he_tot hM0
  have htr : ∀ x ∈ ODE.nonnegOrthant (Fin 3), ∀ a ∈ A, (P x * ((Pc a)ᵀ - Dc a)).trace = 0 :=
    fun _ _ a ha ↦ by rw [hPcDc a ha, Matrix.transpose_transpose, sub_self, Matrix.mul_zero,
      Matrix.trace_zero]
  have hcons := isConservativeCPDS_of_transpose hPDS hLP hLD hA hPc hDc hPc_nn hPcDc
  have hc_le : ∀ t ≥ t₀, y t 1 ≤ e_tot := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ e_tot - y s 1; let E : ℝ → ℝ := fun s ↦ (min (g s) 0) ^ 2
    have hE_ac : AbsolutelyContinuousOnInterval E t₀ t :=
      ((LipschitzWith.const e_tot).lipschitzOnWith.absolutelyContinuousOnInterval.sub
        (ac_coord_fin (hy.absolutelyContinuousOnInterval ht) 1)).comp_of_contDiffAt
        fun _ _ ↦ contDiff_sq_min_zero_aux.contDiffAt
    have hE_t0 : E t₀ = 0 := by
      dsimp [E, g]; rw [hy.initial, min_eq_right (sub_nonneg.mpr hy₀_e), zero_pow two_ne_zero]
    have hd_nonpos : ∀ᵐ s ∂volume.restrict (Icc t₀ t), deriv E s ≤ 0 := by
      filter_upwards [hy.ae_hasDerivAt ht, ae_restrict_mem measurableSet_Icc] with s hys hs
      have hdg : HasDerivAt g (-cpdsField P D Pc Dc (y s) (α s) 1) s := by
        simpa using (hasDerivAt_coord_fin hys 1).const_sub e_tot
      rw [(by simpa only [Function.comp_def, mul_assoc] using
        (hasDerivAt_sq_min_zero_aux (g s)).comp s hdg : HasDerivAt E _ s).deriv]
      rcases le_or_gt 0 (g s) with hge | hlt
      · rw [min_eq_right hge]; simp
      · have hcl : max 0 (min (y s 1) e_tot) = e_tot :=
          clamp_of_ge he_tot (by dsimp [g] at hlt; linarith)
        have hP1 : ∀ j : Fin 3, P (y s) 1 j = 0 := fun j ↦ by
          fin_cases j <;> simp [P, michaelisMentenP, hcl]
        have hαs : α s ∈ A := hα.2 s (ht₀.trans hs.1)
        have hflux_nonpos : cpdsField P D Pc Dc (y s) (α s) 1 ≤ 0 := by
          rw [cpdsField_apply]; refine Finset.sum_nonpos fun j _ ↦ ?_
          rw [hP1 j, zero_mul, zero_sub, neg_nonpos]
          by_cases hj1 : j = 1
          · subst hj1
            rw [show D (y s) 1 1 = 0 by simp [D, michaelisMentenD, michaelisMentenP],
              zero_mul]
          · have hD_nn : 0 ≤ D (y s) 1 j := by
              fin_cases j
              · change 0 ≤ k_neg1 * max 0 (min (y s 1) e_tot)
                rw [hcl]; exact mul_nonneg hk_neg1 he_tot
              · exact absurd rfl hj1
              · change 0 ≤ k₂ * max 0 (min (y s 1) e_tot)
                rw [hcl]; exact mul_nonneg hk₂ he_tot
            have hDc_nn : 0 ≤ Dc (α s) 1 j := by
              rw [show Dc (α s) = (Pc (α s))ᵀ by rw [hPcDc (α s) hαs, Matrix.transpose_transpose],
                Matrix.transpose_apply]
              exact hPc_nn (α s) hαs j 1 hj1
            exact mul_nonneg hD_nn hDc_nn
        nlinarith [min_le_right (g s) 0]
    have hE_le : E t - E t₀ ≤ 0 := by
      rw [← hE_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := t₀) (b := t)]
      exact intervalIntegral.integral_mono_ae_restrict ht hE_ac.intervalIntegrable_deriv
        intervalIntegrable_const hd_nonpos
    have hg0 : 0 ≤ g t :=
      min_eq_right_iff.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    dsimp [g] at hg0; linarith
  have hmain : ∀ t ≥ t₀, y t ∈ invariantSubsimplex y₀ ∧ totalMass (y t) = totalMass y₀ ∧
      0 ≤ y t 1 ∧ y t 1 ≤ e_tot ∧
      P (y t) = michaelisMentenRawP k₁ k_neg1 k₂ e_tot (y t) := fun t ht ↦ by
    have hsub := (cpds_mem_invariantSubsimplex_of_trace_eq_zero hPDS hLP hLD hA hPc hDc hPc_nn htr
      ht₀ (self_mem_invariantSubsimplex hy₀) hα hy ht).1
    have hye := hc_le t ht
    exact ⟨hsub, hcons.totalMass_eq ht₀ hy₀ hα hy ht, (mem_invariantSubsimplex_iff.mp hsub).1 1,
      hye, (michaelisMentenP_eq_raw hM hsub hye).1⟩
  refine ⟨hmain, isCPDSSolutionOn_iff.mpr ⟨hy.initial, fun T hT ↦
    ⟨hy.absolutelyContinuousOnInterval hT, ?_⟩⟩⟩
  filter_upwards [hy.ae_hasDerivAt hT, ae_restrict_mem measurableSet_Icc] with s hys hs
  obtain ⟨hsub, -, -, hye, _⟩ := hmain s hs.1
  obtain ⟨hP_eq, hD_eq⟩ := michaelisMentenP_eq_raw (k₁ := k₁) (k_neg1 := k_neg1) (k₂ := k₂)
    hM hsub hye
  have hcf : cpdsField P D Pc Dc (y s) (α s) = cpdsField (michaelisMentenRawP k₁ k_neg1 k₂ e_tot)
      (michaelisMentenRawD k₁ k_neg1 k₂ e_tot) Pc Dc (y s) (α s) := by
    ext i; simp only [cpdsField_apply, P, D, hP_eq, hD_eq]
  rwa [hcf] at hys

end ClampedMM

/-! ### 5. Modified Arrhenius temperature modulation and optimal control problem -/

section ArrheniusAndOptimalControl

/-- Modified Arrhenius temperature factor `√T * exp(-Ea / (R * T))` modulating kinetic reaction
rates under absolute temperature `T > 0` and gas constant `R > 0`. -/
noncomputable def arrheniusFactor (Ea R T : ℝ) : ℝ := Real.sqrt T * Real.exp (-Ea / (R * T))
theorem arrheniusFactor_def (Ea R T : ℝ) :
    arrheniusFactor Ea R T = Real.sqrt T * Real.exp (-Ea / (R * T)) := rfl

/-- For `T > 0`, `arrheniusFactor Ea R T > 0`. -/
theorem arrheniusFactor_pos (Ea R : ℝ) {T : ℝ} (hT : 0 < T) : 0 < arrheniusFactor Ea R T :=
  mul_pos (Real.sqrt_pos.mpr hT) (Real.exp_pos _)

/-- Scaling invariance in terms of the reduced activation temperature `θ = Ea / R`: for `R ≠ 0`,
`arrheniusFactor (θ * R) R T = √T * exp(-θ / T)`. -/
theorem arrheniusFactor_mul_gasConst {R : ℝ} (hR : R ≠ 0) (θ T : ℝ) :
    arrheniusFactor (θ * R) R T = Real.sqrt T * Real.exp (-θ / T) := by
  rw [arrheniusFactor_def]; congr 2; rw [neg_div, neg_div, mul_comm R T, mul_div_mul_right θ T hR]

/-- Compact temperature control interval `A = {a ∈ ℝ¹ | Tmin ≤ a 0 ∧ a 0 ≤ Tmax}`. -/
def temperatureControlSet (Tmin Tmax : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {a | Tmin ≤ a 0 ∧ a 0 ≤ Tmax}
theorem temperatureControlSet_def (Tmin Tmax : ℝ) :
    temperatureControlSet Tmin Tmax = {a | Tmin ≤ a 0 ∧ a 0 ≤ Tmax} := rfl
@[simp, grind =] theorem mem_temperatureControlSet_iff {Tmin Tmax : ℝ}
    {a : EuclideanSpace ℝ (Fin 1)} :
    a ∈ temperatureControlSet Tmin Tmax ↔ Tmin ≤ a 0 ∧ a 0 ≤ Tmax := Iff.rfl

/-- `temperatureControlSet Tmin Tmax` coincides with `ODE.boxCube (Fin 1) Tmin Tmax`. -/
theorem temperatureControlSet_eq_boxCube (Tmin Tmax : ℝ) :
    temperatureControlSet Tmin Tmax = ODE.boxCube (Fin 1) Tmin Tmax := by
  ext a; simp only [mem_temperatureControlSet_iff, ODE.mem_boxCube_iff]
  exact ⟨fun ha i ↦ by fin_cases i; exact ha, fun ha ↦ ha 0⟩

/-- Compactness of `temperatureControlSet Tmin Tmax`. -/
theorem isCompact_temperatureControlSet (Tmin Tmax : ℝ) :
    IsCompact (temperatureControlSet Tmin Tmax) := by
  rw [temperatureControlSet_eq_boxCube]
  refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 1) Tmin Tmax)
    (isBounded_iff_forall_norm_le.mpr ⟨max |Tmin| |Tmax|, fun a ha ↦ ?_⟩)
  have hM : 0 ≤ max |Tmin| |Tmax| := le_max_of_le_left (abs_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg a) hM, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    ← sq_abs (a 0)]
  have ha0 := ODE.mem_boxCube_iff.mp ha 0
  exact (sq_le_sq₀ (abs_nonneg _) hM).mpr (abs_le.mpr
    ⟨by linarith [neg_abs_le Tmin, le_max_left |Tmin| |Tmax|],
     by linarith [le_abs_self Tmax, le_max_right |Tmin| |Tmax|]⟩)

/-- Nonemptiness of `temperatureControlSet Tmin Tmax` when `Tmin ≤ Tmax`. -/
theorem nonempty_temperatureControlSet {Tmin Tmax : ℝ} (hT : Tmin ≤ Tmax) :
    (temperatureControlSet Tmin Tmax).Nonempty := ⟨WithLp.toLp 2 ![Tmin], le_rfl, hT⟩

/-- Modified Arrhenius production control modulation matrix `Pc(a)` on `Fin 3`. -/
noncomputable def michaelisMentenPc (Ea₁ Ea_neg1 Ea₂ R : ℝ)
    (a : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then arrheniusFactor Ea_neg1 R (a 0)
    else if i = 1 ∧ j = 0 then arrheniusFactor Ea₁ R (a 0)
    else if i = 2 ∧ j = 1 then arrheniusFactor Ea₂ R (a 0) else 0
theorem michaelisMentenPc_def (Ea₁ Ea_neg1 Ea₂ R : ℝ) (a : EuclideanSpace ℝ (Fin 1)) :
    michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R a = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then arrheniusFactor Ea_neg1 R (a 0)
      else if i = 1 ∧ j = 0 then arrheniusFactor Ea₁ R (a 0)
      else if i = 2 ∧ j = 1 then arrheniusFactor Ea₂ R (a 0) else 0 := rfl

/-- Modified Arrhenius destruction control modulation matrix `Dc(a) = Pc(a)ᵀ`. -/
noncomputable def michaelisMentenDc (Ea₁ Ea_neg1 Ea₂ R : ℝ)
    (a : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R a)ᵀ
theorem michaelisMentenDc_def (Ea₁ Ea_neg1 Ea₂ R : ℝ) (a : EuclideanSpace ℝ (Fin 1)) :
    michaelisMentenDc Ea₁ Ea_neg1 Ea₂ R a = (michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R a)ᵀ := rfl

@[simp, grind =] theorem michaelisMentenPc_zero_one (Ea₁ Ea_neg1 Ea₂ R : ℝ)
    (a : EuclideanSpace ℝ (Fin 1)) :
    michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R a 0 1 = arrheniusFactor Ea_neg1 R (a 0) := by
  simp [michaelisMentenPc]
@[simp, grind =] theorem michaelisMentenPc_one_zero (Ea₁ Ea_neg1 Ea₂ R : ℝ)
    (a : EuclideanSpace ℝ (Fin 1)) :
    michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R a 1 0 = arrheniusFactor Ea₁ R (a 0) := by
  simp [michaelisMentenPc]
@[simp, grind =] theorem michaelisMentenPc_two_one (Ea₁ Ea_neg1 Ea₂ R : ℝ)
    (a : EuclideanSpace ℝ (Fin 1)) :
    michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R a 2 1 = arrheniusFactor Ea₂ R (a 0) := by
  simp [michaelisMentenPc]

private lemma continuousOn_arrhenius_comp (Ea : ℝ) {R Tmin Tmax : ℝ}
    (hR : 0 < R) (hTmin : 0 < Tmin) :
    ContinuousOn (fun a : EuclideanSpace ℝ (Fin 1) ↦ arrheniusFactor Ea R (a 0))
      (temperatureControlSet Tmin Tmax) := by
  have hp0 : ContinuousOn (fun a : EuclideanSpace ℝ (Fin 1) ↦ a 0)
      (temperatureControlSet Tmin Tmax) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousOn
  exact (Real.continuous_sqrt.comp_continuousOn hp0).mul (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.div (continuousOn_const.mul hp0) fun a ha ↦
      (mul_pos hR (lt_of_lt_of_le hTmin ha.1)).ne'))

/-- Continuity of `michaelisMentenPc` on `temperatureControlSet Tmin Tmax` for `0 < R` and
`0 < Tmin`. -/
theorem continuousOn_michaelisMentenPc (Ea₁ Ea_neg1 Ea₂ : ℝ) {R Tmin : ℝ} (Tmax : ℝ)
    (hR : 0 < R) (hTmin : 0 < Tmin) :
    ContinuousOn (michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R) (temperatureControlSet Tmin Tmax) := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp only [michaelisMentenPc, Matrix.of_apply]
  split_ifs <;> [exact continuousOn_arrhenius_comp Ea_neg1 hR hTmin;
    exact continuousOn_arrhenius_comp Ea₁ hR hTmin;
    exact continuousOn_arrhenius_comp Ea₂ hR hTmin; exact continuousOn_const]

/-- Continuity of `michaelisMentenDc` on `temperatureControlSet Tmin Tmax` for `0 < R` and
`0 < Tmin`. -/
theorem continuousOn_michaelisMentenDc (Ea₁ Ea_neg1 Ea₂ : ℝ) {R Tmin : ℝ} (Tmax : ℝ)
    (hR : 0 < R) (hTmin : 0 < Tmin) :
    ContinuousOn (michaelisMentenDc Ea₁ Ea_neg1 Ea₂ R) (temperatureControlSet Tmin Tmax) :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    (continuous_apply i).comp_continuousOn ((continuous_apply j).comp_continuousOn
      (continuousOn_michaelisMentenPc Ea₁ Ea_neg1 Ea₂ Tmax hR hTmin))

/-- Entrywise nonnegativity of `michaelisMentenPc` on `temperatureControlSet Tmin Tmax` when
`0 < Tmin`. -/
theorem michaelisMentenPc_nonneg (Ea₁ Ea_neg1 Ea₂ R : ℝ) {Tmin Tmax : ℝ} (hTmin : 0 < Tmin)
    {a : EuclideanSpace ℝ (Fin 1)} (ha : a ∈ temperatureControlSet Tmin Tmax) (i j : Fin 3) :
    0 ≤ michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R a i j := by
  have ha0 : 0 < a 0 := lt_of_lt_of_le hTmin ha.1
  simp only [michaelisMentenPc, Matrix.of_apply]
  split_ifs <;> [exact (arrheniusFactor_pos Ea_neg1 R ha0).le;
    exact (arrheniusFactor_pos Ea₁ R ha0).le;
    exact (arrheniusFactor_pos Ea₂ R ha0).le; exact le_rfl]

/-- Exact componentwise identity between the Hadamard-modulated CPDS vector field and the
temperature-controlled Michaelis–Menten system. -/
theorem cpdsField_michaelisMentenRaw_eq (k₁ k_neg1 k₂ e_tot Ea₁ Ea_neg1 Ea₂ R : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 1)) :
    let F := cpdsField (michaelisMentenRawP k₁ k_neg1 k₂ e_tot)
      (michaelisMentenRawD k₁ k_neg1 k₂ e_tot)
      (michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R) (michaelisMentenDc Ea₁ Ea_neg1 Ea₂ R) y a
    F 0 = Real.sqrt (a 0) * (-k₁ * Real.exp (-Ea₁ / (R * a 0)) * y 0 * (e_tot - y 1) +
        k_neg1 * Real.exp (-Ea_neg1 / (R * a 0)) * y 1) ∧
      F 1 = Real.sqrt (a 0) * (k₁ * Real.exp (-Ea₁ / (R * a 0)) * y 0 * (e_tot - y 1) -
        (k_neg1 * Real.exp (-Ea_neg1 / (R * a 0)) + k₂ * Real.exp (-Ea₂ / (R * a 0))) * y 1) ∧
      F 2 = k₂ * Real.sqrt (a 0) * Real.exp (-Ea₂ / (R * a 0)) * y 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [cpdsField_apply, Fin.sum_univ_three, michaelisMentenRawP, michaelisMentenRawD,
      michaelisMentenPc, michaelisMentenDc, arrheniusFactor] <;> ring

/-- Quadratic temperature running cost `ℓ(x, a, t) = w₁ * ((a 0 - Tamb) / Tmax) ^ 2`. -/
noncomputable def enzymeRunningCost (w₁ Tamb Tmax : ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
  fun _ a _ ↦ w₁ * ((a 0 - Tamb) / Tmax) ^ 2
theorem enzymeRunningCost_def (w₁ Tamb Tmax : ℝ) :
    enzymeRunningCost w₁ Tamb Tmax = fun _ a _ ↦ w₁ * ((a 0 - Tamb) / Tmax) ^ 2 := rfl
@[simp, grind =] theorem enzymeRunningCost_apply (w₁ Tamb Tmax : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    enzymeRunningCost w₁ Tamb Tmax x a t = w₁ * ((a 0 - Tamb) / Tmax) ^ 2 := rfl

/-- Clamped bounded terminal cost `φ(y) = w₂ * (1 - clamp_{[0,1]}(y 2)) ^ 2` for final product
maximization, coinciding identically with `w₂ * (1 - y 2) ^ 2` whenever `y 2 ∈ [0, 1]`. -/
noncomputable def enzymeTerminalCost (w₂ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  w₂ * (1 - max 0 (min (y 2) 1)) ^ 2
theorem enzymeTerminalCost_def (w₂ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    enzymeTerminalCost w₂ y = w₂ * (1 - max 0 (min (y 2) 1)) ^ 2 := rfl
@[simp, grind =] theorem enzymeTerminalCost_apply (w₂ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    enzymeTerminalCost w₂ y = w₂ * (1 - max 0 (min (y 2) 1)) ^ 2 := rfl

/-- When `y 2 ∈ [0, 1]`, `enzymeTerminalCost w₂ y = w₂ * (1 - y 2) ^ 2`. -/
theorem enzymeTerminalCost_of_mem_Icc (w₂ : ℝ) {y : EuclideanSpace ℝ (Fin 3)}
    (hy0 : 0 ≤ y 2) (hy1 : y 2 ≤ 1) : enzymeTerminalCost w₂ y = w₂ * (1 - y 2) ^ 2 := by
  rw [enzymeTerminalCost_apply, clamp_of_mem hy0 hy1]

/-- On `invariantSubsimplex y₀` with `totalMass y₀ ≤ 1`, `enzymeTerminalCost w₂ y` equals
`w₂ * (1 - y 2) ^ 2` identically. -/
theorem enzymeTerminalCost_of_mem_invariantSubsimplex (w₂ : ℝ)
    {y₀ y : EuclideanSpace ℝ (Fin 3)} (hmass : totalMass y₀ ≤ 1)
    (hy : y ∈ invariantSubsimplex y₀) : enzymeTerminalCost w₂ y = w₂ * (1 - y 2) ^ 2 := by
  rw [mem_invariantSubsimplex_iff] at hy
  exact enzymeTerminalCost_of_mem_Icc w₂ (hy.1 2)
    ((apply_le_totalMass (ODE.mem_nonnegOrthant_iff.mpr hy.1) 2).trans (hy.2.trans hmass))

private lemma uniformContinuousOn_and_bdd_enzymeRunningCost (w₁ Tamb Tmax Tmin tf : ℝ) :
    UniformContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) × ℝ ↦
        enzymeRunningCost w₁ Tamb Tmax p.1 p.2.1 p.2.2)
      (univ ×ˢ temperatureControlSet Tmin Tmax ×ˢ Icc 0 tf) ∧
    ∃ Mℓ ≥ 0, ∀ z : EuclideanSpace ℝ (Fin 3), ∀ a ∈ temperatureControlSet Tmin Tmax,
      ∀ s ∈ Icc 0 tf, |enzymeRunningCost w₁ Tamb Tmax z a s| ≤ Mℓ := by
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun a ↦ w₁ * ((a 0 - Tamb) / Tmax) ^ 2
  have hg_cont : Continuous g := by
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous; dsimp [g]; fun_prop
  have hA := isCompact_temperatureControlSet Tmin Tmax
  obtain ⟨B, hB⟩ := hA.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨(hA.uniformContinuousOn_of_continuous hg_cont.continuousOn).comp
    (uniformContinuous_fst.comp uniformContinuous_snd).uniformContinuousOn fun _ hp ↦ hp.2.1,
    max B 0, le_max_right B 0, fun _ a ha _ _ ↦ ?_⟩
  simpa only [enzymeRunningCost_apply, Real.norm_eq_abs] using (hB a ha).trans (le_max_left B 0)

private lemma lipschitz_and_bdd_enzymeTerminalCost (w₂ : ℝ) :
    LipschitzWith (2 * |w₂|).toNNReal (enzymeTerminalCost w₂) ∧
      UniformContinuous (enzymeTerminalCost w₂) ∧
      ∀ y : EuclideanSpace ℝ (Fin 3), |enzymeTerminalCost w₂ y| ≤ |w₂| := by
  have hbdd : ∀ y : EuclideanSpace ℝ (Fin 3), |enzymeTerminalCost w₂ y| ≤ |w₂| := fun y ↦ by
    rw [enzymeTerminalCost_apply, abs_mul]
    have hc0 := clamp_nonneg 1 (y 2); have hc1 := clamp_le zero_le_one (y 2)
    exact (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith : |(1 - max 0 (min (y 2) 1)) ^ 2| ≤ 1)
      (abs_nonneg w₂)).trans_eq (mul_one _)
  have hlip : LipschitzWith (2 * |w₂|).toNNReal (enzymeTerminalCost w₂) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm,
      enzymeTerminalCost_apply, enzymeTerminalCost_apply, ← mul_sub, abs_mul]
    set cx := max 0 (min (x 2) 1); set cy := max 0 (min (y 2) 1)
    have hsum2 : |2 - cx - cy| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith [clamp_le zero_le_one (x 2), clamp_le zero_le_one (y 2)],
        by linarith [clamp_nonneg 1 (x 2), clamp_nonneg 1 (y 2)]⟩
    have hdiff : |cy - cx| ≤ ‖x - y‖ := by
      rw [abs_sub_comm]
      exact (abs_clamp_sub_le 1 (x 2) (y 2)).trans
        (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 2)
    rw [show (1 - cx) ^ 2 - (1 - cy) ^ 2 = (cy - cx) * (2 - cx - cy) by ring, abs_mul]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hdiff hsum2 (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
  exact ⟨hlip, hlip.uniformContinuous, hbdd⟩

/-- Unclamped Bolza cost representation: for any `y₀ ∈ ODE.nonnegOrthant (Fin 3)` with
`y₀ 1 ≤ e_tot`, `totalMass y₀ ≤ 1`, and `1 ≤ M`, along every admissible temperature control
`α ∈ Dynamics.admissibleControls (temperatureControlSet Tmin Tmax)`, `Dynamics.bolzaObjective`
coincides with `(∫ s in t₀..tf, w₁ * ((α s 0 - Tamb) / Tmax) ^ 2) + w₂ * (1 - y tf 2) ^ 2`
where `y` solves the exact unclamped Arrhenius-modulated Michaelis–Menten CPDS. -/
theorem enzymeBolzaObjective_eq_unclamped
    {k₁ k_neg1 k₂ e_tot M Ea₁ Ea_neg1 Ea₂ R Tmin Tmax Tamb w₁ w₂ t₀ tf : ℝ}
    (hk₁ : 0 ≤ k₁) (hk_neg1 : 0 ≤ k_neg1) (hk₂ : 0 ≤ k₂) (he_tot : 0 ≤ e_tot) (h1M : 1 ≤ M)
    (hR : 0 < R) (hTmin : 0 < Tmin) (ht₀ : 0 ≤ t₀) (htf : t₀ ≤ tf)
    {y₀ : EuclideanSpace ℝ (Fin 3)} (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hy₀_e : y₀ 1 ≤ e_tot) (hmass : totalMass y₀ ≤ 1)
    {α : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hα : α ∈ Dynamics.admissibleControls (temperatureControlSet Tmin Tmax)) :
    let F := cpdsField (michaelisMentenP k₁ k_neg1 k₂ e_tot M)
      (michaelisMentenD k₁ k_neg1 k₂ e_tot M)
      (michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R) (michaelisMentenDc Ea₁ Ea_neg1 Ea₂ R)
    let y := Dynamics.controlledSol F α t₀ y₀
    IsCPDSSolutionOn (michaelisMentenRawP k₁ k_neg1 k₂ e_tot)
        (michaelisMentenRawD k₁ k_neg1 k₂ e_tot)
        (michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R) (michaelisMentenDc Ea₁ Ea_neg1 Ea₂ R) α t₀ y₀ y ∧
      Dynamics.bolzaObjective F (enzymeRunningCost w₁ Tamb Tmax) (enzymeTerminalCost w₂)
          tf y₀ t₀ α =
        (∫ s in t₀..tf, w₁ * ((α s 0 - Tamb) / Tmax) ^ 2) + w₂ * (1 - y tf 2) ^ 2 := by
  intro F y
  have hM0 : 0 ≤ M := by linarith
  have hLP := lipschitzWith_michaelisMentenP hk₁ hk_neg1 hk₂ he_tot hM0
  have hLD := lipschitzWith_michaelisMentenD hk₁ hk_neg1 hk₂ he_tot hM0
  have hA := isCompact_temperatureControlSet Tmin Tmax
  have hPc := continuousOn_michaelisMentenPc Ea₁ Ea_neg1 Ea₂ Tmax hR hTmin
  have hDc := continuousOn_michaelisMentenDc Ea₁ Ea_neg1 Ea₂ Tmax hR hTmin
  have hPc_nn : ∀ a ∈ temperatureControlSet Tmin Tmax, ∀ i j : Fin 3, i ≠ j →
      0 ≤ michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R a i j :=
    fun _ ha i j _ ↦ michaelisMentenPc_nonneg Ea₁ Ea_neg1 Ea₂ R hTmin ha i j
  have hPcDc : ∀ a ∈ temperatureControlSet Tmin Tmax,
      michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R a = (michaelisMentenDc Ea₁ Ea_neg1 Ea₂ R a)ᵀ :=
    fun _ _ ↦ by simp [michaelisMentenDc]
  have hy_sol := isCPDSSolutionOn_controlledSol hLP hLD hA hPc hDc ht₀ hα y₀
  obtain ⟨hinv, hraw⟩ := michaelisMenten_complex_mem_Icc_and_solves_raw
    hk₁ hk_neg1 hk₂ he_tot hA hPc hDc hPc_nn hPcDc ht₀ hy₀ hy₀_e (hmass.trans h1M) hα hy_sol
  refine ⟨hraw, ?_⟩
  rw [Dynamics.bolzaObjective_def,
    enzymeTerminalCost_of_mem_invariantSubsimplex w₂ hmass (hinv tf htf).1]
  rfl

/-- **Value-function time-monotonicity**: for any nonnegative initial state
`y₀ ∈ ODE.nonnegOrthant (Fin 3)` with `totalMass y₀ ≤ 1` and ambient temperature
`Tamb ∈ [Tmin, Tmax]` (`0 < Tmin`), `t ↦ valueFunction ... y₀ t` is monotone nondecreasing on
`[0, tf]`. -/
theorem monotoneOn_enzymeValueFunction
    {k₁ k_neg1 k₂ e_tot M Ea₁ Ea_neg1 Ea₂ R Tmin Tmax Tamb : ℝ} (w₁ : ℝ) {w₂ tf : ℝ}
    (hk₁ : 0 ≤ k₁) (hk_neg1 : 0 ≤ k_neg1) (hk₂ : 0 ≤ k₂) (he_tot : 0 ≤ e_tot) (hM : 0 ≤ M)
    (hR : 0 < R) (hTmin : 0 < Tmin) (hTamb_lo : Tmin ≤ Tamb) (hTamb_hi : Tamb ≤ Tmax)
    (hw₂ : 0 ≤ w₂) {y₀ : EuclideanSpace ℝ (Fin 3)} (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin 3))
    (hmass : totalMass y₀ ≤ 1) :
    let F := cpdsField (michaelisMentenP k₁ k_neg1 k₂ e_tot M)
      (michaelisMentenD k₁ k_neg1 k₂ e_tot M)
      (michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R) (michaelisMentenDc Ea₁ Ea_neg1 Ea₂ R)
    MonotoneOn (Dynamics.valueFunction F (temperatureControlSet Tmin Tmax)
      (enzymeRunningCost w₁ Tamb Tmax) (enzymeTerminalCost w₂) tf y₀) (Icc 0 tf) := by
  intro F t₁ ht₁ t₂ ht₂ ht₁₂
  set A := temperatureControlSet Tmin Tmax; set ℓ := enzymeRunningCost w₁ Tamb Tmax
  set φ := enzymeTerminalCost w₂
  have hA_ne := nonempty_temperatureControlSet (hTamb_lo.trans hTamb_hi)
  have hA := isCompact_temperatureControlSet Tmin Tmax
  have hPDS := isPDSRateSystem_michaelisMentenP hk₁ hk_neg1 hk₂ he_tot hM
  have hLP := lipschitzWith_michaelisMentenP hk₁ hk_neg1 hk₂ he_tot hM
  have hLD := lipschitzWith_michaelisMentenD hk₁ hk_neg1 hk₂ he_tot hM
  have hPc := continuousOn_michaelisMentenPc Ea₁ Ea_neg1 Ea₂ Tmax hR hTmin
  have hDc := continuousOn_michaelisMentenDc Ea₁ Ea_neg1 Ea₂ Tmax hR hTmin
  have hF_cont := continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  obtain ⟨hℓ_uc, hℓ_bdd⟩ := uniformContinuousOn_and_bdd_enzymeRunningCost w₁ Tamb Tmax Tmin tf
  obtain ⟨-, -, hφ_abs⟩ := lipschitz_and_bdd_enzymeTerminalCost w₂
  have hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ := ⟨|w₂|, abs_nonneg w₂, hφ_abs⟩
  rw [Dynamics.le_valueFunction_iff hA_ne hA hF_cont hF_lip hℓ_uc.continuousOn hℓ_bdd hφ_bdd
    ht₂.1 ht₂.2 y₀]
  intro α hα
  set δ := t₂ - t₁; set τ := tf - δ
  have ht₁τ : t₁ ≤ τ := by dsimp [τ, δ]; linarith [ht₂.2]
  have hτtf : τ ≤ tf := by dsimp [τ, δ]; linarith [ht₁₂]
  let aAmb : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Tamb]
  have haAmb : aAmb ∈ A := ⟨hTamb_lo, hTamb_hi⟩
  let αShift : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ α (s + δ)
  have hαShift : αShift ∈ Dynamics.admissibleControls A :=
    Dynamics.mem_admissibleControls_iff.mpr ⟨(Dynamics.mem_admissibleControls_iff.mp hα).1.comp
      (measurable_id.add_const δ), fun s hs ↦
        (Dynamics.mem_admissibleControls_iff.mp hα).2 (s + δ) (by dsimp [δ]; linarith)⟩
  let β := Dynamics.switchControl αShift (fun _ ↦ aAmb) τ
  have hβ := Dynamics.switchControl_mem_admissibleControls hαShift
    (Dynamics.const_mem_admissibleControls haAmb) τ
  suffices hobj : Dynamics.bolzaObjective F ℓ φ tf y₀ t₁ β ≤
      Dynamics.bolzaObjective F ℓ φ tf y₀ t₂ α from
    (Dynamics.valueFunction_le_bolzaObjective hA hF_cont hF_lip hℓ_uc.continuousOn hℓ_bdd hφ_bdd
      ht₁.1 ht₁.2 y₀ hβ).trans hobj
  have hsw := Dynamics.bolzaObjective_switchControl (φ := φ) hA hF_cont hF_lip hℓ_uc.continuousOn
    hαShift (Dynamics.const_mem_admissibleControls haAmb) ht₁.1 ht₁τ hτtf y₀
  change Dynamics.bolzaObjective F ℓ φ tf y₀ t₁ β = _ at hsw
  let z₂ := Dynamics.controlledSol F α t₂ y₀
  have hz_shift : EqOn (fun r ↦ z₂ (r + δ)) (Dynamics.controlledSol F αShift t₁ y₀) (Icc t₁ τ) := by
    refine Dynamics.eqOn_controlledSol_of_eq_add_intervalIntegral_Icc hA hF_cont hF_lip hαShift
      ht₁.1 ht₁τ ((Dynamics.continuousOn_controlledSol_Icc hA hF_cont hF_lip hα ht₂.1 ht₂.2 y₀).comp
        (continuous_id.add continuous_const).continuousOn
        fun r hr ↦ ⟨by dsimp [δ]; linarith [hr.1], by dsimp [τ, δ] at hr; linarith [hr.2]⟩)
      fun r hr ↦ ?_
    have hsol₂ := Dynamics.controlledSol_eq_add_intervalIntegral hA hF_cont hF_lip hα ht₂.1
      (by dsimp [δ]; linarith [hr.1] : t₂ ≤ r + δ) y₀
    have hchg := intervalIntegral.integral_comp_add_right
      (fun u ↦ F (z₂ u) (α u)) δ (a := t₁) (b := r)
    rw [show t₁ + δ = t₂ by dsimp [δ]; ring] at hchg
    change z₂ (r + δ) = y₀ + ∫ s in t₁..r, F (z₂ (s + δ)) (α (s + δ))
    rw [hchg, ← hsol₂]
  have hτ_eq : Dynamics.controlledSol F αShift t₁ y₀ τ = z₂ tf := by
    have h1 := (hz_shift ⟨ht₁τ, le_rfl⟩).symm; dsimp only at h1
    rwa [show τ + δ = tf by dsimp [τ, δ]; ring] at h1
  have hrun_shift : (∫ s in t₁..τ, ℓ (Dynamics.controlledSol F αShift t₁ y₀ s) (αShift s) s) =
      ∫ u in t₂..tf, ℓ (z₂ u) (α u) u := by
    simp only [ℓ, enzymeRunningCost_apply, αShift]
    have hchg := intervalIntegral.integral_comp_add_right
      (fun u ↦ w₁ * ((α u 0 - Tamb) / Tmax) ^ 2) δ (a := t₁) (b := τ)
    rwa [show t₁ + δ = t₂ by dsimp [δ]; ring, show τ + δ = tf by dsimp [τ, δ]; ring] at hchg
  have hrun_amb : (∫ s in τ..tf,
      ℓ (Dynamics.controlledSol F (fun _ ↦ aAmb) τ (z₂ tf) s) aAmb s) = 0 := by
    have ha0 : aAmb 0 = Tamb := rfl; simp [ℓ, enzymeRunningCost_apply, ha0]
  let zAmb := Dynamics.controlledSol F (fun _ ↦ aAmb) τ (z₂ tf)
  have hPc_nn : ∀ a ∈ A, ∀ i j : Fin 3, i ≠ j →
      0 ≤ michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R a i j :=
    fun _ ha i j _ ↦ michaelisMentenPc_nonneg Ea₁ Ea_neg1 Ea₂ R hTmin ha i j
  have htr : ∀ x ∈ ODE.nonnegOrthant (Fin 3), ∀ a ∈ A,
      (michaelisMentenP k₁ k_neg1 k₂ e_tot M x * ((michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R a)ᵀ -
        michaelisMentenDc Ea₁ Ea_neg1 Ea₂ R a)).trace = 0 := fun _ _ _ _ ↦ by
    simp [michaelisMentenDc]
  have hz₂_tf_sub := (cpds_mem_invariantSubsimplex_of_trace_eq_zero hPDS hLP hLD hA hPc hDc
    hPc_nn htr ht₂.1 (self_mem_invariantSubsimplex hy₀) hα
    (isCPDSSolutionOn_controlledSol hLP hLD hA hPc hDc ht₂.1 hα y₀) ht₂.2).1
  have hzAmb_sol := isCPDSSolutionOn_controlledSol hLP hLD hA hPc hDc (ht₁.1.trans ht₁τ)
    (Dynamics.const_mem_admissibleControls haAmb) (z₂ tf)
  have hzAmb_tf_sub := (cpds_mem_invariantSubsimplex_of_trace_eq_zero hPDS hLP hLD hA hPc hDc
    hPc_nn htr (ht₁.1.trans ht₁τ) hz₂_tf_sub
    (Dynamics.const_mem_admissibleControls haAmb) hzAmb_sol hτtf).1
  have hp_mono : z₂ tf 2 ≤ zAmb tf 2 := by
    have hp_ac := ac_coord_fin (hzAmb_sol.absolutelyContinuousOnInterval hτtf) 2
    have hp_d : ∀ᵐ s ∂volume.restrict (Icc τ tf), 0 ≤ deriv (fun r ↦ zAmb r 2) s := by
      filter_upwards [hzAmb_sol.ae_hasDerivAt hτtf] with s hzs
      rw [(hasDerivAt_coord_fin hzs 2).deriv, show F (zAmb s) aAmb 2 =
        k₂ * max 0 (min (zAmb s 1) e_tot) * arrheniusFactor Ea₂ R (aAmb 0) by
        simp [F, cpdsField_apply, michaelisMentenP, michaelisMentenD,
          michaelisMentenPc, michaelisMentenDc]]
      exact mul_nonneg (mul_nonneg hk₂ (clamp_nonneg e_tot (zAmb s 1)))
        (arrheniusFactor_pos Ea₂ R (lt_of_lt_of_le hTmin haAmb.1)).le
    have hdiff_nn : 0 ≤ zAmb tf 2 - zAmb τ 2 := by
      rw [← hp_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := τ) (b := tf)]
      exact intervalIntegral.integral_mono_ae_restrict hτtf intervalIntegrable_const
        hp_ac.intervalIntegrable_deriv hp_d
    have hinit : zAmb τ 2 = z₂ tf 2 := by simp [zAmb]
    linarith
  have hp_z2_0 : 0 ≤ z₂ tf 2 := (mem_invariantSubsimplex_iff.mp hz₂_tf_sub).1 2
  have hp_zAmb_1 : zAmb tf 2 ≤ 1 := by
    have hsub := mem_invariantSubsimplex_iff.mp hzAmb_tf_sub
    exact (apply_le_totalMass (ODE.mem_nonnegOrthant_iff.mpr hsub.1) 2).trans (hsub.2.trans hmass)
  have hφ_le : φ (zAmb tf) ≤ φ (z₂ tf) := by
    dsimp only [φ]
    rw [enzymeTerminalCost_of_mem_invariantSubsimplex w₂ hmass hzAmb_tf_sub,
      enzymeTerminalCost_of_mem_invariantSubsimplex w₂ hmass hz₂_tf_sub]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hw₂
  rw [hsw, hτ_eq, hrun_shift, Dynamics.bolzaObjective_def, hrun_amb, zero_add,
    Dynamics.bolzaObjective_def]
  linarith

/-- Specialization of `monotoneOn_enzymeValueFunction` to substrate-only initial conditions
`y₀ = (s₀, 0, 0)` with `0 ≤ s₀ ≤ 1` (including Table 1's `(0.7, 0, 0)`). -/
theorem monotoneOn_enzymeValueFunction_substrateOnly
    {k₁ k_neg1 k₂ e_tot M Ea₁ Ea_neg1 Ea₂ R Tmin Tmax Tamb : ℝ} (w₁ : ℝ) {w₂ tf s₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hk_neg1 : 0 ≤ k_neg1) (hk₂ : 0 ≤ k₂) (he_tot : 0 ≤ e_tot) (hM : 0 ≤ M)
    (hR : 0 < R) (hTmin : 0 < Tmin) (hTamb_lo : Tmin ≤ Tamb) (hTamb_hi : Tamb ≤ Tmax)
    (hw₂ : 0 ≤ w₂) (hs₀ : 0 ≤ s₀) (hs₁ : s₀ ≤ 1) :
    let F := cpdsField (michaelisMentenP k₁ k_neg1 k₂ e_tot M)
      (michaelisMentenD k₁ k_neg1 k₂ e_tot M)
      (michaelisMentenPc Ea₁ Ea_neg1 Ea₂ R) (michaelisMentenDc Ea₁ Ea_neg1 Ea₂ R)
    MonotoneOn (Dynamics.valueFunction F (temperatureControlSet Tmin Tmax)
      (enzymeRunningCost w₁ Tamb Tmax) (enzymeTerminalCost w₂) tf
      (WithLp.toLp 2 ![s₀, 0, 0])) (Icc 0 tf) := by
  have hy₀ : (WithLp.toLp 2 ![s₀, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      ODE.nonnegOrthant (Fin 3) := ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by
    fin_cases i <;> [exact hs₀; exact le_rfl; exact le_rfl]
  have hmass : totalMass (WithLp.toLp 2 ![s₀, 0, 0] : EuclideanSpace ℝ (Fin 3)) ≤ 1 := by
    simpa [totalMass_toLp, Fin.sum_univ_three] using hs₁
  exact monotoneOn_enzymeValueFunction w₁ hk₁ hk_neg1 hk₂ he_tot hM hR hTmin hTamb_lo hTamb_hi
    hw₂ hy₀ hmass

end ArrheniusAndOptimalControl

/-! ### 6. Table 1 concrete benchmark and joint intended-domain satisfaction -/

section Table1Benchmark

/-- Table 1 initial state `y₀ = (7/10, 0, 0)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def table1EnzymeInitial : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![7 / 10, 0, 0]
theorem table1EnzymeInitial_def : table1EnzymeInitial = WithLp.toLp 2 ![7 / 10, 0, 0] := rfl
@[simp, grind =]
theorem totalMass_table1EnzymeInitial : totalMass table1EnzymeInitial = 7 / 10 := by
  simp [table1EnzymeInitial, totalMass_toLp, Fin.sum_univ_three]

/-- Table 1 compact temperature control interval `A = [263.15, 373.15]`. -/
noncomputable def table1EnzymeControlSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  temperatureControlSet (26315 / 100) (37315 / 100)
theorem table1EnzymeControlSet_def :
    table1EnzymeControlSet = temperatureControlSet (26315 / 100) (37315 / 100) := rfl

/-- Table 1 clamped Michaelis–Menten production matrix (`k₁ = 0.04, k_{-1} = 0.03, k₂ = 0.035,
e_tot = 0.3`, mass bound `M = 1` on `[0, 1]³ ⊃ Ω₀`). -/
noncomputable def table1EnzymeP : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
  michaelisMentenP (4 / 100) (3 / 100) (35 / 1000) (3 / 10) 1
theorem table1EnzymeP_def :
    table1EnzymeP = michaelisMentenP (4 / 100) (3 / 100) (35 / 1000) (3 / 10) 1 := rfl

/-- Table 1 clamped Michaelis–Menten destruction matrix `D = Pᵀ`. -/
noncomputable def table1EnzymeD : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
  michaelisMentenD (4 / 100) (3 / 100) (35 / 1000) (3 / 10) 1
theorem table1EnzymeD_def :
    table1EnzymeD = michaelisMentenD (4 / 100) (3 / 100) (35 / 1000) (3 / 10) 1 := rfl

/-- Table 1 Arrhenius production modulation matrix (`Ea₁ / R = 200, Ea_{-1} / R = 220,
Ea₂ / R = 190`) for universal gas constant `R > 0`. -/
noncomputable def table1EnzymePc (R : ℝ) : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 3) (Fin 3) ℝ :=
  michaelisMentenPc (200 * R) (220 * R) (190 * R) R
theorem table1EnzymePc_def (R : ℝ) :
    table1EnzymePc R = michaelisMentenPc (200 * R) (220 * R) (190 * R) R := rfl

/-- Table 1 Arrhenius destruction modulation matrix `Dc = Pcᵀ`. -/
noncomputable def table1EnzymeDc (R : ℝ) : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 3) (Fin 3) ℝ :=
  michaelisMentenDc (200 * R) (220 * R) (190 * R) R
theorem table1EnzymeDc_def (R : ℝ) :
    table1EnzymeDc R = michaelisMentenDc (200 * R) (220 * R) (190 * R) R := rfl

/-- Table 1 running cost `ℓ(T) = (1/2) * ((T - 293.15) / 373.15) ^ 2`. -/
noncomputable def table1EnzymeRunningCost :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
  enzymeRunningCost (1 / 2) (29315 / 100) (37315 / 100)
theorem table1EnzymeRunningCost_def :
    table1EnzymeRunningCost = enzymeRunningCost (1 / 2) (29315 / 100) (37315 / 100) := rfl

/-- Table 1 terminal cost `φ(y) = 20 * (1 - clamp_{[0,1]}(y 2)) ^ 2`. -/
noncomputable def table1EnzymeTerminalCost : EuclideanSpace ℝ (Fin 3) → ℝ := enzymeTerminalCost 20
theorem table1EnzymeTerminalCost_def : table1EnzymeTerminalCost = enzymeTerminalCost 20 := rfl

/-- **Joint intended-domain satisfaction for the Table 1 Michaelis–Menten CPDS**: for any gas
constant `R > 0`, the Table 1 enzyme-catalyzed reaction system jointly satisfies `IsPDSRateSystem`,
global Lipschitz continuity, strict CPDS positivity, Lavoisier mass conservation
(`totalMass (y t) = 7 / 10`), physical enzyme confinement (`0 ≤ c(t) ≤ 3 / 10`), exact trajectory
equivalence with the unclamped Arrhenius ODE, Bellman's Dynamic Programming Principle, global
viscosity existence and uniqueness for the backward HJB equation on `[0, 30] × ℝ³`, and
time-monotonicity of the value function at `y₀ = (7/10, 0, 0)` on `[0, 30]`. -/
theorem table1_enzyme_joint_satisfaction {R : ℝ} (hR : 0 < R) :
    let F := cpdsField table1EnzymeP table1EnzymeD (table1EnzymePc R) (table1EnzymeDc R)
    let V := Dynamics.valueFunction F table1EnzymeControlSet
      table1EnzymeRunningCost table1EnzymeTerminalCost 30
    IsPDSRateSystem table1EnzymeP table1EnzymeD ∧
      (∃ LP LD : ℝ≥0, LipschitzWith LP table1EnzymeP ∧ LipschitzWith LD table1EnzymeD) ∧
      IsCompact table1EnzymeControlSet ∧ table1EnzymeControlSet.Nonempty ∧
      IsPositiveCPDS table1EnzymeP table1EnzymeD (table1EnzymePc R) (table1EnzymeDc R)
        table1EnzymeControlSet ∧
      IsConservativeCPDS table1EnzymeP table1EnzymeD (table1EnzymePc R) (table1EnzymeDc R)
        table1EnzymeControlSet ∧
      (∀ α ∈ Dynamics.admissibleControls table1EnzymeControlSet,
        ∃ y : ℝ → EuclideanSpace ℝ (Fin 3),
          IsCPDSSolutionOn table1EnzymeP table1EnzymeD (table1EnzymePc R) (table1EnzymeDc R)
            α 0 table1EnzymeInitial y ∧
          (∀ z, IsCPDSSolutionOn table1EnzymeP table1EnzymeD (table1EnzymePc R) (table1EnzymeDc R)
            α 0 table1EnzymeInitial z → EqOn z y (Ici 0)) ∧
          IsCPDSSolutionOn (michaelisMentenRawP (4 / 100) (3 / 100) (35 / 1000) (3 / 10))
            (michaelisMentenRawD (4 / 100) (3 / 100) (35 / 1000) (3 / 10))
            (table1EnzymePc R) (table1EnzymeDc R) α 0 table1EnzymeInitial y ∧
          (∀ t ≥ 0, y t ∈ omegaZeroBox table1EnzymeInitial ∧
            totalMass (y t) = 7 / 10 ∧ 0 ≤ y t 1 ∧ y t 1 ≤ 3 / 10)) ∧
      (∀ t τ, 0 ≤ t → t ≤ τ → τ ≤ 30 → ∀ x : EuclideanSpace ℝ (Fin 3),
        V x t = sInf ((fun α ↦
          (∫ s in t..τ, table1EnzymeRunningCost (Dynamics.controlledSol F α t x s) (α s) s) +
            V (Dynamics.controlledSol F α t x τ) τ) ''
          Dynamics.admissibleControls table1EnzymeControlSet)) ∧
      Dynamics.IsBackwardHJSolutionOn
        (Dynamics.bellmanHamiltonian F table1EnzymeControlSet table1EnzymeRunningCost)
        (Ioo 0 30) univ (fun t x ↦ V x t) ∧
      (∀ u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn (Function.uncurry u) (Icc 0 30 ×ˢ univ) →
        (∃ Mu, ∀ t ∈ Icc 0 30, ∀ x, |u t x| ≤ Mu) →
        Dynamics.IsBackwardHJSolutionOn
          (Dynamics.bellmanHamiltonian F table1EnzymeControlSet table1EnzymeRunningCost)
          (Ioo 0 30) univ u →
        (∀ x, u 30 x = table1EnzymeTerminalCost x) →
        ∀ t ∈ Icc 0 30, ∀ x, u t x = V x t) ∧
      MonotoneOn (V table1EnzymeInitial) (Icc 0 30) := by
  intro F V
  obtain ⟨hk₁, hk_neg1, hk₂, he_tot, hM, hTmin, hTamb_lo, hTamb_hi⟩ :
      (0 : ℝ) ≤ 4 / 100 ∧ (0 : ℝ) ≤ 3 / 100 ∧ (0 : ℝ) ≤ 35 / 1000 ∧ (0 : ℝ) ≤ 3 / 10 ∧
      (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 26315 / 100 ∧ (26315 / 100 : ℝ) ≤ 29315 / 100 ∧
      (29315 / 100 : ℝ) ≤ 37315 / 100 := by norm_num
  have hPDS := isPDSRateSystem_michaelisMentenP hk₁ hk_neg1 hk₂ he_tot hM
  have hLP := lipschitzWith_michaelisMentenP hk₁ hk_neg1 hk₂ he_tot hM
  have hLD := lipschitzWith_michaelisMentenD hk₁ hk_neg1 hk₂ he_tot hM
  have hA := isCompact_temperatureControlSet (26315 / 100) (37315 / 100)
  have hA_ne := nonempty_temperatureControlSet (hTamb_lo.trans hTamb_hi)
  have hPc := continuousOn_michaelisMentenPc (200 * R) (220 * R) (190 * R) (37315 / 100) hR hTmin
  have hDc := continuousOn_michaelisMentenDc (200 * R) (220 * R) (190 * R) (37315 / 100) hR hTmin
  have hPc_nn : ∀ a ∈ table1EnzymeControlSet, ∀ i j : Fin 3, i ≠ j →
      0 ≤ table1EnzymePc R a i j :=
    fun _ ha i j _ ↦ michaelisMentenPc_nonneg (200 * R) (220 * R) (190 * R) R hTmin ha i j
  have hPcDc : ∀ a ∈ table1EnzymeControlSet, table1EnzymePc R a = (table1EnzymeDc R a)ᵀ :=
    fun _ _ ↦ by simp [table1EnzymePc, table1EnzymeDc, michaelisMentenDc]
  have hF_cont := continuousOn_uncurry_cpdsField hLP.continuous hLD.continuous hPc hDc
  obtain ⟨K, hF_lip⟩ := exists_lipschitzWith_cpdsField hLP hLD hA hPc hDc
  obtain ⟨hℓ_uc, hℓ_bdd⟩ := uniformContinuousOn_and_bdd_enzymeRunningCost
    (1 / 2) (29315 / 100) (37315 / 100) (26315 / 100) 30
  obtain ⟨-, hφ_uc, hφ_abs⟩ := lipschitz_and_bdd_enzymeTerminalCost 20
  have hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |table1EnzymeTerminalCost z| ≤ Mφ := ⟨|20|, abs_nonneg 20, hφ_abs⟩
  have hy₀_nn : table1EnzymeInitial ∈ ODE.nonnegOrthant (Fin 3) := ODE.mem_nonnegOrthant_iff.mpr
    fun i ↦ by fin_cases i <;> (change (0 : ℝ) ≤ _; norm_num [table1EnzymeInitial])
  have hy₀_e : table1EnzymeInitial 1 ≤ 3 / 10 := by change (0 : ℝ) ≤ 3 / 10; norm_num
  have hy₀_m : totalMass table1EnzymeInitial ≤ 1 := by
    rw [totalMass_table1EnzymeInitial]; norm_num
  refine ⟨hPDS, ⟨_, _, hLP, hLD⟩, hA, hA_ne,
    isPositiveCPDS_of_nonneg_modulation hPDS hLP hLD hA hPc hDc hPc_nn,
    isConservativeCPDS_of_transpose hPDS hLP hLD hA hPc hDc hPc_nn hPcDc, fun α hα ↦ ?_,
    fun t τ ht htτ hτtf x ↦ Dynamics.valueFunction_dpp hA_ne hA hF_cont hF_lip
      hℓ_uc.continuousOn hℓ_bdd hφ_bdd ht htτ hτtf x,
    Dynamics.isBackwardHJSolutionOn_valueFunction hA_ne hA hF_cont hF_lip hℓ_uc hℓ_bdd hφ_bdd,
    fun u hu_cont hu_bdd hu_sol hu_term ↦ Dynamics.eq_valueFunction_of_isBackwardHJSolutionOn
      (by norm_num) hA_ne hA hF_cont hF_lip hℓ_uc hℓ_bdd hφ_uc hφ_bdd hu_cont hu_bdd hu_sol hu_term,
    monotoneOn_enzymeValueFunction_substrateOnly (1 / 2) hk₁ hk_neg1 hk₂ he_tot hM hR hTmin
      hTamb_lo hTamb_hi (by norm_num) (by norm_num) (by norm_num)⟩
  obtain ⟨y, hy, huniq⟩ := cpds_existsUnique_solution hLP hLD hA hPc hDc le_rfl hα
    table1EnzymeInitial
  obtain ⟨hinv, hraw⟩ := michaelisMenten_complex_mem_Icc_and_solves_raw hk₁ hk_neg1 hk₂ he_tot
    hA hPc hDc hPc_nn hPcDc le_rfl hy₀_nn hy₀_e hy₀_m hα hy
  refine ⟨y, hy, huniq, hraw, fun t ht ↦ ?_⟩
  obtain ⟨hsub, hmass_eq, hc0, hce, -⟩ := hinv t ht
  exact ⟨invariantSubsimplex_subset_omegaZeroBox table1EnzymeInitial hsub,
    hmass_eq.trans totalMass_table1EnzymeInitial, hc0, hce⟩
end Table1Benchmark

end Papers.arxiv_2501_13085
