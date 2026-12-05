module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "Multi-parameter isospectral
   Fokker-Planck equations", arXiv:2506.12939 (v1), https://arxiv.org/abs/2506.12939. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12939.IsospectralVirtual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Black Hole Thermal Potential and Deformed Drift Potentials

Formalizes the mathematical definitions and formulas of Section VI (`\ref{U}`, lines 408–433) of
Choon-Lin Ho, "Multi-parameter isospectral Fokker-Planck equations" (`arXiv:2506.12939v1`):

- general black-hole thermal potential `thermalPotential`
  $U(S) = \int_{S_0}^S (T_h(s) - T)\,\mathrm{d}s$ (`\eqref{U}`), its entropy derivative
  `hasDerivAt_thermalPotential`, thermal equilibrium characterization
  `thermalPotential_equilibrium_iff` ($T = T_h(S)$), and global extremum characterization
  `thermalPotential_le_zero_of_strictAnti` under negative heat capacity;
- Schwarzschild black-hole Hawking temperature `schwarzschildTemp` $T_h(r_h) = (4\pi r_h)^{-1}$,
  entropy `schwarzschildEntropy` $S(r_h) = \pi r_h^2$, entropy-parameterized temperature
  `schwarzschildTempOfEntropy` $T_h(S) = (4\sqrt{\pi S})^{-1}$, and closed-form thermal potential
  `schwarzschildThermalPotential` $U(r_h) = \frac{1}{2} r_h - \pi T r_h^2$, proved via both radial
  and entropy integrations (`schwarzschild_thermalPotential_integral_r`,
  `schwarzschild_thermalPotential_tendsto_zero`, `schwarzschild_thermalPotential_integral_S`),
  together with the equilibrium condition `schwarzschild_equilibrium_iff` and global maximum
  inequality `schwarzschildThermalPotential_le`;
- isospectral deformed drift potential `isoDriftPotential`
  $\hat{U}^{(n)}(x) = -2\ln|\hat{\phi}_0^{(0)}(x)|$ and its connection to `isoDrift`
  (`isoDrift_eq_neg_deriv_isoDriftPotential`, `isoDriftPotential_one_eq`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2506_12939

/-! ### 1. General Black-Hole Thermal Potential (`\eqref{U}`) -/

/-- Black-hole thermal potential $U(S) = \int_{S_0}^S (T_h(s) - T)\,\mathrm{d}s$ (`\eqref{U}`)
for Hawking temperature $T_h(s)$, ensemble temperature $T$, and reference entropy $S_0$. -/
noncomputable def thermalPotential (T_h : ℝ → ℝ) (T S₀ S : ℝ) : ℝ :=
  ∫ s in S₀..S, (T_h s - T)

/-- Definitional formula for `thermalPotential`. -/
theorem thermalPotential_def (T_h : ℝ → ℝ) (T S₀ S : ℝ) :
    thermalPotential T_h T S₀ S = ∫ s in S₀..S, (T_h s - T) := rfl

/-- Pointwise evaluation of `thermalPotential`. -/
@[simp, grind =]
theorem thermalPotential_apply (T_h : ℝ → ℝ) (T S₀ S : ℝ) :
    thermalPotential T_h T S₀ S = ∫ s in S₀..S, (T_h s - T) := rfl

/-- Entropy derivative $\frac{\mathrm{d}U}{\mathrm{d}S}(S) = T_h(S) - T$ of `thermalPotential`. -/
theorem hasDerivAt_thermalPotential {T_h : ℝ → ℝ} {T S₀ S : ℝ}
    (hint : IntervalIntegrable T_h volume S₀ S)
    (hcont : ∀ᶠ s in 𝓝 S, ContinuousAt T_h s) :
    HasDerivAt (thermalPotential T_h T S₀) (T_h S - T) S := by
  rw [show thermalPotential T_h T S₀ = fun s ↦ ∫ u in S₀..s, (T_h u - T) from
    funext (thermalPotential_def T_h T S₀)]
  obtain ⟨U, hU_cont, hU_open, hUS⟩ := eventually_nhds_iff.mp hcont
  have hU_contOn : ContinuousOn (fun u ↦ T_h u - T) U := fun u hu ↦
    ((hU_cont u hu).sub continuousAt_const).continuousWithinAt
  have hsm : StronglyMeasurableAtFilter (fun u ↦ T_h u - T) (𝓝 S) := by
    have h1 : StronglyMeasurableAtFilter (fun u ↦ T_h u - T) (𝓝[U] S) :=
      hU_contOn.stronglyMeasurableAtFilter_nhdsWithin hU_open.measurableSet S
    rwa [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hUS)] at h1
  exact intervalIntegral.integral_hasDerivAt_right (hint.sub intervalIntegrable_const) hsm
    (hcont.self_of_nhds.sub continuousAt_const)

/-- Thermal equilibrium condition $\frac{\mathrm{d}U}{\mathrm{d}S}(S) = 0 \iff T = T_h(S)$. -/
theorem thermalPotential_equilibrium_iff {T_h : ℝ → ℝ} {T S₀ S : ℝ}
    (hint : IntervalIntegrable T_h volume S₀ S)
    (hcont : ∀ᶠ s in 𝓝 S, ContinuousAt T_h s) :
    deriv (thermalPotential T_h T S₀) S = 0 ↔ T = T_h S := by
  rw [(hasDerivAt_thermalPotential hint hcont).deriv, sub_eq_zero, eq_comm]

/-- When $T_h$ is continuous and strictly decreasing on $(0, \infty)$ (negative heat capacity)
and $T_h(S_{\mathrm{eq}}) = T$, the thermal potential anchored at $S_{\mathrm{eq}} > 0$ satisfies
$U(S) \le 0$ for all $S > 0$, with equality iff $S = S_{\mathrm{eq}}$. -/
theorem thermalPotential_le_zero_of_strictAnti {T_h : ℝ → ℝ} {T S_eq S : ℝ}
    (hanti : StrictAntiOn T_h (Set.Ioi 0)) (hcont : ContinuousOn T_h (Set.Ioi 0))
    (hSeq : 0 < S_eq) (hS : 0 < S) (heq : T_h S_eq = T) :
    thermalPotential T_h T S_eq S ≤ 0 ∧ (thermalPotential T_h T S_eq S = 0 ↔ S = S_eq) := by
  rw [thermalPotential_def]
  rcases lt_trichotomy S S_eq with hlt | rfl | hgt
  · have hcc : Set.Icc S S_eq ⊆ Set.Ioi 0 := fun u hu ↦ lt_of_lt_of_le hS hu.1
    have hmid_mem : (S + S_eq) / 2 ∈ Set.Icc S S_eq := ⟨by linarith, by linarith⟩
    have hmid_pos : 0 < T_h ((S + S_eq) / 2) - T := by
      have hlt_T : T < T_h ((S + S_eq) / 2) :=
        heq ▸ hanti (hcc hmid_mem) hSeq (by linarith)
      linarith
    have hpos : 0 < ∫ s in S..S_eq, (T_h s - T) :=
      intervalIntegral.integral_pos hlt
        ((hcont.mono hcc).sub continuousOn_const)
        (fun s hs ↦ sub_nonneg.mpr
          (heq ▸ (hanti.le_iff_ge hSeq (hcc (Set.Ioc_subset_Icc_self hs))).mpr hs.2))
        ⟨(S + S_eq) / 2, hmid_mem, hmid_pos⟩
    have hsymm : (∫ s in S_eq..S, (T_h s - T)) = -∫ s in S..S_eq, (T_h s - T) :=
      intervalIntegral.integral_symm S S_eq
    rw [hsymm]
    exact ⟨by linarith, ⟨fun h ↦ by linarith, fun h ↦ absurd h hlt.ne⟩⟩
  · simp
  · have hcc : Set.Icc S_eq S ⊆ Set.Ioi 0 := fun u hu ↦ lt_of_lt_of_le hSeq hu.1
    have hmid_mem : (S_eq + S) / 2 ∈ Set.Icc S_eq S := ⟨by linarith, by linarith⟩
    have hmid_pos : 0 < T - T_h ((S_eq + S) / 2) := by
      have hlt_T : T_h ((S_eq + S) / 2) < T :=
        heq ▸ hanti hSeq (hcc hmid_mem) (by linarith)
      linarith
    have hneg_pos : 0 < ∫ s in S_eq..S, (T - T_h s) :=
      intervalIntegral.integral_pos hgt
        (continuousOn_const.sub (hcont.mono hcc))
        (fun s hs ↦ sub_nonneg.mpr
          (heq ▸ (hanti.le_iff_ge (hcc (Set.Ioc_subset_Icc_self hs)) hSeq).mpr hs.1.le))
        ⟨(S_eq + S) / 2, hmid_mem, hmid_pos⟩
    have hneg_eq : (∫ s in S_eq..S, (T - T_h s)) = -∫ s in S_eq..S, (T_h s - T) := by
      have hfn : (fun s ↦ T - T_h s) = fun s ↦ -(T_h s - T) := funext fun s ↦ by ring
      rw [hfn, intervalIntegral.integral_neg]
    rw [hneg_eq] at hneg_pos
    exact ⟨by linarith, ⟨fun h ↦ by linarith, fun h ↦ absurd h hgt.ne'⟩⟩

/-! ### 2. Schwarzschild Black Hole Thermal Potential -/

/-- Schwarzschild Hawking temperature $T_h(r_h) = \frac{1}{4\pi r_h}$ in terms of event-horizon
radius $r_h$. -/
noncomputable def schwarzschildTemp (r_h : ℝ) : ℝ :=
  1 / (4 * Real.pi * r_h)

/-- Definitional formula for `schwarzschildTemp`. -/
theorem schwarzschildTemp_def (r_h : ℝ) :
    schwarzschildTemp r_h = 1 / (4 * Real.pi * r_h) := rfl

/-- Pointwise evaluation of `schwarzschildTemp`. -/
@[simp, grind =]
theorem schwarzschildTemp_apply (r_h : ℝ) :
    schwarzschildTemp r_h = 1 / (4 * Real.pi * r_h) := rfl

/-- Schwarzschild Bekenstein–Hawking entropy $S(r_h) = \pi r_h^2$. -/
noncomputable def schwarzschildEntropy (r_h : ℝ) : ℝ :=
  Real.pi * r_h ^ 2

/-- Definitional formula for `schwarzschildEntropy`. -/
theorem schwarzschildEntropy_def (r_h : ℝ) :
    schwarzschildEntropy r_h = Real.pi * r_h ^ 2 := rfl

/-- Pointwise evaluation of `schwarzschildEntropy`. -/
@[simp, grind =]
theorem schwarzschildEntropy_apply (r_h : ℝ) :
    schwarzschildEntropy r_h = Real.pi * r_h ^ 2 := rfl

/-- Schwarzschild Hawking temperature $T_h(S) = \frac{1}{4\sqrt{\pi S}}$ as a function of
entropy $S$. -/
noncomputable def schwarzschildTempOfEntropy (S : ℝ) : ℝ :=
  1 / (4 * Real.sqrt (Real.pi * S))

/-- Definitional formula for `schwarzschildTempOfEntropy`. -/
theorem schwarzschildTempOfEntropy_def (S : ℝ) :
    schwarzschildTempOfEntropy S = 1 / (4 * Real.sqrt (Real.pi * S)) := rfl

/-- Pointwise evaluation of `schwarzschildTempOfEntropy`. -/
@[simp, grind =]
theorem schwarzschildTempOfEntropy_apply (S : ℝ) :
    schwarzschildTempOfEntropy S = 1 / (4 * Real.sqrt (Real.pi * S)) := rfl

/-- Schwarzschild black-hole thermal potential $U(r_h) = \frac{1}{2} r_h - \pi T r_h^2$. -/
noncomputable def schwarzschildThermalPotential (T r_h : ℝ) : ℝ :=
  (1 / 2 : ℝ) * r_h - Real.pi * T * r_h ^ 2

/-- Definitional formula for `schwarzschildThermalPotential`. -/
theorem schwarzschildThermalPotential_def (T r_h : ℝ) :
    schwarzschildThermalPotential T r_h = (1 / 2 : ℝ) * r_h - Real.pi * T * r_h ^ 2 := rfl

/-- Pointwise evaluation of `schwarzschildThermalPotential`. -/
@[simp, grind =]
theorem schwarzschildThermalPotential_apply (T r_h : ℝ) :
    schwarzschildThermalPotential T r_h = (1 / 2 : ℝ) * r_h - Real.pi * T * r_h ^ 2 := rfl

/-- Consistency $T_h(S(r_h)) = \frac{1}{4\pi r_h}$ for $r_h > 0$. -/
theorem schwarzschildTempOfEntropy_comp_entropy {r_h : ℝ} (hr : 0 < r_h) :
    schwarzschildTempOfEntropy (schwarzschildEntropy r_h) = schwarzschildTemp r_h := by
  rw [schwarzschildTempOfEntropy_def, schwarzschildEntropy_def, schwarzschildTemp_def,
    show Real.pi * (Real.pi * r_h ^ 2) = (Real.pi * r_h) ^ 2 by ring,
    Real.sqrt_sq (mul_pos Real.pi_pos hr).le]
  ring

/-- Derivative $\frac{\mathrm{d}S}{\mathrm{d}r_h} = 2\pi r_h$ of the Schwarzschild entropy. -/
theorem hasDerivAt_schwarzschildEntropy (r_h : ℝ) :
    HasDerivAt schwarzschildEntropy (2 * Real.pi * r_h) r_h := by
  rw [show schwarzschildEntropy = fun r ↦ Real.pi * r ^ 2 from
    funext schwarzschildEntropy_def]
  exact ((hasDerivAt_pow 2 r_h).const_mul Real.pi).congr_deriv (by ring)

/-- Derivative of the Schwarzschild thermal potential with respect to horizon radius $r_h$:
$\frac{\mathrm{d}}{\mathrm{d}r_h}\left(\frac{1}{2} r_h - \pi T r_h^2\right) =
\frac{1}{2} - 2\pi T r_h$. -/
theorem hasDerivAt_schwarzschildThermalPotential (T r_h : ℝ) :
    HasDerivAt (schwarzschildThermalPotential T) ((1 / 2 : ℝ) - 2 * Real.pi * T * r_h) r_h := by
  rw [show schwarzschildThermalPotential T = fun r ↦ (1 / 2 : ℝ) * r - Real.pi * T * r ^ 2 from
    funext (schwarzschildThermalPotential_def T)]
  have h1 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r) (1 / 2 : ℝ) r_h :=
    ((hasDerivAt_id r_h).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun r : ℝ ↦ Real.pi * T * r ^ 2) (2 * Real.pi * T * r_h) r_h :=
    ((hasDerivAt_pow 2 r_h).const_mul (Real.pi * T)).congr_deriv (by ring)
  exact h1.sub h2

/-- Chain-rule form $\frac{\mathrm{d}U}{\mathrm{d}r_h} = (T_h(r_h) - T) S'(r_h)$
for $r_h \neq 0$. -/
theorem hasDerivAt_schwarzschildThermalPotential_chain {T r_h : ℝ} (hr : r_h ≠ 0) :
    HasDerivAt (schwarzschildThermalPotential T)
      ((schwarzschildTemp r_h - T) * deriv schwarzschildEntropy r_h) r_h := by
  rw [(hasDerivAt_schwarzschildEntropy r_h).deriv, schwarzschildTemp_def]
  refine (hasDerivAt_schwarzschildThermalPotential T r_h).congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hr]
  ring

/-- Radial integral evaluation of the Schwarzschild thermal potential on $[a, r_h]$ ($a, r_h > 0$):
$\int_a^{r_h} (T_h(r) - T) S'(r)\,\mathrm{d}r = U(r_h) - U(a)$. -/
theorem schwarzschild_thermalPotential_integral_r {T a r_h : ℝ} (ha : 0 < a) (hr : 0 < r_h) :
    (∫ r in a..r_h, (schwarzschildTemp r - T) * deriv schwarzschildEntropy r) =
      schwarzschildThermalPotential T r_h - schwarzschildThermalPotential T a := by
  have hu : ∀ r ∈ Set.uIcc a r_h, r ≠ 0 := fun r hmem ↦ by
    rcases le_total a r_h with har | hra
    · rw [Set.uIcc_of_le har] at hmem
      exact (lt_of_lt_of_le ha hmem.1).ne'
    · rw [Set.uIcc_of_ge hra] at hmem
      exact (lt_of_lt_of_le hr hmem.1).ne'
  have hderiv : ∀ r ∈ Set.uIcc a r_h,
      HasDerivAt (schwarzschildThermalPotential T)
        ((schwarzschildTemp r - T) * deriv schwarzschildEntropy r) r :=
    fun r hmem ↦ hasDerivAt_schwarzschildThermalPotential_chain (hu r hmem)
  have hcont : ContinuousOn
      (fun r ↦ (schwarzschildTemp r - T) * deriv schwarzschildEntropy r) (Set.uIcc a r_h) := by
    have hfn : ∀ r ∈ Set.uIcc a r_h,
        (schwarzschildTemp r - T) * deriv schwarzschildEntropy r =
          (1 / 2 : ℝ) - 2 * Real.pi * T * r := fun r hmem ↦ by
      rw [(hasDerivAt_schwarzschildEntropy r).deriv, schwarzschildTemp_def]
      field_simp [Real.pi_ne_zero, hu r hmem]
      ring
    exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).congr hfn
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Limiting horizon integral as $a \to 0^+$:
$\lim_{a \to 0^+} (U(r_h) - U(a)) = \frac{1}{2} r_h - \pi T r_h^2$. -/
theorem schwarzschild_thermalPotential_tendsto_zero (T r_h : ℝ) :
    Filter.Tendsto
      (fun a ↦ schwarzschildThermalPotential T r_h - schwarzschildThermalPotential T a)
      (𝓝[>] 0) (𝓝 (schwarzschildThermalPotential T r_h)) := by
  have hcont : Continuous (schwarzschildThermalPotential T) := by
    rw [show schwarzschildThermalPotential T = fun r ↦ (1 / 2 : ℝ) * r - Real.pi * T * r ^ 2 from
      funext (schwarzschildThermalPotential_def T)]
    exact (continuous_const.mul continuous_id).sub (continuous_const.mul (continuous_id.pow 2))
  have h0 : schwarzschildThermalPotential T 0 = 0 := by
    rw [schwarzschildThermalPotential_def]
    ring
  simpa [h0] using
    (tendsto_const_nhds.sub ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds))

/-- Entropy-coordinate integral evaluation of `thermalPotential` for the Schwarzschild black hole:
$\int_{S(a)}^{S(r_h)} (T_h(S) - T)\,\mathrm{d}S = U(r_h) - U(a)$ for $a, r_h > 0$. -/
theorem schwarzschild_thermalPotential_integral_S {T a r_h : ℝ} (ha : 0 < a) (hr : 0 < r_h) :
    thermalPotential schwarzschildTempOfEntropy T
        (schwarzschildEntropy a) (schwarzschildEntropy r_h) =
      schwarzschildThermalPotential T r_h - schwarzschildThermalPotential T a := by
  rw [thermalPotential_def]
  have hS_pos : ∀ S ∈ Set.uIcc (schwarzschildEntropy a) (schwarzschildEntropy r_h), 0 < S := by
    intro S hmem
    have haS : 0 < schwarzschildEntropy a := mul_pos Real.pi_pos (sq_pos_of_pos ha)
    have hrS : 0 < schwarzschildEntropy r_h := mul_pos Real.pi_pos (sq_pos_of_pos hr)
    rcases le_total (schwarzschildEntropy a) (schwarzschildEntropy r_h) with hle | hle
    · rw [Set.uIcc_of_le hle] at hmem
      exact lt_of_lt_of_le haS hmem.1
    · rw [Set.uIcc_of_ge hle] at hmem
      exact lt_of_lt_of_le hrS hmem.1
  let F : ℝ → ℝ := fun S ↦ (1 / 2 : ℝ) * Real.sqrt (S / Real.pi) - T * S
  have hF_deriv : ∀ S ∈ Set.uIcc (schwarzschildEntropy a) (schwarzschildEntropy r_h),
      HasDerivAt F (schwarzschildTempOfEntropy S - T) S := by
    intro S hmem
    have hdiv_pos : 0 < S / Real.pi := div_pos (hS_pos S hmem) Real.pi_pos
    have hdiv : HasDerivAt (fun s : ℝ ↦ s / Real.pi) (1 / Real.pi) S :=
      ((hasDerivAt_id S).div_const Real.pi).congr_deriv (by ring)
    have hsqrt : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.sqrt (s / Real.pi))
        ((1 / 2 : ℝ) * ((1 / Real.pi) / (2 * Real.sqrt (S / Real.pi)))) S :=
      (HasDerivAt.sqrt hdiv hdiv_pos.ne').const_mul (1 / 2 : ℝ)
    have hlin : HasDerivAt (fun s : ℝ ↦ T * s) T S :=
      ((hasDerivAt_id S).const_mul T).congr_deriv (by ring)
    refine (hsqrt.sub hlin).congr_deriv ?_
    rw [schwarzschildTempOfEntropy_def]
    have hsqrt_eq : Real.pi * Real.sqrt (S / Real.pi) = Real.sqrt (Real.pi * S) := by
      calc Real.pi * Real.sqrt (S / Real.pi)
          = Real.sqrt (Real.pi ^ 2) * Real.sqrt (S / Real.pi) := by
              rw [Real.sqrt_sq Real.pi_pos.le]
        _ = Real.sqrt (Real.pi ^ 2 * (S / Real.pi)) :=
              (Real.sqrt_mul (sq_nonneg Real.pi) _).symm
        _ = Real.sqrt (Real.pi * S) := by
              congr 1
              field_simp [Real.pi_ne_zero]
    rw [← hsqrt_eq]
    have hsq_ne : Real.sqrt (S / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hdiv_pos).ne'
    field_simp [Real.pi_ne_zero, hsq_ne]
    ring
  have hcont : ContinuousOn (fun S ↦ schwarzschildTempOfEntropy S - T)
      (Set.uIcc (schwarzschildEntropy a) (schwarzschildEntropy r_h)) := by
    rw [show (fun S ↦ schwarzschildTempOfEntropy S - T) =
        fun S ↦ 1 / (4 * Real.sqrt (Real.pi * S)) - T from
      funext fun S ↦ by rw [schwarzschildTempOfEntropy_def]]
    refine (continuousOn_const.div (continuousOn_const.mul
      ((continuous_const.mul continuous_id).sqrt.continuousOn)) fun S hmem ↦
      mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr
        (mul_pos Real.pi_pos (hS_pos S hmem)))).sub continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont.intervalIntegrable
  have hFa : F (schwarzschildEntropy a) = schwarzschildThermalPotential T a := by
    dsimp only [F]
    rw [schwarzschildEntropy_def, schwarzschildThermalPotential_def,
      show Real.pi * a ^ 2 / Real.pi = a ^ 2 by field_simp [Real.pi_ne_zero],
      Real.sqrt_sq ha.le]
    ring
  have hFr : F (schwarzschildEntropy r_h) = schwarzschildThermalPotential T r_h := by
    dsimp only [F]
    rw [schwarzschildEntropy_def, schwarzschildThermalPotential_def,
      show Real.pi * r_h ^ 2 / Real.pi = r_h ^ 2 by field_simp [Real.pi_ne_zero],
      Real.sqrt_sq hr.le]
    ring
  rw [hftc, hFr, hFa]

/-- Schwarzschild thermal equilibrium condition:
$\frac{\mathrm{d}U}{\mathrm{d}r_h}(r_h) = 0 \iff T = \frac{1}{4\pi r_h}$ for $r_h \neq 0$. -/
theorem schwarzschild_equilibrium_iff {T r_h : ℝ} (hr : r_h ≠ 0) :
    deriv (schwarzschildThermalPotential T) r_h = 0 ↔ T = schwarzschildTemp r_h := by
  rw [(hasDerivAt_schwarzschildThermalPotential T r_h).deriv, schwarzschildTemp_def]
  constructor
  · intro h
    have h2 : 2 * Real.pi * T * r_h = 1 / 2 := by linarith
    field_simp [Real.pi_ne_zero, hr]
    linarith
  · intro h
    rw [h]
    field_simp [Real.pi_ne_zero, hr]
    ring

/-- Strict monotonicity of `schwarzschildTempOfEntropy` on $(0, \infty)$:
higher entropy corresponds to lower Hawking temperature (negative heat capacity). -/
theorem schwarzschild_strictAntiOn_tempOfEntropy :
    StrictAntiOn schwarzschildTempOfEntropy (Set.Ioi 0) := by
  intro S₁ hS₁ S₂ hS₂ hlt
  rw [schwarzschildTempOfEntropy_def, schwarzschildTempOfEntropy_def]
  have h1 : 0 < Real.pi * S₁ := mul_pos Real.pi_pos hS₁
  have h2 : Real.pi * S₁ < Real.pi * S₂ := mul_lt_mul_of_pos_left hlt Real.pi_pos
  have hsqrt : Real.sqrt (Real.pi * S₁) < Real.sqrt (Real.pi * S₂) := Real.sqrt_lt_sqrt h1.le h2
  have hpos : 0 < 4 * Real.sqrt (Real.pi * S₁) := mul_pos (by norm_num) (Real.sqrt_pos.mpr h1)
  exact one_div_lt_one_div_of_lt hpos (mul_lt_mul_of_pos_left hsqrt (by norm_num))

/-- Global extremum inequality for the Schwarzschild thermal potential when $T > 0$:
$U(r_h) \le \frac{1}{16\pi T}$ for all $r_h \in \mathbb{R}$, with equality iff
$r_h = \frac{1}{4\pi T}$. -/
theorem schwarzschildThermalPotential_le {T : ℝ} (hT : 0 < T) (r_h : ℝ) :
    schwarzschildThermalPotential T r_h ≤ 1 / (16 * Real.pi * T) ∧
      (schwarzschildThermalPotential T r_h = 1 / (16 * Real.pi * T) ↔
        r_h = 1 / (4 * Real.pi * T)) := by
  rw [schwarzschildThermalPotential_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hid : (1 / 2 : ℝ) * r_h - Real.pi * T * r_h ^ 2 =
      1 / (16 * Real.pi * T) - Real.pi * T * (r_h - 1 / (4 * Real.pi * T)) ^ 2 := by
    field_simp [hpi.ne', hT.ne']
    ring
  rw [hid]
  have hsq : 0 ≤ Real.pi * T * (r_h - 1 / (4 * Real.pi * T)) ^ 2 :=
    mul_nonneg (mul_pos hpi hT).le (sq_nonneg _)
  constructor
  · linarith
  · constructor
    · intro heq
      have h0 : Real.pi * T * (r_h - 1 / (4 * Real.pi * T)) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hpt | hdiff
      · exact absurd hpt (mul_pos hpi hT).ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
    · intro hr
      rw [hr]
      ring

/-! ### 3. Deformed Drift Potential of the Isospectral Fokker–Planck Equation -/

/-- Deformed drift potential $\hat{U}^{(n)}(x) = -2 \ln |\hat{\phi}_0^{(0)}(x)|$ of the
$n$-parameter isospectral Fokker–Planck equation (matching $D^{(n)}(x) = -(\hat{U}^{(n)})'(x)$). -/
noncomputable def isoDriftPotential (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  -2 * Real.log |isoEigenstate φ I lam n 0 x|

/-- Definitional formula for `isoDriftPotential`. -/
theorem isoDriftPotential_def (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    isoDriftPotential φ I lam n x = -2 * Real.log |isoEigenstate φ I lam n 0 x| := rfl

/-- Pointwise evaluation of `isoDriftPotential`. -/
@[simp, grind =]
theorem isoDriftPotential_apply (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    isoDriftPotential φ I lam n x = -2 * Real.log |isoEigenstate φ I lam n 0 x| := rfl

/-- Drift-potential relation $D^{(n)}(x) = -\frac{\mathrm{d}}{\mathrm{d}x} \hat{U}^{(n)}(x)$
between `isoDrift` and `isoDriftPotential`. -/
theorem isoDrift_eq_neg_deriv_isoDriftPotential (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ)
    (n : ℕ) (x : ℝ) :
    isoDrift φ I lam n x = -deriv (isoDriftPotential φ I lam n) x := by
  rw [isoDrift_def, show isoDriftPotential φ I lam n =
    fun y ↦ -2 * Real.log |isoEigenstate φ I lam n 0 y| from
    funext (isoDriftPotential_def φ I lam n)]
  rw [deriv_const_mul_field]
  ring

/-- In the 1-parameter case ($n = 1$), $\hat{U}^{(1)}(x) = 2 \ln |\Phi_0(x; \lambda_0)|$
since $\hat{\phi}_0^{(0)}(x) = \Phi_0(x; \lambda_0)^{-1}$. -/
theorem isoDriftPotential_one_eq (φ I : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (x : ℝ) :
    isoDriftPotential φ I lam 1 x = 2 * Real.log |virtualStateSingle φ I lam 0 x| := by
  rw [isoDriftPotential_def, isoEigenstate_apply, isoIntermEigenstate_succ]
  split_ifs with h
  · rw [isoVirtualState_zero, abs_inv, Real.log_inv]
    ring
  · exact absurd rfl h

end Papers.arxiv_2506_12939
