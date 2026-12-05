module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "General Fractional
   Dynamics", arXiv:2510.17806 (v1), https://arxiv.org/abs/2510.17806, DOI:
   https://doi.org/10.3390/math9131464. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2510_17806.SoninKernels

import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Volterra Power-Logarithmic Sonin Kernel Pair

Formalizes the ninth concrete Sonin kernel family (compiled Example 11) in Section 4 ("Examples
Non-Locality in form of Sonin Kernels") of Vasily E. Tarasov, *General Fractional Dynamics*,
arXiv:2510.17806v1:
- **Power-logarithmic kernel (`example9M`)**:
  $M(t) = \frac{A - \ln t}{\Gamma(\alpha)}\,t^{\alpha - 1}$ for $0 < \alpha < 1$ and
  $A \in \mathbb{R}$, belonging to $C_{-1, 0}(0, \infty)$ (`memCab_example9M`).
- **Volterra kernel (`example9K`, `example9H`)**:
  $K(t) = \mu_{\alpha, h}(t) = \int_0^\infty \frac{t^{z - \alpha}\,\mathrm{e}^{h z}}
  {\Gamma(z + 1 - \alpha)}\,\mathrm{d}z$ with $h = \psi(\alpha) - A =
  \frac{\Gamma'(\alpha)}{\Gamma(\alpha)} - A$, belonging to $C_{-1, 0}(0, \infty)$
  (`memCab_example9K`).
- **Sonin pair verification (`isSoninPair_example9`, `isSoninPair_example9_symm`)**: proves that
  $(M, K) \in \mathcal{S}_{-1}$ and $(K, M) \in \mathcal{S}_{-1}$ for all $0 < \alpha < 1$ and
  $A \in \mathbb{R}$ by differentiating the Euler Beta identity with respect to the order parameter
  at $\alpha$, exchanging integrals via Fubini's theorem, and evaluating the improper $z$-integral
  via the fundamental theorem of calculus on $(0, \infty)$.

## Main declarations

- `Papers.«arxiv-2510.17806».example9M`, `Papers.«arxiv-2510.17806».example9K`,
  `Papers.«arxiv-2510.17806».example9H`, `Papers.«arxiv-2510.17806».example9H_eq_deriv_Gamma_div`:
  power-logarithmic and Volterra kernels and the digamma parameter relation.
- `Papers.«arxiv-2510.17806».memCab_example9M`, `Papers.«arxiv-2510.17806».memCab_example9K`:
  membership in $C_{-1, 0}(0, \infty)$.
- `Papers.«arxiv-2510.17806».isSoninPair_example9`,
  `Papers.«arxiv-2510.17806».isSoninPair_example9_symm`: proof that `(example9M α A,
  example9K α (example9H α A))` and its symmetric pair belong to $\mathcal{S}_{-1}$.

## Source correspondence

* `GENERAL_FRACTIONAL_DYNAMICS_ForArXiV.tex` (Section 4,
  lines 970–988):
  - Example 11 (`\eqref{Example-9-M}`, `\eqref{Example-9-K}`, lines 971–987): `example9M`,
    `example9K`, `example9H`, `example9H_eq_deriv_Gamma_div`, `memCab_example9M`,
    `memCab_example9K`, `isSoninPair_example9`, `isSoninPair_example9_symm`.

-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Papers.arxiv_2510_17806

/-! ### Power-Logarithmic and Volterra Kernels -/

/-- First kernel of the power-logarithmic and Volterra Sonin family:
$M(t) = \frac{A - \ln t}{\Gamma(\alpha)} t^{\alpha - 1}$. -/
noncomputable def example9M (α A t : ℝ) : ℝ :=
  (A - Real.log t) / Real.Gamma α * t ^ (α - 1)

/-- Definitional unfolding of `example9M`. -/
lemma example9M_def (α A t : ℝ) :
    example9M α A t = (A - Real.log t) / Real.Gamma α * t ^ (α - 1) := rfl

/-- Second kernel of the power-logarithmic and Volterra Sonin family (Volterra function
$\mu_{\alpha, h}$):
$K(t) = \int_0^\infty \frac{t^{z - \alpha} \mathrm{e}^{h z}}{\Gamma(z + 1 - \alpha)}\,\mathrm{d}z$.
-/
noncomputable def example9K (α h t : ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), t ^ (z - α) * Real.exp (h * z) / Real.Gamma (z + 1 - α)

/-- Definitional unfolding of `example9K`. -/
lemma example9K_def (α h t : ℝ) :
    example9K α h t =
      ∫ z in Ioi (0 : ℝ), t ^ (z - α) * Real.exp (h * z) / Real.Gamma (z + 1 - α) := rfl

/-- Shift parameter $h = \psi(\alpha) - A = \frac{\Gamma'(\alpha)}{\Gamma(\alpha)} - A$ coupling
`example9M` and `example9K`. -/
noncomputable def example9H (α A : ℝ) : ℝ :=
  Real.digamma α - A

/-- Definitional unfolding of `example9H`. -/
lemma example9H_def (α A : ℝ) :
    example9H α A = Real.digamma α - A := rfl

/-- Logarithmic-derivative expression $h = \frac{\Gamma'(\alpha)}{\Gamma(\alpha)} - A$. -/
theorem example9H_eq_deriv_Gamma_div (α A : ℝ) :
    example9H α A = deriv Real.Gamma α / Real.Gamma α - A := by
  rw [example9H_def, Real.digamma_def, logDeriv_apply]

/-! ### Membership in $C_{-1, 0}(0, \infty)$ -/

private lemma rpow_mul_neg_log_le {r u : ℝ} (hr : 0 < r) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u ^ r * (-Real.log u) ≤ 1 / r := by
  have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  have hexp : -(r * Real.log u) ≤ u ^ (-r) := by
    calc -(r * Real.log u)
        ≤ -(r * Real.log u) + 1 := le_add_of_nonneg_right zero_le_one
      _ ≤ Real.exp (-(r * Real.log u)) := Real.add_one_le_exp _
      _ = u ^ (-r) := by
          rw [Real.rpow_def_of_pos hu0]
          congr 1
          ring
  have hmul : u ^ r * (-(r * Real.log u)) ≤ 1 := by
    calc u ^ r * (-(r * Real.log u))
        ≤ u ^ r * u ^ (-r) := mul_le_mul_of_nonneg_left hexp (Real.rpow_pos_of_pos hu0 r).le
      _ = 1 := by rw [← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero]
  rw [le_div_iff₀' hr]
  calc r * (u ^ r * (-Real.log u)) = u ^ r * (-(r * Real.log u)) := by ring
    _ ≤ 1 := hmul

private lemma continuousOn_rpow_mul_log_Ici {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun t : ℝ ↦ t ^ r * Real.log t) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
  · rw [show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext x; simp [le_iff_eq_or_lt]]
    refine continuousWithinAt_insert_self.mpr ?_
    rw [ContinuousWithinAt, Real.zero_rpow hr.ne', zero_mul]
    have hlim : Tendsto (fun u : ℝ ↦ (2 / r) * u ^ (r / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun u : ℝ ↦ (2 / r) * u ^ (r / 2) :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (half_pos hr).le)
      simpa [Real.zero_rpow (half_pos hr).ne'] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu.1.le hu.2.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 r),
      abs_of_nonpos hlog_np]
    have hpow : u ^ r = u ^ (r / 2) * u ^ (r / 2) := by
      rw [← Real.rpow_add hu.1]
      congr 1
      ring
    have hbd := rpow_mul_neg_log_le (half_pos hr) hu.1 hu.2.le
    rw [hpow, mul_assoc]
    calc u ^ (r / 2) * (u ^ (r / 2) * (-Real.log u))
        ≤ u ^ (r / 2) * (1 / (r / 2)) :=
          mul_le_mul_of_nonneg_left hbd (Real.rpow_pos_of_pos hu.1 (r / 2)).le
      _ = (2 / r) * u ^ (r / 2) := by ring
  · exact ((continuousAt_id.rpow_const (Or.inl ht_pos.ne')).mul
      (Real.continuousAt_log ht_pos.ne')).continuousWithinAt

/-- For $0 < \alpha < 1$ and $A \in \mathbb{R}$, `example9M α A` belongs to
$C_{-1, 0}(0, \infty)$. -/
theorem memCab_example9M {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (A : ℝ) :
    MemCab (-1) 0 (example9M α A) := by
  refine ⟨(α - 2) / 2, by linarith, by linarith,
    fun t ↦ (A * t ^ (α / 2) - t ^ (α / 2) * Real.log t) / Real.Gamma α,
    (((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (half_pos hα0).le))
      |>.continuousOn.sub (continuousOn_rpow_mul_log_Ici (half_pos hα0))).div_const _),
    fun t ht ↦ ?_⟩
  have hpow : t ^ ((α - 2) / 2) * t ^ (α / 2) = t ^ (α - 1) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [example9M_def]
  linear_combination ((A - Real.log t) / Real.Gamma α) * hpow.symm

private lemma continuousOn_inv_Gamma_Ioi :
    ContinuousOn (fun s : ℝ ↦ (Real.Gamma s)⁻¹) (Ioi 0) := by
  intro s (hs : 0 < s)
  have hpoles : ∀ m : ℕ, s ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact ((Real.differentiableAt_Gamma hpoles).continuousAt.inv₀
    (Real.Gamma_pos_of_pos hs).ne').continuousWithinAt

private lemma exists_exp_div_Gamma_add_le {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∃ C > 0, ∀ z ≥ 0, Real.exp (K * z) / Real.Gamma (z + c) ≤ C := by
  let M : ℝ := max K 0
  have hM_nn : 0 ≤ M := le_max_right K 0
  let a : ℝ := Real.exp M
  have ha : 0 < a := Real.exp_pos M
  have hcont : ContinuousOn (fun z : ℝ ↦ Real.exp (M * z) * (Real.Gamma (z + c))⁻¹)
      (Icc 0 (a + 1)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_inv_Gamma_Ioi.comp (continuousOn_id.add continuousOn_const)
        fun z hz ↦ mem_Ioi.mpr (by linarith [(mem_Icc.mp hz).1]))
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C₂ : ℝ := Real.exp (M * (a + 1)) / Real.Gamma (a + 1)
  refine ⟨max (max C₁ C₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz ↦ ?_⟩
  have hKM : Real.exp (K * z) / Real.Gamma (z + c) ≤ Real.exp (M * z) / Real.Gamma (z + c) :=
    div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left K 0) hz))
      (Real.Gamma_pos_of_pos (by linarith)).le
  refine hKM.trans ?_
  rcases le_or_gt z (a + 1) with hza | hza
  · have hb : Real.exp (M * z) / Real.Gamma (z + c) ≤ C₁ := by
      calc Real.exp (M * z) / Real.Gamma (z + c)
          = Real.exp (M * z) * (Real.Gamma (z + c))⁻¹ := div_eq_mul_inv _ _
        _ ≤ ‖Real.exp (M * z) * (Real.Gamma (z + c))⁻¹‖ := Real.le_norm_self _
        _ ≤ C₁ := hC₁ z ⟨hz, hza⟩
    exact hb.trans ((le_max_left C₁ C₂).trans (le_max_left _ 1))
  · have hzc : a + 1 < z + c := by linarith
    have ha1_pos : 0 < a + 1 := by linarith
    have hzc_pos : 0 < z + c := by linarith
    have hpoles : ∀ m : ℕ, a + 1 ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hconv := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt ha1_pos hzc_pos hzc
      (Real.hasDerivAt_log_Gamma hpoles)
    rw [slope_def_field, Function.comp_apply, Function.comp_apply,
      le_div_iff₀ (sub_pos.mpr hzc)] at hconv
    have hdig : M ≤ Real.digamma (a + 1) := by
      have h := (Real.digamma_le_log_le ha).2
      rwa [Real.log_exp M] at h
    have hineq : M * z - Real.log (Real.Gamma (z + c)) ≤
        M * (a + 1) - Real.log (Real.Gamma (a + 1)) := by
      have h1 : M * (z - (a + 1)) ≤ M * (z + c - (a + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hM_nn
      have h2 : M * (z + c - (a + 1)) ≤ Real.digamma (a + 1) * (z + c - (a + 1)) :=
        mul_le_mul_of_nonneg_right hdig (sub_pos.mpr hzc).le
      linarith
    have hexp := Real.exp_le_exp.mpr hineq
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos hzc_pos),
      Real.exp_log (Real.Gamma_pos_of_pos ha1_pos)] at hexp
    exact hexp.trans ((le_max_right C₁ C₂).trans (le_max_left _ 1))

private lemma exists_exp_div_Gamma_add_le_exp_neg {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∃ C > 0, ∀ z ≥ 0, Real.exp (K * z) / Real.Gamma (z + c) ≤ C * Real.exp (-z) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_exp_div_Gamma_add_le hc (K + 1)
  refine ⟨C, hC_pos, fun z hz ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_right (hC z hz) (Real.exp_pos (-z)).le
  rwa [div_mul_eq_mul_div, ← Real.exp_add, show (K + 1) * z + -z = K * z by ring] at h

/-- For $0 < \alpha < 1$ and $h \in \mathbb{R}$, the Volterra kernel `example9K α h` belongs to
$C_{-1, 0}(0, \infty)$. -/
theorem memCab_example9K {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (h : ℝ) :
    MemCab (-1) 0 (example9K α h) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let F : ℝ → ℝ → ℝ := fun t z ↦
    (max 0 t) ^ z * Real.exp (h * z) / Real.Gamma (z + 1 - α)
  have hY_cont : Continuous fun t : ℝ ↦ ∫ z in Ioi (0 : ℝ), F t z := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let R : ℝ := max (|t₀| + 1) 1
    have hR : 1 ≤ R := le_max_right _ _
    have hR_pos : 0 < R := zero_lt_one.trans_le hR
    obtain ⟨C, _, hC⟩ := exists_exp_div_Gamma_add_le_exp_neg h1α (Real.log R + h)
    have hnhds : Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
    refine continuousAt_of_dominated (bound := fun z ↦ C * Real.exp (-z))
      (Eventually.of_forall fun t ↦ ?_)
      (by
        filter_upwards [hnhds] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
        have hmt_le : max 0 t ≤ R :=
          max_le hR_pos.le ((by linarith [ht.1, ht.2, le_abs_self t₀] : t ≤ |t₀| + 1).trans
            (le_max_left _ _))
        have hpow_le : (max 0 t) ^ z ≤ Real.exp (Real.log R * z) := by
          rw [← Real.rpow_def_of_pos hR_pos]
          exact Real.rpow_le_rpow (le_max_left 0 t) hmt_le hz.le
        have hG : 0 < Real.Gamma (z + 1 - α) := Real.Gamma_pos_of_pos (by linarith)
        dsimp only [F]
        rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_left 0 t) _)
          (Real.exp_pos _).le) hG.le)]
        calc (max 0 t) ^ z * Real.exp (h * z) / Real.Gamma (z + 1 - α)
            ≤ Real.exp (Real.log R * z) * Real.exp (h * z) / Real.Gamma (z + 1 - α) := by
              gcongr
          _ = Real.exp ((Real.log R + h) * z) / Real.Gamma (z + 1 - α) := by
              rw [← Real.exp_add, add_mul]
          _ ≤ C * Real.exp (-z) := by
              simpa [add_sub_assoc] using hC z hz.le)
      ((integrableOn_exp_neg_Ioi 0).const_mul C)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
        dsimp only [F]
        exact (((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr hz.le).mul
          continuous_const |>.div_const _).continuousAt)
    have hF_cont : ContinuousOn (F t) (Ioi 0) := by
      have h1 : ContinuousOn (fun z : ℝ ↦ (max 0 t) ^ z * Real.exp (h * z)) (Ioi 0) := by
        by_cases ht_pos : 0 < max 0 t
        · exact (continuousOn_const.rpow continuousOn_id fun _ _ ↦ Or.inl ht_pos.ne').mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        · have ht0 : max 0 t = 0 := le_antisymm (not_lt.mp ht_pos) (le_max_left 0 t)
          refine (continuousOn_const (c := (0 : ℝ))).congr fun z hz ↦ ?_
          simp [ht0, Real.zero_rpow (mem_Ioi.mp hz).ne']
      have h2 : ContinuousOn (fun z : ℝ ↦ (Real.Gamma (z + 1 - α))⁻¹) (Ioi 0) :=
        continuousOn_inv_Gamma_Ioi.comp
          ((continuousOn_id.add continuousOn_const).sub continuousOn_const)
          fun z hz ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp hz])
      exact (h1.mul h2).congr fun z _ ↦ by simp only [F, Pi.mul_apply, div_eq_mul_inv]
    exact hF_cont.aestronglyMeasurable measurableSet_Ioi
  refine ⟨-α, by linarith, by linarith, fun t ↦ ∫ z in Ioi (0 : ℝ), F t z,
    hY_cont.continuousOn, fun t ht ↦ ?_⟩
  rw [example9K_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  dsimp only [F]
  rw [max_eq_right ht.le, mul_div_assoc', ← mul_assoc, ← Real.rpow_add ht,
    show -α + z = z - α by ring]

/-! ### Derivative of the Euler Beta Integral and Sonin Pair Proof -/

private lemma hasDerivAt_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (Real.Gamma x * Real.digamma x) x := by
  have hpoles : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd := (Real.differentiableAt_Gamma hpoles).hasDerivAt
  refine hd.congr_deriv ?_
  rw [Real.digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hx).ne']

private lemma hasDerivAt_inv_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ (Real.Gamma s)⁻¹) (-(Real.Gamma x)⁻¹ * Real.digamma x) x := by
  have hG : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  refine (hasDerivAt_Gamma_of_pos hx).inv hG |>.congr_deriv ?_
  field_simp [hG]

private lemma hasDerivAt_const_rpow_affine {a c : ℝ} (ha : 0 < a) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a ^ (x + c)) (a ^ (x₀ + c) * Real.log a) x₀ := by
  have heq : (fun x : ℝ ↦ a ^ (x + c)) = fun x : ℝ ↦ Real.exp (Real.log a * (x + c)) := by
    ext x
    exact Real.rpow_def_of_pos ha (x + c)
  rw [heq]
  have hd := (((hasDerivAt_id' x₀).add_const c).const_mul (Real.log a)).exp
  refine hd.congr_deriv ?_
  rw [← Real.rpow_def_of_pos ha (x₀ + c)]
  ring

private lemma laplaceConv_powerKernel_deriv_param {α z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    IntegrableOn
      (fun τ : ℝ ↦
        ((t - τ) ^ (α - 1) * (Real.log (t - τ) - Real.digamma α) / Real.Gamma α) *
          (τ ^ (z - α) / Real.Gamma (z + 1 - α))) (Ioo 0 t) ∧
    (∫ τ in Ioo 0 t,
      ((t - τ) ^ (α - 1) * (Real.log (t - τ) - Real.digamma α) / Real.Gamma α) *
        (τ ^ (z - α) / Real.Gamma (z + 1 - α))) =
      t ^ z / Real.Gamma (z + 1) * (Real.log t - Real.digamma (z + 1)) := by
  let s : Set ℝ := Ioo (α / 2) 1
  have hs : s ∈ 𝓝 α := Ioo_mem_nhds (by linarith) hα1
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let F : ℝ → ℝ → ℝ := fun w τ ↦
    ((t - τ) ^ (w - 1) / Real.Gamma w) * (τ ^ (z - α) / Real.Gamma (z + 1 - α))
  let F' : ℝ → ℝ → ℝ := fun w τ ↦
    ((t - τ) ^ (w - 1) * (Real.log (t - τ) - Real.digamma w) / Real.Gamma w) *
      (τ ^ (z - α) / Real.Gamma (z + 1 - α))
  have hF_meas : ∀ᶠ w in 𝓝 α, AEStronglyMeasurable (F w) μ :=
    Eventually.of_forall fun w ↦ by
      dsimp only [F]
      exact ((((measurable_const.sub measurable_id).pow_const (w - 1)).div_const _).mul
        ((measurable_id.pow_const (z - α)).div_const _)).aestronglyMeasurable
  have hF_int : Integrable (F α) μ := by
    refine ((memCnegOne_powerKernel hα0).integrableOn_laplaceConv
      (memCnegOne_powerKernel (by linarith : 0 < z + 1 - α)) ht).congr_fun ?_ measurableSet_Ioo
    intro τ _
    dsimp only [F]
    rw [powerKernel_def, powerKernel_def, show z + 1 - α - 1 = z - α by ring]
  have hF'_meas : AEStronglyMeasurable (F' α) μ := by
    dsimp only [F']
    have m1 : Measurable fun τ : ℝ ↦ (t - τ) ^ (α - 1) :=
      (measurable_const.sub measurable_id).pow_const (α - 1)
    have m2 : Measurable fun τ : ℝ ↦ Real.log (t - τ) - Real.digamma α :=
      (Real.measurable_log.comp (measurable_const.sub measurable_id)).sub measurable_const
    exact (((m1.mul m2).div_const _).mul
      ((measurable_id.pow_const (z - α)).div_const _)).aestronglyMeasurable
  have hIcc_pos : Icc (α / 2) 1 ⊆ Ioi 0 := fun _ hw ↦ lt_of_lt_of_le (half_pos hα0) hw.1
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_inv_Gamma_Ioi.mono hIcc_pos)
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 1 ⟨by linarith, le_rfl⟩)
  have hdg_cont : ContinuousOn (fun w : ℝ ↦ Real.digamma w / Real.Gamma w) (Icc (α / 2) 1) := by
    have hmul := ((Real.contDiffOn_polygamma_Ioi 0).continuousOn.mono hIcc_pos).mul
      (continuousOn_inv_Gamma_Ioi.mono hIcc_pos)
    refine hmul.congr fun w _ ↦ ?_
    simp [Real.polygamma_zero, div_eq_mul_inv]
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hdg_cont
  have hC₂_nn : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 1 ⟨by linarith, le_rfl⟩)
  let R : ℝ := max t 1
  have hR_ge : 1 ≤ R := le_max_right t 1
  have ht_le_R : t ≤ R := le_max_left t 1
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR_ge
  let bound : ℝ → ℝ := fun τ ↦
    (C₁ * ((4 / α) * (t - τ) ^ (α / 4 - 1) + Real.log R) +
      C₂ * ((t - τ) ^ (α / 2 - 1) + 1)) * (τ ^ (z - α) / Real.Gamma (z + 1 - α))
  have hbound_int : Integrable bound μ := by
    have hz1α : 0 < z + 1 - α := by linarith
    have hint1 : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (α / 4 - 1) * τ ^ (z - α)) (Ioo 0 t) := by
      refine (integrableOn_sub_rpow_mul_rpow_sub_Ioo (α := α / 4) (β := z + 1 - α)
        (by positivity) hz1α ht).congr_fun (fun τ _ ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [sub_zero, show z + 1 - α - 1 = z - α by ring]
    have hint2 : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (α / 2 - 1) * τ ^ (z - α)) (Ioo 0 t) := by
      refine (integrableOn_sub_rpow_mul_rpow_sub_Ioo (α := α / 2) (β := z + 1 - α)
        (by positivity) hz1α ht).congr_fun (fun τ _ ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [sub_zero, show z + 1 - α - 1 = z - α by ring]
    have hint3 : IntegrableOn (fun τ : ℝ ↦ τ ^ (z - α)) (Ioo 0 t) := by
      refine (integrableOn_sub_rpow_mul_rpow_sub_Ioo (α := 1) (β := z + 1 - α)
        zero_lt_one hz1α ht).congr_fun (fun τ _ ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [sub_zero, show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, one_mul,
        show z + 1 - α - 1 = z - α by ring]
    have hsum : Integrable _ μ :=
      ((hint1.const_mul (C₁ * (4 / α) / Real.Gamma (z + 1 - α))).add
        (hint3.const_mul (C₁ * Real.log R / Real.Gamma (z + 1 - α)))).add
        ((hint2.const_mul (C₂ / Real.Gamma (z + 1 - α))).add
        (hint3.const_mul (C₂ / Real.Gamma (z + 1 - α))))
    refine hsum.congr (Eventually.of_forall fun τ ↦ ?_)
    simp only [bound, Pi.add_apply]
    ring
  have h_bound : ∀ᵐ τ ∂μ, ∀ w ∈ s, ‖F' w τ‖ ≤ bound τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ w hw
    have hw_Icc : w ∈ Icc (α / 2) 1 := Ioo_subset_Icc_self hw
    have hu_pos : 0 < t - τ := sub_pos.mpr hτ.2
    have hu_le_R : t - τ ≤ R := (by linarith [hτ.1] : t - τ ≤ t).trans ht_le_R
    have hfac_nn : 0 ≤ τ ^ (z - α) / Real.Gamma (z + 1 - α) :=
      div_nonneg (Real.rpow_nonneg hτ.1.le _) (Real.Gamma_pos_of_pos (by linarith)).le
    have hbd1 : (t - τ) ^ (w - 1) * |Real.log (t - τ)| ≤
        (4 / α) * (t - τ) ^ (α / 4 - 1) + Real.log R := by
      rcases le_or_gt (t - τ) 1 with hu1 | hu1
      · have hlog_np : Real.log (t - τ) ≤ 0 := Real.log_nonpos hu_pos.le hu1
        rw [abs_of_nonpos hlog_np]
        have hr1 : (t - τ) ^ (w - 1) ≤ (t - τ) ^ (α / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 (by linarith [hw.1])
        have hq := rpow_mul_neg_log_le (by positivity : 0 < α / 4) hu_pos hu1
        have hmul_q : (t - τ) ^ (α / 2 - 1) * (-Real.log (t - τ)) ≤
            (4 / α) * (t - τ) ^ (α / 4 - 1) := by
          have hpow : (t - τ) ^ (α / 2 - 1) =
              (t - τ) ^ (α / 4 - 1) * (t - τ) ^ (α / 4) := by
            rw [← Real.rpow_add hu_pos]
            congr 1
            ring
          rw [hpow, mul_assoc]
          calc (t - τ) ^ (α / 4 - 1) * ((t - τ) ^ (α / 4) * (-Real.log (t - τ)))
              ≤ (t - τ) ^ (α / 4 - 1) * (1 / (α / 4)) :=
                mul_le_mul_of_nonneg_left hq (Real.rpow_pos_of_pos hu_pos _).le
            _ = (4 / α) * (t - τ) ^ (α / 4 - 1) := by ring
        have hstep1 : (t - τ) ^ (w - 1) * (-Real.log (t - τ)) ≤
            (t - τ) ^ (α / 2 - 1) * (-Real.log (t - τ)) :=
          mul_le_mul_of_nonneg_right hr1 (neg_nonneg.mpr hlog_np)
        exact le_add_of_le_of_nonneg (hstep1.trans hmul_q) hlogR_nn
      · have hlog_nn : 0 ≤ Real.log (t - τ) := (Real.log_pos hu1).le
        rw [abs_of_nonneg hlog_nn]
        have hr1 : (t - τ) ^ (w - 1) ≤ 1 := by
          calc (t - τ) ^ (w - 1) ≤ (t - τ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith [hw.2])
            _ = 1 := Real.rpow_zero _
        have hlog_le : Real.log (t - τ) ≤ Real.log R := Real.log_le_log hu_pos hu_le_R
        have hmul_le : (t - τ) ^ (w - 1) * Real.log (t - τ) ≤ Real.log R := by
          calc (t - τ) ^ (w - 1) * Real.log (t - τ)
              ≤ 1 * Real.log R := mul_le_mul hr1 hlog_le hlog_nn zero_le_one
            _ = Real.log R := one_mul _
        exact le_add_of_nonneg_of_le (by positivity) hmul_le
    have hbd2 : (t - τ) ^ (w - 1) ≤ (t - τ) ^ (α / 2 - 1) + 1 := by
      rcases le_or_gt (t - τ) 1 with hu1 | hu1
      · exact le_add_of_le_of_nonneg
          (Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 (by linarith [hw.1])) zero_le_one
      · have hr1 : (t - τ) ^ (w - 1) ≤ 1 := by
          calc (t - τ) ^ (w - 1) ≤ (t - τ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith [hw.2])
            _ = 1 := Real.rpow_zero _
        exact le_add_of_nonneg_of_le (Real.rpow_pos_of_pos hu_pos _).le hr1
    have hsplit : ((t - τ) ^ (w - 1) * (Real.log (t - τ) - Real.digamma w) / Real.Gamma w) =
        (Real.Gamma w)⁻¹ * ((t - τ) ^ (w - 1) * Real.log (t - τ)) -
          (Real.digamma w / Real.Gamma w) * (t - τ) ^ (w - 1) := by
      ring
    dsimp only [F', bound]
    rw [norm_mul, hsplit, Real.norm_of_nonneg hfac_nn]
    refine mul_le_mul_of_nonneg_right ?_ hfac_nn
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, Real.norm_eq_abs ((Real.Gamma w)⁻¹),
        Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _), Real.norm_eq_abs (Real.log (t - τ))]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hC₁ w hw_Icc) hbd1
        (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (abs_nonneg _)) hC₁_nn
    · rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
      exact mul_le_mul (hC₂ w hw_Icc) hbd2 (Real.rpow_nonneg hu_pos.le _) hC₂_nn
  have h_diff : ∀ᵐ τ ∂μ, ∀ w ∈ s, HasDerivAt (fun u ↦ F u τ) (F' w τ) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ w hw
    have hu_pos : 0 < t - τ := sub_pos.mpr hτ.2
    have hw_pos : 0 < w := by linarith [hw.1]
    have h1 : HasDerivAt (fun u : ℝ ↦ (t - τ) ^ (u - 1))
        ((t - τ) ^ (w - 1) * Real.log (t - τ)) w := by
      simpa [sub_eq_add_neg] using hasDerivAt_const_rpow_affine (c := -1) hu_pos w
    have h2 : HasDerivAt Real.Gamma (Real.Gamma w * Real.digamma w) w :=
      hasDerivAt_Gamma_of_pos hw_pos
    have hG : Real.Gamma w ≠ 0 := (Real.Gamma_pos_of_pos hw_pos).ne'
    have h12 : HasDerivAt (fun u : ℝ ↦ (t - τ) ^ (u - 1) / Real.Gamma u)
        ((t - τ) ^ (w - 1) * (Real.log (t - τ) - Real.digamma w) / Real.Gamma w) w := by
      refine (h1.div h2 hG).congr_deriv ?_
      field_simp [hG]
    exact h12.mul_const (τ ^ (z - α) / Real.Gamma (z + 1 - α))
  obtain ⟨hF'_int, hd_lhs⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hd_rhs : HasDerivAt (fun w : ℝ ↦ t ^ (w + z - α) / Real.Gamma (w + z + 1 - α))
      (t ^ z / Real.Gamma (z + 1) * (Real.log t - Real.digamma (z + 1))) α := by
    have hpow : HasDerivAt (fun w : ℝ ↦ t ^ (w + z - α)) (t ^ z * Real.log t) α := by
      have h := hasDerivAt_const_rpow_affine (a := t) (c := z - α) ht α
      simpa [show α + (z - α) = z by ring, add_sub_assoc] using h
    have hgam : HasDerivAt (fun w : ℝ ↦ (Real.Gamma (w + z + 1 - α))⁻¹)
        (-(Real.Gamma (z + 1))⁻¹ * Real.digamma (z + 1)) α := by
      have hshift : HasDerivAt (fun w : ℝ ↦ w + (z + 1 - α)) 1 α :=
        (hasDerivAt_id' α).add_const (z + 1 - α)
      have hc := (hasDerivAt_inv_Gamma_of_pos (by linarith : 0 < α + (z + 1 - α))).comp α hshift
      refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        dsimp only [Function.comp_apply]; congr 2; ring)).congr_deriv ?_
      simp [show α + (z + 1 - α) = z + 1 by ring]
    refine ((hpow.mul hgam).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp [div_eq_mul_inv])).congr_deriv ?_
    rw [show α + z - α = z by ring, show α + z + 1 - α = z + 1 by ring, div_eq_mul_inv]
    ring
  have hev_eq : (fun w : ℝ ↦ ∫ τ, F w τ ∂μ) =ᶠ[𝓝 α]
      fun w : ℝ ↦ t ^ (w + z - α) / Real.Gamma (w + z + 1 - α) := by
    filter_upwards [hs] with w hw
    have hw_pos : 0 < w := by linarith [hw.1]
    have hconv := laplaceConv_powerKernel_powerKernel hw_pos (by linarith : 0 < z + 1 - α) ht
    have heq_int : (∫ τ, F w τ ∂μ) = laplaceConv (powerKernel w) (powerKernel (z + 1 - α)) t := by
      rw [laplaceConv_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      dsimp only [F]
      rw [powerKernel_def, powerKernel_def, show z + 1 - α - 1 = z - α by ring]
    rw [heq_int, hconv, powerKernel_def]
    congr 1
    · congr 1; ring
    · congr 1; ring
  exact ⟨hF'_int, (hd_lhs.congr_of_eventuallyEq hev_eq.symm).unique hd_rhs⟩

private lemma laplaceConv_example9M_powerKernel_exp {α A z t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    (∫ τ in Ioo 0 t,
      example9M α A (t - τ) * (τ ^ (z - α) * Real.exp (example9H α A * z) /
        Real.Gamma (z + 1 - α))) =
      t ^ z * Real.exp (example9H α A * z) / Real.Gamma (z + 1) *
        (Real.digamma (z + 1) - Real.log t - example9H α A) := by
  let h : ℝ := example9H α A
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨hint1, hev1⟩ := laplaceConv_powerKernel_deriv_param hα0 hα1 hz ht
  have hint2 : IntegrableOn
      (fun τ : ℝ ↦ ((t - τ) ^ (α - 1) / Real.Gamma α) * (τ ^ (z - α) / Real.Gamma (z + 1 - α)))
      (Ioo 0 t) := by
    refine ((memCnegOne_powerKernel hα0).integrableOn_laplaceConv
      (memCnegOne_powerKernel (by linarith : 0 < z + 1 - α)) ht).congr_fun ?_ measurableSet_Ioo
    intro τ _
    dsimp only
    rw [powerKernel_def, powerKernel_def, show z + 1 - α - 1 = z - α by ring]
  have hev2 :
      (∫ τ in Ioo 0 t,
        ((t - τ) ^ (α - 1) / Real.Gamma α) * (τ ^ (z - α) / Real.Gamma (z + 1 - α))) =
        t ^ z / Real.Gamma (z + 1) := by
    have hconv := laplaceConv_powerKernel_powerKernel hα0 (by linarith : 0 < z + 1 - α) ht
    rw [laplaceConv_def] at hconv
    refine (setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_).trans hconv |>.trans ?_
    · rw [powerKernel_def, powerKernel_def, show z + 1 - α - 1 = z - α by ring]
    · rw [powerKernel_def]
      congr 1
      · congr 1; ring
      · congr 1; ring
  have hcongr : EqOn
      (fun τ : ℝ ↦ example9M α A (t - τ) * (τ ^ (z - α) / Real.Gamma (z + 1 - α)))
      (fun τ : ℝ ↦
        -(((t - τ) ^ (α - 1) * (Real.log (t - τ) - Real.digamma α) / Real.Gamma α) *
          (τ ^ (z - α) / Real.Gamma (z + 1 - α))) -
          h * (((t - τ) ^ (α - 1) / Real.Gamma α) *
            (τ ^ (z - α) / Real.Gamma (z + 1 - α))))
      (Ioo 0 t) := fun τ _ ↦ by
    dsimp only [example9M, h, example9H]
    ring
  have hneg : IntegrableOn
      (fun τ : ℝ ↦
        -(((t - τ) ^ (α - 1) * (Real.log (t - τ) - Real.digamma α) / Real.Gamma α) *
          (τ ^ (z - α) / Real.Gamma (z + 1 - α)))) (Ioo 0 t) :=
    hint1.neg
  have hbase :
      (∫ τ in Ioo 0 t, example9M α A (t - τ) * (τ ^ (z - α) / Real.Gamma (z + 1 - α))) =
        t ^ z / Real.Gamma (z + 1) * (Real.digamma (z + 1) - Real.log t - h) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      integral_sub hneg (hint2.const_mul h), integral_neg, integral_const_mul, hev1, hev2]
    ring
  have hexp_eq :
      (∫ τ in Ioo 0 t,
        example9M α A (t - τ) *
          (τ ^ (z - α) * Real.exp (h * z) / Real.Gamma (z + 1 - α))) =
        Real.exp (h * z) *
          ∫ τ in Ioo 0 t, example9M α A (t - τ) * (τ ^ (z - α) / Real.Gamma (z + 1 - α)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    ring
  rw [hexp_eq, hbase]
  ring

/-- **Ninth Sonin pair**: for $0 < \alpha < 1$, $A \in \mathbb{R}$, and
$h = \psi(\alpha) - A = \frac{\Gamma'(\alpha)}{\Gamma(\alpha)} - A$, the power-logarithmic kernel
`example9M α A` and Volterra kernel `example9K α h` form a Sonin pair in $\mathcal{S}_{-1}$. -/
theorem isSoninPair_example9 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (A : ℝ) :
    IsSoninPair (example9M α A) (example9K α (example9H α A)) := by
  let h : ℝ := example9H α A
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hM_cab := memCab_example9M hα0 hα1 A
  have hK_cab := memCab_example9K hα0 hα1 h
  refine ⟨hM_cab, hK_cab, fun t ht ↦ ?_⟩
  let G : ℝ → ℝ → ℝ := fun τ z ↦
    example9M α A (t - τ) * (τ ^ (z - α) * Real.exp (h * z) / Real.Gamma (z + 1 - α))
  let μτ : Measure ℝ := volume.restrict (Ioo 0 t)
  let μz : Measure ℝ := volume.restrict (Ioi 0)
  have hG_int : Integrable (Function.uncurry G) (μτ.prod μz) := by
    have hM_c1 := hM_cab.memCnegOne le_rfl
    rcases hM_c1 with ⟨pM, hpM, YM, hYM_cont, hMYM⟩
    obtain ⟨C_M, hC_M⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hYM_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
    have hC_M_nn : 0 ≤ C_M := (norm_nonneg _).trans (hC_M 0 ⟨le_rfl, ht.le⟩)
    let R : ℝ := max t 1
    have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right t 1)
    obtain ⟨C_K, hC_K_pos, hC_K⟩ := exists_exp_div_Gamma_add_le_exp_neg h1α (Real.log R + h)
    let g1 : ℝ → ℝ := fun τ ↦ (t - τ) ^ pM * τ ^ (-α)
    let g2 : ℝ → ℝ := fun z ↦ (C_M * C_K) * Real.exp (-z)
    have hg1 : Integrable g1 μτ := by
      refine IntegrableOn.congr_fun
        (integrableOn_sub_rpow_mul_rpow_sub_Ioo (α := pM + 1) (β := 1 - α)
          (by linarith) h1α ht) (fun τ _ ↦ ?_) measurableSet_Ioo
      dsimp only [g1]
      rw [sub_zero, show pM + 1 - 1 = pM by ring, show 1 - α - 1 = -α by ring]
    have hg2 : Integrable g2 μz := (integrableOn_exp_neg_Ioi 0).const_mul (C_M * C_K)
    have hdom := hg1.mul_prod hg2
    have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μτ.prod μz) := by
      rw [Measure.prod_restrict]
      have hcontM : ContinuousOn (fun p : ℝ × ℝ ↦ example9M α A (t - p.1)) (Ioo 0 t ×ˢ Ioi 0) :=
        (hM_cab.memCnegOne le_rfl).continuousOn_Ioi.comp
          (continuousOn_const.sub continuousOn_fst) fun p hp ↦ sub_pos.mpr hp.1.2
      have hcontK : ContinuousOn
          (fun p : ℝ × ℝ ↦ p.1 ^ (p.2 - α) * Real.exp (h * p.2) * (Real.Gamma (p.2 + 1 - α))⁻¹)
          (Ioo 0 t ×ˢ Ioi 0) := by
        refine ((continuousOn_fst.rpow (continuousOn_snd.sub continuousOn_const)
          fun p (hp : p ∈ Ioo 0 t ×ˢ Ioi 0) ↦
            Or.inl (mem_Ioo.mp (mem_prod.mp hp).1).1.ne').mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul ?_
        exact continuousOn_inv_Gamma_Ioi.comp
          ((continuousOn_snd.add continuousOn_const).sub continuousOn_const)
          fun p (hp : p ∈ Ioo 0 t ×ˢ Ioi 0) ↦
            mem_Ioi.mpr (by linarith [mem_Ioi.mp (mem_prod.mp hp).2])
      have hcontG : ContinuousOn (Function.uncurry G) (Ioo 0 t ×ˢ Ioi 0) := by
        refine (hcontM.mul hcontK).congr fun p _ ↦ ?_
        simp only [Function.uncurry_def, G, Pi.mul_apply, div_eq_mul_inv]
      exact hcontG.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioi)
    have h_ae : ∀ᵐ p ∂(μτ.prod μz), p ∈ Ioo 0 t ×ˢ Ioi 0 :=
      (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Ioi)).mpr
        ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦
          (ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ ⟨hτ, hz⟩)
    refine hdom.mono' hG_meas ?_
    filter_upwards [h_ae] with p ⟨hτ, (hz : 0 < p.2)⟩
    have hsub : 0 < t - p.1 := sub_pos.mpr hτ.2
    have hpM_le : ‖example9M α A (t - p.1)‖ ≤ C_M * (t - p.1) ^ pM := by
      rw [hMYM (t - p.1) hsub, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hsub.le pM),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hC_M (t - p.1) ⟨hsub.le, by linarith [hτ.1]⟩)
        (Real.rpow_nonneg hsub.le pM)
    have hpτ_le : p.1 ^ p.2 ≤ Real.exp (Real.log R * p.2) := by
      rw [← Real.rpow_def_of_pos hR_pos]
      exact Real.rpow_le_rpow hτ.1.le (hτ.2.le.trans (le_max_left t 1)) hz.le
    have hpK_nn : 0 ≤ p.1 ^ (p.2 - α) * Real.exp (h * p.2) / Real.Gamma (p.2 + 1 - α) :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg hτ.1.le _) (Real.exp_pos _).le)
        (Real.Gamma_pos_of_pos (by linarith)).le
    have hpK_le : ‖p.1 ^ (p.2 - α) * Real.exp (h * p.2) / Real.Gamma (p.2 + 1 - α)‖ ≤
        C_K * Real.exp (-p.2) * p.1 ^ (-α) := by
      rw [Real.norm_of_nonneg hpK_nn, show p.2 - α = -α + p.2 by ring, Real.rpow_add hτ.1,
        show p.1 ^ (-α) * p.1 ^ p.2 * Real.exp (h * p.2) / Real.Gamma (p.2 + 1 - α) =
          (p.1 ^ p.2 * Real.exp (h * p.2) / Real.Gamma (p.2 + 1 - α)) * p.1 ^ (-α) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hτ.1.le _)
      calc p.1 ^ p.2 * Real.exp (h * p.2) / Real.Gamma (p.2 + 1 - α)
          ≤ Real.exp (Real.log R * p.2) * Real.exp (h * p.2) / Real.Gamma (p.2 + 1 - α) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpτ_le (Real.exp_pos _).le)
              (Real.Gamma_pos_of_pos (by linarith)).le
        _ = Real.exp ((Real.log R + h) * p.2) / Real.Gamma (p.2 + 1 - α) := by
            rw [← Real.exp_add, add_mul]
        _ ≤ C_K * Real.exp (-p.2) := by
            simpa [add_sub_assoc] using hC_K p.2 hz.le
    simp only [Function.uncurry_def, G, g1, g2]
    rw [norm_mul]
    calc ‖example9M α A (t - p.1)‖ *
          ‖p.1 ^ (p.2 - α) * Real.exp (h * p.2) / Real.Gamma (p.2 + 1 - α)‖
        ≤ (C_M * (t - p.1) ^ pM) * (C_K * Real.exp (-p.2) * p.1 ^ (-α)) :=
          mul_le_mul hpM_le hpK_le (norm_nonneg _)
            (mul_nonneg hC_M_nn (Real.rpow_nonneg hsub.le pM))
      _ = (t - p.1) ^ pM * p.1 ^ (-α) * (C_M * C_K * Real.exp (-p.2)) := by ring
  have hswap := MeasureTheory.integral_integral_swap hG_int
  have hLHS : laplaceConv (example9M α A) (example9K α h) t =
      ∫ τ in Ioo 0 t, ∫ z in Ioi 0, G τ z := by
    rw [laplaceConv_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [example9K_def, ← integral_const_mul]
  let Φ : ℝ → ℝ := fun z ↦ -(t ^ z * Real.exp (h * z) / Real.Gamma (z + 1))
  let Φ' : ℝ → ℝ := fun z ↦
    t ^ z * Real.exp (h * z) / Real.Gamma (z + 1) * (Real.digamma (z + 1) - Real.log t - h)
  have hRHS_eq : (∫ z in Ioi (0 : ℝ), ∫ τ in Ioo 0 t, G τ z) = ∫ z in Ioi (0 : ℝ), Φ' z :=
    setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦
      laplaceConv_example9M_powerKernel_exp hα0 hα1 hz ht
  have hΦ'_int : IntegrableOn Φ' (Ioi 0) := by
    have hprod := hG_int.integral_prod_right
    refine hprod.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    exact laplaceConv_example9M_powerKernel_exp hα0 hα1 hz ht
  have hΦ_deriv : ∀ z ∈ Ici (0 : ℝ), HasDerivAt Φ (Φ' z) z := fun z (hz : 0 ≤ z) ↦ by
    have hz1 : 0 < z + 1 := by linarith
    have h1 : HasDerivAt (fun s : ℝ ↦ t ^ s) (t ^ z * Real.log t) z := by
      simpa using hasDerivAt_const_rpow_affine (a := t) (c := 0) ht z
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (h * s)) (Real.exp (h * z) * h) z := by
      simpa using (((hasDerivAt_id' z).const_mul h).exp)
    have h3 : HasDerivAt (fun s : ℝ ↦ (Real.Gamma (s + 1))⁻¹)
        (-(Real.Gamma (z + 1))⁻¹ * Real.digamma (z + 1)) z := by
      have hsh : HasDerivAt (fun s : ℝ ↦ s + 1) 1 z := (hasDerivAt_id' z).add_const 1
      exact ((hasDerivAt_inv_Gamma_of_pos hz1).comp z hsh).congr_deriv (mul_one _)
    refine ((((h1.mul h2).mul h3).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        simp only [Φ, Pi.neg_apply, Pi.mul_apply, div_eq_mul_inv])).congr_deriv ?_
    simp only [Φ', Pi.mul_apply, div_eq_mul_inv]
    ring
  have hΦ_tend : Tendsto Φ atTop (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := exists_exp_div_Gamma_add_le_exp_neg zero_lt_one (Real.log t + h)
    have hlim : Tendsto (fun z : ℝ ↦ C * Real.exp (-z)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    dsimp only [Φ]
    rw [norm_neg, Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
      (Real.exp_pos _).le) (Real.Gamma_pos_of_pos (by linarith)).le),
      Real.rpow_def_of_pos ht, ← Real.exp_add, show Real.log t * z + h * z = (Real.log t + h) * z
        by ring]
    exact hC z hz
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hΦ_deriv hΦ'_int hΦ_tend
  rw [hLHS, hswap, hRHS_eq, hftc]
  simp [Φ]

/-- By symmetry, `(example9K α (example9H α A), example9M α A)` is a Sonin kernel pair in
$\mathcal{S}_{-1}$ for all $0 < \alpha < 1$ and $A \in \mathbb{R}$. -/
theorem isSoninPair_example9_symm {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (A : ℝ) :
    IsSoninPair (example9K α (example9H α A)) (example9M α A) :=
  (isSoninPair_example9 hα0 hα1 A).symm

/-- Non-vacuity witness for the power-logarithmic and Volterra Sonin family at $\alpha = 1 / 2$
and $A = 0$. -/
theorem example9_witness_one_half :
    IsSoninPair (example9M (1 / 2) 0) (example9K (1 / 2) (example9H (1 / 2) 0)) :=
  isSoninPair_example9 (by norm_num) (by norm_num) 0

end Papers.arxiv_2510_17806
