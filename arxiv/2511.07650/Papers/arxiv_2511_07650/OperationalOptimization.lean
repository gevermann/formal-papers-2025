module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2511_07650.DensityLaws
public import Papers.arxiv_2511_07650.FiniteBufferVolterraDet
public import Papers.arxiv_2511_07650.Operational
public import TauCeti.Probability.Cdf

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2511_07650.FiniteBufferVolterra
import Papers.arxiv_2511_07650.ZeroBufferVolterra

/-!
# Operational Staffing and Buffer Optimization Problems (Section 5.2.1–5.2.2)

Formalizes the zero-buffer staffing optimization problem (Section 5.2.1) and the joint
staffing-and-buffer optimization problem (Section 5.2.2) of `arXiv:2511.07650v2`
(`queue_loss_v2.tex`), together with solution well-definedness, monotonicity/antitonicity in the
blocking threshold `α`, and explicit errata counterexamples and `sInf` repairs:

- **Canonical acceptance probabilities & solution well-definedness**:
  `zbCanonicalW`, `IsZbEmptyVolterraSol`, `zbCanonicalW_eq_of_sol`, `zbCanonicalW_mem_Icc`,
  `zbEmptyVolterra_exists`, `fbCanonicalDep`, `fbCanonicalW3`, `fbCanonicalW3_eq_of_sol`,
  `fbCanonicalW3_mem_Icc`, `fbEmptyVolterra_exists`.
- **Feasible sets, optimal values, and monotonicity**:
  `forall_mem_Icc_iff_le_sInf`, `zbStaffingFeasible`, `zbOptimalCapacity`,
  `fbFixedCapBufFeasible`, `fbJointFeasible`, `fbOptimalCost`, and threshold monotonicity.
- **Section 5.2.1 & 5.2.2 errata counterexamples & sharp `sInf` repairs**:
  `zbExample_opt_no_min_no_root` and `fbExample_opt_no_min_no_root` prove on `T = 1`, `λ ≡ 2`,
  `G = expMeasure 1`, `α = 1 / 5` (and `v = 1 / 2`) that the feasible staffing, fixed-`c` buffer,
  and joint cost sets are open intervals `(c₀, ∞)`, `(1 - log 2, ∞)`, and `(1 - exp (-1), ∞)` with
  no attained minimum and no bisection root `inf = 1 - α` or `essInf = 1 - α`, while computing
  their exact `sInf` optima.

## Formalization notes

See `README.md#formalization-notes` for Section 5.2.1 and Section 5.2.2 (attained minimum
and bisection root `1 - α` errors).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section CanonicalWellDefinedness

/-- Canonical acceptance probability `w_c(t)` for the `c`-scaled empty-start zero-buffer
Volterra system. -/
def zbCanonicalW (c : ℝ) (lam g ρ z : ℝ → ℝ) (t : ℝ) : ℝ :=
  if ρ t < c then 1 else if lam t = 0 then 1 else
    min ((∫ u in Ioc 0 t, z u * lam u * g (t - u)) / lam t) 1

/-- Definitional equation for `zbCanonicalW`. -/
theorem zbCanonicalW_def (c : ℝ) (lam g ρ z : ℝ → ℝ) (t : ℝ) :
    zbCanonicalW c lam g ρ z t = if ρ t < c then 1 else if lam t = 0 then 1 else
      min ((∫ u in Ioc 0 t, z u * lam u * g (t - u)) / lam t) 1 := by rfl

/-- Empty-start `c`-scaled zero-buffer Volterra solution predicate on `[0, T]`. -/
def IsZbEmptyVolterraSol (T c : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (ρ z : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c) ∧
    AEStronglyMeasurable z (volume.restrict (Icc 0 T)) ∧
    (∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ z u ∧ z u ≤ 1) ∧
    (∀ t ∈ Icc 0 T, ρ t = ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u)

/-- Equivalence unfolding `IsZbEmptyVolterraSol`. -/
@[simp] theorem isZbEmptyVolterraSol_iff (T c : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ)
    (ρ z : ℝ → ℝ) :
    IsZbEmptyVolterraSol T c lam G ρ z ↔
      (∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c) ∧
      AEStronglyMeasurable z (volume.restrict (Icc 0 T)) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ z u ∧ z u ≤ 1) ∧
      (∀ t ∈ Icc 0 T, ρ t = ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u) := by rfl

/-- Definitional equation for `IsZbEmptyVolterraSol`. -/
theorem isZbEmptyVolterraSol_def (T c : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (ρ z : ℝ → ℝ) :
    IsZbEmptyVolterraSol T c lam G ρ z =
      ((∀ t ∈ Icc 0 T, 0 ≤ ρ t ∧ ρ t ≤ c) ∧
      AEStronglyMeasurable z (volume.restrict (Icc 0 T)) ∧
      (∀ᵐ u ∂(volume.restrict (Icc 0 T)), (if ρ u < c then (1 : ℝ) else 0) ≤ z u ∧ z u ≤ 1) ∧
      (∀ t ∈ Icc 0 T, ρ t = ∫ u in Ioc 0 t, z u * (1 - (cdf G (t - u) : ℝ)) * lam u)) := by rfl

/-- Pointwise `[0, 1]` range of `zbCanonicalW` on `[0, T]` for any empty-start zero-buffer
Volterra solution. -/
theorem zbCanonicalW_mem_Icc {T c : ℝ} {lam : ℝ → ℝ} (hlam_nn : ∀ u, 0 ≤ lam u)
    {G : Measure ℝ} {g : ℝ → ℝ} (hG : HasDensityOnPos G g) {ρ z : ℝ → ℝ}
    (hsol : IsZbEmptyVolterraSol T c lam G ρ z) :
    ∀ t ∈ Icc 0 T, zbCanonicalW c lam g ρ z t ∈ Icc 0 1 := by
  intro t ht
  rw [zbCanonicalW_def]
  split_ifs with hρ hlam
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have hz_nn : ∀ᵐ u ∂(volume.restrict (Ioc 0 t)), 0 ≤ z u * lam u * g (t - u) := by
      have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      refine (ae_restrict_of_ae_restrict_of_subset hsub hsol.2.2.1).mono fun u hu ↦ ?_
      have hzu : 0 ≤ z u := le_trans (by split_ifs <;> norm_num) hu.1
      exact mul_nonneg (mul_nonneg hzu (hlam_nn u)) (hG.1 _)
    have hint_nn : 0 ≤ ∫ u in Ioc 0 t, z u * lam u * g (t - u) :=
      setIntegral_nonneg_of_ae_restrict hz_nn
    exact ⟨le_min (div_nonneg hint_nn (hlam_nn t)) zero_le_one, min_le_right _ _⟩

/-- Existence of a solution `(ρ, z)` to `IsZbEmptyVolterraSol` for every `T ≥ 0` and `c > 0`. -/
theorem zbEmptyVolterra_exists {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c) {lam : ℝ → ℝ}
    (hlam_meas : Measurable lam) (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_int : IntegrableOn lam (Ioc 0 T) volume) {G : Measure ℝ} [IsProbabilityMeasure G]
    {g : ℝ → ℝ} (hG : HasDensityOnPos G g) :
    ∃ ρ z, IsZbEmptyVolterraSol T c lam G ρ z := by
  obtain ⟨ρ, z, _, hz_m, _, hρ_eq, hρ_bd, hz_env⟩ :=
    zeroBuffer_volterra_exists_of_cap_empty hT hlam_meas hlam_nn hlam_int hG hc
  exact ⟨ρ, z, hρ_bd, hz_m.aestronglyMeasurable, hz_env, hρ_eq⟩

/-- Pointwise well-definedness on `[0, T]`: any two solutions of `IsZbEmptyVolterraSol` induce
the exact same canonical acceptance probability `zbCanonicalW` at every `t ∈ [0, T]`. -/
theorem zbCanonicalW_eq_of_sol {T c : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : IntegrableOn lam (Ioc 0 T) volume) {G : Measure ℝ}
    [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g) {ρ₁ z₁ ρ₂ z₂ : ℝ → ℝ}
    (hsol₁ : IsZbEmptyVolterraSol T c lam G ρ₁ z₁)
    (hsol₂ : IsZbEmptyVolterraSol T c lam G ρ₂ z₂) :
    ∀ t ∈ Icc 0 T, zbCanonicalW c lam g ρ₁ z₁ t = zbCanonicalW c lam g ρ₂ z₂ t := by
  have huniq := zeroBuffer_volterra_unique_of_cap hT hlam_meas hlam_nn hlam_int hG c 0 G
    hsol₁.1 hsol₁.2.1 hsol₁.2.2.1 (fun t ht ↦ by simpa using hsol₁.2.2.2 t ht)
    hsol₂.1 hsol₂.2.1 hsol₂.2.2.1 (fun t ht ↦ by simpa using hsol₂.2.2.2 t ht)
  intro t ht
  have hint_eq : (∫ u in Ioc 0 t, z₁ u * lam u * g (t - u)) =
      ∫ u in Ioc 0 t, z₂ u * lam u * g (t - u) := by
    have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub huniq.2).mono ?_)
    intro u hu; dsimp only at hu ⊢; rw [hu]
  rw [zbCanonicalW_def, zbCanonicalW_def, huniq.1 t ht, hint_eq]

/-- Canonical departure-rate integral `d_can(t) = ∫₀ᵗ (z₁(u) λ(u) + z₂(u) d(u)) g(t - u) du`. -/
def fbCanonicalDep (g lam z₁ z₂ d : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Ioc 0 t, (z₁ u * lam u + z₂ u * d u) * g (t - u)

/-- Definitional equation for `fbCanonicalDep`. -/
theorem fbCanonicalDep_def (g lam z₁ z₂ d : ℝ → ℝ) (t : ℝ) :
    fbCanonicalDep g lam z₁ z₂ d t =
      ∫ u in Ioc 0 t, (z₁ u * lam u + z₂ u * d u) * g (t - u) := by rfl

/-- Canonical finite-buffer acceptance selector `w^3_{c,β}(t)` evaluated using
`fbCanonicalDep`. -/
def fbCanonicalW3 (c β : ℝ) (lam g ρ η d z₁ z₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  fbCanonicalZ3 c β lam ρ η (fbCanonicalDep g lam z₁ z₂ d) t

/-- Definitional equation for `fbCanonicalW3`. -/
theorem fbCanonicalW3_def (c β : ℝ) (lam g ρ η d z₁ z₂ : ℝ → ℝ) (t : ℝ) :
    fbCanonicalW3 c β lam g ρ η d z₁ z₂ t =
      fbCanonicalZ3 c β lam ρ η (fbCanonicalDep g lam z₁ z₂ d) t := by rfl

/-- Pointwise `[0, 1]` range of `fbCanonicalW3` on `[0, T]` for any empty-start finite-buffer
Volterra solution. -/
theorem fbCanonicalW3_mem_Icc {T c β : ℝ} {lam : ℝ → ℝ} (hlam_nn : ∀ u, 0 ≤ lam u)
    {G : Measure ℝ} {g : ℝ → ℝ} (hG : HasDensityOnPos G g) {ρ η D d z₁ z₂ z₃ : ℝ → ℝ}
    (hsol : IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d z₁ z₂ z₃) :
    ∀ t ∈ Icc 0 T, fbCanonicalW3 c β lam g ρ η d z₁ z₂ t ∈ Icc 0 1 := by
  intro t ht
  rw [isFiniteBufferVolterraSol_iff] at hsol
  obtain ⟨_, hd_nn, _, _, _, _, hz_env, _, _, _, _⟩ := hsol
  have hd_can_nn : 0 ≤ fbCanonicalDep g lam z₁ z₂ d t := by
    rw [fbCanonicalDep_def]
    have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hz_env,
      ae_restrict_of_ae_restrict_of_subset hsub hd_nn] with u hzu hdu
    have hz1 : 0 ≤ z₁ u := le_trans (by split_ifs <;> norm_num) hzu.1.1
    have hz2 : 0 ≤ z₂ u := le_trans (by split_ifs <;> norm_num) hzu.2.1.1
    exact mul_nonneg (add_nonneg (mul_nonneg hz1 (hlam_nn u)) (mul_nonneg hz2 hdu)) (hG.1 _)
  exact (fbCanonicalZ3_bounds_of_nonneg c β (hlam_nn t) hd_can_nn).1

/-- Existence of a solution to `IsFiniteBufferVolterraSol` with `r₀ = 0` for every `T ≥ 0`,
`c > 0`, and `β > 0`. -/
theorem fbEmptyVolterra_exists {T c β : ℝ} (hT : 0 ≤ T) (hc : 0 < c) (hβ : 0 < β)
    {lam : ℝ → ℝ} (hlam_meas : Measurable lam) (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_int : IntegrableOn lam (Ioc 0 T) volume) {G : Measure ℝ} [IsProbabilityMeasure G]
    {g : ℝ → ℝ} (hG : HasDensityOnPos G g) :
    ∃ ρ η D d z₁ z₂ z₃, IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d z₁ z₂ z₃ := by
  obtain ⟨ρ, η, D, d, z₁, z₂, z₃, _, _, _, _, _, _, _, _, _, _, _, hsol⟩ :=
    finiteBuffer_volterra_exists_of_cap_empty hT hlam_meas hlam_nn hlam_int hG hc hβ
  exact ⟨ρ, η, D, d, z₁, z₂, z₃, hsol⟩

/-- Pointwise well-definedness on `[0, T]`: any two solutions of `IsFiniteBufferVolterraSol`
with `r₀ = 0` induce the exact same `fbCanonicalW3` at every `t ∈ [0, T]`. -/
theorem fbCanonicalW3_eq_of_sol {T c β : ℝ} (hT : 0 ≤ T) (hβ : 0 < β) {lam : ℝ → ℝ}
    (hlam_nn : ∀ u, 0 ≤ lam u) (hlam_int : IntegrableOn lam (Ioc 0 T) volume) {G : Measure ℝ}
    [IsProbabilityMeasure G] {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    {ρ₁ η₁ D₁ d₁ z₁₁ z₁₂ z₁₃ ρ₂ η₂ D₂ d₂ z₂₁ z₂₂ z₂₃ : ℝ → ℝ}
    (hsol₁ : IsFiniteBufferVolterraSol T c β 0 lam G G ρ₁ η₁ D₁ d₁ z₁₁ z₁₂ z₁₃)
    (hsol₂ : IsFiniteBufferVolterraSol T c β 0 lam G G ρ₂ η₂ D₂ d₂ z₂₁ z₂₂ z₂₃) :
    ∀ t ∈ Icc 0 T,
      fbCanonicalW3 c β lam g ρ₁ η₁ d₁ z₁₁ z₁₂ t =
        fbCanonicalW3 c β lam g ρ₂ η₂ d₂ z₂₁ z₂₂ t := by
  have huniq := finiteBuffer_volterra_unique_of_cap hT hlam_nn hlam_int hG hβ hsol₁ hsol₂
  intro t ht
  have hd_eq : fbCanonicalDep g lam z₁₁ z₁₂ d₁ t = fbCanonicalDep g lam z₂₁ z₂₂ d₂ t := by
    rw [fbCanonicalDep_def, fbCanonicalDep_def]
    have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub huniq.2.2.2).mono ?_)
    intro u hu; dsimp only at hu ⊢; rw [hu]
  have hst := huniq.1 t ht
  rw [fbCanonicalW3_def, fbCanonicalW3_def, fbCanonicalZ3_def, fbCanonicalZ3_def,
    hst.1, hst.2.1, hd_eq]

end CanonicalWellDefinedness

section OptimizationDefinitions

/-- Equivalence between pointwise lower bounds on `[0, T]` and `sInf (f '' Icc 0 T)` bounds for
functions bounded below on `[0, T]`. -/
theorem forall_mem_Icc_iff_le_sInf {T a : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hbdd : BddBelow (f '' Icc 0 T)) :
    (∀ t ∈ Icc 0 T, a ≤ f t) ↔ a ≤ sInf (f '' Icc 0 T) :=
  ⟨fun h ↦ le_csInf ((nonempty_Icc.mpr hT).image f) (by rintro _ ⟨t, ht, rfl⟩; exact h t ht),
   fun h t ht ↦ h.trans (csInf_le hbdd ⟨t, ht, rfl⟩)⟩

/-- Feasible server capacities `c > 0` for the zero-buffer staffing optimization problem
`inf c` subject to `inf_{t ∈ [0, T]} w_c(t) ≥ 1 - α`. -/
def zbStaffingFeasible (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ) (α : ℝ) : Set ℝ :=
  {c : ℝ | 0 < c ∧ ∃ ρ z, IsZbEmptyVolterraSol T c lam G ρ z ∧
    ∀ t ∈ Icc 0 T, 1 - α ≤ zbCanonicalW c lam g ρ z t}

/-- Optimal staffing capacity `c* = inf {c > 0 | inf_{t ∈ [0, T]} w_c(t) ≥ 1 - α}` (`sInf`
repair of minimum attainment). -/
def zbOptimalCapacity (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ) (α : ℝ) : ℝ :=
  sInf (zbStaffingFeasible T lam G g α)

@[simp] theorem zbStaffingFeasible_iff (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ)
    (α c : ℝ) :
    c ∈ zbStaffingFeasible T lam G g α ↔
      0 < c ∧ ∃ ρ z, IsZbEmptyVolterraSol T c lam G ρ z ∧
        ∀ t ∈ Icc 0 T, 1 - α ≤ zbCanonicalW c lam g ρ z t := by rfl

theorem zbStaffingFeasible_def (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ) (α : ℝ) :
    zbStaffingFeasible T lam G g α =
      {c : ℝ | 0 < c ∧ ∃ ρ z, IsZbEmptyVolterraSol T c lam G ρ z ∧
        ∀ t ∈ Icc 0 T, 1 - α ≤ zbCanonicalW c lam g ρ z t} := by rfl

theorem zbOptimalCapacity_def (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ) (α : ℝ) :
    zbOptimalCapacity T lam G g α = sInf (zbStaffingFeasible T lam G g α) := by rfl

theorem zbStaffingFeasible_iff_sInf {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ}
    (hlam_nn : ∀ u, 0 ≤ lam u) {G : Measure ℝ} {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    (α c : ℝ) :
    c ∈ zbStaffingFeasible T lam G g α ↔
      0 < c ∧ ∃ ρ z, IsZbEmptyVolterraSol T c lam G ρ z ∧
        1 - α ≤ sInf (zbCanonicalW c lam g ρ z '' Icc 0 T) := by
  rw [zbStaffingFeasible_iff]
  refine and_congr_right fun _ ↦ exists₂_congr fun ρ z ↦ and_congr_right fun hsol ↦ ?_
  have hbdd : BddBelow (zbCanonicalW c lam g ρ z '' Icc 0 T) :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (zbCanonicalW_mem_Icc hlam_nn hG hsol t ht).1⟩
  exact forall_mem_Icc_iff_le_sInf hT hbdd

theorem zbStaffingFeasible_bddBelow (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ) (α : ℝ) :
    BddBelow (zbStaffingFeasible T lam G g α) :=
  ⟨0, fun _ hc ↦ hc.1.le⟩

theorem zbStaffingFeasible_mono_alpha (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ)
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    zbStaffingFeasible T lam G g α₁ ⊆ zbStaffingFeasible T lam G g α₂ := by
  rintro c ⟨hc, ρ, z, hsol, hw⟩
  exact ⟨hc, ρ, z, hsol, fun t ht ↦ (by linarith : 1 - α₂ ≤ 1 - α₁).trans (hw t ht)⟩

theorem zbOptimalCapacity_antitone (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ)
    {α₁ α₂ : ℝ} (hne : (zbStaffingFeasible T lam G g α₁).Nonempty) (hα : α₁ ≤ α₂) :
    zbOptimalCapacity T lam G g α₂ ≤ zbOptimalCapacity T lam G g α₁ :=
  csInf_le_csInf (zbStaffingFeasible_bddBelow T lam G g α₂) hne
    (zbStaffingFeasible_mono_alpha T lam G g hα)

/-- Feasible buffer capacities `β > 0` for fixed server capacity `c` under the acceptance-rate
constraint `inf_{t ∈ [0, T]} w^3_{c,β}(t) ≥ 1 - α`. -/
def fbFixedCapBufFeasible (T c : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ) (α : ℝ) : Set ℝ :=
  {β : ℝ | 0 < β ∧ ∃ ρ η D d z₁ z₂ z₃,
    IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d z₁ z₂ z₃ ∧
      ∀ t ∈ Icc 0 T, 1 - α ≤ fbCanonicalW3 c β lam g ρ η d z₁ z₂ t}

/-- Feasible weighted capacity costs `v * c + (1 - v) * β` (`c, β > 0`) for the joint
staffing-and-buffer optimization problem. -/
def fbJointFeasible (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ) (v α : ℝ) : Set ℝ :=
  {cost : ℝ | ∃ c β, 0 < c ∧ 0 < β ∧ cost = v * c + (1 - v) * β ∧
    ∃ ρ η D d z₁ z₂ z₃, IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d z₁ z₂ z₃ ∧
      ∀ t ∈ Icc 0 T, 1 - α ≤ fbCanonicalW3 c β lam g ρ η d z₁ z₂ t}

/-- Optimal weighted joint staffing-buffer cost (`sInf` repair of minimum attainment). -/
def fbOptimalCost (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ) (v α : ℝ) : ℝ :=
  sInf (fbJointFeasible T lam G g v α)

@[simp] theorem fbFixedCapBufFeasible_iff (T c : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ)
    (α β : ℝ) :
    β ∈ fbFixedCapBufFeasible T c lam G g α ↔
      0 < β ∧ ∃ ρ η D d z₁ z₂ z₃,
        IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d z₁ z₂ z₃ ∧
          ∀ t ∈ Icc 0 T, 1 - α ≤ fbCanonicalW3 c β lam g ρ η d z₁ z₂ t := by rfl

theorem fbFixedCapBufFeasible_def (T c : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ) (α : ℝ) :
    fbFixedCapBufFeasible T c lam G g α =
      {β : ℝ | 0 < β ∧ ∃ ρ η D d z₁ z₂ z₃,
        IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d z₁ z₂ z₃ ∧
          ∀ t ∈ Icc 0 T, 1 - α ≤ fbCanonicalW3 c β lam g ρ η d z₁ z₂ t} := by rfl

@[simp] theorem fbJointFeasible_iff (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ)
    (v α cost : ℝ) :
    cost ∈ fbJointFeasible T lam G g v α ↔
      ∃ c β, 0 < c ∧ 0 < β ∧ cost = v * c + (1 - v) * β ∧
        ∃ ρ η D d z₁ z₂ z₃, IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d z₁ z₂ z₃ ∧
          ∀ t ∈ Icc 0 T, 1 - α ≤ fbCanonicalW3 c β lam g ρ η d z₁ z₂ t := by rfl

theorem fbJointFeasible_def (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ) (v α : ℝ) :
    fbJointFeasible T lam G g v α =
      {cost : ℝ | ∃ c β, 0 < c ∧ 0 < β ∧ cost = v * c + (1 - v) * β ∧
        ∃ ρ η D d z₁ z₂ z₃, IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d z₁ z₂ z₃ ∧
          ∀ t ∈ Icc 0 T, 1 - α ≤ fbCanonicalW3 c β lam g ρ η d z₁ z₂ t} := by rfl

theorem fbOptimalCost_def (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ) (v α : ℝ) :
    fbOptimalCost T lam G g v α = sInf (fbJointFeasible T lam G g v α) := by rfl

theorem fbFixedCapBufFeasible_iff_sInf {T : ℝ} (hT : 0 ≤ T) (c : ℝ) {lam : ℝ → ℝ}
    (hlam_nn : ∀ u, 0 ≤ lam u) {G : Measure ℝ} {g : ℝ → ℝ} (hG : HasDensityOnPos G g)
    (α β : ℝ) :
    β ∈ fbFixedCapBufFeasible T c lam G g α ↔
      0 < β ∧ ∃ ρ η D d z₁ z₂ z₃,
        IsFiniteBufferVolterraSol T c β 0 lam G G ρ η D d z₁ z₂ z₃ ∧
          1 - α ≤ sInf (fbCanonicalW3 c β lam g ρ η d z₁ z₂ '' Icc 0 T) := by
  rw [fbFixedCapBufFeasible_iff]
  refine and_congr_right fun _ ↦ exists_congr fun ρ ↦ exists_congr fun η ↦ exists_congr fun D ↦
    exists_congr fun d ↦ exists_congr fun z₁ ↦ exists_congr fun z₂ ↦ exists_congr fun z₃ ↦
      and_congr_right fun hsol ↦ ?_
  have hbdd : BddBelow (fbCanonicalW3 c β lam g ρ η d z₁ z₂ '' Icc 0 T) :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (fbCanonicalW3_mem_Icc hlam_nn hG hsol t ht).1⟩
  exact forall_mem_Icc_iff_le_sInf hT hbdd

theorem fbJointFeasible_mono_alpha (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ)
    (v : ℝ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    fbJointFeasible T lam G g v α₁ ⊆ fbJointFeasible T lam G g v α₂ := by
  rintro cost ⟨c, β, hc, hβ, rfl, ρ, η, D, d, z₁, z₂, z₃, hsol, hw⟩
  exact ⟨c, β, hc, hβ, rfl, ρ, η, D, d, z₁, z₂, z₃, hsol,
    fun t ht ↦ (by linarith : 1 - α₂ ≤ 1 - α₁).trans (hw t ht)⟩

theorem fbJointFeasible_bddBelow (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ)
    {v : ℝ} (hv : v ∈ Icc 0 1) (α : ℝ) :
    BddBelow (fbJointFeasible T lam G g v α) := by
  refine ⟨0, ?_⟩
  rintro cost ⟨c, β, hc, hβ, rfl, _⟩
  exact add_nonneg (mul_nonneg hv.1 hc.le) (mul_nonneg (sub_nonneg.mpr hv.2) hβ.le)

theorem fbOptimalCost_antitone (T : ℝ) (lam : ℝ → ℝ) (G : Measure ℝ) (g : ℝ → ℝ)
    {v : ℝ} (hv : v ∈ Icc 0 1) {α₁ α₂ : ℝ} (hne : (fbJointFeasible T lam G g v α₁).Nonempty)
    (hα : α₁ ≤ α₂) :
    fbOptimalCost T lam G g v α₂ ≤ fbOptimalCost T lam G g v α₁ :=
  csInf_le_csInf (fbJointFeasible_bddBelow T lam G g hv α₂) hne
    (fbJointFeasible_mono_alpha T lam G g v hα)

end OptimizationDefinitions

section ErrataCounterexamples

private lemma exp_one_thirds :
    (1 : ℝ) / 3 < Real.exp (-1) ∧ Real.exp (-1) < 1 / 2 ∧
      2 * (1 - Real.exp (-1)) < 4 / 3 ∧ 1 < 2 * (1 - Real.exp (-1)) := by
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp_inv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have h1 : (1 : ℝ) / 3 < Real.exp (-1) := by
    rw [hexp_inv, one_div]; exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr he1
  have h2 : Real.exp (-1) < 1 / 2 := by
    rw [hexp_inv, one_div]; exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr he2
  exact ⟨h1, h2, by linarith, by linarith⟩

private lemma u_mul_log_gt_neg_exp_neg_one {u : ℝ} (hu : 0 < u) (hne : u ≠ Real.exp (-1)) :
    -(Real.exp (-1)) < u * Real.log u := by
  let s : ℝ := (u * Real.exp 1)⁻¹
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_ne : s ≠ 1 := by
    intro h
    have h1 : u * Real.exp 1 = 1 := by simpa [s] using inv_eq_one.mp h
    have h2 : u = (Real.exp 1)⁻¹ := eq_inv_of_mul_eq_one_left h1
    exact hne (by rwa [← Real.exp_neg 1] at h2)
  have hlog_ne : Real.log s ≠ 0 := by
    intro h0; exact hs_ne ((Real.log_eq_zero.mp h0).resolve_left hs_pos.ne' |>.resolve_right
      (by linarith))
  have hlt := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hs_pos] at hlt
  have hlog_s : Real.log s = -(Real.log u + 1) := by
    dsimp only [s]
    rw [Real.log_inv, Real.log_mul hu.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hneg : -(u * Real.log u) < Real.exp (-1) := by
    have hinv : -Real.log u < (u * Real.exp 1)⁻¹ := by linarith
    have hexp_neg : Real.exp (-1) = u * (u * Real.exp 1)⁻¹ := by
      rw [Real.exp_neg 1, mul_inv]; field_simp
    rw [hexp_neg]
    calc -(u * Real.log u) = u * (-Real.log u) := by ring
      _ < u * (u * Real.exp 1)⁻¹ := mul_lt_mul_of_pos_left hinv hu
  linarith

private lemma zbCanonicalW_eq_zbExampleW {c : ℝ} (hc : 0 < c) :
    (∀ t ∈ Icc 0 1, zbCanonicalW c (fun _ ↦ 2) (exponentialPDFReal 1)
      (zbExampleRho c) (zbExampleW c) t = zbExampleW c t) ∧
      IsZbEmptyVolterraSol 1 c (fun _ ↦ 2) (expMeasure 1) (zbExampleRho c) (zbExampleW c) := by
  have hsol := zbExample_solves_volterra hc
  refine ⟨fun t ht ↦ ?_, ⟨hsol.1, hsol.2.1.aestronglyMeasurable,
    ae_restrict_of_forall_mem measurableSet_Icc (fun u hu ↦
      ⟨(hsol.2.2.1 u hu).1, (hsol.2.2.1 u hu).2.2⟩), hsol.2.2.2.1⟩⟩
  rw [zbCanonicalW_def, zbExampleW_def]
  by_cases hρ : zbExampleRho c t < c
  · simp [hρ]
  · simp only [hρ, ↓reduceIte, OfNat.ofNat_ne_zero]
    rw [show (∫ u in Ioc 0 t, zbExampleW c u * 2 * exponentialPDFReal 1 (t - u)) =
      zbExampleRho c t from hsol.2.2.2.2 t ht]

private lemma essInf_eq_const_of_ae_on_Icc {T a : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hae : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), f t = a) :
    essInf f (volume.restrict (Icc 0 T)) = a := by
  have : NeZero (volume.restrict (Icc 0 T)) := ⟨by
    intro h0
    have hm := congrArg (fun m : Measure ℝ ↦ m (Icc 0 T)) h0
    rw [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply, Real.volume_Icc,
      ENNReal.ofReal_eq_zero] at hm
    linarith⟩
  rw [essInf_congr_ae hae, essInf_const']

private lemma essInf_lt_of_eq_on_Ioo {T a b d x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    {f : ℝ → ℝ} (hbd : ∀ t ∈ Icc 0 T, 0 ≤ f t) (heq : ∀ t ∈ Ioo a b, f t = d) (hdx : d < x) :
    essInf f (volume.restrict (Icc 0 T)) < x := by
  have hsub : Ioo a b ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb)
  have hbnd : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (Icc 0 T))) f :=
    ⟨0, ae_restrict_of_forall_mem measurableSet_Icc hbd⟩
  have hae := ae_restrict_of_ae_restrict_of_subset hsub (ae_essInf_le hbnd)
  have hne : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.mpr (by
    intro h0
    have hm := congrArg (fun m : Measure ℝ ↦ m (Ioo a b)) h0
    rw [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply, Real.volume_Ioo,
      ENNReal.ofReal_eq_zero] at hm
    linarith)
  obtain ⟨t, ht_le, ht_mem⟩ := (hae.and (ae_restrict_mem measurableSet_Ioo)).exists
  rw [heq t ht_mem] at ht_le
  exact ht_le.trans_lt hdx

private lemma zb_two_one_sub_exp_lt {c t : ℝ} (hc2 : c < 2) :
    2 * (1 - Real.exp (-t)) < c ↔ t < -Real.log (1 - c / 2) := by
  have hpos : 0 < 1 - c / 2 := by linarith
  rw [show 2 * (1 - Real.exp (-t)) < c ↔ 1 - c / 2 < Real.exp (-t) by
    constructor <;> intro h <;> linarith]
  conv_lhs => rw [← Real.exp_log hpos]
  rw [Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

private lemma fbScaled_canonicalW3_eq {c β : ℝ} (hc : 0 < c) (hc_lt : c < 2 * (1 - Real.exp (-1)))
    (hβ : 0 < β) :
    ∀ t ∈ Icc 0 1,
      fbCanonicalW3 c β (fun _ ↦ 2) (exponentialPDFReal 1)
        (zbExampleRho c) (fbScaledEta c β) (zbExampleRho c) (fbScaledZ1 c) (fbScaledZ2 c) t =
        fbScaledZ3 c β t := by
  have hsol := fbScaled_solves_volterra hc hc_lt hβ
  have hzb := zbExample_solves_volterra hc
  have hc43 : c < 4 / 3 := hc_lt.trans exp_one_thirds.2.2.1
  have hc2 : c < 2 := by linarith
  let t_c : ℝ := -Real.log (1 - c / 2)
  have hq_ae : ∀ᵐ u ∂volume,
      fbScaledZ1 c u * 2 + fbScaledZ2 c u * zbExampleRho c u = zbExampleW c u * 2 := by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ t_c := ae_iff.mpr (by simp)
    filter_upwards [hne] with u hu
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hρ : zbExampleRho c u < c := by
        rw [zbExampleRho_def, min_lt_iff]; exact Or.inl ((zb_two_one_sub_exp_lt hc2).mpr hlt)
      simp [fbScaledZ1_def, fbScaledZ2_def, zbExampleW_def, hlt, hlt.not_gt, hρ, t_c]
    · have hρ : zbExampleRho c u = c := by
        rw [zbExampleRho_def, min_eq_right (not_lt.mp ((zb_two_one_sub_exp_lt (t := u) hc2).not.mpr
          (not_lt.mpr hgt.le)))]
      have hcdiv : min (c / 2) 1 = c / 2 := min_eq_left (by linarith)
      simp [fbScaledZ1_def, fbScaledZ2_def, zbExampleW_def, hgt, hgt.not_gt, hρ, hcdiv, t_c]
  intro t ht
  have hd_eq : fbCanonicalDep (exponentialPDFReal 1) (fun _ ↦ 2) (fbScaledZ1 c) (fbScaledZ2 c)
      (zbExampleRho c) t = zbExampleRho c t := by
    rw [fbCanonicalDep_def]
    calc (∫ u in Ioc 0 t, (fbScaledZ1 c u * 2 + fbScaledZ2 c u * zbExampleRho c u) *
          exponentialPDFReal 1 (t - u))
        = ∫ u in Ioc 0 t, zbExampleW c u * 2 * exponentialPDFReal 1 (t - u) :=
          integral_congr_ae ((ae_restrict_of_ae hq_ae).mono fun u hu ↦ by
            dsimp only at hu ⊢; rw [hu])
      _ = zbExampleRho c t := hzb.2.2.2.2 t ht
  rw [fbCanonicalW3_def, fbCanonicalZ3_def, hd_eq]
  simpa [fbCanonicalZ3_def] using hsol.2 t ht

private lemma fbScaled_ge_canonicalW3_eq {c β : ℝ} (hc_ge : 2 * (1 - Real.exp (-1)) ≤ c)
    (hβ : 0 < β) :
    ∀ t ∈ Icc 0 1,
      fbCanonicalW3 c β (fun _ ↦ 2) (exponentialPDFReal 1)
        (zbExampleRho c) (fun _ ↦ 0) (zbExampleRho c) (fun _ ↦ 1) (fun _ ↦ 0) t = 1 := by
  have hc : 0 < c := lt_of_lt_of_le (by linarith [exp_one_thirds.2.2.2]) hc_ge
  have hzb := zbExample_solves_volterra hc
  have hsol := fbScaled_solves_volterra_ge hc_ge hβ
  have hw_ae : ∀ᵐ u ∂volume, u ∈ Icc 0 1 → zbExampleW c u = 1 := by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hne] with u hu huI
    have hlt1 : u < 1 := lt_of_le_of_ne huI.2 hu
    have hexp : Real.exp (-1) < Real.exp (-u) := Real.exp_lt_exp.mpr (by linarith)
    have hρlt : zbExampleRho c u < c := by
      rw [zbExampleRho_def, min_lt_iff]; exact Or.inl (by linarith)
    simp [zbExampleW_def, hρlt]
  intro t ht
  have hd_eq : fbCanonicalDep (exponentialPDFReal 1) (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 0)
      (zbExampleRho c) t = zbExampleRho c t := by
    rw [fbCanonicalDep_def]
    calc (∫ u in Ioc 0 t, ((1 : ℝ) * 2 + (0 : ℝ) * zbExampleRho c u) *
          exponentialPDFReal 1 (t - u))
        = ∫ u in Ioc 0 t, zbExampleW c u * 2 * exponentialPDFReal 1 (t - u) := by
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          filter_upwards [hw_ae] with u hu huI
          rw [hu ⟨huI.1.le, huI.2.trans ht.2⟩]; ring
      _ = zbExampleRho c t := hzb.2.2.2.2 t ht
  rw [fbCanonicalW3_def, fbCanonicalZ3_def, hd_eq]
  simpa [fbCanonicalZ3_def] using hsol.2 t ht

/-- Zero-buffer staffing errata counterexample and sharp `sInf` repair: for `T = 1`, `λ ≡ 2`,
`G = expMeasure 1`, and blocking bound `α = 1 / 5` (`1 - α = 4 / 5`), with
`c₀ = 2 * (1 - exp (-1))`:
1. The feasible set is the open interval `(c₀, ∞)` (`Ioi c₀`), which has no minimum.
2. Its sharp `sInf` is `zbOptimalCapacity = c₀`.
3. No `c > 0` attains either `sInf = 4 / 5` or `essInf = 4 / 5` (contradicting unique attainment
   and bisection termination at `inf = 1 - α`). -/
theorem zbExample_opt_no_min_no_root :
    let c₀ : ℝ := 2 * (1 - Real.exp (-1))
    zbStaffingFeasible 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1) (1 / 5) = Ioi c₀ ∧
      (¬ ∃ c, IsLeast
        (zbStaffingFeasible 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1) (1 / 5)) c) ∧
      zbOptimalCapacity 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1) (1 / 5) = c₀ ∧
      (∀ c > 0, ∀ ρ z, IsZbEmptyVolterraSol 1 c (fun _ ↦ 2) (expMeasure 1) ρ z →
        sInf (zbCanonicalW c (fun _ ↦ 2) (exponentialPDFReal 1) ρ z '' Icc 0 1) ≠ 4 / 5 ∧
        essInf (zbCanonicalW c (fun _ ↦ 2) (exponentialPDFReal 1) ρ z)
          (volume.restrict (Icc 0 1)) ≠ 4 / 5) ∧
      (sInf (zbCanonicalW c₀ (fun _ ↦ 2) (exponentialPDFReal 1)
          (zbExampleRho c₀) (zbExampleW c₀) '' Icc 0 1) = 1 - Real.exp (-1) ∧
        essInf (zbCanonicalW c₀ (fun _ ↦ 2) (exponentialPDFReal 1)
          (zbExampleRho c₀) (zbExampleW c₀)) (volume.restrict (Icc 0 1)) = 1) := by
  intro c₀
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hG := hasDensityOnPos_expMeasure zero_lt_one
  have hlam_int : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Ioc 0 1) volume :=
    integrableOn_const (by simp)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; linarith [exp_one_thirds.2.2.2]
  have hc₀_lt : c₀ / 2 < 4 / 5 := by dsimp only [c₀]; linarith [exp_one_thirds.1]
  have h_gt_one (c : ℝ) (hc : c₀ < c) :
      ∀ t ∈ Icc 0 1, zbExampleW c t = 1 := fun t ht ↦ by
    have hρlt : zbExampleRho c t < c := by
      have hexp : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
      rw [zbExampleRho_def, min_lt_iff]; exact Or.inl (by dsimp only [c₀] at hc; linarith)
    simp [zbExampleW_def, hρlt]
  have hc₀_at1 : zbExampleW c₀ 1 = 1 - Real.exp (-1) := by
    have hρ1 : zbExampleRho c₀ 1 = c₀ := by rw [zbExampleRho_def, min_eq_right le_rfl]
    have hdiv : min (c₀ / 2) 1 = c₀ / 2 :=
      min_eq_left (by dsimp only [c₀]; linarith [Real.exp_pos (-1)])
    simp [zbExampleW_def, hρ1, hdiv]; dsimp only [c₀]; ring
  have h_le_at1 (c : ℝ) (hc : 0 < c) (hle : c ≤ c₀) : zbExampleW c 1 < 4 / 5 := by
    have h2 : c ≤ 2 * (1 - Real.exp (-1)) := hle
    have hρ1 : zbExampleRho c 1 = c := by rw [zbExampleRho_def, min_eq_right h2]
    have hdiv : min (c / 2) 1 = c / 2 := min_eq_left (by linarith)
    simp [zbExampleW_def, hρ1, hdiv]; linarith
  have hfeas : zbStaffingFeasible 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1) (1 / 5) =
      Ioi c₀ := by
    ext c
    rw [zbStaffingFeasible_iff]
    constructor
    · rintro ⟨hc, ρ, z, hsol, hw⟩
      by_contra hnot
      have hle : c ≤ c₀ := not_lt.mp hnot
      have hex := zbCanonicalW_eq_zbExampleW hc
      have heq1 := zbCanonicalW_eq_of_sol zero_le_one measurable_const (fun _ ↦ by norm_num)
        hlam_int hG hsol hex.2 1 ⟨zero_le_one, le_rfl⟩
      have hw1 := hw 1 ⟨zero_le_one, le_rfl⟩
      rw [heq1, hex.1 1 ⟨zero_le_one, le_rfl⟩] at hw1
      linarith [h_le_at1 c hc hle]
    · intro hc_gt
      have hc : 0 < c := hc₀_pos.trans hc_gt
      have hex := zbCanonicalW_eq_zbExampleW hc
      refine ⟨hc, zbExampleRho c, zbExampleW c, hex.2, fun t ht ↦ ?_⟩
      rw [hex.1 t ht, h_gt_one c hc_gt t ht]
      norm_num
  have hno_min : ¬ ∃ c, IsLeast
      (zbStaffingFeasible 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1) (1 / 5)) c := by
    rw [hfeas]
    rintro ⟨c, hc_mem, hc_le⟩
    have hc_mid : (c₀ + c) / 2 ∈ Ioi c₀ := by
      change c₀ < (c₀ + c) / 2
      have : c₀ < c := hc_mem; linarith
    have hle := hc_le hc_mid
    have : c₀ < c := hc_mem; linarith
  have hopt : zbOptimalCapacity 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1) (1 / 5) =
      c₀ := by
    rw [zbOptimalCapacity_def, hfeas, csInf_Ioi]
  have hno_root (c : ℝ) (hc : 0 < c) (ρ z : ℝ → ℝ)
      (hsol : IsZbEmptyVolterraSol 1 c (fun _ ↦ 2) (expMeasure 1) ρ z) :
      sInf (zbCanonicalW c (fun _ ↦ 2) (exponentialPDFReal 1) ρ z '' Icc 0 1) ≠ 4 / 5 ∧
      essInf (zbCanonicalW c (fun _ ↦ 2) (exponentialPDFReal 1) ρ z)
        (volume.restrict (Icc 0 1)) ≠ 4 / 5 := by
    have hex := zbCanonicalW_eq_zbExampleW hc
    have heq_on : ∀ t ∈ Icc 0 1,
        zbCanonicalW c (fun _ ↦ 2) (exponentialPDFReal 1) ρ z t = zbExampleW c t :=
      fun t ht ↦ (zbCanonicalW_eq_of_sol zero_le_one measurable_const (fun _ ↦ by norm_num)
        hlam_int hG hsol hex.2 t ht).trans (hex.1 t ht)
    have himg : zbCanonicalW c (fun _ ↦ 2) (exponentialPDFReal 1) ρ z '' Icc 0 1 =
        zbExampleW c '' Icc 0 1 := by
      ext y; simp only [mem_image]
      exact exists_congr fun t ↦ and_congr_right fun ht ↦ by rw [heq_on t ht]
    have hae_eq : zbCanonicalW c (fun _ ↦ 2) (exponentialPDFReal 1) ρ z =ᵐ[
        volume.restrict (Icc 0 1)] zbExampleW c :=
      ae_restrict_of_forall_mem measurableSet_Icc heq_on
    rw [himg, essInf_congr_ae hae_eq]
    have hbd_ex : ∀ t ∈ Icc 0 1, 0 ≤ zbExampleW c t := fun t ht ↦ by
      rw [← hex.1 t ht]; exact (zbCanonicalW_mem_Icc (fun _ ↦ by norm_num) hG hex.2 t ht).1
    have hbdd_ex : BddBelow (zbExampleW c '' Icc 0 1) :=
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hbd_ex t ht⟩
    rcases lt_trichotomy c c₀ with hlt | rfl | hgt
    · have hc2 : c < 2 := by dsimp only [c₀] at hlt; linarith [exp_one_thirds.2.2.1]
      let t_c := -Real.log (1 - c / 2)
      have ht_c_pos : 0 < t_c := by
        dsimp only [t_c]; rw [neg_pos]; exact Real.log_neg (by linarith) (by linarith)
      have ht_c_lt : t_c < 1 := by
        have hexp : Real.exp (-1) < 1 - c / 2 := by dsimp only [c₀] at hlt; linarith
        have hlog : -1 < Real.log (1 - c / 2) := by
          rw [← Real.log_exp (-1)]
          exact Real.log_lt_log (Real.exp_pos (-1)) hexp
        dsimp only [t_c]; linarith
      have h_on_Ioo : ∀ t ∈ Ioo t_c 1, zbExampleW c t = c / 2 := fun t ht ↦ by
        have h2 : c ≤ 2 * (1 - Real.exp (-t)) :=
          not_lt.mp ((zb_two_one_sub_exp_lt (t := t) hc2).not.mpr (not_lt.mpr ht.1.le))
        have hρ : zbExampleRho c t = c := by rw [zbExampleRho_def, min_eq_right h2]
        have hdiv : min (c / 2) 1 = c / 2 := min_eq_left (by linarith)
        simp [zbExampleW_def, hρ, hdiv]
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · have hle : sInf (zbExampleW c '' Icc 0 1) ≤ zbExampleW c 1 :=
          csInf_le hbdd_ex ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        linarith [h_le_at1 c hc hlt.le]
      · have hlt_ei := essInf_lt_of_eq_on_Ioo ht_c_pos.le ht_c_lt le_rfl hbd_ex h_on_Ioo
          (by linarith : c / 2 < 4 / 5)
        linarith
    · have hae_1 : zbExampleW c₀ =ᵐ[volume.restrict (Icc 0 1)] fun _ ↦ (1 : ℝ) := by
        have hne1 : ∀ᵐ (t : ℝ) ∂(volume.restrict (Icc 0 1)), t ≠ 1 :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne1] with t ht ht1
        have hlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
        have hexp : Real.exp (-1) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
        have hρlt : zbExampleRho c₀ t < c₀ := by
          rw [zbExampleRho_def, min_lt_iff]; exact Or.inl (by dsimp only [c₀]; linarith)
        simp [zbExampleW_def, hρlt]
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · have hle : sInf (zbExampleW c₀ '' Icc 0 1) ≤ zbExampleW c₀ 1 :=
          csInf_le hbdd_ex ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        linarith [h_le_at1 c₀ hc₀_pos le_rfl]
      · rw [essInf_eq_const_of_ae_on_Icc zero_lt_one hae_1] at hs; norm_num at hs
    · have heq1 : zbExampleW c '' Icc 0 1 = {1} := by
        ext y; simp only [mem_image, mem_singleton_iff]
        exact ⟨by rintro ⟨t, ht, rfl⟩; exact h_gt_one c hgt t ht, fun hy ↦
          ⟨0, ⟨le_rfl, zero_le_one⟩, (h_gt_one c hgt 0 ⟨le_rfl, zero_le_one⟩).trans hy.symm⟩⟩
      have hae_1 : zbExampleW c =ᵐ[volume.restrict (Icc 0 1)] fun _ ↦ (1 : ℝ) :=
        ae_restrict_of_forall_mem measurableSet_Icc (h_gt_one c hgt)
      rw [heq1, csInf_singleton, essInf_eq_const_of_ae_on_Icc zero_lt_one hae_1]
      exact ⟨by norm_num, by norm_num⟩
  have hc₀_details :
      sInf (zbCanonicalW c₀ (fun _ ↦ 2) (exponentialPDFReal 1)
        (zbExampleRho c₀) (zbExampleW c₀) '' Icc 0 1) = 1 - Real.exp (-1) ∧
      essInf (zbCanonicalW c₀ (fun _ ↦ 2) (exponentialPDFReal 1)
        (zbExampleRho c₀) (zbExampleW c₀)) (volume.restrict (Icc 0 1)) = 1 := by
    have hex := zbCanonicalW_eq_zbExampleW hc₀_pos
    have himg : zbCanonicalW c₀ (fun _ ↦ 2) (exponentialPDFReal 1)
        (zbExampleRho c₀) (zbExampleW c₀) '' Icc 0 1 = zbExampleW c₀ '' Icc 0 1 := by
      ext y; simp only [mem_image]
      exact exists_congr fun t ↦ and_congr_right fun ht ↦ by rw [hex.1 t ht]
    have hae_eq : zbCanonicalW c₀ (fun _ ↦ 2) (exponentialPDFReal 1)
        (zbExampleRho c₀) (zbExampleW c₀) =ᵐ[volume.restrict (Icc 0 1)] zbExampleW c₀ :=
      ae_restrict_of_forall_mem measurableSet_Icc hex.1
    have hae_1 : zbExampleW c₀ =ᵐ[volume.restrict (Icc 0 1)] fun _ ↦ (1 : ℝ) := by
      have hne1 : ∀ᵐ (t : ℝ) ∂(volume.restrict (Icc 0 1)), t ≠ 1 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne1] with t ht ht1
      have hlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hexp : Real.exp (-1) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
      have hρlt : zbExampleRho c₀ t < c₀ := by
        rw [zbExampleRho_def, min_lt_iff]; exact Or.inl (by dsimp only [c₀]; linarith)
      simp [zbExampleW_def, hρlt]
    have hleast : IsLeast (zbExampleW c₀ '' Icc 0 1) (1 - Real.exp (-1)) := by
      refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, hc₀_at1⟩, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [zbExampleW_def]
      split_ifs
      · linarith [Real.exp_pos (-1)]
      · have hρle : zbExampleRho c₀ t ≤ c₀ := by rw [zbExampleRho_def]; exact min_le_right _ _
        have hρge : c₀ ≤ zbExampleRho c₀ t := by linarith
        have hρeq : zbExampleRho c₀ t = c₀ := le_antisymm hρle hρge
        rw [hρeq, min_eq_left (by dsimp only [c₀]; linarith [Real.exp_pos (-1)])]
        dsimp only [c₀]; linarith
    refine ⟨?_, ?_⟩
    · rw [himg]; exact hleast.csInf_eq
    · rw [essInf_congr_ae hae_eq, essInf_eq_const_of_ae_on_Icc zero_lt_one hae_1]
  exact ⟨hfeas, hno_min, hopt, hno_root, hc₀_details⟩

/-- Finite-buffer optimization errata counterexamples and sharp `sInf` repairs: for `T = 1`,
`λ ≡ 2`, `G = expMeasure 1`, and `α = 1 / 5` (`1 - α = 4 / 5`):
1. At fixed `c = 1`, the feasible buffer set is `Ioi (1 - Real.log 2)`, which has no minimum and
   sharp infimum `1 - Real.log 2`.
2. At fixed `c = 1`, no `β > 0` attains either `sInf w^3_{1, β} = 4 / 5` or `essInf = 4 / 5`.
3. For joint `(c, β)` optimization with weight `v = 1 / 2`, the feasible cost set is
   `Ioi (1 - exp (-1))`, which has no attained minimum and sharp `fbOptimalCost = 1 - exp (-1)`.
-/
theorem fbExample_opt_no_min_no_root :
    fbFixedCapBufFeasible 1 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1) (1 / 5) =
        Ioi (1 - Real.log 2) ∧
      (¬ ∃ β, IsLeast (fbFixedCapBufFeasible 1 1 (fun _ ↦ 2) (expMeasure 1)
        (exponentialPDFReal 1) (1 / 5)) β) ∧
      sInf (fbFixedCapBufFeasible 1 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1) (1 / 5)) =
        1 - Real.log 2 ∧
      (∀ β > 0, ∀ ρ η D d z₁ z₂ z₃,
        IsFiniteBufferVolterraSol 1 1 β 0 (fun _ ↦ 2) (expMeasure 1) (expMeasure 1)
          ρ η D d z₁ z₂ z₃ →
        sInf (fbCanonicalW3 1 β (fun _ ↦ 2) (exponentialPDFReal 1) ρ η d z₁ z₂ '' Icc 0 1) ≠
          4 / 5 ∧
        essInf (fbCanonicalW3 1 β (fun _ ↦ 2) (exponentialPDFReal 1) ρ η d z₁ z₂)
          (volume.restrict (Icc 0 1)) ≠ 4 / 5) ∧
      fbJointFeasible 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1) (1 / 2) (1 / 5) =
        Ioi (1 - Real.exp (-1)) ∧
      (¬ ∃ cost, IsLeast (fbJointFeasible 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1)
        (1 / 2) (1 / 5)) cost) ∧
      fbOptimalCost 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1) (1 / 2) (1 / 5) =
        1 - Real.exp (-1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hG := hasDensityOnPos_expMeasure zero_lt_one
  have hlam_int : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Ioc 0 1) volume :=
    integrableOn_const (by simp)
  let c₀ : ℝ := 2 * (1 - Real.exp (-1))
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; linarith [exp_one_thirds.2.2.2]
  have h1_lt_c₀ : 1 < c₀ := exp_one_thirds.2.2.2
  have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hht1 : -Real.log (1 - (1 : ℝ) / 2) = Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hc1_w3 {β : ℝ} (hβ : 0 < β) :
      ∀ t ∈ Icc 0 1,
        fbCanonicalW3 1 β (fun _ ↦ 2) (exponentialPDFReal 1)
          fbExampleRho (fbExampleEta β) fbExampleRho fbExampleZ1 fbExampleZ2 t =
          fbExampleZ3 β t := by
    have heq := fbScaled_canonicalW3_eq zero_lt_one h1_lt_c₀ hβ
    intro t ht
    have hr : fbExampleRho = zbExampleRho 1 := funext fbExampleRho_def
    have heta : fbExampleEta β = fbScaledEta 1 β := by
      ext u; simp only [fbExampleEta_def, fbScaledEta_def, hht1]; ring_nf
    have hz1 : fbExampleZ1 = fbScaledZ1 1 := by
      ext u; simp only [fbExampleZ1_def, fbScaledZ1_def, hht1]
    have hz2 : fbExampleZ2 = fbScaledZ2 1 := by
      ext u; simp only [fbExampleZ2_def, fbScaledZ2_def, hht1]
    have hz3 : fbExampleZ3 β = fbScaledZ3 1 β := by
      ext u; simp only [fbExampleZ3_def, fbScaledZ3_def, hht1]; norm_num
    rw [hr, heta, hz1, hz2, hz3]
    exact heq t ht
  have hc1_feas : fbFixedCapBufFeasible 1 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1)
      (1 / 5) = Ioi (1 - Real.log 2) := by
    ext β
    rw [fbFixedCapBufFeasible_iff]
    constructor
    · rintro ⟨hβ, ρ, η, D, d, z₁, z₂, z₃, hsol, hw⟩
      have hsol_ex := (fbExample_solves_volterra hβ).1
      have heq1 := fbCanonicalW3_eq_of_sol zero_le_one hβ (fun _ ↦ by norm_num) hlam_int hG
        hsol hsol_ex 1 ⟨zero_le_one, le_rfl⟩
      have hw1 := hw 1 ⟨zero_le_one, le_rfl⟩
      rw [heq1, hc1_w3 hβ 1 ⟨zero_le_one, le_rfl⟩, fbExampleZ3_def] at hw1
      by_contra hnot
      have hle : Real.log 2 + β ≤ 1 := by linarith [not_lt.mp hnot]
      simp [hle] at hw1; linarith
    · intro hβ_gt
      have hβ : 0 < β := lt_trans (sub_pos.mpr hlog2_lt) hβ_gt
      refine ⟨hβ, fbExampleRho, fbExampleEta β, fbExampleD, fbExampleRho, fbExampleZ1,
        fbExampleZ2, fbExampleZ3 β, (fbExample_solves_volterra hβ).1, fun t ht ↦ ?_⟩
      rw [hc1_w3 hβ t ht, fbExampleZ3_def]
      have hlt : ¬ Real.log 2 + β ≤ t := by have : 1 - Real.log 2 < β := hβ_gt; linarith [ht.2]
      simp [hlt]
  have hc1_no_min : ¬ ∃ β, IsLeast (fbFixedCapBufFeasible 1 1 (fun _ ↦ 2) (expMeasure 1)
      (exponentialPDFReal 1) (1 / 5)) β := by
    rw [hc1_feas]
    rintro ⟨β, hβ_mem, hβ_le⟩
    have hβ_lt : 1 - Real.log 2 < β := hβ_mem
    have hmid : ((1 - Real.log 2) + β) / 2 ∈ Ioi (1 - Real.log 2) := by
      change 1 - Real.log 2 < _; linarith
    linarith [hβ_le hmid]
  have hc1_sInf : sInf (fbFixedCapBufFeasible 1 1 (fun _ ↦ 2) (expMeasure 1)
      (exponentialPDFReal 1) (1 / 5)) = 1 - Real.log 2 := by
    rw [hc1_feas, csInf_Ioi]
  have hc1_no_root (β : ℝ) (hβ : 0 < β) (ρ η D d z₁ z₂ z₃ : ℝ → ℝ)
      (hsol : IsFiniteBufferVolterraSol 1 1 β 0 (fun _ ↦ 2) (expMeasure 1) (expMeasure 1)
        ρ η D d z₁ z₂ z₃) :
      sInf (fbCanonicalW3 1 β (fun _ ↦ 2) (exponentialPDFReal 1) ρ η d z₁ z₂ '' Icc 0 1) ≠
        4 / 5 ∧
      essInf (fbCanonicalW3 1 β (fun _ ↦ 2) (exponentialPDFReal 1) ρ η d z₁ z₂)
        (volume.restrict (Icc 0 1)) ≠ 4 / 5 := by
    have hsol_ex := (fbExample_solves_volterra hβ).1
    have heq_on : ∀ t ∈ Icc 0 1,
        fbCanonicalW3 1 β (fun _ ↦ 2) (exponentialPDFReal 1) ρ η d z₁ z₂ t = fbExampleZ3 β t :=
      fun t ht ↦ (fbCanonicalW3_eq_of_sol zero_le_one hβ (fun _ ↦ by norm_num) hlam_int hG
        hsol hsol_ex t ht).trans (hc1_w3 hβ t ht)
    have himg : fbCanonicalW3 1 β (fun _ ↦ 2) (exponentialPDFReal 1) ρ η d z₁ z₂ '' Icc 0 1 =
        fbExampleZ3 β '' Icc 0 1 := by
      ext y; simp only [mem_image]
      exact exists_congr fun t ↦ and_congr_right fun ht ↦ by rw [heq_on t ht]
    have hae_eq : fbCanonicalW3 1 β (fun _ ↦ 2) (exponentialPDFReal 1) ρ η d z₁ z₂ =ᵐ[
        volume.restrict (Icc 0 1)] fbExampleZ3 β :=
      ae_restrict_of_forall_mem measurableSet_Icc heq_on
    rw [himg, essInf_congr_ae hae_eq]
    have hbd_ex : ∀ t ∈ Icc 0 1, 0 ≤ fbExampleZ3 β t := fun t _ ↦ by
      rw [fbExampleZ3_def]; split_ifs <;> norm_num
    have hbdd_ex : BddBelow (fbExampleZ3 β '' Icc 0 1) :=
      ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hbd_ex t ht⟩
    rcases lt_trichotomy β (1 - Real.log 2) with hlt | heq | hgt
    · have h1 : fbExampleZ3 β 1 = 1 / 2 := by
        simp [fbExampleZ3_def, show Real.log 2 + β ≤ 1 by linarith]
      have h_on_Ioo : ∀ t ∈ Ioo (Real.log 2 + β) 1, fbExampleZ3 β t = 1 / 2 := fun t ht ↦ by
        simp [fbExampleZ3_def, ht.1.le]
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · have hle := csInf_le hbdd_ex ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        linarith
      · have hlt_ei := essInf_lt_of_eq_on_Ioo (by linarith) (by linarith) le_rfl hbd_ex h_on_Ioo
          (by norm_num : (1 : ℝ) / 2 < 4 / 5)
        linarith
    · have h1 : fbExampleZ3 β 1 = 1 / 2 := by
        simp [fbExampleZ3_def, show Real.log 2 + β ≤ 1 by linarith]
      have hae_1 : fbExampleZ3 β =ᵐ[volume.restrict (Icc 0 1)] fun _ ↦ (1 : ℝ) := by
        have hne1 : ∀ᵐ (t : ℝ) ∂(volume.restrict (Icc 0 1)), t ≠ 1 :=
          ae_restrict_of_ae (ae_iff.mpr (by simp))
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne1] with t ht ht1
        have hlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
        simp [fbExampleZ3_def, show ¬ Real.log 2 + β ≤ t by linarith]
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · have hle := csInf_le hbdd_ex ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        linarith
      · rw [essInf_eq_const_of_ae_on_Icc zero_lt_one hae_1] at hs; norm_num at hs
    · have heq1 : fbExampleZ3 β '' Icc 0 1 = {1} := by
        ext y; simp only [mem_image, mem_singleton_iff]
        refine ⟨by
          rintro ⟨t, ht, rfl⟩
          simp [fbExampleZ3_def, show ¬ Real.log 2 + β ≤ t by linarith [ht.2]],
          fun hy ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by
            simp [fbExampleZ3_def, show ¬ Real.log 2 + β ≤ 0 by linarith, hy]⟩⟩
      have hae_1 : fbExampleZ3 β =ᵐ[volume.restrict (Icc 0 1)] fun _ ↦ (1 : ℝ) := by
        refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_
        simp [fbExampleZ3_def, show ¬ Real.log 2 + β ≤ t by linarith [ht.2]]
      rw [heq1, csInf_singleton, essInf_eq_const_of_ae_on_Icc zero_lt_one hae_1]
      exact ⟨by norm_num, by norm_num⟩
  have hjoint_feas : fbJointFeasible 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1)
      (1 / 2) (1 / 5) = Ioi (1 - Real.exp (-1)) := by
    ext cost
    rw [fbJointFeasible_iff]
    constructor
    · rintro ⟨c, β, hc, hβ, rfl, ρ, η, D, d, z₁, z₂, z₃, hsol, hw⟩
      by_cases hlt : c < c₀
      · have hsol_ex := (fbScaled_solves_volterra hc hlt hβ).1
        have heq1 := fbCanonicalW3_eq_of_sol zero_le_one hβ (fun _ ↦ by norm_num) hlam_int hG
          hsol hsol_ex 1 ⟨zero_le_one, le_rfl⟩
        have hw1 := hw 1 ⟨zero_le_one, le_rfl⟩
        rw [heq1, fbScaled_canonicalW3_eq hc hlt hβ 1 ⟨zero_le_one, le_rfl⟩, fbScaledZ3_def] at hw1
        have h2mc : 0 < 2 - c := by dsimp only [c₀] at hlt; linarith [exp_one_thirds.2.2.1]
        have hc_div_lt : min (c / 2) 1 < 4 / 5 := by
          have : c / 2 < 4 / 5 := by dsimp only [c₀] at hlt; linarith [exp_one_thirds.1]
          exact (min_le_left _ _).trans_lt this
        have hlt_b : 1 < -Real.log (1 - c / 2) + β / (2 - c) := by
          by_contra hnot
          have hle := not_lt.mp hnot
          simp [hle] at hw1; linarith
        have hβ_gt : (2 - c) * (1 + Real.log (1 - c / 2)) < β := by
          have hsub : 1 + Real.log (1 - c / 2) < β / (2 - c) := by linarith
          calc (2 - c) * (1 + Real.log (1 - c / 2))
              < (2 - c) * (β / (2 - c)) := mul_lt_mul_of_pos_left hsub h2mc
            _ = β := mul_div_cancel₀ _ h2mc.ne'
        let u : ℝ := 1 - c / 2
        have hu_pos : 0 < u := by dsimp only [u]; linarith
        have hu_ne : u ≠ Real.exp (-1) := by
          dsimp only [u, c₀] at hlt ⊢; linarith
        have hulog := u_mul_log_gt_neg_exp_neg_one hu_pos hu_ne
        have halg : c + (2 - c) * (1 + Real.log u) = 2 + 2 * (u * Real.log u) := by
          dsimp only [u]; ring
        change 1 - Real.exp (-1) < (1 / 2) * c + (1 - 1 / 2) * β
        nlinarith
      · have hc_ge : c₀ ≤ c := not_lt.mp hlt
        change 1 - Real.exp (-1) < (1 / 2) * c + (1 - 1 / 2) * β
        dsimp only [c₀] at hc_ge; linarith
    · intro hcost
      have hβ_pos : 0 < 2 * (cost - (1 - Real.exp (-1))) := by
        have : 1 - Real.exp (-1) < cost := hcost; linarith
      refine ⟨c₀, 2 * (cost - (1 - Real.exp (-1))), hc₀_pos, hβ_pos, by dsimp only [c₀]; ring,
        zbExampleRho c₀, fun _ ↦ 0, fbScaledD c₀, zbExampleRho c₀, fun _ ↦ 1, fun _ ↦ 0,
        fun _ ↦ 1, (fbScaled_solves_volterra_ge le_rfl hβ_pos).1, fun t ht ↦ ?_⟩
      rw [fbScaled_ge_canonicalW3_eq le_rfl hβ_pos t ht]; norm_num
  have hjoint_no_min : ¬ ∃ cost, IsLeast (fbJointFeasible 1 (fun _ ↦ 2) (expMeasure 1)
      (exponentialPDFReal 1) (1 / 2) (1 / 5)) cost := by
    rw [hjoint_feas]
    rintro ⟨cost, hcost_mem, hcost_le⟩
    have hlt : 1 - Real.exp (-1) < cost := hcost_mem
    have hmid : ((1 - Real.exp (-1)) + cost) / 2 ∈ Ioi (1 - Real.exp (-1)) := by
      change 1 - Real.exp (-1) < _; linarith
    linarith [hcost_le hmid]
  have hjoint_opt : fbOptimalCost 1 (fun _ ↦ 2) (expMeasure 1) (exponentialPDFReal 1)
      (1 / 2) (1 / 5) = 1 - Real.exp (-1) := by
    rw [fbOptimalCost_def, hjoint_feas, csInf_Ioi]
  exact ⟨hc1_feas, hc1_no_min, hc1_sInf, hc1_no_root, hjoint_feas, hjoint_no_min, hjoint_opt⟩

end ErrataCounterexamples

end Papers.arxiv_2511_07650
