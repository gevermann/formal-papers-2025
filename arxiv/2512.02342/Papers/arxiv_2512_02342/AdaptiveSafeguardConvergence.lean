module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou and Nicolas Loizou,
   "Safeguarded Stochastic Polyak Step Sizes for Non-smooth Optimization: Robust Performance
   Without Small (Sub)Gradients", arXiv:2512.02342v3 (2026-06-02 revision),
   https://arxiv.org/abs/2512.02342. Original paper copyright (c) 2025-2026 Dimitris Oikonomou
   and Nicolas Loizou, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2512_02342.Defs
public import Papers.arxiv_2512_02342.Preliminaries

/-!
# Adaptive Time-Varying Safeguarded Polyak Step Sizes and EMA-with-Floor Convergence

This module formalizes Appendix E.1 of Dimitris Oikonomou and
Nicolas Loizou, *"Safeguarded Stochastic Polyak Step Sizes for Non-smooth Optimization: Robust
Performance Without Small (Sub)Gradients"*, `arXiv:2512.02342v3` (2026-06-02 revision):

1. **Time-varying safeguarded SSM recursions**: pathwise (`spsVarSafePathIter`) and stochastic
   (`spsVarSafeIter`) iterates allowing a possibly path-dependent, non-anticipating safeguard
   schedule `M : ℕ → (ℕ → Fin n) → ℝ` (including dependence on the current sample `ξ t ω`),
   finite-prefix congruence (`spsVarSafePathIter_congr`), and constant-safeguard reduction
   (`spsVarSafePathIter_const_eq`).
2. **Time-varying safeguarded SPS convergence (Theorem E.1)**:
   one-step quadratic bound (`norm_spsSafeStep_sub_sq_sub_le_of_bounds`) under deterministic bounds
   `0 < m ≤ M_t ≤ M_max`, one-step and `T`-step telescoped expected empirical-risk square bounds
   deduced from almost-sure bounds `m ≤ M_t(ξ(ω)) ≤ M_max` via cylinder positivity, Cesàro
   convergence (`integral_empiricalRisk_spsVarSafeIter_cesaro_le`) on arbitrary real inner product
   spaces, and finite-dimensional Euclidean specializations with subgradient existence.
3. **Floored exponential moving-average safeguard (Corollary E.2)**:
   coupled recursion (`emaFloorPathIter`, `emaFloorSafeguard`, `emaFloorIter`,
   `emaFloorSafeguardIter`), non-anticipation (`emaFloorSafeguard_nonant`), uniform confinement to
   `[m, max M₀ (G ^ 2)]` (`emaFloorSafeguard_mem_Icc`), and `O(1 / √T)` Cesàro convergence
   (`integral_empiricalRisk_emaFloorIter_cesaro_le` and
   `exists_subgrad_euclidean_emaFloorIter_cesaro_le`).

## Main declarations

- **Variable-safeguard SSM recursions**:
  - `Papers.arxiv_2512_02342.spsVarSafePathIter`,
    `Papers.arxiv_2512_02342.spsVarSafePathIter_def`,
    `Papers.arxiv_2512_02342.spsVarSafePathIter_zero`,
    `Papers.arxiv_2512_02342.spsVarSafePathIter_succ`,
    `Papers.arxiv_2512_02342.spsVarSafePathIter_congr`,
    `Papers.arxiv_2512_02342.spsVarSafePathIter_const_eq`
  - `Papers.arxiv_2512_02342.spsVarSafeIter`,
    `Papers.arxiv_2512_02342.spsVarSafeIter_def`,
    `Papers.arxiv_2512_02342.spsVarSafeIter_zero`,
    `Papers.arxiv_2512_02342.spsVarSafeIter_succ`
- **Theorem E.1 (Time-varying safeguarded SPS)**:
  - `Papers.arxiv_2512_02342.norm_spsSafeStep_sub_sq_sub_le_of_bounds`
  - `Papers.arxiv_2512_02342.integral_empiricalRisk_sub_sq_spsVarSafeIter_le`
  - `Papers.arxiv_2512_02342.sum_integral_empiricalRisk_sub_sq_spsVarSafeIter_le`
  - `Papers.arxiv_2512_02342.integral_empiricalRisk_spsVarSafeIter_cesaro_le`
  - `Papers.arxiv_2512_02342.euclidean_integral_empiricalRisk_spsVarSafeIter_cesaro_le`
  - `Papers.arxiv_2512_02342.exists_subgrad_euclidean_spsVarSafeIter_cesaro_le`
- **Corollary E.2 (EMA safeguard with a floor)**:
  - `Papers.arxiv_2512_02342.emaFloorPathIter`,
    `Papers.arxiv_2512_02342.emaFloorPathIter_def`,
    `Papers.arxiv_2512_02342.emaFloorPathIter_zero`,
    `Papers.arxiv_2512_02342.emaFloorPathIter_succ`
  - `Papers.arxiv_2512_02342.emaFloorSafeguard`,
    `Papers.arxiv_2512_02342.emaFloorSafeguard_def`,
    `Papers.arxiv_2512_02342.emaFloorSafeguard_zero`,
    `Papers.arxiv_2512_02342.emaFloorSafeguard_succ`
  - `Papers.arxiv_2512_02342.emaFloorIter`,
    `Papers.arxiv_2512_02342.emaFloorIter_def`,
    `Papers.arxiv_2512_02342.emaFloorIter_zero`,
    `Papers.arxiv_2512_02342.emaFloorIter_succ`
  - `Papers.arxiv_2512_02342.emaFloorSafeguardIter`,
    `Papers.arxiv_2512_02342.emaFloorSafeguardIter_def`,
    `Papers.arxiv_2512_02342.emaFloorSafeguardIter_zero`,
    `Papers.arxiv_2512_02342.emaFloorSafeguardIter_succ`
  - `Papers.arxiv_2512_02342.emaFloorSafeguard_nonant`,
    `Papers.arxiv_2512_02342.emaFloorPathIter_eq_spsVarSafePathIter`,
    `Papers.arxiv_2512_02342.emaFloorSafeguard_mem_Icc`,
    `Papers.arxiv_2512_02342.integral_empiricalRisk_emaFloorIter_cesaro_le`,
    `Papers.arxiv_2512_02342.exists_subgrad_euclidean_emaFloorIter_cesaro_le`

## Source correspondence

`main.tex` (`arXiv:2512.02342v3`, 2026-06-02 revision),
Appendix E.1 (`\label{sec:adaptive_safeguard}`, lines 1031–1147):
- Theorem E.1 (`\label{thm:sgd-variable-M}`, lines 1036–1113):
  `spsVarSafePathIter`, `spsVarSafeIter`, `norm_spsSafeStep_sub_sq_sub_le_of_bounds`,
  `integral_empiricalRisk_sub_sq_spsVarSafeIter_le`,
  `sum_integral_empiricalRisk_sub_sq_spsVarSafeIter_le`,
  `integral_empiricalRisk_spsVarSafeIter_cesaro_le`,
  `euclidean_integral_empiricalRisk_spsVarSafeIter_cesaro_le`,
  `exists_subgrad_euclidean_spsVarSafeIter_cesaro_le`.
- Corollary E.2 (`\label{cor:ema-floor}`, lines 1117–1144):
  `emaFloorPathIter`, `emaFloorSafeguard`, `emaFloorIter`, `emaFloorSafeguardIter`,
  `emaFloorSafeguard_nonant`, `emaFloorPathIter_eq_spsVarSafePathIter`,
  `emaFloorSafeguard_mem_Icc`, `integral_empiricalRisk_emaFloorIter_cesaro_le`,
  `exists_subgrad_euclidean_emaFloorIter_cesaro_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_02342

open Optimization MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

/-! ### Variable-safeguard SSM recursions -/

section VariableSpsSafeDefs

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Pathwise time-varying safeguarded SPS iterate sequence driven by sample indices
`idx : ℕ → Fin n` and possibly path-dependent safeguard schedule `M : ℕ → (ℕ → Fin n) → ℝ`
from initial point `x₀`. -/
noncomputable def spsVarSafePathIter {n : ℕ} (M : ℕ → (ℕ → Fin n) → ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun t x ↦ spsSafeStep (M t idx) (ℓ (idx t)) (f (idx t)) (g (idx t) x) x

theorem spsVarSafePathIter_def {n : ℕ} (M : ℕ → (ℕ → Fin n) → ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    spsVarSafePathIter M f ℓ g idx x₀ =
      Nat.rec x₀ fun t x ↦ spsSafeStep (M t idx) (ℓ (idx t)) (f (idx t)) (g (idx t) x) x := by
  rfl

@[simp, grind =]
theorem spsVarSafePathIter_zero {n : ℕ} (M : ℕ → (ℕ → Fin n) → ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    spsVarSafePathIter M f ℓ g idx x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem spsVarSafePathIter_succ {n : ℕ} (M : ℕ → (ℕ → Fin n) → ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    spsVarSafePathIter M f ℓ g idx x₀ (t + 1) =
      spsSafeStep (M t idx) (ℓ (idx t)) (f (idx t))
        (g (idx t) (spsVarSafePathIter M f ℓ g idx x₀ t))
        (spsVarSafePathIter M f ℓ g idx x₀ t) := by rfl

/-- For a non-anticipating safeguard schedule `M`, `spsVarSafePathIter` at step `t` depends on
the sample sequence `idx` only at times `s < t`. -/
theorem spsVarSafePathIter_congr {n : ℕ} (M : ℕ → (ℕ → Fin n) → ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) {idx₁ idx₂ : ℕ → Fin n} (x₀ : H) {t : ℕ}
    (hM : ∀ s < t, ∀ i₁ i₂, (∀ r ≤ s, i₁ r = i₂ r) → M s i₁ = M s i₂)
    (h : ∀ s < t, idx₁ s = idx₂ s) :
    spsVarSafePathIter M f ℓ g idx₁ x₀ t = spsVarSafePathIter M f ℓ g idx₂ x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have heq := ih (fun s hs ↦ hM s (Nat.lt_succ_of_lt hs)) fun s hs ↦ h s (Nat.lt_succ_of_lt hs)
    have hidx := h t (Nat.lt_succ_self t)
    have hMt : M t idx₁ = M t idx₂ :=
      hM t (Nat.lt_succ_self t) idx₁ idx₂ fun r hr ↦ h r (Nat.lt_succ_of_le hr)
    simp only [spsVarSafePathIter_succ, heq, hidx, hMt]

/-- Stochastic time-varying safeguarded SPS iterate process driven by random indices
`ξ : ℕ → Ω → Fin n`. -/
noncomputable def spsVarSafeIter {Ω : Type*} {n : ℕ} (M : ℕ → (ℕ → Fin n) → ℝ)
    (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ) (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H)
    (t : ℕ) (ω : Ω) : H :=
  spsVarSafePathIter M f ℓ g (fun s ↦ ξ s ω) x₀ t

theorem spsVarSafeIter_def {Ω : Type*} {n : ℕ} (M : ℕ → (ℕ → Fin n) → ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    spsVarSafeIter M f ℓ g ξ x₀ t ω =
      spsVarSafePathIter M f ℓ g (fun s ↦ ξ s ω) x₀ t := by rfl

@[simp, grind =]
theorem spsVarSafeIter_zero {Ω : Type*} {n : ℕ} (M : ℕ → (ℕ → Fin n) → ℝ)
    (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ) (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H)
    (ω : Ω) :
    spsVarSafeIter M f ℓ g ξ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem spsVarSafeIter_succ {Ω : Type*} {n : ℕ} (M : ℕ → (ℕ → Fin n) → ℝ)
    (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ) (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H)
    (t : ℕ) (ω : Ω) :
    spsVarSafeIter M f ℓ g ξ x₀ (t + 1) ω =
      spsSafeStep (M t (fun s ↦ ξ s ω)) (ℓ (ξ t ω)) (f (ξ t ω))
        (g (ξ t ω) (spsVarSafeIter M f ℓ g ξ x₀ t ω))
        (spsVarSafeIter M f ℓ g ξ x₀ t ω) := by rfl

/-- For a constant safeguard schedule `fun _ _ ↦ M₀`, `spsVarSafePathIter` reduces to
`spsSafePathIter M₀`. -/
theorem spsVarSafePathIter_const_eq {n : ℕ} (M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    spsVarSafePathIter (fun _ _ ↦ M₀) f ℓ g idx x₀ t =
      spsSafePathIter M₀ f ℓ g idx x₀ t := by
  induction t with
  | zero => simp only [spsVarSafePathIter_zero, spsSafePathIter_zero]
  | succ t ih => simp only [spsVarSafePathIter_succ, spsSafePathIter_succ, ih]

end VariableSpsSafeDefs

/-! ### Internal finite-prefix, cylinder-positivity, and Cesàro helpers -/

section PrefixHelpers

private def extendFinPrefix {n t : ℕ} [NeZero n] (w : Fin t → Fin n) (s : ℕ) : Fin n :=
  if hs : s < t then w ⟨s, hs⟩ else 0

private lemma extendFinPrefix_lt {n t : ℕ} [NeZero n] (w : Fin t → Fin n) {s : ℕ} (hs : s < t) :
    extendFinPrefix w s = w ⟨s, hs⟩ := by simp [extendFinPrefix, hs]

private def extendFinPrefixStep {n t : ℕ} (w : Fin t → Fin n) (i : Fin n) (s : ℕ) : Fin n :=
  if hs : s < t then w ⟨s, hs⟩ else i

private lemma extendFinPrefixStep_lt {n t : ℕ} (w : Fin t → Fin n) (i : Fin n) {s : ℕ}
    (hs : s < t) : extendFinPrefixStep w i s = w ⟨s, hs⟩ := by
  simp [extendFinPrefixStep, hs]

private lemma extendFinPrefixStep_eq {n t : ℕ} (w : Fin t → Fin n) (i : Fin n) :
    extendFinPrefixStep w i t = i := by
  simp [extendFinPrefixStep]

private lemma prefix_bounds_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {M : ℕ → (ℕ → Fin n) → ℝ}
    {ξ : ℕ → Ω → Fin n} {m M_max : ℝ} (t : ℕ)
    (hM_nonant : ∀ idx₁ idx₂, (∀ s ≤ t, idx₁ s = idx₂ s) → M t idx₁ = M t idx₂)
    (hMt_ae : ∀ᵐ ω ∂μ, m ≤ M t (fun s ↦ ξ s ω) ∧ M t (fun s ↦ ξ s ω) ≤ M_max)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (w : Fin t → Fin n) (i : Fin n) :
    m ≤ M t (extendFinPrefixStep w i) ∧ M t (extendFinPrefixStep w i) ≤ M_max := by
  let π : Ω → (Fin (t + 1) → Fin n) := fun ω s ↦ ξ s ω
  let u : Fin (t + 1) → Fin n := Fin.snoc w i
  have hπ_meas : Measurable π := Measurable.of_eval fun s : Fin (t + 1) ↦ hξ_meas s
  have hindep_fin : iIndepFun (fun s : Fin (t + 1) ↦ ξ s) μ := hξ_indep.precomp Fin.val_injective
  have hmap_eq : μ.map π = Measure.pi (fun s : Fin (t + 1) ↦ μ.map (ξ s)) :=
    hindep_fin.map_fun_eq_pi_map fun s ↦ (hξ_meas s).aemeasurable
  have hu_meas : MeasurableSet ({u} : Set (Fin (t + 1) → Fin n)) := by
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.univ_pi fun _ ↦ trivial
  have hμu : μ (π ⁻¹' {u}) = ((n : ℝ≥0∞)⁻¹) ^ (t + 1) := by
    rw [← Measure.map_apply hπ_meas hu_meas, hmap_eq, ← Set.univ_pi_singleton, Measure.pi_pi]
    calc
      ∏ s : Fin (t + 1), (μ.map (ξ s)) {u s}
          = ∏ s : Fin (t + 1), μ (ξ s ⁻¹' {u s}) :=
            Finset.prod_congr rfl fun s _ ↦ Measure.map_apply (hξ_meas s) trivial
      _ = ∏ _s : Fin (t + 1), (n : ℝ≥0∞)⁻¹ := Finset.prod_congr rfl fun s _ ↦ hξ_unif s (u s)
      _ = ((n : ℝ≥0∞)⁻¹) ^ (t + 1) := by simp
  have hpos : 0 < μ (π ⁻¹' {u}) := by
    rw [hμu]
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)) _
  have hnonempty :
      ∃ ω ∈ π ⁻¹' {u}, m ≤ M t (fun s ↦ ξ s ω) ∧ M t (fun s ↦ ξ s ω) ≤ M_max := by
    by_contra hnone
    have hsub : π ⁻¹' {u} ⊆
        {ω | ¬ (m ≤ M t (fun s ↦ ξ s ω) ∧ M t (fun s ↦ ξ s ω) ≤ M_max)} :=
      fun ω hω hgood ↦ hnone ⟨ω, hω, hgood⟩
    have hzero : μ (π ⁻¹' {u}) = 0 := measure_mono_null hsub (ae_iff.mp hMt_ae)
    exact hpos.ne' hzero
  obtain ⟨ω, hω, hmω, hMω⟩ := hnonempty
  have hω_eq : ∀ s ≤ t, extendFinPrefixStep w i s = ξ s ω := fun s hs ↦ by
    have hπ : π ω = u := hω
    rcases hs.lt_or_eq with hlt | hst
    · have h1 : extendFinPrefixStep w i s = w ⟨s, hlt⟩ := extendFinPrefixStep_lt w i hlt
      have h2 : ξ s ω = u (⟨s, hlt⟩ : Fin t).castSucc :=
        congr_fun hπ (⟨s, hlt⟩ : Fin t).castSucc
      have h3 : u (⟨s, hlt⟩ : Fin t).castSucc = w ⟨s, hlt⟩ := by
        simp only [u, Fin.snoc_castSucc]
      rw [h1, h2, h3]
    · rw [hst]
      have h1 : extendFinPrefixStep w i t = i := extendFinPrefixStep_eq w i
      have h2 : ξ t ω = u (Fin.last t) := congr_fun hπ (Fin.last t)
      have h3 : u (Fin.last t) = i := by simp only [u, Fin.snoc_last]
      rw [h1, h2, h3]
  rw [hM_nonant (extendFinPrefixStep w i) (fun s ↦ ξ s ω) hω_eq]
  exact ⟨hmω, hMω⟩

private lemma spsVarSafeIter_eq_prefix {H Ω : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {n : ℕ} [NeZero n] {M : ℕ → (ℕ → Fin n) → ℝ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω)
    (hM_nonant : ∀ s < t, ∀ idx₁ idx₂, (∀ r ≤ s, idx₁ r = idx₂ r) → M s idx₁ = M s idx₂) :
    spsVarSafeIter M f ℓ g ξ x₀ t ω =
      spsVarSafePathIter M f ℓ g (extendFinPrefix (fun s : Fin t ↦ ξ s ω)) x₀ t := by
  rw [spsVarSafeIter_def]
  exact spsVarSafePathIter_congr M f ℓ g x₀ hM_nonant fun s hs ↦
    (extendFinPrefix_lt (fun r : Fin t ↦ ξ r ω) hs).symm

private lemma integrable_spsVarSafeIter_comp {H Ω : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} [NeZero n] {M : ℕ → (ℕ → Fin n) → ℝ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (x₀ : H)
    (hM_nonant : ∀ s idx₁ idx₂, (∀ r ≤ s, idx₁ r = idx₂ r) → M s idx₁ = M s idx₂)
    {ξ : ℕ → Ω → Fin n} (hξ_meas : ∀ s, Measurable (ξ s)) (t : ℕ) (ψ : H → ℝ) :
    Integrable (fun ω ↦ ψ (spsVarSafeIter M f ℓ g ξ x₀ t ω)) μ := by
  have heq : (fun ω ↦ ψ (spsVarSafeIter M f ℓ g ξ x₀ t ω)) =
      fun ω ↦ ψ (spsVarSafePathIter M f ℓ g (extendFinPrefix (fun s : Fin t ↦ ξ s ω)) x₀ t) := by
    ext ω
    rw [spsVarSafeIter_eq_prefix f ℓ g ξ x₀ t ω fun s _ ↦ hM_nonant s]
  rw [heq]
  exact integrable_comp_finPrefix hξ_meas fun w ↦
    ψ (spsVarSafePathIter M f ℓ g (extendFinPrefix w) x₀ t)

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : ℕ → Ω → ℝ} (hu : ∀ t, Integrable (u t) μ) :
    ∀ m : ℕ, Integrable (fun ω ↦ ∑ t ∈ Finset.range m, u t ω) μ
  | 0 => by simp
  | m + 1 => by simp_rw [Finset.sum_range_succ]; exact (integrable_sum_range hu m).add (hu m)

private lemma integral_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : ℕ → Ω → ℝ} (hu : ∀ t, Integrable (u t) μ) :
    ∀ m : ℕ, ∫ ω, (∑ t ∈ Finset.range m, u t ω) ∂μ = ∑ t ∈ Finset.range m, ∫ ω, u t ω ∂μ
  | 0 => by simp
  | m + 1 => by
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range hu m) (hu m), integral_sum_range hu m]

private lemma integral_empiricalRisk_spsVarSafeIter_cesaro_le_sqrt_avg_sq {H Ω : Type*}
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {M : ℕ → (ℕ → Fin n) → ℝ}
    {f : Fin n → H → ℝ} (ℓ : Fin n → ℝ) (g : Fin n → H → H) {xStar : H} (x₀ : H)
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hM_nonant : ∀ s idx₁ idx₂, (∀ r ≤ s, idx₁ r = idx₂ r) → M s idx₁ = M s idx₂)
    {ξ : ℕ → Ω → Fin n} (hξ_meas : ∀ s, Measurable (ξ s)) {T : ℕ} (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsVarSafeIter M f ℓ g ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ ≤
      Real.sqrt ((∑ t ∈ Finset.range T,
        ∫ ω, (empiricalRisk f (spsVarSafeIter M f ℓ g ξ x₀ t ω) -
          empiricalRisk f xStar) ^ 2 ∂μ) / T) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hint_lhs : Integrable (fun ω ↦
      empiricalRisk f (iterateAvg (fun t ↦ spsVarSafeIter M f ℓ g ξ x₀ t ω) T) -
        empiricalRisk f xStar) μ := by
    have heq : (fun ω ↦ empiricalRisk f
          (iterateAvg (fun t ↦ spsVarSafeIter M f ℓ g ξ x₀ t ω) T) - empiricalRisk f xStar) =
        fun ω ↦ empiricalRisk f (iterateAvg (fun t ↦
          spsVarSafePathIter M f ℓ g (extendFinPrefix (fun r : Fin T ↦ ξ r ω)) x₀ t) T) -
            empiricalRisk f xStar := by
      ext ω
      congr 2
      rw [iterateAvg_def, iterateAvg_def]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [spsVarSafeIter_def]
      exact spsVarSafePathIter_congr M f ℓ g x₀ (fun s _ ↦ hM_nonant s) fun s hs ↦
        (extendFinPrefix_lt (fun r : Fin T ↦ ξ r ω) (hs.trans (Finset.mem_range.mp ht))).symm
    rw [heq]
    exact integrable_comp_finPrefix hξ_meas fun w ↦
      empiricalRisk f (iterateAvg (fun t ↦ spsVarSafePathIter M f ℓ g (extendFinPrefix w) x₀ t) T) -
        empiricalRisk f xStar
  have hint_term : ∀ t : ℕ, Integrable (fun ω ↦
      empiricalRisk f (spsVarSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) μ :=
    fun t ↦ integrable_spsVarSafeIter_comp f ℓ g x₀ hM_nonant hξ_meas t
      (fun u ↦ empiricalRisk f u - empiricalRisk f xStar)
  have hpw : ∀ ω,
      empiricalRisk f (iterateAvg (fun t ↦ spsVarSafeIter M f ℓ g ξ x₀ t ω) T) -
          empiricalRisk f xStar ≤
        (∑ t ∈ Finset.range T,
          (empiricalRisk f (spsVarSafeIter M f ℓ g ξ x₀ t ω) -
            empiricalRisk f xStar)) / T := fun ω ↦ by
    have hj := empiricalRisk_iterateAvg_le hf_conv (fun t ↦ spsVarSafeIter M f ℓ g ξ x₀ t ω) hT
    have hconst : (∑ _t ∈ Finset.range T, empiricalRisk f xStar) / T = empiricalRisk f xStar := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hT_ne]
    rw [Finset.sum_sub_distrib, sub_div, hconst]
    linarith
  have havg_le :
      ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsVarSafeIter M f ℓ g ξ x₀ t ω) T) -
          empiricalRisk f xStar) ∂μ ≤
        (∑ t ∈ Finset.range T,
          ∫ ω, (empiricalRisk f (spsVarSafeIter M f ℓ g ξ x₀ t ω) -
            empiricalRisk f xStar) ∂μ) / T := by
    refine (integral_mono hint_lhs ((integrable_sum_range hint_term T).div_const T) hpw).trans_eq ?_
    rw [integral_div, integral_sum_range hint_term T]
  refine havg_le.trans ((avg_range_le_sqrt_avg_sq hT _).trans (Real.sqrt_le_sqrt ?_))
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ ?_) hT_pos.le
  exact sq_integral_le_integral_sq (hint_term t)
    (integrable_spsVarSafeIter_comp f ℓ g x₀ hM_nonant hξ_meas t
      (fun u ↦ (empiricalRisk f u - empiricalRisk f xStar) ^ 2))

end PrefixHelpers

/-! ### Theorem E.1: Time-varying safeguarded SPS convergence -/

section VariableSpsSafeConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sub_le_inner_of_mem_hilbertSubdiff {f : H → ℝ} {g x z : H}
    (hg : g ∈ hilbertSubdiff f x) : f x - f z ≤ ⟪g, x - z⟫_ℝ := by
  have h := mem_hilbertSubdiff_iff.mp hg z
  rw [show z - x = -(x - z) by abel, inner_neg_right] at h
  linarith

private lemma norm_sub_smul_sub_sq (x g xStar : H) (γ : ℝ) :
    ‖x - γ • g - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 = -2 * γ * ⟪g, x - xStar⟫_ℝ + γ ^ 2 * ‖g‖ ^ 2 := by
  rw [sub_right_comm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
    real_inner_comm (x - xStar) g, mul_pow, sq_abs]
  ring

/-- One-step squared-distance expansion and upper bound for `spsSafeStep` with a time-varying
safeguard `Mt ∈ [m, M_max]` (`0 < m`):
`‖spsSafeStep Mt ℓ_star f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
  -(f x - f xStar) ^ 2 / max (G ^ 2) M_max + (f xStar - ℓ_star) ^ 2 / m`. -/
theorem norm_spsSafeStep_sub_sq_sub_le_of_bounds
    {Mt m M_max ℓ_star G : ℝ} {f : H → ℝ} {g x xStar : H}
    (hf_lip : ∀ u v, |f u - f v| ≤ G * ‖u - v‖)
    (hℓ : ℓ_star ≤ f x)
    (hg : g ∈ hilbertSubdiff f x)
    (hm : 0 < m)
    (hm_le : m ≤ Mt)
    (hM_le : Mt ≤ M_max) :
    ‖spsSafeStep Mt ℓ_star f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -(f x - f xStar) ^ 2 / max (G ^ 2) M_max + (f xStar - ℓ_star) ^ 2 / m := by
  have hMt : 0 < Mt := lt_of_lt_of_le hm hm_le
  set D := max (‖g‖ ^ 2) Mt
  have hD_pos : 0 < D := lt_of_lt_of_le hMt (le_max_right _ _)
  have hγ_nn : 0 ≤ spsSafeStepsize Mt ℓ_star f g x := spsSafeStepsize_nonneg hMt hℓ
  have hinner : f x - f xStar ≤ ⟪g, x - xStar⟫_ℝ := sub_le_inner_of_mem_hilbertSubdiff hg
  have hmul_inner : -2 * spsSafeStepsize Mt ℓ_star f g x * ⟪g, x - xStar⟫_ℝ ≤
      -2 * spsSafeStepsize Mt ℓ_star f g x * (f x - f xStar) := by nlinarith
  have hquad_le : spsSafeStepsize Mt ℓ_star f g x ^ 2 * ‖g‖ ^ 2 ≤ (f x - ℓ_star) ^ 2 / D := by
    rw [spsSafeStepsize_def]
    calc
      ((f x - ℓ_star) / D) ^ 2 * ‖g‖ ^ 2
          ≤ ((f x - ℓ_star) / D) ^ 2 * D :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
      _ = (f x - ℓ_star) ^ 2 / D := by have := hD_pos.ne'; field_simp
  have hstep_D : ‖spsSafeStep Mt ℓ_star f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -(f x - f xStar) ^ 2 / D + (f xStar - ℓ_star) ^ 2 / D := by
    rw [spsSafeStep_def, norm_sub_smul_sub_sq]
    have hcomb : -2 * spsSafeStepsize Mt ℓ_star f g x * (f x - f xStar) + (f x - ℓ_star) ^ 2 / D =
        -(f x - f xStar) ^ 2 / D + (f xStar - ℓ_star) ^ 2 / D := by
      rw [spsSafeStepsize_def]
      calc
        -2 * ((f x - ℓ_star) / D) * (f x - f xStar) + (f x - ℓ_star) ^ 2 / D
            = (-2 * (f x - ℓ_star) * (f x - f xStar) + (f x - ℓ_star) ^ 2) / D := by ring
        _ = ((f xStar - ℓ_star) ^ 2 - (f x - f xStar) ^ 2) / D := by
            rw [neg_two_mul_add_sq_eq (f xStar) (f x) ℓ_star]
        _ = -(f x - f xStar) ^ 2 / D + (f xStar - ℓ_star) ^ 2 / D := by ring
    linarith
  have hD_le : D ≤ max (G ^ 2) M_max :=
    max_le (le_trans (norm_sq_le_of_mem_hilbertSubdiff_of_lip hf_lip hg) (le_max_left _ _))
      (le_trans hM_le (le_max_right _ _))
  have hm_le_D : m ≤ D := le_trans hm_le (le_max_right _ _)
  have h1 : -(f x - f xStar) ^ 2 / D ≤ -(f x - f xStar) ^ 2 / max (G ^ 2) M_max := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hD_pos hD_le
  have h2 : (f xStar - ℓ_star) ^ 2 / D ≤ (f xStar - ℓ_star) ^ 2 / m :=
    div_le_div_of_nonneg_left (sq_nonneg _) hm hm_le_D
  linarith

/-- One-step expected empirical-risk square bound for `spsVarSafeIter`: for a non-anticipating
safeguard schedule `M` satisfying `m ≤ M t (fun s ↦ ξ s ω) ≤ M_max` almost surely under i.i.d.
uniform draws `ξ`, the expected squared suboptimality gap at step `t` is bounded by the one-step
decrease in expected squared distance to `xStar` scaled by `max (G ^ 2) M_max` plus the variance
floor `max (G ^ 2) M_max * spsVariance f ℓ xStar ^ 2 / m`. -/
theorem integral_empiricalRisk_sub_sq_spsVarSafeIter_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G m M_max : ℝ} {M : ℕ → (ℕ → Fin n) → ℝ} {ξ : ℕ → Ω → Fin n}
    (x₀ : H) (t : ℕ)
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hm : 0 < m)
    (hmM : m ≤ M_max)
    (hM_nonant : ∀ s idx₁ idx₂, (∀ r ≤ s, idx₁ r = idx₂ r) → M s idx₁ = M s idx₂)
    (hMt_ae : ∀ᵐ ω ∂μ, m ≤ M t (fun s ↦ ξ s ω) ∧ M t (fun s ↦ ξ s ω) ≤ M_max)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹) :
    ∫ ω, (empiricalRisk f (spsVarSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 ∂μ ≤
      max (G ^ 2) M_max * (∫ ω, ‖spsVarSafeIter M f ℓ g ξ x₀ t ω - xStar‖ ^ 2 ∂μ) -
        max (G ^ 2) M_max * (∫ ω, ‖spsVarSafeIter M f ℓ g ξ x₀ (t + 1) ω - xStar‖ ^ 2 ∂μ) +
        max (G ^ 2) M_max * spsVariance f ℓ xStar ^ 2 / m := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set K := max (G ^ 2) M_max
  have hK_pos : 0 < K := lt_of_lt_of_le (lt_of_lt_of_le hm hmM) (le_max_right _ _)
  let xPrefix : (Fin t → Fin n) → H := fun w ↦ spsVarSafePathIter M f ℓ g (extendFinPrefix w) x₀ t
  let Ψ : (Fin t → Fin n) → Fin n → ℝ := fun w i ↦
    ‖spsSafeStep (M t (extendFinPrefixStep w i)) (ℓ i) (f i) (g i (xPrefix w)) (xPrefix w) -
        xStar‖ ^ 2 -
      ‖xPrefix w - xStar‖ ^ 2
  have hx_eq : ∀ ω, spsVarSafeIter M f ℓ g ξ x₀ t ω = xPrefix (fun s : Fin t ↦ ξ s ω) :=
    fun ω ↦ spsVarSafeIter_eq_prefix f ℓ g ξ x₀ t ω fun s _ ↦ hM_nonant s
  have hx1_eq : ∀ ω, spsVarSafeIter M f ℓ g ξ x₀ (t + 1) ω =
      spsSafeStep (M t (extendFinPrefixStep (fun s : Fin t ↦ ξ s ω) (ξ t ω))) (ℓ (ξ t ω))
        (f (ξ t ω)) (g (ξ t ω) (xPrefix (fun s : Fin t ↦ ξ s ω)))
        (xPrefix (fun s : Fin t ↦ ξ s ω)) := fun ω ↦ by
    have hMt_eq : M t (fun s ↦ ξ s ω) =
        M t (extendFinPrefixStep (fun s : Fin t ↦ ξ s ω) (ξ t ω)) := by
      refine hM_nonant t _ _ fun s hs ↦ ?_
      rcases hs.lt_or_eq with hlt | hst
      · exact (extendFinPrefixStep_lt (fun r : Fin t ↦ ξ r ω) (ξ t ω) hlt).symm
      · rw [hst]
        exact (extendFinPrefixStep_eq (fun r : Fin t ↦ ξ r ω) (ξ t ω)).symm
    rw [spsVarSafeIter_succ, hx_eq ω, hMt_eq]
  have hint_t : Integrable (fun ω ↦ ‖spsVarSafeIter M f ℓ g ξ x₀ t ω - xStar‖ ^ 2) μ :=
    integrable_spsVarSafeIter_comp f ℓ g x₀ hM_nonant hξ_meas t fun u ↦ ‖u - xStar‖ ^ 2
  have hint_t1 : Integrable (fun ω ↦ ‖spsVarSafeIter M f ℓ g ξ x₀ (t + 1) ω - xStar‖ ^ 2) μ :=
    integrable_spsVarSafeIter_comp f ℓ g x₀ hM_nonant hξ_meas (t + 1) fun u ↦ ‖u - xStar‖ ^ 2
  have hint_R : Integrable (fun ω ↦
      (empiricalRisk f (spsVarSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 / K) μ :=
    integrable_spsVarSafeIter_comp f ℓ g x₀ hM_nonant hξ_meas t
      fun u ↦ (empiricalRisk f u - empiricalRisk f xStar) ^ 2 / K
  have hint_avg : Integrable (fun ω ↦ (∑ i : Fin n, Ψ (fun s : Fin t ↦ ξ s ω) i) / n) μ :=
    integrable_comp_finPrefix hξ_meas fun w ↦ (∑ i : Fin n, Ψ w i) / n
  have hstep_eq :
      (∫ ω, ‖spsVarSafeIter M f ℓ g ξ x₀ (t + 1) ω - xStar‖ ^ 2 ∂μ) -
        (∫ ω, ‖spsVarSafeIter M f ℓ g ξ x₀ t ω - xStar‖ ^ 2 ∂μ) =
      ∫ ω, ((∑ i : Fin n, Ψ (fun s : Fin t ↦ ξ s ω) i) / n) ∂μ := by
    rw [← integral_sub hint_t1 hint_t]
    have hlhs :
        (fun ω ↦ ‖spsVarSafeIter M f ℓ g ξ x₀ (t + 1) ω - xStar‖ ^ 2 -
            ‖spsVarSafeIter M f ℓ g ξ x₀ t ω - xStar‖ ^ 2) =
          fun ω ↦ Ψ (fun s : Fin t ↦ ξ s ω) (ξ t ω) := by
      ext ω
      simp only [Ψ, hx1_eq ω, hx_eq ω]
    rw [hlhs]
    exact integral_comp_finPrefix_step hξ_meas hξ_indep hξ_unif Ψ
  have hpw_w : ∀ w : Fin t → Fin n,
      (empiricalRisk f (xPrefix w) - empiricalRisk f xStar) ^ 2 / K +
          (∑ i : Fin n, Ψ w i) / n ≤
        spsVariance f ℓ xStar ^ 2 / m := fun w ↦ by
    have hsum_le : (∑ i : Fin n, Ψ w i) / n ≤
        (∑ i : Fin n, (-(f i (xPrefix w) - f i xStar) ^ 2 / K +
          (f i xStar - ℓ i) ^ 2 / m)) / n := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hn_pos.le
      obtain ⟨hm_mt, hmt_M⟩ := prefix_bounds_of_ae t (hM_nonant t) hMt_ae hξ_meas hξ_indep
        hξ_unif w i
      exact norm_spsSafeStep_sub_sq_sub_le_of_bounds (hf_lip i) (hℓ i (xPrefix w))
        (hg i (xPrefix w)) hm hm_mt hmt_M
    have hsplit :
        (∑ i : Fin n, (-(f i (xPrefix w) - f i xStar) ^ 2 / K + (f i xStar - ℓ i) ^ 2 / m)) / n =
          -(((∑ i : Fin n, (f i (xPrefix w) - f i xStar) ^ 2) / n) / K) +
            spsVariance f ℓ xStar ^ 2 / m := by
      rw [Finset.sum_add_distrib, add_div, sq_spsVariance]
      simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
      ring
    have hdiff : empiricalRisk f (xPrefix w) - empiricalRisk f xStar =
        (∑ i : Fin n, (f i (xPrefix w) - f i xStar)) / n := by
      simp only [empiricalRisk_def, ← sub_div, Finset.sum_sub_distrib]
    have hjensen : (empiricalRisk f (xPrefix w) - empiricalRisk f xStar) ^ 2 / K ≤
        ((∑ i : Fin n, (f i (xPrefix w) - f i xStar) ^ 2) / n) / K := by
      rw [hdiff]
      exact div_le_div_of_nonneg_right (sq_avg_fin_le_avg_sq _) hK_pos.le
    linarith
  have hint_sum : Integrable (fun ω ↦
      (empiricalRisk f (spsVarSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 / K +
        (∑ i : Fin n, Ψ (fun s : Fin t ↦ ξ s ω) i) / n) μ :=
    hint_R.add hint_avg
  have hmono := integral_mono hint_sum
    (integrable_const (spsVariance f ℓ xStar ^ 2 / m)) fun ω ↦ by
      simpa only [hx_eq ω] using hpw_w (fun s : Fin t ↦ ξ s ω)
  rw [integral_add hint_R hint_avg, integral_const] at hmono
  simp only [probReal_univ, smul_eq_mul, one_mul, integral_div] at hmono
  have hstep :
      (∫ ω, (empiricalRisk f (spsVarSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 ∂μ) /
          K ≤
        (∫ ω, ‖spsVarSafeIter M f ℓ g ξ x₀ t ω - xStar‖ ^ 2 ∂μ) -
          (∫ ω, ‖spsVarSafeIter M f ℓ g ξ x₀ (t + 1) ω - xStar‖ ^ 2 ∂μ) +
          spsVariance f ℓ xStar ^ 2 / m := by
    rw [integral_div] at hstep_eq
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep hK_pos.le
  have hlhs_rw : K * ((∫ ω, (empiricalRisk f (spsVarSafeIter M f ℓ g ξ x₀ t ω) -
      empiricalRisk f xStar) ^ 2 ∂μ) / K) =
    ∫ ω, (empiricalRisk f (spsVarSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 ∂μ :=
    mul_div_cancel₀ _ hK_pos.ne'
  have hrhs_rw : K * ((∫ ω, ‖spsVarSafeIter M f ℓ g ξ x₀ t ω - xStar‖ ^ 2 ∂μ) -
      (∫ ω, ‖spsVarSafeIter M f ℓ g ξ x₀ (t + 1) ω - xStar‖ ^ 2 ∂μ) +
      spsVariance f ℓ xStar ^ 2 / m) =
    K * (∫ ω, ‖spsVarSafeIter M f ℓ g ξ x₀ t ω - xStar‖ ^ 2 ∂μ) -
      K * (∫ ω, ‖spsVarSafeIter M f ℓ g ξ x₀ (t + 1) ω - xStar‖ ^ 2 ∂μ) +
      K * spsVariance f ℓ xStar ^ 2 / m := by ring
  linarith

/-- Telescoped `T`-step sum of expected squared empirical-risk residuals for `spsVarSafeIter`:
summing `integral_empiricalRisk_sub_sq_spsVarSafeIter_le` over `t ∈ Finset.range T` yields
`max (G ^ 2) M_max * ‖x₀ - xStar‖ ^ 2 + T * (max (G ^ 2) M_max * spsVariance f ℓ xStar ^ 2 / m)`.
-/
theorem sum_integral_empiricalRisk_sub_sq_spsVarSafeIter_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G m M_max : ℝ} {M : ℕ → (ℕ → Fin n) → ℝ} {ξ : ℕ → Ω → Fin n}
    (x₀ : H) (T : ℕ)
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hm : 0 < m)
    (hmM : m ≤ M_max)
    (hM_nonant : ∀ s idx₁ idx₂, (∀ r ≤ s, idx₁ r = idx₂ r) → M s idx₁ = M s idx₂)
    (hM_ae : ∀ t, ∀ᵐ ω ∂μ, m ≤ M t (fun s ↦ ξ s ω) ∧ M t (fun s ↦ ξ s ω) ≤ M_max)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹) :
    ∑ t ∈ Finset.range T,
        ∫ ω, (empiricalRisk f (spsVarSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 ∂μ ≤
      max (G ^ 2) M_max * ‖x₀ - xStar‖ ^ 2 +
        (T : ℝ) * (max (G ^ 2) M_max * spsVariance f ℓ xStar ^ 2 / m) := by
  set K := max (G ^ 2) M_max
  set C := K * spsVariance f ℓ xStar ^ 2 / m
  let E : ℕ → ℝ := fun t ↦ ∫ ω, ‖spsVarSafeIter M f ℓ g ξ x₀ t ω - xStar‖ ^ 2 ∂μ
  have htele : ∀ k : ℕ, ∑ t ∈ Finset.range k,
      ∫ ω, (empiricalRisk f (spsVarSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 ∂μ ≤
      K * E 0 - K * E k + (k : ℝ) * C := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      linarith [integral_empiricalRisk_sub_sq_spsVarSafeIter_le (xStar := xStar) x₀ k
        hf_lip hℓ hg hm hmM hM_nonant (hM_ae k) hξ_meas hξ_indep hξ_unif]
  have hT_tele := htele T
  have hE0 : E 0 = ‖x₀ - xStar‖ ^ 2 := by simp [E]
  have hK_nn : 0 ≤ K := le_trans (lt_of_lt_of_le hm hmM).le (le_max_right _ _)
  have hET_nn : 0 ≤ K * E T := mul_nonneg hK_nn (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [hE0] at hT_tele
  linarith

/-- Cesàro suboptimality convergence guarantee for time-varying safeguarded SPS `spsVarSafeIter` on
a real inner product space `H`: if `f i` are convex, `G`-Lipschitz, lower-bounded by `ℓ i`,
`g i u ∈ hilbertSubdiff (f i) u`, and the non-anticipating safeguard `M_t` satisfies
`0 < m ≤ M_t ≤ M_max` almost surely under i.i.d. uniform draws `ξ`, then for any `0 < T` and
reference point `xStar : H`,
`𝔼[f(x̄^T) - f(xStar)] ≤ √(max (G ^ 2) M_max) * ‖x₀ - xStar‖ / √T + √(max (G ^ 2) M_max / m) * σ²`.
-/
theorem integral_empiricalRisk_spsVarSafeIter_cesaro_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G m M_max : ℝ} {M : ℕ → (ℕ → Fin n) → ℝ} {ξ : ℕ → Ω → Fin n}
    (x₀ : H) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hm : 0 < m)
    (hmM : m ≤ M_max)
    (hM_nonant : ∀ t idx₁ idx₂, (∀ s ≤ t, idx₁ s = idx₂ s) → M t idx₁ = M t idx₂)
    (hM_ae : ∀ t, ∀ᵐ ω ∂μ, m ≤ M t (fun s ↦ ξ s ω) ∧ M t (fun s ↦ ξ s ω) ≤ M_max)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsVarSafeIter M f ℓ g ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ ≤
      Real.sqrt (max (G ^ 2) M_max) * ‖x₀ - xStar‖ / Real.sqrt T +
        Real.sqrt (max (G ^ 2) M_max / m) * spsVariance f ℓ xStar := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK_nn : 0 ≤ max (G ^ 2) M_max := le_trans (lt_of_lt_of_le hm hmM).le (le_max_right _ _)
  have hrms := integral_empiricalRisk_spsVarSafeIter_cesaro_le_sqrt_avg_sq (μ := μ) (M := M)
    (f := f) ℓ g (xStar := xStar) x₀ hf_conv hM_nonant hξ_meas hT
  have hsum := sum_integral_empiricalRisk_sub_sq_spsVarSafeIter_le (xStar := xStar) x₀ T
    hf_lip hℓ hg hm hmM hM_nonant hM_ae hξ_meas hξ_indep hξ_unif
  have hdiv :
      (∑ t ∈ Finset.range T,
          ∫ ω, (empiricalRisk f (spsVarSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 ∂μ) /
          T ≤
        max (G ^ 2) M_max * ‖x₀ - xStar‖ ^ 2 / T +
          max (G ^ 2) M_max / m * spsVariance f ℓ xStar ^ 2 := by
    refine (div_le_div_of_nonneg_right hsum hT_pos.le).trans_eq ?_
    have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
    field_simp
  calc
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsVarSafeIter M f ℓ g ξ x₀ t ω) T) -
          empiricalRisk f xStar) ∂μ
        ≤ Real.sqrt (max (G ^ 2) M_max * ‖x₀ - xStar‖ ^ 2 / T +
            max (G ^ 2) M_max / m * spsVariance f ℓ xStar ^ 2) :=
          hrms.trans (Real.sqrt_le_sqrt hdiv)
    _ ≤ Real.sqrt (max (G ^ 2) M_max * ‖x₀ - xStar‖ ^ 2 / T) +
          Real.sqrt (max (G ^ 2) M_max / m * spsVariance f ℓ xStar ^ 2) :=
        sqrt_add_le_add_sqrt (div_nonneg (mul_nonneg hK_nn (sq_nonneg _)) hT_pos.le)
          (mul_nonneg (div_nonneg hK_nn hm.le) (sq_nonneg _))
    _ = Real.sqrt (max (G ^ 2) M_max) * ‖x₀ - xStar‖ / Real.sqrt T +
          Real.sqrt (max (G ^ 2) M_max / m) * spsVariance f ℓ xStar := by
        rw [Real.sqrt_div (mul_nonneg hK_nn (sq_nonneg _)), Real.sqrt_mul hK_nn,
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_nonneg hK_nn hm.le),
          Real.sqrt_sq (spsVariance_nonneg f ℓ xStar)]

end VariableSpsSafeConvergence

section EuclideanVariableSpsSafe

/-- Finite-dimensional specialization of `integral_empiricalRisk_spsVarSafeIter_cesaro_le` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem euclidean_integral_empiricalRisk_spsVarSafeIter_cesaro_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {ℓ : Fin n → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {G m M_max : ℝ} {M : ℕ → (ℕ → Fin n) → ℝ}
    {ξ : ℕ → Ω → Fin n} (x₀ : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hm : 0 < m)
    (hmM : m ≤ M_max)
    (hM_nonant : ∀ t idx₁ idx₂, (∀ s ≤ t, idx₁ s = idx₂ s) → M t idx₁ = M t idx₂)
    (hM_ae : ∀ t, ∀ᵐ ω ∂μ, m ≤ M t (fun s ↦ ξ s ω) ∧ M t (fun s ↦ ξ s ω) ≤ M_max)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsVarSafeIter M f ℓ g ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ ≤
      Real.sqrt (max (G ^ 2) M_max) * ‖x₀ - xStar‖ / Real.sqrt T +
        Real.sqrt (max (G ^ 2) M_max / m) * spsVariance f ℓ xStar :=
  integral_empiricalRisk_spsVarSafeIter_cesaro_le x₀ hf_conv hf_lip hℓ hg hm hmM hM_nonant
    hM_ae hξ_meas hξ_indep hξ_unif hT

/-- Existential subgradient convergence on `EuclideanSpace ℝ (Fin d)` for `spsVarSafeIter`: for
every finite family of globally convex, `G`-Lipschitz functions with lower bounds `ℓ`, there exists
a global subgradient selection `g` achieving the time-varying safeguarded SPS Cesàro bound with
respect to every reference point `xStar`. -/
theorem exists_subgrad_euclidean_spsVarSafeIter_cesaro_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {ℓ : Fin n → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {G m M_max : ℝ} {M : ℕ → (ℕ → Fin n) → ℝ}
    {ξ : ℕ → Ω → Fin n} (x₀ : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hm : 0 < m)
    (hmM : m ≤ M_max)
    (hM_nonant : ∀ t idx₁ idx₂, (∀ s ≤ t, idx₁ s = idx₂ s) → M t idx₁ = M t idx₂)
    (hM_ae : ∀ t, ∀ᵐ ω ∂μ, m ≤ M t (fun s ↦ ξ s ω) ∧ M t (fun s ↦ ξ s ω) ≤ M_max)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∃ g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ i u, g i u ∈ hilbertSubdiff (f i) u) ∧
        ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsVarSafeIter M f ℓ g ξ x₀ t ω) T) -
            empiricalRisk f xStar) ∂μ ≤
          Real.sqrt (max (G ^ 2) M_max) * ‖x₀ - xStar‖ / Real.sqrt T +
            Real.sqrt (max (G ^ 2) M_max / m) * spsVariance f ℓ xStar := by
  obtain ⟨g, hg⟩ := exists_hilbertSubdiff_selection hf_conv
  exact ⟨g, hg, euclidean_integral_empiricalRisk_spsVarSafeIter_cesaro_le x₀ hf_conv hf_lip hℓ hg
    hm hmM hM_nonant hM_ae hξ_meas hξ_indep hξ_unif hT⟩

end EuclideanVariableSpsSafe

/-! ### Corollary E.2: Exponential moving-average safeguard with a floor -/

section EmaFloorDefs

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

private noncomputable def emaFloorPair {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) : ℕ → H × ℝ
  | 0 => (x₀, M₀)
  | t + 1 =>
    let st := emaFloorPair m β M₀ f ℓ g idx x₀ t
    let xNext := spsSafeStep st.2 (ℓ (idx t)) (f (idx t)) (g (idx t) st.1) st.1
    let MNext := max m (β * st.2 + (1 - β) * ‖g (idx (t + 1)) xNext‖ ^ 2)
    (xNext, MNext)

private lemma emaFloorPair_congr {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (x₀ : H) {t : ℕ} {idx₁ idx₂ : ℕ → Fin n}
    (h : ∀ s ≤ t, idx₁ s = idx₂ s) :
    emaFloorPair m β M₀ f ℓ g idx₁ x₀ t = emaFloorPair m β M₀ f ℓ g idx₂ x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hst := ih fun s hs ↦ h s (Nat.le_succ_of_le hs)
    have ht : idx₁ t = idx₂ t := h t (Nat.le_succ t)
    have ht1 : idx₁ (t + 1) = idx₂ (t + 1) := h (t + 1) le_rfl
    simp only [emaFloorPair, hst, ht, ht1]

/-- Pathwise safeguarded SPS iterate sequence `x^t` coupled with the floored exponential
moving-average safeguard `M_t = max m (β * M_{t-1} + (1 - β) * ‖g_{i_t}(x^t)‖ ^ 2)` initialized at
`M_0 = M₀`. -/
noncomputable def emaFloorPathIter {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) : H :=
  (emaFloorPair m β M₀ f ℓ g idx x₀ t).1

/-- Floored exponential moving-average safeguard sequence `M_t` coupled with `emaFloorPathIter`,
satisfying `M_0 = M₀` and `M_{t+1} = max m (β * M_t + (1 - β) * ‖g (idx (t + 1)) x_{t+1}‖ ^ 2)`.
-/
noncomputable def emaFloorSafeguard {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) : ℝ :=
  (emaFloorPair m β M₀ f ℓ g idx x₀ t).2

@[simp, grind =]
theorem emaFloorPathIter_zero {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    emaFloorPathIter m β M₀ f ℓ g idx x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem emaFloorSafeguard_zero {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    emaFloorSafeguard m β M₀ f ℓ g idx x₀ 0 = M₀ := by rfl

@[simp, grind =]
theorem emaFloorPathIter_succ {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    emaFloorPathIter m β M₀ f ℓ g idx x₀ (t + 1) =
      spsSafeStep (emaFloorSafeguard m β M₀ f ℓ g idx x₀ t) (ℓ (idx t)) (f (idx t))
        (g (idx t) (emaFloorPathIter m β M₀ f ℓ g idx x₀ t))
        (emaFloorPathIter m β M₀ f ℓ g idx x₀ t) := by rfl

@[simp, grind =]
theorem emaFloorSafeguard_succ {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    emaFloorSafeguard m β M₀ f ℓ g idx x₀ (t + 1) =
      max m (β * emaFloorSafeguard m β M₀ f ℓ g idx x₀ t +
        (1 - β) * ‖g (idx (t + 1)) (emaFloorPathIter m β M₀ f ℓ g idx x₀ (t + 1))‖ ^ 2) := by rfl

theorem emaFloorPathIter_def {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    emaFloorPathIter m β M₀ f ℓ g idx x₀ t =
      match t with
      | 0 => x₀
      | s + 1 =>
        spsSafeStep (emaFloorSafeguard m β M₀ f ℓ g idx x₀ s) (ℓ (idx s)) (f (idx s))
          (g (idx s) (emaFloorPathIter m β M₀ f ℓ g idx x₀ s))
          (emaFloorPathIter m β M₀ f ℓ g idx x₀ s) := by
  cases t <;> rfl

theorem emaFloorSafeguard_def {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    emaFloorSafeguard m β M₀ f ℓ g idx x₀ t =
      match t with
      | 0 => M₀
      | s + 1 =>
        max m (β * emaFloorSafeguard m β M₀ f ℓ g idx x₀ s +
          (1 - β) * ‖g (idx (s + 1)) (emaFloorPathIter m β M₀ f ℓ g idx x₀ (s + 1))‖ ^ 2) := by
  cases t <;> rfl

/-- Stochastic floored EMA-safeguard SPS iterate process driven by `ξ : ℕ → Ω → Fin n`. -/
noncomputable def emaFloorIter {Ω : Type*} {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) : H :=
  emaFloorPathIter m β M₀ f ℓ g (fun s ↦ ξ s ω) x₀ t

/-- Stochastic floored exponential moving-average safeguard process `M_t(ω)` driven by
`ξ : ℕ → Ω → Fin n`. -/
noncomputable def emaFloorSafeguardIter {Ω : Type*} {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) : ℝ :=
  emaFloorSafeguard m β M₀ f ℓ g (fun s ↦ ξ s ω) x₀ t

theorem emaFloorIter_def {Ω : Type*} {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    emaFloorIter m β M₀ f ℓ g ξ x₀ t ω =
      emaFloorPathIter m β M₀ f ℓ g (fun s ↦ ξ s ω) x₀ t := by rfl

theorem emaFloorSafeguardIter_def {Ω : Type*} {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    emaFloorSafeguardIter m β M₀ f ℓ g ξ x₀ t ω =
      emaFloorSafeguard m β M₀ f ℓ g (fun s ↦ ξ s ω) x₀ t := by rfl

@[simp, grind =]
theorem emaFloorIter_zero {Ω : Type*} {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (ω : Ω) :
    emaFloorIter m β M₀ f ℓ g ξ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem emaFloorSafeguardIter_zero {Ω : Type*} {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (ω : Ω) :
    emaFloorSafeguardIter m β M₀ f ℓ g ξ x₀ 0 ω = M₀ := by rfl

@[simp, grind =]
theorem emaFloorIter_succ {Ω : Type*} {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    emaFloorIter m β M₀ f ℓ g ξ x₀ (t + 1) ω =
      spsSafeStep (emaFloorSafeguardIter m β M₀ f ℓ g ξ x₀ t ω) (ℓ (ξ t ω)) (f (ξ t ω))
        (g (ξ t ω) (emaFloorIter m β M₀ f ℓ g ξ x₀ t ω))
        (emaFloorIter m β M₀ f ℓ g ξ x₀ t ω) := by rfl

@[simp, grind =]
theorem emaFloorSafeguardIter_succ {Ω : Type*} {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    emaFloorSafeguardIter m β M₀ f ℓ g ξ x₀ (t + 1) ω =
      max m (β * emaFloorSafeguardIter m β M₀ f ℓ g ξ x₀ t ω +
        (1 - β) * ‖g (ξ (t + 1) ω) (emaFloorIter m β M₀ f ℓ g ξ x₀ (t + 1) ω)‖ ^ 2) := by rfl

/-- `emaFloorSafeguard` at step `t` depends on the sample sequence `idx` only at times `s ≤ t`. -/
theorem emaFloorSafeguard_nonant {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (x₀ : H) {t : ℕ} {idx₁ idx₂ : ℕ → Fin n}
    (h : ∀ s ≤ t, idx₁ s = idx₂ s) :
    emaFloorSafeguard m β M₀ f ℓ g idx₁ x₀ t = emaFloorSafeguard m β M₀ f ℓ g idx₂ x₀ t :=
  congrArg Prod.snd (emaFloorPair_congr m β M₀ f ℓ g x₀ h)

/-- `emaFloorPathIter` coincides with `spsVarSafePathIter` driven by the floored EMA safeguard
schedule `fun s i ↦ emaFloorSafeguard m β M₀ f ℓ g i x₀ s`. -/
theorem emaFloorPathIter_eq_spsVarSafePathIter {n : ℕ} (m β M₀ : ℝ) (f : Fin n → H → ℝ)
    (ℓ : Fin n → ℝ) (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    emaFloorPathIter m β M₀ f ℓ g idx x₀ t =
      spsVarSafePathIter (fun s i ↦ emaFloorSafeguard m β M₀ f ℓ g i x₀ s) f ℓ g idx x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [emaFloorPathIter_succ, spsVarSafePathIter_succ, ih]

end EmaFloorDefs

section EmaFloorConvergence

/-- Uniform confinement of the floored EMA safeguard `emaFloorSafeguard`: whenever `m ≤ M₀`,
`0 ≤ β ≤ 1`, and every component `f i` is `G`-Lipschitz with `g i u ∈ hilbertSubdiff (f i) u`,
`m ≤ emaFloorSafeguard m β M₀ f ℓ g idx x₀ t ≤ max M₀ (G ^ 2)` for all `idx` and `t`. -/
theorem emaFloorSafeguard_mem_Icc {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} {m β M₀ G : ℝ} {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    (idx : ℕ → Fin n) (x₀ : H) (t : ℕ)
    (hmM₀ : m ≤ M₀) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u) :
    m ≤ emaFloorSafeguard m β M₀ f ℓ g idx x₀ t ∧
      emaFloorSafeguard m β M₀ f ℓ g idx x₀ t ≤ max M₀ (G ^ 2) := by
  set U := max M₀ (G ^ 2)
  have hmU : m ≤ U := le_trans hmM₀ (le_max_left _ _)
  have hGU : G ^ 2 ≤ U := le_max_right _ _
  induction t with
  | zero => exact ⟨hmM₀, le_max_left _ _⟩
  | succ t ih =>
    rw [emaFloorSafeguard_succ]
    refine ⟨le_max_left _ _, max_le hmU ?_⟩
    have hgt :
        ‖g (idx (t + 1)) (emaFloorPathIter m β M₀ f ℓ g idx x₀ (t + 1))‖ ^ 2 ≤ G ^ 2 :=
      norm_sq_le_of_mem_hilbertSubdiff_of_lip (hf_lip _) (hg _ _)
    calc
      β * emaFloorSafeguard m β M₀ f ℓ g idx x₀ t +
          (1 - β) * ‖g (idx (t + 1)) (emaFloorPathIter m β M₀ f ℓ g idx x₀ (t + 1))‖ ^ 2
          ≤ β * U + (1 - β) * U :=
            add_le_add (mul_le_mul_of_nonneg_left ih.2 hβ0)
              (mul_le_mul_of_nonneg_left (le_trans hgt hGU) (sub_nonneg.mpr hβ1))
      _ = U := by ring

/-- Cesàro suboptimality convergence guarantee for the floored EMA-safeguard method `emaFloorIter`
on an arbitrary real inner product space `H`: for `0 < m ≤ M₀`, `0 ≤ β < 1`, globally convex
`G`-Lipschitz components `f i` with lower bounds `ℓ i` and subgradients `g i`, i.i.d. uniform
draws `ξ`, horizon `0 < T`, and any reference point `xStar : H`,
`𝔼[f(x̄^T) - f(xStar)] ≤ √(max (G ^ 2) M₀) * ‖x₀ - xStar‖ / √T + √(max (G ^ 2) M₀ / m) * σ²`. -/
theorem integral_empiricalRisk_emaFloorIter_cesaro_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G m β M₀ : ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hm : 0 < m)
    (hmM₀ : m ≤ M₀)
    (hβ0 : 0 ≤ β)
    (hβ1 : β < 1)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ emaFloorIter m β M₀ f ℓ g ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ ≤
      Real.sqrt (max (G ^ 2) M₀) * ‖x₀ - xStar‖ / Real.sqrt T +
        Real.sqrt (max (G ^ 2) M₀ / m) * spsVariance f ℓ xStar := by
  let M : ℕ → (ℕ → Fin n) → ℝ := fun t idx ↦ emaFloorSafeguard m β M₀ f ℓ g idx x₀ t
  have hmM : m ≤ max (G ^ 2) M₀ := le_trans hmM₀ (le_max_right _ _)
  have hM_nonant : ∀ t idx₁ idx₂, (∀ s ≤ t, idx₁ s = idx₂ s) → M t idx₁ = M t idx₂ :=
    fun t idx₁ idx₂ h ↦ emaFloorSafeguard_nonant m β M₀ f ℓ g x₀ h
  have hM_ae : ∀ t, ∀ᵐ ω ∂μ,
      m ≤ M t (fun s ↦ ξ s ω) ∧ M t (fun s ↦ ξ s ω) ≤ max (G ^ 2) M₀ := fun t ↦
    Filter.Eventually.of_forall fun ω ↦ by
      have hmem := emaFloorSafeguard_mem_Icc (ℓ := ℓ) (fun s ↦ ξ s ω) x₀ t hmM₀ hβ0 hβ1.le
        hf_lip hg
      rw [max_comm M₀ (G ^ 2)] at hmem
      exact hmem
  have heq : ∀ t ω, emaFloorIter m β M₀ f ℓ g ξ x₀ t ω = spsVarSafeIter M f ℓ g ξ x₀ t ω :=
    fun t ω ↦ emaFloorPathIter_eq_spsVarSafePathIter m β M₀ f ℓ g (fun s ↦ ξ s ω) x₀ t
  simp_rw [heq]
  have hbound := integral_empiricalRisk_spsVarSafeIter_cesaro_le (M := M) (m := m)
    (M_max := max (G ^ 2) M₀) (xStar := xStar) x₀ hf_conv hf_lip hℓ hg hm hmM hM_nonant hM_ae
    hξ_meas hξ_indep hξ_unif hT
  rwa [max_eq_right (le_max_left (G ^ 2) M₀)] at hbound

/-- Existential subgradient convergence on `EuclideanSpace ℝ (Fin d)` for `emaFloorIter`. -/
theorem exists_subgrad_euclidean_emaFloorIter_cesaro_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {ℓ : Fin n → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {G m β M₀ : ℝ} {ξ : ℕ → Ω → Fin n}
    (x₀ : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hm : 0 < m)
    (hmM₀ : m ≤ M₀)
    (hβ0 : 0 ≤ β)
    (hβ1 : β < 1)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∃ g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ i u, g i u ∈ hilbertSubdiff (f i) u) ∧
        ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ emaFloorIter m β M₀ f ℓ g ξ x₀ t ω) T) -
            empiricalRisk f xStar) ∂μ ≤
          Real.sqrt (max (G ^ 2) M₀) * ‖x₀ - xStar‖ / Real.sqrt T +
            Real.sqrt (max (G ^ 2) M₀ / m) * spsVariance f ℓ xStar := by
  obtain ⟨g, hg⟩ := exists_hilbertSubdiff_selection hf_conv
  exact ⟨g, hg, integral_empiricalRisk_emaFloorIter_cesaro_le x₀ hf_conv hf_lip hℓ hg hm hmM₀
    hβ0 hβ1 hξ_meas hξ_indep hξ_unif hT⟩

end EmaFloorConvergence

end Papers.arxiv_2512_02342
