module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federica Ferrarese, "Control strategies for
   magnetized plasma: a polar coordinates framework", arXiv:2511.10214 (v2),
   https://arxiv.org/abs/2511.10214. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Box Interval Projection, Constrained Quadratic Minimization, and Empirical Plasma Moments

Provides the canonical projection `ℙ_{[-M, M]}` onto the admissible magnetic-field interval
`[-M, M]` via Mathlib's `Set.projIcc`, proves that `boxProj M hM (-C / A)` is the unique global
minimizer of a strictly convex quadratic `u ↦ (1 / 2) * A * u^2 + C * u + D` (`A > 0`) on
`Set.Icc (-M) M`, and formalizes the empirical cell moments and macroscopic boundary thermal and
central electric energies of Section 2 and Section 4 of
F. Ferrarese, *Control strategies for magnetized plasma: a polar coordinates framework*,
`arXiv:2511.10214v2`.

## Main declarations

* `boxProj`: Projection `ℙ_{[-M, M]}(x)` onto `[-M, M]` backed by `Set.projIcc (-M) M`.
* `boxProj_tendsto`: Continuity of `boxProj M hM` along any convergent filter.
* `isMinOn_quadratic_boxProj`: Global optimality of `boxProj M hM (-C / A)` on `Set.Icc (-M) M`
  for `u ↦ (1 / 2) * A * u^2 + C * u + D` with `A > 0`.
* `unique_minimizer_quadratic_boxProj`: Uniqueness of the global minimizer on `Set.Icc (-M) M`.
* `cellMean` and `cellVariance`: Empirical cell mean (`eq:mean_quantities`) and variance
  (`eq:m_sigma`).
* `boundaryDensity`, `boundaryMeanVel`, `boundaryThermalEnergy`, `centralElectricEnergy`:
  Macroscopic diagnostic functionals (`eq:energy`, `eq:mass_boundary`, `eq:electric_energy`).

## Source correspondence

* `ℙ_{[-M, M]}` (`book_chapter_plasmi.tex:318, 331, 381, 393`): `boxProj`,
  `isMinOn_quadratic_boxProj`, `unique_minimizer_quadratic_boxProj`.
* `eq:mean_quantities` (`book_chapter_plasmi.tex:303-308`): `cellMean`.
* `eq:energy`, `eq:mass_boundary`, `eq:electric_energy` (`book_chapter_plasmi.tex:439-453`):
  `boundaryDensity`, `boundaryMeanVel`, `boundaryThermalEnergy`, `centralElectricEnergy`.
-/

public section

namespace Papers.arxiv_2511_10214

/-- Orthogonal projection `ℙ_{[-M, M]}(x)` onto the admissible control interval `[-M, M]`
defined via Mathlib's `Set.projIcc`. -/
noncomputable def boxProj (M : ℝ) (hM : 0 ≤ M) (x : ℝ) : ℝ :=
  (Set.projIcc (-M) M (by linarith) x : ℝ)

theorem boxProj_def (M : ℝ) (hM : 0 ≤ M) (x : ℝ) :
    boxProj M hM x = (Set.projIcc (-M) M (by linarith) x : ℝ) := by
  rfl

/-- Clamping representation `ℙ_{[-M, M]}(x) = max (-M) (min M x)`. -/
theorem boxProj_eq_max_min (M : ℝ) (hM : 0 ≤ M) (x : ℝ) :
    boxProj M hM x = max (-M) (min M x) :=
  Set.coe_projIcc (-M) M (by linarith) x

theorem boxProj_mem_Icc (M : ℝ) (hM : 0 ≤ M) (x : ℝ) :
    boxProj M hM x ∈ Set.Icc (-M) M :=
  (Set.projIcc (-M) M (by linarith) x).property

@[simp]
theorem boxProj_of_mem {M : ℝ} (hM : 0 ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-M) M) :
    boxProj M hM x = x := by
  simp [boxProj, Set.projIcc_of_mem (by linarith : -M ≤ M) hx]

@[simp]
theorem boxProj_of_le_left {M : ℝ} (hM : 0 ≤ M) {x : ℝ} (hx : x ≤ -M) :
    boxProj M hM x = -M := by
  simp [boxProj, Set.projIcc_of_le_left (by linarith : -M ≤ M) hx]

@[simp]
theorem boxProj_of_right_le {M : ℝ} (hM : 0 ≤ M) {x : ℝ} (hx : M ≤ x) :
    boxProj M hM x = M := by
  simp [boxProj, Set.projIcc_of_right_le (by linarith : -M ≤ M) hx]

/-- Continuity of `boxProj M hM`. -/
theorem continuous_boxProj (M : ℝ) (hM : 0 ≤ M) : Continuous (boxProj M hM) :=
  continuous_subtype_val.comp continuous_projIcc

/-- 1-Lipschitz non-expansiveness of `boxProj M hM`. -/
theorem lipschitzWith_boxProj (M : ℝ) (hM : 0 ≤ M) : LipschitzWith 1 (boxProj M hM) :=
  LipschitzWith.projIcc (by linarith)

/-- Limit preservation under `boxProj M hM` along any convergent filter. -/
theorem boxProj_tendsto {α : Type*} {l : Filter α} {f : α → ℝ} {y : ℝ}
    (M : ℝ) (hM : 0 ≤ M) (hf : Filter.Tendsto f l (nhds y)) :
    Filter.Tendsto (fun a ↦ boxProj M hM (f a)) l (nhds (boxProj M hM y)) :=
  ((continuous_boxProj M hM).tendsto y).comp hf

/-- Nearest-point distance inequality on `[-M, M]`: for every `u ∈ [-M, M]` and `u* ∈ ℝ`,
`(ℙ_{[-M, M]}(u*) - u*)^2 ≤ (u - u*)^2`. -/
theorem boxProj_sub_sq_le {M : ℝ} (hM : 0 ≤ M) (uStar : ℝ) {u : ℝ} (hu : u ∈ Set.Icc (-M) M) :
    (boxProj M hM uStar - uStar) ^ 2 ≤ (u - uStar) ^ 2 := by
  rcases Set.mem_Icc.mp hu with ⟨hu_lo, hu_hi⟩
  rcases le_total uStar (-M) with hle | hge
  · rw [boxProj_of_le_left hM hle]
    nlinarith
  · rcases le_total M uStar with hgeM | hleM
    · rw [boxProj_of_right_le hM hgeM]
      nlinarith
    · rw [boxProj_of_mem hM ⟨hge, hleM⟩]
      simp [sq_nonneg]

/-- Strictly convex 1D quadratic minimization on `[-M, M]`:
for `A > 0` and `M ≥ 0`, `u_opt = ℙ_{[-M, M]}(-C / A)` minimizes
`q(u) = (1 / 2) * A * u^2 + C * u + D` globally over `u ∈ Set.Icc (-M) M`. -/
theorem isMinOn_quadratic_boxProj {A C D M : ℝ} (hA : 0 < A) (hM : 0 ≤ M) :
    IsMinOn (fun u ↦ (1 / 2) * A * u ^ 2 + C * u + D) (Set.Icc (-M) M)
      (boxProj M hM (-C / A)) := by
  intro u hu
  have hA_ne : A ≠ 0 := hA.ne'
  have h_diff :
      ((1 / 2) * A * u ^ 2 + C * u + D) -
        ((1 / 2) * A * (boxProj M hM (-C / A)) ^ 2 + C * boxProj M hM (-C / A) + D) =
      (1 / 2) * A * ((u - (-C / A)) ^ 2 - (boxProj M hM (-C / A) - (-C / A)) ^ 2) := by
    field_simp [hA_ne]
    ring
  have h_sq := boxProj_sub_sq_le hM (-C / A) hu
  have h_pos : 0 ≤ (1 / 2) * A * ((u - (-C / A)) ^ 2 - (boxProj M hM (-C / A) - (-C / A)) ^ 2) := by
    have : 0 ≤ (u - (-C / A)) ^ 2 - (boxProj M hM (-C / A) - (-C / A)) ^ 2 :=
      sub_nonneg.mpr h_sq
    positivity
  exact sub_nonneg.mp (h_diff ▸ h_pos)

/-- Uniqueness of the global minimizer on `[-M, M]` for a strictly convex 1D quadratic
`q(u) = (1 / 2) * A * u^2 + C * u + D` (`A > 0`). -/
theorem unique_minimizer_quadratic_boxProj {A C D M u : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    (hu : u ∈ Set.Icc (-M) M)
    (hmin : ∀ v ∈ Set.Icc (-M) M,
      (1 / 2) * A * u ^ 2 + C * u + D ≤ (1 / 2) * A * v ^ 2 + C * v + D) :
    u = boxProj M hM (-C / A) := by
  let p := boxProj M hM (-C / A)
  have hp : p ∈ Set.Icc (-M) M := boxProj_mem_Icc M hM (-C / A)
  have h_le1 := hmin p hp
  have h_le2 := isMinOn_quadratic_boxProj (C := C) (D := D) hA hM hu
  have h_eq : (1 / 2) * A * u ^ 2 + C * u + D = (1 / 2) * A * p ^ 2 + C * p + D :=
    le_antisymm h_le1 h_le2
  rcases Set.mem_Icc.mp hu with ⟨hu_lo, hu_hi⟩
  rcases le_total (-C / A) (-M) with hle | hge
  · have hp_eq : p = -M := boxProj_of_le_left hM hle
    have h_id : ((1 / 2) * A * u ^ 2 + C * u + D) - ((1 / 2) * A * (-M) ^ 2 + C * (-M) + D) =
        (u + M) * ((1 / 2) * A * (u - M) + C) := by ring
    have hC_ge : A * M ≤ C := by
      have : -C ≤ -M * A := (div_le_iff₀ hA).mp hle
      linarith
    have h_prod : (u + M) * ((1 / 2) * A * (u - M) + C) = 0 := by
      rw [← h_id, ← hp_eq, h_eq, sub_self]
    rcases mul_eq_zero.mp h_prod with h1 | h2
    · linarith
    · nlinarith
  · rcases le_total M (-C / A) with hgeM | hleM
    · have hp_eq : p = M := boxProj_of_right_le hM hgeM
      have h_id : ((1 / 2) * A * u ^ 2 + C * u + D) - ((1 / 2) * A * M ^ 2 + C * M + D) =
          (u - M) * ((1 / 2) * A * (u + M) + C) := by ring
      have hC_le : C ≤ -A * M := by
        have : M * A ≤ -C := (le_div_iff₀ hA).mp hgeM
        linarith
      have h_prod : (u - M) * ((1 / 2) * A * (u + M) + C) = 0 := by
        rw [← h_id, ← hp_eq, h_eq, sub_self]
      rcases mul_eq_zero.mp h_prod with h1 | h2
      · linarith
      · nlinarith
    · have hp_eq : p = -C / A := boxProj_of_mem hM ⟨hge, hleM⟩
      have hA_ne : A ≠ 0 := hA.ne'
      have h_id :
          ((1 / 2) * A * u ^ 2 + C * u + D) - ((1 / 2) * A * (-C / A) ^ 2 + C * (-C / A) + D) =
          (1 / 2) * A * (u - (-C / A)) ^ 2 := by
        field_simp [hA_ne]
        ring
      have h_sq0 : (1 / 2) * A * (u - (-C / A)) ^ 2 = 0 := by
        rw [← h_id, ← hp_eq, h_eq, sub_self]
      have hu_eq : u - (-C / A) = 0 := by
        have : (u - (-C / A)) ^ 2 = 0 := by
          rcases mul_eq_zero.mp h_sq0 with h0 | hsq
          · linarith
          · exact hsq
        exact sq_eq_zero_iff.mp this
      linarith

/-- Empirical cell average `(1 / |S|) ∑_{i ∈ S} x i` (`eq:mean_quantities`).
Returns `0` when `S` is empty. -/
noncomputable def cellMean {ι : Type*} (S : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ S, x i) / (S.card : ℝ)

theorem cellMean_def {ι : Type*} (S : Finset ι) (x : ι → ℝ) :
    cellMean S x = (∑ i ∈ S, x i) / (S.card : ℝ) := by
  rfl

/-- Empirical cell variance `(1 / |S|) ∑_{i ∈ S} (x i - mean)^2` (`eq:m_sigma`). -/
noncomputable def cellVariance {ι : Type*} (S : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ S, (x i - cellMean S x) ^ 2) / (S.card : ℝ)

theorem cellVariance_nonneg {ι : Type*} (S : Finset ι) (x : ι → ℝ) :
    0 ≤ cellVariance S x := by
  unfold cellVariance
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Boundary macroscopic particle density `ρ_b^n` (`eq:mass_boundary`). -/
noncomputable def boundaryDensity {ι : Type*} (particles : Finset ι) (inBoundary : ι → Bool)
    (N : ℕ) (volB : ℝ) : ℝ :=
  ((particles.filter (fun m ↦ inBoundary m)).card : ℝ) / ((N : ℝ) * volB)

theorem boundaryDensity_nonneg {ι : Type*} (particles : Finset ι) (inBoundary : ι → Bool)
    (N : ℕ) {volB : ℝ} (hvol : 0 ≤ volB) :
    0 ≤ boundaryDensity particles inBoundary N volB := by
  unfold boundaryDensity
  positivity

/-- Boundary macroscopic mean velocity `U_b^n` (`eq:mass_boundary`). -/
noncomputable def boundaryMeanVel {ι : Type*} (particles : Finset ι) (inBoundary : ι → Bool)
    (vel : ι → ℝ × ℝ) (N : ℕ) (volB ρb : ℝ) : ℝ × ℝ :=
  let S := particles.filter (fun m ↦ inBoundary m)
  let c := 1 / ((N : ℝ) * volB * ρb)
  (c * ∑ m ∈ S, (vel m).1, c * ∑ m ∈ S, (vel m).2)

/-- Boundary thermal energy `ℰ_b^n` (`eq:energy`). -/
noncomputable def boundaryThermalEnergy {ι : Type*} (particles : Finset ι) (inBoundary : ι → Bool)
    (vel : ι → ℝ × ℝ) (Ub : ℝ × ℝ) (N : ℕ) (volB : ℝ) : ℝ :=
  let S := particles.filter (fun m ↦ inBoundary m)
  (∑ m ∈ S, (((vel m).1 - Ub.1) ^ 2 + ((vel m).2 - Ub.2) ^ 2)) / (2 * (N : ℝ) * volB)

theorem boundaryThermalEnergy_nonneg {ι : Type*} (particles : Finset ι) (inBoundary : ι → Bool)
    (vel : ι → ℝ × ℝ) (Ub : ℝ × ℝ) (N : ℕ) {volB : ℝ} (hvol : 0 ≤ volB) :
    0 ≤ boundaryThermalEnergy particles inBoundary vel Ub N volB := by
  unfold boundaryThermalEnergy
  have hsum : 0 ≤ ∑ m ∈ particles.filter (fun m ↦ inBoundary m),
      (((vel m).1 - Ub.1) ^ 2 + ((vel m).2 - Ub.2) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  positivity

/-- Central self-induced electric energy `ℰ_{el}^n` (`eq:electric_energy`). -/
noncomputable def centralElectricEnergy {ι : Type*} (particles : Finset ι) (inCenter : ι → Bool)
    (E : ι → ℝ × ℝ) (N : ℕ) (volC : ℝ) : ℝ :=
  let S := particles.filter (fun m ↦ inCenter m)
  (∑ m ∈ S, ((E m).1 ^ 2 + (E m).2 ^ 2)) / (2 * (N : ℝ) * volC)

theorem centralElectricEnergy_nonneg {ι : Type*} (particles : Finset ι) (inCenter : ι → Bool)
    (E : ι → ℝ × ℝ) (N : ℕ) {volC : ℝ} (hvol : 0 ≤ volC) :
    0 ≤ centralElectricEnergy particles inCenter E N volC := by
  unfold centralElectricEnergy
  have hsum : 0 ≤ ∑ m ∈ particles.filter (fun m ↦ inCenter m), ((E m).1 ^ 2 + (E m).2 ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  positivity

attribute [nolint defsWithUnderscore]
  boxProj cellMean cellVariance boundaryDensity boundaryMeanVel
  boundaryThermalEnergy centralElectricEnergy

end Papers.arxiv_2511_10214
end
