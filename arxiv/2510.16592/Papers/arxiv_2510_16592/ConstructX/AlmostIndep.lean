module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Sauermann, Zixuan Xu, "Improved lower
   bound for hypercube edge slicing", arXiv:2510.16592, https://arxiv.org/abs/2510.16592.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16592.ConstructX.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost-Independence and Activated Non-Near-Bad Bounds

This module formalizes the second half of the Section 5.2 analysis from Sauermann and Xu
("Improved lower bound for hypercube edge slicing", `arXiv:2510.16592`) in Lean with standard
axioms: the almost-independence estimate for `IsBad` and `eventE1`, the bound on activated
indices that are not near bad, and the resulting expected-count bound for close, activated,
non-near-bad indices.

## Main declarations

* `prob_isBad_and_eventE1_le`: joint anti-concentration bound
  `P(IsBad m V lam α i ∧ α ∈ eventE1 m V lam j t) ≤ 40000 * t * log m / (ρ₀(m)^2 * √(S_j))`
  for `i ≠ j` with `|⟨v_i, v_j⟩| ≤ 9 / 10` and `1 ≤ t`.
* `prob_isActivated_and_not_isNearBad_le`: upper bound
  `P(IsActivated m V lam α j ∧ ¬ IsNearBad m V lam α j) ≤`
  `120000 * (ρ₁(m)^2 / ρ₀(m)^2) * log m * √(S_j)` under `prodUnifMeasure (Fin ℓ)`.
* `prob_isActivated_and_not_isNearBad_pairProdUnif_le`: the corresponding bound under
  `pairProdUnif ℓ`.
* `prob_isActivated_not_isNearBad_isClose_le`: single-index bound for close, activated, and
  non-near-bad indices via `min` and the geometric mean of the two activation bounds.
* `expected_isActivated_not_isNearBad_isClose_le`: expected-count bound
  `10^5 * ρ₁(m) * ℓ * (log m)^(3/2) / ρ₀(m)^(3/2)` for close, activated, non-near-bad indices.

## Source correspondence

* Almost-independence of `i` bad and `ℰ₁(j, t)` (`lem:almost-indep` in `main.tex`):
  `prob_isBad_and_eventE1_le`.
* Activated and not near bad (`lem:activated-not-near-bad` in `main.tex`):
  `prob_isActivated_and_not_isNearBad_le`, `prob_isActivated_and_not_isNearBad_pairProdUnif_le`.
* Expected close, activated, not near bad count (`cor:not-near-bad-in-F` in `main.tex`):
  `prob_isActivated_not_isNearBad_isClose_le`, `expected_isActivated_not_isNearBad_isClose_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_16592

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

/-! ### Measure-Theoretic and Geometric Helpers -/

section Helpers

private lemma log_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) : 0 < Real.log (m : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < m))

private lemma prod_real_le_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) {g : α → ℝ} (hg : Integrable g μ)
    (hslice : ∀ a : α, ν.real {b : β | (a, b) ∈ S} ≤ g a) :
    (μ.prod ν).real S ≤ ∫ a : α, g a ∂μ := by
  have hS_int : Integrable (S.indicator (1 : α × β → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hS
  have hslice_eq : ∀ a : α,
      ∫ b : β, S.indicator (1 : α × β → ℝ) (a, b) ∂ν = ν.real {b : β | (a, b) ∈ S} := fun a ↦ by
    have hmeas : MeasurableSet {b : β | (a, b) ∈ S} :=
      hS.preimage (measurable_const.prodMk measurable_id)
    have hind : ∀ b : β,
        S.indicator (1 : α × β → ℝ) (a, b) =
          {b : β | (a, b) ∈ S}.indicator (1 : β → ℝ) b := fun b ↦ by
      by_cases hmem : (a, b) ∈ S <;> simp [hmem]
    rw [integral_congr_ae (ae_of_all _ hind), integral_indicator_one hmeas]
  have hint_slice : Integrable (fun a : α ↦ ν.real {b : β | (a, b) ∈ S}) μ :=
    hS_int.integral_prod_left.congr (ae_of_all _ hslice_eq)
  rw [← integral_indicator_one hS, integral_prod _ hS_int]
  calc ∫ a : α, ∫ b : β, S.indicator (1 : α × β → ℝ) (a, b) ∂ν ∂μ
      = ∫ a : α, ν.real {b : β | (a, b) ∈ S} ∂μ :=
        integral_congr_ae (ae_of_all _ hslice_eq)
    _ ≤ ∫ a : α, g a ∂μ := integral_mono hint_slice hg hslice

private lemma unifIcc_prod_abs_add_mul_sub_le (A u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (unifIccMeasure.prod unifIccMeasure).real {p : ℝ × ℝ | |p.1 + A * p.2 - u| ≤ r} ≤ r := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 + A * p.2 - u| ≤ r}
  have hS : MeasurableSet S :=
    (isClosed_le ((continuous_fst.add (continuous_const.mul continuous_snd)).sub
      continuous_const).abs continuous_const).measurableSet
  have hS_int : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (unifIccMeasure.prod unifIccMeasure) :=
    (integrable_const (1 : ℝ)).indicator hS
  have hslice : ∀ y : ℝ,
      ∫ x : ℝ, S.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂unifIccMeasure ≤ r := fun y ↦ by
    have hxy_meas : MeasurableSet {x : ℝ | (x, y) ∈ S} :=
      hS.preimage (measurable_id.prodMk measurable_const)
    have hind : ∀ x : ℝ,
        S.indicator (1 : ℝ × ℝ → ℝ) (x, y) =
          {x : ℝ | (x, y) ∈ S}.indicator (1 : ℝ → ℝ) x := fun x ↦ by
      by_cases hmem : (x, y) ∈ S <;> simp [hmem]
    have heq : {x : ℝ | (x, y) ∈ S} = {x : ℝ | |x - (u - A * y)| ≤ r} := by
      ext x; simp only [S, Set.mem_ofPred_eq]
      rw [show x - (u - A * y) = x + A * y - u by ring]
    rw [integral_congr_ae (ae_of_all _ hind), integral_indicator_one hxy_meas, heq]
    exact unifIccMeasure_real_abs_sub_le_le (u - A * y) hr
  rw [← integral_indicator_one hS, integral_prod_symm _ hS_int]
  calc ∫ y : ℝ, ∫ x : ℝ, S.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂unifIccMeasure ∂unifIccMeasure
      ≤ ∫ _y : ℝ, r ∂unifIccMeasure :=
        integral_mono hS_int.integral_prod_right (integrable_const r) hslice
    _ = r := by simp

private lemma sum_geometric_half_le (n : ℕ) :
    ∑ h ∈ Finset.range n, (1 / 2 : ℝ) ^ h ≤ 2 := by
  have hid : ∑ h ∈ Finset.range n, (1 / 2 : ℝ) ^ h = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hid]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

end Helpers

/-! ### Almost-Independence of `IsBad` and `eventE1` -/

section AlmostIndep

private noncomputable def refreshPair {ℓ : ℕ} (i j : Fin ℓ)
    (w : (Fin ℓ → ℝ) × (ℝ × ℝ)) : Fin ℓ → ℝ :=
  Function.update (Function.update w.1 i w.2.1) j w.2.2

private lemma dot_refreshPair_i {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} (hm : 2 ≤ m)
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ)
    {i j : Fin ℓ} (hij : i ≠ j) (α : Fin ℓ → ℝ) (x y : ℝ) :
    ∑ r : Fin m, X0 m V (refreshPair i j (α, (x, y))) r * V i r - lam i =
      rho0 m * (x + (∑ r : Fin m, V i r * V j r) * y -
        (lam i / rho0 m - ∑ k ∈ (Finset.univ.erase j).erase i,
          α k * ∑ r : Fin m, V k r * V i r)) := by
  have hrho_ne : rho0 m ≠ 0 := (rho0_pos hm).ne'
  rw [X0_dot_eq]
  let sRest : Finset (Fin ℓ) := (Finset.univ.erase j).erase i
  let f : Fin ℓ → ℝ := fun k ↦
    refreshPair i j (α, (x, y)) k * ∑ r : Fin m, V k r * V i r
  have hj_mem : j ∈ (Finset.univ : Finset (Fin ℓ)) := Finset.mem_univ j
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hsplit : ∑ k : Fin ℓ, f k = f j + (f i + ∑ k ∈ sRest, f k) := by
    rw [← Finset.add_sum_erase Finset.univ f hj_mem,
      ← Finset.add_sum_erase (Finset.univ.erase j) f hi_mem]
  have hfj : f j = y * ∑ r : Fin m, V i r * V j r := by
    dsimp only [f, refreshPair]
    rw [Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hfi : f i = x := by
    dsimp only [f, refreshPair]
    rw [Function.update_of_ne hij, Function.update_self]
    have hii : ∑ r : Fin m, V i r * V i r = 1 := by
      simp_rw [← sq]; exact hrow i
    rw [hii, mul_one]
  have hrest : ∑ k ∈ sRest, f k =
      ∑ k ∈ sRest, α k * ∑ r : Fin m, V k r * V i r := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    dsimp only [f, refreshPair]
    rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  change rho0 m * ∑ k : Fin ℓ, f k - lam i = _
  rw [hsplit, hfj, hfi, hrest]
  field_simp
  ring

private lemma dot_refreshPair_j {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} (hm : 2 ≤ m)
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ)
    {i j : Fin ℓ} (hij : i ≠ j) (α : Fin ℓ → ℝ) (x y : ℝ) :
    ∑ r : Fin m, X0 m V (refreshPair i j (α, (x, y))) r * V j r - lam j =
      rho0 m * (y + (∑ r : Fin m, V i r * V j r) * x -
        (lam j / rho0 m - ∑ k ∈ (Finset.univ.erase j).erase i,
          α k * ∑ r : Fin m, V k r * V j r)) := by
  have hrho_ne : rho0 m ≠ 0 := (rho0_pos hm).ne'
  rw [X0_dot_eq]
  let sRest : Finset (Fin ℓ) := (Finset.univ.erase j).erase i
  let f : Fin ℓ → ℝ := fun k ↦
    refreshPair i j (α, (x, y)) k * ∑ r : Fin m, V k r * V j r
  have hj_mem : j ∈ (Finset.univ : Finset (Fin ℓ)) := Finset.mem_univ j
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hsplit : ∑ k : Fin ℓ, f k = f j + (f i + ∑ k ∈ sRest, f k) := by
    rw [← Finset.add_sum_erase Finset.univ f hj_mem,
      ← Finset.add_sum_erase (Finset.univ.erase j) f hi_mem]
  have hfj : f j = y := by
    dsimp only [f, refreshPair]
    rw [Function.update_self]
    have hjj : ∑ r : Fin m, V j r * V j r = 1 := by
      simp_rw [← sq]; exact hrow j
    rw [hjj, mul_one]
  have hfi : f i = x * ∑ r : Fin m, V i r * V j r := by
    dsimp only [f, refreshPair]
    rw [Function.update_of_ne hij, Function.update_self]
  have hrest : ∑ k ∈ sRest, f k =
      ∑ k ∈ sRest, α k * ∑ r : Fin m, V k r * V j r := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    dsimp only [f, refreshPair]
    rw [Function.update_of_ne hkj, Function.update_of_ne hki]
  change rho0 m * ∑ k : Fin ℓ, f k - lam j = _
  rw [hsplit, hfj, hfi, hrest]
  field_simp
  ring

private lemma prob_refreshPair_slice_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} (hm : 2 ≤ m)
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ) {i j : Fin ℓ}
    (hij : i ≠ j) (hA : |∑ r : Fin m, V i r * V j r| ≤ 9 / 10) {t : ℝ} (ht : 1 ≤ t)
    (α : Fin ℓ → ℝ) :
    (unifIccMeasure.prod unifIccMeasure).real
        {p : ℝ × ℝ |
          IsBad m V lam (refreshPair i j (α, p)) i ∧
            refreshPair i j (α, p) ∈ eventE1 m V lam j t} ≤
      2000 * t * Real.log m / rho0 m ^ 2 := by
  have hlog_pos : 0 < Real.log (m : ℝ) := log_pos_of_two_le hm
  have hrho : 0 < rho0 m := rho0_pos hm
  let A : ℝ := ∑ r : Fin m, V i r * V j r
  let sRest : Finset (Fin ℓ) := (Finset.univ.erase j).erase i
  let u₁ : ℝ := lam i / rho0 m - ∑ k ∈ sRest, α k * ∑ r : Fin m, V k r * V i r
  let u₂ : ℝ := lam j / rho0 m - ∑ k ∈ sRest, α k * ∑ r : Fin m, V k r * V j r
  let r₁ : ℝ := 10 * Real.sqrt (Real.log m) / rho0 m
  let r₂ : ℝ := 10 * t * Real.sqrt (Real.log m) / rho0 m
  have hset : {p : ℝ × ℝ |
        IsBad m V lam (refreshPair i j (α, p)) i ∧
          refreshPair i j (α, p) ∈ eventE1 m V lam j t} =
      {p : ℝ × ℝ | |p.1 + A * p.2 - u₁| ≤ r₁ ∧ |p.2 + A * p.1 - u₂| ≤ r₂} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, isBad_iff, mem_eventE1_iff]
    rw [dot_refreshPair_i hm hrow lam hij α x y, dot_refreshPair_j hm hrow lam hij α x y,
      abs_mul, abs_mul, abs_of_pos hrho, mul_comm (rho0 m), mul_comm (rho0 m),
      ← le_div_iff₀ hrho, ← le_div_iff₀ hrho]
  have hr₁ : 0 ≤ r₁ := by positivity
  have hr₁₂ : r₁ ≤ r₂ := by
    dsimp only [r₁, r₂]
    refine div_le_div_of_nonneg_right ?_ hrho.le
    nlinarith [Real.sqrt_nonneg (Real.log m)]
  rw [hset]
  refine (unifIcc_two_var_linear_box_le hA hr₁ hr₁₂ u₁ u₂).trans_eq ?_
  dsimp only [r₁, r₂]
  rw [show 20 * (10 * t * Real.sqrt (Real.log m) / rho0 m) *
        (10 * Real.sqrt (Real.log m) / rho0 m) =
      2000 * t * (Real.sqrt (Real.log m)) ^ 2 / rho0 m ^ 2 by ring,
    Real.sq_sqrt hlog_pos.le]

private lemma SVal_sub_split {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) {i j : Fin ℓ} (hij : i ≠ j) :
    ∑ k ∈ (Finset.univ.erase j).erase i, (∑ r : Fin m, V k r * V j r) ^ 2 =
      SVal V j - 1 - (∑ r : Fin m, V i r * V j r) ^ 2 := by
  let sRest : Finset (Fin ℓ) := (Finset.univ.erase j).erase i
  let g : Fin ℓ → ℝ := fun k ↦ (∑ r : Fin m, V k r * V j r) ^ 2
  have hj_mem : j ∈ (Finset.univ : Finset (Fin ℓ)) := Finset.mem_univ j
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hSVal_eq : SVal V j = ∑ k : Fin ℓ, g k := by
    rw [SVal_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hsplit : ∑ k : Fin ℓ, g k = g j + (g i + ∑ k ∈ sRest, g k) := by
    rw [← Finset.add_sum_erase Finset.univ g hj_mem,
      ← Finset.add_sum_erase (Finset.univ.erase j) g hi_mem]
  have hgj : g j = 1 := by
    dsimp only [g]
    have hjj : ∑ r : Fin m, V j r * V j r = 1 := by simp_rw [← sq]; exact hrow j
    rw [hjj, one_pow]
  rw [hSVal_eq, hsplit, hgj]
  dsimp only [g, sRest]
  linarith

/-- Almost-independence bound for `i` being bad and `j` satisfying `eventE1`:
when `2 ≤ m`, `i ≠ j`, `|⟨v_i, v_j⟩| ≤ 9 / 10`, and `1 ≤ t`,
`(prodUnifMeasure (Fin ℓ)).real {α | IsBad m V lam α i ∧ α ∈ eventE1 m V lam j t} ≤`
`40000 * t * Real.log m / (rho0 m ^ 2 * Real.sqrt (SVal V j))`. -/
theorem prob_isBad_and_eventE1_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ} (hm : 2 ≤ m)
    (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ) {i j : Fin ℓ}
    (hij : i ≠ j) (hA : |∑ r : Fin m, V i r * V j r| ≤ 9 / 10) {t : ℝ} (ht : 1 ≤ t) :
    (prodUnifMeasure (Fin ℓ)).real
        {α : Fin ℓ → ℝ | IsBad m V lam α i ∧ α ∈ eventE1 m V lam j t} ≤
      40000 * t * Real.log m / (rho0 m ^ 2 * Real.sqrt (SVal V j)) := by
  have hlog_pos : 0 < Real.log (m : ℝ) := log_pos_of_two_le hm
  have hrho : 0 < rho0 m := rho0_pos hm
  have hS1 : 1 ≤ SVal V j := one_le_SVal (hrow j)
  have hsqrtS_pos : 0 < Real.sqrt (SVal V j) := Real.sqrt_pos.mpr (by linarith)
  let E : Set (Fin ℓ → ℝ) := {α | IsBad m V lam α i ∧ α ∈ eventE1 m V lam j t}
  have hE_meas : MeasurableSet E :=
    (measurableSet_isBad m V lam i).inter (measurableSet_eventE1 m V lam j t)
  let μprod : Measure ((Fin ℓ → ℝ) × (ℝ × ℝ)) :=
    (prodUnifMeasure (Fin ℓ)).prod (unifIccMeasure.prod unifIccMeasure)
  have hmp : MeasurePreserving (refreshPair i j) μprod (prodUnifMeasure (Fin ℓ)) :=
    measurePreserving_update_update_prodUnifMeasure hij
  have hpre_eq : (prodUnifMeasure (Fin ℓ)).real E = μprod.real (refreshPair i j ⁻¹' E) := by
    rw [measureReal_def, measureReal_def, hmp.measure_preimage hE_meas.nullMeasurableSet]
  rw [hpre_eq]
  by_cases hS : SVal V j ≤ 400
  · have hcond : μprod.real (refreshPair i j ⁻¹' E) ≤ 2000 * t * Real.log m / rho0 m ^ 2 := by
      calc μprod.real (refreshPair i j ⁻¹' E)
          ≤ ∫ _α : Fin ℓ → ℝ, 2000 * t * Real.log m / rho0 m ^ 2
              ∂prodUnifMeasure (Fin ℓ) :=
            prod_real_le_integral (hE_meas.preimage hmp.measurable) (integrable_const _)
              (prob_refreshPair_slice_le hm hrow lam hij hA ht)
        _ = 2000 * t * Real.log m / rho0 m ^ 2 := by simp
    have hsqrt_le : Real.sqrt (SVal V j) ≤ 20 := by
      rw [show (20 : ℝ) = Real.sqrt 400 by
        rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hS
    refine hcond.trans ?_
    calc 2000 * t * Real.log m / rho0 m ^ 2
        = 40000 * t * Real.log m / (rho0 m ^ 2 * 20) := by ring
      _ ≤ 40000 * t * Real.log m / (rho0 m ^ 2 * Real.sqrt (SVal V j)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsqrt_le (sq_nonneg _))
  · push Not at hS
    let A : ℝ := ∑ r : Fin m, V i r * V j r
    let sRest : Finset (Fin ℓ) := (Finset.univ.erase j).erase i
    let cRest : Fin ℓ → ℝ := fun k ↦ rho0 m * ∑ r : Fin m, V k r * V j r
    let Rα : ℝ := 10 * t * Real.sqrt (Real.log m) + 2 * rho0 m
    let Gα : Set (Fin ℓ → ℝ) := {α | |∑ k ∈ sRest, cRest k * α k - lam j| ≤ Rα}
    have hGα_meas : MeasurableSet Gα := by
      have hsum_meas : Measurable (fun α : Fin ℓ → ℝ ↦ ∑ k ∈ sRest, cRest k * α k) :=
        Finset.measurable_sum sRest fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
      exact measurableSet_le (continuous_abs.measurable.comp (hsum_meas.sub measurable_const))
        measurable_const
    let S₂ : Set ((Fin ℓ → ℝ) × (ℝ × ℝ)) := {w | w.1 ∈ Gα} ∩ (refreshPair i j ⁻¹' E)
    have hS₂_meas : MeasurableSet S₂ :=
      (hGα_meas.preimage measurable_fst).inter (hE_meas.preimage hmp.measurable)
    have hae_box : ∀ᵐ w ∂μprod, w.2.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ w.2.2 ∈ Set.Icc (-1 : ℝ) 1 := by
      have hae1 : ∀ᵐ p ∂(unifIccMeasure.prod unifIccMeasure), p.1 ∈ Set.Icc (-1 : ℝ) 1 :=
        measurePreserving_fst.quasiMeasurePreserving.ae ae_mem_Icc_unifIccMeasure
      have hae2 : ∀ᵐ p ∂(unifIccMeasure.prod unifIccMeasure), p.2 ∈ Set.Icc (-1 : ℝ) 1 :=
        measurePreserving_snd.quasiMeasurePreserving.ae ae_mem_Icc_unifIccMeasure
      exact measurePreserving_snd.quasiMeasurePreserving.ae (hae1.and hae2)
    have hS₂_ae : μprod.real (refreshPair i j ⁻¹' E) ≤ μprod.real S₂ := by
      have hmono : μprod (refreshPair i j ⁻¹' E) ≤ μprod S₂ := by
        refine measure_mono_ae ?_
        filter_upwards [hae_box] with w hw_box hw_mem
        refine ⟨?_, hw_mem⟩
        have he1 : refreshPair i j (w.1, w.2) ∈ eventE1 m V lam j t := hw_mem.2
        rw [mem_eventE1_iff, dot_refreshPair_j hm hrow lam hij w.1 w.2.1 w.2.2] at he1
        have hid : ∑ k ∈ sRest, cRest k * w.1 k - lam j =
            rho0 m * (w.2.2 + A * w.2.1 - (lam j / rho0 m -
              ∑ k ∈ sRest, w.1 k * ∑ r : Fin m, V k r * V j r)) -
              rho0 m * (w.2.2 + A * w.2.1) := by
          have hsum_eq : ∑ k ∈ sRest, cRest k * w.1 k =
              rho0 m * ∑ k ∈ sRest, w.1 k * ∑ r : Fin m, V k r * V j r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [cRest]; ring
          have hrho_ne : rho0 m ≠ 0 := hrho.ne'
          rw [hsum_eq]; field_simp; ring
        have hbox1 : |w.2.1| ≤ 1 := abs_le.mpr hw_box.1
        have hbox2 : |w.2.2| ≤ 1 := abs_le.mpr hw_box.2
        have hA1 : |A| ≤ 1 := hA.trans (by norm_num)
        have hxy : |w.2.2 + A * w.2.1| ≤ 2 := by
          calc |w.2.2 + A * w.2.1|
              ≤ |w.2.2| + |A * w.2.1| := abs_add_le _ _
            _ = |w.2.2| + |A| * |w.2.1| := by rw [abs_mul]
            _ ≤ 1 + 1 * 1 := by gcongr
            _ = 2 := by norm_num
        have hrem : |rho0 m * (w.2.2 + A * w.2.1)| ≤ 2 * rho0 m := by
          rw [abs_mul, abs_of_pos hrho]
          exact (mul_le_mul_of_nonneg_left hxy hrho.le).trans_eq (by ring)
        dsimp only [Gα, Set.mem_ofPred_eq, Rα]
        rw [hid]
        exact (abs_sub _ _).trans (by linarith)
      exact ENNReal.toReal_mono (measure_ne_top _ _) hmono
    have hAsq : A ^ 2 ≤ 1 := by
      rw [← sq_abs A]
      exact (pow_le_pow_left₀ (abs_nonneg A) (hA.trans (by norm_num)) 2).trans_eq (one_pow 2)
    have hcsq_eq : ∑ k ∈ sRest, cRest k ^ 2 = rho0 m ^ 2 * (SVal V j - 1 - A ^ 2) := by
      have hmul : ∑ k ∈ sRest, cRest k ^ 2 =
          rho0 m ^ 2 * ∑ k ∈ sRest, (∑ r : Fin m, V k r * V j r) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [cRest]; ring
      rw [hmul, SVal_sub_split hrow hij]
    have hS2_pos : 0 < SVal V j - 2 := by linarith
    have hcsq_ge : rho0 m ^ 2 * (SVal V j - 2) ≤ ∑ k ∈ sRest, cRest k ^ 2 := by
      rw [hcsq_eq]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have hcsq_pos : 0 < ∑ k ∈ sRest, cRest k ^ 2 := lt_of_lt_of_le (by positivity) hcsq_ge
    have hGα_bound : (prodUnifMeasure (Fin ℓ)).real Gα ≤
        2 * Real.sqrt 3 * Rα / (rho0 m * Real.sqrt (SVal V j - 2)) := by
      have hlo := prodUnifMeasure_weighted_sum_abs_sub_le_le sRest cRest hcsq_pos (lam j)
        (t := Rα) (by positivity)
      have hden_ge : rho0 m * Real.sqrt (SVal V j - 2) / Real.sqrt 3 ≤
          Real.sqrt ((∑ k ∈ sRest, cRest k ^ 2) / 3) := by
        rw [show rho0 m * Real.sqrt (SVal V j - 2) / Real.sqrt 3 =
            Real.sqrt (rho0 m ^ 2 * (SVal V j - 2) / 3) by
          rw [show rho0 m ^ 2 * (SVal V j - 2) / 3 = rho0 m ^ 2 * ((SVal V j - 2) / 3) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrho.le, Real.sqrt_div hS2_pos.le]; ring]
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hcsq_ge (by norm_num))
      calc (prodUnifMeasure (Fin ℓ)).real Gα
          ≤ 2 * Rα / Real.sqrt ((∑ k ∈ sRest, cRest k ^ 2) / 3) := hlo
        _ ≤ 2 * Rα / (rho0 m * Real.sqrt (SVal V j - 2) / Real.sqrt 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = 2 * Real.sqrt 3 * Rα / (rho0 m * Real.sqrt (SVal V j - 2)) := by field_simp
    by_cases hcase : rho0 m ≤ 10 * t * Real.sqrt (Real.log m)
    · have hRα_le : Rα ≤ 30 * t * Real.sqrt (Real.log m) := by dsimp only [Rα]; linarith
      have hsqrt_cmp : 60 * Real.sqrt 3 * Real.sqrt (SVal V j) ≤
          200 * Real.sqrt (SVal V j - 2) := by
        rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0),
          mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith),
          Real.sq_sqrt hS2_pos.le]
        linarith
      have hGα_le : (prodUnifMeasure (Fin ℓ)).real Gα ≤
          200 * t * Real.sqrt (Real.log m) / (rho0 m * Real.sqrt (SVal V j)) := by
        calc (prodUnifMeasure (Fin ℓ)).real Gα
            ≤ 2 * Real.sqrt 3 * (30 * t * Real.sqrt (Real.log m)) /
                (rho0 m * Real.sqrt (SVal V j - 2)) :=
              hGα_bound.trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hRα_le (by positivity)) (by positivity))
          _ = (60 * Real.sqrt 3) * t * Real.sqrt (Real.log m) /
                (rho0 m * Real.sqrt (SVal V j - 2)) := by ring
          _ ≤ 200 * t * Real.sqrt (Real.log m) / (rho0 m * Real.sqrt (SVal V j)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc (60 * Real.sqrt 3) * t * Real.sqrt (Real.log m) *
                    (rho0 m * Real.sqrt (SVal V j))
                  = (60 * Real.sqrt 3 * Real.sqrt (SVal V j)) *
                      (t * Real.sqrt (Real.log m) * rho0 m) := by ring
                _ ≤ (200 * Real.sqrt (SVal V j - 2)) *
                      (t * Real.sqrt (Real.log m) * rho0 m) :=
                    mul_le_mul_of_nonneg_right hsqrt_cmp (by positivity)
                _ = 200 * t * Real.sqrt (Real.log m) *
                      (rho0 m * Real.sqrt (SVal V j - 2)) := by ring
      let r₁ : ℝ := 10 * Real.sqrt (Real.log m) / rho0 m
      have hslice : ∀ α : Fin ℓ → ℝ,
          (unifIccMeasure.prod unifIccMeasure).real {p : ℝ × ℝ | (α, p) ∈ S₂} ≤
            Gα.indicator (fun _ ↦ r₁) α := fun α ↦ by
        by_cases hα : α ∈ Gα
        · rw [Set.indicator_of_mem hα]
          let u₁ : ℝ := lam i / rho0 m - ∑ k ∈ sRest, α k * ∑ r : Fin m, V k r * V i r
          have hsub : {p : ℝ × ℝ | (α, p) ∈ S₂} ⊆
              {p : ℝ × ℝ | |p.1 + A * p.2 - u₁| ≤ r₁} := fun ⟨x, y⟩ hmem ↦ by
            have hbad : IsBad m V lam (refreshPair i j (α, (x, y))) i := hmem.2.1
            rw [isBad_iff, dot_refreshPair_i hm hrow lam hij α x y, abs_mul,
              abs_of_pos hrho, mul_comm (rho0 m), ← le_div_iff₀ hrho] at hbad
            exact hbad
          exact (measureReal_mono hsub (measure_ne_top _ _)).trans
            (unifIcc_prod_abs_add_mul_sub_le A u₁ (by positivity))
        · have hempty : {p : ℝ × ℝ | (α, p) ∈ S₂} = ∅ := by
            ext p; simp only [S₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro hmem; exact absurd hmem hα
          rw [hempty, measureReal_empty]
          exact Set.indicator_apply_nonneg fun _ ↦ by positivity
      have hS₂_bound : μprod.real S₂ ≤ (prodUnifMeasure (Fin ℓ)).real Gα * r₁ := by
        calc μprod.real S₂
            ≤ ∫ α : Fin ℓ → ℝ, Gα.indicator (fun _ ↦ r₁) α ∂prodUnifMeasure (Fin ℓ) :=
              prod_real_le_integral hS₂_meas ((integrable_const r₁).indicator hGα_meas) hslice
          _ = (prodUnifMeasure (Fin ℓ)).real Gα * r₁ := by
              rw [integral_indicator hGα_meas, setIntegral_const, smul_eq_mul]
      calc μprod.real (refreshPair i j ⁻¹' E)
          ≤ μprod.real S₂ := hS₂_ae
        _ ≤ (prodUnifMeasure (Fin ℓ)).real Gα * r₁ := hS₂_bound
        _ ≤ (200 * t * Real.sqrt (Real.log m) / (rho0 m * Real.sqrt (SVal V j))) * r₁ :=
            mul_le_mul_of_nonneg_right hGα_le (by positivity)
        _ = 2000 * t * Real.log m / (rho0 m ^ 2 * Real.sqrt (SVal V j)) := by
            dsimp only [r₁]
            rw [show (200 * t * Real.sqrt (Real.log m) / (rho0 m * Real.sqrt (SVal V j))) *
                  (10 * Real.sqrt (Real.log m) / rho0 m) =
                2000 * t * (Real.sqrt (Real.log m)) ^ 2 /
                  (rho0 m ^ 2 * Real.sqrt (SVal V j)) by ring, Real.sq_sqrt hlog_pos.le]
        _ ≤ 40000 * t * Real.log m / (rho0 m ^ 2 * Real.sqrt (SVal V j)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith [show 0 ≤ t * Real.log m by positivity]
    · push Not at hcase
      have hRα_le : Rα ≤ 3 * rho0 m := by dsimp only [Rα]; linarith
      have hsqrt_cmp : 6 * Real.sqrt 3 * Real.sqrt (SVal V j) ≤
          20 * Real.sqrt (SVal V j - 2) := by
        rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0),
          mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith),
          Real.sq_sqrt hS2_pos.le]
        linarith
      have hGα_le : (prodUnifMeasure (Fin ℓ)).real Gα ≤ 20 / Real.sqrt (SVal V j) := by
        calc (prodUnifMeasure (Fin ℓ)).real Gα
            ≤ 2 * Real.sqrt 3 * (3 * rho0 m) / (rho0 m * Real.sqrt (SVal V j - 2)) :=
              hGα_bound.trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hRα_le (by positivity)) (by positivity))
          _ = 6 * Real.sqrt 3 / Real.sqrt (SVal V j - 2) := by
              have hrho_ne : rho0 m ≠ 0 := hrho.ne'
              field_simp; ring
          _ ≤ 20 / Real.sqrt (SVal V j) := by
              rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hS2_pos) hsqrtS_pos]
              exact hsqrt_cmp
      let c₂ : ℝ := 2000 * t * Real.log m / rho0 m ^ 2
      have hslice : ∀ α : Fin ℓ → ℝ,
          (unifIccMeasure.prod unifIccMeasure).real {p : ℝ × ℝ | (α, p) ∈ S₂} ≤
            Gα.indicator (fun _ ↦ c₂) α := fun α ↦ by
        by_cases hα : α ∈ Gα
        · rw [Set.indicator_of_mem hα]
          have hsub : {p : ℝ × ℝ | (α, p) ∈ S₂} ⊆
              {p : ℝ × ℝ | IsBad m V lam (refreshPair i j (α, p)) i ∧
                refreshPair i j (α, p) ∈ eventE1 m V lam j t} := fun _ hmem ↦ hmem.2
          exact (measureReal_mono hsub (measure_ne_top _ _)).trans
            (prob_refreshPair_slice_le hm hrow lam hij hA ht α)
        · have hempty : {p : ℝ × ℝ | (α, p) ∈ S₂} = ∅ := by
            ext p; simp only [S₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro hmem; exact absurd hmem hα
          rw [hempty, measureReal_empty]
          exact Set.indicator_apply_nonneg fun _ ↦ by positivity
      have hS₂_bound : μprod.real S₂ ≤ (prodUnifMeasure (Fin ℓ)).real Gα * c₂ := by
        calc μprod.real S₂
            ≤ ∫ α : Fin ℓ → ℝ, Gα.indicator (fun _ ↦ c₂) α ∂prodUnifMeasure (Fin ℓ) :=
              prod_real_le_integral hS₂_meas ((integrable_const c₂).indicator hGα_meas) hslice
          _ = (prodUnifMeasure (Fin ℓ)).real Gα * c₂ := by
              rw [integral_indicator hGα_meas, setIntegral_const, smul_eq_mul]
      calc μprod.real (refreshPair i j ⁻¹' E)
          ≤ μprod.real S₂ := hS₂_ae
        _ ≤ (prodUnifMeasure (Fin ℓ)).real Gα * c₂ := hS₂_bound
        _ ≤ (20 / Real.sqrt (SVal V j)) * c₂ :=
            mul_le_mul_of_nonneg_right hGα_le (by positivity)
        _ = 40000 * t * Real.log m / (rho0 m ^ 2 * Real.sqrt (SVal V j)) := by
            dsimp only [c₂]; ring

end AlmostIndep

/-! ### Activated and Not Near-Bad Bounds -/

section ActivatedNotNearBad

private lemma prob_isTActivated_and_not_isNearBad_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : 2 ≤ m) (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ)
    (j : Fin ℓ) (h : ℕ) :
    (prodUnifMeasure (Fin ℓ)).real
        {α : Fin ℓ → ℝ | IsTActivated m V lam α j ((2 : ℝ) ^ h) ∧ ¬ IsNearBad m V lam α j} ≤
      60000 * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m * Real.sqrt (SVal V j) / (2 : ℝ) ^ h := by
  have hlog_pos : 0 < Real.log (m : ℝ) := log_pos_of_two_le hm
  have hrho0 : 0 < rho0 m := rho0_pos hm
  have hrho1 : 0 < rho1 m := rho1_pos hm
  have hS1 : 1 ≤ SVal V j := one_le_SVal (hrow j)
  have hS_pos : 0 < SVal V j := by linarith
  have hsqrtS_pos : 0 < Real.sqrt (SVal V j) := Real.sqrt_pos.mpr hS_pos
  let t : ℝ := (2 : ℝ) ^ h
  have ht1 : 1 ≤ t := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have ht_pos : 0 < t := by positivity
  let sSmall : Finset (Fin ℓ) :=
    Finset.univ.filter fun i : Fin ℓ ↦ |∑ r : Fin m, V i r * V j r| ≤ 9 / 10
  let w : Fin ℓ → ℝ := fun i ↦ (1 / 3 : ℝ) * rho1 m ^ 2 * (∑ r : Fin m, V i r * V j r) ^ 2
  have hw_nn : ∀ i : Fin ℓ, 0 ≤ w i := fun i ↦ by positivity
  let A : Fin ℓ → Set (Fin ℓ → ℝ) := fun i ↦
    {α' : Fin ℓ → ℝ | IsBad m V lam α' i ∧ α' ∈ eventE1 m V lam j t}
  have hA_meas : ∀ i : Fin ℓ, MeasurableSet (A i) := fun i ↦
    (measurableSet_isBad m V lam i).inter (measurableSet_eventE1 m V lam j t)
  let f : (Fin ℓ → ℝ) → ℝ := fun α ↦
    ∑ i ∈ sSmall, ((A i).indicator (fun _ ↦ w i)) α
  have hf_nn : 0 ≤ᵐ[prodUnifMeasure (Fin ℓ)] f := ae_of_all _ fun α ↦
    Finset.sum_nonneg fun i _ ↦ Set.indicator_apply_nonneg fun _ ↦ hw_nn i
  have hf_int : Integrable f (prodUnifMeasure (Fin ℓ)) :=
    integrable_finsetSum sSmall fun i _ ↦ (integrable_const (w i)).indicator (hA_meas i)
  have hsub : {α : Fin ℓ → ℝ | IsTActivated m V lam α j t ∧ ¬ IsNearBad m V lam α j} ⊆
      {α : Fin ℓ → ℝ | t ^ 2 / 4 ≤ f α} := fun α ⟨⟨he1, he2⟩, hnnb⟩ ↦ by
    rw [mem_eventE2_iff] at he2
    have hsum_eq : (1 / 3 : ℝ) * rho1 m ^ 2 *
          ∑ i : Fin ℓ, (if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0) =
        f α := by
      have hbad_small : ∀ i : Fin ℓ, IsBad m V lam α i → i ∈ sSmall := fun i hb ↦ by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ i, ?_⟩
        by_contra hlt; push Not at hlt
        exact hnnb ⟨i, hb, hlt⟩
      rw [Finset.mul_sum]
      symm
      calc f α
          = ∑ i ∈ sSmall,
              (if IsBad m V lam α i then w i else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hb : IsBad m V lam α i
            · have hmem : α ∈ A i := ⟨hb, he1⟩
              rw [Set.indicator_of_mem hmem]
              simp only [hb, ite_true]
            · have hnmem : α ∉ A i := fun hmem ↦ hb hmem.1
              rw [Set.indicator_of_notMem hnmem]
              simp only [hb, ite_false]
        _ = ∑ i : Fin ℓ, (if IsBad m V lam α i then w i else 0) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi_nmem ↦ ?_
            have hnb : ¬ IsBad m V lam α i := fun hb ↦ hi_nmem (hbad_small i hb)
            simp only [hnb, ite_false]
        _ = ∑ i : Fin ℓ,
              (1 / 3 : ℝ) * rho1 m ^ 2 *
                (if IsBad m V lam α i then (∑ r : Fin m, V i r * V j r) ^ 2 else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hb : IsBad m V lam α i
            · simp only [hb, ite_true, w]
            · simp only [hb, ite_false, mul_zero]
    rw [Set.mem_ofPred_eq, ← hsum_eq]
    exact he2.le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nn hf_int (t ^ 2 / 4)
  have hint_eq : ∫ α : Fin ℓ → ℝ, f α ∂prodUnifMeasure (Fin ℓ) =
      ∑ i ∈ sSmall, w i * (prodUnifMeasure (Fin ℓ)).real (A i) := by
    dsimp only [f]
    rw [integral_finsetSum _ fun i _ ↦ (integrable_const (w i)).indicator (hA_meas i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator (hA_meas i), setIntegral_const, smul_eq_mul, mul_comm]
  have hw_sum_le : ∑ i ∈ sSmall, w i ≤ (1 / 3 : ℝ) * rho1 m ^ 2 * SVal V j := by
    have hsub_le : ∑ i ∈ sSmall, (∑ r : Fin m, V i r * V j r) ^ 2 ≤ SVal V j := by
      calc ∑ i ∈ sSmall, (∑ r : Fin m, V i r * V j r) ^ 2
          ≤ ∑ i : Fin ℓ, (∑ r : Fin m, V i r * V j r) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ sq_nonneg _
        _ = SVal V j := by
            rw [SVal_def]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    calc ∑ i ∈ sSmall, w i
        = (1 / 3 : ℝ) * rho1 m ^ 2 * ∑ i ∈ sSmall, (∑ r : Fin m, V i r * V j r) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (1 / 3 : ℝ) * rho1 m ^ 2 * SVal V j :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
  have hint_bound : ∫ α : Fin ℓ → ℝ, f α ∂prodUnifMeasure (Fin ℓ) ≤
      15000 * t * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m * Real.sqrt (SVal V j) := by
    let pBound : ℝ := 40000 * t * Real.log m / (rho0 m ^ 2 * Real.sqrt (SVal V j))
    have hp_bound : ∀ i ∈ sSmall, (prodUnifMeasure (Fin ℓ)).real (A i) ≤ pBound := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hij : i ≠ j := by
        intro heq
        subst heq
        have h1 : ∑ r : Fin m, V i r * V i r = 1 := by simp_rw [← sq]; exact hrow i
        rw [h1, abs_one] at hi
        linarith [hi.2]
      exact prob_isBad_and_eventE1_le hm hrow lam hij hi.2 ht1
    calc ∫ α : Fin ℓ → ℝ, f α ∂prodUnifMeasure (Fin ℓ)
        = ∑ i ∈ sSmall, w i * (prodUnifMeasure (Fin ℓ)).real (A i) := hint_eq
      _ ≤ ∑ i ∈ sSmall, w i * pBound :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hp_bound i hi) (hw_nn i)
      _ = (∑ i ∈ sSmall, w i) * pBound := (Finset.sum_mul _ _ _).symm
      _ ≤ ((1 / 3 : ℝ) * rho1 m ^ 2 * SVal V j) * pBound :=
          mul_le_mul_of_nonneg_right hw_sum_le (by positivity)
      _ = (40000 / 3 : ℝ) * t * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m *
            Real.sqrt (SVal V j) := by
          dsimp only [pBound]
          have hdiv : SVal V j / Real.sqrt (SVal V j) = Real.sqrt (SVal V j) := by
            rw [div_eq_iff hsqrtS_pos.ne', Real.mul_self_sqrt hS_pos.le]
          calc ((1 / 3 : ℝ) * rho1 m ^ 2 * SVal V j) *
                (40000 * t * Real.log m / (rho0 m ^ 2 * Real.sqrt (SVal V j)))
              = (40000 / 3 : ℝ) * t * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m *
                  (SVal V j / Real.sqrt (SVal V j)) := by ring
            _ = (40000 / 3 : ℝ) * t * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m *
                  Real.sqrt (SVal V j) := by rw [hdiv]
      _ ≤ 15000 * t * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m * Real.sqrt (SVal V j) := by
          have hnonneg : 0 ≤ t * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m * Real.sqrt (SVal V j) := by
            positivity
          nlinarith
  have hmeas_le : (t ^ 2 / 4) * (prodUnifMeasure (Fin ℓ)).real
      {α : Fin ℓ → ℝ | IsTActivated m V lam α j t ∧ ¬ IsNearBad m V lam α j} ≤
      (t ^ 2 / 4) * (prodUnifMeasure (Fin ℓ)).real {α : Fin ℓ → ℝ | t ^ 2 / 4 ≤ f α} :=
    mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) (by positivity)
  have hcomb : (t ^ 2 / 4) * (prodUnifMeasure (Fin ℓ)).real
      {α : Fin ℓ → ℝ | IsTActivated m V lam α j t ∧ ¬ IsNearBad m V lam α j} ≤
      15000 * t * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m * Real.sqrt (SVal V j) :=
    hmeas_le.trans (hmarkov.trans hint_bound)
  rw [le_div_iff₀ ht_pos]
  nlinarith [show (t ^ 2 / 4) * (prodUnifMeasure (Fin ℓ)).real
      {α : Fin ℓ → ℝ | IsTActivated m V lam α j t ∧ ¬ IsNearBad m V lam α j} * 4 =
      t * ((prodUnifMeasure (Fin ℓ)).real
        {α : Fin ℓ → ℝ | IsTActivated m V lam α j t ∧ ¬ IsNearBad m V lam α j} * t) by ring]

/-- Upper bound on the probability that an index `j` is activated and not near bad:
`(prodUnifMeasure (Fin ℓ)).real {α | IsActivated m V lam α j ∧ ¬ IsNearBad m V lam α j} ≤`
`120000 * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m * Real.sqrt (SVal V j)`. -/
theorem prob_isActivated_and_not_isNearBad_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : 2 ≤ m) (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ)
    (j : Fin ℓ) :
    (prodUnifMeasure (Fin ℓ)).real
        {α : Fin ℓ → ℝ | IsActivated m V lam α j ∧ ¬ IsNearBad m V lam α j} ≤
      120000 * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m * Real.sqrt (SVal V j) := by
  have hlog_pos : 0 < Real.log (m : ℝ) := log_pos_of_two_le hm
  have hrho0 : 0 < rho0 m := rho0_pos hm
  have hrho1 : 0 < rho1 m := rho1_pos hm
  let N : ℕ := ⌈Real.logb 2 (m : ℝ)⌉₊ + 1
  have hset : {α : Fin ℓ → ℝ | IsActivated m V lam α j ∧ ¬ IsNearBad m V lam α j} =
      ⋃ h ∈ Finset.range N,
        {α : Fin ℓ → ℝ |
          IsTActivated m V lam α j ((2 : ℝ) ^ h) ∧ ¬ IsNearBad m V lam α j} := by
    ext α
    simp only [N, isActivated_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      exists_prop, Nat.lt_succ_iff]
    tauto
  rw [hset]
  let C : ℝ := 60000 * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m * Real.sqrt (SVal V j)
  have hC_nn : 0 ≤ C := by positivity
  calc (prodUnifMeasure (Fin ℓ)).real
        (⋃ h ∈ Finset.range N,
          {α : Fin ℓ → ℝ |
            IsTActivated m V lam α j ((2 : ℝ) ^ h) ∧ ¬ IsNearBad m V lam α j})
      ≤ ∑ h ∈ Finset.range N, (prodUnifMeasure (Fin ℓ)).real
          {α : Fin ℓ → ℝ |
            IsTActivated m V lam α j ((2 : ℝ) ^ h) ∧ ¬ IsNearBad m V lam α j} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ h ∈ Finset.range N, C * (1 / 2 : ℝ) ^ h :=
        Finset.sum_le_sum fun h _ ↦ by
          simpa [C, div_eq_mul_inv, one_div, inv_pow] using
            prob_isTActivated_and_not_isNearBad_le hm hrow lam j h
    _ = C * ∑ h ∈ Finset.range N, (1 / 2 : ℝ) ^ h := (Finset.mul_sum _ _ _).symm
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left (sum_geometric_half_le N) hC_nn
    _ = 120000 * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m * Real.sqrt (SVal V j) := by
        dsimp only [C]; ring

/-- Product-space version of `prob_isActivated_and_not_isNearBad_le` under `pairProdUnif ℓ`. -/
theorem prob_isActivated_and_not_isNearBad_pairProdUnif_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : 2 ≤ m) (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1) (lam : Fin ℓ → ℝ)
    (j : Fin ℓ) :
    (pairProdUnif ℓ).real
        {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
          IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j} ≤
      120000 * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m * Real.sqrt (SVal V j) := by
  let S : Set (Fin ℓ → ℝ) := {α | IsActivated m V lam α j ∧ ¬ IsNearBad m V lam α j}
  have hS_meas : MeasurableSet S :=
    (measurableSet_isActivated m V lam j).inter (measurableSet_isNearBad m V lam j).compl
  have hpre : {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
        IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j} = Prod.fst ⁻¹' S := rfl
  have hmp : MeasurePreserving Prod.fst (pairProdUnif ℓ) (prodUnifMeasure (Fin ℓ)) := by
    rw [pairProdUnif_def]; exact measurePreserving_fst
  rw [hpre, measureReal_def, hmp.measure_preimage hS_meas.nullMeasurableSet, ← measureReal_def]
  exact prob_isActivated_and_not_isNearBad_le hm hrow lam j

end ActivatedNotNearBad

/-! ### Expected Count of Close, Activated, Not Near-Bad Indices -/

section CorollaryNotNearBadInF

/-- Single-index probability bound for an index `j` being activated, not near bad, and close:
`(pairProdUnif ℓ).real {ω | IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧`
`IsClose m V lam ω j} ≤ 10 ^ 5 * rho1 m * (Real.log m) ^ (3 / 2 : ℝ) / rho0 m ^ (3 / 2 : ℝ)`. -/
theorem prob_isActivated_not_isNearBad_isClose_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : m₀ConstructX ≤ m) (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1)
    (lam : Fin ℓ → ℝ) (j : Fin ℓ) :
    (pairProdUnif ℓ).real
        {ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) |
          IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j} ≤
      (10 : ℝ) ^ 5 * rho1 m * (Real.log m) ^ (3 / 2 : ℝ) / rho0 m ^ (3 / 2 : ℝ) := by
  have hm2 : 2 ≤ m := le_trans (by norm_num [m₀ConstructX_def]) hm
  have hlog_pos : 0 < Real.log (m : ℝ) := log_pos_of_two_le hm2
  have hrho0 : 0 < rho0 m := rho0_pos hm2
  have hrho1 : 0 < rho1 m := rho1_pos hm2
  have hS1 : 1 ≤ SVal V j := one_le_SVal (hrow j)
  have hsqrtS_pos : 0 < Real.sqrt (SVal V j) := Real.sqrt_pos.mpr (by linarith)
  let E : Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ)) :=
    {ω | IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j}
  have hsub1 : E ⊆ {ω | IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j} :=
    fun _ hω ↦ ⟨hω.1, hω.2.1⟩
  have hsub2 : E ⊆ {ω | IsActivated m V lam ω.1 j ∧ IsClose m V lam ω j} :=
    fun _ hω ↦ ⟨hω.1, hω.2.2⟩
  have hp1 : (pairProdUnif ℓ).real E ≤
      120000 * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m * Real.sqrt (SVal V j) :=
    (measureReal_mono hsub1 (measure_ne_top _ _)).trans
      (prob_isActivated_and_not_isNearBad_pairProdUnif_le hm2 hrow lam j)
  have hp2 : (pairProdUnif ℓ).real E ≤
      1600 * (Real.log m) ^ 2 / (rho0 m * Real.sqrt (SVal V j)) :=
    (measureReal_mono hsub2 (measure_ne_top _ _)).trans
      (prob_activated_and_close_le hm hrow lam j)
  let A : ℝ := 120000 * (rho1 m ^ 2 / rho0 m ^ 2) * Real.log m * Real.sqrt (SVal V j)
  let B : ℝ := 1600 * (Real.log m) ^ 2 / (rho0 m * Real.sqrt (SVal V j))
  let R : ℝ := (10 : ℝ) ^ 5 * rho1 m * (Real.log m) ^ (3 / 2 : ℝ) / rho0 m ^ (3 / 2 : ℝ)
  have hmin : (pairProdUnif ℓ).real E ≤ min A B := le_min hp1 hp2
  have hmin_nn : 0 ≤ min A B := le_trans measureReal_nonneg hmin
  have hsq_le : (min A B) ^ 2 ≤ A * B := by
    rw [sq]
    exact mul_le_mul (min_le_left A B) (min_le_right A B) hmin_nn (by positivity)
  have hAB_eq : A * B =
      (120000 * 1600 : ℝ) * (rho1 m ^ 2 * (Real.log m) ^ 3 / rho0 m ^ 3) := by
    dsimp only [A, B]
    have hsqrtS_ne : Real.sqrt (SVal V j) ≠ 0 := hsqrtS_pos.ne'
    field_simp
  have hlog3 : ((Real.log m) ^ (3 / 2 : ℝ)) ^ 2 = (Real.log m) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]
    norm_num
  have hrho3 : (rho0 m ^ (3 / 2 : ℝ)) ^ 2 = rho0 m ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrho0.le]
    norm_num
  have hR_sq : R ^ 2 = (10 : ℝ) ^ 10 * (rho1 m ^ 2 * (Real.log m) ^ 3 / rho0 m ^ 3) := by
    dsimp only [R]
    rw [div_pow, mul_pow, mul_pow, hlog3, hrho3]
    ring
  have hAB_le_R : A * B ≤ R ^ 2 := by
    rw [hAB_eq, hR_sq]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hsq_R : (pairProdUnif ℓ).real E ^ 2 ≤ R ^ 2 :=
    (pow_le_pow_left₀ measureReal_nonneg hmin 2).trans (hsq_le.trans hAB_le_R)
  rw [← pow_le_pow_iff_left₀ measureReal_nonneg (by positivity : 0 ≤ R) (by norm_num : 2 ≠ 0)]
  exact hsq_R

/-- Expected number of close indices that are activated and not near bad:
`E[#{j ∈ Fin ℓ | IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j}]`
`≤ 10 ^ 5 * rho1 m * ℓ * (Real.log m) ^ (3 / 2 : ℝ) / rho0 m ^ (3 / 2 : ℝ)`. -/
theorem expected_isActivated_not_isNearBad_isClose_le {m ℓ : ℕ} {V : Fin ℓ → Fin m → ℝ}
    (hm : m₀ConstructX ≤ m) (hrow : ∀ k : Fin ℓ, ∑ r : Fin m, V k r ^ 2 = 1)
    (lam : Fin ℓ → ℝ) :
    ∫ ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ),
        (Set.ncard {j : Fin ℓ |
          IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j} : ℝ)
        ∂pairProdUnif ℓ ≤
      (10 : ℝ) ^ 5 * rho1 m * (ℓ : ℝ) * (Real.log m) ^ (3 / 2 : ℝ) / rho0 m ^ (3 / 2 : ℝ) := by
  classical
  let E : Fin ℓ → Set ((Fin ℓ → ℝ) × (Fin ℓ → ℝ)) := fun j ↦
    {ω | IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j}
  have hE_meas : ∀ j : Fin ℓ, MeasurableSet (E j) := fun j ↦
    ((measurableSet_isActivated m V lam j).preimage measurable_fst).inter
      (((measurableSet_isNearBad m V lam j).compl.preimage measurable_fst).inter
        (measurableSet_isClose m V lam j))
  have hfun_eq : (fun ω : (Fin ℓ → ℝ) × (Fin ℓ → ℝ) ↦
        (Set.ncard {j : Fin ℓ |
          IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j} : ℝ)) =
      fun ω ↦ ∑ j : Fin ℓ, (E j).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    let f : Finset (Fin ℓ) :=
      Finset.univ.filter fun j : Fin ℓ ↦
        IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j
    have hset : {j : Fin ℓ |
          IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j} =
        (f : Set (Fin ℓ)) := by
      ext j; simp only [f, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : IsActivated m V lam ω.1 j ∧ ¬ IsNearBad m V lam ω.1 j ∧ IsClose m V lam ω j
    · have hmem : ω ∈ E j := hj
      rw [Set.indicator_of_mem hmem, ite_eq_left_of_eq_true _ _ (eq_true hj), Nat.cast_one]
    · have hnmem : ω ∉ E j := hj
      rw [Set.indicator_of_notMem hnmem, ite_eq_right_of_eq_false _ _ (eq_false hj),
        Nat.cast_zero]
  have hint_ind : ∀ j ∈ (Finset.univ : Finset (Fin ℓ)),
      Integrable ((E j).indicator (fun _ ↦ (1 : ℝ))) (pairProdUnif ℓ) := fun j _ ↦
    (integrable_const (1 : ℝ)).indicator (hE_meas j)
  rw [hfun_eq, integral_finsetSum _ hint_ind]
  have hterm : ∀ j : Fin ℓ,
      ∫ ω, (E j).indicator (fun _ ↦ (1 : ℝ)) ω ∂pairProdUnif ℓ = (pairProdUnif ℓ).real (E j) :=
    fun j ↦ integral_indicator_one (hE_meas j)
  simp_rw [hterm]
  calc ∑ j : Fin ℓ, (pairProdUnif ℓ).real (E j)
      ≤ ∑ _j : Fin ℓ,
          (10 : ℝ) ^ 5 * rho1 m * (Real.log m) ^ (3 / 2 : ℝ) / rho0 m ^ (3 / 2 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ prob_isActivated_not_isNearBad_isClose_le hm hrow lam j
    _ = (ℓ : ℝ) *
          ((10 : ℝ) ^ 5 * rho1 m * (Real.log m) ^ (3 / 2 : ℝ) / rho0 m ^ (3 / 2 : ℝ)) := by
        simp [nsmul_eq_mul]
    _ = (10 : ℝ) ^ 5 * rho1 m * (ℓ : ℝ) * (Real.log m) ^ (3 / 2 : ℝ) /
          rho0 m ^ (3 / 2 : ℝ) := by ring

end CorollaryNotNearBadInF

end Papers.arxiv_2510_16592

end
