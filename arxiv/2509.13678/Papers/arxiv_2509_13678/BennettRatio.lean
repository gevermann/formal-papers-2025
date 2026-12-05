module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolyn Mayer, Anand Ganti, Uzoma Onunkwo,
   Tzvetan Metodi, Benjamin Anker, Jacek Skryzalin, "Rare Event Simulation of Quantum
   Error-Correcting Circuits", arXiv:2509.13678 (v4), https://arxiv.org/abs/2509.13678, DOI:
   https://doi.org/10.22331/q-2026-10-15-2237. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13678.Defs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Conditional Failing Distributions and Bennett Ratio Estimation

Formalizes Section 2.2 (`splitting.tex:80-123`) of Mayer et al., *Rare Event Simulation of Quantum
Error-Correcting Circuits* (`arXiv:2509.13678v4`): conditional failing distributions `condDist`
and `condSubDist`, Bennett's acceptance-ratio identity, population
consistency, and existence and uniqueness of the empirical ratio
estimate for `bennettOptFun x = (1 + x)⁻¹`.
-/

public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2509_13678

/-! ### Conditional distributions & Bennett ratio estimation -/

section ConditionalRatio

variable {Ω : Type*}

/-- Normalized conditional distribution `condDist ℱ π` is an `IsProbDist` whenever `π ≥ 0` on
`ℱ` and `∑ E ∈ ℱ, π E > 0`. -/
theorem isProbDist_condDist [Fintype Ω] [DecidableEq Ω] {ℱ : Finset Ω} {π : Ω → ℝ}
    (hnn : ∀ E ∈ ℱ, 0 ≤ π E) (hpos : 0 < ∑ E ∈ ℱ, π E) :
    IsProbDist (condDist ℱ π) := by
  refine ⟨fun E ↦ ?_, ?_⟩
  · by_cases hE : E ∈ ℱ
    · rw [condDist_apply_of_mem hE]; exact div_nonneg (hnn E hE) hpos.le
    · rw [condDist_apply_of_notMem hE]
  · calc
      ∑ E : Ω, condDist ℱ π E
        = ∑ E ∈ ℱ, (π E / ∑ E' ∈ ℱ, π E') := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ ℱ)]
          have hzero : ∑ E ∈ Finset.univ.filter (· ∉ ℱ), condDist ℱ π E = 0 :=
            Finset.sum_eq_zero fun E hE ↦
              condDist_apply_of_notMem (Finset.mem_filter.mp hE).2
          rw [hzero, add_zero]
          exact Finset.sum_congr (by ext E; simp) fun E hE ↦ condDist_apply_of_mem hE
      _ = (∑ E ∈ ℱ, π E) / ∑ E' ∈ ℱ, π E' := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self hpos.ne'

/-- Subtype restriction `condSubDist ℱ π` on `↥ℱ` is an `IsProbDist`. -/
theorem isProbDist_condSubDist {ℱ : Finset Ω} {π : Ω → ℝ}
    (hnn : ∀ E ∈ ℱ, 0 ≤ π E) (hpos : 0 < ∑ E ∈ ℱ, π E) :
    IsProbDist (condSubDist ℱ π) := by
  refine ⟨fun E ↦ div_nonneg (hnn E.1 E.2) hpos.le, ?_⟩
  calc
    ∑ E : ℱ, condSubDist ℱ π E
      = (∑ E ∈ ℱ, π E) / ∑ E' ∈ ℱ, π E' := by
        rw [condSubDist_def, Finset.sum_coe_sort ℱ (fun x ↦ π x / ∑ E' ∈ ℱ, π E'),
          ← Finset.sum_div]
    _ = 1 := div_self hpos.ne'

/-- Strict positivity of `condSubDist ℱ π` on `↥ℱ` when `π > 0` on `ℱ`. -/
theorem condSubDist_pos {ℱ : Finset Ω} {π : Ω → ℝ}
    (hpos : ∀ E ∈ ℱ, 0 < π E) (E : ℱ) :
    0 < condSubDist ℱ π E :=
  div_pos (hpos E.1 E.2) (Finset.sum_pos (fun E' hE' ↦ hpos E' hE') ⟨E.1, E.2⟩)

/-- Ratio-of-sums representation of `condExpectation ℱ π φ`. -/
theorem condExpectation_eq_sum_div [DecidableEq Ω] (ℱ : Finset Ω) (π φ : Ω → ℝ) :
    condExpectation ℱ π φ = (∑ E ∈ ℱ, π E * φ E) / ∑ E' ∈ ℱ, π E' := by
  rw [condExpectation_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun E hE ↦ by rw [condDist_apply_of_mem hE, div_mul_eq_mul_div]

/-- Bridge between `condExpectation` and expectation over `(isProbDist_condDist hnn hpos).toPMF`. -/
theorem condExpectation_eq_expectation_toPMF [Fintype Ω] [DecidableEq Ω]
    {ℱ : Finset Ω} {π : Ω → ℝ} (hnn : ∀ E ∈ ℱ, 0 ≤ π E) (hpos : 0 < ∑ E ∈ ℱ, π E)
    (φ : Ω → ℝ) :
    condExpectation ℱ π φ =
      ∑ E : Ω, ((isProbDist_condDist hnn hpos).toPMF E).toReal * φ E := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ ℱ)]
  have hzero : ∑ E ∈ Finset.univ.filter (· ∉ ℱ),
      ((isProbDist_condDist hnn hpos).toPMF E).toReal * φ E = 0 :=
    Finset.sum_eq_zero fun E hE ↦ by
      rw [IsProbDist.toReal_toPMF_apply, condDist_apply_of_notMem (Finset.mem_filter.mp hE).2,
        zero_mul]
  rw [hzero, add_zero, condExpectation_def]
  exact Finset.sum_congr (by ext E; simp) fun E _ ↦ by rw [IsProbDist.toReal_toPMF_apply]

/-- **Bennett's ratio estimation identity**: for any `g : (0, ∞) → (0, ∞)` satisfying
`g(x) = x⁻¹ * g(x⁻¹)` and any `C > 0`,
`(∑ E ∈ ℱ, π₂ E) / (∑ E ∈ ℱ, π₁ E) = C * E_{1|ℱ}[g(C π₁/π₂)] / E_{2|ℱ}[g(C⁻¹ π₂/π₁)]`. -/
theorem bennett_ratio_eq [DecidableEq Ω] {ℱ : Finset Ω} (hℱ : ℱ.Nonempty) {π₁ π₂ : Ω → ℝ}
    (hπ₁ : ∀ E ∈ ℱ, 0 < π₁ E) (hπ₂ : ∀ E ∈ ℱ, 0 < π₂ E)
    {g : ℝ → ℝ} (hg_pos : ∀ x > 0, 0 < g x) (hg_symm : ∀ x > 0, g x = x⁻¹ * g x⁻¹)
    {C : ℝ} (hC : 0 < C) :
    (∑ E ∈ ℱ, π₂ E) / (∑ E ∈ ℱ, π₁ E) =
      C * condExpectation ℱ π₁ (fun E ↦ g (C * (π₁ E / π₂ E))) /
        condExpectation ℱ π₂ (fun E ↦ g (C⁻¹ * (π₂ E / π₁ E))) := by
  have hsum₁ : 0 < ∑ E ∈ ℱ, π₁ E := Finset.sum_pos (fun E hE ↦ hπ₁ E hE) hℱ
  have hsum₂ : 0 < ∑ E ∈ ℱ, π₂ E := Finset.sum_pos (fun E hE ↦ hπ₂ E hE) hℱ
  have hden_num_pos : 0 < ∑ E ∈ ℱ, π₂ E * g (C⁻¹ * (π₂ E / π₁ E)) :=
    Finset.sum_pos (fun E hE ↦ mul_pos (hπ₂ E hE)
      (hg_pos _ (mul_pos (inv_pos.mpr hC) (div_pos (hπ₂ E hE) (hπ₁ E hE))))) hℱ
  have hnum_eq :
      C * (∑ E ∈ ℱ, π₁ E * g (C * (π₁ E / π₂ E))) =
        ∑ E ∈ ℱ, π₂ E * g (C⁻¹ * (π₂ E / π₁ E)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE ↦ ?_
    have h1 := (hπ₁ E hE).ne'; have h2 := (hπ₂ E hE).ne'
    rw [hg_symm _ (mul_pos hC (div_pos (hπ₁ E hE) (hπ₂ E hE)))]
    have hinv : (C * (π₁ E / π₂ E))⁻¹ = C⁻¹ * (π₂ E / π₁ E) := by field_simp [hC.ne', h1, h2]
    rw [hinv]; field_simp [hC.ne', h1, h2]
  rw [condExpectation_eq_sum_div, condExpectation_eq_sum_div]
  set N₁ := ∑ E ∈ ℱ, π₁ E * g (C * (π₁ E / π₂ E))
  set N₂ := ∑ E ∈ ℱ, π₂ E * g (C⁻¹ * (π₂ E / π₁ E))
  set S₁ := ∑ E ∈ ℱ, π₁ E; set S₂ := ∑ E ∈ ℱ, π₂ E
  calc
    S₂ / S₁ = (S₂ * N₂) / (S₁ * N₂) := (mul_div_mul_right S₂ S₁ hden_num_pos.ne').symm
    _ = (S₂ * (C * N₁)) / (S₁ * N₂) := by rw [hnum_eq]
    _ = C * (N₁ / S₁) / (N₂ / S₂) := by field_simp [hsum₁.ne', hsum₂.ne', hden_num_pos.ne']

/-- Three-way Bennett ratio identity specialized to logical failure probabilities
`failureProb G p ℱ` under i.i.d. gate failure rates `0 < p₁ < 1` and `0 < p₂ < 1`. -/
theorem bennett_ratio_eq_failureProb (G : Type*) [Fintype G] [DecidableEq G]
    {ℱ : Finset (Finset G)} (hℱ : ℱ.Nonempty)
    {p₁ p₂ : ℝ} (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1) (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1)
    {g : ℝ → ℝ} (hg_pos : ∀ x > 0, 0 < g x) (hg_symm : ∀ x > 0, g x = x⁻¹ * g x⁻¹)
    {C : ℝ} (hC : 0 < C) :
    failureProb G p₂ ℱ / failureProb G p₁ ℱ =
        (∑ E ∈ ℱ, iidFaultProb G p₂ E) / (∑ E ∈ ℱ, iidFaultProb G p₁ E) ∧
      (∑ E ∈ ℱ, iidFaultProb G p₂ E) / (∑ E ∈ ℱ, iidFaultProb G p₁ E) =
        C * condExpectation ℱ (iidFaultProb G p₁)
              (fun E ↦ g (C * (iidFaultProb G p₁ E / iidFaultProb G p₂ E))) /
            condExpectation ℱ (iidFaultProb G p₂)
              (fun E ↦ g (C⁻¹ * (iidFaultProb G p₂ E / iidFaultProb G p₁ E))) := by
  refine ⟨rfl, bennett_ratio_eq hℱ ?_ ?_ hg_pos hg_symm hC⟩
  · exact fun E _ ↦ mul_pos (pow_pos hp₁0 _) (pow_pos (sub_pos.mpr hp₁1) _)
  · exact fun E _ ↦ mul_pos (pow_pos hp₂0 _) (pow_pos (sub_pos.mpr hp₂1) _)

/-- Positivity of `bennettOptFun x = (1 + x)⁻¹` for `x > 0`. -/
theorem bennettOptFun_pos {x : ℝ} (hx : 0 < x) : 0 < bennettOptFun x :=
  inv_pos.mpr (by linarith)

/-- Strict upper bound `bennettOptFun x < 1` for `x > 0`. -/
theorem bennettOptFun_lt_one {x : ℝ} (hx : 0 < x) : bennettOptFun x < 1 := by
  rw [bennettOptFun_apply, inv_lt_one_iff₀]; exact Or.inr (by linarith)

/-- Bennett weight functional equation `g(x) = x⁻¹ * g(x⁻¹)` for `g(x) = (1 + x)⁻¹`. -/
theorem bennettOptFun_symm {x : ℝ} (hx : 0 < x) :
    bennettOptFun x = x⁻¹ * bennettOptFun x⁻¹ := by
  simp only [bennettOptFun_apply]; field_simp [hx.ne']; ring

/-- Strict antitonicity of `bennettOptFun` on `(0, ∞)`. -/
theorem bennettOptFun_strictAntiOn : StrictAntiOn bennettOptFun (Set.Ioi 0) := by
  intro x hx _ _ hxy; simp only [bennettOptFun_apply]
  exact inv_strictAnti₀ (by linarith [Set.mem_Ioi.mp hx]) (by linarith)

/-- Continuity of `bennettOptFun` on `(0, ∞)`. -/
theorem bennettOptFun_continuousOn : ContinuousOn bennettOptFun (Set.Ioi 0) :=
  continuousOn_inv₀.comp (continuousOn_const.add continuousOn_id)
    fun x (hx : 0 < x) ↦ (by positivity : 0 < 1 + x).ne'

/-- Population consistency: if the two conditional expectations match at `C > 0`, then
`C = (∑ E ∈ ℱ, π₂ E) / (∑ E ∈ ℱ, π₁ E)`. -/
theorem ratio_eq_of_condExpectation_eq [DecidableEq Ω] {ℱ : Finset Ω} (hℱ : ℱ.Nonempty)
    {π₁ π₂ : Ω → ℝ} (hπ₁ : ∀ E ∈ ℱ, 0 < π₁ E) (hπ₂ : ∀ E ∈ ℱ, 0 < π₂ E)
    {g : ℝ → ℝ} (hg_pos : ∀ x > 0, 0 < g x) (hg_symm : ∀ x > 0, g x = x⁻¹ * g x⁻¹)
    {C : ℝ} (hC : 0 < C)
    (heq : condExpectation ℱ π₁ (fun E ↦ g (C * (π₁ E / π₂ E))) =
      condExpectation ℱ π₂ (fun E ↦ g (C⁻¹ * (π₂ E / π₁ E)))) :
    C = (∑ E ∈ ℱ, π₂ E) / (∑ E ∈ ℱ, π₁ E) := by
  have hsum₂ : 0 < ∑ E ∈ ℱ, π₂ E := Finset.sum_pos (fun E hE ↦ hπ₂ E hE) hℱ
  have hden_ne : condExpectation ℱ π₂ (fun E ↦ g (C⁻¹ * (π₂ E / π₁ E))) ≠ 0 := by
    rw [condExpectation_eq_sum_div]
    refine (div_pos (Finset.sum_pos (fun E hE ↦ ?_) hℱ) hsum₂).ne'
    exact mul_pos (hπ₂ E hE) (hg_pos _ (mul_pos (inv_pos.mpr hC) (div_pos (hπ₂ E hE) (hπ₁ E hE))))
  rw [bennett_ratio_eq hℱ hπ₁ hπ₂ hg_pos hg_symm hC, heq, mul_div_cancel_right₀ _ hden_ne]

end ConditionalRatio

section EmpiricalRatio

private lemma continuousOn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (S : Set ℝ) (hf : ∀ j ∈ s, ContinuousOn (f j) S) :
    ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert j s hj ih =>
    rw [show (fun x ↦ ∑ k ∈ insert j s, f k x) = fun x ↦ f j x + ∑ k ∈ s, f k x from
      funext fun x ↦ Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma half_lt_empiricalAvg_bennettOptFun {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {C : ℝ} (hC : 0 < C) (hr : ∀ j, 0 < r j) (hCr : ∀ j, C * r j ≤ 1 / 2) :
    (1 / 2 : ℝ) < empiricalAvg bennettOptFun C r := by
  rw [empiricalAvg_def, lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),
    show (1 / 2 : ℝ) * (Fintype.card ι : ℝ) = ∑ _j : ι, (1 / 2 : ℝ) by simp; ring, one_div]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
  rw [bennettOptFun_apply, inv_lt_inv₀ (by positivity) (by have := mul_pos hC (hr j); linarith)]
  linarith [hCr j]

private lemma empiricalAvg_bennettOptFun_lt_half {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {C : ℝ} (hC : 0 < C) (hr : ∀ j, 0 < r j) (hCr : ∀ j, 2 ≤ C * r j) :
    empiricalAvg bennettOptFun C r < (1 / 2 : ℝ) := by
  rw [empiricalAvg_def, div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),
    show (1 / 2 : ℝ) * (Fintype.card ι : ℝ) = ∑ _j : ι, (1 / 2 : ℝ) by simp; ring, one_div]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
  rw [bennettOptFun_apply, inv_lt_inv₀ (by have := mul_pos hC (hr j); linarith) (by positivity)]
  linarith [hCr j]

private lemma strictAntiOn_empiricalAvg_bennettOptFun {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} (hr : ∀ j, 0 < r j) :
    StrictAntiOn (fun C ↦ empiricalAvg bennettOptFun C r) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [empiricalAvg_def]
  refine div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_)
    (Nat.cast_pos.mpr Fintype.card_pos)
  exact fun j _ ↦ bennettOptFun_strictAntiOn (mul_pos ha (hr j)) (mul_pos hb (hr j))
    (mul_lt_mul_of_pos_right hab (hr j))

private lemma strictMonoOn_empiricalAvg_bennettOptFun_inv {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} (hr : ∀ j, 0 < r j) :
    StrictMonoOn (fun C ↦ empiricalAvg bennettOptFun C⁻¹ r) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [empiricalAvg_def]
  refine div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty ?_)
    (Nat.cast_pos.mpr Fintype.card_pos)
  exact fun j _ ↦ bennettOptFun_strictAntiOn (mul_pos (inv_pos.mpr hb) (hr j))
    (mul_pos (inv_pos.mpr ha) (hr j))
    (mul_lt_mul_of_pos_right ((inv_lt_inv₀ hb ha).mpr hab) (hr j))

private lemma continuousOn_empiricalAvg_bennettOptFun {ι : Type*} [Fintype ι]
    {r : ι → ℝ} (hr : ∀ j, 0 < r j) {S : Set ℝ} (hS : S ⊆ Set.Ioi 0) :
    ContinuousOn (fun C ↦ empiricalAvg bennettOptFun C r) S :=
  ContinuousOn.div_const
    (continuousOn_finset_sum Finset.univ (fun j x ↦ bennettOptFun (x * r j)) S fun j _ ↦
      bennettOptFun_continuousOn.comp (continuousOn_id.mul continuousOn_const)
        fun _ hx ↦ mul_pos (hS hx) (hr j)) _

private lemma continuousOn_empiricalAvg_bennettOptFun_inv {ι : Type*} [Fintype ι]
    {r : ι → ℝ} (hr : ∀ j, 0 < r j) {S : Set ℝ} (hS : S ⊆ Set.Ioi 0) :
    ContinuousOn (fun C ↦ empiricalAvg bennettOptFun C⁻¹ r) S :=
  ContinuousOn.div_const
    (continuousOn_finset_sum Finset.univ (fun j x ↦ bennettOptFun (x⁻¹ * r j)) S fun j _ ↦
      bennettOptFun_continuousOn.comp
        ((continuousOn_inv₀.mono fun _ hx ↦ (hS hx).ne').mul continuousOn_const)
        fun _ hx ↦ mul_pos (inv_pos.mpr (hS hx)) (hr j)) _

/-- Existence and uniqueness of the positive solution `C > 0` to the Bennett empirical ratio
equation for `g(x) = (1 + x)⁻¹`. -/
theorem existsUnique_empirical_ratio {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] {r₁ : ι₁ → ℝ} {r₂ : ι₂ → ℝ}
    (hr₁ : ∀ j, 0 < r₁ j) (hr₂ : ∀ j, 0 < r₂ j) :
    ∃! C : ℝ, 0 < C ∧
      empiricalAvg bennettOptFun C r₁ = empiricalAvg bennettOptFun C⁻¹ r₂ := by
  let D : ℝ → ℝ := fun C ↦ empiricalAvg bennettOptFun C r₁ - empiricalAvg bennettOptFun C⁻¹ r₂
  have hD_anti : StrictAntiOn D (Set.Ioi 0) := fun a ha b hb hab ↦
    sub_lt_sub (strictAntiOn_empiricalAvg_bennettOptFun hr₁ ha hb hab)
      (strictMonoOn_empiricalAvg_bennettOptFun_inv hr₂ ha hb hab)
  let M₁ := Finset.univ.sup' Finset.univ_nonempty r₁
  let M₂ := Finset.univ.sup' Finset.univ_nonempty r₂
  let m₁ := Finset.univ.inf' Finset.univ_nonempty r₁
  let m₂ := Finset.univ.inf' Finset.univ_nonempty r₂
  obtain ⟨j₁₀⟩ := ‹Nonempty ι₁›; obtain ⟨j₂₀⟩ := ‹Nonempty ι₂›
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (hr₁ j₁₀) (Finset.le_sup' r₁ (Finset.mem_univ j₁₀))
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le (hr₂ j₂₀) (Finset.le_sup' r₂ (Finset.mem_univ j₂₀))
  have hm₁_pos : 0 < m₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hr₁ j
  have hm₂_pos : 0 < m₂ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hr₂ j
  let a : ℝ := min (2 * M₁)⁻¹ (m₂ / 2)
  let b : ℝ := max (2 / m₁) (2 * M₂)
  have ha_pos : 0 < a := lt_min (inv_pos.mpr (by positivity)) (half_pos hm₂_pos)
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hab : a < b := by
    have hmM₁ : m₁ ≤ M₁ :=
      (Finset.inf'_le r₁ (Finset.mem_univ j₁₀)).trans (Finset.le_sup' r₁ (Finset.mem_univ j₁₀))
    have hlt : (2 * M₁)⁻¹ < 2 / m₁ := by
      rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hm₁_pos]; nlinarith
    exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hlt (le_max_left _ _))
  have hLa : (1 / 2 : ℝ) < empiricalAvg bennettOptFun a r₁ :=
    half_lt_empiricalAvg_bennettOptFun ha_pos hr₁ fun j ↦ by
      have h1 : a * r₁ j ≤ (2 * M₁)⁻¹ * M₁ :=
        mul_le_mul (min_le_left _ _) (Finset.le_sup' r₁ (Finset.mem_univ j))
          (hr₁ j).le (by positivity)
      have h2 : (2 * M₁)⁻¹ * M₁ = 1 / 2 := by field_simp [hM₁_pos.ne']
      linarith
  have hRa : empiricalAvg bennettOptFun a⁻¹ r₂ < (1 / 2 : ℝ) :=
    empiricalAvg_bennettOptFun_lt_half (inv_pos.mpr ha_pos) hr₂ fun j ↦ by
      have ha_inv : 2 / m₂ ≤ a⁻¹ := by
        have h := inv_anti₀ ha_pos (min_le_right (2 * M₁)⁻¹ (m₂ / 2))
        rwa [inv_div] at h
      have h1 : (2 / m₂) * m₂ ≤ a⁻¹ * r₂ j :=
        mul_le_mul ha_inv (Finset.inf'_le r₂ (Finset.mem_univ j)) hm₂_pos.le (inv_pos.mpr ha_pos).le
      have h2 : (2 / m₂) * m₂ = 2 := by field_simp [hm₂_pos.ne']
      linarith
  have hLb : empiricalAvg bennettOptFun b r₁ < (1 / 2 : ℝ) :=
    empiricalAvg_bennettOptFun_lt_half hb_pos hr₁ fun j ↦ by
      have h1 : (2 / m₁) * m₁ ≤ b * r₁ j :=
        mul_le_mul (le_max_left _ _) (Finset.inf'_le r₁ (Finset.mem_univ j)) hm₁_pos.le hb_pos.le
      have h2 : (2 / m₁) * m₁ = 2 := by field_simp [hm₁_pos.ne']
      linarith
  have hRb : (1 / 2 : ℝ) < empiricalAvg bennettOptFun b⁻¹ r₂ :=
    half_lt_empiricalAvg_bennettOptFun (inv_pos.mpr hb_pos) hr₂ fun j ↦ by
      have hb_inv : b⁻¹ ≤ (2 * M₂)⁻¹ := (inv_le_inv₀ hb_pos (by positivity)).mpr (le_max_right _ _)
      have h1 : b⁻¹ * r₂ j ≤ (2 * M₂)⁻¹ * M₂ :=
        mul_le_mul hb_inv (Finset.le_sup' r₂ (Finset.mem_univ j)) (hr₂ j).le (by positivity)
      have h2 : (2 * M₂)⁻¹ * M₂ = 1 / 2 := by field_simp [hM₂_pos.ne']
      linarith
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  have hD_cont : ContinuousOn D (Set.Icc a b) :=
    (continuousOn_empiricalAvg_bennettOptFun hr₁ hsub).sub
      (continuousOn_empiricalAvg_bennettOptFun_inv hr₂ hsub)
  obtain ⟨C, hCIcc, hDC⟩ :=
    intermediate_value_Icc' hab.le hD_cont ⟨(sub_neg.mpr (hLb.trans hRb)).le,
      (sub_pos.mpr (hRa.trans hLa)).le⟩
  refine ⟨C, ⟨lt_of_lt_of_le ha_pos hCIcc.1, sub_eq_zero.mp hDC⟩, fun C' ⟨hC'_pos, hC'eq⟩ ↦ ?_⟩
  have hDC' : D C' = 0 := sub_eq_zero.mpr hC'eq
  rcases lt_trichotomy C' C with hlt | rfl | hgt
  · exact absurd (hD_anti hC'_pos (lt_of_lt_of_le ha_pos hCIcc.1) hlt) (by linarith)
  · rfl
  · exact absurd (hD_anti (lt_of_lt_of_le ha_pos hCIcc.1) hC'_pos hgt) (by linarith)

/-- Direct instantiation of `existsUnique_empirical_ratio` on finite sample families
`E₁ : Fin N₁ → Ω` and `E₂ : Fin N₂ → Ω` (`0 < N₁`, `0 < N₂`) with likelihood ratios
`r₁ j = π₁ (E₁ j) / π₂ (E₁ j)` and `r₂ k = π₂ (E₂ k) / π₁ (E₂ k)`. -/
theorem existsUnique_empirical_ratio_samples {Ω : Type*} {N₁ N₂ : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) {π₁ π₂ : Ω → ℝ}
    (E₁ : Fin N₁ → Ω) (E₂ : Fin N₂ → Ω)
    (hπ₁_E₁ : ∀ j, 0 < π₁ (E₁ j)) (hπ₂_E₁ : ∀ j, 0 < π₂ (E₁ j))
    (hπ₁_E₂ : ∀ k, 0 < π₁ (E₂ k)) (hπ₂_E₂ : ∀ k, 0 < π₂ (E₂ k)) :
    ∃! C : ℝ, 0 < C ∧
      empiricalAvg bennettOptFun C (fun j ↦ π₁ (E₁ j) / π₂ (E₁ j)) =
        empiricalAvg bennettOptFun C⁻¹ (fun k ↦ π₂ (E₂ k) / π₁ (E₂ k)) := by
  let _ : Nonempty (Fin N₁) := Fin.pos_iff_nonempty.mp hN₁
  let _ : Nonempty (Fin N₂) := Fin.pos_iff_nonempty.mp hN₂
  exact existsUnique_empirical_ratio
    (fun j ↦ div_pos (hπ₁_E₁ j) (hπ₂_E₁ j))
    (fun k ↦ div_pos (hπ₂_E₂ k) (hπ₁_E₂ k))

end EmpiricalRatio

end Papers.arxiv_2509_13678
