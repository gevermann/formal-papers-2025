module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Park, Seokho Kim, Wonjae Shin, H.
   Vincent Poor, "Embracing Beam-Squint Effects for Wideband LEO Satellite Communications: A 3D
   Rainbow Beamforming Approach", arXiv:2512.18600 (v1), https://arxiv.org/abs/2512.18600.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_18600/README.md.
-/

public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2512_18600.ResourceAllocation

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section IV-D: Exact Water-Filling and Algorithm 2 (Greedy JSPA)

This module formalizes Section IV-D of Juha Park, Seokho Kim, Wonjae Shin, and H. Vincent Poor,
*Embracing Beam-Squint Effects for Wideband LEO Satellite Communications: A 3D Rainbow
Beamforming Approach* (`arXiv:2512.18600v1`), covering:

1. **Exact Per-User Water-Filling Solver & Global Optimality**:
   Total water-filling demand `waterFillDemand`, continuity `continuous_waterFillDemand`,
   monotonicity `monotone_waterFillDemand`, zero boundary value `waterFillDemand_zero`,
   intermediate-value existence `exists_waterFillDemand_eq`, water-filling level `waterFillLevel`
   with specification `waterFillLevel_spec` and uniqueness `waterFillLevel_unique`, power
   allocation `waterFillPower`, nonnegativity, inactive-subcarrier vanishing, power budget
   satisfaction `sum_waterFillPower_le` and exact equality `sum_waterFillPower_eq`, and global
   concave optimality `waterFillPower_isMax`.
2. **Algorithm 2: Greedy JSPA Algorithm**:
   Iterative subcarrier-by-subcarrier user selection `greedySelectUser`, greedy step
   `greedyJSPAStep`, step-$t$ partial assignment `greedyJSPAAssignPrefix` with exact allocated
   subcarrier count invariant `greedyJSPAAssignPrefix_card` ($\sum_k S_{t,k} = t$), full
   assignment `greedyJSPAAssign`, binary allocation `greedyJSPABinary`, water-filling power
   allocation `greedyJSPAPower`, and discrete feasibility `greedyJSPA_discreteFeasible`.

## Main declarations

- `Papers.arxiv_2512_18600.waterFillDemand`,
  `Papers.arxiv_2512_18600.exists_waterFillDemand_eq`,
  `Papers.arxiv_2512_18600.waterFillLevel`,
  `Papers.arxiv_2512_18600.waterFillLevel_spec`,
  `Papers.arxiv_2512_18600.waterFillLevel_unique`,
  `Papers.arxiv_2512_18600.waterFillPower`,
  `Papers.arxiv_2512_18600.waterFillPower_isMax`: exact per-user water-filling solver and
  global optimality.
- `Papers.arxiv_2512_18600.greedySelectUser`,
  `Papers.arxiv_2512_18600.greedyJSPAStep`,
  `Papers.arxiv_2512_18600.greedyJSPAAssignPrefix`,
  `Papers.arxiv_2512_18600.greedyJSPAAssignPrefix_card`,
  `Papers.arxiv_2512_18600.greedyJSPAAssign`,
  `Papers.arxiv_2512_18600.greedyJSPABinary`,
  `Papers.arxiv_2512_18600.greedyJSPAPower`,
  `Papers.arxiv_2512_18600.greedyJSPA_discreteFeasible`: Algorithm 2 Greedy JSPA and discrete
  feasibility.

## Source correspondence

- Exact per-user water-filling, Algorithm 2, and the iteration cardinality invariant
  $\sum_{k=1}^K S_{i,k} = i$ correspond to Section IV-D (Algorithm 2) and
  Remark 3 of `arXiv:2512.18600v1`.
-/

@[expose] public section

namespace Papers.arxiv_2512_18600

/-! ### 1. Exact Per-User Water-Filling Solver & Global Optimality (Section IV-D) -/

/-- Total water-filling power demand `\sum_{m} \mathbf{1}_{\mathrm{active}(m)}
\max(0, \Delta - 1 / \gamma_m)` at water level `Δ`. -/
noncomputable def waterFillDemand {M : ℕ} (γu : Fin M → ℝ) (active : Fin M → Bool) (Δ : ℝ) : ℝ :=
  ∑ m : Fin M, if active m then max 0 (Δ - 1 / γu m) else 0

/-- Definitional unfolding of `waterFillDemand`. -/
lemma waterFillDemand_def {M : ℕ} (γu : Fin M → ℝ) (active : Fin M → Bool) (Δ : ℝ) :
    waterFillDemand γu active Δ =
      ∑ m : Fin M, if active m then max 0 (Δ - 1 / γu m) else 0 :=
  rfl

@[simp, grind =]
lemma waterFillDemand_apply {M : ℕ} (γu : Fin M → ℝ) (active : Fin M → Bool) (Δ : ℝ) :
    waterFillDemand γu active Δ =
      ∑ m : Fin M, if active m then max 0 (Δ - 1 / γu m) else 0 :=
  rfl

/-- Continuity of the water-filling demand function `Δ ↦ waterFillDemand γu active Δ`. -/
theorem continuous_waterFillDemand {M : ℕ} (γu : Fin M → ℝ) (active : Fin M → Bool) :
    Continuous (waterFillDemand γu active) := by
  have hfun : waterFillDemand γu active =
      fun Δ ↦ ∑ m ∈ (Finset.univ : Finset (Fin M)),
        if active m then max 0 (Δ - 1 / γu m) else 0 :=
    funext fun Δ ↦ waterFillDemand_def γu active Δ
  rw [hfun]
  induction (Finset.univ : Finset (Fin M)) using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert m s hm ih =>
    simp_rw [Finset.sum_insert hm]
    refine Continuous.add ?_ ih
    cases active m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact continuous_const
    · simp only [↓reduceIte]
      fun_prop

/-- Monotonicity of the water-filling demand function `Δ ↦ waterFillDemand γu active Δ`. -/
theorem monotone_waterFillDemand {M : ℕ} (γu : Fin M → ℝ) (active : Fin M → Bool) :
    Monotone (waterFillDemand γu active) := by
  intro x y hxy
  rw [waterFillDemand_def, waterFillDemand_def]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  cases active m
  · simp
  · simp only [↓reduceIte]
    exact max_le_max_left 0 (sub_le_sub_right hxy _)

/-- At water level `Δ = 0`, `waterFillDemand` vanishes whenever `∀ m, 0 < γu m`. -/
theorem waterFillDemand_zero {M : ℕ} {γu : Fin M → ℝ} (hγ : ∀ m, 0 < γu m)
    (active : Fin M → Bool) :
    waterFillDemand γu active 0 = 0 := by
  rw [waterFillDemand_def]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  cases active m
  · simp
  · simp only [↓reduceIte, zero_sub, max_eq_left_iff, Left.neg_nonpos_iff]
    exact one_div_nonneg.mpr (hγ m).le

/-- Existence of a nonnegative water-filling level `Δ` achieving `waterFillDemand γu active Δ = Pu`
whenever `∀ m, 0 < γu m`, at least one subcarrier `m₀` is active, and `0 ≤ Pu`. -/
theorem exists_waterFillDemand_eq {M : ℕ} {γu : Fin M → ℝ} (hγ : ∀ m, 0 < γu m)
    {active : Fin M → Bool} {m₀ : Fin M} (hm₀ : active m₀ = true)
    {Pu : ℝ} (hPu : 0 ≤ Pu) :
    ∃ Δ ≥ 0, waterFillDemand γu active Δ = Pu := by
  set b : ℝ := Pu + 1 / γu m₀
  have hb_nonneg : 0 ≤ b := add_nonneg hPu (one_div_nonneg.mpr (hγ m₀).le)
  have hzero : waterFillDemand γu active 0 = 0 := waterFillDemand_zero hγ active
  have hterm_nonneg : ∀ m : Fin M,
      0 ≤ (if active m then max 0 (b - 1 / γu m) else 0) := by
    intro m
    cases active m <;> simp
  have hle_b : Pu ≤ waterFillDemand γu active b := by
    rw [waterFillDemand_def]
    calc
      Pu = max 0 (b - 1 / γu m₀) := by
        simp only [b, add_sub_cancel_right, max_eq_right hPu]
      _ = (if active m₀ then max 0 (b - 1 / γu m₀) else 0) := by rw [hm₀]; rfl
      _ ≤ ∑ m : Fin M, if active m then max 0 (b - 1 / γu m) else 0 :=
        Finset.single_le_sum (fun m _ ↦ hterm_nonneg m) (Finset.mem_univ m₀)
  have hmem : Pu ∈ Set.Icc (waterFillDemand γu active 0) (waterFillDemand γu active b) := by
    rw [hzero]
    exact ⟨hPu, hle_b⟩
  obtain ⟨Δ, hΔ_mem, hΔ_eq⟩ := intermediate_value_Icc hb_nonneg
    (continuous_waterFillDemand γu active).continuousOn hmem
  exact ⟨Δ, hΔ_mem.1, hΔ_eq⟩

/-- Exact water-filling level `Δ` solving `waterFillDemand γu active Δ = Pu` when feasible,
defaulting to `0` when no nonnegative solution exists. -/
noncomputable def waterFillLevel {M : ℕ} (γu : Fin M → ℝ) (active : Fin M → Bool) (Pu : ℝ) : ℝ :=
  @dite ℝ (∃ Δ : ℝ, 0 ≤ Δ ∧ waterFillDemand γu active Δ = Pu)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `waterFillLevel`. -/
lemma waterFillLevel_def {M : ℕ} (γu : Fin M → ℝ) (active : Fin M → Bool) (Pu : ℝ) :
    waterFillLevel γu active Pu =
      @dite ℝ (∃ Δ : ℝ, 0 ≤ Δ ∧ waterFillDemand γu active Δ = Pu)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) :=
  rfl

@[simp, grind =]
lemma waterFillLevel_apply {M : ℕ} (γu : Fin M → ℝ) (active : Fin M → Bool) (Pu : ℝ) :
    waterFillLevel γu active Pu =
      @dite ℝ (∃ Δ : ℝ, 0 ≤ Δ ∧ waterFillDemand γu active Δ = Pu)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) :=
  rfl

/-- Under positive channel SNRs, at least one active subcarrier, and `0 ≤ Pu`, `waterFillLevel`
is nonnegative and satisfies the exact water-filling demand equation `waterFillDemand = Pu`. -/
theorem waterFillLevel_spec {M : ℕ} {γu : Fin M → ℝ} (hγ : ∀ m, 0 < γu m)
    {active : Fin M → Bool} {m₀ : Fin M} (hm₀ : active m₀ = true)
    {Pu : ℝ} (hPu : 0 ≤ Pu) :
    0 ≤ waterFillLevel γu active Pu ∧
      waterFillDemand γu active (waterFillLevel γu active Pu) = Pu := by
  classical
  have hex := exists_waterFillDemand_eq hγ hm₀ hPu
  rw [waterFillLevel_def]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Uniqueness of the nonnegative water-filling level when `0 < Pu`. -/
theorem waterFillLevel_unique {M : ℕ} (γu : Fin M → ℝ)
    (active : Fin M → Bool) {Pu Δ₁ Δ₂ : ℝ} (hPu : 0 < Pu)
    (hΔ₁_nn : 0 ≤ Δ₁) (hΔ₁ : waterFillDemand γu active Δ₁ = Pu)
    (hΔ₂_nn : 0 ≤ Δ₂) (hΔ₂ : waterFillDemand γu active Δ₂ = Pu) :
    Δ₁ = Δ₂ := by
  have hlt : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a < b →
      waterFillDemand γu active b = Pu →
      waterFillDemand γu active a < waterFillDemand γu active b := by
    intro a b ha hb hab hbd
    have hpos_sum : 0 < ∑ m : Fin M, if active m then max 0 (b - 1 / γu m) else 0 := by
      rw [← waterFillDemand_def, hbd]
      exact hPu
    obtain ⟨m₁, hm₁⟩ : ∃ m₁ : Fin M,
        0 < (if active m₁ then max 0 (b - 1 / γu m₁) else 0) := by
      by_contra hno
      push Not at hno
      have hle : (∑ m : Fin M, if active m then max 0 (b - 1 / γu m) else 0) ≤ 0 :=
        Finset.sum_nonpos fun m _ ↦ hno m
      linarith
    have hact₁ : active m₁ = true := by
      cases hm : active m₁ with
      | false => simp [hm] at hm₁
      | true => rfl
    have hlt_m₁ : (if active m₁ then max 0 (a - 1 / γu m₁) else 0) <
        (if active m₁ then max 0 (b - 1 / γu m₁) else 0) := by
      simp only [hact₁, ↓reduceIte] at hm₁ ⊢
      have hb_gt : 1 / γu m₁ < b := by
        by_contra hle
        push Not at hle
        rw [max_eq_left (sub_nonpos.mpr hle)] at hm₁
        linarith
      rw [max_eq_right (sub_pos.mpr hb_gt).le]
      exact max_lt (sub_pos.mpr hb_gt) (sub_lt_sub_right hab _)
    have hle_all : ∀ m ∈ (Finset.univ : Finset (Fin M)),
        (if active m then max 0 (a - 1 / γu m) else 0) ≤
          (if active m then max 0 (b - 1 / γu m) else 0) := by
      intro m _
      cases active m
      · simp
      · simp only [↓reduceIte]
        exact max_le_max_left 0 (sub_le_sub_right hab.le _)
    rw [waterFillDemand_def, waterFillDemand_def]
    exact Finset.sum_lt_sum hle_all ⟨m₁, Finset.mem_univ m₁, hlt_m₁⟩
  rcases lt_trichotomy Δ₁ Δ₂ with h | rfl | h
  · exact absurd (hΔ₁.trans hΔ₂.symm) (hlt hΔ₁_nn hΔ₂_nn h hΔ₂).ne
  · rfl
  · exact absurd (hΔ₂.trans hΔ₁.symm) (hlt hΔ₂_nn hΔ₁_nn h hΔ₁).ne

/-- Exact per-user water-filling power allocation across subcarriers `m : Fin M`. -/
noncomputable def waterFillPower {M : ℕ} (γu : Fin M → ℝ) (active : Fin M → Bool) (Pu : ℝ)
    (m : Fin M) : ℝ :=
  if active m then max 0 (waterFillLevel γu active Pu - 1 / γu m) else 0

/-- Definitional unfolding of `waterFillPower`. -/
lemma waterFillPower_def {M : ℕ} (γu : Fin M → ℝ) (active : Fin M → Bool)
    (Pu : ℝ) (m : Fin M) :
    waterFillPower γu active Pu m =
      if active m then max 0 (waterFillLevel γu active Pu - 1 / γu m) else 0 :=
  rfl

@[simp, grind =]
lemma waterFillPower_apply {M : ℕ} (γu : Fin M → ℝ) (active : Fin M → Bool)
    (Pu : ℝ) (m : Fin M) :
    waterFillPower γu active Pu m =
      if active m then max 0 (waterFillLevel γu active Pu - 1 / γu m) else 0 :=
  rfl

/-- Every entry of `waterFillPower` is nonnegative. -/
theorem waterFillPower_nonneg {M : ℕ} (γu : Fin M → ℝ) (active : Fin M → Bool)
    (Pu : ℝ) (m : Fin M) :
    0 ≤ waterFillPower γu active Pu m := by
  rw [waterFillPower_def]
  cases active m <;> simp

/-- Inactive subcarriers receive zero water-filling power. -/
theorem waterFillPower_eq_zero_of_not_active {M : ℕ} (γu : Fin M → ℝ) (active : Fin M → Bool)
    (Pu : ℝ) {m : Fin M} (hm : active m = false) :
    waterFillPower γu active Pu m = 0 := by
  rw [waterFillPower_def, hm]
  rfl

/-- Total water-filling power never exceeds the user's power budget `Pu` whenever `0 ≤ γu m`
and `0 ≤ Pu`. -/
theorem sum_waterFillPower_le {M : ℕ} {γu : Fin M → ℝ} (hγ : ∀ m, 0 ≤ γu m)
    (active : Fin M → Bool) {Pu : ℝ} (hPu : 0 ≤ Pu) :
    ∑ m : Fin M, waterFillPower γu active Pu m ≤ Pu := by
  classical
  have hsum_eq : ∑ m : Fin M, waterFillPower γu active Pu m =
      waterFillDemand γu active (waterFillLevel γu active Pu) := by
    rw [waterFillDemand_def]
    refine Finset.sum_congr rfl fun m _ ↦ waterFillPower_def γu active Pu m
  rw [hsum_eq, waterFillLevel_def]
  by_cases h : ∃ Δ : ℝ, 0 ≤ Δ ∧ waterFillDemand γu active Δ = Pu
  · simp only [h, ↓reduceDIte]
    exact le_of_eq h.choose_spec.2
  · simp only [h, ↓reduceDIte]
    rw [waterFillDemand_def]
    have hzero : (∑ m : Fin M, if active m then max 0 (0 - 1 / γu m) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      cases active m
      · simp
      · simp only [↓reduceIte, zero_sub, max_eq_left_iff, Left.neg_nonpos_iff]
        exact one_div_nonneg.mpr (hγ m)
    rw [hzero]
    exact hPu

/-- Total water-filling power equals the full power budget `Pu` whenever `∀ m, 0 < γu m`,
at least one subcarrier `m₀` is active, and `0 ≤ Pu`. -/
theorem sum_waterFillPower_eq {M : ℕ} {γu : Fin M → ℝ} (hγ : ∀ m, 0 < γu m)
    {active : Fin M → Bool} {m₀ : Fin M} (hm₀ : active m₀ = true)
    {Pu : ℝ} (hPu : 0 ≤ Pu) :
    ∑ m : Fin M, waterFillPower γu active Pu m = Pu := by
  classical
  have hex : ∃ Δ : ℝ, 0 ≤ Δ ∧ waterFillDemand γu active Δ = Pu :=
    exists_waterFillDemand_eq hγ hm₀ hPu
  have hsum_eq : ∑ m : Fin M, waterFillPower γu active Pu m =
      waterFillDemand γu active (waterFillLevel γu active Pu) := by
    rw [waterFillDemand_def]
    refine Finset.sum_congr rfl fun m _ ↦ waterFillPower_def γu active Pu m
  rw [hsum_eq, waterFillLevel_def]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.2

private lemma waterFill_log_le_linear {γ Δ q : ℝ} (hγ : 0 < γ) (hΔ : 0 < Δ) (hq : 0 ≤ q) :
    Real.log (1 + q * γ) - Real.log (1 + max 0 (Δ - 1 / γ) * γ) ≤
      (q - max 0 (Δ - 1 / γ)) / Δ := by
  by_cases hle : Δ ≤ 1 / γ
  · have hp0 : max 0 (Δ - 1 / γ) = 0 := max_eq_left (sub_nonpos.mpr hle)
    rw [hp0, zero_mul, add_zero, Real.log_one, sub_zero, sub_zero]
    have hlog_le : Real.log (1 + q * γ) ≤ q * γ := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + q * γ)]
    have hγ_le : γ ≤ 1 / Δ := (le_div_iff₀ hΔ).mpr (by
      rw [mul_comm]
      exact (le_div_iff₀ hγ).mp hle)
    have hmul_le : q * γ ≤ q * (1 / Δ) := mul_le_mul_of_nonneg_left hγ_le hq
    linarith [show q * (1 / Δ) = q / Δ by ring]
  · push Not at hle
    have hp_eq : max 0 (Δ - 1 / γ) = Δ - 1 / γ := max_eq_right (sub_pos.mpr hle).le
    rw [hp_eq]
    have hden : 1 + (Δ - 1 / γ) * γ = Δ * γ := by
      field_simp
      ring
    have hnum_pos : 0 < 1 + q * γ := by positivity
    have hden_pos : 0 < 1 + (Δ - 1 / γ) * γ := by rw [hden]; positivity
    rw [← Real.log_div hnum_pos.ne' hden_pos.ne']
    have hlog_le : Real.log ((1 + q * γ) / (1 + (Δ - 1 / γ) * γ)) ≤
        (1 + q * γ) / (1 + (Δ - 1 / γ) * γ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hnum_pos hden_pos)
    have hid : (1 + q * γ) / (1 + (Δ - 1 / γ) * γ) - 1 = (q - (Δ - 1 / γ)) / Δ := by
      rw [hden]
      field_simp
      ring
    linarith

/-- **Global optimality of water-filling power allocation**: for any `γu` with `∀ m, 0 < γu m`,
any active subcarrier indicator `active`, and any budget `0 ≤ Pu`, `waterFillPower γu active Pu`
maximizes the per-user logarithmic rate over all nonnegative power vectors `q` satisfying
`∑ m, q m ≤ Pu`. -/
theorem waterFillPower_isMax {M : ℕ} {γu : Fin M → ℝ} (hγ : ∀ m, 0 < γu m)
    (active : Fin M → Bool) {Pu : ℝ} (hPu : 0 ≤ Pu)
    {q : Fin M → ℝ} (hq_nonneg : ∀ m, 0 ≤ q m) (hq_sum : ∑ m : Fin M, q m ≤ Pu) :
    (∑ m : Fin M, if active m then Real.logb 2 (1 + q m * γu m) else 0) ≤
      ∑ m : Fin M,
        if active m then Real.logb 2 (1 + waterFillPower γu active Pu m * γu m) else 0 := by
  classical
  by_cases hact : ∃ m₀ : Fin M, active m₀ = true
  · obtain ⟨m₀, hm₀⟩ := hact
    have hex : ∃ Δ : ℝ, 0 ≤ Δ ∧ waterFillDemand γu active Δ = Pu :=
      exists_waterFillDemand_eq hγ hm₀ hPu
    set Δ : ℝ := waterFillLevel γu active Pu
    have hΔ_nonneg : 0 ≤ Δ := by
      dsimp only [Δ]
      rw [waterFillLevel_def]
      simp only [hex, ↓reduceDIte]
      exact hex.choose_spec.1
    have hsum_p : ∑ m : Fin M, waterFillPower γu active Pu m = Pu :=
      sum_waterFillPower_eq hγ hm₀ hPu
    rcases eq_or_lt_of_le hΔ_nonneg with hΔ0 | hΔ_pos
    · have hp_zero : ∀ m, waterFillPower γu active Pu m = 0 := by
        intro m
        have hΔ_eq : waterFillLevel γu active Pu = 0 := hΔ0.symm
        rw [waterFillPower_def, hΔ_eq]
        cases active m
        · simp
        · simp only [↓reduceIte, zero_sub, max_eq_left_iff, Left.neg_nonpos_iff]
          exact one_div_nonneg.mpr (hγ m).le
      have hPu0 : Pu = 0 := by
        rw [← hsum_p]
        exact Finset.sum_eq_zero fun m _ ↦ hp_zero m
      have hq_zero : ∀ m, q m = 0 := by
        have hsum_q0 : ∑ m : Fin M, q m = 0 := le_antisymm (hq_sum.trans hPu0.le)
          (Finset.sum_nonneg fun m _ ↦ hq_nonneg m)
        intro m
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun m' _ ↦ hq_nonneg m')).mp hsum_q0
          m (Finset.mem_univ m)
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [hq_zero m, hp_zero m]
    · have hterm_le : ∀ m : Fin M,
          (if active m then
              Real.log (1 + q m * γu m) -
                Real.log (1 + waterFillPower γu active Pu m * γu m)
            else 0) ≤
            (q m - waterFillPower γu active Pu m) / Δ := by
        intro m
        cases hm : active m
        · simp only [Bool.false_eq_true, ↓reduceIte,
            waterFillPower_eq_zero_of_not_active γu active Pu hm, sub_zero]
          exact div_nonneg (hq_nonneg m) hΔ_pos.le
        · simp only [↓reduceIte, waterFillPower_def, hm]
          exact waterFill_log_le_linear (hγ m) hΔ_pos (hq_nonneg m)
      have hsum_diff :
          (∑ m : Fin M,
            if active m then
              Real.log (1 + q m * γu m) -
                Real.log (1 + waterFillPower γu active Pu m * γu m)
            else 0) ≤ 0 := by
        calc
          (∑ m : Fin M,
              if active m then
                Real.log (1 + q m * γu m) -
                  Real.log (1 + waterFillPower γu active Pu m * γu m)
              else 0)
            ≤ ∑ m : Fin M, (q m - waterFillPower γu active Pu m) / Δ :=
              Finset.sum_le_sum fun m _ ↦ hterm_le m
          _ = ((∑ m : Fin M, q m) - ∑ m : Fin M, waterFillPower γu active Pu m) / Δ := by
              rw [← Finset.sum_div, Finset.sum_sub_distrib]
          _ = ((∑ m : Fin M, q m) - Pu) / Δ := by rw [hsum_p]
          _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq_sum) hΔ_pos.le
      have hlog_sum :
          (∑ m : Fin M, if active m then Real.log (1 + q m * γu m) else 0) ≤
            ∑ m : Fin M,
              if active m then Real.log (1 + waterFillPower γu active Pu m * γu m) else 0 := by
        have hsplit :
            (∑ m : Fin M,
              if active m then
                Real.log (1 + q m * γu m) -
                  Real.log (1 + waterFillPower γu active Pu m * γu m)
              else 0) =
              (∑ m : Fin M, if active m then Real.log (1 + q m * γu m) else 0) -
                ∑ m : Fin M,
                  if active m then
                    Real.log (1 + waterFillPower γu active Pu m * γu m)
                  else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          cases active m <;> simp
        linarith
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      simp only [Real.logb]
      have hdiv_eq : ∀ f : Fin M → ℝ,
          (∑ m : Fin M, if active m then f m / Real.log 2 else 0) =
            (∑ m : Fin M, if active m then f m else 0) / Real.log 2 := by
        intro f
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        cases active m <;> simp
      rw [hdiv_eq, hdiv_eq]
      exact div_le_div_of_nonneg_right hlog_sum hlog2.le
  · push Not at hact
    have hfalse : ∀ m : Fin M, active m = false :=
      fun m ↦ Bool.eq_false_iff.mpr (hact m)
    simp [hfalse]

/-- On a single active subcarrier `m₀`, `waterFillPower` allocates the full budget `Pu`. -/
theorem waterFillPower_singleton_eq {M : ℕ} {γu : Fin M → ℝ} (hγ : ∀ m, 0 < γu m)
    (m₀ : Fin M) {Pu : ℝ} (hPu : 0 ≤ Pu) :
    waterFillPower γu (fun m ↦ decide (m = m₀)) Pu m₀ = Pu := by
  have hsum := sum_waterFillPower_eq hγ (active := fun m ↦ decide (m = m₀))
    (m₀ := m₀) (by simp) hPu
  have hsingle : (∑ m : Fin M, waterFillPower γu (fun m' ↦ decide (m' = m₀)) Pu m) =
      waterFillPower γu (fun m' ↦ decide (m' = m₀)) Pu m₀ :=
    Finset.sum_eq_single m₀
      (fun m _ hm ↦ waterFillPower_eq_zero_of_not_active γu (fun m' ↦ decide (m' = m₀)) Pu
        (by simp [hm]))
      (fun h ↦ absurd (Finset.mem_univ m₀) h)
  exact hsingle.symm.trans hsum

/-! ### 2. Algorithm 2: Greedy JSPA Algorithm (Section IV-D) -/

/-- User `k⋆(m) = argmax_k p_k^(m) γ_k^(m)` selected in one greedy subcarrier-allocation step after
temporarily allocating subcarrier `m` to every user and computing water-filling powers. -/
noncomputable def greedySelectUser {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (alloc : Fin K → Fin M → Bool) (m : Fin M) : Fin K :=
  (Finset.exists_max_image Finset.univ
    (fun k : Fin K ↦
      waterFillPower (γ k) (fun m' ↦ alloc k m' || decide (m' = m)) (P k) m * γ k m)
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose

/-- Definitional unfolding of `greedySelectUser`. -/
lemma greedySelectUser_def {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (alloc : Fin K → Fin M → Bool) (m : Fin M) :
    greedySelectUser hK γ P alloc m =
      (Finset.exists_max_image Finset.univ
        (fun k : Fin K ↦
          waterFillPower (γ k) (fun m' ↦ alloc k m' || decide (m' = m)) (P k) m * γ k m)
        ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose :=
  rfl

/-- Maximality property of `greedySelectUser`: no user achieves a strictly larger temporary
water-filling SNR product `p_k^(m) γ_k^(m)` on subcarrier `m`. -/
theorem greedySelectUser_isMax {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (alloc : Fin K → Fin M → Bool) (m : Fin M) (k : Fin K) :
    waterFillPower (γ k) (fun m' ↦ alloc k m' || decide (m' = m)) (P k) m * γ k m ≤
      waterFillPower (γ (greedySelectUser hK γ P alloc m))
          (fun m' ↦ alloc (greedySelectUser hK γ P alloc m) m' || decide (m' = m))
          (P (greedySelectUser hK γ P alloc m)) m *
        γ (greedySelectUser hK γ P alloc m) m :=
  (Finset.exists_max_image Finset.univ
    (fun k' : Fin K ↦
      waterFillPower (γ k') (fun m' ↦ alloc k' m' || decide (m' = m)) (P k') m * γ k' m)
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose_spec.2 k (Finset.mem_univ k)

/-- Strict maximizer uniqueness for `greedySelectUser`: if user `k₀` strictly beats every other
user on temporary `p_k^(m) γ_k^(m)`, then `greedySelectUser` selects `k₀`. -/
theorem greedySelectUser_eq_of_strictMax {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (alloc : Fin K → Fin M → Bool) (m : Fin M) (k₀ : Fin K)
    (hstrict : ∀ k : Fin K, k ≠ k₀ →
      waterFillPower (γ k) (fun m' ↦ alloc k m' || decide (m' = m)) (P k) m * γ k m <
        waterFillPower (γ k₀) (fun m' ↦ alloc k₀ m' || decide (m' = m)) (P k₀) m * γ k₀ m) :
    greedySelectUser hK γ P alloc m = k₀ := by
  by_contra hne
  have hle := greedySelectUser_isMax hK γ P alloc m k₀
  have hlt := hstrict (greedySelectUser hK γ P alloc m) hne
  linarith

/-- Single greedy subcarrier-allocation step: temporarily allocates subcarrier `m` to every user,
evaluates water-filling power `p_k^(m)`, selects `k⋆(m) = argmax_k p_k^(m) γ_k^(m)`, and
exclusively assigns subcarrier `m` to `k⋆(m)`. -/
noncomputable def greedyJSPAStep {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (alloc : Fin K → Fin M → Bool) (m : Fin M) : Fin K → Fin M → Bool :=
  fun k m' ↦ if m' = m then decide (k = greedySelectUser hK γ P alloc m) else alloc k m'

/-- Definitional unfolding of `greedyJSPAStep`. -/
lemma greedyJSPAStep_def {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (alloc : Fin K → Fin M → Bool) (m : Fin M) :
    greedyJSPAStep hK γ P alloc m =
      fun k m' ↦ if m' = m then decide (k = greedySelectUser hK γ P alloc m) else alloc k m' :=
  rfl

@[simp, grind =]
lemma greedyJSPAStep_apply {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (alloc : Fin K → Fin M → Bool) (m : Fin M) (k : Fin K) (m' : Fin M) :
    greedyJSPAStep hK γ P alloc m k m' =
      if m' = m then decide (k = greedySelectUser hK γ P alloc m) else alloc k m' :=
  rfl

/-- Partial Boolean subcarrier assignment matrix after the first `t` greedy steps processing
subcarriers along `order : Fin M ≃ Fin M`. -/
noncomputable def greedyJSPAAssignPrefix {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) : ℕ → (Fin K → Fin M → Bool)
  | 0 => fun _ _ ↦ false
  | t + 1 =>
    if ht : t < M then
      greedyJSPAStep hK γ P (greedyJSPAAssignPrefix hK γ P order t) (order ⟨t, ht⟩)
    else
      greedyJSPAAssignPrefix hK γ P order t

/-- Base case `t = 0` of `greedyJSPAAssignPrefix`. -/
@[simp, grind =]
lemma greedyJSPAAssignPrefix_zero {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) :
    greedyJSPAAssignPrefix hK γ P order 0 = fun _ _ ↦ false :=
  rfl

/-- Inductive step `t + 1` of `greedyJSPAAssignPrefix`. -/
@[simp, grind =]
lemma greedyJSPAAssignPrefix_succ {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) (t : ℕ) :
    greedyJSPAAssignPrefix hK γ P order (t + 1) =
      if ht : t < M then
        greedyJSPAStep hK γ P (greedyJSPAAssignPrefix hK γ P order t) (order ⟨t, ht⟩)
      else
        greedyJSPAAssignPrefix hK γ P order t :=
  rfl

/-- Full Boolean subcarrier assignment matrix produced after iterating through all `M` subcarriers
in the order `order : Fin M ≃ Fin M`. -/
noncomputable def greedyJSPAAssign {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) : Fin K → Fin M → Bool :=
  greedyJSPAAssignPrefix hK γ P order M

/-- Definitional unfolding of `greedyJSPAAssign`. -/
lemma greedyJSPAAssign_def {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) :
    greedyJSPAAssign hK γ P order = greedyJSPAAssignPrefix hK γ P order M :=
  rfl

@[simp, grind =]
lemma greedyJSPAAssign_apply {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) (k : Fin K) (m : Fin M) :
    greedyJSPAAssign hK γ P order k m = greedyJSPAAssignPrefix hK γ P order M k m :=
  rfl

private lemma greedyJSPAAssignPrefix_invariant {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) :
    ∀ t : ℕ, t ≤ M →
      (∀ j : Fin M, (j : ℕ) < t →
        ∃ kStar : Fin K, ∀ k : Fin K,
          greedyJSPAAssignPrefix hK γ P order t k (order j) = decide (k = kStar)) ∧
      (∀ j : Fin M, t ≤ (j : ℕ) →
        ∀ k : Fin K, greedyJSPAAssignPrefix hK γ P order t k (order j) = false) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨fun j hj ↦ (Nat.not_lt_zero _ hj).elim, fun j _ k ↦ rfl⟩
  | @succ t ih =>
    obtain ⟨ih_lt, ih_ge⟩ := ih (Nat.le_of_succ_le ht)
    have ht_lt : t < M := Nat.lt_of_succ_le ht
    have hstep_def : greedyJSPAAssignPrefix hK γ P order (t + 1) =
        greedyJSPAStep hK γ P (greedyJSPAAssignPrefix hK γ P order t) (order ⟨t, ht_lt⟩) := by
      rw [greedyJSPAAssignPrefix_succ]
      simp only [ht_lt, ↓reduceDIte]
    rw [hstep_def]
    refine ⟨fun j hj ↦ ?_, fun j hj k ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
      · have hj_ne : order j ≠ order ⟨t, ht_lt⟩ := by
          intro heq
          have hfin : j = ⟨t, ht_lt⟩ := order.injective heq
          have hval : (j : ℕ) = t := congrArg Fin.val hfin
          omega
        obtain ⟨kStar, hkStar⟩ := ih_lt j hj_lt
        refine ⟨kStar, fun k ↦ ?_⟩
        rw [greedyJSPAStep_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne), hkStar k]
      · have hj_fin : j = ⟨t, ht_lt⟩ := Fin.ext hj_eq
        subst hj_fin
        refine ⟨greedySelectUser hK γ P (greedyJSPAAssignPrefix hK γ P order t)
          (order ⟨t, ht_lt⟩), fun k ↦ ?_⟩
        rw [greedyJSPAStep_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · have hj_ne : order j ≠ order ⟨t, ht_lt⟩ := by
        intro heq
        have hfin : j = ⟨t, ht_lt⟩ := order.injective heq
        have hval : (j : ℕ) = t := congrArg Fin.val hfin
        omega
      rw [greedyJSPAStep_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne)]
      exact ih_ge j (Nat.le_of_succ_le hj) k

/-- Iteration subcarrier count invariant: at step `t ≤ M` of `greedyJSPAAssignPrefix`, the total
number of allocated `(user, subcarrier)` pairs `∑ k, #{m | greedyJSPAAssignPrefix ... t k m}`
equals `t`. -/
theorem greedyJSPAAssignPrefix_card {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) {t : ℕ} (ht : t ≤ M) :
    (∑ k : Fin K, (Finset.univ.filter fun m : Fin M ↦
      greedyJSPAAssignPrefix hK γ P order t k m = true).card) = t := by
  have hinv := greedyJSPAAssignPrefix_invariant hK γ P order t ht
  have hswap : (∑ k : Fin K, (Finset.univ.filter fun m : Fin M ↦
      greedyJSPAAssignPrefix hK γ P order t k m = true).card) =
      ∑ m : Fin M, (Finset.univ.filter fun k : Fin K ↦
        greedyJSPAAssignPrefix hK γ P order t k m = true).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, ← order.sum_comp]
  have hterm : ∀ j : Fin M,
      (Finset.univ.filter fun k : Fin K ↦
        greedyJSPAAssignPrefix hK γ P order t k (order j) = true).card =
        if (j : ℕ) < t then 1 else 0 := by
    intro j
    by_cases hj : (j : ℕ) < t
    · obtain ⟨kStar, hkStar⟩ := hinv.1 j hj
      simp only [hj, ↓reduceIte, hkStar, decide_eq_true_eq, Finset.filter_eq',
        Finset.mem_univ, Finset.card_singleton]
    · simp only [hj, ↓reduceIte, hinv.2 j (Nat.not_lt.mp hj), Bool.false_eq_true,
        Finset.filter_false, Finset.card_empty]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter fun j : Fin M ↦ (j : ℕ) < t).card = t := by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
    have himg : (Finset.univ.filter fun j : Fin M ↦ (j : ℕ) < t).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range t := by
      ext n
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨j, hj, hjn⟩ ↦ hjn ▸ hj, fun hn ↦ ⟨⟨n, Nat.lt_of_lt_of_le hn ht⟩, hn, rfl⟩⟩
    rw [himg, Finset.card_range]
  exact hcard

/-- Exclusive subcarrier allocation invariant of `greedyJSPAAssign`: every subcarrier `m` is
assigned to a unique user `kStar : Fin K`. -/
theorem greedyJSPAAssign_exclusive {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) (m : Fin M) :
    ∃ kStar : Fin K, ∀ k : Fin K, greedyJSPAAssign hK γ P order k m = decide (k = kStar) := by
  obtain ⟨kStar, hkStar⟩ :=
    (greedyJSPAAssignPrefix_invariant hK γ P order M le_rfl).1 (order.symm m) (order.symm m).isLt
  rw [order.apply_symm_apply] at hkStar
  exact ⟨kStar, hkStar⟩

/-- Binary subcarrier allocation matrix `B⋆ ∈ {0, 1}^{K × M}` induced by `greedyJSPAAssign`. -/
noncomputable def greedyJSPABinary {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) (k : Fin K) (m : Fin M) : ℝ :=
  if greedyJSPAAssign hK γ P order k m then 1 else 0

/-- Definitional unfolding of `greedyJSPABinary`. -/
lemma greedyJSPABinary_def {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) (k : Fin K) (m : Fin M) :
    greedyJSPABinary hK γ P order k m =
      if greedyJSPAAssign hK γ P order k m then 1 else 0 :=
  rfl

@[simp, grind =]
lemma greedyJSPABinary_apply {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) (k : Fin K) (m : Fin M) :
    greedyJSPABinary hK γ P order k m =
      if greedyJSPAAssign hK γ P order k m then 1 else 0 :=
  rfl

/-- Water-filling transmit power matrix `P⋆` associated with `greedyJSPAAssign`. -/
noncomputable def greedyJSPAPower {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) (k : Fin K) (m : Fin M) : ℝ :=
  waterFillPower (γ k) (greedyJSPAAssign hK γ P order k) (P k) m

/-- Definitional unfolding of `greedyJSPAPower`. -/
lemma greedyJSPAPower_def {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) (k : Fin K) (m : Fin M) :
    greedyJSPAPower hK γ P order k m =
      waterFillPower (γ k) (greedyJSPAAssign hK γ P order k) (P k) m :=
  rfl

@[simp, grind =]
lemma greedyJSPAPower_apply {K M : ℕ} (hK : 0 < K) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (order : Fin M ≃ Fin M) (k : Fin K) (m : Fin M) :
    greedyJSPAPower hK γ P order k m =
      waterFillPower (γ k) (greedyJSPAAssign hK γ P order k) (P k) m :=
  rfl

/-- **Discrete feasibility of greedy JSPA**: for any `0 < K`, nonnegative channel SNRs `γ`,
nonnegative user power budgets `P`, and subcarrier processing order `order`, the output
`(greedyJSPABinary hK γ P order, greedyJSPAPower hK γ P order)` satisfies `DiscreteJSPAFeasible`. -/
theorem greedyJSPA_discreteFeasible {K M : ℕ} (hK : 0 < K)
    {γ : Fin K → Fin M → ℝ} (hγ : ∀ k m, 0 ≤ γ k m)
    {P : Fin K → ℝ} (hP : ∀ k, 0 ≤ P k) (order : Fin M ≃ Fin M) :
    DiscreteJSPAFeasible P (greedyJSPABinary hK γ P order)
      (greedyJSPAPower hK γ P order) := by
  rw [discreteJSPAFeasible_iff]
  refine ⟨fun k m ↦ ?_, fun m ↦ ?_, fun k ↦ ?_, fun k m ↦ ?_⟩
  · rw [greedyJSPABinary_def]
    cases greedyJSPAAssign hK γ P order k m <;> simp
  · obtain ⟨kStar, hkStar⟩ := greedyJSPAAssign_exclusive hK γ P order m
    have hterm : ∀ k : Fin K, greedyJSPABinary hK γ P order k m =
        if k = kStar then 1 else 0 := by
      intro k
      rw [greedyJSPABinary_def, hkStar k]
      by_cases hk : k = kStar <;> simp [hk]
    simp_rw [hterm]
    simp
  · simp_rw [greedyJSPAPower_def]
    exact sum_waterFillPower_le (hγ k) (greedyJSPAAssign hK γ P order k) (hP k)
  · rw [greedyJSPAPower_def]
    exact waterFillPower_nonneg (γ k) (greedyJSPAAssign hK γ P order k) (P k) m

end Papers.arxiv_2512_18600

end
