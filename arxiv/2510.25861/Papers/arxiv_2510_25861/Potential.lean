module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Tze-Yang Poon, "Online
   3-Taxi on General Metrics", arXiv:2510.25861, https://arxiv.org/abs/2510.25861. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_25861.Algorithm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Potential Function, Branching-Point Ordering, and Offline/Bridge Lemmas

This module formalizes the potential function `Φ = α M + β Σ`, parameter hierarchy (eq. `(3)`),
Lemma `lemma:branchingPointOrder` (`main.tex:315-321`), Lemma `lemma:offlineMovement`
(`main.tex:334-339`), and Lemma `lemma:bridgeChanges` (`main.tex:355-363`) from Section 3.3.1
of Christian Coester and Tze-Yang Poon, *Online 3-Taxi on General Metrics* (`arXiv:2510.25861`).

## Main definitions

- `AnalysisParams`, `defaultParams`, `AnalysisParams.kappa`: concrete hierarchy of constants
  `a ≪ b ≪ ψ ≪ 1 ≪ α a ≪ β ≪ α b` (eq. `(3)` and footnote 2).
- `pairCost`: discounted matching contribution of a passive pair `(x_i, y)`.
- `matchingPotential`, `sigmaPotential`, `potential`: potential components `M`, `Σ`, and
  `Φ = α M + β Σ`.

## Main results

- `pairCost_eq_intervalIntegral`: proves `pairCost` equals the literal path integral
  `∫_{P_i} f_i(z) dz` from `main.tex:275-283`.
- `branchingPointOrder_iff_arm`, `branchingPointOrder_iff`: **Lemma `lemma:branchingPointOrder`**
  (`main.tex:315-317`).
- `offlineMovement_potential_le`: **Lemma `lemma:offlineMovement`** (`main.tex:334-336`).
- `bridgeChanges_hasDerivAt`, `arm_nonincreasing_moveToward_two`: **Lemma `lemma:bridgeChanges`**
  (`main.tex:355-360`) and its derivative-free finite-increment monotonicity form.
-/

public section

namespace Papers.arxiv_2510_25861

universe u

/-! ### Constants Hierarchy (eq. `(3)`, `main.tex:299-303`) -/

/-- Valid tuple of algorithm and analysis constants `(a, b, ψ, β, α)` obeying the hierarchy
`a ≪ b ≪ ψ ≪ 1 ≪ α a ≪ β ≪ α b` (eq. `(3)` and `(6)`). -/
@[ext]
structure AnalysisParams where
  /-- Speed parameters `a ∈ (0, 1)` and `b > 0` for `TripodTracker`. -/
  speed : SpeedParams
  /-- Discount parameter `ψ ∈ (0, 1)`. -/
  ψ : ℝ
  /-- Weight `β > 1` on `Σ`. -/
  β : ℝ
  /-- Weight `α > β` on `M`. -/
  α : ℝ
  /-- Positivity of `ψ`. -/
  hψ_pos : 0 < ψ
  /-- Upper bound `ψ < 1`. -/
  hψ_lt : ψ < 1
  /-- `1 < β`. -/
  hβ_gt : 1 < β
  /-- `β < α`. -/
  hα_gt : β < α
  /-- Movement case 1 (`ℓ_i < d_i`): dominates `α ψ` term. -/
  h_ineq1 : (speed.a + 2 + speed.b) + α * (speed.a + speed.b) + 2 * β ≤
    α * (ψ + speed.b * ψ)
  /-- Movement case 2 (`ℓ_i ≥ d_i`, `ℓ_j < d_j`): dominates `α b` term. -/
  h_ineq2 : (speed.a + 2 + speed.b) + α * speed.a + 2 * β ≤ α * speed.b * (1 - ψ)
  /-- Movement case 3 (`ℓ_i = d_i`, `ℓ_j = d_j`): dominates `β` term. -/
  h_ineq3 : (speed.a + 2 + 2 * speed.b) + α * speed.a ≤ β * (1 + speed.b)
  /-- Movement case 4 (one unobstructed passive taxi): dominates `α` term. -/
  h_ineq4 : (speed.a + 1) + α * speed.a ≤ α * (1 - 2 * ψ)

/-- Explicit rational instantiation following footnote 2 (`ε = 1/10`: `a = ε^4`, `b = ε^2`,
`ψ = ε`, `β = ε^{-2}`, `α = ε^{-5}`). -/
noncomputable def defaultParams : AnalysisParams where
  speed :=
    { a := (1 : ℝ) / 10000
      b := (1 : ℝ) / 100
      ha_pos := by norm_num
      ha_lt := by norm_num
      hb_pos := by norm_num }
  ψ := (1 : ℝ) / 10
  β := 100
  α := 100000
  hψ_pos := by norm_num
  hψ_lt := by norm_num
  hβ_gt := by norm_num
  hα_gt := by norm_num
  h_ineq1 := by norm_num
  h_ineq2 := by norm_num
  h_ineq3 := by norm_num
  h_ineq4 := by norm_num

/-- Competitive ratio `κ` implied by `p : AnalysisParams`. -/
noncomputable def AnalysisParams.kappa (p : AnalysisParams) : ℝ :=
  p.α * (1 + p.ψ) +
    ((p.speed.a + 2 * (1 + p.speed.b)) +
      p.α * (p.speed.a + 2 * (1 + p.speed.b + p.ψ)) + 2 * p.β) / p.speed.a

theorem AnalysisParams.kappa_eq (p : AnalysisParams) :
    p.kappa = p.α * (1 + p.ψ) +
      ((p.speed.a + 2 * (1 + p.speed.b)) +
        p.α * (p.speed.a + 2 * (1 + p.speed.b + p.ψ)) + 2 * p.β) / p.speed.a := by rfl

theorem AnalysisParams.α_pos (p : AnalysisParams) : 0 < p.α := by
  linarith [p.hβ_gt, p.hα_gt]

theorem AnalysisParams.β_pos (p : AnalysisParams) : 0 < p.β := by
  linarith [p.hβ_gt]

theorem AnalysisParams.kappa_nonneg (p : AnalysisParams) : 0 ≤ p.kappa := by
  unfold AnalysisParams.kappa
  have hα := p.α_pos
  have hβ := p.β_pos
  have ha := p.speed.ha_pos
  have hb := p.speed.hb_pos
  have hψ := p.hψ_pos
  positivity

/-! ### Potential Components `M`, `Σ`, and `Φ = α M + β Σ` -/

/-- Discounted matching contribution of passive online taxi `xᵢ` (with partner passive taxi `xⱼ`
and interval length `ℓᵢ`) matched to offline taxi `y` (eq. `main.tex:275-284`). -/
noncomputable def pairCost {E : Type u} [PseudoMetricSpace E]
    (ψ : ℝ) (xᵢ xⱼ : E) (ℓᵢ : ℝ) (y : E) : ℝ :=
  (1 - ψ) * dist xᵢ y + ψ * max 0 (arm xᵢ xⱼ y - ℓᵢ)

theorem pairCost_eq {E : Type u} [PseudoMetricSpace E]
    (ψ : ℝ) (xᵢ xⱼ : E) (ℓᵢ : ℝ) (y : E) :
    pairCost ψ xᵢ xⱼ ℓᵢ y = (1 - ψ) * dist xᵢ y + ψ * max 0 (arm xᵢ xⱼ y - ℓᵢ) := by rfl

/-- Literal path-integral identity (`main.tex:275-283`): for `0 ≤ ℓᵢ`, `pairCost` equals
`∫_{0}^{d(xᵢ, y)} fᵢ(t) dt` where `fᵢ(t) = 1 - ψ` if `t ≤ ℓᵢ` or `t ≥ d(xᵢ, gᵢ)` and `1`
otherwise. -/
theorem pairCost_eq_intervalIntegral {E : Type u} [PseudoMetricSpace E]
    (ψ : ℝ) (xᵢ xⱼ : E) {ℓᵢ : ℝ} (hℓ : 0 ≤ ℓᵢ) (y : E) :
    pairCost ψ xᵢ xⱼ ℓᵢ y =
      ∫ t in (0 : ℝ)..(dist xᵢ y),
        if t ≤ ℓᵢ ∨ arm xᵢ xⱼ y ≤ t then (1 - ψ) else 1 := by
  set d := dist xᵢ y
  set g := arm xᵢ xⱼ y
  have hd : 0 ≤ d := dist_nonneg
  have hg_le : g ≤ d := arm_le_dist_right xᵢ xⱼ y
  have hfun : (fun t : ℝ ↦ if t ≤ ℓᵢ ∨ g ≤ t then (1 - ψ) else 1) =
      fun t : ℝ ↦ (1 - ψ) + (Set.Ioo ℓᵢ g).indicator (fun _ ↦ ψ) t := by
    ext t
    by_cases h : t ∈ Set.Ioo ℓᵢ g
    · have hnot : ¬(t ≤ ℓᵢ ∨ g ≤ t) := by
        rintro (h1 | h2)
        · exact not_lt.2 h1 h.1
        · exact not_lt.2 h2 h.2
      simp [h, hnot]
    · have hor : t ≤ ℓᵢ ∨ g ≤ t := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at h
        exact h
      simp [h, hor]
  rw [hfun]
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ 1 - ψ) MeasureTheory.volume 0 d :=
    intervalIntegrable_const
  have hint_ind : IntervalIntegrable
      (fun t : ℝ ↦ (Set.Ioo ℓᵢ g).indicator (fun _ ↦ ψ) t) MeasureTheory.volume 0 d := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
    exact (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator
      measurableSet_Ioo
  rw [intervalIntegral.integral_add hint_const hint_ind, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_comm d (1 - ψ)]
  rw [intervalIntegral.integral_of_le hd, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm _ ψ]
  have hinter : Set.Ioc 0 d ∩ Set.Ioo ℓᵢ g = Set.Ioo ℓᵢ g := by
    rw [Set.inter_eq_right]
    intro t ht
    exact ⟨lt_of_le_of_lt hℓ ht.1, le_trans (le_of_lt ht.2) hg_le⟩
  rw [hinter, MeasureTheory.measureReal_def, Real.volume_Ioo]
  unfold pairCost
  congr 1
  by_cases hle : g - ℓᵢ ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero, max_eq_left hle]
  · push Not at hle
    rw [ENNReal.toReal_ofReal (le_of_lt hle), max_eq_right (le_of_lt hle)]

theorem pairCost_nonneg {E : Type u} [PseudoMetricSpace E]
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (xᵢ xⱼ : E) (ℓᵢ : ℝ) (y : E) :
    0 ≤ pairCost ψ xᵢ xⱼ ℓᵢ y := by
  unfold pairCost
  have h1 : 0 ≤ (1 - ψ) * dist xᵢ y := mul_nonneg (by linarith) dist_nonneg
  have h2 : 0 ≤ ψ * max 0 (arm xᵢ xⱼ y - ℓᵢ) := mul_nonneg hψ0 (le_max_left _ _)
  linarith

theorem pairCost_le_dist {E : Type u} [PseudoMetricSpace E]
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (xᵢ xⱼ : E) {ℓᵢ : ℝ} (hℓ : 0 ≤ ℓᵢ) (y : E) :
    pairCost ψ xᵢ xⱼ ℓᵢ y ≤ dist xᵢ y := by
  unfold pairCost
  have hmax : max 0 (arm xᵢ xⱼ y - ℓᵢ) ≤ dist xᵢ y :=
    max_le dist_nonneg (by linarith [arm_le_dist_right xᵢ xⱼ y])
  nlinarith

theorem pairCost_self {E : Type u} [PseudoMetricSpace E]
    (ψ : ℝ) (xᵢ xⱼ : E) {ℓᵢ : ℝ} (hℓ : 0 ≤ ℓᵢ) :
    pairCost ψ xᵢ xⱼ ℓᵢ xᵢ = 0 := by
  unfold pairCost
  rw [dist_self, arm_self_right, mul_zero, zero_add, zero_sub,
    max_eq_left (by linarith), mul_zero]

/-- `pairCost` is `1`-Lipschitz in the offline taxi location `y`. -/
theorem pairCost_sub_le {E : Type u} [PseudoMetricSpace E]
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (xᵢ xⱼ : E) (ℓᵢ : ℝ) (y y' : E) :
    pairCost ψ xᵢ xⱼ ℓᵢ y' - pairCost ψ xᵢ xⱼ ℓᵢ y ≤ dist y y' := by
  unfold pairCost
  have hd : dist xᵢ y' - dist xᵢ y ≤ dist y y' := by linarith [dist_triangle xᵢ y y']
  have harm : arm xᵢ xⱼ y' - arm xᵢ xⱼ y ≤ dist y y' := by
    have h := (abs_le.1 (deformBridges_arm xᵢ xⱼ y' y).1).2
    rwa [dist_comm y' y] at h
  have hmax : max 0 (arm xᵢ xⱼ y' - ℓᵢ) - max 0 (arm xᵢ xⱼ y - ℓᵢ) ≤ dist y y' := by
    apply sub_le_iff_le_add.2
    exact max_le (by linarith [dist_nonneg (x := y) (y := y'), le_max_left 0 (arm xᵢ xⱼ y - ℓᵢ)])
      (by linarith [le_max_right 0 (arm xᵢ xⱼ y - ℓᵢ)])
  nlinarith

/-- Total matching cost for a specific pairing of passive taxis `(x₂ → y₂, x₃ → y₃)`. -/
noncomputable def matchingCost {E : Type u} [PseudoMetricSpace E]
    (ψ : ℝ) (st : TrackerState E) (y₁ y₂ y₃ : E) : ℝ :=
  dist st.x₁ y₁ + pairCost ψ st.x₂ st.x₃ st.ℓ₂ y₂ + pairCost ψ st.x₃ st.x₂ st.ℓ₃ y₃

theorem matchingCost_eq {E : Type u} [PseudoMetricSpace E]
    (ψ : ℝ) (st : TrackerState E) (y₁ y₂ y₃ : E) :
    matchingCost ψ st y₁ y₂ y₃ =
      dist st.x₁ y₁ + pairCost ψ st.x₂ st.x₃ st.ℓ₂ y₂ +
        pairCost ψ st.x₃ st.x₂ st.ℓ₃ y₃ := by rfl

/-- Distorted matching potential `M` (`main.tex:273-276`): active taxis `(x₁, y₁)` are always
matched at full distance, and passive taxis `(x₂, x₃)` are matched to `(y₂, y₃)` to minimize
total discounted cost. -/
noncomputable def matchingPotential {E : Type u} [PseudoMetricSpace E]
    (ψ : ℝ) (st : TrackerState E) (y : TaxiTriple E) : ℝ :=
  min (matchingCost ψ st y.x₁ y.x₂ y.x₃) (matchingCost ψ st y.x₁ y.x₃ y.x₂)

theorem matchingPotential_eq {E : Type u} [PseudoMetricSpace E]
    (ψ : ℝ) (st : TrackerState E) (y : TaxiTriple E) :
    matchingPotential ψ st y =
      min (matchingCost ψ st y.x₁ y.x₂ y.x₃) (matchingCost ψ st y.x₁ y.x₃ y.x₂) := by rfl

/-- Secondary potential `Σ = max(0, min(ℓ₂, ℓ₃) - d(q₂, q₃))` (`main.tex:293-296`), using
`d(q₂, q₃) = d(x₂, x₃) - ℓ₂ - ℓ₃` from `intervalInvariant_tripodPath`. -/
noncomputable def sigmaPotential {E : Type u} [PseudoMetricSpace E] (st : TrackerState E) : ℝ :=
  max 0 (min st.ℓ₂ st.ℓ₃ - (dist st.x₂ st.x₃ - st.ℓ₂ - st.ℓ₃))

theorem sigmaPotential_eq {E : Type u} [PseudoMetricSpace E] (st : TrackerState E) :
    sigmaPotential st = max 0 (min st.ℓ₂ st.ℓ₃ - (dist st.x₂ st.x₃ - st.ℓ₂ - st.ℓ₃)) := by rfl

/-- Combined potential function `Φ = α M + β Σ` (`main.tex:269`). -/
noncomputable def potential {E : Type u} [PseudoMetricSpace E]
    (p : AnalysisParams) (st : TrackerState E) (y : TaxiTriple E) : ℝ :=
  p.α * matchingPotential p.ψ st y + p.β * sigmaPotential st

theorem potential_eq {E : Type u} [PseudoMetricSpace E]
    (p : AnalysisParams) (st : TrackerState E) (y : TaxiTriple E) :
    potential p st y = p.α * matchingPotential p.ψ st y + p.β * sigmaPotential st := by rfl

theorem matchingPotential_nonneg {E : Type u} [PseudoMetricSpace E]
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (st : TrackerState E) (y : TaxiTriple E) :
    0 ≤ matchingPotential ψ st y := by
  unfold matchingPotential matchingCost
  refine le_min ?_ ?_ <;>
    linarith [dist_nonneg (x := st.x₁) (y := y.x₁),
      pairCost_nonneg hψ0 hψ1 st.x₂ st.x₃ st.ℓ₂ y.x₂,
      pairCost_nonneg hψ0 hψ1 st.x₃ st.x₂ st.ℓ₃ y.x₃,
      pairCost_nonneg hψ0 hψ1 st.x₂ st.x₃ st.ℓ₂ y.x₃,
      pairCost_nonneg hψ0 hψ1 st.x₃ st.x₂ st.ℓ₃ y.x₂]

theorem sigmaPotential_nonneg {E : Type u} [PseudoMetricSpace E] (st : TrackerState E) :
    0 ≤ sigmaPotential st :=
  le_max_left _ _

theorem potential_nonneg {E : Type u} [PseudoMetricSpace E]
    (p : AnalysisParams) (st : TrackerState E) (y : TaxiTriple E) :
    0 ≤ potential p st y := by
  unfold potential
  have h1 := mul_nonneg (le_of_lt p.α_pos)
    (matchingPotential_nonneg (le_of_lt p.hψ_pos) (le_of_lt p.hψ_lt) st y)
  have h2 := mul_nonneg (le_of_lt p.β_pos) (sigmaPotential_nonneg st)
  linarith

theorem potential_init_eq_zero {E : Type u} [PseudoMetricSpace E]
    (p : AnalysisParams) (t : TaxiTriple E) :
    potential p (initState t) t = 0 := by
  apply le_antisymm _ (potential_nonneg p (initState t) t)
  unfold potential matchingPotential matchingCost sigmaPotential
  simp only [initState_x₁, initState_x₂, initState_x₃, initState_ℓ₂, initState_ℓ₃]
  have hm : min (dist t.x₁ t.x₁ + pairCost p.ψ t.x₂ t.x₃ 0 t.x₂ + pairCost p.ψ t.x₃ t.x₂ 0 t.x₃)
      (dist t.x₁ t.x₁ + pairCost p.ψ t.x₂ t.x₃ 0 t.x₃ + pairCost p.ψ t.x₃ t.x₂ 0 t.x₂) ≤ 0 := by
    refine le_trans (min_le_left _ _) ?_
    rw [dist_self, pairCost_self p.ψ t.x₂ t.x₃ le_rfl, pairCost_self p.ψ t.x₃ t.x₂ le_rfl]
    norm_num
  have hs : max 0 (min (0 : ℝ) 0 - (dist t.x₂ t.x₃ - 0 - 0)) = 0 := by
    rw [min_self, sub_zero, sub_zero, zero_sub]
    exact max_eq_left (neg_nonpos.2 dist_nonneg)
  rw [hs, mul_zero, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt p.α_pos) hm

theorem matchingPotential_symm_passive {E : Type u} [PseudoMetricSpace E]
    (ψ : ℝ) (st : TrackerState E) (y₁ y₂ y₃ : E) :
    matchingPotential ψ st ⟨y₁, y₂, y₃⟩ = matchingPotential ψ st ⟨y₁, y₃, y₂⟩ :=
  min_comm _ _

/-! ### Lemma `lemma:branchingPointOrder` (`main.tex:315-321`) -/

/-- Arm-length form of **Lemma `lemma:branchingPointOrder`** (`main.tex:315-317`):
matching `x₂ → yHat, x₃ → y` has cost no larger than `x₂ → y, x₃ → yHat` iff
`arm x₂ x₃ yHat ≤ arm x₂ x₃ y`. -/
theorem branchingPointOrder_iff_arm {E : Type u} [PseudoMetricSpace E]
    {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < 1) (x₂ x₃ : E) (ℓ₂ ℓ₃ : ℝ) (y yHat : E) :
    pairCost ψ x₂ x₃ ℓ₂ yHat + pairCost ψ x₃ x₂ ℓ₃ y ≤
      pairCost ψ x₂ x₃ ℓ₂ y + pairCost ψ x₃ x₂ ℓ₃ yHat ↔
    arm x₂ x₃ yHat ≤ arm x₂ x₃ y := by
  set D := dist x₂ x₃
  set a := arm x₂ x₃ yHat
  set b := arm x₂ x₃ y
  have ha3 : arm x₃ x₂ yHat = D - a := by linarith [arm_add_arm_eq_dist x₂ x₃ yHat]
  have hb3 : arm x₃ x₂ y = D - b := by linarith [arm_add_arm_eq_dist x₂ x₃ y]
  have hdiff_d : (dist x₂ y + dist x₃ yHat) - (dist x₂ yHat + dist x₃ y) = 2 * (b - a) := by
    have h1 : arm x₂ x₃ y + arm y x₂ x₃ = dist x₂ y := by
      rw [arm_comm x₂ x₃ y]; exact arm_add_arm_eq_dist x₂ y x₃
    have h2 : arm x₃ x₂ y + arm y x₂ x₃ = dist x₃ y := by
      rw [arm_comm x₃ x₂ y, arm_comm y x₂ x₃]; exact arm_add_arm_eq_dist x₃ y x₂
    have h3 : arm x₂ x₃ yHat + arm yHat x₂ x₃ = dist x₂ yHat := by
      rw [arm_comm x₂ x₃ yHat]; exact arm_add_arm_eq_dist x₂ yHat x₃
    have h4 : arm x₃ x₂ yHat + arm yHat x₂ x₃ = dist x₃ yHat := by
      rw [arm_comm x₃ x₂ yHat, arm_comm yHat x₂ x₃]; exact arm_add_arm_eq_dist x₃ yHat x₂
    linarith
  have hdiff : (pairCost ψ x₂ x₃ ℓ₂ y + pairCost ψ x₃ x₂ ℓ₃ yHat) -
      (pairCost ψ x₂ x₃ ℓ₂ yHat + pairCost ψ x₃ x₂ ℓ₃ y) =
      2 * (1 - ψ) * (b - a) +
        ψ * (max 0 (b - ℓ₂) - max 0 (a - ℓ₂)) +
        ψ * (max 0 (D - a - ℓ₃) - max 0 (D - b - ℓ₃)) := by
    unfold pairCost
    change ((1 - ψ) * dist x₂ y + ψ * max 0 (b - ℓ₂) +
        ((1 - ψ) * dist x₃ yHat + ψ * max 0 (arm x₃ x₂ yHat - ℓ₃))) -
      ((1 - ψ) * dist x₂ yHat + ψ * max 0 (a - ℓ₂) +
        ((1 - ψ) * dist x₃ y + ψ * max 0 (arm x₃ x₂ y - ℓ₃))) = _
    rw [ha3, hb3]
    linear_combination (1 - ψ) * hdiff_d
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    have ht1 : 2 * (1 - ψ) * (b - a) < 0 := by nlinarith
    have hm1 : max 0 (b - ℓ₂) ≤ max 0 (a - ℓ₂) := max_le_max_left 0 (by linarith)
    have hm2 : max 0 (D - a - ℓ₃) ≤ max 0 (D - b - ℓ₃) := max_le_max_left 0 (by linarith)
    nlinarith
  · intro hab
    have hm1 : max 0 (a - ℓ₂) ≤ max 0 (b - ℓ₂) := max_le_max_left 0 (by linarith)
    have hm2 : max 0 (D - b - ℓ₃) ≤ max 0 (D - a - ℓ₃) := max_le_max_left 0 (by linarith)
    nlinarith

/-- **Lemma `lemma:branchingPointOrder`** (`main.tex:315-317`): given branching points `g` of
`B(x₂, x₃, y)` and `gHat` of `B(x₂, x₃, yHat)`, matching `x₂` to `yHat` and `x₃` to `y` is a
minimum matching iff `d(x₂, gHat) ≤ d(x₂, g)`. -/
theorem branchingPointOrder_iff {E : Type u} [PseudoMetricSpace E]
    {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < 1) (st : TrackerState E) (y₁ y yHat g gHat : E)
    (hg : IsTripodCenter st.x₂ st.x₃ y g) (hgHat : IsTripodCenter st.x₂ st.x₃ yHat gHat) :
    matchingCost ψ st y₁ yHat y ≤ matchingCost ψ st y₁ y yHat ↔
      dist st.x₂ gHat ≤ dist st.x₂ g := by
  have h1 : dist st.x₂ g = arm st.x₂ st.x₃ y := ((isTripodCenter_iff_arm _ _ _ _).1 hg).1
  have h2 : dist st.x₂ gHat = arm st.x₂ st.x₃ yHat := ((isTripodCenter_iff_arm _ _ _ _).1 hgHat).1
  rw [h1, h2, ← branchingPointOrder_iff_arm hψ0 hψ1 st.x₂ st.x₃ st.ℓ₂ st.ℓ₃ y yHat]
  unfold matchingCost
  constructor <;> intro h <;> linarith

/-! ### Lemma `lemma:offlineMovement` (`main.tex:334-339`) -/

/-- **Lemma `lemma:offlineMovement`** (`main.tex:334-336`): moving offline taxis from `y` to `y'`
increases `M` by at most `tripleDistSum y y'` and leaves `Σ` unchanged, so
`ΔΦ^off ≤ α * tripleDistSum y y'`. -/
theorem offlineMovement_potential_le {E : Type u} [PseudoMetricSpace E]
    (p : AnalysisParams) (st : TrackerState E) (y y' : TaxiTriple E) :
    potential p st y' - potential p st y ≤ p.α * tripleDistSum y y' := by
  unfold potential
  have hM : matchingPotential p.ψ st y' - matchingPotential p.ψ st y ≤ tripleDistSum y y' := by
    have hψ0 := le_of_lt p.hψ_pos
    have hψ1 := le_of_lt p.hψ_lt
    unfold matchingPotential matchingCost
    rw [tripleDistSum_eq]
    have h1 : dist st.x₁ y'.x₁ - dist st.x₁ y.x₁ ≤ dist y.x₁ y'.x₁ := by
      linarith [dist_triangle st.x₁ y.x₁ y'.x₁]
    rcases min_cases (dist st.x₁ y.x₁ + pairCost p.ψ st.x₂ st.x₃ st.ℓ₂ y.x₂ +
        pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ y.x₃)
      (dist st.x₁ y.x₁ + pairCost p.ψ st.x₂ st.x₃ st.ℓ₂ y.x₃ +
        pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ y.x₂) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]
      have hle := min_le_left
        (dist st.x₁ y'.x₁ + pairCost p.ψ st.x₂ st.x₃ st.ℓ₂ y'.x₂ +
          pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ y'.x₃)
        (dist st.x₁ y'.x₁ + pairCost p.ψ st.x₂ st.x₃ st.ℓ₂ y'.x₃ +
          pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ y'.x₂)
      linarith [pairCost_sub_le hψ0 hψ1 st.x₂ st.x₃ st.ℓ₂ y.x₂ y'.x₂,
        pairCost_sub_le hψ0 hψ1 st.x₃ st.x₂ st.ℓ₃ y.x₃ y'.x₃]
    · rw [hm]
      have hle := min_le_right
        (dist st.x₁ y'.x₁ + pairCost p.ψ st.x₂ st.x₃ st.ℓ₂ y'.x₂ +
          pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ y'.x₃)
        (dist st.x₁ y'.x₁ + pairCost p.ψ st.x₂ st.x₃ st.ℓ₂ y'.x₃ +
          pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ y'.x₂)
      linarith [pairCost_sub_le hψ0 hψ1 st.x₂ st.x₃ st.ℓ₂ y.x₃ y'.x₃,
        pairCost_sub_le hψ0 hψ1 st.x₃ st.x₂ st.ℓ₃ y.x₂ y'.x₂]
  have hα := le_of_lt p.α_pos
  nlinarith

/-- Specialization of **Lemma `lemma:offlineMovement`** to a lazy single-taxi offline move. -/
theorem offlineMovement_moveOne_le {E : Type u} [PseudoMetricSpace E]
    (p : AnalysisParams) (st : TrackerState E) (y : TaxiTriple E) (i : TaxiIdx) (r : E) :
    potential p st (y.moveOne i r) - potential p st y ≤ p.α * dist (y.get i) r := by
  have h := offlineMovement_potential_le p st y (y.moveOne i r)
  have hsum : tripleDistSum y (y.moveOne i r) = dist (y.get i) r := by
    rw [tripleDistSum_eq]
    cases i <;> simp
  rwa [hsum] at h

/-! ### Lemma `lemma:bridgeChanges` (`main.tex:355-363`) -/

/-- **Lemma `lemma:bridgeChanges`** (`main.tex:355-360`): if the distances `d(x₂(t), y)`,
`d(x₃(t), y)`, and `d(x₂(t), x₃(t))` have derivatives `d₂y'`, `d₃y'`, `d₂₃'` at `t`, then the
branching-point edge lengths of `B(x₂(t), x₃(t), y)` have the stated derivatives. -/
theorem bridgeChanges_hasDerivAt {E : Type u} [PseudoMetricSpace E]
    (x₂ x₃ : ℝ → E) (y : E) {t d₂y' d₃y' d₂₃' : ℝ}
    (h₂y : HasDerivAt (fun s ↦ dist (x₂ s) y) d₂y' t)
    (h₃y : HasDerivAt (fun s ↦ dist (x₃ s) y) d₃y' t)
    (h₂₃ : HasDerivAt (fun s ↦ dist (x₂ s) (x₃ s)) d₂₃' t) :
    HasDerivAt (fun s ↦ arm (x₂ s) (x₃ s) y) ((d₂y' - d₃y' + d₂₃') / 2) t ∧
    HasDerivAt (fun s ↦ arm (x₃ s) (x₂ s) y) ((-d₂y' + d₃y' + d₂₃') / 2) t ∧
    HasDerivAt (fun s ↦ arm y (x₂ s) (x₃ s)) ((d₂y' + d₃y' - d₂₃') / 2) t := by
  refine ⟨?_, ?_, ?_⟩
  · have h : HasDerivAt (fun s ↦ (dist (x₂ s) (x₃ s) + dist (x₂ s) y - dist (x₃ s) y) / 2)
        ((d₂₃' + d₂y' - d₃y') / 2) t :=
      ((h₂₃.add h₂y).sub h₃y).div_const 2
    have hfun : (fun s ↦ arm (x₂ s) (x₃ s) y) =
        fun s ↦ (dist (x₂ s) (x₃ s) + dist (x₂ s) y - dist (x₃ s) y) / 2 := by
      ext s; exact arm_eq (x₂ s) (x₃ s) y
    rw [hfun]
    convert h using 1
    ring
  · have h : HasDerivAt (fun s ↦ (dist (x₂ s) (x₃ s) + dist (x₃ s) y - dist (x₂ s) y) / 2)
        ((d₂₃' + d₃y' - d₂y') / 2) t :=
      ((h₂₃.add h₃y).sub h₂y).div_const 2
    have hfun : (fun s ↦ arm (x₃ s) (x₂ s) y) =
        fun s ↦ (dist (x₂ s) (x₃ s) + dist (x₃ s) y - dist (x₂ s) y) / 2 := by
      ext s; rw [arm_eq, dist_comm (x₃ s) (x₂ s)]
    rw [hfun]
    convert h using 1
    ring
  · have h : HasDerivAt (fun s ↦ (dist (x₂ s) y + dist (x₃ s) y - dist (x₂ s) (x₃ s)) / 2)
        ((d₂y' + d₃y' - d₂₃') / 2) t :=
      ((h₂y.add h₃y).sub h₂₃).div_const 2
    have hfun : (fun s ↦ arm y (x₂ s) (x₃ s)) =
        fun s ↦ (dist (x₂ s) y + dist (x₃ s) y - dist (x₂ s) (x₃ s)) / 2 := by
      ext s; rw [arm_eq, dist_comm y (x₂ s), dist_comm y (x₃ s)]
    rw [hfun]
    exact h

/-- Derivative-free finite-increment consequence of **Lemma `lemma:bridgeChanges`**: whenever
`x₂` and `x₃` move toward each other along `B(x₂, e)` and `B(x₃, e)` (so `d(x₂', x₃') =
d(x₂, x₃) - d(x₂, x₂') - d(x₃, x₃')`), the arm length `arm x₂' x₃' y` is non-increasing. -/
theorem arm_nonincreasing_toward_each_other {E : Type u} [PseudoMetricSpace E]
    {x₂ x₃ x₂' x₃' y : E}
    (hshort : dist x₂' x₃' = dist x₂ x₃ - dist x₂ x₂' - dist x₃ x₃') :
    arm x₂' x₃' y ≤ arm x₂ x₃ y := by
  rw [arm_eq, arm_eq]
  linarith [dist_triangle x₂' x₂ y, dist_comm x₂' x₂, dist_triangle x₃ x₃' y]

end Papers.arxiv_2510_25861
