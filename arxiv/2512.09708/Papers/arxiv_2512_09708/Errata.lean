module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "A simple geometric proof
   for the characterisation of e-merging functions", arXiv:2512.09708,
   https://arxiv.org/abs/2512.09708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09708.ConcaveEnvelope
public import Papers.arxiv_2512_09708.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.MeasurableSpace.Card

/-!
# Geometric Remarks and Borel-Measurability Counterexamples for arXiv:2512.09708v3

This module formalizes illustrative geometric examples for the hypograph separation step in
`main.tex` (`arXiv:2512.09708v3`, lines 105–113) and counterexamples plus sharp repaired statements
for the Borel-measurability omission in the background characterization (`main.tex`, lines 56–57):

1. **Hypograph closedness and boundary remarks (context for `main.tex` lines 105–113)**:
   In the proof of Theorem 1, `main.tex` (v3, lines 105–113) establishes affine domination by
   separating the convex hypograph `S = {(u, t) ∈ [0, ∞)^K × ℝ : t ≤ F̂ u}` from
   `R = {(1, s) : s > 1}` via Chapter A, §4.1 of Hiriart-Urruty and Lemaréchal (2001), without
   assuming `S` is closed or `F̂ 1 = 1`. For completeness, we record examples showing why those
   stronger properties do not hold in general under the standing hypotheses of Theorem 1:
   - The `1`-dimensional indicator
     `Papers.«arxiv-2512.09708».indicatorPos u = if 0 < u 0 then 1 else 0`
     is Borel measurable, monotone, and an e-merging function
     (`Papers.«arxiv-2512.09708».isEMergingFunction_indicatorPos`), hence a generalised e-merging
     function (`Papers.«arxiv-2512.09708».isGeneralisedEMerging_indicatorPos`), satisfying all
     standing hypotheses of Theorem 1. Its concave envelope on the nonnegative orthant
     `{u | ∀ k, 0 ≤ u k}` equals `0` at `0` and `1` at `fun _ ↦ t` for every `0 < t`, so its
     hypograph contains `(fun _ ↦ ((n : ℝ) + 1)⁻¹, 1)` for all `n` while omitting the limit
     `(0, 1)`, showing the hypograph is not closed
     (`Papers.«arxiv-2512.09708».not_isClosed_hypograph_concaveEnvelope_indicatorPos`).
   - Even when the hypograph is closed, as for `F = 0`, the concave envelope satisfies
     `concaveEnvelopeOn C 0 (fun _ ↦ 1) = 0 < 1`
     (`Papers.«arxiv-2512.09708».concaveEnvelope_zero_one_eq_zero`), so `((fun _ ↦ 1), 1)` need not
     lie on the boundary of the hypograph.
   - **Direct separation without closedness**:
     `Papers.«arxiv-2512.09708».supporting_affine_domination_without_closedness` shows via
     `Papers.«arxiv-2512.09708».exists_supporting_affine_majorant_pi_of_nonneg` that nonnegative
     concavity on the orthant together with `g (fun _ ↦ 1) ≤ 1` already implies domination by
     `1 + ∑ k, w k * (u k - 1)` with `∀ k, 0 ≤ w k` and `∑ k, w k ≤ 1`, without hypograph
     closedness or equality at `1`.

2. **Borel measurability in the background characterization (`main.tex` lines 56–57)**:
   Lines `56–57` cite a characterization stating that a non-decreasing function
   `F : [0, ∞)^K → [0, ∞)` is e-merging iff it is dominated by `1 + ∑ k, w k * (u k - 1)` with
   `w ≥ 0` and `∑ k, w k ≤ 1`. Because an e-variable is Borel measurable, every e-merging function
   is automatically Borel measurable; the converse direction requires Borel measurability of `F`
   when `K ≥ 2`.
   - A cardinality comparison yields a non-Borel subset `S ⊆ Set.Ioo (0 : ℝ) 2`
     (`Papers.«arxiv-2512.09708».exists_not_measurableSet_Ioo_zero_two`).
   - Placing `S` along the anti-diagonal `u 0 + u 1 = 2`
     (`Papers.«arxiv-2512.09708».nonBorelMonotone S`) produces a coordinatewise monotone function
     `(Fin 2 → ℝ≥0) → ℝ≥0` bounded by `1` that is not Borel measurable and therefore not e-merging
     (`Papers.«arxiv-2512.09708».exists_monotone_bounded_not_isEMergingFunction_fin_two`, extended
     to all `K ≥ 2` in
     `Papers.«arxiv-2512.09708».exists_monotone_bounded_not_isEMergingFunction_of_two_le`).
   - **Sharp repair**: for `K = 1`, every coordinatewise monotone function is automatically Borel
     measurable (`Papers.«arxiv-2512.09708».measurable_of_monotone_fin_one`), so boundedness by
     `1 + w 0 * (u 0 - 1)` with `0 ≤ w 0 ≤ 1` suffices for `IsEMergingFunction`
     (`Papers.«arxiv-2512.09708».isEMergingFunction_of_monotone_le_affine_fin_one`). For arbitrary
     `K`, adding `Measurable F` restores the sufficiency direction
     (`Papers.«arxiv-2512.09708».isEMergingFunction_of_monotone_measurable_le_affine`).

## Main declarations

- `Papers.«arxiv-2512.09708».indicatorPos`, `Papers.«arxiv-2512.09708».indicatorPosExt`,
  `Papers.«arxiv-2512.09708».measurable_indicatorPos`,
  `Papers.«arxiv-2512.09708».monotone_indicatorPos`,
  `Papers.«arxiv-2512.09708».isEMergingFunction_indicatorPos`,
  `Papers.«arxiv-2512.09708».isGeneralisedEMerging_indicatorPos`.
- `Papers.«arxiv-2512.09708».concaveEnvelopeOn_indicatorPos_zero`,
  `Papers.«arxiv-2512.09708».concaveEnvelopeOn_indicatorPos_of_pos`,
  `Papers.«arxiv-2512.09708».not_isClosed_hypograph_concaveEnvelope_indicatorPos`.
- `Papers.«arxiv-2512.09708».concaveEnvelope_zero_one_eq_zero`,
  `Papers.«arxiv-2512.09708».not_mem_closure_hypograph_zero_one_one`,
  `Papers.«arxiv-2512.09708».not_mem_frontier_hypograph_zero_one_one`,
  `Papers.«arxiv-2512.09708».supporting_affine_domination_without_closedness`,
  `Papers.«arxiv-2512.09708».supporting_affine_domination_indicatorPos`,
  `Papers.«arxiv-2512.09708».supporting_affine_domination_zero`.
- `Papers.«arxiv-2512.09708».exists_not_measurableSet_Ioo_zero_two`,
  `Papers.«arxiv-2512.09708».nonBorelMonotone`,
  `Papers.«arxiv-2512.09708».monotone_nonBorelMonotone`,
  `Papers.«arxiv-2512.09708».nonBorelMonotone_le_one`,
  `Papers.«arxiv-2512.09708».not_measurable_nonBorelMonotone`,
  `Papers.«arxiv-2512.09708».exists_monotone_bounded_not_isEMergingFunction_fin_two`,
  `Papers.«arxiv-2512.09708».exists_monotone_bounded_not_isEMergingFunction_of_two_le`.
- `Papers.«arxiv-2512.09708».measurable_of_monotone_fin_one`,
  `Papers.«arxiv-2512.09708».isEMergingFunction_of_monotone_le_affine_fin_one`,
  `Papers.«arxiv-2512.09708».isEMergingFunction_of_monotone_bounded_fin_one`,
  `Papers.«arxiv-2512.09708».isEMergingFunction_of_monotone_measurable_le_affine`.

## Source correspondence

From `main.tex` (`arXiv:2512.09708v3`):

- Lines `105–113` (proof of Theorem 1): hypograph non-closedness example
  (`Papers.«arxiv-2512.09708».not_isClosed_hypograph_concaveEnvelope_indicatorPos`),
  zero-function boundary example (`Papers.«arxiv-2512.09708».concaveEnvelope_zero_one_eq_zero`),
  and Hahn–Banach separation without closedness
  (`Papers.«arxiv-2512.09708».supporting_affine_domination_without_closedness`).
- Lines `56–57` (background characterization of e-merging functions): `K ≥ 2` measurability
  counterexample
  (`Papers.«arxiv-2512.09708».exists_monotone_bounded_not_isEMergingFunction_fin_two`,
  `Papers.«arxiv-2512.09708».exists_monotone_bounded_not_isEMergingFunction_of_two_le`), `K = 1`
  automatic measurability
  (`Papers.«arxiv-2512.09708».isEMergingFunction_of_monotone_le_affine_fin_one`), and
  general-arity sufficiency
  (`Papers.«arxiv-2512.09708».isEMergingFunction_of_monotone_measurable_le_affine`).
-/

public section

namespace Papers.arxiv_2512_09708

open Filter Function MeasureTheory Set ProbabilityTheory Convex
open scoped Cardinal NNReal Topology

universe u

/-! ### 1. Hypograph closedness and boundary remarks (context for `main.tex` lines 105–113) -/

section HypographErratum

/-- The `1`-dimensional indicator e-merging function `u ↦ 1_{u₀ > 0}`. -/
noncomputable def indicatorPos (u : Fin 1 → ℝ≥0) : ℝ≥0 :=
  if 0 < u 0 then 1 else 0

/-- Definitional expansion of `indicatorPos`. -/
lemma indicatorPos_def (u : Fin 1 → ℝ≥0) :
    indicatorPos u = if 0 < u 0 then 1 else 0 := by
  rw [indicatorPos]

@[simp]
lemma indicatorPos_zero : indicatorPos 0 = 0 := by
  simp [indicatorPos]

/-- Evaluation of `indicatorPos` at a strictly positive coordinate. -/
lemma indicatorPos_of_pos {u : Fin 1 → ℝ≥0} (hu : 0 < u 0) : indicatorPos u = 1 := by
  simp [indicatorPos, hu]

/-- Evaluation of `indicatorPos` at zero coordinate. -/
lemma indicatorPos_of_eq_zero {u : Fin 1 → ℝ≥0} (hu : u 0 = 0) : indicatorPos u = 0 := by
  simp [indicatorPos, hu]

/-- Uniform upper bound `indicatorPos u ≤ 1`. -/
lemma indicatorPos_le_one (u : Fin 1 → ℝ≥0) : indicatorPos u ≤ 1 := by
  by_cases h : 0 < u 0 <;> simp [indicatorPos, h]

/-- Real-valued extension of `indicatorPos` to `Fin 1 → ℝ`, vanishing outside the nonnegative
orthant `{u : Fin 1 → ℝ | ∀ k, 0 ≤ u k}`. -/
noncomputable def indicatorPosExt (u : Fin 1 → ℝ) : ℝ :=
  if h : ∀ k, 0 ≤ u k then (indicatorPos (fun k ↦ ⟨u k, h k⟩) : ℝ) else 0

/-- Definitional expansion of `indicatorPosExt`. -/
lemma indicatorPosExt_def (u : Fin 1 → ℝ) :
    indicatorPosExt u =
      if h : ∀ k, 0 ≤ u k then (indicatorPos (fun k ↦ ⟨u k, h k⟩) : ℝ) else 0 := by
  rw [indicatorPosExt]

/-- Evaluation of `indicatorPosExt` on orthant vectors with strictly positive coordinate. -/
lemma indicatorPosExt_of_pos {u : Fin 1 → ℝ} (hu : ∀ k, 0 ≤ u k) (h0 : 0 < u 0) :
    indicatorPosExt u = 1 := by
  have hpos : (0 : ℝ≥0) < ⟨u 0, hu 0⟩ := h0
  simp [indicatorPosExt, indicatorPos, hu, hpos]

/-- Evaluation of `indicatorPosExt` on orthant vectors with zero coordinate. -/
lemma indicatorPosExt_of_eq_zero {u : Fin 1 → ℝ} (hu : ∀ k, 0 ≤ u k) (h0 : u 0 = 0) :
    indicatorPosExt u = 0 := by
  have hz : ¬ (0 : ℝ≥0) < ⟨u 0, hu 0⟩ := fun hlt ↦ by
    have h1 : (0 : ℝ) < u 0 := hlt
    linarith
  simp [indicatorPosExt, indicatorPos, hu, hz]

@[simp]
lemma indicatorPosExt_zero : indicatorPosExt 0 = 0 :=
  indicatorPosExt_of_eq_zero (fun _ ↦ le_rfl) rfl

/-- Nonnegativity of `indicatorPosExt`. -/
lemma indicatorPosExt_nonneg (u : Fin 1 → ℝ) : 0 ≤ indicatorPosExt u := by
  by_cases h : ∀ k, 0 ≤ u k
  · simp [indicatorPosExt, h]
  · simp [indicatorPosExt, h]

/-- Uniform upper bound `indicatorPosExt u ≤ 1`. -/
lemma indicatorPosExt_le_one (u : Fin 1 → ℝ) : indicatorPosExt u ≤ 1 := by
  by_cases h : ∀ k, 0 ≤ u k
  · have hle := NNReal.coe_le_one.mpr (indicatorPos_le_one fun k ↦ ⟨u k, h k⟩)
    simpa [indicatorPosExt, h] using hle
  · simp [indicatorPosExt, h]

/-- `indicatorPos` is Borel measurable on `Fin 1 → ℝ≥0`. -/
theorem measurable_indicatorPos : Measurable indicatorPos := by
  have hopen : IsOpen {u : Fin 1 → ℝ≥0 | 0 < u 0} :=
    isOpen_Ioi.preimage (continuous_apply 0)
  exact Measurable.ite hopen.measurableSet measurable_const measurable_const

/-- `indicatorPos` is coordinatewise monotone on `Fin 1 → ℝ≥0`. -/
theorem monotone_indicatorPos : Monotone indicatorPos := by
  intro u v huv
  by_cases hu : 0 < u 0
  · have hv : 0 < v 0 := lt_of_lt_of_le hu (huv 0)
    simp [indicatorPos_of_pos hu, indicatorPos_of_pos hv]
  · simp only [indicatorPos, hu, ↓reduceIte]
    exact bot_le

/-- `indicatorPos` is an e-merging function, satisfying all standing hypotheses of the main
theorem. -/
theorem isEMergingFunction_indicatorPos : IsEMergingFunction.{u} indicatorPos := by
  rw [isEMergingFunction_iff]
  refine ⟨monotone_indicatorPos, fun 𝒳 _ ℋ E hE ↦ ?_⟩
  refine (isNullEVariable_one ℋ).mono ?_ fun x ↦ indicatorPos_le_one _
  exact measurable_indicatorPos.comp (Measurable.of_eval fun k ↦ (hE k).measurable)

/-- `indicatorPos` is a generalised e-merging function. -/
theorem isGeneralisedEMerging_indicatorPos : IsGeneralisedEMerging.{u} indicatorPos :=
  isEMergingFunction_indicatorPos.isGeneralisedEMerging

private lemma convex_orthant (K : ℕ) : Convex ℝ {u : Fin K → ℝ | ∀ k, 0 ≤ u k} := by
  intro x hx y hy a b ha hb _ k
  exact add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))

/-- `indicatorPosExt` is already concave on the nonnegative orthant `{u | ∀ k, 0 ≤ u k}`. -/
theorem concaveOn_indicatorPosExt :
    ConcaveOn ℝ {u : Fin 1 → ℝ | ∀ k, 0 ≤ u k} indicatorPosExt := by
  refine ⟨convex_orthant 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : ∀ k, 0 ≤ (a • x + b • y) k := convex_orthant 1 hx hy ha hb hab
  by_cases hpos : 0 < (a • x + b • y) 0
  · rw [indicatorPosExt_of_pos hxy hpos, smul_eq_mul, smul_eq_mul]
    calc a * indicatorPosExt x + b * indicatorPosExt y
        ≤ a * 1 + b * 1 := by
          gcongr
          · exact indicatorPosExt_le_one x
          · exact indicatorPosExt_le_one y
      _ = 1 := by linarith
  · have hsum0 : a * x 0 + b * y 0 = 0 := by
      have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
      linarith [hxy 0]
    have ha0 : a * x 0 = 0 := by
      nlinarith [mul_nonneg ha (hx 0), mul_nonneg hb (hy 0)]
    have hb0 : b * y 0 = 0 := by linarith
    have hax : a * indicatorPosExt x = 0 := by
      rcases mul_eq_zero.mp ha0 with rfl | hx0
      · simp
      · rw [indicatorPosExt_of_eq_zero hx hx0, mul_zero]
    have hby : b * indicatorPosExt y = 0 := by
      rcases mul_eq_zero.mp hb0 with rfl | hy0
      · simp
      · rw [indicatorPosExt_of_eq_zero hy hy0, mul_zero]
    rw [smul_eq_mul, smul_eq_mul, hax, hby, add_zero]
    exact indicatorPosExt_nonneg _

/-- On `{u : Fin 1 → ℝ | ∀ k, 0 ≤ u k}`, the concave envelope of `indicatorPosExt` agrees with
`indicatorPosExt` itself. -/
theorem concaveEnvelopeOn_indicatorPos_eqOn :
    Set.EqOn indicatorPosExt
      (concaveEnvelopeOn {u : Fin 1 → ℝ | ∀ k, 0 ≤ u k} indicatorPosExt)
      {u : Fin 1 → ℝ | ∀ k, 0 ≤ u k} :=
  eqOn_concaveEnvelopeOn (IsConcaveEnvelopeOn.of_concaveOn concaveOn_indicatorPosExt)

/-- The concave envelope of `indicatorPosExt` on the nonnegative orthant vanishes at `0`. -/
theorem concaveEnvelopeOn_indicatorPos_zero :
    concaveEnvelopeOn {u : Fin 1 → ℝ | ∀ k, 0 ≤ u k} indicatorPosExt 0 = 0 := by
  have h0 : (0 : Fin 1 → ℝ) ∈ {u : Fin 1 → ℝ | ∀ k, 0 ≤ u k} := fun _ ↦ le_rfl
  rw [← concaveEnvelopeOn_indicatorPos_eqOn h0, indicatorPosExt_zero]

/-- The concave envelope of `indicatorPosExt` on the nonnegative orthant equals `1` at every
strictly positive point `fun _ ↦ t`. -/
theorem concaveEnvelopeOn_indicatorPos_of_pos {t : ℝ} (ht : 0 < t) :
    concaveEnvelopeOn {u : Fin 1 → ℝ | ∀ k, 0 ≤ u k} indicatorPosExt (fun _ ↦ t) = 1 := by
  have htC : (fun _ : Fin 1 ↦ t) ∈ {u : Fin 1 → ℝ | ∀ k, 0 ≤ u k} := fun _ ↦ ht.le
  rw [← concaveEnvelopeOn_indicatorPos_eqOn htC, indicatorPosExt_of_pos htC ht]

/-- **Example showing hypographs need not be closed**: the hypograph of the concave
envelope of `indicatorPosExt` over `{u : Fin 1 → ℝ | ∀ k, 0 ≤ u k}` is not closed, as witnessed
by `(fun _ ↦ ((n : ℝ) + 1)⁻¹, 1) → (0, 1)`. -/
theorem not_isClosed_hypograph_concaveEnvelope_indicatorPos :
    ¬ IsClosed {p : (Fin 1 → ℝ) × ℝ |
      p.1 ∈ {u : Fin 1 → ℝ | ∀ k, 0 ≤ u k} ∧
        p.2 ≤ concaveEnvelopeOn {u : Fin 1 → ℝ | ∀ k, 0 ≤ u k} indicatorPosExt p.1} := by
  intro hclosed
  let seq : ℕ → (Fin 1 → ℝ) × ℝ := fun n ↦ (fun _ ↦ ((n : ℝ) + 1)⁻¹, 1)
  have hmem : ∀ n : ℕ, seq n ∈ {p : (Fin 1 → ℝ) × ℝ |
      p.1 ∈ {u : Fin 1 → ℝ | ∀ k, 0 ≤ u k} ∧
        p.2 ≤ concaveEnvelopeOn {u : Fin 1 → ℝ | ∀ k, 0 ≤ u k} indicatorPosExt p.1} := by
    intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    refine ⟨fun _ ↦ hpos.le, ?_⟩
    rw [concaveEnvelopeOn_indicatorPos_of_pos hpos]
  have htend_fst : Tendsto (fun n : ℕ ↦ (fun _ : Fin 1 ↦ ((n : ℝ) + 1)⁻¹)) atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro _
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto seq atTop (nhds ((0 : Fin 1 → ℝ), (1 : ℝ))) :=
    htend_fst.prodMk_nhds tendsto_const_nhds
  have hlim := hclosed.mem_of_tendsto htend (Eventually.of_forall hmem)
  have hle : (1 : ℝ) ≤ 0 := hlim.2.trans_eq concaveEnvelopeOn_indicatorPos_zero
  norm_num at hle

private lemma concaveEnvelopeOn_zero_eqOn (K : ℕ) :
    Set.EqOn (0 : (Fin K → ℝ) → ℝ)
      (concaveEnvelopeOn {u : Fin K → ℝ | ∀ k, 0 ≤ u k} 0)
      {u : Fin K → ℝ | ∀ k, 0 ≤ u k} :=
  eqOn_concaveEnvelopeOn (IsConcaveEnvelopeOn.of_concaveOn (concaveOn_const 0 (convex_orthant K)))

/-- **Zero-function boundary example**: for `F = 0`, the concave envelope on the
nonnegative orthant evaluates to `0 < 1` at `fun _ ↦ 1`, so `((fun _ ↦ 1), 1)` cannot lie on the
boundary of the hypograph. -/
theorem concaveEnvelope_zero_one_eq_zero (K : ℕ) :
    concaveEnvelopeOn {u : Fin K → ℝ | ∀ k, 0 ≤ u k} 0 (fun _ ↦ 1) = 0 :=
  (concaveEnvelopeOn_zero_eqOn K (fun _ ↦ zero_le_one)).symm

/-- For `F = 0`, the point `((fun _ ↦ 1), 1)` does not even lie in the closure of the hypograph of
the concave envelope on `{u : Fin K → ℝ | ∀ k, 0 ≤ u k}`. -/
theorem not_mem_closure_hypograph_zero_one_one (K : ℕ) :
    ((fun _ : Fin K ↦ (1 : ℝ)), (1 : ℝ)) ∉
      closure {p : (Fin K → ℝ) × ℝ |
        p.1 ∈ {u : Fin K → ℝ | ∀ k, 0 ≤ u k} ∧
          p.2 ≤ concaveEnvelopeOn {u : Fin K → ℝ | ∀ k, 0 ≤ u k} 0 p.1} := by
  intro hmem
  have hopen : IsOpen ((Set.univ : Set (Fin K → ℝ)) ×ˢ Set.Ioi (0 : ℝ)) :=
    isOpen_univ.prod isOpen_Ioi
  have hpt : ((fun _ : Fin K ↦ (1 : ℝ)), (1 : ℝ)) ∈
      (Set.univ : Set (Fin K → ℝ)) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨mem_univ _, zero_lt_one⟩
  obtain ⟨⟨u, t⟩, ⟨_, ht⟩, huC, hle⟩ := mem_closure_iff.mp hmem _ hopen hpt
  rw [← concaveEnvelopeOn_zero_eqOn K huC] at hle
  exact ht.not_ge hle

/-- Consequently, for `F = 0`, `((fun _ ↦ 1), 1)` does not lie on the topological frontier of the
hypograph. -/
theorem not_mem_frontier_hypograph_zero_one_one (K : ℕ) :
    ((fun _ : Fin K ↦ (1 : ℝ)), (1 : ℝ)) ∉
      frontier {p : (Fin K → ℝ) × ℝ |
        p.1 ∈ {u : Fin K → ℝ | ∀ k, 0 ≤ u k} ∧
          p.2 ≤ concaveEnvelopeOn {u : Fin K → ℝ | ∀ k, 0 ≤ u k} 0 p.1} :=
  fun hmem ↦ not_mem_closure_hypograph_zero_one_one K hmem.1

/-- **Supporting affine domination without closedness**: any nonnegative concave function `g` on
the nonnegative
orthant `{u : Fin K → ℝ | ∀ k, 0 ≤ u k}` satisfying `g (fun _ ↦ 1) ≤ 1` admits a supporting
affine majorant `1 + ∑ k, w k * (u k - 1)` with `∀ k, 0 ≤ w k` and `∑ k, w k ≤ 1`, proved via
`Papers.«arxiv-2512.09708».exists_supporting_affine_majorant_pi_of_nonneg` without hypograph
closedness or equality at `fun _ ↦ 1`. -/
theorem supporting_affine_domination_without_closedness {K : ℕ} {g : (Fin K → ℝ) → ℝ}
    (hg : ConcaveOn ℝ {u : Fin K → ℝ | ∀ k, 0 ≤ u k} g)
    (hgnn : ∀ u ∈ {u : Fin K → ℝ | ∀ k, 0 ≤ u k}, 0 ≤ g u)
    (hg1 : g (fun _ ↦ 1) ≤ 1) :
    ∃ w : Fin K → ℝ, (∀ k, 0 ≤ w k) ∧ (∑ k, w k ≤ 1) ∧
      ∀ u ∈ {u : Fin K → ℝ | ∀ k, 0 ≤ u k}, g u ≤ 1 + ∑ k, w k * (u k - 1) := by
  let C : Set (Fin K → ℝ) := {u : Fin K → ℝ | ∀ k, 0 ≤ u k}
  have hint : (fun _ : Fin K ↦ (1 : ℝ)) ∈ interior C := by
    let U : Set (Fin K → ℝ) := ⋂ k : Fin K, (fun u : Fin K → ℝ ↦ u k) ⁻¹' Set.Ioi 0
    have hUopen : IsOpen U :=
      isOpen_iInter_of_finite fun k ↦ isOpen_Ioi.preimage (continuous_apply k)
    have hUsub : U ⊆ C := fun u hu k ↦ le_of_lt (mem_iInter.mp hu k)
    exact interior_maximal hUsub hUopen (mem_iInter.mpr fun _ ↦ zero_lt_one)
  obtain ⟨w, hw₀⟩ := exists_supporting_affine_majorant_pi_of_nonneg hint hg hgnn
  have hw : ∀ u ∈ C, g u ≤ 1 + ∑ k, w k * (u k - 1) := fun u hu ↦ by
    have h := hw₀ u hu
    linarith
  have hGnn : ∀ u ∈ C, 0 ≤ 1 + ∑ k, w k * (u k - 1) := fun u hu ↦ (hgnn u hu).trans (hw u hu)
  have hsum : ∑ k, w k ≤ 1 := by
    have h0 := hGnn 0 (fun _ ↦ le_rfl)
    simp only [Pi.zero_apply, zero_sub, mul_neg, mul_one, Finset.sum_neg_distrib] at h0
    linarith
  have hw0 : ∀ k, 0 ≤ w k := by
    intro j
    by_contra hj
    push Not at hj
    let u : Fin K → ℝ := fun k ↦ if k = j then 1 - 2 / w j else 1
    have huC : u ∈ C := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        have hneg : 2 / w k < 0 := div_neg_of_pos_of_neg two_pos hj
        simp only [u, ↓reduceIte]
        linarith
      · simp [u, hkj]
    have hval := hGnn u huC
    have hsingle : ∑ k, w k * (u k - 1) = -2 := by
      rw [Finset.sum_eq_single j]
      · simp only [u, ↓reduceIte]
        have hj_ne : w j ≠ 0 := hj.ne
        field_simp
        ring
      · intro k _ hkj
        simp [u, hkj]
      · intro hj_not
        exact False.elim (hj_not (Finset.mem_univ j))
    rw [hsingle] at hval
    linarith
  exact ⟨w, hw0, hsum, hw⟩

/-- Instantiation of `supporting_affine_domination_without_closedness` to
`concaveEnvelopeOn {u | ∀ k, 0 ≤ u k} indicatorPosExt`, whose hypograph is not closed. -/
theorem supporting_affine_domination_indicatorPos :
    ∃ w : Fin 1 → ℝ, (∀ k, 0 ≤ w k) ∧ (∑ k, w k ≤ 1) ∧
      ∀ u ∈ {u : Fin 1 → ℝ | ∀ k, 0 ≤ u k},
        concaveEnvelopeOn {u : Fin 1 → ℝ | ∀ k, 0 ≤ u k} indicatorPosExt u ≤
          1 + ∑ k, w k * (u k - 1) := by
  refine supporting_affine_domination_without_closedness ?_ ?_ ?_
  · exact concaveOn_indicatorPosExt.congr
      (fun u hu ↦ concaveEnvelopeOn_indicatorPos_eqOn hu)
  · intro u hu
    rw [← concaveEnvelopeOn_indicatorPos_eqOn hu]
    exact indicatorPosExt_nonneg u
  · rw [concaveEnvelopeOn_indicatorPos_of_pos zero_lt_one]

/-- Instantiation of `supporting_affine_domination_without_closedness` to
`concaveEnvelopeOn {u | ∀ k, 0 ≤ u k} 0`, where the value at `fun _ ↦ 1` is `0 < 1`. -/
theorem supporting_affine_domination_zero (K : ℕ) :
    ∃ w : Fin K → ℝ, (∀ k, 0 ≤ w k) ∧ (∑ k, w k ≤ 1) ∧
      ∀ u ∈ {u : Fin K → ℝ | ∀ k, 0 ≤ u k},
        concaveEnvelopeOn {u : Fin K → ℝ | ∀ k, 0 ≤ u k} 0 u ≤
          1 + ∑ k, w k * (u k - 1) := by
  refine supporting_affine_domination_without_closedness ?_ (fun u hu ↦ ?_) ?_
  · exact (concaveOn_const 0 (convex_orthant K)).congr (concaveEnvelopeOn_zero_eqOn K)
  · rw [← concaveEnvelopeOn_zero_eqOn K hu]
    exact le_rfl
  · rw [concaveEnvelope_zero_one_eq_zero]
    exact zero_le_one

end HypographErratum

/-! ### 2. Borel measurability in `main.tex` lines 56–57 for `K ≥ 2` vs `K = 1` -/

section BorelMeasurabilityErratum

/-- Cardinality proof of the existence of a non-Borel subset `S ⊆ (0, 2)` in `ℝ`. -/
theorem exists_not_measurableSet_Ioo_zero_two :
    ∃ S : Set ℝ, S ⊆ Set.Ioo (0 : ℝ) 2 ∧ ¬ MeasurableSet S := by
  by_contra h_all
  push Not at h_all
  let 𝒢 : Set (Set ℝ) := ⋃ a : ℚ, {Set.Iio (a : ℝ)}
  have h𝒢_cnt : 𝒢.Countable := Set.countable_iUnion fun _ ↦ Set.countable_singleton _
  have h𝒢_card : #𝒢 ≤ 𝔠 :=
    (Cardinal.le_aleph0_iff_set_countable.mpr h𝒢_cnt).trans Cardinal.aleph0_le_continuum
  have hmeas_gen :
      #{t : Set ℝ | @MeasurableSet ℝ (MeasurableSpace.generateFrom 𝒢) t} ≤ 𝔠 :=
    MeasurableSpace.cardinal_measurableSet_le_continuum h𝒢_card
  have hm_eq : Real.measurableSpace = MeasurableSpace.generateFrom 𝒢 :=
    BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iio_rat
  have hmeas_card : #{t : Set ℝ | MeasurableSet t} ≤ 𝔠 := by
    convert hmeas_gen using 3
    rw [hm_eq]
  let ι : Set (Set.Ioo (0 : ℝ) 2) → {t : Set ℝ | MeasurableSet t} :=
    fun T ↦ ⟨((↑) : Set.Ioo (0 : ℝ) 2 → ℝ) '' T,
      h_all _ (Subtype.coe_image_subset (Set.Ioo (0 : ℝ) 2) T)⟩
  have hι_inj : Injective ι := by
    intro T₁ T₂ hT
    have himg : ((↑) : Set.Ioo (0 : ℝ) 2 → ℝ) '' T₁ = ((↑) : Set.Ioo (0 : ℝ) 2 → ℝ) '' T₂ :=
      congrArg Subtype.val hT
    exact (Set.image_injective.mpr Subtype.coe_injective) himg
  have hpow_le : (2 : Cardinal) ^ #(Set.Ioo (0 : ℝ) 2) ≤ 𝔠 := by
    calc (2 : Cardinal) ^ #(Set.Ioo (0 : ℝ) 2)
        = #(Set (Set.Ioo (0 : ℝ) 2)) := (Cardinal.mk_set).symm
      _ ≤ #{t : Set ℝ | MeasurableSet t} := Cardinal.mk_le_of_injective hι_inj
      _ ≤ 𝔠 := hmeas_card
  rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 2)] at hpow_le
  exact (Cardinal.cantor 𝔠).not_ge hpow_le

/-- Coordinatewise monotone function on `Fin 2 → ℝ≥0` encoding an arbitrary subset `S : Set ℝ`
along the anti-diagonal `u 0 + u 1 = 2`. -/
noncomputable def nonBorelMonotone (S : Set ℝ) (u : Fin 2 → ℝ≥0) : ℝ≥0 :=
  @ite ℝ≥0 ((u 0 : ℝ) + (u 1 : ℝ) < 2) (Classical.propDecidable _) 0
    (@ite ℝ≥0 ((u 0 : ℝ) + (u 1 : ℝ) = 2) (Classical.propDecidable _)
      (@ite ℝ≥0 ((u 0 : ℝ) ∈ S) (Classical.propDecidable _) (3 / 4) (1 / 2)) 1)

/-- Definitional expansion of `nonBorelMonotone`. -/
lemma nonBorelMonotone_def (S : Set ℝ) (u : Fin 2 → ℝ≥0) :
    nonBorelMonotone S u =
      @ite ℝ≥0 ((u 0 : ℝ) + (u 1 : ℝ) < 2) (Classical.propDecidable _) 0
        (@ite ℝ≥0 ((u 0 : ℝ) + (u 1 : ℝ) = 2) (Classical.propDecidable _)
          (@ite ℝ≥0 ((u 0 : ℝ) ∈ S) (Classical.propDecidable _) (3 / 4) (1 / 2)) 1) := by
  rw [nonBorelMonotone]

/-- Evaluation of `nonBorelMonotone S` below the line `u 0 + u 1 = 2`. -/
lemma nonBorelMonotone_of_add_lt {S : Set ℝ} {u : Fin 2 → ℝ≥0}
    (h : (u 0 : ℝ) + (u 1 : ℝ) < 2) : nonBorelMonotone S u = 0 := by
  rw [nonBorelMonotone_def]
  exact ite_eq_left h

/-- Evaluation of `nonBorelMonotone S` on `u 0 + u 1 = 2` when `u 0 ∈ S`. -/
lemma nonBorelMonotone_of_add_eq_mem {S : Set ℝ} {u : Fin 2 → ℝ≥0}
    (h : (u 0 : ℝ) + (u 1 : ℝ) = 2) (hS : (u 0 : ℝ) ∈ S) :
    nonBorelMonotone S u = 3 / 4 := by
  rw [nonBorelMonotone_def, ite_eq_right h.not_lt, ite_eq_left h, ite_eq_left hS]

/-- Evaluation of `nonBorelMonotone S` on `u 0 + u 1 = 2` when `u 0 ∉ S`. -/
lemma nonBorelMonotone_of_add_eq_notMem {S : Set ℝ} {u : Fin 2 → ℝ≥0}
    (h : (u 0 : ℝ) + (u 1 : ℝ) = 2) (hS : (u 0 : ℝ) ∉ S) :
    nonBorelMonotone S u = 1 / 2 := by
  rw [nonBorelMonotone_def, ite_eq_right h.not_lt, ite_eq_left h, ite_eq_right hS]

/-- Evaluation of `nonBorelMonotone S` strictly above the line `u 0 + u 1 = 2`. -/
lemma nonBorelMonotone_of_two_lt {S : Set ℝ} {u : Fin 2 → ℝ≥0}
    (h : 2 < (u 0 : ℝ) + (u 1 : ℝ)) : nonBorelMonotone S u = 1 := by
  rw [nonBorelMonotone_def, ite_eq_right h.not_gt, ite_eq_right h.ne']

/-- Uniform upper bound `nonBorelMonotone S u ≤ 1`. -/
lemma nonBorelMonotone_le_one (S : Set ℝ) (u : Fin 2 → ℝ≥0) : nonBorelMonotone S u ≤ 1 := by
  classical
  rcases lt_trichotomy ((u 0 : ℝ) + (u 1 : ℝ)) 2 with hlt | heq | hgt
  · rw [nonBorelMonotone_of_add_lt hlt]
    exact zero_le_one
  · by_cases hS : (u 0 : ℝ) ∈ S
    · rw [nonBorelMonotone_of_add_eq_mem heq hS, ← NNReal.coe_le_coe]
      norm_num
    · rw [nonBorelMonotone_of_add_eq_notMem heq hS, ← NNReal.coe_le_coe]
      norm_num
  · rw [nonBorelMonotone_of_two_lt hgt]

/-- For every subset `S : Set ℝ`, `nonBorelMonotone S` is coordinatewise monotone on
`Fin 2 → ℝ≥0`. -/
theorem monotone_nonBorelMonotone (S : Set ℝ) : Monotone (nonBorelMonotone S) := by
  classical
  intro u v huv
  have hsum : (u 0 : ℝ) + (u 1 : ℝ) ≤ (v 0 : ℝ) + (v 1 : ℝ) :=
    add_le_add (NNReal.coe_le_coe.mpr (huv 0)) (NNReal.coe_le_coe.mpr (huv 1))
  rcases lt_trichotomy ((u 0 : ℝ) + (u 1 : ℝ)) 2 with hu_lt | hu_eq | hu_gt
  · rw [nonBorelMonotone_of_add_lt hu_lt]
    exact bot_le
  · rcases lt_trichotomy ((v 0 : ℝ) + (v 1 : ℝ)) 2 with hv_lt | hv_eq | hv_gt
    · linarith
    · have h0 : u 0 = v 0 := NNReal.coe_injective (by
        linarith [NNReal.coe_le_coe.mpr (huv 0), NNReal.coe_le_coe.mpr (huv 1)])
      have h1 : u 1 = v 1 := NNReal.coe_injective (by
        linarith [NNReal.coe_le_coe.mpr (huv 0), NNReal.coe_le_coe.mpr (huv 1)])
      have huv_eq : u = v := funext fun i ↦ by
        fin_cases i
        · exact h0
        · exact h1
      rw [huv_eq]
    · rw [nonBorelMonotone_of_two_lt hv_gt]
      exact nonBorelMonotone_le_one S u
  · have hv_gt : 2 < (v 0 : ℝ) + (v 1 : ℝ) := hu_gt.trans_le hsum
    rw [nonBorelMonotone_of_two_lt hu_gt, nonBorelMonotone_of_two_lt hv_gt]

/-- When `S ⊆ Set.Ioo (0 : ℝ) 2` is not Borel measurable, `nonBorelMonotone S` is not Borel
measurable on `Fin 2 → ℝ≥0`. -/
theorem not_measurable_nonBorelMonotone {S : Set ℝ} (hsub : S ⊆ Set.Ioo (0 : ℝ) 2)
    (hnot : ¬ MeasurableSet S) : ¬ Measurable (nonBorelMonotone S) := by
  intro hm
  let φ : ℝ → Fin 2 → ℝ≥0 := fun x ↦ ![Real.toNNReal x, Real.toNNReal (2 - x)]
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_real_toNNReal
    · exact continuous_real_toNNReal.comp (continuous_const.sub continuous_id)
  have hpre : φ ⁻¹' (nonBorelMonotone S ⁻¹' {(3 / 4 : ℝ≥0)}) = S := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hx
      rcases le_or_gt x 0 with hx0 | hx0
      · have hto0 : (φ x 0 : ℝ) = 0 := by simp [φ, Real.toNNReal_of_nonpos hx0]
        have hto1 : (φ x 1 : ℝ) = 2 - x := by
          simpa [φ] using Real.coe_toNNReal (2 - x) (by linarith)
        rcases lt_or_eq_of_le hx0 with hxlt | rfl
        · have hgt : 2 < (φ x 0 : ℝ) + (φ x 1 : ℝ) := by linarith
          rw [nonBorelMonotone_of_two_lt hgt] at hx
          norm_num at hx
        · have heq : (φ 0 0 : ℝ) + (φ 0 1 : ℝ) = 2 := by linarith
          have h0_not : (φ 0 0 : ℝ) ∉ S := fun hmem ↦ by
            have := (hsub hmem).1
            linarith
          rw [nonBorelMonotone_of_add_eq_notMem heq h0_not] at hx
          norm_num at hx
      · rcases le_or_gt 2 x with hx2 | hx2
        · have hto0 : (φ x 0 : ℝ) = x := by
            simpa [φ] using Real.coe_toNNReal x hx0.le
          have hto1 : (φ x 1 : ℝ) = 0 := by
            simp [φ, Real.toNNReal_of_nonpos (by linarith : 2 - x ≤ 0)]
          rcases lt_or_eq_of_le hx2 with hxgt | rfl
          · have hgt : 2 < (φ x 0 : ℝ) + (φ x 1 : ℝ) := by linarith
            rw [nonBorelMonotone_of_two_lt hgt] at hx
            norm_num at hx
          · have heq : (φ 2 0 : ℝ) + (φ 2 1 : ℝ) = 2 := by linarith
            have h2_not : (φ 2 0 : ℝ) ∉ S := fun hmem ↦ by
              have := (hsub hmem).2
              linarith
            rw [nonBorelMonotone_of_add_eq_notMem heq h2_not] at hx
            norm_num at hx
        · have hto0 : (φ x 0 : ℝ) = x := by
            simpa [φ] using Real.coe_toNNReal x hx0.le
          have hto1 : (φ x 1 : ℝ) = 2 - x := by
            simpa [φ] using Real.coe_toNNReal (2 - x) (by linarith)
          have heq : (φ x 0 : ℝ) + (φ x 1 : ℝ) = 2 := by linarith
          by_contra hxS
          have hx_not : (φ x 0 : ℝ) ∉ S := by simpa [hto0] using hxS
          rw [nonBorelMonotone_of_add_eq_notMem heq hx_not] at hx
          norm_num at hx
    · intro hxS
      obtain ⟨hx0, hx2⟩ := hsub hxS
      have hto0 : (φ x 0 : ℝ) = x := by simpa [φ] using Real.coe_toNNReal x hx0.le
      have hto1 : (φ x 1 : ℝ) = 2 - x := by
        simpa [φ] using Real.coe_toNNReal (2 - x) (by linarith)
      have heq : (φ x 0 : ℝ) + (φ x 1 : ℝ) = 2 := by linarith
      exact nonBorelMonotone_of_add_eq_mem heq (by simpa [hto0] using hxS)
  have hmeas_S : MeasurableSet S := by
    rw [← hpre]
    exact (hm (measurableSet_singleton (3 / 4 : ℝ≥0))).preimage hφ_cont.measurable
  exact hnot hmeas_S

/-- **Counterexample for `K = 2` (`main.tex` lines 56–57)**: there exists a coordinatewise monotone
function `F : (Fin 2 → ℝ≥0) → ℝ≥0` bounded by `1` (hence dominated by the `w = 0` affine form)
that is not an e-merging function because it is not Borel measurable. -/
theorem exists_monotone_bounded_not_isEMergingFunction_fin_two :
    ∃ F : (Fin 2 → ℝ≥0) → ℝ≥0,
      Monotone F ∧ (∀ u, (F u : ℝ) ≤ 1) ∧ ¬ IsEMergingFunction.{u} F := by
  obtain ⟨S, hsub, hnot⟩ := exists_not_measurableSet_Ioo_zero_two
  refine ⟨nonBorelMonotone S, monotone_nonBorelMonotone S,
    fun u ↦ NNReal.coe_le_one.mpr (nonBorelMonotone_le_one S u), fun hF ↦ ?_⟩
  exact not_measurable_nonBorelMonotone hsub hnot hF.measurable

/-- Extension of the counterexample to every arity `K ≥ 2`: without Borel measurability, the
reverse implication of `main.tex` lines 56–57 fails for all `K ≥ 2`. -/
theorem exists_monotone_bounded_not_isEMergingFunction_of_two_le {K : ℕ} (hK : 2 ≤ K) :
    ∃ F : (Fin K → ℝ≥0) → ℝ≥0,
      Monotone F ∧ (∀ u, (F u : ℝ) ≤ 1) ∧ ¬ IsEMergingFunction.{u} F := by
  obtain ⟨S, hsub, hnot⟩ := exists_not_measurableSet_Ioo_zero_two
  let proj : (Fin K → ℝ≥0) → (Fin 2 → ℝ≥0) := fun u i ↦ u ⟨i.1, by omega⟩
  let F : (Fin K → ℝ≥0) → ℝ≥0 := fun u ↦ nonBorelMonotone S (proj u)
  refine ⟨F, fun u v huv ↦ monotone_nonBorelMonotone S fun i ↦ huv _,
    fun u ↦ NNReal.coe_le_one.mpr (nonBorelMonotone_le_one S _), fun hF ↦ ?_⟩
  let ι : (Fin 2 → ℝ≥0) → (Fin K → ℝ≥0) :=
    fun v k ↦ if hk : k.1 < 2 then v ⟨k.1, hk⟩ else 0
  have hι_cont : Continuous ι := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k.1 < 2
    · simp only [ι, hk, ↓reduceDIte]
      exact continuous_apply (⟨k.1, hk⟩ : Fin 2)
    · simp only [ι, hk, ↓reduceDIte]
      exact continuous_const
  have hcomp : nonBorelMonotone S = F ∘ ι := by
    ext v
    have hproj : proj (ι v) = v := funext fun i ↦ by
      simp only [proj, ι, i.isLt, ↓reduceDIte, Fin.eta]
    simp [F, hproj]
  have hmeas_nb : Measurable (nonBorelMonotone S) := by
    rw [hcomp]
    exact hF.measurable.comp hι_cont.measurable
  exact not_measurable_nonBorelMonotone hsub hnot hmeas_nb

/-- **Contrast for `K = 1`**: every monotone function `(Fin 1 → ℝ≥0) → ℝ≥0` is automatically
Borel measurable. -/
theorem measurable_of_monotone_fin_one {F : (Fin 1 → ℝ≥0) → ℝ≥0} (hF : Monotone F) :
    Measurable F := by
  let g : ℝ≥0 → ℝ≥0 := fun x ↦ F (fun _ ↦ x)
  have hg : Monotone g := fun _ _ hxy ↦ hF (fun _ ↦ hxy)
  have hEq : F = fun u ↦ g (u 0) :=
    funext fun u ↦ congrArg F (funext fun k ↦ by fin_cases k; rfl)
  rw [hEq]
  exact hg.measurable.comp (measurable_pi_apply 0)

/-- **Sharp repair for general `K`**: adding Borel measurability of `F` restores the sufficiency
direction of `main.tex` lines 56–57 for every arity `K`. -/
theorem isEMergingFunction_of_monotone_measurable_le_affine {K : ℕ}
    {F : (Fin K → ℝ≥0) → ℝ≥0} (hmono : Monotone F) (hmeas : Measurable F)
    {w : Fin K → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k ≤ 1)
    (hle : ∀ u, (F u : ℝ) ≤ 1 + ∑ k, w k * ((u k : ℝ) - 1)) :
    IsEMergingFunction.{u} F := by
  rw [isEMergingFunction_iff]
  have hgen : IsGeneralisedEMerging.{u} F :=
    isGeneralisedEMerging_of_le_affine.{u} hmeas hw0 hw1 hle
  exact ⟨hmono, fun _ _ _ _ hE ↦ hgen.isNullEVariable hE⟩

/-- **Sharp repair for `K = 1`**: when `K = 1`, coordinatewise monotonicity and domination by
`1 + w 0 * (u 0 - 1)` with `0 ≤ w 0 ≤ 1` imply `IsEMergingFunction` without an explicit Borel
measurability assumption. -/
theorem isEMergingFunction_of_monotone_le_affine_fin_one {F : (Fin 1 → ℝ≥0) → ℝ≥0}
    (hmono : Monotone F) {w : Fin 1 → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k ≤ 1)
    (hle : ∀ u, (F u : ℝ) ≤ 1 + ∑ k, w k * ((u k : ℝ) - 1)) :
    IsEMergingFunction.{u} F :=
  isEMergingFunction_of_monotone_measurable_le_affine hmono (measurable_of_monotone_fin_one hmono)
    hw0 hw1 hle

/-- In particular, any monotone function `(Fin 1 → ℝ≥0) → ℝ≥0` bounded by `1` is an e-merging
function, contrasting with `exists_monotone_bounded_not_isEMergingFunction_fin_two`. -/
theorem isEMergingFunction_of_monotone_bounded_fin_one {F : (Fin 1 → ℝ≥0) → ℝ≥0}
    (hmono : Monotone F) (hbd : ∀ u, (F u : ℝ) ≤ 1) :
    IsEMergingFunction.{u} F :=
  isEMergingFunction_of_monotone_le_affine_fin_one hmono (w := 0) (fun _ ↦ le_rfl)
    (by simp) (fun u ↦ by simpa using hbd u)

end BorelMeasurabilityErratum

end Papers.arxiv_2512_09708
