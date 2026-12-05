/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Boubacar Bangoura, Saverio
   Bolognani, Nicolas Lanzetti, Florian Dörfler, "Hedging against Black Swans in Day-Ahead
   Energy Markets", arXiv:2510.14328 (v1), https://arxiv.org/abs/2510.14328, DOI:
   https://doi.org/10.1016/j.epsr.2026.113788. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14328.LiftingBridge

/-!
# Finite-Dimensional Convex, Linear Programming, and Minimax Reformulations

Polyhedral convex and linear programming reformulations of the 6D OT-DRO day-ahead wind nomination
problem together with uniform revenue upper bounds and outer minimax equivalence
(`arXiv:2510.14328v1`, Section 4.4):

1. **Inner convex and LP reformulations**: exact dual equivalence for general conjugate norms
   `[p.HolderConjugate q]` (`le_droPrimalObj6D_iff_convex`,
   `calibratedEmpirical_le_droPrimalObj6D_convex_iff`), and explicit linear programming
   reformulation at `p = 1` (`le_droPrimalObj6D_l1_iff_lp`,
   `calibratedEmpirical_le_droPrimalObj6D_l1_iff_lp`).
2. **Uniform profit bounds and outer minimax equivalence**: pointwise and DRO upper bounds under
   `r^- ≤ s ≤ r^+` (`liftedProfit_le_max_of_price_order`, `droPrimalObj6D_le_sum_g_mul_s`,
   `bddAbove_range_droPrimalObj6D`), outer minimax reformulation
   (`sSup_range_droPrimalObj6D_eq_neg_sInf`, `sSup_range_droPrimalObj6D_l1_eq_neg_sInf_lp`), and
   global/constrained optimal nomination equivalence (`isMaxOn_droPrimalObj6D_l1_iff`).

## Main declarations

- `Papers.arxiv_2510_14328.le_droPrimalObj6D_iff_convex`,
  `Papers.arxiv_2510_14328.le_droPrimalObj6D_l1_iff_lp`,
  `Papers.arxiv_2510_14328.calibratedEmpirical_le_droPrimalObj6D_convex_iff`,
  `Papers.arxiv_2510_14328.calibratedEmpirical_le_droPrimalObj6D_l1_iff_lp`.
- `Papers.arxiv_2510_14328.liftedProfit_le_max_of_price_order`,
  `Papers.arxiv_2510_14328.droPrimalObj6D_le_sum_g_mul_s`,
  `Papers.arxiv_2510_14328.bddAbove_range_droPrimalObj6D`,
  `Papers.arxiv_2510_14328.sSup_range_droPrimalObj6D_eq_neg_sInf`,
  `Papers.arxiv_2510_14328.sSup_range_droPrimalObj6D_l1_eq_neg_sInf_lp`,
  `Papers.arxiv_2510_14328.isMaxOn_droPrimalObj6D_l1_iff`.

## Source correspondence

Source: `arXiv:2510.14328v1` (*Hedging against Black Swans in Day-Ahead Energy Markets*):

- Finite convex and LP reformulations (`main.tex:367-395`):
  `le_droPrimalObj6D_iff_convex`, `le_droPrimalObj6D_l1_iff_lp`,
  `calibratedEmpirical_le_droPrimalObj6D_convex_iff`,
  `calibratedEmpirical_le_droPrimalObj6D_l1_iff_lp`,
  `sSup_range_droPrimalObj6D_eq_neg_sInf`, `sSup_range_droPrimalObj6D_l1_eq_neg_sInf_lp`,
  `isMaxOn_droPrimalObj6D_l1_iff`.
- Perfect-foresight revenue upper bound (`r^- ≤ s ≤ r^+`, `main.tex:125`):
  `liftedProfit_le_max_of_price_order`, `droPrimalObj6D_le_sum_g_mul_s`,
  `bddAbove_range_droPrimalObj6D`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_14328

open Filter MeasureTheory Set
open scoped ENNReal Matrix

/-! ### 1. Inner finite-dimensional convex and LP reformulations -/

section ConvexAndLPReformulation

private lemma liftedProfit_eq_neg_finsetSup (n : ℝ) (v : Fin 6 → ℝ) :
    liftedProfit n v =
      -(Finset.univ.sup' Finset.univ_nonempty
        fun j : Fin 2 ↦ nominationLossFamily n j ⬝ᵥ v + 0) := by
  rw [liftedProfit_def, liftedLoss_def]
  simp only [add_zero]

/-- **Exact finite-dimensional convex reformulation (`main.tex:367-393`)**: for any nonempty
matrix polyhedron `Ξ = Matrix.matrixPolyhedron C dVec`, empirical anchor `ξHat` in `Ξ`,
weight vector `w`, conjugate norms `[p.HolderConjugate q]`, and radius `0 ≤ ε`, worst-case
expected profit is at least `obj` iff there exist `lam ≥ 0`, `s : κ → ℝ`, and `γ₁, γ₂ : κ → m → ℝ`
solving the dual convex program. -/
theorem le_droPrimalObj6D_iff_convex
    {κ m : Type*} [Fintype κ] [Fintype m] {C : Matrix m (Fin 6) ℝ} {dVec : m → ℝ}
    {ξHat : κ → Fin 6 → ℝ} (hξ : ∀ i : κ, ξHat i ∈ Matrix.matrixPolyhedron C dVec)
    {w : κ → ℝ} (hw : IsWeightVec w) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {ε : ℝ} (hε : 0 ≤ ε) (n obj : ℝ) :
    obj ≤ droPrimalObj6D p (WithLp.toLp p '' Matrix.matrixPolyhedron C dVec)
        (finiteProbMeasure (WithLp.toLp p ∘ ξHat) w) ε n ↔
      ∃ (lam : ℝ) (s : κ → ℝ) (γ₁ γ₂ : κ → m → ℝ),
        0 ≤ lam ∧
        obj ≤ -(lam * ε + ∑ i : κ, w i * s i) ∧
        ∀ i : κ,
          0 ≤ γ₁ i ∧
          0 ≤ γ₂ i ∧
          nominationLossVec₁ n ⬝ᵥ ξHat i + γ₁ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          nominationLossVec₂ n ⬝ᵥ ξHat i + γ₂ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          ‖WithLp.toLp q (Cᵀ *ᵥ γ₁ i - nominationLossVec₁ n)‖ ≤ lam ∧
          ‖WithLp.toLp q (Cᵀ *ᵥ γ₂ i - nominationLossVec₂ n)‖ ≤ lam := by
  have heq : droPrimalObj6D p (WithLp.toLp p '' Matrix.matrixPolyhedron C dVec)
      (finiteProbMeasure (WithLp.toLp p ∘ ξHat) w) ε n =
      sInf ((fun Q ↦ ∫ v : PiLp p (fun _ : Fin 6 ↦ ℝ),
          -(Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)
            fun j ↦ nominationLossFamily n j ⬝ᵥ WithLp.ofLp v + (0 : Fin 2 → ℝ) j) ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1
          (WithLp.toLp p '' Matrix.matrixPolyhedron C dVec)
          (finiteProbMeasure (WithLp.toLp p ∘ ξHat) w) ε) := by
    rw [droPrimalObj6D_def]
    simp_rw [liftedProfit_eq_neg_finsetSup, Pi.zero_apply]
  rw [heq, Optimization.le_sInf_integral_neg_finsetSup_wassersteinAmbiguityBall_iff (q := q)
    (k := Fin 2) Finset.univ_nonempty hξ hw hε (nominationLossFamily n) 0 obj]
  constructor
  · rintro ⟨lam, s, γ, hlam, hobj, hcon⟩
    refine ⟨lam, s, fun i ↦ γ i 0, fun i ↦ γ i 1, hlam, hobj, fun i ↦ ?_⟩
    have h0 := hcon i 0
    have h1 := hcon i 1
    simp only [nominationLossFamily_zero, nominationLossFamily_one, Pi.zero_apply, add_zero]
      at h0 h1
    exact ⟨h0.1, h1.1, h0.2.1, h1.2.1, h0.2.2, h1.2.2⟩
  · rintro ⟨lam, s, γ₁, γ₂, hlam, hobj, hcon⟩
    refine ⟨lam, s, fun i j ↦ if j = 0 then γ₁ i else γ₂ i, hlam, hobj, fun i j ↦ ?_⟩
    have hi := hcon i
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      one_ne_zero, nominationLossFamily_zero, nominationLossFamily_one, Pi.zero_apply,
      add_zero]
    · exact ⟨hi.1, hi.2.2.1, hi.2.2.2.2.1⟩
    · exact ⟨hi.2.1, hi.2.2.2.1, hi.2.2.2.2.2⟩

/-- **Exact Linear Programming reformulation for `ℓ₁`-Wasserstein DRO (`main.tex:394`)**: at
`p = 1`, `q = ∞`, the dual norm constraints become componentwise linear inequalities. -/
theorem le_droPrimalObj6D_l1_iff_lp
    {κ m : Type*} [Fintype κ] [Fintype m] {C : Matrix m (Fin 6) ℝ} {dVec : m → ℝ}
    {ξHat : κ → Fin 6 → ℝ} (hξ : ∀ i : κ, ξHat i ∈ Matrix.matrixPolyhedron C dVec)
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) (n obj : ℝ) :
    obj ≤ droPrimalObj6D 1 (WithLp.toLp 1 '' Matrix.matrixPolyhedron C dVec)
        (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) w) ε n ↔
      ∃ (lam : ℝ) (s : κ → ℝ) (γ₁ γ₂ : κ → m → ℝ),
        0 ≤ lam ∧
        obj ≤ -(lam * ε + ∑ i : κ, w i * s i) ∧
        ∀ i : κ,
          0 ≤ γ₁ i ∧
          0 ≤ γ₂ i ∧
          nominationLossVec₁ n ⬝ᵥ ξHat i + γ₁ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          nominationLossVec₂ n ⬝ᵥ ξHat i + γ₂ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          (∀ r : Fin 6, -lam ≤ (Cᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ∧
            (Cᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ≤ lam) ∧
          (∀ r : Fin 6, -lam ≤ (Cᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ∧
            (Cᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ≤ lam) := by
  rw [le_droPrimalObj6D_iff_convex (q := ∞) hξ hw hε n obj]
  refine exists_congr fun lam ↦ exists_congr fun s ↦ exists_congr fun γ₁ ↦ exists_congr fun γ₂ ↦
    and_congr_right fun hlam ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr ?_ ?_ <;>
  · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hlam]
    refine forall_congr' fun r ↦ ?_
    rw [Real.norm_eq_abs, abs_le]

/-- **Calibrated convex reformulation**: end-to-end specialization of
`le_droPrimalObj6D_iff_convex` to `empiricalMarketMeasure6D` and `calibratedSupport6D` built from
historical data `histForecast`, `histOutcome`, fraction `0 < α`, exponent `β`, and forecast `f`.
-/
theorem calibratedEmpirical_le_droPrimalObj6D_convex_iff
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (histForecast : ι → ℝ) (histOutcome : ι → MarketOutcome) (f : ℝ) {α : ℝ} (hα : 0 < α)
    (β : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (n obj : ℝ) :
    let bounds := calibratedBounds6D histOutcome
    let I := {i : ι // i ∈ forecastNeighbors histForecast f α}
    let w := neighborWeight histForecast f hα β
    let ξHat : I → Fin 6 → ℝ := fun i ↦ marketLiftVec (histOutcome i.1)
    obj ≤ droPrimalObj6D p (WithLp.toLp p '' calibratedSupport6D bounds.1 bounds.2)
        (empiricalMarketMeasure6D p histForecast histOutcome f hα β) ε n ↔
      ∃ (lam : ℝ) (s : I → ℝ) (γ₁ γ₂ : I → Fin 12 → ℝ),
        0 ≤ lam ∧
        obj ≤ -(lam * ε + ∑ i : I, w i * s i) ∧
        ∀ i : I,
          0 ≤ γ₁ i ∧
          0 ≤ γ₂ i ∧
          nominationLossVec₁ n ⬝ᵥ ξHat i +
            γ₁ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
          nominationLossVec₂ n ⬝ᵥ ξHat i +
            γ₂ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
          ‖WithLp.toLp q (calibratedBoxMatrixᵀ *ᵥ γ₁ i - nominationLossVec₁ n)‖ ≤ lam ∧
          ‖WithLp.toLp q (calibratedBoxMatrixᵀ *ᵥ γ₂ i - nominationLossVec₂ n)‖ ≤ lam := by
  intro bounds I w ξHat
  have hξ : ∀ i : I, ξHat i ∈
      Matrix.matrixPolyhedron calibratedBoxMatrix (calibratedBoxRhs bounds.1 bounds.2) :=
    fun i ↦ by
      rw [← calibratedSupport6D_def bounds.1 bounds.2]
      exact marketLiftVec_mem_calibratedSupport6D histOutcome i.1
  have hw := isWeightVec_neighborWeight histForecast f hα β
  rw [calibratedSupport6D_def bounds.1 bounds.2, empiricalMarketMeasure6D_def]
  exact le_droPrimalObj6D_iff_convex (q := q) hξ hw hε n obj

/-- **Calibrated linear programming reformulation (`p = 1`)**: end-to-end LP characterization of
worst-case expected profit under the calibrated `1`-Wasserstein empirical distribution and
20%-enlarged box support (`main.tex:367-395`). -/
theorem calibratedEmpirical_le_droPrimalObj6D_l1_iff_lp
    {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (histForecast : ι → ℝ) (histOutcome : ι → MarketOutcome) (f : ℝ) {α : ℝ} (hα : 0 < α)
    (β : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (n obj : ℝ) :
    let bounds := calibratedBounds6D histOutcome
    let I := {i : ι // i ∈ forecastNeighbors histForecast f α}
    let w := neighborWeight histForecast f hα β
    let ξHat : I → Fin 6 → ℝ := fun i ↦ marketLiftVec (histOutcome i.1)
    obj ≤ droPrimalObj6D 1 (WithLp.toLp 1 '' calibratedSupport6D bounds.1 bounds.2)
        (empiricalMarketMeasure6D 1 histForecast histOutcome f hα β) ε n ↔
      ∃ (lam : ℝ) (s : I → ℝ) (γ₁ γ₂ : I → Fin 12 → ℝ),
        0 ≤ lam ∧
        obj ≤ -(lam * ε + ∑ i : I, w i * s i) ∧
        ∀ i : I,
          0 ≤ γ₁ i ∧
          0 ≤ γ₂ i ∧
          nominationLossVec₁ n ⬝ᵥ ξHat i +
            γ₁ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
          nominationLossVec₂ n ⬝ᵥ ξHat i +
            γ₂ i ⬝ᵥ (calibratedBoxRhs bounds.1 bounds.2 - calibratedBoxMatrix *ᵥ ξHat i) ≤ s i ∧
          (∀ r : Fin 6, -lam ≤ (calibratedBoxMatrixᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ∧
            (calibratedBoxMatrixᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ≤ lam) ∧
          (∀ r : Fin 6, -lam ≤ (calibratedBoxMatrixᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ∧
            (calibratedBoxMatrixᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ≤ lam) := by
  intro bounds I w ξHat
  have hξ : ∀ i : I, ξHat i ∈
      Matrix.matrixPolyhedron calibratedBoxMatrix (calibratedBoxRhs bounds.1 bounds.2) :=
    fun i ↦ by
      rw [← calibratedSupport6D_def bounds.1 bounds.2]
      exact marketLiftVec_mem_calibratedSupport6D histOutcome i.1
  have hw := isWeightVec_neighborWeight histForecast f hα β
  rw [calibratedSupport6D_def bounds.1 bounds.2, empiricalMarketMeasure6D_def]
  exact le_droPrimalObj6D_l1_iff_lp hξ hw hε n obj

end ConvexAndLPReformulation

/-! ### 2. Uniform profit bounds and outer minimax equivalence -/

section OuterMinimax

private lemma dotProduct_nominationLossVec₁ (n : ℝ) (ξ : Fin 6 → ℝ) :
    nominationLossVec₁ n ⬝ᵥ ξ = n * (ξ 3 - ξ 1) - ξ 5 := by
  rw [dotProduct, Fin.sum_univ_six]
  simp only [nominationLossVec₁_zero, nominationLossVec₁_one, nominationLossVec₁_two,
    nominationLossVec₁_three, nominationLossVec₁_four, nominationLossVec₁_five]
  ring

private lemma dotProduct_nominationLossVec₂ (n : ℝ) (ξ : Fin 6 → ℝ) :
    nominationLossVec₂ n ⬝ᵥ ξ = n * (ξ 2 - ξ 1) - ξ 4 := by
  rw [dotProduct, Fin.sum_univ_six]
  simp only [nominationLossVec₂_zero, nominationLossVec₂_one, nominationLossVec₂_two,
    nominationLossVec₂_three, nominationLossVec₂_four, nominationLossVec₂_five]
  ring

/-- Uniform nomination upper bound on 6D lifted profit under the standing price ordering
`r^- ≤ s ≤ r^+` (`main.tex:125`). -/
theorem liftedProfit_le_max_of_price_order (n : ℝ) {ξ : Fin 6 → ℝ}
    (h1 : ξ 2 ≤ ξ 1) (h2 : ξ 1 ≤ ξ 3) :
    liftedProfit n ξ ≤ max (ξ 4) (ξ 5) := by
  rw [liftedProfit_eq_neg_max, dotProduct_nominationLossVec₁, dotProduct_nominationLossVec₂]
  rcases le_total 0 n with hn0 | hn0
  · have hmul : 0 ≤ n * (ξ 3 - ξ 1) := mul_nonneg hn0 (sub_nonneg.mpr h2)
    have hneg : -(n * (ξ 3 - ξ 1) - ξ 5) ≤ ξ 5 := by linarith
    calc
      -max (n * (ξ 3 - ξ 1) - ξ 5) (n * (ξ 2 - ξ 1) - ξ 4)
          ≤ -(n * (ξ 3 - ξ 1) - ξ 5) := neg_le_neg (le_max_left _ _)
      _ ≤ ξ 5 := hneg
      _ ≤ max (ξ 4) (ξ 5) := le_max_right _ _
  · have hmul : 0 ≤ n * (ξ 2 - ξ 1) := mul_nonneg_of_nonpos_of_nonpos hn0 (sub_nonpos.mpr h1)
    have hneg : -(n * (ξ 2 - ξ 1) - ξ 4) ≤ ξ 4 := by linarith
    calc
      -max (n * (ξ 3 - ξ 1) - ξ 5) (n * (ξ 2 - ξ 1) - ξ 4)
          ≤ -(n * (ξ 2 - ξ 1) - ξ 4) := neg_le_neg (le_max_right _ _)
      _ ≤ ξ 4 := hneg
      _ ≤ max (ξ 4) (ξ 5) := le_max_left _ _

/-- Under the day-ahead price ordering `r^- ≤ s ≤ r^+` on every lifted historical sample,
`droPrimalObj6D` is bounded uniformly across all nominations `n : ℝ` by the expected
perfect-foresight revenue `∑ i, w i * ((x i).g * (x i).s)`. -/
theorem droPrimalObj6D_le_sum_g_mul_s {κ : Type*} [Fintype κ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : Set (PiLp p (fun _ : Fin 6 ↦ ℝ))} {x : κ → MarketOutcome}
    (hx : ∀ i : κ, marketLiftLp p (x i) ∈ S)
    (hord : ∀ i : κ, (x i).rMinus ≤ (x i).s ∧ (x i).s ≤ (x i).rPlus)
    {w : κ → ℝ} (hw : IsWeightVec w) (ε n : ℝ) :
    droPrimalObj6D p S (finiteProbMeasure (fun i ↦ marketLiftLp p (x i)) w) ε n ≤
      ∑ i : κ, w i * ((x i).g * (x i).s) := by
  let P₀ : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ)) :=
    finiteProbMeasure (fun i ↦ marketLiftLp p (x i)) w
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_finiteProbMeasure _ hw
  have hP₀_supp : P₀ Sᶜ = 0 := by
    rw [finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hx i))]
  have hP₀_mem : P₀ ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε :=
    ChanceConstrained.self_mem_wassersteinAmbiguityBall 1 S P₀ ε hP₀_supp
  have hP₀m : TauCeti.HasFiniteMoment 1 P₀ := hw.hasFiniteMoment_finiteProbMeasure _ 1
  have hbdd := bddBelow_integral_liftedProfit S P₀ hP₀m ε n
  have hle : droPrimalObj6D p S P₀ ε n ≤ ∫ v, liftedProfit n (WithLp.ofLp v) ∂P₀ :=
    csInf_le hbdd ⟨P₀, hP₀_mem, rfl⟩
  have hint : ∫ v, liftedProfit n (WithLp.ofLp v) ∂P₀ =
      ∑ i : κ, w i * liftedProfit n (marketLiftVec (x i)) := by
    simpa [P₀, smul_eq_mul, ofLp_marketLiftLp] using
      integral_finiteProbMeasure (fun i ↦ marketLiftLp p (x i)) hw.nonneg
        (fun v ↦ liftedProfit n (WithLp.ofLp v))
  have hsum : ∑ i : κ, w i * liftedProfit n (marketLiftVec (x i)) ≤
      ∑ i : κ, w i * ((x i).g * (x i).s) := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw.nonneg i)
    rw [liftedProfit_marketLiftVec_eq n ((hord i).1.trans (hord i).2)]
    exact dayAheadProfit_le_g_mul_s n (hord i).1 (hord i).2
  linarith

/-- Uniform upper boundedness of `Set.range (droPrimalObj6D ...)` when the empirical samples
satisfy `r^- ≤ s ≤ r^+` (`main.tex:125`). -/
theorem bddAbove_range_droPrimalObj6D {κ : Type*} [Fintype κ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : Set (PiLp p (fun _ : Fin 6 ↦ ℝ))} {ξHat : κ → Fin 6 → ℝ}
    (hξ : ∀ i : κ, WithLp.toLp p (ξHat i) ∈ S)
    (hord : ∀ i : κ, ξHat i 2 ≤ ξHat i 1 ∧ ξHat i 1 ≤ ξHat i 3)
    {w : κ → ℝ} (hw : IsWeightVec w) (ε : ℝ) :
    BddAbove (Set.range (droPrimalObj6D p S (finiteProbMeasure (WithLp.toLp p ∘ ξHat) w) ε)) := by
  let P₀ : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ)) := finiteProbMeasure (WithLp.toLp p ∘ ξHat) w
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_finiteProbMeasure _ hw
  have hP₀_supp : P₀ Sᶜ = 0 := by
    rw [finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hξ i))]
  have hP₀_mem : P₀ ∈ ChanceConstrained.wassersteinAmbiguityBall 1 S P₀ ε :=
    ChanceConstrained.self_mem_wassersteinAmbiguityBall 1 S P₀ ε hP₀_supp
  have hP₀m : TauCeti.HasFiniteMoment 1 P₀ := hw.hasFiniteMoment_finiteProbMeasure _ 1
  refine ⟨∑ i : κ, w i * max (ξHat i 4) (ξHat i 5), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hle : droPrimalObj6D p S P₀ ε n ≤ ∫ v, liftedProfit n (WithLp.ofLp v) ∂P₀ :=
    csInf_le (bddBelow_integral_liftedProfit S P₀ hP₀m ε n) ⟨P₀, hP₀_mem, rfl⟩
  have hint : ∫ v, liftedProfit n (WithLp.ofLp v) ∂P₀ = ∑ i : κ, w i * liftedProfit n (ξHat i) := by
    simpa [P₀, smul_eq_mul] using
      integral_finiteProbMeasure (WithLp.toLp p ∘ ξHat) hw.nonneg
        (fun v ↦ liftedProfit n (WithLp.ofLp v))
  have hsum : ∑ i : κ, w i * liftedProfit n (ξHat i) ≤
      ∑ i : κ, w i * max (ξHat i 4) (ξHat i 5) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (liftedProfit_le_max_of_price_order n (hord i).1 (hord i).2) (hw.nonneg i)
  linarith

/-- **Outer minimax convex reformulation (`main.tex:358-393`)**: maximizing `droPrimalObj6D` over
`n : ℝ` equals the negated infimum of the joint finite-dimensional convex program over
`(n, lam, s, γ₁, γ₂)`. -/
theorem sSup_range_droPrimalObj6D_eq_neg_sInf
    {κ m : Type*} [Fintype κ] [Fintype m] {C : Matrix m (Fin 6) ℝ} {dVec : m → ℝ}
    {ξHat : κ → Fin 6 → ℝ} (hξ : ∀ i : κ, ξHat i ∈ Matrix.matrixPolyhedron C dVec)
    (hord : ∀ i : κ, ξHat i 2 ≤ ξHat i 1 ∧ ξHat i 1 ≤ ξHat i 3)
    {w : κ → ℝ} (hw : IsWeightVec w) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {ε : ℝ} (hε : 0 ≤ ε) :
    let S : Set (PiLp p (fun _ : Fin 6 ↦ ℝ)) := WithLp.toLp p '' Matrix.matrixPolyhedron C dVec
    let P₀ : Measure (PiLp p (fun _ : Fin 6 ↦ ℝ)) := finiteProbMeasure (WithLp.toLp p ∘ ξHat) w
    sSup (Set.range (droPrimalObj6D p S P₀ ε)) =
      -sInf {val : ℝ | ∃ (n lam : ℝ) (s : κ → ℝ) (γ₁ γ₂ : κ → m → ℝ),
        0 ≤ lam ∧
        val = lam * ε + ∑ i : κ, w i * s i ∧
        ∀ i : κ,
          0 ≤ γ₁ i ∧
          0 ≤ γ₂ i ∧
          nominationLossVec₁ n ⬝ᵥ ξHat i + γ₁ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          nominationLossVec₂ n ⬝ᵥ ξHat i + γ₂ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          ‖WithLp.toLp q (Cᵀ *ᵥ γ₁ i - nominationLossVec₁ n)‖ ≤ lam ∧
          ‖WithLp.toLp q (Cᵀ *ᵥ γ₂ i - nominationLossVec₂ n)‖ ≤ lam} := by
  intro S P₀
  let D : Set ℝ := {val : ℝ | ∃ (n lam : ℝ) (s : κ → ℝ) (γ₁ γ₂ : κ → m → ℝ),
    0 ≤ lam ∧
    val = lam * ε + ∑ i : κ, w i * s i ∧
    ∀ i : κ,
      0 ≤ γ₁ i ∧
      0 ≤ γ₂ i ∧
      nominationLossVec₁ n ⬝ᵥ ξHat i + γ₁ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
      nominationLossVec₂ n ⬝ᵥ ξHat i + γ₂ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
      ‖WithLp.toLp q (Cᵀ *ᵥ γ₁ i - nominationLossVec₁ n)‖ ≤ lam ∧
      ‖WithLp.toLp q (Cᵀ *ᵥ γ₂ i - nominationLossVec₂ n)‖ ≤ lam}
  change sSup (Set.range (droPrimalObj6D p S P₀ ε)) = -sInf D
  have hξ_S : ∀ i : κ, WithLp.toLp p (ξHat i) ∈ S := fun i ↦ ⟨ξHat i, hξ i, rfl⟩
  have hbddP : BddAbove (Set.range (droPrimalObj6D p S P₀ ε)) :=
    bddAbove_range_droPrimalObj6D hξ_S hord hw ε
  have hdual_le : ∀ {n : ℝ},
      ∃ val ∈ D, val ≤ -droPrimalObj6D p S P₀ ε n := fun {n} ↦ by
    have hcert := (le_droPrimalObj6D_iff_convex (q := q) hξ hw hε n
      (droPrimalObj6D p S P₀ ε n)).mp le_rfl
    obtain ⟨lam, s, γ₁, γ₂, hlam, hobj, hcon⟩ := hcert
    refine ⟨lam * ε + ∑ i : κ, w i * s i, ⟨n, lam, s, γ₁, γ₂, hlam, rfl, hcon⟩, ?_⟩
    linarith
  have hD_ne : D.Nonempty := by
    obtain ⟨val, hval, _⟩ := hdual_le (n := 0)
    exact ⟨val, hval⟩
  have hbddD : BddBelow D := by
    refine ⟨-sSup (Set.range (droPrimalObj6D p S P₀ ε)), ?_⟩
    rintro val ⟨n, lam, s, γ₁, γ₂, hlam, rfl, hcon⟩
    have hlow : -(lam * ε + ∑ i : κ, w i * s i) ≤ droPrimalObj6D p S P₀ ε n :=
      (le_droPrimalObj6D_iff_convex (q := q) hξ hw hε n
        (-(lam * ε + ∑ i : κ, w i * s i))).mpr ⟨lam, s, γ₁, γ₂, hlam, le_rfl, hcon⟩
    have hle_sup := le_csSup hbddP (Set.mem_range_self n)
    linarith
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    obtain ⟨val, hval, hle⟩ := hdual_le (n := n)
    have hinf_le : sInf D ≤ val := csInf_le hbddD hval
    linarith
  · refine neg_le.mp (le_csInf hD_ne ?_)
    rintro val ⟨n, lam, s, γ₁, γ₂, hlam, rfl, hcon⟩
    have hlow : -(lam * ε + ∑ i : κ, w i * s i) ≤ droPrimalObj6D p S P₀ ε n :=
      (le_droPrimalObj6D_iff_convex (q := q) hξ hw hε n
        (-(lam * ε + ∑ i : κ, w i * s i))).mpr ⟨lam, s, γ₁, γ₂, hlam, le_rfl, hcon⟩
    have hle_sup := le_csSup hbddP (Set.mem_range_self n)
    linarith

/-- **Outer minimax Linear Programming reformulation (`p = 1`, `main.tex:367-395`)**: maximizing
`droPrimalObj6D 1` over `n : ℝ` equals the negated infimum of the finite-dimensional LP. -/
theorem sSup_range_droPrimalObj6D_l1_eq_neg_sInf_lp
    {κ m : Type*} [Fintype κ] [Fintype m] {C : Matrix m (Fin 6) ℝ} {dVec : m → ℝ}
    {ξHat : κ → Fin 6 → ℝ} (hξ : ∀ i : κ, ξHat i ∈ Matrix.matrixPolyhedron C dVec)
    (hord : ∀ i : κ, ξHat i 2 ≤ ξHat i 1 ∧ ξHat i 1 ≤ ξHat i 3)
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) :
    let S : Set (PiLp 1 (fun _ : Fin 6 ↦ ℝ)) := WithLp.toLp 1 '' Matrix.matrixPolyhedron C dVec
    let P₀ : Measure (PiLp 1 (fun _ : Fin 6 ↦ ℝ)) := finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) w
    sSup (Set.range (droPrimalObj6D 1 S P₀ ε)) =
      -sInf {val : ℝ | ∃ (n lam : ℝ) (s : κ → ℝ) (γ₁ γ₂ : κ → m → ℝ),
        0 ≤ lam ∧
        val = lam * ε + ∑ i : κ, w i * s i ∧
        ∀ i : κ,
          0 ≤ γ₁ i ∧
          0 ≤ γ₂ i ∧
          nominationLossVec₁ n ⬝ᵥ ξHat i + γ₁ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          nominationLossVec₂ n ⬝ᵥ ξHat i + γ₂ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          (∀ r : Fin 6, -lam ≤ (Cᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ∧
            (Cᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ≤ lam) ∧
          (∀ r : Fin 6, -lam ≤ (Cᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ∧
            (Cᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ≤ lam)} := by
  intro S P₀
  rw [sSup_range_droPrimalObj6D_eq_neg_sInf (q := ∞) hξ hord hw hε]
  congr 2
  ext val
  refine exists_congr fun n ↦ exists_congr fun lam ↦ exists_congr fun s ↦
    exists_congr fun γ₁ ↦ exists_congr fun γ₂ ↦ and_congr_right fun hlam ↦
      and_congr_right fun _ ↦ forall_congr' fun i ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          and_congr ?_ ?_ <;>
  · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hlam]
    refine forall_congr' fun r ↦ ?_
    rw [Real.norm_eq_abs, abs_le]

/-- **Optimal nomination optimality equivalence (`main.tex:369`)**: across any feasible nomination
set `N_set : Set ℝ`, a nomination `nStar ∈ N_set` maximizes `droPrimalObj6D 1` iff there exist
LP multipliers `(lam, s, γ₁, γ₂)` at `nStar` jointly attaining the global LP minimum. -/
theorem isMaxOn_droPrimalObj6D_l1_iff
    {κ m : Type*} [Fintype κ] [Fintype m] {C : Matrix m (Fin 6) ℝ} {dVec : m → ℝ}
    {ξHat : κ → Fin 6 → ℝ} (hξ : ∀ i : κ, ξHat i ∈ Matrix.matrixPolyhedron C dVec)
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε)
    (N_set : Set ℝ) {nStar : ℝ} (hnStar : nStar ∈ N_set) :
    let S : Set (PiLp 1 (fun _ : Fin 6 ↦ ℝ)) := WithLp.toLp 1 '' Matrix.matrixPolyhedron C dVec
    let P₀ : Measure (PiLp 1 (fun _ : Fin 6 ↦ ℝ)) := finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) w
    let lpObj : ℝ → ℝ → (κ → ℝ) → ℝ := fun _ lam s ↦ lam * ε + ∑ i : κ, w i * s i
    let LPFeas : Set ℝ := {val : ℝ | ∃ n ∈ N_set, ∃ (lam : ℝ) (s : κ → ℝ) (γ₁ γ₂ : κ → m → ℝ),
      0 ≤ lam ∧
      val = lpObj n lam s ∧
      ∀ i : κ,
        0 ≤ γ₁ i ∧
        0 ≤ γ₂ i ∧
        nominationLossVec₁ n ⬝ᵥ ξHat i + γ₁ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
        nominationLossVec₂ n ⬝ᵥ ξHat i + γ₂ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
        (∀ r : Fin 6, -lam ≤ (Cᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ∧
          (Cᵀ *ᵥ γ₁ i - nominationLossVec₁ n) r ≤ lam) ∧
        (∀ r : Fin 6, -lam ≤ (Cᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ∧
          (Cᵀ *ᵥ γ₂ i - nominationLossVec₂ n) r ≤ lam)}
    IsMaxOn (droPrimalObj6D 1 S P₀ ε) N_set nStar ↔
      ∃ (lam : ℝ) (s : κ → ℝ) (γ₁ γ₂ : κ → m → ℝ),
        0 ≤ lam ∧
        (∀ i : κ,
          0 ≤ γ₁ i ∧
          0 ≤ γ₂ i ∧
          nominationLossVec₁ nStar ⬝ᵥ ξHat i + γ₁ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          nominationLossVec₂ nStar ⬝ᵥ ξHat i + γ₂ i ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          (∀ r : Fin 6, -lam ≤ (Cᵀ *ᵥ γ₁ i - nominationLossVec₁ nStar) r ∧
            (Cᵀ *ᵥ γ₁ i - nominationLossVec₁ nStar) r ≤ lam) ∧
          (∀ r : Fin 6, -lam ≤ (Cᵀ *ᵥ γ₂ i - nominationLossVec₂ nStar) r ∧
            (Cᵀ *ᵥ γ₂ i - nominationLossVec₂ nStar) r ≤ lam)) ∧
        IsLeast LPFeas (lpObj nStar lam s) := by
  intro S P₀ lpObj LPFeas
  constructor
  · intro hmax
    obtain ⟨lam, s, γ₁, γ₂, hlam, hobj, hcon⟩ :=
      (le_droPrimalObj6D_l1_iff_lp hξ hw hε nStar (droPrimalObj6D 1 S P₀ ε nStar)).mp le_rfl
    refine ⟨lam, s, γ₁, γ₂, hlam, hcon, ⟨nStar, hnStar, lam, s, γ₁, γ₂, hlam, rfl, hcon⟩, ?_⟩
    rintro val ⟨n, hn, lam', s', γ₁', γ₂', hlam', rfl, hcon'⟩
    have hlow : -lpObj n lam' s' ≤ droPrimalObj6D 1 S P₀ ε n :=
      (le_droPrimalObj6D_l1_iff_lp hξ hw hε n (-lpObj n lam' s')).mpr
        ⟨lam', s', γ₁', γ₂', hlam', le_rfl, hcon'⟩
    have hle_star : droPrimalObj6D 1 S P₀ ε n ≤ droPrimalObj6D 1 S P₀ ε nStar := hmax hn
    rw [droPrimalObj6D_def] at hlow hle_star
    dsimp only [lpObj] at hlow
    linarith
  · rintro ⟨lam, s, γ₁, γ₂, hlam, hcon, hleast⟩ n hn
    have hlow_star : -lpObj nStar lam s ≤ droPrimalObj6D 1 S P₀ ε nStar :=
      (le_droPrimalObj6D_l1_iff_lp hξ hw hε nStar (-lpObj nStar lam s)).mpr
        ⟨lam, s, γ₁, γ₂, hlam, le_rfl, hcon⟩
    obtain ⟨lam', s', γ₁', γ₂', hlam', hobj', hcon'⟩ :=
      (le_droPrimalObj6D_l1_iff_lp hξ hw hε n (droPrimalObj6D 1 S P₀ ε n)).mp le_rfl
    have hmem : lpObj n lam' s' ∈ LPFeas := ⟨n, hn, lam', s', γ₁', γ₂', hlam', rfl, hcon'⟩
    have hle_val : lpObj nStar lam s ≤ lpObj n lam' s' := hleast.2 hmem
    exact (hobj'.trans (neg_le_neg hle_val)).trans hlow_star

end OuterMinimax

end Papers.arxiv_2510_14328
