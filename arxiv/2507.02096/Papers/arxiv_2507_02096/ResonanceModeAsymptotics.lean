module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.ResonanceMode

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Leading-Order Eigenmode Asymptotics and $O(\delta)$ Remainder Refutation

Exact $\varepsilon = 0$ matching of `coupledMode` with the capacitance-potential expansion, sharp
$O(\sqrt{\delta})$ eigenmode convergence, and general-$N$ as well as concrete $N = 2$ domain
refutations of the claimed $+ O(\delta)$ remainder in `\label{eq:ui}` (`main.tex:185`, Section
2.1) of Ammari, Barandun, Thalhammer, and Uhlmann, *Competing edge and bulk localisation in
non-reciprocal disordered systems* (`arXiv:2507.02096v2`). Formalized under standard Lean axioms.

## Main declarations

- `coupledMode_zero_eq_sum_capacitancePotential`: exact $\varepsilon = 0$ identity matching
  `coupledMode` at $\tilde{w}_k(0) = \sqrt{\lambda_k}$ with the normalised capacitance potential
  sum.
- `coupledMode_sub_capacitancePotential_isBigO_sqrt`: sharp $O(\sqrt{\delta})$ asymptotic bound
  for the normalized coupled resonance mode as $\delta \to 0^+$.
- `eq_ui_order_delta_false`: general-$N$ refutation showing that `+ O(\delta)` fails for all
  resonance solution families and all nonzero eigenvectors.
- `eq_ui_order_delta_counterexample`: concrete nonreciprocal $N = 2$ chain refuting `+ O(\delta)`
  even when restricted strictly to interior resonator points $x \in \mathcal{D}$.
- `eq_ui_order_delta_nonvacuous`: unconditional joint-hypothesis non-vacuity witness on a
  nonreciprocal $N = 2$ chain.

## Source correspondence

- `\label{eq:ui}` (`main.tex:185`): Section 2.1.
- `README.md` (`## Formalization Notes`): $O(\delta)$ vs sharp $O(\sqrt{\delta})$ remainder.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ContDiff

namespace Papers.arxiv_2507_02096

/-! ### Exact $\varepsilon = 0$ Eigenmode Expansion and $O(\sqrt{\delta})$ Asymptotics -/

private noncomputable def normCapVec {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (k : Fin N) :
    Fin N → ℝ :=
  fun i ↦ capacitanceEigenvector c k i / capacitanceEigenvector c k ⟨0, hN⟩

private lemma normCapVec_zero {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (k : Fin N) :
    normCapVec hN c k ⟨0, hN⟩ = 1 :=
  div_self (capacitanceEigenvector_apply_zero_ne_zero hN c k)

private lemma genGauge_mulVec_normCapVec {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (k : Fin N) :
    c.genGaugeCapacitanceMatrix.mulVec (normCapVec hN c k) =
      capacitanceEigenvalue c k • normCapVec hN c k := by
  have hsmul : normCapVec hN c k =
      (capacitanceEigenvector c k ⟨0, hN⟩)⁻¹ • capacitanceEigenvector c k := by
    ext i; simp [normCapVec, div_eq_inv_mul]
  rw [hsmul, Matrix.mulVec_smul, genGaugeCapacitanceMatrix_mulVec_capacitanceEigenvector,
    smul_comm]

private lemma gaugeCap_mulVec_apply {N : ℕ} (c : ResonatorChain N) (u : Fin N → ℝ) (i : Fin N) :
    c.gaugeCapacitanceMatrix.mulVec u i =
      (if hm0 : 0 < (i : ℕ) then
        (zeta (-c.gamma i * c.ell i) / c.spacing ⟨(i : ℕ) - 1, by omega⟩) *
          (u i - u ⟨(i : ℕ) - 1, by omega⟩) else 0) +
      (if hm1 : (i : ℕ) + 1 < N then
        (zeta (c.gamma i * c.ell i) / c.spacing i) *
          (u i - u ⟨(i : ℕ) + 1, hm1⟩) else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hpt : ∀ j : Fin N, c.gaugeCapacitanceMatrix i j * u j =
      (if j = i then
        ((if 0 < (i : ℕ) then
            zeta (-c.gamma i * c.ell i) / c.spacing ⟨(i : ℕ) - 1, by omega⟩ else 0) +
          (if (i : ℕ) + 1 < N then
            zeta (c.gamma i * c.ell i) / c.spacing i else 0)) * u i
      else 0) +
      (if hj : (j : ℕ) + 1 = (i : ℕ) then
        -(zeta (-c.gamma i * c.ell i) / c.spacing j) * u j else 0) +
      (if hj : (i : ℕ) + 1 = (j : ℕ) then
        -(zeta (c.gamma i * c.ell i) / c.spacing i) * u j else 0) := by
    intro j
    rw [c.gaugeCapacitanceMatrix_apply i j]
    split_ifs <;> first | (exfalso; omega) | ((try subst ‹j = i›); ring)
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs1 : (∑ j : Fin N, if hj : (j : ℕ) + 1 = (i : ℕ) then
      -(zeta (-c.gamma i * c.ell i) / c.spacing j) * u j else 0) =
      if hm0 : 0 < (i : ℕ) then
        -(zeta (-c.gamma i * c.ell i) / c.spacing ⟨(i : ℕ) - 1, by omega⟩) *
          u ⟨(i : ℕ) - 1, by omega⟩
      else 0 := by
    split_ifs with hm0
    · refine (Fintype.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin N)
          fun j hjne ↦ ?_).trans ?_
      · exact dite_eq_right fun h ↦ absurd (Fin.ext (by dsimp; omega)) hjne
      · exact dite_eq_left (by dsimp; omega)
    · exact Finset.sum_eq_zero fun j _ ↦ dite_eq_right (by omega)
  have hs2 : (∑ j : Fin N, if hj : (i : ℕ) + 1 = (j : ℕ) then
      -(zeta (c.gamma i * c.ell i) / c.spacing i) * u j else 0) =
      if hm1 : (i : ℕ) + 1 < N then
        -(zeta (c.gamma i * c.ell i) / c.spacing i) * u ⟨(i : ℕ) + 1, hm1⟩
      else 0 := by
    split_ifs with hm1
    · refine (Fintype.sum_eq_single (⟨(i : ℕ) + 1, hm1⟩ : Fin N)
          fun j hjne ↦ ?_).trans ?_
      · exact dite_eq_right fun h ↦ absurd (Fin.ext (by dsimp; omega)) hjne
      · exact dite_eq_left rfl
    · exact Finset.sum_eq_zero fun j _ ↦ dite_eq_right (by omega)
  rw [hs1, hs2]; split_ifs <;> ring

private lemma gaugeCap_normCapVec_step {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (k : Fin N)
    (m : ℕ) (hm : m < N) :
    -(c.ell ⟨m, hm⟩ / (zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) * c.speed ⟨m, hm⟩ ^ 2)) *
        capacitanceEigenvalue c k * normCapVec hN c k ⟨m, hm⟩ +
      Real.exp (-c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) *
        (if hm0 : 0 < m then
          (normCapVec hN c k ⟨m, hm⟩ - normCapVec hN c k ⟨m - 1, by omega⟩) /
            c.spacing ⟨m - 1, by omega⟩ else 0) =
      if hm1 : m + 1 < N then
        (normCapVec hN c k ⟨m + 1, hm1⟩ - normCapVec hN c k ⟨m, hm⟩) / c.spacing ⟨m, hm⟩
      else 0 := by
  have hrow := congrFun (genGauge_mulVec_normCapVec hN c k) ⟨m, hm⟩
  rw [c.genGaugeCapacitanceMatrix_def, ← Matrix.mulVec_mulVec, c.materialMatrix_def,
    Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, gaugeCap_mulVec_apply] at hrow
  have ht1 : (if hm0 : 0 < (⟨m, hm⟩ : Fin N).1 then
        zeta (-c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) / c.spacing ⟨(⟨m, hm⟩ : Fin N).1 - 1, by omega⟩ *
          (normCapVec hN c k ⟨m, hm⟩ -
            normCapVec hN c k ⟨(⟨m, hm⟩ : Fin N).1 - 1, by omega⟩)
      else 0) = zeta (-c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) *
        (if hm0 : 0 < m then
          (normCapVec hN c k ⟨m, hm⟩ - normCapVec hN c k ⟨m - 1, by omega⟩) /
            c.spacing ⟨m - 1, by omega⟩ else 0) := by
    dsimp; split_ifs <;> ring
  have ht2 : (if hm1 : (⟨m, hm⟩ : Fin N).1 + 1 < N then
        zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) / c.spacing ⟨m, hm⟩ *
          (normCapVec hN c k ⟨m, hm⟩ - normCapVec hN c k ⟨(⟨m, hm⟩ : Fin N).1 + 1, hm1⟩)
      else 0) = -(zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) *
        (if hm1 : m + 1 < N then
          (normCapVec hN c k ⟨m + 1, hm1⟩ - normCapVec hN c k ⟨m, hm⟩) /
            c.spacing ⟨m, hm⟩ else 0)) := by
    dsimp; split_ifs <;> ring
  have hexp : zeta (-c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) =
      zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) * Real.exp (-c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) := by
    have hd := zeta_neg_div_zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩)
    rw [← neg_mul] at hd
    rw [← hd, mul_div_cancel₀ _ (zeta_ne_zero _)]
  rw [ht1, ht2, hexp] at hrow
  have hv2 : c.speed ⟨m, hm⟩ ^ 2 ≠ 0 := pow_ne_zero 2 (c.speed_pos ⟨m, hm⟩).ne'
  have hl : c.ell ⟨m, hm⟩ ≠ 0 := (c.ell_pos ⟨m, hm⟩).ne'
  have hz : zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) ≠ 0 := zeta_ne_zero _
  have hcancel : ∀ a b : ℝ,
      c.ell ⟨m, hm⟩ / (zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) * c.speed ⟨m, hm⟩ ^ 2) *
        (c.speed ⟨m, hm⟩ ^ 2 / c.ell ⟨m, hm⟩ *
          (zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) * a +
            -(zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) * b))) = a - b := fun a b ↦ by
    calc c.ell ⟨m, hm⟩ / (zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) * c.speed ⟨m, hm⟩ ^ 2) *
          (c.speed ⟨m, hm⟩ ^ 2 / c.ell ⟨m, hm⟩ *
            (zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) * a +
              -(zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) * b)))
        = (c.ell ⟨m, hm⟩ * (c.ell ⟨m, hm⟩)⁻¹) *
            (c.speed ⟨m, hm⟩ ^ 2 * (c.speed ⟨m, hm⟩ ^ 2)⁻¹) *
            (zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) *
              (zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩))⁻¹) * (a - b) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = a - b := by rw [mul_inv_cancel₀ hl, mul_inv_cancel₀ hv2, mul_inv_cancel₀ hz]; ring
  have hscaled := congrArg (fun r ↦
    c.ell ⟨m, hm⟩ / (zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) * c.speed ⟨m, hm⟩ ^ 2) * r) hrow
  rw [mul_assoc (zeta _), hcancel] at hscaled
  linarith

private lemma effStateR_zero_of_effStateL {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    (k : Fin N) (n : ℕ) (hn : n < N)
    (hL0 : effStateL c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨n, hn⟩ 0 =
      (normCapVec hN c k ⟨n, hn⟩ : ℂ))
    (hL1 : effStateL c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨n, hn⟩ 1 =
      ((if hn0 : 0 < n then
        (normCapVec hN c k ⟨n, hn⟩ - normCapVec hN c k ⟨n - 1, by omega⟩) /
          c.spacing ⟨n - 1, by omega⟩ else 0 : ℝ) : ℂ)) :
    effStateR c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨n, hn⟩ 0 =
      (normCapVec hN c k ⟨n, hn⟩ : ℂ) ∧
    effStateR c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨n, hn⟩ 1 =
      ((if hn1 : n + 1 < N then
        (normCapVec hN c k ⟨n + 1, hn1⟩ - normCapVec hN c k ⟨n, hn⟩) /
          c.spacing ⟨n, hn⟩ else 0 : ℝ) : ℂ) := by
  have hw2 : ((Real.sqrt (capacitanceEigenvalue c k) : ℂ) ^ 2) =
      (capacitanceEigenvalue c k : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (capacitanceEigenvalue_nonneg c k)]
  have hstepR := gaugeCap_normCapVec_step hN c k n hn
  rw [effStateR_def]
  simp only [effResMat_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hL0, hL1, hw2]
  by_cases hn0 : 0 < n <;> by_cases hn1 : n + 1 < N
  · rw [dite_eq_left hn0, dite_eq_left hn1] at hstepR ⊢
    have hstep := congrArg (fun r : ℝ ↦ (r : ℂ)) hstepR
    push_cast at hstep ⊢
    exact ⟨by ring, by linear_combination hstep⟩
  · rw [dite_eq_left hn0, dite_eq_right hn1] at hstepR ⊢
    have hstep := congrArg (fun r : ℝ ↦ (r : ℂ)) hstepR
    push_cast at hstep ⊢
    exact ⟨by ring, by linear_combination hstep⟩
  · rw [dite_eq_right hn0, dite_eq_left hn1] at hstepR ⊢
    have hstep := congrArg (fun r : ℝ ↦ (r : ℂ)) hstepR
    push_cast at hstep ⊢
    exact ⟨by ring, by linear_combination hstep⟩
  · rw [dite_eq_right hn0, dite_eq_right hn1] at hstepR ⊢
    have hstep := congrArg (fun r : ℝ ↦ (r : ℂ)) hstepR
    push_cast at hstep ⊢
    exact ⟨by ring, by linear_combination hstep⟩

private lemma effState_zero_eq {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (k : Fin N)
    (m : ℕ) (hm : m < N) :
    (effStateL c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨m, hm⟩ 0 =
        (normCapVec hN c k ⟨m, hm⟩ : ℂ) ∧
      effStateL c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨m, hm⟩ 1 =
        ((if hm0 : 0 < m then
          (normCapVec hN c k ⟨m, hm⟩ - normCapVec hN c k ⟨m - 1, by omega⟩) /
            c.spacing ⟨m - 1, by omega⟩ else 0 : ℝ) : ℂ)) ∧
    (effStateR c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨m, hm⟩ 0 =
        (normCapVec hN c k ⟨m, hm⟩ : ℂ) ∧
      effStateR c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨m, hm⟩ 1 =
        ((if hm1 : m + 1 < N then
          (normCapVec hN c k ⟨m + 1, hm1⟩ - normCapVec hN c k ⟨m, hm⟩) /
            c.spacing ⟨m, hm⟩ else 0 : ℝ) : ℂ)) := by
  induction m with
  | zero =>
    have hL0 : effStateL c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨0, hm⟩ 0 =
        (normCapVec hN c k ⟨0, hm⟩ : ℂ) := by
      rw [effStateL_def, effPropPrefix_zero, Matrix.one_mulVec, normCapVec_zero]; simp
    have hL1 : effStateL c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨0, hm⟩ 1 =
        ((if hn0 : 0 < 0 then
          (normCapVec hN c k ⟨0, hm⟩ - normCapVec hN c k ⟨0 - 1, by omega⟩) /
            c.spacing ⟨0 - 1, by omega⟩ else 0 : ℝ) : ℂ) := by
      rw [effStateL_def, effPropPrefix_zero, Matrix.one_mulVec]; simp
    exact ⟨⟨hL0, hL1⟩, effStateR_zero_of_effStateL hN c v k 0 hm hL0 hL1⟩
  | succ n ih =>
    have hn : n < N := Nat.lt_of_succ_lt hm
    obtain ⟨_, hR0, hR1⟩ := ih hn
    have hL : effStateL c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨n + 1, hm⟩ =
        (effGapMat c v ⟨n, hn⟩ 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ)).mulVec
          (effStateR c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨n, hn⟩) := by
      rw [effStateL_def, effStateR_def, effStateL_def, effPropPrefix_succ, dite_eq_left hn,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hs : c.spacing ⟨n, hn⟩ ≠ 0 := (c.spacing_pos ⟨n, hn⟩).ne'
    have hL0 : effStateL c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨n + 1, hm⟩ 0 =
        (normCapVec hN c k ⟨n + 1, hm⟩ : ℂ) := by
      rw [hL]
      simp only [effGapMat_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hR0, hR1, dite_eq_left hm]
      norm_cast; field_simp [hs]; ring
    have hL1 : effStateL c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) ⟨n + 1, hm⟩ 1 =
        ((if hn0 : 0 < n + 1 then
          (normCapVec hN c k ⟨n + 1, hm⟩ - normCapVec hN c k ⟨n + 1 - 1, by omega⟩) /
            c.spacing ⟨n + 1 - 1, by omega⟩ else 0 : ℝ) : ℂ) := by
      rw [hL]
      simp only [effGapMat_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hR1, dite_eq_left hm,
        dite_eq_left (Nat.succ_pos n)]
      simp
    exact ⟨⟨hL0, hL1⟩, effStateR_zero_of_effStateL hN c v k (n + 1) hm hL0 hL1⟩

/-- Exact leading-order mode identity at $\varepsilon = 0$: `coupledMode` with unit initial
amplitude at $x_0^{\mathsf{L}}$ equals the capacitance-potential expansion of the normalised
capacitance eigenvector. -/
theorem coupledMode_zero_eq_sum_capacitancePotential {N : ℕ} (hN : 0 < N)
    (c : ResonatorChain N) (v : ℝ) (k : Fin N) (x : ℝ) :
    coupledMode hN c v 1 0 (Real.sqrt (capacitanceEigenvalue c k) : ℂ) x =
      ∑ j : Fin N,
        ((capacitanceEigenvector c k j / capacitanceEigenvector c k ⟨0, hN⟩ : ℝ) : ℂ) *
          (capacitancePotential hN c j x : ℂ) := by
  change _ = ∑ j : Fin N, (normCapVec hN c k j : ℂ) * (capacitancePotential hN c j x : ℂ)
  by_cases hxc : x ∈ closure c.domain
  · rw [closure_domain_eq, mem_iUnion] at hxc
    rcases hxc with ⟨i, hxi⟩
    rw [coupledMode_of_mem_Icc hN c v 1 0 _ i hxi]
    obtain ⟨⟨hL0, _⟩, _⟩ := effState_zero_eq hN c v k i i.2
    have hid := (ode_sq_half_identities (c.gamma i) (x - c.leftEndpoint i)).1
    have hsum : ∑ j : Fin N, (normCapVec hN c k j : ℂ) * (capacitancePotential hN c j x : ℂ) =
        (normCapVec hN c k i : ℂ) := by
      refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans ?_
      · simp [capacitancePotential_of_mem_Icc hN c i j hxi, hj.symm]
      · simp [capacitancePotential_of_mem_Icc hN c i i hxi]
    rw [hsum]
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, zero_div, sub_zero, add_zero, hL0]
    calc Complex.exp (-(c.gamma i : ℂ) * ((x - c.leftEndpoint i : ℝ) : ℂ) / 2) *
          ((odeCos (x - c.leftEndpoint i) (((c.gamma i : ℂ) / 2) ^ 2) +
              (c.gamma i : ℂ) / 2 *
                odeSin (x - c.leftEndpoint i) (((c.gamma i : ℂ) / 2) ^ 2)) *
            (normCapVec hN c k i : ℂ))
        = (Complex.exp (-(c.gamma i : ℂ) * ((x - c.leftEndpoint i : ℝ) : ℂ) / 2) *
            (odeCos (x - c.leftEndpoint i) (((c.gamma i : ℂ) / 2) ^ 2) +
              (c.gamma i : ℂ) / 2 *
                odeSin (x - c.leftEndpoint i) (((c.gamma i : ℂ) / 2) ^ 2))) *
            (normCapVec hN c k i : ℂ) := by ring
      _ = (normCapVec hN c k i : ℂ) := by rw [hid, one_mul]
  · rcases (mem_compl_closure_domain_iff hN c x).mp hxc with hlt | hgt | ⟨r, hr⟩
    · rw [coupledMode_of_le_leftEndpoint_zero hN c v 1 0 _ hlt.le]
      have hsum : ∑ j : Fin N, (normCapVec hN c k j : ℂ) * (capacitancePotential hN c j x : ℂ) =
          (normCapVec hN c k ⟨0, hN⟩ : ℂ) := by
        refine (Finset.sum_eq_single ⟨0, hN⟩ (fun j _ hj ↦ ?_) (by simp)).trans ?_
        · simp [capacitancePotential_of_le_leftEndpoint_zero hN c j hlt.le, hj.symm]
        · simp [capacitancePotential_of_le_leftEndpoint_zero hN c ⟨0, hN⟩ hlt.le]
      rw [hsum, normCapVec_zero]; simp
    · let ilast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      rw [coupledMode_of_rightEndpoint_last_le hN c v 1 0 _ hgt.le]
      obtain ⟨_, hR0, _⟩ := effState_zero_eq hN c v k (N - 1) (Nat.sub_lt hN zero_lt_one)
      have hsum : ∑ j : Fin N, (normCapVec hN c k j : ℂ) * (capacitancePotential hN c j x : ℂ) =
          (normCapVec hN c k ilast : ℂ) := by
        refine (Finset.sum_eq_single ilast (fun j _ hj ↦ ?_) (by simp)).trans ?_
        · rw [capacitancePotential_of_rightEndpoint_last_le hN c j hgt.le,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj]
          simp
        · rw [capacitancePotential_of_rightEndpoint_last_le hN c ilast hgt.le,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          simp
      rw [hsum, hR0]; simp [ilast]
    · have hrN : (r : ℕ) < N := by have := r.2; omega
      have hr1 : (r : ℕ) + 1 < N := by have := r.2; omega
      let ir : Fin N := ⟨r, hrN⟩
      let ir1 : Fin N := ⟨(r : ℕ) + 1, hr1⟩
      have hmem : x ∈ Icc (c.rightEndpoint ir) (c.leftEndpoint ir1) := ⟨hr.1.le, hr.2.le⟩
      rw [coupledMode_of_mem_gap hN c v 1 0 _ r hmem]
      obtain ⟨_, hR0, hR1⟩ := effState_zero_eq hN c v k r hrN
      have hsumR : ∑ j : Fin N, normCapVec hN c k j * capacitancePotential hN c j x =
          (1 - (x - c.rightEndpoint ir) / c.spacing ir) * normCapVec hN c k ir +
            (x - c.rightEndpoint ir) / c.spacing ir * normCapVec hN c k ir1 := by
        simp_rw [capacitancePotential_of_mem_gap hN c _ r hmem, mul_add, Finset.sum_add_distrib]
        have s1 : (∑ j : Fin N, normCapVec hN c k j *
            ((1 - (x - c.rightEndpoint ir) / c.spacing ir) * if ir = j then 1 else 0)) =
            (1 - (x - c.rightEndpoint ir) / c.spacing ir) * normCapVec hN c k ir := by
          refine (Finset.sum_eq_single ir (fun j _ hj ↦ ?_) (by simp)).trans ?_
          · simp [hj.symm]
          · simp [mul_comm]
        have s2 : (∑ j : Fin N, normCapVec hN c k j *
            ((x - c.rightEndpoint ir) / c.spacing ir * if ir1 = j then 1 else 0)) =
            (x - c.rightEndpoint ir) / c.spacing ir * normCapVec hN c k ir1 := by
          refine (Finset.sum_eq_single ir1 (fun j _ hj ↦ ?_) (by simp)).trans ?_
          · simp [hj.symm]
          · simp [mul_comm]
        rw [s1, s2]
      have hsum : ∑ j : Fin N, (normCapVec hN c k j : ℂ) * (capacitancePotential hN c j x : ℂ) =
          (((1 - (x - c.rightEndpoint ir) / c.spacing ir) * normCapVec hN c k ir +
            (x - c.rightEndpoint ir) / c.spacing ir * normCapVec hN c k ir1 : ℝ) : ℂ) := by
        exact_mod_cast hsumR
      rw [hsum]
      simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, zero_div, neg_zero, odeCos_zero_mu, odeSin_zero_mu, hR0, hR1, dite_eq_left hr1]
      push_cast; ring

private lemma coupledMode_param_contDiffAt_zero {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v : ℝ) (a0 : ℂ) (k : Fin N) (x : ℝ) :
    ContDiffAt ℝ 2 (fun eps : ℝ ↦
      coupledMode hN c v a0 eps (scaledResonanceFreq hN c v k eps) x) 0 := by
  have h1 := ((contDiff_coupledMode_param hN c v a0 x).of_le (m := 2) (by decide)).contDiffAt
    (x := (0, scaledResonanceFreq hN c v k 0))
  have h2 := (contDiffAt_scaledResonanceFreq hN c v k).of_le (m := 2) (by decide)
  exact h1.comp 0 (contDiffAt_id.prodMk h2)

/-- Sharp $O(\sqrt{\delta})$ convergence of the normalised coupled resonance mode to the
leading-order capacitance-potential expansion as $\delta \to 0^+$. -/
theorem coupledMode_sub_capacitancePotential_isBigO_sqrt {N : ℕ} (hN : 0 < N)
    (c : ResonatorChain N) (v : ℝ) (k : Fin N) (x : ℝ) :
    (fun delta : ℝ ↦
      coupledMode hN c v 1 (Real.sqrt delta) (scaledResonanceFreq hN c v k (Real.sqrt delta)) x -
        ∑ j : Fin N,
          ((capacitanceEigenvector c k j / capacitanceEigenvector c k ⟨0, hN⟩ : ℝ) : ℂ) *
            (capacitancePotential hN c j x : ℂ)) =O[𝓝[>] (0 : ℝ)] Real.sqrt := by
  let g : ℝ → ℂ := fun eps ↦ coupledMode hN c v 1 eps (scaledResonanceFreq hN c v k eps) x
  have hg_diff : DifferentiableAt ℝ g 0 :=
    (coupledMode_param_contDiffAt_zero hN c v 1 k x).differentiableAt (by simp)
  have hg_bigO : (fun eps ↦ g eps - g 0) =O[𝓝 0] id :=
    hg_diff.isBigO_sub.congr (fun _ ↦ rfl) (fun _ ↦ by simp)
  have htend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi _))
  have hcomp : (fun delta ↦ g (Real.sqrt delta) - g 0) =O[𝓝[>] (0 : ℝ)] Real.sqrt :=
    hg_bigO.comp_tendsto htend
  have hg0 : g 0 = ∑ j : Fin N,
      ((capacitanceEigenvector c k j / capacitanceEigenvector c k ⟨0, hN⟩ : ℝ) : ℂ) *
        (capacitancePotential hN c j x : ℂ) := by
    dsimp [g]; rw [scaledResonanceFreq_at_zero, coupledMode_zero_eq_sum_capacitancePotential]
  simpa only [g, hg0] using hcomp

/-! ### General-$N$ and Concrete $N = 2$ Refutations of $+ O(\delta)$ -/

private lemma secondOrder_taylor_at_zero {f : ℝ → ℂ} (hf : ContDiffAt ℝ 2 f 0) :
    (fun delta : ℝ ↦
      f (Real.sqrt delta) - f 0 - (Real.sqrt delta : ℂ) * deriv f 0) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨r1, hr1, hr1_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  obtain ⟨C, hC_ev⟩ := hf.differentiableAt_deriv_two.isBigO_sub.bound
  obtain ⟨r2, hr2, hr2_sub⟩ := Metric.mem_nhds_iff.mp hC_ev
  set r : ℝ := min r1 r2
  have hr_pos : 0 < r := lt_min hr1 hr2
  refine Asymptotics.isBigO_iff.mpr ⟨|C|, ?_⟩
  filter_upwards [inter_mem_nhdsWithin (Ioi (0 : ℝ)) (Iio_mem_nhds (pow_pos hr_pos 2))] with
    delta hdelta
  have hdelta_pos : 0 < delta := hdelta.1
  set t : ℝ := Real.sqrt delta
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg delta
  have ht_lt_r : t < r := by
    rw [← Real.sqrt_sq hr_pos.le]; exact Real.sqrt_lt_sqrt hdelta_pos.le hdelta.2
  let g : ℝ → ℂ := fun z ↦ f z - f 0 - (z : ℂ) * deriv f 0
  have hg_deriv : ∀ z ∈ Icc 0 t, HasDerivWithinAt g (deriv f z - deriv f 0) (Icc 0 t) z := by
    intro z hz
    have hzb : z ∈ Metric.ball (0 : ℝ) r1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hz.1]
      exact hz.2.trans_lt (ht_lt_r.trans_le (min_le_left _ _))
    have hdf : DifferentiableAt ℝ f z :=
      (hu_cd.contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hzb)
        hr1_sub)).differentiableAt (by simp)
    have hlin : HasDerivAt (fun w : ℝ ↦ (w : ℂ) * deriv f 0) (deriv f 0) z := by
      simpa [one_mul, Complex.ofReal_one] using
        ((hasDerivAt_id z).ofReal_comp).mul_const (deriv f 0)
    exact ((hdf.hasDerivAt.sub_const (f 0)).sub hlin).hasDerivWithinAt
  have hg_bound : ∀ z ∈ Ico 0 t, ‖deriv f z - deriv f 0‖ ≤ |C| * t := by
    intro z hz
    have hzb : z ∈ Metric.ball (0 : ℝ) r2 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hz.1]
      exact hz.2.trans (ht_lt_r.trans_le (min_le_right _ _))
    have hzC : ‖deriv f z - deriv f 0‖ ≤ C * z := by
      simpa [abs_of_nonneg hz.1] using hr2_sub hzb
    calc ‖deriv f z - deriv f 0‖ ≤ C * z := hzC
      _ ≤ |C| * z := mul_le_mul_of_nonneg_right (le_abs_self C) hz.1
      _ ≤ |C| * t := mul_le_mul_of_nonneg_left hz.2.le (abs_nonneg C)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hg_deriv hg_bound t
    (right_mem_Icc.mpr ht_nonneg)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hmv
  calc ‖g t‖ ≤ |C| * t * t := hmv
    _ = |C| * (t * t) := by ring
    _ = |C| * delta := by rw [Real.mul_self_sqrt hdelta_pos.le]
    _ = |C| * ‖id delta‖ := by simp [Real.norm_of_nonneg hdelta_pos.le]

private lemma complex_eigenvector_apply_zero_ne_zero {N : ℕ} (hN : 0 < N)
    (c : ResonatorChain N) (k : Fin N) (u_eig : Fin N → ℂ) (hu_ne : u_eig ≠ 0)
    (heig : (c.genGaugeCapacitanceMatrix.map (algebraMap ℝ ℂ)).mulVec u_eig =
      (capacitanceEigenvalue c k : ℂ) • u_eig) :
    u_eig ⟨0, hN⟩ ≠ 0 := by
  intro hu0
  have hreal : ∀ (x : Fin N → ℝ),
      c.genGaugeCapacitanceMatrix.mulVec x = capacitanceEigenvalue c k • x →
      x ⟨0, hN⟩ = 0 → x = 0 := by
    intro x hx hx0
    let y : Fin N → ℝ := fun i ↦ (c.transformWeight i)⁻¹ * x i
    have hxy : c.transformMatrix.mulVec y = x := by
      ext i
      rw [c.transformMatrix_def, Matrix.mulVec_diagonal]
      have hw : c.transformWeight i ≠ 0 := (c.transformWeight_pos i).ne'
      simp [y, mul_inv_cancel_left₀ hw]
    have hyeig : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec y =
        capacitanceEigenvalue c k • y :=
      (c.eigenvector_symm_iff (capacitanceEigenvalue c k) y).mpr (by rwa [hxy])
    have hyz : y = 0 :=
      eq_zero_of_symmGen_eigenvector_apply_zero hN c _ y hyeig (by simp [y, hx0])
    rw [← hxy, hyz, Matrix.mulVec_zero]
  have hre : c.genGaugeCapacitanceMatrix.mulVec (fun i ↦ (u_eig i).re) =
      capacitanceEigenvalue c k • (fun i ↦ (u_eig i).re) := by
    ext i; simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using
      congrArg Complex.re (congrFun heig i)
  have him : c.genGaugeCapacitanceMatrix.mulVec (fun i ↦ (u_eig i).im) =
      capacitanceEigenvalue c k • (fun i ↦ (u_eig i).im) := by
    ext i; simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using
      congrArg Complex.im (congrFun heig i)
  have hre0 := hreal _ hre (congrArg Complex.re hu0)
  have him0 := hreal _ him (congrArg Complex.im hu0)
  apply hu_ne; funext i
  exact Complex.ext (congrFun hre0 i) (congrFun him0 i)

private lemma bigO_sqrt_mul_const_eq_zero {c0 : ℂ}
    (h : (fun delta : ℝ ↦ c0 * (Real.sqrt delta : ℂ)) =O[𝓝[>] (0 : ℝ)] id) : c0 = 0 := by
  by_contra hc0
  obtain ⟨C, hC_ev⟩ := h.bound
  have hcn_pos : 0 < ‖c0‖ := norm_pos_iff.mpr hc0
  have hball : Ioo (0 : ℝ) ((‖c0‖ / (2 * (|C| + 1))) ^ 2) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds (sq_pos_of_pos (div_pos hcn_pos (by positivity))))
  obtain ⟨delta, hdelta, hC⟩ := ((Filter.eventually_mem_set.mpr hball).and hC_ev).exists
  have hsq : Real.sqrt delta < ‖c0‖ / (2 * (|C| + 1)) := by
    rw [← Real.sqrt_sq (div_pos hcn_pos (by positivity)).le]
    exact Real.sqrt_lt_sqrt hdelta.1.le hdelta.2
  have hle : ‖c0‖ * Real.sqrt delta ≤ |C| * delta := by
    calc ‖c0‖ * Real.sqrt delta = ‖c0 * (Real.sqrt delta : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg delta)]
      _ ≤ C * ‖id delta‖ := hC
      _ ≤ |C| * ‖id delta‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
      _ = |C| * delta := by simp [Real.norm_of_nonneg hdelta.1.le]
  have hbad : ‖c0‖ ≤ |C| * Real.sqrt delta := by
    have hmul : ‖c0‖ * Real.sqrt delta ≤ (|C| * Real.sqrt delta) * Real.sqrt delta := by
      simpa [mul_assoc, Real.mul_self_sqrt hdelta.1.le] using hle
    exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr hdelta.1)
  have hbad2 : |C| * Real.sqrt delta < ‖c0‖ / 2 := by
    calc |C| * Real.sqrt delta
        ≤ (|C| + 1) * Real.sqrt delta :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) (Real.sqrt_nonneg _)
      _ < (|C| + 1) * (‖c0‖ / (2 * (|C| + 1))) := mul_lt_mul_of_pos_left hsq (by positivity)
      _ = ‖c0‖ / 2 := by
        have hpos : |C| + 1 ≠ 0 := by positivity
        field_simp [hpos]
  linarith

private lemma eventually_mode_eq_a0_mul_coupledMode {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    {v : ℝ} (hv : 0 < v) (k : Fin N) {u : ℝ → ℝ → ℂ}
    (hsol : ∀ᶠ delta in 𝓝[>] (0 : ℝ),
      IsCoupledResonanceSolution hN c v delta (resonanceFreq hN c v k delta) (u delta)) :
    ∀ᶠ delta in 𝓝[>] (0 : ℝ), ∀ x : ℝ,
      u delta x = u delta (c.leftEndpoint ⟨0, hN⟩) *
        coupledMode hN c v 1 (Real.sqrt delta) (scaledResonanceFreq hN c v k (Real.sqrt delta))
          x := by
  filter_upwards [self_mem_nhdsWithin, hsol] with delta hdelta hs x
  have hsq : (Real.sqrt delta) ^ 2 = delta := Real.sq_sqrt hdelta.le
  have hne : Real.sqrt delta ≠ 0 := (Real.sqrt_pos.mpr hdelta).ne'
  rw [resonanceFreq_def] at hs
  nth_rw 1 [← hsq] at hs
  have heq := eq_coupledMode_of_isCoupledResonanceSolution hN c hv hne hs
  rw [congrFun heq x, coupledMode_smul]

private lemma coeff_eq_zero_of_mode_expansion_order_delta {a0 f : ℝ → ℂ} {b0 : ℂ}
    (ha0 : (fun delta : ℝ ↦ a0 delta - b0) =O[𝓝[>] (0 : ℝ)] id)
    (hf : ContDiffAt ℝ 2 f 0)
    (hu : (fun delta : ℝ ↦ a0 delta * f (Real.sqrt delta) - b0 * f 0) =O[𝓝[>] (0 : ℝ)] id) :
    b0 * deriv f 0 = 0 := by
  have htay := secondOrder_taylor_at_zero hf
  have hcont : ContinuousAt f 0 := (hf.differentiableAt (by simp)).continuousAt
  have htend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi _))
  have hf_bdd : ∀ᶠ delta in 𝓝[>] (0 : ℝ), ‖f (Real.sqrt delta)‖ ≤ ‖f 0‖ + 1 := by
    filter_upwards [(hcont.tendsto.comp htend).eventually (Metric.ball_mem_nhds (f 0) one_pos)]
      with delta hball
    have := norm_sub_norm_le (f (Real.sqrt delta)) (f 0)
    dsimp only [Function.comp_def] at hball
    rw [dist_eq_norm] at hball
    linarith
  have h1 : (fun delta : ℝ ↦ (a0 delta - b0) * f (Real.sqrt delta)) =O[𝓝[>] (0 : ℝ)] id := by
    obtain ⟨C, hC_ev⟩ := ha0.bound
    refine Asymptotics.isBigO_iff.mpr ⟨|C| * (‖f 0‖ + 1), ?_⟩
    filter_upwards [hC_ev, hf_bdd] with delta hC hfb
    calc ‖(a0 delta - b0) * f (Real.sqrt delta)‖
        = ‖a0 delta - b0‖ * ‖f (Real.sqrt delta)‖ := norm_mul _ _
      _ ≤ (C * ‖id delta‖) * (‖f 0‖ + 1) :=
          mul_le_mul hC hfb (norm_nonneg _) (le_trans (norm_nonneg _) hC)
      _ ≤ (|C| * ‖id delta‖) * (‖f 0‖ + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)) (by positivity)
      _ = |C| * (‖f 0‖ + 1) * ‖id delta‖ := by ring
  have h2 : (fun delta : ℝ ↦
      b0 * (f (Real.sqrt delta) - f 0 - (Real.sqrt delta : ℂ) * deriv f 0)) =O[
        𝓝[>] (0 : ℝ)] id := htay.const_mul_left b0
  have h3 : (fun delta : ℝ ↦ (b0 * deriv f 0) * (Real.sqrt delta : ℂ)) =O[𝓝[>] (0 : ℝ)] id :=
    ((hu.sub h1).sub h2).congr' (Eventually.of_forall fun _ ↦ by ring)
      (Eventually.of_forall fun _ ↦ rfl)
  exact bigO_sqrt_mul_const_eq_zero h3

/-- General-$N$ refutation of the $+ O(\delta)$ eigenmode remainder: for every non-fundamental
mode $k \ge 1$, every family eventually solving `IsCoupledResonanceSolution`, and every nonzero
eigenvector $u_{\mathrm{eig}}$, the difference cannot be $O(\delta)$ at all spatial points
$x \in \mathbb{R}$. -/
theorem eq_ui_order_delta_false {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) {v : ℝ}
    (hv : 0 < v) {k : Fin N} (hk : 1 ≤ (k : ℕ)) (u : ℝ → ℝ → ℂ)
    (hsol : ∀ᶠ delta in 𝓝[>] (0 : ℝ),
      IsCoupledResonanceSolution hN c v delta (resonanceFreq hN c v k delta) (u delta))
    (u_eig : Fin N → ℂ) (hu_ne : u_eig ≠ 0)
    (heig : (c.genGaugeCapacitanceMatrix.map (algebraMap ℝ ℂ)).mulVec u_eig =
      (capacitanceEigenvalue c k : ℂ) • u_eig) :
    ¬ ∀ x : ℝ,
      (fun delta : ℝ ↦
        u delta x - ∑ j : Fin N, u_eig j * (capacitancePotential hN c j x : ℂ)) =O[
          𝓝[>] (0 : ℝ)] id := by
  intro hO
  have hu_eq := eventually_mode_eq_a0_mul_coupledMode hN c hv k hsol
  let a0 : ℝ → ℂ := fun delta ↦ u delta (c.leftEndpoint ⟨0, hN⟩)
  have hx0_sum : ∑ j : Fin N,
      u_eig j * (capacitancePotential hN c j (c.leftEndpoint ⟨0, hN⟩) : ℂ) = u_eig ⟨0, hN⟩ := by
    refine (Finset.sum_eq_single ⟨0, hN⟩ (fun j _ hj ↦ ?_) (by simp)).trans ?_
    · simp [capacitancePotential_of_le_leftEndpoint_zero hN c j le_rfl, hj.symm]
    · simp [capacitancePotential_of_le_leftEndpoint_zero hN c ⟨0, hN⟩ le_rfl]
  have ha0_O : (fun delta : ℝ ↦ a0 delta - u_eig ⟨0, hN⟩) =O[𝓝[>] (0 : ℝ)] id := by
    simpa only [a0, hx0_sum] using hO (c.leftEndpoint ⟨0, hN⟩)
  set xext : ℝ := c.leftEndpoint ⟨0, hN⟩ - 1
  have hxext_le : xext ≤ c.leftEndpoint ⟨0, hN⟩ := by dsimp [xext]; linarith
  have hxext_sum : ∑ j : Fin N,
      u_eig j * (capacitancePotential hN c j xext : ℂ) = u_eig ⟨0, hN⟩ := by
    refine (Finset.sum_eq_single ⟨0, hN⟩ (fun j _ hj ↦ ?_) (by simp)).trans ?_
    · simp [capacitancePotential_of_le_leftEndpoint_zero hN c j hxext_le, hj.symm]
    · simp [capacitancePotential_of_le_leftEndpoint_zero hN c ⟨0, hN⟩ hxext_le]
  let f : ℝ → ℂ := fun eps ↦
    coupledMode hN c v 1 eps (scaledResonanceFreq hN c v k eps) xext
  have hf_exp : f = fun eps : ℝ ↦
      Complex.exp (Complex.I * ((eps : ℂ) * scaledResonanceFreq hN c v k eps / (v : ℂ))) := by
    funext eps; dsimp [f]
    rw [coupledMode_of_le_leftEndpoint_zero hN c v 1 _ _ hxext_le]
    have hsub : xext - c.leftEndpoint ⟨0, hN⟩ = -1 := by dsimp [xext]; ring
    rw [hsub]; push_cast; ring_nf
  have hf_cd : ContDiffAt ℝ 2 f 0 := coupledMode_param_contDiffAt_zero hN c v 1 k xext
  have hu_xext : (fun delta : ℝ ↦ a0 delta * f (Real.sqrt delta) - u_eig ⟨0, hN⟩ * f 0) =O[
      𝓝[>] (0 : ℝ)] id := by
    have hf0 : f 0 = 1 := by rw [hf_exp]; simp
    have h_ev : (fun delta ↦ u delta xext - ∑ j : Fin N,
          u_eig j * (capacitancePotential hN c j xext : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun delta ↦ a0 delta * f (Real.sqrt delta) - u_eig ⟨0, hN⟩ * f 0) := by
      filter_upwards [hu_eq] with delta hdel
      rw [hdel xext, hxext_sum, hf0, mul_one]
    exact (hO xext).congr' h_ev (Eventually.of_forall fun _ ↦ rfl)
  have hprod := coeff_eq_zero_of_mode_expansion_order_delta ha0_O hf_cd hu_xext
  have hw_diff : DifferentiableAt ℝ (scaledResonanceFreq hN c v k) 0 :=
    ((contDiffAt_scaledResonanceFreq hN c v k).of_le (m := 1) (by decide)).differentiableAt
      (by simp)
  have hd_arg : HasDerivAt (fun eps : ℝ ↦
      Complex.I * ((eps : ℂ) * scaledResonanceFreq hN c v k eps / (v : ℂ)))
      (Complex.I * (scaledResonanceFreq hN c v k 0 / (v : ℂ))) 0 := by
    have heps : HasDerivAt (fun eps : ℝ ↦ (eps : ℂ)) 1 0 := by
      simpa [Complex.ofReal_one] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have hmul := heps.fun_mul hw_diff.hasDerivAt
    simp only [Complex.ofReal_zero, zero_mul, one_mul, add_zero] at hmul
    simpa [mul_div_assoc] using (hmul.div_const (v : ℂ)).const_mul Complex.I
  have hdf : HasDerivAt f (Complex.I * (Real.sqrt (capacitanceEigenvalue c k) : ℂ) / (v : ℂ))
      0 := by
    rw [hf_exp]
    have hexp := hd_arg.cexp
    simp only [Complex.ofReal_zero, zero_mul, zero_div, mul_zero, Complex.exp_zero,
      scaledResonanceFreq_at_zero] at hexp
    convert hexp using 1; ring
  rw [hdf.deriv] at hprod
  have hu0_ne : u_eig ⟨0, hN⟩ ≠ 0 :=
    complex_eigenvector_apply_zero_ne_zero hN c k u_eig hu_ne heig
  have hd_ne : Complex.I * (Real.sqrt (capacitanceEigenvalue c k) : ℂ) / (v : ℂ) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero Complex.I_ne_zero ?_) (Complex.ofReal_ne_zero.mpr hv.ne')
    exact Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (capacitanceEigenvalue_pos hN c hk)).ne'
  exact absurd (mul_eq_zero.mp hprod) (not_or.mpr ⟨hu0_ne, hd_ne⟩)

private lemma hasDerivAt_comp_eps_sq {Phi : ℂ → ℂ} {w : ℝ → ℂ} {c0 a : ℂ}
    (hPhi : DifferentiableAt ℝ Phi c0) (hw : DifferentiableAt ℝ w 0) :
    HasDerivAt (fun eps : ℝ ↦ Phi (c0 - a * ((eps : ℂ) ^ 2 * w eps ^ 2))) 0 0 := by
  have heps : HasDerivAt (fun eps : ℝ ↦ (eps : ℂ)) 1 0 := by
    simpa [Complex.ofReal_one] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hmul := (heps.fun_pow 2).fun_mul (hw.hasDerivAt.fun_pow 2)
  have harg : HasDerivAt (fun eps : ℝ ↦ c0 - a * ((eps : ℂ) ^ 2 * w eps ^ 2)) 0 0 := by
    simpa using (hmul.const_mul a).const_sub c0
  exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hPhi.hasFDerivAt)
    harg).congr_deriv (map_zero _)

private lemma hasDerivAt_eps_sq_mul {g : ℝ → ℂ} (hg : DifferentiableAt ℝ g 0) :
    HasDerivAt (fun eps : ℝ ↦ (eps : ℂ) ^ 2 * g eps) 0 0 := by
  have heps : HasDerivAt (fun eps : ℝ ↦ (eps : ℂ)) 1 0 := by
    simpa [Complex.ofReal_one] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  simpa using (heps.fun_pow 2).fun_mul hg.hasDerivAt

/-- Concrete nonreciprocal $N = 2$ domain counterexample showing that the $+ O(\delta)$
eigenmode remainder fails even when restricted strictly to points $x \in \mathcal{D}$ inside the
resonators. -/
theorem eq_ui_order_delta_counterexample :
    let c : ResonatorChain 2 :=
      ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
        fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩
    let k : Fin 2 := ⟨1, by decide⟩
    ∀ (u : ℝ → ℝ → ℂ),
      (∀ᶠ delta in 𝓝[>] (0 : ℝ),
        IsCoupledResonanceSolution (by decide) c 1 delta (resonanceFreq (by decide) c 1 k delta)
          (u delta)) →
      ∀ (u_eig : Fin 2 → ℂ),
        u_eig ≠ 0 →
        (c.genGaugeCapacitanceMatrix.map (algebraMap ℝ ℂ)).mulVec u_eig =
          (capacitanceEigenvalue c k : ℂ) • u_eig →
        ¬ ∀ x ∈ c.domain,
          (fun delta : ℝ ↦
            u delta x - ∑ j : Fin 2, u_eig j * (capacitancePotential (by decide) c j x : ℂ)) =O[
              𝓝[>] (0 : ℝ)] id := by
  intro c k u hsol u_eig hu_ne heig hO
  have hN : 0 < 2 := by decide
  have hv : (0 : ℝ) < 1 := zero_lt_one
  have hk : 1 ≤ (k : ℕ) := by decide
  have hxL0 : c.leftEndpoint ⟨0, hN⟩ = 0 := c.leftEndpoint_zero hN
  have hxR0 : c.rightEndpoint ⟨0, hN⟩ = 1 := by rw [c.rightEndpoint_def, hxL0]; norm_num
  have hxL1 : c.leftEndpoint ⟨1, by decide⟩ = 2 := by
    rw [c.leftEndpoint_succ_eq 0 (by decide), hxR0]; norm_num
  have hxR1 : c.rightEndpoint ⟨1, by decide⟩ = 3 := by rw [c.rightEndpoint_def, hxL1]; norm_num
  have hx0_mem : (1 / 2 : ℝ) ∈ Icc (c.leftEndpoint ⟨0, hN⟩) (c.rightEndpoint ⟨0, hN⟩) := by
    rw [hxL0, hxR0]; constructor <;> norm_num
  have hx1_mem : (5 / 2 : ℝ) ∈ Icc (c.leftEndpoint ⟨1, by decide⟩)
      (c.rightEndpoint ⟨1, by decide⟩) := by
    rw [hxL1, hxR1]; constructor <;> norm_num
  have hx0_dom : (1 / 2 : ℝ) ∈ c.domain := by
    rw [c.domain_def, mem_iUnion]
    exact ⟨⟨0, hN⟩, by rw [c.resonatorInterval_def, hxL0, hxR0]; constructor <;> norm_num⟩
  have hx1_dom : (5 / 2 : ℝ) ∈ c.domain := by
    rw [c.domain_def, mem_iUnion]
    exact ⟨⟨1, by decide⟩, by rw [c.resonatorInterval_def, hxL1, hxR1]; constructor <;> norm_num⟩
  have hlam_pos : 0 < capacitanceEigenvalue c k := capacitanceEigenvalue_pos hN c hk
  have hz1_pos : 0 < zeta 1 := zeta_pos 1
  have hz1_ne : (zeta 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz1_pos.ne'
  have hlam_eq : capacitanceEigenvalue c k = zeta 1 + zeta (-1) := by
    have hr0 := congrFun (genGauge_mulVec_normCapVec hN c k) ⟨0, hN⟩
    have hr1 := congrFun (genGauge_mulVec_normCapVec hN c k) ⟨1, by decide⟩
    rw [c.genGaugeCapacitanceMatrix_def, ← Matrix.mulVec_mulVec, c.materialMatrix_def,
      Matrix.mulVec_diagonal, gaugeCap_mulVec_apply] at hr0 hr1
    simp only [Nat.sub_self, Nat.zero_add, Pi.smul_apply, smul_eq_mul] at hr0 hr1
    rw [dite_eq_right (Nat.not_lt_zero 0), dite_eq_left (by decide : 1 < 2)] at hr0
    rw [dite_eq_left Nat.zero_lt_one, dite_eq_right (by decide : ¬ (1 + 1 < 2))] at hr1
    rw [normCapVec_zero] at hr0 hr1
    have hce : ∀ i, c.ell i = 1 := fun _ ↦ rfl
    have hcs : ∀ i, c.spacing i = 1 := fun _ ↦ rfl
    have hcv : ∀ i, c.speed i = 1 := fun _ ↦ rfl
    have hcg : ∀ i, c.gamma i = 1 := fun _ ↦ rfl
    simp only [hce, hcs, hcv, hcg, one_pow, div_one, one_mul, mul_one, zero_add, add_zero]
      at hr0 hr1
    have hsum : capacitanceEigenvalue c k *
        (zeta (-1) + zeta 1 * normCapVec hN c k ⟨1, by decide⟩) = 0 := by
      linear_combination -zeta (-1) * hr0 - zeta 1 * hr1
    have hv1 : zeta 1 * normCapVec hN c k ⟨1, by decide⟩ = -zeta (-1) := by
      linarith [(mul_eq_zero.mp hsum).resolve_left hlam_pos.ne']
    linear_combination -hr0 - hv1
  have hlam_div : capacitanceEigenvalue c k / zeta 1 = 1 + Real.exp (-1) := by
    rw [hlam_eq, add_div, div_self hz1_pos.ne', zeta_neg_div_zeta]
  have hueig1 : u_eig ⟨1, by decide⟩ = -(Real.exp (-1) : ℂ) * u_eig ⟨0, hN⟩ := by
    have hr0 := congrFun heig ⟨0, hN⟩
    rw [c.genGaugeCapacitanceMatrix_def, Matrix.map_mul, ← Matrix.mulVec_mulVec,
      c.materialMatrix_def] at hr0
    have hdiag : (Matrix.diagonal fun i : Fin 2 ↦ c.speed i ^ 2 / c.ell i).map
        (algebraMap ℝ ℂ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [c]
    rw [hdiag, Matrix.one_mulVec] at hr0
    have hg0 : (c.gaugeCapacitanceMatrix.map (algebraMap ℝ ℂ)).mulVec u_eig ⟨0, hN⟩ =
        (zeta 1 : ℂ) * (u_eig ⟨0, hN⟩ - u_eig ⟨1, by decide⟩) := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Matrix.map_apply, Complex.coe_algebraMap, c.gaugeCapacitanceMatrix_apply]
      norm_num [c]; ring
    rw [hg0, Pi.smul_apply, smul_eq_mul] at hr0
    have hlamC : (capacitanceEigenvalue c k : ℂ) = (zeta 1 : ℂ) + (zeta (-1) : ℂ) := by
      exact_mod_cast hlam_eq
    rw [hlamC] at hr0
    have h1 : (zeta 1 : ℂ) * u_eig ⟨1, by decide⟩ = -(zeta (-1) : ℂ) * u_eig ⟨0, hN⟩ := by
      linear_combination -hr0
    have hrat : (zeta (-1) : ℂ) / (zeta 1 : ℂ) = (Real.exp (-1) : ℂ) := by
      exact_mod_cast zeta_neg_div_zeta 1
    calc u_eig ⟨1, by decide⟩
        = ((zeta 1 : ℂ) * u_eig ⟨1, by decide⟩) / (zeta 1 : ℂ) := by field_simp [hz1_ne]
      _ = -((zeta (-1) : ℂ) / (zeta 1 : ℂ)) * u_eig ⟨0, hN⟩ := by rw [h1]; ring
      _ = -(Real.exp (-1) : ℂ) * u_eig ⟨0, hN⟩ := by rw [hrat]
  let w : ℝ → ℂ := scaledResonanceFreq hN c 1 k
  have hw_cd : ContDiffAt ℝ 2 w 0 :=
    (contDiffAt_scaledResonanceFreq hN c 1 k).of_le (m := 2) (by decide)
  have hw_diff : DifferentiableAt ℝ w 0 := hw_cd.differentiableAt (by simp)
  let w0 : ℂ := w 0
  let w1 : ℂ := deriv w 0
  have hw0_eq : w0 = (Real.sqrt (capacitanceEigenvalue c k) : ℂ) :=
    scaledResonanceFreq_at_zero hN c 1 k
  have hw0_sq : w0 ^ 2 = (capacitanceEigenvalue c k : ℂ) := by
    rw [hw0_eq, ← Complex.ofReal_pow, Real.sq_sqrt hlam_pos.le]
  have hw0_ne : w0 ≠ 0 := by
    rw [hw0_eq]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hlam_pos).ne'
  let mu_fn : ℝ → ℂ := fun eps ↦ ((1 : ℂ) / 2) ^ 2 - (eps : ℂ) ^ 2 * w eps ^ 2
  have hcos_d : ∀ t : ℝ, HasDerivAt (fun eps : ℝ ↦ odeCos t (mu_fn eps)) 0 0 := fun t ↦ by
    have hdiff : DifferentiableAt ℝ (fun z : ℂ ↦ odeCos t z) ((1 / 2 : ℂ) ^ 2) :=
      (contDiff_odeCos.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) |>.differentiableAt
    simpa [mu_fn] using hasDerivAt_comp_eps_sq (a := 1) hdiff hw_diff
  have hsin_d : ∀ t : ℝ, HasDerivAt (fun eps : ℝ ↦ odeSin t (mu_fn eps)) 0 0 := fun t ↦ by
    have hdiff : DifferentiableAt ℝ (fun z : ℂ ↦ odeSin t z) ((1 / 2 : ℂ) ^ 2) :=
      (contDiff_odeSin.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) |>.differentiableAt
    simpa [mu_fn] using hasDerivAt_comp_eps_sq (a := 1) hdiff hw_diff
  have hsin_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun eps : ℝ ↦ odeSin t (mu_fn eps)) 0 :=
    fun t ↦ (hsin_d t).differentiableAt
  let A00 : ℝ → ℂ := fun eps ↦
    Complex.exp (-1 / 2) * (odeCos 1 (mu_fn eps) + (1 / 2 : ℂ) * odeSin 1 (mu_fn eps))
  let A01 : ℝ → ℂ := fun eps ↦ Complex.exp (-1 / 2) * ((eps : ℂ) ^ 2 * odeSin 1 (mu_fn eps))
  let A10 : ℝ → ℂ := fun eps ↦ -(Complex.exp (-1 / 2) * odeSin 1 (mu_fn eps)) * (w eps) ^ 2
  let A11 : ℝ → ℂ := fun eps ↦
    Complex.exp (-1 / 2) * (odeCos 1 (mu_fn eps) - (1 / 2 : ℂ) * odeSin 1 (mu_fn eps))
  have hA_eq : ∀ (i : Fin 2) (eps : ℝ),
      effResMat c i eps (w eps) = !![A00 eps, A01 eps; A10 eps, A11 eps] := fun i eps ↦ by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [A00, A01, A10, A11, effResMat_def, c, mu_fn]; ring
  have hid1 := ode_sq_half_identities 1 1
  have hsin1_val : Complex.exp (-1 / 2) * odeSin 1 ((1 / 2 : ℂ) ^ 2) = (zeta 1 : ℂ)⁻¹ := by
    simpa [one_div] using odeSin_sq_half_eq_div_zeta 1 zero_lt_one
  let e1 : ℂ := (Real.exp (-1) : ℂ)
  have hA00_0 : A00 0 = 1 := by simpa [A00, mu_fn] using hid1.1
  have hA00_d : HasDerivAt A00 0 0 := by
    simpa [A00] using ((hcos_d 1).fun_add ((hsin_d 1).const_mul (1 / 2 : ℂ))).const_mul
      (Complex.exp (-1 / 2))
  have hA01_0 : A01 0 = 0 := by simp [A01]
  have hA01_d : HasDerivAt A01 0 0 := by
    simpa [A01] using (hasDerivAt_eps_sq_mul (hsin_diff 1)).const_mul (Complex.exp (-1 / 2))
  have hA11_0 : A11 0 = e1 := by simpa [A11, mu_fn, e1, Complex.ofReal_exp] using hid1.2
  have hA11_d : HasDerivAt A11 0 0 := by
    simpa [A11] using ((hcos_d 1).fun_sub ((hsin_d 1).const_mul (1 / 2 : ℂ))).const_mul
      (Complex.exp (-1 / 2))
  have hA10_0 : A10 0 = -(1 + e1) := by
    have h0 : A10 0 = -(Complex.exp (-1 / 2) * odeSin 1 ((1 / 2 : ℂ) ^ 2)) * w0 ^ 2 := by
      simp [A10, mu_fn, w0]
    rw [h0, hsin1_val, hw0_sq]
    have hdiv : (capacitanceEigenvalue c k : ℂ) / (zeta 1 : ℂ) = 1 + e1 := by
      dsimp [e1]; exact_mod_cast hlam_div
    rw [← hdiv]; ring
  have hA10_d : HasDerivAt A10 (-(2 * w0 * w1 / (zeta 1 : ℂ))) 0 := by
    have hf1 : HasDerivAt (fun eps : ℝ ↦ -(Complex.exp (-1 / 2) * odeSin 1 (mu_fn eps))) 0 0 := by
      simpa using ((hsin_d 1).const_mul (Complex.exp (-1 / 2))).fun_neg
    have hf2 : HasDerivAt (fun eps : ℝ ↦ (w eps) ^ 2) (2 * w0 * w1) 0 := by
      simpa [w0, w1, pow_one] using hw_diff.hasDerivAt.fun_pow 2
    have hprod := hf1.fun_mul hf2
    simp only [mu_fn, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, sub_zero, hsin1_val, zero_add] at hprod
    convert hprod using 1; ring
  let q_fn : ℝ → ℂ := fun eps ↦ (eps : ℂ) ^ 2 * (w eps) ^ 2
  have hq0 : q_fn 0 = 0 := by simp [q_fn]
  have hcos_g : HasDerivAt (fun eps : ℝ ↦ odeCos 1 (-q_fn eps)) 0 0 := by
    have hdiff : DifferentiableAt ℝ (fun z : ℂ ↦ odeCos 1 z) 0 :=
      (contDiff_odeCos.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) |>.differentiableAt
    simpa [q_fn] using hasDerivAt_comp_eps_sq (c0 := 0) (a := 1) hdiff hw_diff
  have hsin_g : HasDerivAt (fun eps : ℝ ↦ odeSin 1 (-q_fn eps)) 0 0 := by
    have hdiff : DifferentiableAt ℝ (fun z : ℂ ↦ odeSin 1 z) 0 :=
      (contDiff_odeSin.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) |>.differentiableAt
    simpa [q_fn] using hasDerivAt_comp_eps_sq (c0 := 0) (a := 1) hdiff hw_diff
  have hqsin_g : HasDerivAt (fun eps : ℝ ↦ -q_fn eps * odeSin 1 (-q_fn eps)) 0 0 := by
    have : (fun eps : ℝ ↦ -q_fn eps * odeSin 1 (-q_fn eps)) =
        fun eps : ℝ ↦ (eps : ℂ) ^ 2 * (-(w eps ^ 2) * odeSin 1 (-q_fn eps)) := by
      funext eps; dsimp [q_fn]; ring
    rw [this]; exact hasDerivAt_eps_sq_mul ((hw_diff.pow 2).neg.mul hsin_g.differentiableAt)
  let stL0_1 : ℝ → ℂ := fun eps ↦ -Complex.I * ((eps : ℂ) * w eps)
  let stR0_0 : ℝ → ℂ := fun eps ↦ A00 eps + A01 eps * stL0_1 eps
  let stR0_1 : ℝ → ℂ := fun eps ↦ A10 eps + A11 eps * stL0_1 eps
  let stL1_0 : ℝ → ℂ := fun eps ↦
    odeCos 1 (-q_fn eps) * stR0_0 eps + odeSin 1 (-q_fn eps) * stR0_1 eps
  let stL1_1 : ℝ → ℂ := fun eps ↦
    (-q_fn eps * odeSin 1 (-q_fn eps)) * stR0_0 eps + odeCos 1 (-q_fn eps) * stR0_1 eps
  let stR1_0 : ℝ → ℂ := fun eps ↦ A00 eps * stL1_0 eps + A01 eps * stL1_1 eps
  let stR1_1 : ℝ → ℂ := fun eps ↦ A10 eps * stL1_0 eps + A11 eps * stL1_1 eps
  have hstL0 : ∀ eps, effStateL c 1 1 eps (w eps) 0 = ![1, stL0_1 eps] := fun eps ↦ by
    ext i; fin_cases i <;> simp [effStateL_def, effPropPrefix_zero, stL0_1]
  have hstR0 : ∀ eps,
      effStateR c 1 1 eps (w eps) 0 = ![stR0_0 eps, stR0_1 eps] := fun eps ↦ by
    ext i; fin_cases i <;>
      simp [effStateR_def, hA_eq, hstL0, stR0_0, stR0_1, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hstL1 : ∀ eps,
      effStateL c 1 1 eps (w eps) 1 = ![stL1_0 eps, stL1_1 eps] := fun eps ↦ by
    have hL : effStateL c 1 1 eps (w eps) 1 =
        (effGapMat c 1 0 eps (w eps)).mulVec (effStateR c 1 1 eps (w eps) 0) := by
      change effStateL c 1 1 eps (w eps) ⟨0 + 1, by decide⟩ = _
      rw [effStateL_def, effStateR_def, effStateL_def, effPropPrefix_succ, dite_eq_left hN,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rfl
    rw [hL, hstR0]
    ext i; fin_cases i <;>
      simp [effGapMat_def, c, q_fn, stL1_0, stL1_1, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hstR1 : ∀ eps,
      effStateR c 1 1 eps (w eps) 1 = ![stR1_0 eps, stR1_1 eps] := fun eps ↦ by
    ext i; fin_cases i <;>
      simp [effStateR_def, hA_eq, hstL1, stR1_0, stR1_1, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hstL0_1_0 : stL0_1 0 = 0 := by simp [stL0_1]
  have hstL0_1_d : HasDerivAt stL0_1 (-Complex.I * w0) 0 := by
    have heps : HasDerivAt (fun eps : ℝ ↦ (eps : ℂ)) 1 0 := by
      simpa [Complex.ofReal_one] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    simpa [stL0_1, w0, mul_assoc] using (heps.fun_mul hw_diff.hasDerivAt).const_mul (-Complex.I)
  have hstR0_0_0 : stR0_0 0 = 1 := by dsimp only [stR0_0]; rw [hA00_0, hA01_0, hstL0_1_0]; ring
  have hstR0_0_d : HasDerivAt stR0_0 0 0 := by
    simpa [stR0_0, hA01_0, hstL0_1_0] using hA00_d.fun_add (hA01_d.fun_mul hstL0_1_d)
  have hstR0_1_0 : stR0_1 0 = -(1 + e1) := by
    dsimp only [stR0_1]; rw [hA10_0, hA11_0, hstL0_1_0]; ring
  have hstR0_1_d : HasDerivAt stR0_1 (-(2 * w0 * w1 / (zeta 1 : ℂ)) - Complex.I * e1 * w0) 0 := by
    have hd := hA10_d.fun_add (hA11_d.fun_mul hstL0_1_d)
    simp only [hA11_0, hstL0_1_0, mul_zero] at hd
    exact hd.congr_deriv (by ring)
  have hstL1_0_0 : stL1_0 0 = -e1 := by
    dsimp only [stL1_0]; rw [hq0, neg_zero, odeCos_zero_mu, odeSin_zero_mu, hstR0_0_0, hstR0_1_0]
    simp
  have hstL1_1_0 : stL1_1 0 = -(1 + e1) := by
    dsimp only [stL1_1]; rw [hq0, neg_zero, odeCos_zero_mu, odeSin_zero_mu, hstR0_0_0, hstR0_1_0]
    ring
  have hstL1_0_d : HasDerivAt stL1_0 (-(2 * w0 * w1 / (zeta 1 : ℂ)) - Complex.I * e1 * w0) 0 := by
    have hd := (hcos_g.fun_mul hstR0_0_d).fun_add (hsin_g.fun_mul hstR0_1_d)
    simp only [hq0, neg_zero, odeCos_zero_mu, odeSin_zero_mu, hstR0_0_0, hstR0_1_0,
      zero_mul, one_mul, add_zero] at hd
    convert hd using 1; simp
  have hstL1_1_d : HasDerivAt stL1_1 (-(2 * w0 * w1 / (zeta 1 : ℂ)) - Complex.I * e1 * w0) 0 := by
    have hd := (hqsin_g.fun_mul hstR0_0_d).fun_add (hcos_g.fun_mul hstR0_1_d)
    simp only [hq0, neg_zero, odeCos_zero_mu, odeSin_zero_mu, hstR0_0_0, hstR0_1_0,
      zero_mul, one_mul, add_zero] at hd
    convert hd using 1; ring
  have hstR1_0_0 : stR1_0 0 = -e1 := by
    dsimp only [stR1_0]; rw [hA00_0, hstL1_0_0, hA01_0, hstL1_1_0]; ring
  have hstR1_0_d : HasDerivAt stR1_0 (-(2 * w0 * w1 / (zeta 1 : ℂ)) - Complex.I * e1 * w0) 0 := by
    have hd := (hA00_d.fun_mul hstL1_0_d).fun_add (hA01_d.fun_mul hstL1_1_d)
    simp only [hA00_0, hA01_0, hstL1_0_0, hstL1_1_0, zero_mul, one_mul, add_zero] at hd
    convert hd using 1; ring
  have hstR1_1_d : HasDerivAt stR1_1
      (2 * (1 + e1) * w0 * w1 / (zeta 1 : ℂ) + Complex.I * e1 * w0) 0 := by
    have hd := (hA10_d.fun_mul hstL1_0_d).fun_add (hA11_d.fun_mul hstL1_1_d)
    simp only [hA10_0, hA11_0, hstL1_0_0, hstL1_1_0, zero_mul, zero_add] at hd
    convert hd using 1; ring
  have hdisp_d : HasDerivAt (fun eps : ℝ ↦ dispersionFn hN c 1 (eps, w eps))
      (2 * (1 + e1) * w0 * w1 / (zeta 1 : ℂ) + 2 * Complex.I * e1 * w0) 0 := by
    have hfeq : (fun eps : ℝ ↦ dispersionFn hN c 1 (eps, w eps)) =
        fun eps : ℝ ↦ stR1_1 eps - Complex.I * ((eps : ℂ) * w eps) * stR1_0 eps := by
      funext eps
      rw [dispersionFn_def]; dsimp only; rw [Complex.ofReal_one, div_one]
      change effStateR c 1 1 eps (w eps) 1 1 -
        Complex.I * ((eps : ℂ) * w eps) * effStateR c 1 1 eps (w eps) 1 0 = _
      rw [hstR1]; rfl
    rw [hfeq]
    have heps : HasDerivAt (fun eps : ℝ ↦ (eps : ℂ)) 1 0 := by
      simpa [Complex.ofReal_one] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have hrad : HasDerivAt (fun eps : ℝ ↦ Complex.I * ((eps : ℂ) * w eps) * stR1_0 eps)
        (Complex.I * w0 * (-e1)) 0 := by
      simpa [w0, hstR1_0_0] using
        ((heps.fun_mul hw_diff.hasDerivAt).const_mul Complex.I).fun_mul hstR1_0_d
    convert hstR1_1_d.fun_sub hrad using 1; ring
  have hdisp_0 : deriv (fun eps : ℝ ↦ dispersionFn hN c 1 (eps, w eps)) 0 = 0 := by
    rw [EventuallyEq.deriv_eq (eventually_dispersionFn_scaledResonanceFreq_eq_zero hN c 1 hk),
      deriv_const]
  rw [hdisp_d.deriv] at hdisp_0
  have h1pe1 : 1 + e1 ≠ 0 := by
    dsimp [e1]; exact_mod_cast (by positivity : (0 : ℝ) < 1 + Real.exp (-1)).ne'
  have hslope : 2 * w0 * w1 / (zeta 1 : ℂ) = -(2 * Complex.I * e1 * w0 / (1 + e1)) := by
    rw [← neg_div]; exact (eq_div_iff h1pe1).mpr (by linear_combination hdisp_0)
  have hstL1_0_val : -(2 * w0 * w1 / (zeta 1 : ℂ)) - Complex.I * e1 * w0 =
      Complex.I * w0 * e1 * (1 - e1) / (1 + e1) := by
    rw [hslope]; field_simp [h1pe1]; ring
  let g0 : ℝ → ℂ := fun eps ↦ coupledMode hN c 1 1 eps (w eps) (1 / 2)
  let f1 : ℝ → ℂ := fun eps ↦ coupledMode hN c 1 1 eps (w eps) (5 / 2)
  have hg0_eq : g0 = fun eps : ℝ ↦
      Complex.exp (-1 * ((1 / 2 : ℝ) : ℂ) / 2) *
        ((odeCos (1 / 2) (mu_fn eps) + (1 / 2 : ℂ) * odeSin (1 / 2) (mu_fn eps)) * 1 +
          (eps : ℂ) ^ 2 * (odeSin (1 / 2) (mu_fn eps) * stL0_1 eps)) := by
    funext eps; dsimp [g0]
    rw [coupledMode_of_mem_Icc hN c 1 1 eps (w eps) ⟨0, hN⟩ hx0_mem]
    have ht : (1 / 2 : ℝ) - c.leftEndpoint ⟨0, hN⟩ = 1 / 2 := by rw [hxL0]; ring
    have h0 : (⟨0, hN⟩ : Fin 2) = 0 := rfl
    rw [ht, h0, hstL0]; simp [c, mu_fn]; ring
  have hf1_eq : f1 = fun eps : ℝ ↦
      Complex.exp (-1 * ((1 / 2 : ℝ) : ℂ) / 2) *
        ((odeCos (1 / 2) (mu_fn eps) + (1 / 2 : ℂ) * odeSin (1 / 2) (mu_fn eps)) * stL1_0 eps +
          (eps : ℂ) ^ 2 * (odeSin (1 / 2) (mu_fn eps) * stL1_1 eps)) := by
    funext eps; dsimp [f1]
    rw [coupledMode_of_mem_Icc hN c 1 1 eps (w eps) ⟨1, by decide⟩ hx1_mem]
    have ht : (5 / 2 : ℝ) - c.leftEndpoint ⟨1, by decide⟩ = 1 / 2 := by rw [hxL1]; ring
    have h1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    rw [ht, h1, hstL1]; simp [c, mu_fn]; ring
  have hid_half := (ode_sq_half_identities 1 (1 / 2)).1
  have hg0_0 : g0 0 = 1 := by rw [hg0_eq]; simpa [mu_fn] using hid_half
  have hg0_d : HasDerivAt g0 0 0 := by
    rw [hg0_eq]
    have hA : HasDerivAt (fun eps : ℝ ↦
        (odeCos (1 / 2) (mu_fn eps) + (1 / 2 : ℂ) * odeSin (1 / 2) (mu_fn eps)) * 1) 0 0 := by
      simpa using ((hcos_d (1 / 2)).fun_add ((hsin_d (1 / 2)).const_mul (1 / 2 : ℂ))).mul_const 1
    have hB : HasDerivAt (fun eps : ℝ ↦
        (eps : ℂ) ^ 2 * (odeSin (1 / 2) (mu_fn eps) * stL0_1 eps)) 0 0 :=
      hasDerivAt_eps_sq_mul ((hsin_diff (1 / 2)).mul hstL0_1_d.differentiableAt)
    simpa using (hA.fun_add hB).const_mul (Complex.exp (-1 * ((1 / 2 : ℝ) : ℂ) / 2))
  have hf1_0 : f1 0 = -e1 := by
    rw [hf1_eq]
    simp only [mu_fn, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, sub_zero, hstL1_0_0, add_zero]
    rw [← mul_assoc]; simpa [one_div] using congrArg (· * (-e1)) hid_half
  have hf1_d : HasDerivAt f1 (Complex.I * w0 * e1 * (1 - e1) / (1 + e1)) 0 := by
    rw [hf1_eq]
    have hP_d : HasDerivAt (fun eps : ℝ ↦
        odeCos (1 / 2) (mu_fn eps) + (1 / 2 : ℂ) * odeSin (1 / 2) (mu_fn eps)) 0 0 := by
      simpa using (hcos_d (1 / 2)).fun_add ((hsin_d (1 / 2)).const_mul (1 / 2 : ℂ))
    have h2_d : HasDerivAt (fun eps : ℝ ↦
        (eps : ℂ) ^ 2 * (odeSin (1 / 2) (mu_fn eps) * stL1_1 eps)) 0 0 :=
      hasDerivAt_eps_sq_mul ((hsin_diff (1 / 2)).mul hstL1_1_d.differentiableAt)
    have htot := ((hP_d.fun_mul hstL1_0_d).fun_add h2_d).const_mul
      (Complex.exp (-1 * ((1 / 2 : ℝ) : ℂ) / 2))
    simp only [zero_mul, zero_add, add_zero, mu_fn, Complex.ofReal_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at htot
    have h1' : Complex.exp (-1 * ((1 / 2 : ℝ) : ℂ) / 2) *
        (odeCos (1 / 2) ((1 / 2 : ℂ) ^ 2) + 1 / 2 * odeSin (1 / 2) ((1 / 2 : ℂ) ^ 2)) = 1 := by
      simpa [one_div] using hid_half
    exact htot.congr_deriv (by rw [← mul_assoc, h1', one_mul, hstL1_0_val])
  have hu_eq := eventually_mode_eq_a0_mul_coupledMode hN c hv k hsol
  let a0 : ℝ → ℂ := fun delta ↦ u delta (c.leftEndpoint ⟨0, hN⟩)
  have hx0_sum : ∑ j : Fin 2,
      u_eig j * (capacitancePotential hN c j (1 / 2) : ℂ) = u_eig ⟨0, hN⟩ := by
    rw [Fin.sum_univ_two, capacitancePotential_of_mem_Icc hN c ⟨0, hN⟩ 0 hx0_mem,
      capacitancePotential_of_mem_Icc hN c ⟨0, hN⟩ 1 hx0_mem]
    simp
  have hx1_sum : ∑ j : Fin 2,
      u_eig j * (capacitancePotential hN c j (5 / 2) : ℂ) = u_eig ⟨0, hN⟩ * (-e1) := by
    rw [Fin.sum_univ_two, capacitancePotential_of_mem_Icc hN c ⟨1, by decide⟩ 0 hx1_mem,
      capacitancePotential_of_mem_Icc hN c ⟨1, by decide⟩ 1 hx1_mem]
    have h0 : (⟨0, hN⟩ : Fin 2) = 0 := rfl
    have h1 : (1 : Fin 2) = ⟨1, by decide⟩ := rfl
    simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, Complex.ofReal_zero, mul_zero,
      Complex.ofReal_one, mul_one, zero_add, Fin.zero_eta, mul_neg]
    rw [h1, hueig1, h0]; dsimp [e1]; ring
  have hg0_cd : ContDiffAt ℝ 2 g0 0 := coupledMode_param_contDiffAt_zero hN c 1 1 k (1 / 2)
  have hf1_cd : ContDiffAt ℝ 2 f1 0 := coupledMode_param_contDiffAt_zero hN c 1 1 k (5 / 2)
  have ha0_O : (fun delta : ℝ ↦ a0 delta - u_eig ⟨0, hN⟩) =O[𝓝[>] (0 : ℝ)] id := by
    have hg0_tay : (fun delta ↦ g0 (Real.sqrt delta) - 1) =O[𝓝[>] (0 : ℝ)] id := by
      simpa [hg0_0, hg0_d.deriv] using secondOrder_taylor_at_zero hg0_cd
    have hprod_O : (fun delta ↦ (a0 delta - u_eig ⟨0, hN⟩) * g0 (Real.sqrt delta)) =O[
        𝓝[>] (0 : ℝ)] id := by
      have h_ev : (fun delta ↦ u delta (1 / 2) - ∑ j : Fin 2,
            u_eig j * (capacitancePotential hN c j (1 / 2) : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun delta ↦ (a0 delta - u_eig ⟨0, hN⟩) * g0 (Real.sqrt delta) +
            u_eig ⟨0, hN⟩ * (g0 (Real.sqrt delta) - 1)) := by
        filter_upwards [hu_eq] with delta hdel
        rw [hdel (1 / 2), hx0_sum]; dsimp [a0, g0]; ring
      exact ((hO (1 / 2) hx0_dom).congr' h_ev (Eventually.of_forall fun _ ↦ rfl)).sub
        (hg0_tay.const_mul_left (u_eig ⟨0, hN⟩)) |>.congr'
          (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
    have htend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi _))
    have hg_half : ∀ᶠ delta in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ ‖g0 (Real.sqrt delta)‖ := by
      have hc := (hg0_cd.differentiableAt (by simp)).continuousAt
      filter_upwards [(hc.tendsto.comp htend).eventually
        (Metric.ball_mem_nhds (g0 0) (by norm_num : (0 : ℝ) < 1 / 2))] with delta hball
      dsimp only [Function.comp_def] at hball
      rw [dist_eq_norm, hg0_0] at hball
      have := norm_sub_norm_le (1 : ℂ) (g0 (Real.sqrt delta))
      rw [norm_one] at this; linarith [norm_sub_rev (g0 (Real.sqrt delta)) 1]
    obtain ⟨C, hC_ev⟩ := hprod_O.bound
    refine Asymptotics.isBigO_iff.mpr ⟨2 * |C|, ?_⟩
    filter_upwards [hC_ev, hg_half] with delta hC hg
    have hmul : (1 / 2 : ℝ) * ‖a0 delta - u_eig ⟨0, hN⟩‖ ≤ |C| * ‖id delta‖ := by
      calc (1 / 2 : ℝ) * ‖a0 delta - u_eig ⟨0, hN⟩‖
          ≤ ‖g0 (Real.sqrt delta)‖ * ‖a0 delta - u_eig ⟨0, hN⟩‖ :=
              mul_le_mul_of_nonneg_right hg (norm_nonneg _)
        _ = ‖(a0 delta - u_eig ⟨0, hN⟩) * g0 (Real.sqrt delta)‖ := by rw [norm_mul, mul_comm]
        _ ≤ C * ‖id delta‖ := hC
        _ ≤ |C| * ‖id delta‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
    linarith
  have hu_x1 : (fun delta : ℝ ↦ a0 delta * f1 (Real.sqrt delta) - u_eig ⟨0, hN⟩ * f1 0) =O[
      𝓝[>] (0 : ℝ)] id := by
    have h_ev : (fun delta ↦ u delta (5 / 2) - ∑ j : Fin 2,
          u_eig j * (capacitancePotential hN c j (5 / 2) : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun delta ↦ a0 delta * f1 (Real.sqrt delta) - u_eig ⟨0, hN⟩ * f1 0) := by
      filter_upwards [hu_eq] with delta hdel
      rw [hdel (5 / 2), hx1_sum, hf1_0]
    exact (hO (5 / 2) hx1_dom).congr' h_ev (Eventually.of_forall fun _ ↦ rfl)
  have hprod := coeff_eq_zero_of_mode_expansion_order_delta ha0_O hf1_cd hu_x1
  rw [hf1_d.deriv] at hprod
  have hu0_ne : u_eig ⟨0, hN⟩ ≠ 0 :=
    complex_eigenvector_apply_zero_ne_zero hN c k u_eig hu_ne heig
  have he1_ne : e1 ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-1))
  have h1me1_ne : 1 - e1 ≠ 0 := by
    have hlt : Real.exp (-1) < 1 := by simp [Real.exp_lt_one_iff]
    dsimp [e1]; exact_mod_cast sub_ne_zero.mpr hlt.ne'
  have hd_ne : Complex.I * w0 * e1 * (1 - e1) / (1 + e1) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hw0_ne) he1_ne)
      h1me1_ne) h1pe1
  exact absurd (mul_eq_zero.mp hprod) (not_or.mpr ⟨hu0_ne, hd_ne⟩)

/-- Unconditional joint-hypothesis non-vacuity witness for `eq_ui_order_delta_false` and
`eq_ui_order_delta_counterexample` on a nonreciprocal $N = 2$ chain ($\gamma_i > 0$, $v = 1$,
$k = 1$). -/
theorem eq_ui_order_delta_nonvacuous :
    let c : ResonatorChain 2 :=
      ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1,
        fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩
    let k : Fin 2 := ⟨1, by decide⟩
    let u : ℝ → ℝ → ℂ := fun delta ↦
      coupledMode (by decide) c 1 1 (Real.sqrt delta)
        (scaledResonanceFreq (by decide) c 1 k (Real.sqrt delta))
    let u_eig : Fin 2 → ℂ := fun j ↦ (capacitanceEigenvector c k j : ℂ)
    (∀ i : Fin 2, 0 < c.gamma i) ∧
      (∀ᶠ delta in 𝓝[>] (0 : ℝ), u delta ≠ 0) ∧
      (∀ᶠ delta in 𝓝[>] (0 : ℝ),
        IsCoupledResonanceSolution (by decide) c 1 delta (resonanceFreq (by decide) c 1 k delta)
          (u delta)) ∧
      u_eig ≠ 0 ∧
      (c.genGaugeCapacitanceMatrix.map (algebraMap ℝ ℂ)).mulVec u_eig =
        (capacitanceEigenvalue c k : ℂ) • u_eig := by
  intro c k u u_eig
  have hmode := eventually_isCoupledResonanceSolution_coupledMode (by decide : 0 < 2) c
    (by norm_num : (0 : ℝ) < 1) (k := k) (by decide : 1 ≤ (k : ℕ))
  refine ⟨fun _ ↦ zero_lt_one, hmode.mono fun _ h ↦ h.2, hmode.mono fun _ h ↦ h.1, ?_, ?_⟩
  · intro hzero
    apply capacitanceEigenvector_ne_zero c k
    ext j
    simpa [u_eig] using congrArg Complex.re (congrFun hzero j)
  · have hreal := genGaugeCapacitanceMatrix_mulVec_capacitanceEigenvector c k
    ext i
    have hi := congrArg (algebraMap ℝ ℂ) (congrFun hreal i)
    simpa [Matrix.mulVec, dotProduct, u_eig] using hi

end Papers.arxiv_2507_02096
