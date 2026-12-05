module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Tenna, "Relaxation Schemes for
   Flows in Networks: Application to Shallow Water and Blood Flow Equations", arXiv:2512.02989
   (v1), https://arxiv.org/abs/2512.02989. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02989.DiscreteKinetic
public import Papers.arxiv_2512_02989.RiemannCurves

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Network Junction Riemann Problems (`arXiv:2512.02989v1`, Sections 5–6)

Formalization of Sections 5–6 (`\label{Section:JRP}`,
`main_Tenna.tex:756-1359`) of Tommaso Tenna (2025), *Relaxation Schemes for Flows in Networks:
Application to Shallow Water and Blood Flow Equations* (`arXiv:2512.02989v1`), under standard
Lean axioms (re-exporting Appendix A wave curves from `Papers.arxiv_2512_02989.RiemannCurves`).

## Main declarations

* `IsRelaxationJunctionNM`, `junctionHeightNM`, `junctionSolveNM`,
  `existsUnique_relaxationJunctionNM`, `junctionHeightNM_pos`,
  `relaxationJunctionNM_massFlux_eq`: general `(n, m)` weighted relaxation junction solver,
  unique solvability, positivity, and Lax–Friedrichs mass-flux conservation.
* `swWidthFlux`, `IsBottleneckWidthJunction`, `bottleneckSolveWidth`,
  `existsUnique_bottleneckWidthJunction`, `bottleneckSolveWidth_unit_eq_junctionSolveSW`,
  `IsBottleneckEnergyJunction`, `junctionSolveSW_isBottleneckEnergyJunction`,
  `isBottleneckEnergyJunction_head_iff`: width-varying bottleneck and Bernoulli energy-continuity
  junction formulations.
* `IsOneInTwoOutJunction`, `oneInTwoOutSolve`, `existsUnique_oneInTwoOutJunction`,
  `IsTwoInOneOutJunction`, `twoInOneOutSolve`, `existsUnique_twoInOneOutJunction`,
  `bfPressure_eq_iff`: explicit `(1, 2)` and `(2, 1)` junction solvers and arterial pressure
  continuity equivalence.
* `sw_bottleneck_ft_initial_subcritical`, `sw_bottleneck_supercritical_left_wellPosed`,
  `sw_oneInTwoOut_all_supercritical_wellPosed`, `bf_oneInTwoOut_symmetric_balance`,
  `bf_oneInTwoOut_test1_balance`, `bf_oneInTwoOut_test2_imbalance`: shallow water and arterial
  junction benchmarks.

## Source correspondence

* Section 5 (`main_Tenna.tex:756-866`):
  `IsRelaxationJunctionNM`, `junctionHeightNM`, `junctionSolveNM`,
  `existsUnique_relaxationJunctionNM`, `swWidthFlux`, `bottleneckSolveWidth`,
  `IsBottleneckEnergyJunction`, `isBottleneckEnergyJunction_head_iff`, `oneInTwoOutSolve`,
  `twoInOneOutSolve`.
* Section 6 (`main_Tenna.tex:971-1359`):
  `sw_bottleneck_ft_initial_subcritical`, `sw_bottleneck_supercritical_left_wellPosed`,
  `sw_oneInTwoOut_all_supercritical_wellPosed`, `bf_oneInTwoOut_symmetric_balance`,
  `bf_oneInTwoOut_test1_balance`, `bf_oneInTwoOut_test2_imbalance`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_02989

open Finset NumericalAnalysis.FiniteVolume

/-! ### 1. General `(n, m)` Relaxation Junction Riemann Problem -/

section GeneralJunction

/-- Relaxation coupling predicate for `n` incoming and `m` outgoing canals with cross-section
weights `αIn, αOut` and relaxation speeds `lamIn, lamOut`. -/
def IsRelaxationJunctionNM {n m : ℕ} (αIn lamIn : Fin n → ℝ) (αOut lamOut : Fin m → ℝ)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ)
    (uInStar : Fin n → Fin 2 → ℝ) (uOutStar : Fin m → Fin 2 → ℝ) : Prop :=
  (∑ i, αIn i * uInStar i 1 = ∑ j, αOut j * uOutStar j 1) ∧
    (∃ hStar : ℝ, (∀ i, uInStar i 0 = hStar) ∧ (∀ j, uOutStar j 0 = hStar)) ∧
    (∀ i, phiL (lamIn i) (uIn i) (uInStar i) = 0) ∧
    (∀ j, phiR (lamOut j) (uOut j) (uOutStar j) = 0)

@[simp, grind =]
theorem isRelaxationJunctionNM_iff {n m : ℕ} (αIn lamIn : Fin n → ℝ) (αOut lamOut : Fin m → ℝ)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ)
    (uInStar : Fin n → Fin 2 → ℝ) (uOutStar : Fin m → Fin 2 → ℝ) :
    IsRelaxationJunctionNM αIn lamIn αOut lamOut uIn uOut uInStar uOutStar ↔
      (∑ i, αIn i * uInStar i 1 = ∑ j, αOut j * uOutStar j 1) ∧
        (∃ hStar : ℝ, (∀ i, uInStar i 0 = hStar) ∧ (∀ j, uOutStar j 0 = hStar)) ∧
        (∀ i, phiL (lamIn i) (uIn i) (uInStar i) = 0) ∧
        (∀ j, phiR (lamOut j) (uOut j) (uOutStar j) = 0) := by rfl

/-- Closed-form common interface height/area `h^*` at an `(n, m)` relaxation junction. -/
def junctionHeightNM {n m : ℕ} (αIn lamIn : Fin n → ℝ) (αOut lamOut : Fin m → ℝ)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ) : ℝ :=
  (∑ i, αIn i * lamIn i * (uIn i 0 + uIn i 1 / lamIn i) +
    ∑ j, αOut j * lamOut j * (uOut j 0 - uOut j 1 / lamOut j)) /
    (∑ i, αIn i * lamIn i + ∑ j, αOut j * lamOut j)

theorem junctionHeightNM_def {n m : ℕ} (αIn lamIn : Fin n → ℝ) (αOut lamOut : Fin m → ℝ)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ) :
    junctionHeightNM αIn lamIn αOut lamOut uIn uOut =
      (∑ i, αIn i * lamIn i * (uIn i 0 + uIn i 1 / lamIn i) +
        ∑ j, αOut j * lamOut j * (uOut j 0 - uOut j 1 / lamOut j)) /
        (∑ i, αIn i * lamIn i + ∑ j, αOut j * lamOut j) := by rfl

/-- Closed-form incoming and outgoing ghost states `(uIn^*, uOut^*)` at an `(n, m)` junction. -/
def junctionSolveNM {n m : ℕ} (αIn lamIn : Fin n → ℝ) (αOut lamOut : Fin m → ℝ)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ) :
    (Fin n → Fin 2 → ℝ) × (Fin m → Fin 2 → ℝ) :=
  let hStar := junctionHeightNM αIn lamIn αOut lamOut uIn uOut
  (fun i ↦ ![hStar, lamIn i * ((uIn i 0 + uIn i 1 / lamIn i) - hStar)],
   fun j ↦ ![hStar, lamOut j * (hStar - (uOut j 0 - uOut j 1 / lamOut j))])

theorem junctionSolveNM_def {n m : ℕ} (αIn lamIn : Fin n → ℝ) (αOut lamOut : Fin m → ℝ)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ) :
    junctionSolveNM αIn lamIn αOut lamOut uIn uOut =
      let hStar := junctionHeightNM αIn lamIn αOut lamOut uIn uOut
      (fun i ↦ ![hStar, lamIn i * ((uIn i 0 + uIn i 1 / lamIn i) - hStar)],
       fun j ↦ ![hStar, lamOut j * (hStar - (uOut j 0 - uOut j 1 / lamOut j))]) := by rfl

@[simp, grind =]
theorem junctionSolveNM_fst_zero {n m : ℕ} (αIn lamIn : Fin n → ℝ) (αOut lamOut : Fin m → ℝ)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ) (i : Fin n) :
    (junctionSolveNM αIn lamIn αOut lamOut uIn uOut).1 i 0 =
      junctionHeightNM αIn lamIn αOut lamOut uIn uOut := by rfl

@[simp, grind =]
theorem junctionSolveNM_fst_one {n m : ℕ} (αIn lamIn : Fin n → ℝ) (αOut lamOut : Fin m → ℝ)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ) (i : Fin n) :
    (junctionSolveNM αIn lamIn αOut lamOut uIn uOut).1 i 1 =
      lamIn i * ((uIn i 0 + uIn i 1 / lamIn i) -
        junctionHeightNM αIn lamIn αOut lamOut uIn uOut) := by rfl

@[simp, grind =]
theorem junctionSolveNM_snd_zero {n m : ℕ} (αIn lamIn : Fin n → ℝ) (αOut lamOut : Fin m → ℝ)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ) (j : Fin m) :
    (junctionSolveNM αIn lamIn αOut lamOut uIn uOut).2 j 0 =
      junctionHeightNM αIn lamIn αOut lamOut uIn uOut := by rfl

@[simp, grind =]
theorem junctionSolveNM_snd_one {n m : ℕ} (αIn lamIn : Fin n → ℝ) (αOut lamOut : Fin m → ℝ)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ) (j : Fin m) :
    (junctionSolveNM αIn lamIn αOut lamOut uIn uOut).2 j 1 =
      lamOut j * (junctionHeightNM αIn lamIn αOut lamOut uIn uOut -
        (uOut j 0 - uOut j 1 / lamOut j)) := by rfl

private lemma weighted_sum_sub {k : ℕ} (α lam a : Fin k → ℝ) (hS : ℝ) :
    ∑ i, α i * (lam i * (a i - hS)) =
      (∑ i, α i * lam i * a i) - (∑ i, α i * lam i) * hS := by
  calc ∑ i, α i * (lam i * (a i - hS))
      = ∑ i, (α i * lam i * a i - (α i * lam i) * hS) := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ i, α i * lam i * a i) - (∑ i, α i * lam i) * hS := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]

/-- `junctionSolveNM` satisfies `IsRelaxationJunctionNM` whenever all relaxation speeds and the
total weighted wave-speed denominator are nonzero. -/
theorem junctionSolveNM_spec {n m : ℕ} {αIn lamIn : Fin n → ℝ} {αOut lamOut : Fin m → ℝ}
    (hLamIn : ∀ i, lamIn i ≠ 0) (hLamOut : ∀ j, lamOut j ≠ 0)
    (hDenom : ∑ i, αIn i * lamIn i + ∑ j, αOut j * lamOut j ≠ 0)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ) :
    let sol := junctionSolveNM αIn lamIn αOut lamOut uIn uOut
    IsRelaxationJunctionNM αIn lamIn αOut lamOut uIn uOut sol.1 sol.2 := by
  set hS := junctionHeightNM αIn lamIn αOut lamOut uIn uOut
  refine ⟨?_, ⟨hS, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [junctionSolveNM_fst_one, junctionSolveNM_snd_one]
    have h1 := weighted_sum_sub αIn lamIn (fun i ↦ uIn i 0 + uIn i 1 / lamIn i) hS
    have h2 : ∑ j, αOut j * (lamOut j * (hS - (uOut j 0 - uOut j 1 / lamOut j))) =
        (∑ j, αOut j * lamOut j) * hS -
          ∑ j, αOut j * lamOut j * (uOut j 0 - uOut j 1 / lamOut j) := by
      have := weighted_sum_sub αOut lamOut (fun j ↦ uOut j 0 - uOut j 1 / lamOut j) hS
      calc ∑ j, αOut j * (lamOut j * (hS - (uOut j 0 - uOut j 1 / lamOut j)))
          = -∑ j, αOut j * (lamOut j * ((uOut j 0 - uOut j 1 / lamOut j) - hS)) := by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by linarith
    have hmul : (∑ i, αIn i * lamIn i + ∑ j, αOut j * lamOut j) * hS =
        ∑ i, αIn i * lamIn i * (uIn i 0 + uIn i 1 / lamIn i) +
          ∑ j, αOut j * lamOut j * (uOut j 0 - uOut j 1 / lamOut j) := by
      dsimp only [hS]; rw [junctionHeightNM_def, mul_div_cancel₀ _ hDenom]
    linarith
  · rw [phiL_def, junctionSolveNM_fst_zero, junctionSolveNM_fst_one,
      mul_div_cancel_left₀ _ (hLamIn i)]; ring
  · rw [phiR_def, junctionSolveNM_snd_zero, junctionSolveNM_snd_one,
      mul_div_cancel_left₀ _ (hLamOut j)]; ring

/-- Existence and uniqueness of the `(n, m)` relaxation junction state pair. -/
theorem existsUnique_relaxationJunctionNM {n m : ℕ} {αIn lamIn : Fin n → ℝ}
    {αOut lamOut : Fin m → ℝ} (hLamIn : ∀ i, lamIn i ≠ 0) (hLamOut : ∀ j, lamOut j ≠ 0)
    (hDenom : ∑ i, αIn i * lamIn i + ∑ j, αOut j * lamOut j ≠ 0)
    (uIn : Fin n → Fin 2 → ℝ) (uOut : Fin m → Fin 2 → ℝ) :
    ∃! pair : (Fin n → Fin 2 → ℝ) × (Fin m → Fin 2 → ℝ),
      IsRelaxationJunctionNM αIn lamIn αOut lamOut uIn uOut pair.1 pair.2 := by
  refine ⟨junctionSolveNM αIn lamIn αOut lamOut uIn uOut,
    junctionSolveNM_spec hLamIn hLamOut hDenom uIn uOut, ?_⟩
  rintro ⟨uInS, uOutS⟩ ⟨hmass, ⟨hS, hhIn, hhOut⟩, hPhiIn, hPhiOut⟩
  dsimp only at hmass hhIn hhOut hPhiIn hPhiOut
  have hqIn : ∀ i, uInS i 1 = lamIn i * ((uIn i 0 + uIn i 1 / lamIn i) - hS) := fun i ↦ by
    have hi := hPhiIn i; rw [phiL_def, hhIn i] at hi
    have hd : uInS i 1 / lamIn i = (uIn i 0 + uIn i 1 / lamIn i) - hS := by linarith
    rw [div_eq_iff (hLamIn i)] at hd; linarith
  have hqOut : ∀ j, uOutS j 1 = lamOut j * (hS - (uOut j 0 - uOut j 1 / lamOut j)) := fun j ↦ by
    have hj := hPhiOut j; rw [phiR_def, hhOut j] at hj
    have hd : uOutS j 1 / lamOut j = hS - (uOut j 0 - uOut j 1 / lamOut j) := by linarith
    rw [div_eq_iff (hLamOut j)] at hd; linarith
  have h1 : ∑ i, αIn i * uInS i 1 =
      (∑ i, αIn i * lamIn i * (uIn i 0 + uIn i 1 / lamIn i)) - (∑ i, αIn i * lamIn i) * hS := by
    simpa only [hqIn] using weighted_sum_sub αIn lamIn (fun i ↦ uIn i 0 + uIn i 1 / lamIn i) hS
  have h2 : ∑ j, αOut j * uOutS j 1 =
      (∑ j, αOut j * lamOut j) * hS -
        ∑ j, αOut j * lamOut j * (uOut j 0 - uOut j 1 / lamOut j) := by
    have := weighted_sum_sub αOut lamOut (fun j ↦ uOut j 0 - uOut j 1 / lamOut j) hS
    have hneg : ∑ j, αOut j * uOutS j 1 =
        -∑ j, αOut j * (lamOut j * ((uOut j 0 - uOut j 1 / lamOut j) - hS)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hqOut j]; ring
    linarith
  have hhS : hS = junctionHeightNM αIn lamIn αOut lamOut uIn uOut := by
    rw [junctionHeightNM_def, eq_div_iff hDenom]; linarith
  ext i k
  · revert k; rw [Fin.forall_fin_two]
    exact ⟨(hhIn i).trans hhS, (hqIn i).trans (by rw [hhS]; rfl)⟩
  · revert k; rw [Fin.forall_fin_two]
    exact ⟨(hhOut i).trans hhS, (hqOut i).trans (by rw [hhS]; rfl)⟩

/-- Strict positivity `0 < h^*` of the `(n, m)` junction height when all cross sections and
relaxation speeds are positive, all invariants are nonnegative, and one is strictly positive. -/
theorem junctionHeightNM_pos {n m : ℕ} {αIn lamIn : Fin n → ℝ} {αOut lamOut : Fin m → ℝ}
    {uIn : Fin n → Fin 2 → ℝ} {uOut : Fin m → Fin 2 → ℝ}
    (hIn : ∀ i, 0 < αIn i ∧ 0 < lamIn i ∧ 0 ≤ uIn i 0 + uIn i 1 / lamIn i)
    (hOut : ∀ j, 0 < αOut j ∧ 0 < lamOut j ∧ 0 ≤ uOut j 0 - uOut j 1 / lamOut j)
    (hStrict : (∃ i, 0 < uIn i 0 + uIn i 1 / lamIn i) ∨
      (∃ j, 0 < uOut j 0 - uOut j 1 / lamOut j)) :
    0 < junctionHeightNM αIn lamIn αOut lamOut uIn uOut := by
  rw [junctionHeightNM_def]
  have hNI : 0 ≤ ∑ i, αIn i * lamIn i * (uIn i 0 + uIn i 1 / lamIn i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hIn i).1.le (hIn i).2.1.le) (hIn i).2.2
  have hNO : 0 ≤ ∑ j, αOut j * lamOut j * (uOut j 0 - uOut j 1 / lamOut j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hOut j).1.le (hOut j).2.1.le) (hOut j).2.2
  have hDI : 0 ≤ ∑ i, αIn i * lamIn i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hIn i).1.le (hIn i).2.1.le
  have hDO : 0 ≤ ∑ j, αOut j * lamOut j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hOut j).1.le (hOut j).2.1.le
  rcases hStrict with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · have h1 := Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (mul_nonneg (hIn i).1.le (hIn i).2.1.le) (hIn i).2.2)
      ⟨i₀, Finset.mem_univ i₀, mul_pos (mul_pos (hIn i₀).1 (hIn i₀).2.1) hi₀⟩
    have h2 := Finset.sum_pos' (fun i _ ↦ mul_nonneg (hIn i).1.le (hIn i).2.1.le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hIn i₀).1 (hIn i₀).2.1⟩
    exact div_pos (by linarith) (by linarith)
  · have h1 := Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (mul_nonneg (hOut j).1.le (hOut j).2.1.le) (hOut j).2.2)
      ⟨j₀, Finset.mem_univ j₀, mul_pos (mul_pos (hOut j₀).1 (hOut j₀).2.1) hj₀⟩
    have h2 := Finset.sum_pos' (fun j _ ↦ mul_nonneg (hOut j).1.le (hOut j).2.1.le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hOut j₀).1 (hOut j₀).2.1⟩
    exact div_pos (by linarith) (by linarith)

/-- Exact weighted Lax–Friedrichs mass-flux conservation across an `(n, m)` relaxation junction. -/
theorem relaxationJunctionNM_massFlux_eq {n m : ℕ}
    {FIn : Fin n → (Fin 2 → ℝ) → Fin 2 → ℝ} {FOut : Fin m → (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hFIn : ∀ i u, FIn i u 0 = u 1) (hFOut : ∀ j u, FOut j u 0 = u 1)
    {αIn lamIn : Fin n → ℝ} {αOut lamOut : Fin m → ℝ}
    (hLamIn : ∀ i, lamIn i ≠ 0) (hLamOut : ∀ j, lamOut j ≠ 0)
    {uIn uInStar : Fin n → Fin 2 → ℝ} {uOut uOutStar : Fin m → Fin 2 → ℝ}
    (hJunc : IsRelaxationJunctionNM αIn lamIn αOut lamOut uIn uOut uInStar uOutStar) :
    ∑ i, αIn i * laxFriedrichsFlux (FIn i) (lamIn i) (uIn i) (uInStar i) 0 =
      ∑ j, αOut j * laxFriedrichsFlux (FOut j) (lamOut j) (uOutStar j) (uOut j) 0 := by
  obtain ⟨hmass, _, hPhiIn, hPhiOut⟩ := hJunc
  have hIn : ∀ i, laxFriedrichsFlux (FIn i) (lamIn i) (uIn i) (uInStar i) 0 = uInStar i 1 :=
    fun i ↦ (junctionSolveSW_massFlux_eq (hFIn i) (hLamIn i) one_ne_zero
      (uIn i) (uInStar i) (uInStar i) (uInStar i) (hPhiIn i) (by simp [phiR_def])).1
  have hOut : ∀ j, laxFriedrichsFlux (FOut j) (lamOut j) (uOutStar j) (uOut j) 0 = uOutStar j 1 :=
    fun j ↦ (junctionSolveSW_massFlux_eq (hFOut j) one_ne_zero (hLamOut j)
      (uOutStar j) (uOut j) (uOutStar j) (uOutStar j) (by simp [phiL_def]) (hPhiOut j)).2
  simpa only [hIn, hOut] using hmass

end GeneralJunction

/-! ### 2. Bottleneck, `(1, 2)` Bifurcation, and `(2, 1)` Merging Junctions -/

section SpecializedJunctions

/-- Width-weighted shallow water conservative flux `F(u) = (q, α (q² / h) + (1 / 2) g h²)ᵀ`. -/
def swWidthFlux (g α : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 1, α * (u 1 ^ 2 / u 0) + (1 / 2 : ℝ) * g * u 0 ^ 2]

theorem swWidthFlux_def (g α : ℝ) (u : Fin 2 → ℝ) :
    swWidthFlux g α u = ![u 1, α * (u 1 ^ 2 / u 0) + (1 / 2 : ℝ) * g * u 0 ^ 2] := by rfl

@[simp, grind =]
theorem swWidthFlux_zero (g α : ℝ) (u : Fin 2 → ℝ) : swWidthFlux g α u 0 = u 1 := by rfl

@[simp, grind =]
theorem swWidthFlux_one (g α : ℝ) (u : Fin 2 → ℝ) :
    swWidthFlux g α u 1 = α * (u 1 ^ 2 / u 0) + (1 / 2 : ℝ) * g * u 0 ^ 2 := by rfl

/-- At unit width `α = 1`, `swWidthFlux` coincides with `swFlux`. -/
theorem swWidthFlux_unit (g : ℝ) (u : Fin 2 → ℝ) : swWidthFlux g 1 u = swFlux g u := by
  ext i; revert i; rw [Fin.forall_fin_two]
  refine ⟨by simp, ?_⟩
  simp only [swWidthFlux_one, swFlux_one, one_mul]

/-- Width-weighted `(1, 1)` bottleneck relaxation predicate (`α₁ q₁^* = α₂ q₂^*`, `h₁^* = h₂^*`). -/
def IsBottleneckWidthJunction (αL αR lamL lamR : ℝ) (uL uR uLStar uRStar : Fin 2 → ℝ) : Prop :=
  αL * uLStar 1 = αR * uRStar 1 ∧ uLStar 0 = uRStar 0 ∧
    phiL lamL uL uLStar = 0 ∧ phiR lamR uR uRStar = 0

@[simp, grind =]
theorem isBottleneckWidthJunction_iff (αL αR lamL lamR : ℝ) (uL uR uLStar uRStar : Fin 2 → ℝ) :
    IsBottleneckWidthJunction αL αR lamL lamR uL uR uLStar uRStar ↔
      αL * uLStar 1 = αR * uRStar 1 ∧ uLStar 0 = uRStar 0 ∧
        phiL lamL uL uLStar = 0 ∧ phiR lamR uR uRStar = 0 := by rfl

/-- Closed-form width-weighted `(1, 1)` bottleneck relaxation solver. -/
def bottleneckSolveWidth (αL αR lamL lamR : ℝ) (uL uR : Fin 2 → ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let a := uL 0 + uL 1 / lamL
  let b := uR 0 - uR 1 / lamR
  let hStar := (αL * lamL * a + αR * lamR * b) / (αL * lamL + αR * lamR)
  (![hStar, lamL * (a - hStar)], ![hStar, lamR * (hStar - b)])

theorem bottleneckSolveWidth_def (αL αR lamL lamR : ℝ) (uL uR : Fin 2 → ℝ) :
    bottleneckSolveWidth αL αR lamL lamR uL uR =
      let a := uL 0 + uL 1 / lamL
      let b := uR 0 - uR 1 / lamR
      let hStar := (αL * lamL * a + αR * lamR * b) / (αL * lamL + αR * lamR)
      (![hStar, lamL * (a - hStar)], ![hStar, lamR * (hStar - b)]) := by rfl

/-- Unique solvability of the width-weighted bottleneck relaxation system. -/
theorem existsUnique_bottleneckWidthJunction {αL αR lamL lamR : ℝ}
    (hL : lamL ≠ 0) (hR : lamR ≠ 0) (hDen : αL * lamL + αR * lamR ≠ 0) (uL uR : Fin 2 → ℝ) :
    ∃! p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      IsBottleneckWidthJunction αL αR lamL lamR uL uR p.1 p.2 := by
  refine ⟨bottleneckSolveWidth αL αR lamL lamR uL uR, ?_, ?_⟩
  · refine ⟨?_, rfl, ?_, ?_⟩
    · simp only [bottleneckSolveWidth_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hDen]; ring
    · simp only [phiL_def, bottleneckSolveWidth_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [hL]; ring
    · simp only [phiR_def, bottleneckSolveWidth_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [hR]; ring
  · rintro ⟨uLS, uRS⟩ ⟨hmass, hh, hPhiL, hPhiR⟩
    dsimp only at hmass hh hPhiL hPhiR
    rw [phiL_def] at hPhiL; rw [phiR_def, ← hh] at hPhiR
    have hqL : uLS 1 = lamL * ((uL 0 + uL 1 / lamL) - uLS 0) := by
      have hd : uLS 1 / lamL = (uL 0 + uL 1 / lamL) - uLS 0 := by linarith
      rw [div_eq_iff hL] at hd; linarith
    have hqR : uRS 1 = lamR * (uLS 0 - (uR 0 - uR 1 / lamR)) := by
      have hd : uRS 1 / lamR = uLS 0 - (uR 0 - uR 1 / lamR) := by linarith
      rw [div_eq_iff hR] at hd; linarith
    have hhS : uLS 0 = (αL * lamL * (uL 0 + uL 1 / lamL) + αR * lamR * (uR 0 - uR 1 / lamR)) /
        (αL * lamL + αR * lamR) := by
      rw [eq_div_iff hDen]; rw [hqL, hqR] at hmass; linarith
    ext i <;> (revert i; rw [Fin.forall_fin_two])
    · exact ⟨hhS, hqL.trans (by rw [hhS]; rfl)⟩
    · exact ⟨hh.symm.trans hhS, hqR.trans (by rw [hhS]; rfl)⟩

/-- At unit cross sections `α₁ = α₂ = 1`, `bottleneckSolveWidth` reduces to `junctionSolveSW`. -/
theorem bottleneckSolveWidth_unit_eq_junctionSolveSW {lamL lamR : ℝ} (hLR : lamL + lamR ≠ 0)
    (uL uR : Fin 2 → ℝ) :
    bottleneckSolveWidth 1 1 lamL lamR uL uR =
      (junctionSolveSW lamL lamR uL uR, junctionSolveSW lamL lamR uL uR) := by
  ext i <;> (revert i; rw [Fin.forall_fin_two]; refine ⟨by simp [bottleneckSolveWidth_def], ?_⟩) <;>
    (simp only [bottleneckSolveWidth_def, junctionSolveSW_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul]; field_simp [hLR]; ring)

/-- Bottleneck junction predicate imposing Bernoulli energy continuity alongside mass balance. -/
def IsBottleneckEnergyJunction (g lamL lamR : ℝ) (uL uR uLStar uRStar : Fin 2 → ℝ) : Prop :=
  uLStar 1 = uRStar 1 ∧
    g * uLStar 0 + (1 / 2 : ℝ) * swVel uLStar ^ 2 =
      g * uRStar 0 + (1 / 2 : ℝ) * swVel uRStar ^ 2 ∧
    phiL lamL uL uLStar = 0 ∧ phiR lamR uR uRStar = 0

@[simp, grind =]
theorem isBottleneckEnergyJunction_iff (g lamL lamR : ℝ) (uL uR uLStar uRStar : Fin 2 → ℝ) :
    IsBottleneckEnergyJunction g lamL lamR uL uR uLStar uRStar ↔
      uLStar 1 = uRStar 1 ∧
        g * uLStar 0 + (1 / 2 : ℝ) * swVel uLStar ^ 2 =
          g * uRStar 0 + (1 / 2 : ℝ) * swVel uRStar ^ 2 ∧
        phiL lamL uL uLStar = 0 ∧ phiR lamR uR uRStar = 0 := by rfl

/-- The equal-height relaxation state `junctionSolveSW` satisfies `IsBottleneckEnergyJunction`. -/
theorem junctionSolveSW_isBottleneckEnergyJunction (g : ℝ) {lamL lamR : ℝ}
    (hL : lamL ≠ 0) (hR : lamR ≠ 0) (hLR : lamL + lamR ≠ 0) (uL uR : Fin 2 → ℝ) :
    let uStar := junctionSolveSW lamL lamR uL uR
    IsBottleneckEnergyJunction g lamL lamR uL uR uStar uStar := by
  intro uStar
  obtain ⟨hPhiL, hPhiR⟩ := junctionSolveSW_spec hL hR hLR uL uR
  exact ⟨rfl, rfl, hPhiL, hPhiR⟩

/-- Algebraic head-continuity factorization of `IsBottleneckEnergyJunction` for positive depths
`h₁^* > 0, h₂^* > 0`: Bernoulli energy continuity factors into the equal-depth branch
`h₁^* = h₂^*` and the conjugate hydraulic-jump branch `2 g (h₁^* h₂^*)² = (q^*)² (h₁^* + h₂^*)`. -/
theorem isBottleneckEnergyJunction_head_iff {g lamL lamR : ℝ}
    {uL uR uLStar uRStar : Fin 2 → ℝ} (h1 : 0 < uLStar 0) (h2 : 0 < uRStar 0) :
    IsBottleneckEnergyJunction g lamL lamR uL uR uLStar uRStar ↔
      uLStar 1 = uRStar 1 ∧
        (uLStar 0 = uRStar 0 ∨
          2 * g * (uLStar 0 * uRStar 0) ^ 2 = uLStar 1 ^ 2 * (uLStar 0 + uRStar 0)) ∧
        phiL lamL uL uLStar = 0 ∧ phiR lamR uR uRStar = 0 := by
  rw [isBottleneckEnergyJunction_iff, swVel_def, swVel_def]
  refine and_congr_right fun hq ↦ and_congr_left fun _ ↦ ?_
  have hden : 2 * (uLStar 0 * uRStar 0) ^ 2 ≠ 0 := by positivity
  have hid :
      (g * uLStar 0 + (1 / 2 : ℝ) * (uLStar 1 / uLStar 0) ^ 2) -
          (g * uRStar 0 + (1 / 2 : ℝ) * (uRStar 1 / uRStar 0) ^ 2) =
        ((uLStar 0 - uRStar 0) *
            (2 * g * (uLStar 0 * uRStar 0) ^ 2 - uLStar 1 ^ 2 * (uLStar 0 + uRStar 0))) /
          (2 * (uLStar 0 * uRStar 0) ^ 2) := by
    rw [hq]; field_simp [h1.ne', h2.ne']; ring
  rw [← sub_eq_zero, hid, div_eq_zero_iff, or_iff_left hden, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Virtual-junction consistency: on a uniform state `u`, `junctionSolveSW` returns `u`. -/
theorem junctionSolveSW_self {lamL lamR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0)
    (hLR : lamL + lamR ≠ 0) (u : Fin 2 → ℝ) :
    junctionSolveSW lamL lamR u u = u :=
  (junctionSolveSW_unique hL hR hLR u u u u rfl rfl
    (by simp [phiL_def]) (by simp [phiR_def])).1.symm

/-- Discontinuous-topography lake-at-rest preservation across a virtual bottleneck junction. -/
theorem junctionSolveSW_lake_at_rest {lamL lamR zL zR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0)
    (hLR : lamL + lamR ≠ 0) {uL uR : Fin 2 → ℝ}
    (hw : uL 0 + zL = uR 0 + zR) (hqL : uL 1 = 0) (hqR : uR 1 = 0) :
    let recStates := reconstructSWStates zL zR uL uR
    junctionSolveSW lamL lamR recStates.1 recStates.2 = recStates.1 := by
  intro recStates
  rw [← reconstructSWStates_lake_at_rest hw hqL hqR]
  exact junctionSolveSW_self hL hR hLR recStates.1

/-- Injectivity of the arterial wall pressure law `bfPressure pRef β a₀` on `[0, ∞)` when
`β ≠ 0` and `0 < a₀`. -/
theorem bfPressure_eq_iff (pRef : ℝ) {β a₀ a₁ a₂ : ℝ} (hβ : β ≠ 0) (ha₀ : 0 < a₀)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    bfPressure pRef β a₀ a₁ = bfPressure pRef β a₀ a₂ ↔ a₁ = a₂ := by
  rw [bfPressure_def, bfPressure_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq : Real.sqrt (a₁ / a₀) = Real.sqrt (a₂ / a₀) := by
    have := mul_left_cancel₀ hβ (show β * (Real.sqrt (a₁ / a₀) - 1) =
      β * (Real.sqrt (a₂ / a₀) - 1) by linarith); linarith
  exact (div_left_inj₀ ha₀.ne').mp
    ((Real.sqrt_inj (div_nonneg ha₁ ha₀.le) (div_nonneg ha₂ ha₀.le)).mp hsq)

/-- Equivalence of equal vessel areas and arterial pressure continuity `p₁^* = p₂^* = p₃^*`. -/
theorem arterial_threeCanal_pressure_eq_iff (pRef : ℝ) {β a₀ : ℝ} (hβ : β ≠ 0) (ha₀ : 0 < a₀)
    {u1Star u2Star u3Star : Fin 2 → ℝ}
    (ha1 : 0 ≤ u1Star 0) (ha2 : 0 ≤ u2Star 0) (ha3 : 0 ≤ u3Star 0) :
    (bfPressure pRef β a₀ (u1Star 0) = bfPressure pRef β a₀ (u2Star 0) ∧
      bfPressure pRef β a₀ (u2Star 0) = bfPressure pRef β a₀ (u3Star 0)) ↔
      (u1Star 0 = u2Star 0 ∧ u2Star 0 = u3Star 0) := by
  rw [bfPressure_eq_iff pRef hβ ha₀ ha1 ha2, bfPressure_eq_iff pRef hβ ha₀ ha2 ha3]

private lemma weighted_avg_three_pos {w1 w2 w3 x1 x2 x3 : ℝ}
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hpos : 0 < x1 + x2 + x3) :
    0 < (w1 * x1 + w2 * x2 + w3 * x3) / (w1 + w2 + w3) := by
  set m := min w1 (min w2 w3)
  have hm : 0 < m := lt_min hw1 (lt_min hw2 hw3)
  have hle : m * (x1 + x2 + x3) ≤ w1 * x1 + w2 * x2 + w3 * x3 := by
    have h1 : m * x1 ≤ w1 * x1 := mul_le_mul_of_nonneg_right (min_le_left _ _) hx1
    have h2 : m * x2 ≤ w2 * x2 :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hx2
    have h3 : m * x3 ≤ w3 * x3 :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hx3
    linarith
  exact div_pos (lt_of_lt_of_le (mul_pos hm hpos) hle) (by linarith)

/-- Relaxation junction system for one incoming canal and two outgoing canals. -/
def IsOneInTwoOutJunction (lam1 lam2 lam3 : ℝ)
    (u1 u2 u3 u1Star u2Star u3Star : Fin 2 → ℝ) : Prop :=
  u1Star 1 = u2Star 1 + u3Star 1 ∧ u1Star 0 = u2Star 0 ∧ u2Star 0 = u3Star 0 ∧
    phiL lam1 u1 u1Star = 0 ∧ phiR lam2 u2 u2Star = 0 ∧ phiR lam3 u3 u3Star = 0

@[simp, grind =]
theorem isOneInTwoOutJunction_iff (lam1 lam2 lam3 : ℝ)
    (u1 u2 u3 u1Star u2Star u3Star : Fin 2 → ℝ) :
    IsOneInTwoOutJunction lam1 lam2 lam3 u1 u2 u3 u1Star u2Star u3Star ↔
      u1Star 1 = u2Star 1 + u3Star 1 ∧ u1Star 0 = u2Star 0 ∧ u2Star 0 = u3Star 0 ∧
        phiL lam1 u1 u1Star = 0 ∧ phiR lam2 u2 u2Star = 0 ∧ phiR lam3 u3 u3Star = 0 := by rfl

/-- Closed-form relaxation solver for one incoming canal and two outgoing canals. -/
def oneInTwoOutSolve (lam1 lam2 lam3 : ℝ) (u1 u2 u3 : Fin 2 → ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let a1 := u1 0 + u1 1 / lam1
  let b2 := u2 0 - u2 1 / lam2
  let b3 := u3 0 - u3 1 / lam3
  let hStar := (lam1 * a1 + lam2 * b2 + lam3 * b3) / (lam1 + lam2 + lam3)
  (![hStar, lam1 * (a1 - hStar)], ![hStar, lam2 * (hStar - b2)], ![hStar, lam3 * (hStar - b3)])

theorem oneInTwoOutSolve_def (lam1 lam2 lam3 : ℝ) (u1 u2 u3 : Fin 2 → ℝ) :
    oneInTwoOutSolve lam1 lam2 lam3 u1 u2 u3 =
      let a1 := u1 0 + u1 1 / lam1
      let b2 := u2 0 - u2 1 / lam2
      let b3 := u3 0 - u3 1 / lam3
      let hStar := (lam1 * a1 + lam2 * b2 + lam3 * b3) / (lam1 + lam2 + lam3)
      (![hStar, lam1 * (a1 - hStar)],
       ![hStar, lam2 * (hStar - b2)],
       ![hStar, lam3 * (hStar - b3)]) := by rfl

/-- Unique solvability of the `(1, 2)` relaxation junction system. -/
theorem existsUnique_oneInTwoOutJunction {lam1 lam2 lam3 : ℝ}
    (h1 : lam1 ≠ 0) (h2 : lam2 ≠ 0) (h3 : lam3 ≠ 0) (hSum : lam1 + lam2 + lam3 ≠ 0)
    (u1 u2 u3 : Fin 2 → ℝ) :
    ∃! t : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ),
      IsOneInTwoOutJunction lam1 lam2 lam3 u1 u2 u3 t.1 t.2.1 t.2.2 := by
  refine ⟨oneInTwoOutSolve lam1 lam2 lam3 u1 u2 u3, ?_, ?_⟩
  · refine ⟨?_, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [oneInTwoOutSolve_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hSum]; ring
    · simp only [phiL_def, oneInTwoOutSolve_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [h1]; ring
    · simp only [phiR_def, oneInTwoOutSolve_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [h2]; ring
    · simp only [phiR_def, oneInTwoOutSolve_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [h3]; ring
  · rintro ⟨u1S, u2S, u3S⟩ ⟨hmass, hh12, hh23, hP1, hP2, hP3⟩
    dsimp only at hmass hh12 hh23 hP1 hP2 hP3
    have hh13 : u1S 0 = u3S 0 := hh12.trans hh23
    rw [phiL_def] at hP1; rw [phiR_def, ← hh12] at hP2; rw [phiR_def, ← hh13] at hP3
    have hq1 : u1S 1 = lam1 * ((u1 0 + u1 1 / lam1) - u1S 0) := by
      have hd : u1S 1 / lam1 = (u1 0 + u1 1 / lam1) - u1S 0 := by linarith
      rw [div_eq_iff h1] at hd; linarith
    have hq2 : u2S 1 = lam2 * (u1S 0 - (u2 0 - u2 1 / lam2)) := by
      have hd : u2S 1 / lam2 = u1S 0 - (u2 0 - u2 1 / lam2) := by linarith
      rw [div_eq_iff h2] at hd; linarith
    have hq3 : u3S 1 = lam3 * (u1S 0 - (u3 0 - u3 1 / lam3)) := by
      have hd : u3S 1 / lam3 = u1S 0 - (u3 0 - u3 1 / lam3) := by linarith
      rw [div_eq_iff h3] at hd; linarith
    have hhS : u1S 0 = (lam1 * (u1 0 + u1 1 / lam1) + lam2 * (u2 0 - u2 1 / lam2) +
        lam3 * (u3 0 - u3 1 / lam3)) / (lam1 + lam2 + lam3) := by
      rw [eq_div_iff hSum]; rw [hq1, hq2, hq3] at hmass; linarith
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i; revert i; rw [Fin.forall_fin_two])
    · exact ⟨hhS, hq1.trans (by rw [hhS]; rfl)⟩
    · exact ⟨hh12.symm.trans hhS, hq2.trans (by rw [hhS]; rfl)⟩
    · exact ⟨hh13.symm.trans hhS, hq3.trans (by rw [hhS]; rfl)⟩

/-- Strict positivity of the `(1, 2)` junction height/area `h^*`. -/
theorem oneInTwoOutSolve_height_pos {lam1 lam2 lam3 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) {u1 u2 u3 : Fin 2 → ℝ}
    (ha1 : 0 ≤ u1 0 + u1 1 / lam1) (hb2 : 0 ≤ u2 0 - u2 1 / lam2)
    (hb3 : 0 ≤ u3 0 - u3 1 / lam3)
    (hpos : 0 < (u1 0 + u1 1 / lam1) + (u2 0 - u2 1 / lam2) + (u3 0 - u3 1 / lam3)) :
    0 < (oneInTwoOutSolve lam1 lam2 lam3 u1 u2 u3).1 0 :=
  weighted_avg_three_pos h1 h2 h3 ha1 hb2 hb3 hpos

/-- Relaxation junction system for two incoming canals and one outgoing canal. -/
def IsTwoInOneOutJunction (lam1 lam2 lam3 : ℝ)
    (u1 u2 u3 u1Star u2Star u3Star : Fin 2 → ℝ) : Prop :=
  u1Star 1 + u2Star 1 = u3Star 1 ∧ u1Star 0 = u2Star 0 ∧ u2Star 0 = u3Star 0 ∧
    phiL lam1 u1 u1Star = 0 ∧ phiL lam2 u2 u2Star = 0 ∧ phiR lam3 u3 u3Star = 0

@[simp, grind =]
theorem isTwoInOneOutJunction_iff (lam1 lam2 lam3 : ℝ)
    (u1 u2 u3 u1Star u2Star u3Star : Fin 2 → ℝ) :
    IsTwoInOneOutJunction lam1 lam2 lam3 u1 u2 u3 u1Star u2Star u3Star ↔
      u1Star 1 + u2Star 1 = u3Star 1 ∧ u1Star 0 = u2Star 0 ∧ u2Star 0 = u3Star 0 ∧
        phiL lam1 u1 u1Star = 0 ∧ phiL lam2 u2 u2Star = 0 ∧ phiR lam3 u3 u3Star = 0 := by rfl

/-- Closed-form relaxation solver for two incoming canals and one outgoing canal. -/
def twoInOneOutSolve (lam1 lam2 lam3 : ℝ) (u1 u2 u3 : Fin 2 → ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let a1 := u1 0 + u1 1 / lam1
  let a2 := u2 0 + u2 1 / lam2
  let b3 := u3 0 - u3 1 / lam3
  let hStar := (lam1 * a1 + lam2 * a2 + lam3 * b3) / (lam1 + lam2 + lam3)
  (![hStar, lam1 * (a1 - hStar)], ![hStar, lam2 * (a2 - hStar)], ![hStar, lam3 * (hStar - b3)])

theorem twoInOneOutSolve_def (lam1 lam2 lam3 : ℝ) (u1 u2 u3 : Fin 2 → ℝ) :
    twoInOneOutSolve lam1 lam2 lam3 u1 u2 u3 =
      let a1 := u1 0 + u1 1 / lam1
      let a2 := u2 0 + u2 1 / lam2
      let b3 := u3 0 - u3 1 / lam3
      let hStar := (lam1 * a1 + lam2 * a2 + lam3 * b3) / (lam1 + lam2 + lam3)
      (![hStar, lam1 * (a1 - hStar)],
       ![hStar, lam2 * (a2 - hStar)],
       ![hStar, lam3 * (hStar - b3)]) := by rfl

/-- Unique solvability of the `(2, 1)` relaxation junction system. -/
theorem existsUnique_twoInOneOutJunction {lam1 lam2 lam3 : ℝ}
    (h1 : lam1 ≠ 0) (h2 : lam2 ≠ 0) (h3 : lam3 ≠ 0) (hSum : lam1 + lam2 + lam3 ≠ 0)
    (u1 u2 u3 : Fin 2 → ℝ) :
    ∃! t : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ),
      IsTwoInOneOutJunction lam1 lam2 lam3 u1 u2 u3 t.1 t.2.1 t.2.2 := by
  refine ⟨twoInOneOutSolve lam1 lam2 lam3 u1 u2 u3, ?_, ?_⟩
  · refine ⟨?_, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [twoInOneOutSolve_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hSum]; ring
    · simp only [phiL_def, twoInOneOutSolve_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [h1]; ring
    · simp only [phiL_def, twoInOneOutSolve_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [h2]; ring
    · simp only [phiR_def, twoInOneOutSolve_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [h3]; ring
  · rintro ⟨u1S, u2S, u3S⟩ ⟨hmass, hh12, hh23, hP1, hP2, hP3⟩
    dsimp only at hmass hh12 hh23 hP1 hP2 hP3
    have hh13 : u1S 0 = u3S 0 := hh12.trans hh23
    rw [phiL_def] at hP1; rw [phiL_def, ← hh12] at hP2; rw [phiR_def, ← hh13] at hP3
    have hq1 : u1S 1 = lam1 * ((u1 0 + u1 1 / lam1) - u1S 0) := by
      have hd : u1S 1 / lam1 = (u1 0 + u1 1 / lam1) - u1S 0 := by linarith
      rw [div_eq_iff h1] at hd; linarith
    have hq2 : u2S 1 = lam2 * ((u2 0 + u2 1 / lam2) - u1S 0) := by
      have hd : u2S 1 / lam2 = (u2 0 + u2 1 / lam2) - u1S 0 := by linarith
      rw [div_eq_iff h2] at hd; linarith
    have hq3 : u3S 1 = lam3 * (u1S 0 - (u3 0 - u3 1 / lam3)) := by
      have hd : u3S 1 / lam3 = u1S 0 - (u3 0 - u3 1 / lam3) := by linarith
      rw [div_eq_iff h3] at hd; linarith
    have hhS : u1S 0 = (lam1 * (u1 0 + u1 1 / lam1) + lam2 * (u2 0 + u2 1 / lam2) +
        lam3 * (u3 0 - u3 1 / lam3)) / (lam1 + lam2 + lam3) := by
      rw [eq_div_iff hSum]; rw [hq1, hq2, hq3] at hmass; linarith
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i; revert i; rw [Fin.forall_fin_two])
    · exact ⟨hhS, hq1.trans (by rw [hhS]; rfl)⟩
    · exact ⟨hh12.symm.trans hhS, hq2.trans (by rw [hhS]; rfl)⟩
    · exact ⟨hh13.symm.trans hhS, hq3.trans (by rw [hhS]; rfl)⟩

/-- Strict positivity of the `(2, 1)` junction height/area `h^*`. -/
theorem twoInOneOutSolve_height_pos {lam1 lam2 lam3 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) {u1 u2 u3 : Fin 2 → ℝ}
    (ha1 : 0 ≤ u1 0 + u1 1 / lam1) (ha2 : 0 ≤ u2 0 + u2 1 / lam2)
    (hb3 : 0 ≤ u3 0 - u3 1 / lam3)
    (hpos : 0 < (u1 0 + u1 1 / lam1) + (u2 0 + u2 1 / lam2) + (u3 0 - u3 1 / lam3)) :
    0 < (twoInOneOutSolve lam1 lam2 lam3 u1 u2 u3).1 0 :=
  weighted_avg_three_pos h1 h2 h3 ha1 ha2 hb3 hpos

end SpecializedJunctions

/-! ### 3. Shallow Water and Arterial Bifurcation Benchmarks -/

section RegimeBenchmarks

/-- Fluvial-to-torrential shallow water bottleneck benchmark (`g = 9.81, u_ℓ = (0.25, 0.025),
u_r = (2.5, 0.25)`): both initial states are subcritical with `Fr_ℓ < 0.1` and `Fr_r < 0.025`,
and the flat-bottom Riemann wave curves admit a unique positive intersection depth `0 < h^*`. -/
theorem sw_bottleneck_ft_initial_subcritical :
    let g : ℝ := 981 / 100
    let uL : Fin 2 → ℝ := ![1 / 4, 25 / 1000]
    let uR : Fin 2 → ℝ := ![5 / 2, 25 / 100]
    IsSubcriticalSW g (uL 0) (swVel uL) ∧
      IsSubcriticalSW g (uR 0) (swVel uR) ∧
      froudeNumber g (uL 0) (swVel uL) < 1 / 10 ∧
      froudeNumber g (uR 0) (swVel uR) < 1 / 40 ∧
      (∃! h : ℝ, 0 < h ∧ swPhiL g (uL 0) (swVel uL) h = swPhiR g (uR 0) (swVel uR) h) := by
  intro g uL uR
  have hhL : 0 < uL 0 := by simp [uL]
  have hhR : 0 < uR 0 := by simp [uR]
  have hvL : swVel uL = 1 / 10 := by
    rw [swVel_def]; simp only [uL, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hvR : swVel uR = 1 / 10 := by
    rw [swVel_def]; simp only [uR, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hFrL : froudeNumber g (uL 0) (swVel uL) < 1 / 10 := by
    rw [froudeNumber_def, hvL]
    simp only [g, uL, Matrix.cons_val_zero]
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num),
      show |(1 / 10 : ℝ)| * 10 = 1 by norm_num, one_mul,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hFrR : froudeNumber g (uR 0) (swVel uR) < 1 / 40 := by
    rw [froudeNumber_def, hvR]
    simp only [g, uR, Matrix.cons_val_zero]
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num),
      show |(1 / 10 : ℝ)| * 40 = 4 by norm_num, one_mul,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨(froudeNumber_lt_one_iff (mul_pos (by norm_num) hhL) _).mp (by linarith),
    (froudeNumber_lt_one_iff (mul_pos (by norm_num) hhR) _).mp (by linarith), hFrL, hFrR, ?_⟩
  rw [existsUnique_swRiemann_pos_iff (by norm_num) hhL hhR, hvL, hvR]
  have hsL : 0 < Real.sqrt (g * uL 0) := Real.sqrt_pos.mpr (mul_pos (by norm_num) hhL)
  have hsR : 0 < Real.sqrt (g * uR 0) := Real.sqrt_pos.mpr (mul_pos (by norm_num) hhR)
  linarith

/-- Supercritical-left / subcritical-right shallow water bottleneck benchmark
(`g = 9.81, u_ℓ = (0.2, 3), u_r = (1.8, 4)`): torrential left state, fluvial right state, and
strictly positive relaxation interface depth `0 < h^*`. -/
theorem sw_bottleneck_supercritical_left_wellPosed :
    let g : ℝ := 981 / 100
    let uL : Fin 2 → ℝ := ![1 / 5, 3]
    let uR : Fin 2 → ℝ := ![9 / 5, 4]
    IsSupercriticalRightSW g (uL 0) (swVel uL) ∧
      IsSubcriticalSW g (uR 0) (swVel uR) ∧
      0 < junctionSolveSW 20 20 uL uR 0 := by
  refine ⟨?_, ?_, by rw [junctionSolveSW_zero]; norm_num⟩
  · rw [isSupercriticalRightSW_iff, swVel_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (3 : ℝ) / (1 / 5) = 15 by norm_num, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [isSubcriticalSW_iff, swVel_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show |(4 : ℝ) / (9 / 5)| = 20 / 9 by norm_num,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20 / 9)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma froude_gt_one_of_sq {g h q : ℝ} (hg : 0 < g) (hh : 0 < h) (hq : 0 ≤ q)
    (hsq : g * h ^ 3 < q ^ 2) :
    1 < froudeNumber g (![h, q] 0) (swVel ![h, q]) := by
  rw [froudeNumber_def, swVel_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [one_lt_div (Real.sqrt_pos.mpr (mul_pos hg hh)), abs_of_nonneg (div_nonneg hq hh.le),
    ← Real.sqrt_sq (div_nonneg hq hh.le)]
  refine Real.sqrt_lt_sqrt (mul_nonneg hg.le hh.le) ?_
  rw [div_pow, lt_div_iff₀ (pow_pos hh 2)]
  linarith

/-- All-supercritical `(1, 2)` shallow water junction benchmark: all three canals satisfy
`1 < Fr_k`, and for every `lam ≥ 5` the `(1, 2)` relaxation system has a unique solution with
strictly positive interface depth. -/
theorem sw_oneInTwoOut_all_supercritical_wellPosed :
    let g : ℝ := 981 / 100
    let u1 : Fin 2 → ℝ := ![1 / 4, 5591 / 10000]
    let u2 : Fin 2 → ℝ := ![3 / 20, 2795 / 10000]
    let u3 : Fin 2 → ℝ := ![1 / 10, 1009 / 10000]
    1 < froudeNumber g (u1 0) (swVel u1) ∧
      1 < froudeNumber g (u2 0) (swVel u2) ∧
      1 < froudeNumber g (u3 0) (swVel u3) ∧
      ∀ lam : ℝ, 5 ≤ lam →
        (∃! t : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ),
          IsOneInTwoOutJunction lam lam lam u1 u2 u3 t.1 t.2.1 t.2.2) ∧
          0 < (oneInTwoOutSolve lam lam lam u1 u2 u3).1 0 := by
  refine ⟨froude_gt_one_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    froude_gt_one_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    froude_gt_one_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun lam hlam ↦ ⟨existsUnique_oneInTwoOutJunction (by linarith) (by linarith)
      (by linarith) (by linarith) _ _ _, ?_⟩⟩
  have hpos_lam : 0 < lam := by linarith
  have hd1 : 0 ≤ (5591 / 10000 : ℝ) / lam := div_nonneg (by norm_num) hpos_lam.le
  have hd2 : (2795 / 10000 : ℝ) / lam ≤ (2795 / 10000 : ℝ) / 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam
  have hd3 : (1009 / 10000 : ℝ) / lam ≤ (1009 / 10000 : ℝ) / 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam
  refine oneInTwoOutSolve_height_pos hpos_lam hpos_lam hpos_lam ?_ ?_ ?_ ?_ <;>
    (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)

/-- Symmetric arterial `(1, 2)` bifurcation balance: equal daughter data `u₂ = u₃` and speeds
`λ₂ = λ₃` produce identical outgoing junction states `u₂^* = u₃^*`. -/
theorem bf_oneInTwoOut_symmetric_balance (lam1 lam : ℝ) (u1 u : Fin 2 → ℝ) :
    (oneInTwoOutSolve lam1 lam lam u1 u u).2.1 =
      (oneInTwoOutSolve lam1 lam lam u1 u u).2.2 := by rfl

/-- Symmetric aortic bifurcation benchmark: outgoing daughter states coincide with `0 < a^*`. -/
theorem bf_oneInTwoOut_test1_balance {lam1 lam : ℝ} (h1 : 0 < lam1) (hlam : 1 ≤ lam) :
    let u1 : Fin 2 → ℝ := ![18055 / 10000, 3611 / 10000]
    let u2 : Fin 2 → ℝ := ![94744 / 100000, 18949 / 100000]
    let u3 : Fin 2 → ℝ := ![94744 / 100000, 18949 / 100000]
    let sol := oneInTwoOutSolve lam1 lam lam u1 u2 u3
    sol.2.1 = sol.2.2 ∧ 0 < sol.1 0 := by
  refine ⟨rfl, ?_⟩
  have hpos_lam : 0 < lam := by linarith
  have hd1 : 0 ≤ (3611 / 10000 : ℝ) / lam1 := div_nonneg (by norm_num) h1.le
  have hd2 : (18949 / 100000 : ℝ) / lam ≤ (18949 / 100000 : ℝ) / 1 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam
  refine oneInTwoOutSolve_height_pos h1 hpos_lam hpos_lam ?_ ?_ ?_ ?_ <;>
    (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)

/-- Asymmetric arterial `(1, 2)` bifurcation benchmark: for every `lam ≠ 0` with `lam ≠ 1 / 5`
(in particular every subcharacteristic `lam > swVel u₁ = 1 / 5`), `u₂^* 1 ≠ u₃^* 1`. -/
theorem bf_oneInTwoOut_test2_imbalance (lam1 : ℝ) {lam : ℝ} (hlam0 : lam ≠ 0)
    (hlam : lam ≠ 1 / 5) :
    let u1 : Fin 2 → ℝ := ![18055 / 10000, 3611 / 10000]
    let u2 : Fin 2 → ℝ := ![113097 / 100000, 22619 / 100000]
    let u3 : Fin 2 → ℝ := ![63617 / 100000, 12723 / 100000]
    let sol := oneInTwoOutSolve lam1 lam lam u1 u2 u3
    sol.2.1 1 ≠ sol.2.2 1 := by
  intro u1 u2 u3 sol hEq
  have hdiff :
      lam * sol.1 0 - lam * (113097 / 100000 - (22619 / 100000) / lam) =
        lam * sol.1 0 - lam * (63617 / 100000 - (12723 / 100000) / lam) := by
    simpa only [sol, oneInTwoOutSolve_def, u2, u3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_sub] using hEq
  have hm2 : lam * ((22619 / 100000 : ℝ) / lam) = 22619 / 100000 := mul_div_cancel₀ _ hlam0
  have hm3 : lam * ((12723 / 100000 : ℝ) / lam) = 12723 / 100000 := mul_div_cancel₀ _ hlam0
  exact hlam (by linarith)

end RegimeBenchmarks

end Papers.arxiv_2512_02989
