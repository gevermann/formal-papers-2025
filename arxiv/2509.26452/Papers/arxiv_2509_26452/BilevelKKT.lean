module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evren M. Turan, Stefano Moret, André Bardow, "ORACLE: A rigorous metric and method to explore all
near-optimal designs for energy systems", arXiv:2509.26452 (2025-11-19),
https://arxiv.org/abs/2509.26452. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_26452.FormulationDefs

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2509_26452.NearOptimalSpace

/-!
# Bilevel $\ell_\infty$ Reformulation and Single-Level KKT Equivalence

Formalization of the first half of Appendix B.2 of ORACLE:
1. Repaired $\ell_\infty$ bilevel distance reformulation equating the lower-level minimum to
   `Metric.infDist zO (innerApprox pts)` and the upper-level minimum of `-t` to `-maxMinDist`,
   together with counterexamples for the omitted minus sign in `lowerLevelFeasibleWrong`.
2. Exact single-level KKT reformulation of standard-form bilevel linear programs
   (`StandardBilevelLP.isLowerOptimal_iff_exists_isLowerKKT` and
   `StandardBilevelLP.isBilevelOptimal_iff_exists_isSingleLevelKKTOptimal`) via unconditional
   linear programming strong duality.

## Main declarations

- **Part 1 (Bilevel $\ell_\infty$ reformulation and Erratum 1)**:
  `Papers.«arxiv-2509.26452».innerApprox_nonempty`,
  `Papers.«arxiv-2509.26452».lowerLevelFeasible_iff_abs`,
  `Papers.«arxiv-2509.26452».lowerLevelFeasible_iff_norm`,
  `Papers.«arxiv-2509.26452».lowerLevelFeasible_iff_norm_of_nonneg`,
  `Papers.«arxiv-2509.26452».lowerLevelFeasible_isMin_iff_infDist`,
  `Papers.«arxiv-2509.26452».exists_lowerLevelOptimal_infDist`,
  `Papers.«arxiv-2509.26452».sInf_bilevel_neg_t_eq_neg_maxMinDist`,
  `Papers.«arxiv-2509.26452».exists_bilevel_opt_eq_neg_maxMinDist`,
  `Papers.«arxiv-2509.26452».lowerLevelFeasibleWrong_coord_eq`,
  `Papers.«arxiv-2509.26452».erratum_bilevel_pinfty_missing_minus`,
  `Papers.«arxiv-2509.26452».erratum_bilevel_pinfty_missing_minus_one_dim`.
- **Part 2 (Standard bilevel LP KKT equivalence)**:
  `Papers.«arxiv-2509.26452».StandardBilevelLP.IsLowerKKT.isLowerOptimal`,
  `Papers.«arxiv-2509.26452».StandardBilevelLP.isLowerOptimal_iff_exists_isLowerKKT`,
  `Papers.«arxiv-2509.26452».StandardBilevelLP.isBilevelOptimal_iff_exists_isSingleLevelKKTOptimal`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26452`, 2025-11-19),
Appendix B.2 (`\label{subsec: max-min reformulations}`, lines 502–535):
- `\eqref{eq: bi-level-pinfty}`: Part 1 (`lowerLevelFeasible_iff_norm`,
  `lowerLevelFeasible_isMin_iff_infDist`, `sInf_bilevel_neg_t_eq_neg_maxMinDist`,
  `erratum_bilevel_pinfty_missing_minus`).
- `\eqref{eqn: standard-bilevel}`, `\eqref{eq: single-reform-kkt-stat}`–
  `\eqref{eq: comp-con-need-reform}`: Part 2 (`isLowerOptimal_iff_exists_isLowerKKT`,
  `isBilevelOptimal_iff_exists_isSingleLevelKKTOptimal`).

## Formalization notes

Documents the sign discrepancy in Appendix B.2 (`\eqref{eq: bi-level-pinfty}`): the source writes
$t \le z_{\mathcal{O}} - z_{\mathcal{I}} \le t$ instead of
$-t \le z_{\mathcal{O}} - z_{\mathcal{I}} \le t$, forcing
$z_{\mathcal{O}, j} - z_{\mathcal{I}, j} = t$ coordinatewise
(`lowerLevelFeasibleWrong_coord_eq`), rendering
`erratum_bilevel_pinfty_missing_minus` infeasible on $[0, 2] \times [0, 2]$ and forcing
negative $t = -1$ in 1D (`erratum_bilevel_pinfty_missing_minus_one_dim`). See
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2509_26452

/-! ### Part 1: Repaired Bilevel $\ell_\infty$ Norm Reformulation and Erratum 1 -/

section BilevelNormReformulation

/-- When `m ≠ 0`, `innerApprox pts` is nonempty (containing `pts 0`). -/
theorem innerApprox_nonempty {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ} [NeZero m]
    (pts : Fin m → E) :
    (innerApprox pts).Nonempty :=
  ⟨pts 0, pts_mem_innerApprox pts 0⟩

/-- Unconditional coordinatewise absolute-value equivalence for `lowerLevelFeasible`. -/
theorem lowerLevelFeasible_iff_abs {m n_z : ℕ} {pts : Fin m → (Fin n_z → ℝ)}
    {zO : Fin n_z → ℝ} {t : ℝ} {zI : Fin n_z → ℝ} {lam : Fin m → ℝ} :
    lowerLevelFeasible pts zO t zI lam ↔
      (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = zI ∧
        ∀ j, |zO j - zI j| ≤ t := by
  simp only [lowerLevelFeasible_iff, abs_le]

/-- Norm equivalence for `lowerLevelFeasible` in positive dimension `[NeZero n_z]`: the `2 * n_z`
signed bounds `-t ≤ zO j - zI j ≤ t` hold if and only if `‖zO - zI‖ ≤ t` in the sup norm on
`Fin n_z → ℝ`. -/
theorem lowerLevelFeasible_iff_norm {m n_z : ℕ} [NeZero n_z] {pts : Fin m → (Fin n_z → ℝ)}
    {zO : Fin n_z → ℝ} {t : ℝ} {zI : Fin n_z → ℝ} {lam : Fin m → ℝ} :
    lowerLevelFeasible pts zO t zI lam ↔
      (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = zI ∧ ‖zO - zI‖ ≤ t := by
  have : Nonempty (Fin n_z) := Fin.pos_iff_nonempty.mp (NeZero.pos n_z)
  rw [lowerLevelFeasible_iff_abs, pi_norm_le_iff_of_nonempty]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

/-- Norm equivalence for `lowerLevelFeasible` without `[NeZero n_z]` under `0 ≤ t`. -/
theorem lowerLevelFeasible_iff_norm_of_nonneg {m n_z : ℕ} {pts : Fin m → (Fin n_z → ℝ)}
    {zO : Fin n_z → ℝ} {t : ℝ} (ht : 0 ≤ t) {zI : Fin n_z → ℝ} {lam : Fin m → ℝ} :
    lowerLevelFeasible pts zO t zI lam ↔
      (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • pts i = zI ∧ ‖zO - zI‖ ≤ t := by
  rw [lowerLevelFeasible_iff_abs, pi_norm_le_iff_of_nonneg ht]
  simp only [Pi.sub_apply, Real.norm_eq_abs]

/-- In positive dimension `[NeZero n_z]`, `(t, zI)` minimizes `t` over lower-level feasible
triples `(t', zI', lam')` if and only if `zI ∈ innerApprox pts`, `t = ‖zO - zI‖`, and
`t = Metric.infDist zO (innerApprox pts)`. -/
theorem lowerLevelFeasible_isMin_iff_infDist {m n_z : ℕ} [NeZero n_z]
    {pts : Fin m → (Fin n_z → ℝ)} {zO : Fin n_z → ℝ} {t : ℝ} {zI : Fin n_z → ℝ} :
    ((∃ lam, lowerLevelFeasible pts zO t zI lam) ∧
      ∀ t' zI', (∃ lam', lowerLevelFeasible pts zO t' zI' lam') → t ≤ t') ↔
      zI ∈ innerApprox pts ∧ t = ‖zO - zI‖ ∧ t = Metric.infDist zO (innerApprox pts) := by
  constructor
  · rintro ⟨⟨lam, hfeas⟩, hmin⟩
    rw [lowerLevelFeasible_iff_norm] at hfeas
    rcases hfeas with ⟨h0, hsum, hcomb, hnorm⟩
    have hzI : zI ∈ innerApprox pts := by
      rw [mem_innerApprox_iff]
      exact ⟨lam, h0, hsum, hcomb⟩
    have hle_norm : t ≤ ‖zO - zI‖ := by
      apply hmin ‖zO - zI‖ zI
      refine ⟨lam, ?_⟩
      rw [lowerLevelFeasible_iff_norm]
      exact ⟨h0, hsum, hcomb, le_rfl⟩
    have ht_eq : t = ‖zO - zI‖ := le_antisymm hle_norm hnorm
    have ht_inf : t = Metric.infDist zO (innerApprox pts) := by
      refine le_antisymm ?_ ?_
      · rw [Metric.le_infDist ⟨zI, hzI⟩]
        intro zI' hzI'
        rw [mem_innerApprox_iff] at hzI'
        obtain ⟨lam', h0', hsum', hcomb'⟩ := hzI'
        rw [dist_eq_norm]
        apply hmin ‖zO - zI'‖ zI'
        refine ⟨lam', ?_⟩
        rw [lowerLevelFeasible_iff_norm]
        exact ⟨h0', hsum', hcomb', le_rfl⟩
      · rw [ht_eq, ← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hzI
    exact ⟨hzI, ht_eq, ht_inf⟩
  · rintro ⟨hzI, ht_eq, ht_inf⟩
    rw [mem_innerApprox_iff] at hzI
    obtain ⟨lam, h0, hsum, hcomb⟩ := hzI
    refine ⟨⟨lam, ?_⟩, ?_⟩
    · rw [lowerLevelFeasible_iff_norm]
      exact ⟨h0, hsum, hcomb, ht_eq.ge⟩
    · rintro t' zI' ⟨lam', hfeas'⟩
      rw [lowerLevelFeasible_iff_norm] at hfeas'
      rcases hfeas' with ⟨h0', hsum', hcomb', hnorm'⟩
      have hzI' : zI' ∈ innerApprox pts := by
        rw [mem_innerApprox_iff]
        exact ⟨lam', h0', hsum', hcomb'⟩
      calc
        t = Metric.infDist zO (innerApprox pts) := ht_inf
        _ ≤ dist zO zI' := Metric.infDist_le_dist_of_mem hzI'
        _ = ‖zO - zI'‖ := dist_eq_norm zO zI'
        _ ≤ t' := hnorm'

/-- When `[NeZero m]` and `[NeZero n_z]`, the lower-level $\ell_\infty$ problem attains its
minimum at `t = Metric.infDist zO (innerApprox pts)`. -/
theorem exists_lowerLevelOptimal_infDist {m n_z : ℕ} [NeZero m] [NeZero n_z]
    (pts : Fin m → (Fin n_z → ℝ)) (zO : Fin n_z → ℝ) :
    ∃ t zI lam,
      lowerLevelFeasible pts zO t zI lam ∧
      (∀ t' zI' lam', lowerLevelFeasible pts zO t' zI' lam' → t ≤ t') ∧
      t = Metric.infDist zO (innerApprox pts) := by
  obtain ⟨zI, hzI, hdist⟩ :=
    (isCompact_innerApprox pts).exists_infDist_eq_dist (innerApprox_nonempty pts) zO
  have hnorm : Metric.infDist zO (innerApprox pts) = ‖zO - zI‖ := by
    rwa [dist_eq_norm] at hdist
  have hmin := (lowerLevelFeasible_isMin_iff_infDist (pts := pts) (zO := zO)
    (t := Metric.infDist zO (innerApprox pts)) (zI := zI)).mpr ⟨hzI, hnorm, rfl⟩
  obtain ⟨lam, hfeas⟩ := hmin.1
  exact ⟨Metric.infDist zO (innerApprox pts), zI, lam, hfeas,
    fun t' zI' lam' hfeas' ↦ hmin.2 t' zI' ⟨lam', hfeas'⟩, rfl⟩

/-- The infimum of `-t` over `zO ∈ O` and lower-level optimal `(t, zI)` equals
`-maxMinDist (innerApprox pts) O`. -/
theorem sInf_bilevel_neg_t_eq_neg_maxMinDist {m n_z : ℕ} [NeZero m] [NeZero n_z]
    (pts : Fin m → (Fin n_z → ℝ)) (O : Set (Fin n_z → ℝ)) :
    sInf {v : ℝ | ∃ zO ∈ O, ∃ t zI,
      (∃ lam, lowerLevelFeasible pts zO t zI lam) ∧
      (∀ t' zI' lam', lowerLevelFeasible pts zO t' zI' lam' → t ≤ t') ∧
      v = -t} = -maxMinDist (innerApprox pts) O := by
  have hset :
      {v : ℝ | ∃ zO ∈ O, ∃ t zI,
        (∃ lam, lowerLevelFeasible pts zO t zI lam) ∧
        (∀ t' zI' lam', lowerLevelFeasible pts zO t' zI' lam' → t ≤ t') ∧
        v = -t} =
      -((fun zO ↦ Metric.infDist zO (innerApprox pts)) '' O) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_neg, Set.mem_image]
    constructor
    · rintro ⟨zO, hzO, t, zI, hfeas, hmin, rfl⟩
      have hchar := (lowerLevelFeasible_isMin_iff_infDist (pts := pts) (zO := zO)
        (t := t) (zI := zI)).mp ⟨hfeas, fun t' zI' ⟨lam', h'⟩ ↦ hmin t' zI' lam' h'⟩
      refine ⟨zO, hzO, ?_⟩
      rw [← hchar.2.2, neg_neg]
    · rintro ⟨zO, hzO, hEq⟩
      obtain ⟨t, zI, lam, hfeas, hmin, ht_inf⟩ := exists_lowerLevelOptimal_infDist pts zO
      refine ⟨zO, hzO, t, zI, ⟨lam, hfeas⟩, hmin, ?_⟩
      rw [ht_inf, hEq, neg_neg]
  rw [hset, Real.sInf_neg, maxMinDist_def]

/-- When `O` is compact and nonempty (and `[NeZero m]`, `[NeZero n_z]`), the repaired bilevel
$\ell_\infty$ problem attains its optimal value `-maxMinDist (innerApprox pts) O`. -/
theorem exists_bilevel_opt_eq_neg_maxMinDist {m n_z : ℕ} [NeZero m] [NeZero n_z]
    (pts : Fin m → (Fin n_z → ℝ)) {O : Set (Fin n_z → ℝ)}
    (hO_compact : IsCompact O) (hO_ne : O.Nonempty) :
    ∃ zO ∈ O, ∃ t zI lam,
      lowerLevelFeasible pts zO t zI lam ∧
      (∀ t' zI' lam', lowerLevelFeasible pts zO t' zI' lam' → t ≤ t') ∧
      (∀ zO' ∈ O, ∀ t' zI' lam',
        lowerLevelFeasible pts zO' t' zI' lam' →
        (∀ t'' zI'' lam'', lowerLevelFeasible pts zO' t'' zI'' lam'' → t' ≤ t'') →
        -t ≤ -t') ∧
      -t = -maxMinDist (innerApprox pts) O := by
  obtain ⟨zO, hzO, hmax⟩ :=
    hO_compact.exists_isMaxOn hO_ne (Metric.continuous_infDist_pt (innerApprox pts)).continuousOn
  have hsup : Metric.infDist zO (innerApprox pts) = maxMinDist (innerApprox pts) O := by
    rw [maxMinDist_def]
    have hgr : IsGreatest ((fun z ↦ Metric.infDist z (innerApprox pts)) '' O)
        (Metric.infDist zO (innerApprox pts)) :=
      ⟨⟨zO, hzO, rfl⟩, fun _ ⟨z, hz, hz_eq⟩ ↦ hz_eq ▸ hmax hz⟩
    exact hgr.csSup_eq.symm
  obtain ⟨t, zI, lam, hfeas, hmin, ht_inf⟩ := exists_lowerLevelOptimal_infDist pts zO
  refine ⟨zO, hzO, t, zI, lam, hfeas, hmin, ?_, by rw [ht_inf, hsup]⟩
  intro zO' hzO' t' zI' lam' hfeas' hmin'
  have hchar' := (lowerLevelFeasible_isMin_iff_infDist (pts := pts) (zO := zO')
    (t := t') (zI := zI')).mp ⟨⟨lam', hfeas'⟩, fun t'' zI'' ⟨lam'', h''⟩ ↦ hmin' t'' zI'' lam'' h''⟩
  have hle : t' ≤ t := by
    rw [hchar'.2.2, ht_inf]
    exact hmax hzO'
  exact neg_le_neg hle

/-- **Erratum 1 (general characterization)**: the literal Appendix B.2 inequality
`t ≤ zO - zI ≤ t` (`lowerLevelFeasibleWrong`) forces `zO j - zI j = t` at every coordinate `j`. -/
theorem lowerLevelFeasibleWrong_coord_eq {m n_z : ℕ} {pts : Fin m → (Fin n_z → ℝ)}
    {zO : Fin n_z → ℝ} {t : ℝ} {zI : Fin n_z → ℝ} {lam : Fin m → ℝ}
    (h : lowerLevelFeasibleWrong pts zO t zI lam) (j : Fin n_z) :
    zO j - zI j = t := by
  rw [lowerLevelFeasibleWrong_iff] at h
  exact le_antisymm (h.2.2.2 j).2 (h.2.2.2 j).1

/-- **Erratum 1 counterexample (`n_z = 2`)**: on the compact convex full-dimensional box
`O = [0, 2] × [0, 2]` with interior point `pts 0 = ![1, 1]` and trial point `zO = ![2, 0] ∈ O`,
`Metric.infDist zO (innerApprox pts) = 1 = maxMinDist (innerApprox pts) O`, yet
`lowerLevelFeasibleWrong` is **infeasible** because `zO 0 - zI 0 = 1 ≠ -1 = zO 1 - zI 1`. -/
theorem erratum_bilevel_pinfty_missing_minus :
    let O : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2)
    let pts : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![1, 1]
    let zO : Fin 2 → ℝ := ![2, 0]
    IsCompact O ∧ Convex ℝ O ∧ pts 0 ∈ interior O ∧ zO ∈ O ∧
      Metric.infDist zO (innerApprox pts) = 1 ∧
      maxMinDist (innerApprox pts) O = 1 ∧
      ¬ ∃ t zI lam, lowerLevelFeasibleWrong pts zO t zI lam := by
  intro O pts zO
  have hcomp : IsCompact O := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hconv : Convex ℝ O := convex_pi fun _ _ ↦ convex_Icc 0 2
  have hint : pts 0 ∈ interior O := by
    rw [interior_pi_set Set.finite_univ]
    intro j _
    rw [interior_Icc]
    fin_cases j <;> simp [pts]
  have hzO : zO ∈ O := by
    intro j _
    fin_cases j <;> simp [zO]
  have hinner : innerApprox pts = ({![1, 1]} : Set (Fin 2 → ℝ)) := by
    ext z
    rw [mem_innerApprox_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨lam, _, hsum, rfl⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
        at hsum ⊢
      rw [hsum, one_smul]
    · rintro rfl
      refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, ?_⟩ <;> simp [pts]
  have hinf_eq : ∀ z : Fin 2 → ℝ, Metric.infDist z (innerApprox pts) = ‖z - ![1, 1]‖ := by
    intro z
    rw [hinner, Metric.infDist_singleton, dist_eq_norm]
  have hdist_zO : Metric.infDist zO (innerApprox pts) = 1 := by
    rw [hinf_eq]
    have hnorm : ‖zO - ![1, 1]‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      fin_cases j <;> norm_num [zO]
    have hge : 1 ≤ ‖zO - ![1, 1]‖ := by
      have h0 := norm_le_pi_norm (zO - ![1, 1]) 0
      simp only [Pi.sub_apply, Fin.isValue, zO, Matrix.cons_val_zero, Real.norm_eq_abs] at h0
      linarith [show |(2 : ℝ) - 1| = 1 by norm_num]
    exact le_antisymm hnorm hge
  have hmax_min : maxMinDist (innerApprox pts) O = 1 := by
    rw [maxMinDist_def]
    refine IsGreatest.csSup_eq ⟨⟨zO, hzO, hdist_zO⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [hinf_eq, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h0 := hz 0 (Set.mem_univ 0)
    have h1 := hz 1 (Set.mem_univ 1)
    rw [Set.mem_Icc] at h0 h1
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    fin_cases j <;> simp <;> constructor <;> linarith
  refine ⟨hcomp, hconv, hint, hzO, hdist_zO, hmax_min, ?_⟩
  rintro ⟨t, zI, lam, hwrong⟩
  have hzI : zI ∈ innerApprox pts := by
    rw [lowerLevelFeasibleWrong_iff] at hwrong
    rw [mem_innerApprox_iff]
    exact ⟨lam, hwrong.1, hwrong.2.1, hwrong.2.2.1⟩
  rw [hinner, Set.mem_singleton_iff] at hzI
  have h0 := lowerLevelFeasibleWrong_coord_eq hwrong 0
  have h1 := lowerLevelFeasibleWrong_coord_eq hwrong 1
  rw [hzI] at h0 h1
  simp only [zO, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  linarith

/-- **Erratum 1 counterexample (`n_z = 1`)**: on `O = [0, 2]` with interior point `pts 0 = ![1]`
and `zO = ![0] ∈ O`, `lowerLevelFeasibleWrong` forces `t = -1 < 0` instead of `‖zO - zI‖ = 1`. -/
theorem erratum_bilevel_pinfty_missing_minus_one_dim :
    let O : Set (Fin 1 → ℝ) := Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 2)
    let pts : Fin 1 → (Fin 1 → ℝ) := fun _ ↦ ![1]
    let zO : Fin 1 → ℝ := ![0]
    IsCompact O ∧ Convex ℝ O ∧ pts 0 ∈ interior O ∧ zO ∈ O ∧
      Metric.infDist zO (innerApprox pts) = 1 ∧
      (∃ t zI lam, lowerLevelFeasibleWrong pts zO t zI lam) ∧
      ∀ t zI lam, lowerLevelFeasibleWrong pts zO t zI lam →
        t = -1 ∧ t < 0 ∧ ‖zO - zI‖ = 1 := by
  intro O pts zO
  have hcomp : IsCompact O := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hconv : Convex ℝ O := convex_pi fun _ _ ↦ convex_Icc 0 2
  have hint : pts 0 ∈ interior O := by
    rw [interior_pi_set Set.finite_univ]
    intro j _
    rw [interior_Icc]
    fin_cases j
    simp only [pts, Set.mem_Ioo]
    norm_num
  have hzO : zO ∈ O := by
    intro j _
    fin_cases j
    simp only [zO, Set.mem_Icc]
    norm_num
  have hinner : innerApprox pts = ({![1]} : Set (Fin 1 → ℝ)) := by
    ext z
    rw [mem_innerApprox_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨lam, _, hsum, rfl⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
        at hsum ⊢
      rw [hsum, one_smul]
    · rintro rfl
      refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, ?_⟩ <;> simp [pts]
  have hdist_zO : Metric.infDist zO (innerApprox pts) = 1 := by
    rw [hinner, Metric.infDist_singleton, dist_eq_norm]
    have hle : ‖zO - ![1]‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      fin_cases j
      simp [zO]
    have hge : 1 ≤ ‖zO - ![1]‖ := by
      have h0 := norm_le_pi_norm (zO - ![1]) 0
      simp only [Pi.sub_apply, Fin.isValue, zO, Matrix.cons_val_zero, Real.norm_eq_abs] at h0
      linarith [show |(0 : ℝ) - 1| = 1 by norm_num]
    exact le_antisymm hle hge
  refine ⟨hcomp, hconv, hint, hzO, hdist_zO, ?_, ?_⟩
  · refine ⟨-1, ![1], fun _ ↦ 1, ?_⟩
    rw [lowerLevelFeasibleWrong_iff]
    refine ⟨fun _ ↦ zero_le_one, by simp, by simp [pts], fun j ↦ ?_⟩
    fin_cases j
    simp [zO]
  · intro t zI lam hwrong
    have hzI : zI ∈ innerApprox pts := by
      rw [lowerLevelFeasibleWrong_iff] at hwrong
      rw [mem_innerApprox_iff]
      exact ⟨lam, hwrong.1, hwrong.2.1, hwrong.2.2.1⟩
    rw [hinner, Set.mem_singleton_iff] at hzI
    have h0 := lowerLevelFeasibleWrong_coord_eq hwrong 0
    rw [hzI] at h0
    simp only [zO, Matrix.cons_val_zero] at h0
    have ht : t = -1 := by linarith
    have hnorm : ‖zO - zI‖ = 1 := by
      rw [← hdist_zO, hinner, Metric.infDist_singleton, dist_eq_norm, hzI]
    exact ⟨ht, by linarith, hnorm⟩

end BilevelNormReformulation

/-! ### Part 2: Exact Single-Level KKT Reformulation of Standard Bilevel LPs -/

namespace StandardBilevelLP

section KKTReformulation

private def lowerBlockMatrix {n_xU n_yL n_IU n_IL n_EL : ℕ}
    (B : StandardBilevelLP n_xU n_yL n_IU n_IL n_EL) :
    Matrix (Fin n_IL ⊕ (Fin n_EL ⊕ Fin n_EL)) (Fin n_yL) ℝ :=
  Matrix.fromRows (-B.lowerIneqMatY) (Matrix.fromRows (-B.lowerEqMat) B.lowerEqMat)

private def lowerBlockRhs {n_xU n_yL n_IU n_IL n_EL : ℕ}
    (B : StandardBilevelLP n_xU n_yL n_IU n_IL n_EL) (xU : Fin n_xU → ℝ) :
    Fin n_IL ⊕ (Fin n_EL ⊕ Fin n_EL) → ℝ :=
  Sum.elim (B.lowerIneqMatX *ᵥ xU - B.lowerIneqRhs) (Sum.elim (-B.lowerEqRhs) B.lowerEqRhs)

private lemma isUnrestrictedIneqPrimalFeasible_lowerBlock_iff
    {n_xU n_yL n_IU n_IL n_EL : ℕ} (B : StandardBilevelLP n_xU n_yL n_IU n_IL n_EL)
    (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (lowerBlockMatrix B) (lowerBlockRhs B xU)
        yL ↔
      B.IsLowerFeasible xU yL := by
  rw [lowerBlockMatrix, lowerBlockRhs,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff,
    isLowerFeasible_iff]
  simp only [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, Matrix.neg_mulVec,
    Pi.neg_apply, Pi.sub_apply, neg_le_neg_iff]
  constructor
  · rintro ⟨hineq, hle, hge⟩
    refine ⟨fun i ↦ ?_, funext fun j ↦ le_antisymm (hle j) (hge j)⟩
    have hi := hineq i
    simp only [Pi.add_apply]
    linarith
  · rintro ⟨hineq, heq⟩
    refine ⟨fun i ↦ ?_, fun j ↦ (congrFun heq j).le, fun j ↦ (congrFun heq j).ge⟩
    have hi := hineq i
    simp only [Pi.add_apply] at hi
    linarith

private lemma isUnrestrictedIneqPrimalOptimal_lowerBlock_iff
    {n_xU n_yL n_IU n_IL n_EL : ℕ} (B : StandardBilevelLP n_xU n_yL n_IU n_IL n_EL)
    (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalOptimal (lowerBlockMatrix B) (lowerBlockRhs B xU)
        B.lowerCost yL ↔
      B.IsLowerOptimal xU yL := by
  simp only [LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff, isLowerOptimal_iff,
    isUnrestrictedIneqPrimalFeasible_lowerBlock_iff]

/-- **Lower-level KKT sufficiency**: any KKT point `(yL, lamL, etaL)` of the lower-level LP at `xU`
is lower-level optimal for `B`. -/
theorem IsLowerKKT.isLowerOptimal {n_xU n_yL n_IU n_IL n_EL : ℕ}
    {B : StandardBilevelLP n_xU n_yL n_IU n_IL n_EL}
    {xU : Fin n_xU → ℝ} {yL : Fin n_yL → ℝ} {lamL : Fin n_IL → ℝ} {etaL : Fin n_EL → ℝ}
    (hkkt : B.IsLowerKKT xU yL lamL etaL) :
    B.IsLowerOptimal xU yL := by
  rw [isLowerKKT_iff] at hkkt
  rcases hkkt with ⟨hfeas, hstat, hlam0, hcs⟩
  rw [isLowerOptimal_iff]
  refine ⟨hfeas, fun yL' hfeas' ↦ ?_⟩
  have hcost : B.lowerCost = -(B.lowerIneqMatYᵀ *ᵥ lamL + B.lowerEqMatᵀ *ᵥ etaL) := by
    rw [add_assoc] at hstat
    exact eq_neg_of_add_eq_zero_left hstat
  have hgap :
      B.lowerCost ⬝ᵥ yL' - B.lowerCost ⬝ᵥ yL =
        -(lamL ⬝ᵥ (B.lowerIneqMatY *ᵥ (yL' - yL))) -
          etaL ⬝ᵥ (B.lowerEqMat *ᵥ (yL' - yL)) := by
    rw [← dotProduct_sub, hcost, neg_dotProduct, add_dotProduct, neg_add,
      Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    ring
  have heq_zero : B.lowerEqMat *ᵥ (yL' - yL) = 0 := by
    rw [Matrix.mulVec_sub, ((isLowerFeasible_iff B).mp hfeas').2,
      ((isLowerFeasible_iff B).mp hfeas).2, sub_self]
  rw [heq_zero, dotProduct_zero, sub_zero] at hgap
  have hineq_nonneg : 0 ≤ -(lamL ⬝ᵥ (B.lowerIneqMatY *ᵥ (yL' - yL))) := by
    rw [← neg_dotProduct, dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hi_le :
        (B.lowerIneqMatY *ᵥ yL' + B.lowerIneqMatX *ᵥ xU - B.lowerIneqRhs) i ≤ 0 := by
      have hi' := ((isLowerFeasible_iff B).mp hfeas').1 i
      simp only [Pi.sub_apply, Pi.add_apply] at hi' ⊢
      linarith
    have hi_eq :
        (-lamL) i * (B.lowerIneqMatY *ᵥ (yL' - yL)) i =
          lamL i * (B.lowerIneqMatY *ᵥ yL + B.lowerIneqMatX *ᵥ xU - B.lowerIneqRhs) i -
            lamL i * (B.lowerIneqMatY *ᵥ yL' + B.lowerIneqMatX *ᵥ xU - B.lowerIneqRhs) i := by
      rw [Matrix.mulVec_sub]
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
      ring
    rw [hi_eq, hcs i, zero_sub, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (hlam0 i) hi_le
  linarith

/-- **Lower-level KKT optimality equivalence**: for every standard-form bilevel LP `B`, `yL` is
lower-level optimal at `xU` if and only if there exist dual multipliers `(lamL, etaL)` satisfying
`B.IsLowerKKT xU yL lamL etaL`. Since all constraints are affine, linear programming strong duality
applies unconditionally without additional constraint qualifications. -/
theorem isLowerOptimal_iff_exists_isLowerKKT {n_xU n_yL n_IU n_IL n_EL : ℕ}
    (B : StandardBilevelLP n_xU n_yL n_IU n_IL n_EL) (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) :
    B.IsLowerOptimal xU yL ↔
      ∃ (lamL : Fin n_IL → ℝ) (etaL : Fin n_EL → ℝ), B.IsLowerKKT xU yL lamL etaL := by
  refine ⟨fun hopt ↦ ?_, fun ⟨_, _, hkkt⟩ ↦ hkkt.isLowerOptimal⟩
  have hopt_blk := (isUnrestrictedIneqPrimalOptimal_lowerBlock_iff B xU yL).mpr hopt
  obtain ⟨y, hyDual, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal
      hopt_blk
  let lamL : Fin n_IL → ℝ := fun i ↦ y (.inl i)
  let etaPos : Fin n_EL → ℝ := fun j ↦ y (.inr (.inl j))
  let etaNeg : Fin n_EL → ℝ := fun j ↦ y (.inr (.inr j))
  let etaL : Fin n_EL → ℝ := etaPos - etaNeg
  have hy_decomp : y = Sum.elim lamL (Sum.elim etaPos etaNeg) := by
    ext r
    rcases r with i | j
    · rfl
    · rcases j with j | j <;> rfl
  have hstat : B.lowerCost + B.lowerIneqMatYᵀ *ᵥ lamL + B.lowerEqMatᵀ *ᵥ etaL = 0 := by
    have htr := hyDual.isUnrestrictedIneqDualFeasible.transpose_mulVec_eq
    rw [hy_decomp, lowerBlockMatrix, LinearProgramming.fromRows_transpose_mulVec,
      LinearProgramming.fromRows_transpose_mulVec] at htr
    simp only [Matrix.transpose_neg, Matrix.neg_mulVec] at htr
    have heta : -(B.lowerEqMatᵀ *ᵥ etaPos) + B.lowerEqMatᵀ *ᵥ etaNeg =
        -(B.lowerEqMatᵀ *ᵥ etaL) := by
      simp only [etaL, Matrix.mulVec_sub]
      abel
    rw [heta] at htr
    rw [← htr]
    abel
  have hcs_all :=
    (LinearProgramming.unrestrictedIneq_complementary_slackness_iff
      hopt_blk.isUnrestrictedIneqPrimalFeasible
      hyDual.isUnrestrictedIneqDualFeasible).mp hEq.symm
  refine ⟨lamL, etaL, ?_⟩
  rw [isLowerKKT_iff]
  refine ⟨hopt.1, hstat, fun i ↦ hyDual.isUnrestrictedIneqDualFeasible.nonneg (.inl i), fun i ↦ ?_⟩
  have hcs_i := hcs_all (.inl i)
  have hdiff :
      (lowerBlockMatrix B *ᵥ yL) (.inl i) - lowerBlockRhs B xU (.inl i) =
        -((B.lowerIneqMatY *ᵥ yL + B.lowerIneqMatX *ᵥ xU - B.lowerIneqRhs) i) := by
    simp only [lowerBlockMatrix, lowerBlockRhs, Matrix.fromRows_mulVec, Sum.elim_inl,
      Matrix.neg_mulVec, Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
    ring
  rw [hdiff, neg_mul, neg_eq_zero, mul_comm] at hcs_i
  exact hcs_i

/-- **Single-level KKT equivalence for standard bilevel LPs**: `(xU, yL)` is bilevel-optimal for
`B` if and only if there exist lower-level dual multipliers `(lamL, etaL)` such that
`(xU, yL, lamL, etaL)` is optimal for the single-level KKT reformulation. -/
theorem isBilevelOptimal_iff_exists_isSingleLevelKKTOptimal {n_xU n_yL n_IU n_IL n_EL : ℕ}
    (B : StandardBilevelLP n_xU n_yL n_IU n_IL n_EL) (xU : Fin n_xU → ℝ) (yL : Fin n_yL → ℝ) :
    B.IsBilevelOptimal xU yL ↔
      ∃ (lamL : Fin n_IL → ℝ) (etaL : Fin n_EL → ℝ),
        B.IsSingleLevelKKTOptimal xU yL lamL etaL := by
  simp only [isBilevelOptimal_iff, isBilevelFeasible_iff, isSingleLevelKKTOptimal_iff]
  constructor
  · rintro ⟨⟨hxU, hyL⟩, hopt⟩
    obtain ⟨lamL, etaL, hkkt⟩ := (B.isLowerOptimal_iff_exists_isLowerKKT xU yL).mp hyL
    refine ⟨lamL, etaL, hxU, hkkt, fun xU' yL' lamL' etaL' hxU' hkkt' ↦ ?_⟩
    exact hopt xU' yL'
      ⟨hxU', (B.isLowerOptimal_iff_exists_isLowerKKT xU' yL').mpr ⟨lamL', etaL', hkkt'⟩⟩
  · rintro ⟨lamL, etaL, hxU, hkkt, hopt⟩
    refine ⟨⟨hxU, (B.isLowerOptimal_iff_exists_isLowerKKT xU yL).mpr ⟨lamL, etaL, hkkt⟩⟩, ?_⟩
    rintro xU' yL' ⟨hxU', hyL'⟩
    obtain ⟨lamL', etaL', hkkt'⟩ := (B.isLowerOptimal_iff_exists_isLowerKKT xU' yL').mp hyL'
    exact hopt xU' yL' lamL' etaL' hxU' hkkt'

end KKTReformulation

end StandardBilevelLP

end Papers.arxiv_2509_26452
