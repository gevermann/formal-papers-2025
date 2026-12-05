/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Werner, Jochen Schmid, Lorenz T.
   Biegler, Michael Bortz, "An equation-based batch distillation simulation to evaluate the
   effect of multiplicities in thermodynamic activity coefficients", arXiv:2506.21483v1,
   https://arxiv.org/abs/2506.21483v1, DOI: https://doi.org/10.1016/j.fluid.2025.114465. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2506_21483.Equivalences
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Counterexamples Separating `SolvesModBasic` and `SolvesAlternative`

Smooth `C^2`, `Q > 0` counterexamples showing that the forward implication
`SolvesModBasic → SolvesAlternative` fails if either the nonvanishing efflux hypothesis `ε(t) ≠ 0`
or the nonvanishing stage vapor-flow hypothesis `V^j(t) ≠ 0` is dropped, even when all `C^1`/`C^2`
submodel hypotheses, `n^j > 0`, `L^1 > 0`, `x^j ∈ Convexity.StdSimplex`, and `∑ ∂_T fvle ≠ 0`
hold.

## Main declarations

* `Papers.arxiv_2506_21483.solvesModBasic_zero_efflux_disproof`: stationary `C^2`, `Q > 0`,
  `V^j > 0` counterexample with `ε ≡ 0` solving `SolvesModBasic` on `Set.univ` while violating
  `SolvesAlternative.ysumVle` on stage `j = 1`.
* `Papers.arxiv_2506_21483.solvesModBasic_zero_vapor_disproof`: time-varying `C^2`, `Q > 0`,
  `ε ≡ 1 ≠ 0` counterexample on `Set.Ioo 0 1` with `V^1 > 0` and `V^2 ≡ 0` solving
  `SolvesModBasic` while violating `SolvesAlternative.ysumVle` on stage `j = 1`.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Appendix A.3
  (`prop:equivalence-of-modified-basic-and-alternative-system`).

## Formalization notes

* `prop:equivalence-of-modified-basic-and-alternative-system`: forward implication
  (`SolvesModBasic → SolvesAlternative`) requires `ctrl.eps t ≠ 0` and `traj.V j t ≠ 0` along
  with differentiability of `ctrl.P` and `traj.T` on `I`.
-/

public section

namespace Papers.arxiv_2506_21483

open BigOperators

private def witnessLaws (fhvTshift fhvTscale : ℝ) : ColumnLaws 2 where
  fvle i _ T _ := if i.val = 0 then T else 0
  fhl T _ := T
  fhv T _ := fhvTscale * T + fhvTshift
  fhold L := L

private def witnessCtrl (eps0 q0 : ℝ) : ColumnControls where
  eps := fun _ ↦ eps0
  P := fun _ ↦ 1
  Q := fun _ ↦ q0
  Tcond := fun _ ↦ 1

private def witnessTraj (n : Fin 2 → ℝ → ℝ) (H : Fin 2 → ℝ → ℝ)
    (L : Fin 1 → ℝ → ℝ) (V : Fin 2 → ℝ → ℝ) : ColumnTrajectory 2 2 where
  n := n
  x := fun _ i _ ↦ if i.val = 0 then 1 else 0
  y := fun j i _ ↦ if i.val = 0 then (if j.val = 0 then 1 else 2) else 0
  H := H
  T := fun j _ ↦ if j.val = 0 then 1 else 2
  L := L
  V := V

private lemma witness_bundle (fhvTshift fhvTscale : ℝ) (n : Fin 2 → ℝ → ℝ)
    (H : Fin 2 → ℝ → ℝ) (L : Fin 1 → ℝ → ℝ) (V : Fin 2 → ℝ → ℝ) (I : Set ℝ) :
    LawsC1On (witnessLaws fhvTshift fhvTscale) Set.univ Set.univ Set.univ Set.univ ∧
    (∀ i : Fin 2, ContDiffOn ℝ 2
      (fun q : ℝ × ℝ × (Fin 2 → ℝ) ↦ (witnessLaws fhvTshift fhvTscale).fvle i q.1 q.2.1 q.2.2)
      Set.univ) ∧
    ContDiffOn ℝ 2
      (fun q : ℝ × (Fin 2 → ℝ) ↦ (witnessLaws fhvTshift fhvTscale).fhl q.1 q.2) Set.univ ∧
    ContDiffOn ℝ 2
      (fun q : ℝ × (Fin 2 → ℝ) ↦ (witnessLaws fhvTshift fhvTscale).fhv q.1 q.2) Set.univ ∧
    ContDiffOn ℝ 2 (witnessLaws fhvTshift fhvTscale).fhold Set.univ ∧
    (∀ j, ∀ t ∈ I, (witnessTraj n H L V).xVec j t ∈ Set.range
      (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) ∧
    (∀ j, ∀ t ∈ I, 0 < (witnessTraj n H L V).T j t) ∧
    (∀ j, ∀ t ∈ I, (∑ i : Fin 2, partialTvle (witnessLaws fhvTshift fhvTscale) i
      ((witnessCtrl 0 1).P t) ((witnessTraj n H L V).T j t)
      ((witnessTraj n H L V).xVec j t)) ≠ 0) ∧
    (∀ t ∈ I, DifferentiableWithinAt ℝ (witnessCtrl 0 1).P I t) ∧
    (∀ j, ∀ t ∈ I, DifferentiableWithinAt ℝ ((witnessTraj n H L V).T j) I t) := by
  have hCD : ∀ m : WithTop ℕ∞,
      (∀ i : Fin 2, ContDiffOn ℝ m
        (fun q : ℝ × ℝ × (Fin 2 → ℝ) ↦ (witnessLaws fhvTshift fhvTscale).fvle i q.1 q.2.1 q.2.2)
        Set.univ) ∧
      ContDiffOn ℝ m
        (fun q : ℝ × (Fin 2 → ℝ) ↦ (witnessLaws fhvTshift fhvTscale).fhl q.1 q.2) Set.univ ∧
      ContDiffOn ℝ m
        (fun q : ℝ × (Fin 2 → ℝ) ↦ (witnessLaws fhvTshift fhvTscale).fhv q.1 q.2) Set.univ ∧
      ContDiffOn ℝ m (witnessLaws fhvTshift fhvTscale).fhold Set.univ := fun m ↦ by
    refine ⟨fun i ↦ ?_, ?_, ?_, contDiffOn_id⟩
    · fin_cases i
      · exact (contDiff_fst.comp contDiff_snd :
          ContDiff ℝ m (fun q : ℝ × ℝ × (Fin 2 → ℝ) ↦ q.2.1)).contDiffOn
      · exact (contDiff_const : ContDiff ℝ m (fun _ : ℝ × ℝ × (Fin 2 → ℝ) ↦ (0 : ℝ))).contDiffOn
    · exact (contDiff_fst : ContDiff ℝ m (fun q : ℝ × (Fin 2 → ℝ) ↦ q.1)).contDiffOn
    · exact (((contDiff_const (c := fhvTscale)).mul
        (contDiff_fst : ContDiff ℝ m (fun q : ℝ × (Fin 2 → ℝ) ↦ q.1))).add
        (contDiff_const (c := fhvTshift))).contDiffOn
  rw [lawsC1On_iff]
  obtain ⟨a1, a2, a3, a4⟩ := hCD 1
  obtain ⟨b1, b2, b3, b4⟩ := hCD 2
  refine ⟨⟨isOpen_univ, isOpen_univ, isOpen_univ, isOpen_univ, a1, a2, a3, a4⟩,
    b1, b2, b3, b4, fun _ _ _ ↦ ?_, fun j _ _ ↦ ?_, fun j t _ ↦ ?_, fun t _ ↦ ?_,
    fun j t _ ↦ ?_⟩
  · rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [witnessTraj], ?_⟩
    rw [Fin.sum_univ_two]; norm_num [witnessTraj]
  · fin_cases j <;> (dsimp only [witnessTraj]; norm_num)
  · rw [Fin.sum_univ_two, partialTvle_def, partialTvle_def]
    change deriv (fun t : ℝ ↦ t) _ + deriv (fun _ : ℝ ↦ (0 : ℝ)) _ ≠ 0; simp
  · exact (differentiableAt_const (1 : ℝ)).differentiableWithinAt
  · exact (differentiableAt_const _).differentiableWithinAt

private lemma solvesModBasic_witnessTraj {fhvTshift fhvTscale eps0 q0 : ℝ}
    {n : Fin 2 → ℝ → ℝ} {H : Fin 2 → ℝ → ℝ} {L : Fin 1 → ℝ → ℝ} {V : Fin 2 → ℝ → ℝ}
    {I : Set ℝ}
    (hn : ∀ j, ∀ t ∈ I, HasDerivWithinAt (n j)
      (totMoleRHS (witnessCtrl eps0 q0) (witnessTraj n H L V) j t) I t)
    (hx : ∀ j i, ∀ t ∈ I,
      compNumVal eps0 (fun k ↦ L k t) (fun k ↦ V k t)
        (fun k m ↦ (witnessTraj n H L V).x k m t)
        (fun k m ↦ (witnessTraj n H L V).y k m t) 0 j i = 0)
    (hH : ∀ j, ∀ t ∈ I, HasDerivWithinAt (H j)
      (enthRHS (witnessLaws fhvTshift fhvTscale) (witnessCtrl eps0 q0)
        (witnessTraj n H L V) j t) I t)
    (hedef : ∀ j, ∀ t ∈ I, H j t = n j t * (if j.val = 0 then (1 : ℝ) else 2))
    (hhold : ∀ j : Fin 1, ∀ t ∈ I, n ⟨j.val + 1, by omega⟩ t = L j t) :
    SolvesModBasic (witnessLaws fhvTshift fhvTscale) (witnessCtrl eps0 q0)
      (witnessTraj n H L V) I where
  nDeriv := hn
  xDeriv j i t ht := by
    have hz : compMoleRHS (witnessCtrl eps0 q0) (witnessTraj n H L V) 0 j i t = 0 := by
      rw [compMoleRHS_def]
      dsimp only [witnessCtrl]
      change compNumVal eps0 (fun k ↦ L k t) (fun k ↦ V k t)
        (fun k m ↦ (witnessTraj n H L V).x k m t)
        (fun k m ↦ (witnessTraj n H L V).y k m t) 0 j i / n j t = 0
      rw [hx j i t ht, zero_div]
    rw [hz]; fin_cases i
    · exact hasDerivWithinAt_const t I (1 : ℝ)
    · exact hasDerivWithinAt_const t I (0 : ℝ)
  HDeriv := hH
  xsum _ _ _ := by rw [Fin.sum_univ_two]; dsimp only [witnessTraj]; norm_num
  ydef j i _ _ := by rw [ColumnTrajectory.xVec_def]; fin_cases j <;> fin_cases i <;> rfl
  edef j t ht := by
    rw [ColumnTrajectory.xVec_def]; dsimp only [witnessLaws, witnessTraj]
    rw [hedef j t ht]
  holdup := hhold

private lemma not_solvesAlternative_witnessTraj {fhvTshift fhvTscale eps0 q0 : ℝ}
    {n : Fin 2 → ℝ → ℝ} {H : Fin 2 → ℝ → ℝ} {L : Fin 1 → ℝ → ℝ} {V : Fin 2 → ℝ → ℝ}
    {I : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ¬ SolvesAlternative (witnessLaws fhvTshift fhvTscale) (witnessCtrl eps0 q0)
      (witnessTraj n H L V) I := by
  intro halt
  have hy := halt.ysumVle ⟨1, by decide⟩ t₀ ht₀
  rw [Fin.sum_univ_two, ColumnTrajectory.xVec_def] at hy
  dsimp only [witnessLaws, witnessCtrl, witnessTraj] at hy
  norm_num at hy

/-- Counterexample (`prop:equivalence-of-modified-basic-and-alternative-system`): omitting
`ctrl.eps t ≠ 0` allows a stationary `C^2` solution of `SolvesModBasic` (`S = 2, C = 2`,
`P, Q, Tcond > 0`, `x^j ∈ Convexity.StdSimplex`, `n^j = 1 > 0`, `V^j > 0`, `L^1 = 1 > 0`,
`∑ ∂_T fvle = 1 ≠ 0`) with `ε ≡ 0` that violates `SolvesAlternative.ysumVle` on stage `j = 1`. -/
theorem solvesModBasic_zero_efflux_disproof :
    ∃ (laws : ColumnLaws 2) (ctrl : ColumnControls) (traj : ColumnTrajectory 2 2),
      LawsC1On laws Set.univ Set.univ Set.univ Set.univ ∧
      (∀ i : Fin 2,
        ContDiffOn ℝ 2 (fun q : ℝ × ℝ × (Fin 2 → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) Set.univ) ∧
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ laws.fhl q.1 q.2) Set.univ ∧
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ laws.fhv q.1 q.2) Set.univ ∧
      ContDiffOn ℝ 2 laws.fhold Set.univ ∧
      (∀ t ∈ Set.univ, 0 < ctrl.P t ∧ 0 < ctrl.Q t ∧ 0 < ctrl.Tcond t) ∧
      (∀ j, ∀ t ∈ Set.univ, traj.xVec j t ∈ Set.range
        (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) ∧
      (∀ j, ∀ t ∈ Set.univ, 0 < traj.T j t) ∧
      (∀ j : Fin 1, ∀ t ∈ Set.univ, 0 < traj.L j t) ∧
      SolvesModBasic laws ctrl traj Set.univ ∧
      (∀ j, ∀ t ∈ Set.univ, 0 < traj.n j t) ∧
      (∀ j, ∀ t ∈ Set.univ, 0 < traj.V j t) ∧
      (∀ t ∈ Set.univ, ctrl.eps t = 0) ∧
      (∀ j, ∀ t ∈ Set.univ,
        (∑ i : Fin 2, partialTvle laws i (ctrl.P t) (traj.T j t) (traj.xVec j t)) ≠ 0) ∧
      (∀ t ∈ Set.univ, DifferentiableWithinAt ℝ ctrl.P Set.univ t) ∧
      (∀ j, ∀ t ∈ Set.univ, DifferentiableWithinAt ℝ (traj.T j) Set.univ t) ∧
      ¬ SolvesAlternative laws ctrl traj Set.univ := by
  let n : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
  let H : Fin 2 → ℝ → ℝ := fun j _ ↦ if j.val = 0 then 1 else 2
  let L : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
  let V : Fin 2 → ℝ → ℝ := fun j _ ↦ if j.val = 0 then 1 else 1 / 3
  obtain ⟨hc1, hc2Vle, hc2Hl, hc2Hv, hc2Hold, hxS, hTpos, hTvle, hPdiff, hTdiff⟩ :=
    witness_bundle 2 1 n H L V Set.univ
  refine ⟨witnessLaws 2 1, witnessCtrl 0 1, witnessTraj n H L V, hc1, hc2Vle, hc2Hl, hc2Hv,
    hc2Hold, fun _ _ ↦ by dsimp only [witnessCtrl]; norm_num, hxS, hTpos,
    fun _ _ _ ↦ by dsimp only [witnessTraj, L]; norm_num, ?_,
    fun _ _ _ ↦ by dsimp only [witnessTraj, n]; norm_num,
    fun j _ _ ↦ by fin_cases j <;> (dsimp only [witnessTraj, V]; norm_num),
    fun _ _ ↦ rfl, hTvle, hPdiff, hTdiff,
    not_solvesAlternative_witnessTraj (Set.mem_univ (0 : ℝ))⟩
  refine solvesModBasic_witnessTraj (fun j t _ ↦ ?_) (fun j i t _ ↦ ?_) (fun j t _ ↦ ?_)
    (fun j _ _ ↦ by fin_cases j <;> (dsimp only [H, n]; norm_num))
    (fun j _ _ ↦ by fin_cases j; rfl)
  · have hz : totMoleRHS (witnessCtrl 0 1) (witnessTraj n H L V) j t = 0 := by
      fin_cases j
      · rw [totMoleRHS_def, totMoleVal_pot (by decide)]; dsimp only [witnessTraj, L, V]; norm_num
      · rw [totMoleRHS_def, totMoleVal_head (by decide)]
        dsimp only [witnessCtrl, witnessTraj, L, V]; norm_num
    rw [hz]; exact hasDerivWithinAt_const t Set.univ (1 : ℝ)
  · fin_cases j <;> fin_cases i
    · rw [compNumVal_pot (S := 2) (by decide)]; dsimp only [witnessTraj, L, V]; norm_num
    · rw [compNumVal_pot (S := 2) (by decide)]; dsimp only [witnessTraj, L, V]; norm_num
    · rw [compNumVal_head (S := 2) (by decide)]
      dsimp only [witnessTraj, L, V]; norm_num
    · rw [compNumVal_head (S := 2) (by decide)]; dsimp only [witnessTraj, L, V]; norm_num
  · have hz : enthRHS (witnessLaws 2 1) (witnessCtrl 0 1) (witnessTraj n H L V) j t = 0 := by
      fin_cases j
      · rw [enthRHS_def, enthVal_pot (by decide)]
        dsimp only [witnessLaws, witnessCtrl, witnessTraj, L, V]; norm_num
      · rw [enthRHS_def, enthVal_head (by decide)]
        dsimp only [witnessLaws, witnessCtrl, witnessTraj, L, V]; norm_num
    rw [hz]; exact hasDerivWithinAt_const t Set.univ _

/-- Counterexample (`prop:equivalence-of-modified-basic-and-alternative-system`): omitting
`traj.V j t ≠ 0` allows a time-varying `C^2` solution of `SolvesModBasic` on `I = Set.Ioo 0 1`
(`S = 2, C = 2`, `ε = 1 ≠ 0`, `P = Q = Tcond = 1 > 0`, `x^j ∈ Convexity.StdSimplex`,
`n^j > 0`, `L^1 > 0`, `V^1 > 0`, `V^2 = 0`, `∑ ∂_T fvle = 1 ≠ 0`) that violates
`SolvesAlternative.ysumVle` on stage `j = 1`. -/
theorem solvesModBasic_zero_vapor_disproof :
    ∃ (laws : ColumnLaws 2) (ctrl : ColumnControls) (traj : ColumnTrajectory 2 2),
      LawsC1On laws Set.univ Set.univ Set.univ Set.univ ∧
      (∀ i : Fin 2,
        ContDiffOn ℝ 2 (fun q : ℝ × ℝ × (Fin 2 → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) Set.univ) ∧
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ laws.fhl q.1 q.2) Set.univ ∧
      ContDiffOn ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) ↦ laws.fhv q.1 q.2) Set.univ ∧
      ContDiffOn ℝ 2 laws.fhold Set.univ ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < ctrl.P t ∧ 0 < ctrl.Q t ∧ 0 < ctrl.Tcond t) ∧
      (∀ j, ∀ t ∈ Set.Ioo (0 : ℝ) 1, traj.xVec j t ∈ Set.range
        (fun w : Convexity.StdSimplex ℝ (Fin 2) ↦ (w.weights : Fin 2 → ℝ))) ∧
      (∀ j, ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < traj.T j t) ∧
      (∀ j : Fin 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < traj.L j t) ∧
      SolvesModBasic laws ctrl traj (Set.Ioo (0 : ℝ) 1) ∧
      (∀ j, ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < traj.n j t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ctrl.eps t ≠ 0) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < traj.V ⟨0, by decide⟩ t) ∧
      traj.V ⟨1, by decide⟩ = 0 ∧
      (∀ j, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (∑ i : Fin 2, partialTvle laws i (ctrl.P t) (traj.T j t) (traj.xVec j t)) ≠ 0) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableWithinAt ℝ ctrl.P (Set.Ioo (0 : ℝ) 1) t) ∧
      (∀ j, ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableWithinAt ℝ (traj.T j) (Set.Ioo (0 : ℝ) 1) t) ∧
      ¬ SolvesAlternative laws ctrl traj (Set.Ioo (0 : ℝ) 1) := by
  let I : Set ℝ := Set.Ioo (0 : ℝ) 1
  let n : Fin 2 → ℝ → ℝ := fun j t ↦ if j.val = 0 then 2 - t else 1 + t
  let H : Fin 2 → ℝ → ℝ := fun j t ↦ n j t * (if j.val = 0 then 1 else 2)
  let L : Fin 1 → ℝ → ℝ := fun _ t ↦ 1 + t
  let V : Fin 2 → ℝ → ℝ := fun j t ↦ if j.val = 0 then 2 + t else 0
  obtain ⟨hc1, hc2Vle, hc2Hl, hc2Hv, hc2Hold, hxS, hTpos, hTvle, hPdiff, hTdiff⟩ :=
    witness_bundle 1 1 n H L V I
  refine ⟨witnessLaws 1 1, witnessCtrl 1 1, witnessTraj n H L V, hc1, hc2Vle, hc2Hl, hc2Hv,
    hc2Hold, fun _ _ ↦ by dsimp only [witnessCtrl]; norm_num, hxS, hTpos,
    fun _ _ ht ↦ by dsimp only [witnessTraj, L]; linarith [ht.1], ?_,
    fun j _ ht ↦ by fin_cases j <;> (dsimp only [witnessTraj, n]; simp; linarith [ht.1, ht.2]),
    fun _ _ ↦ by dsimp only [witnessCtrl]; norm_num,
    fun _ ht ↦ by dsimp only [witnessTraj, V]; simp; linarith [ht.1], rfl, hTvle, hPdiff, hTdiff,
    not_solvesAlternative_witnessTraj (t₀ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩⟩
  refine solvesModBasic_witnessTraj (fun j t _ ↦ ?_) (fun j i t _ ↦ ?_) (fun j t _ ↦ ?_)
    (fun _ _ _ ↦ rfl) (fun j _ _ ↦ by fin_cases j; rfl)
  · fin_cases j
    · have hr : totMoleRHS (witnessCtrl 1 1) (witnessTraj n H L V) ⟨0, by decide⟩ t = 0 - 1 := by
        rw [totMoleRHS_def, totMoleVal_pot (by decide)]; simp [witnessTraj, L, V]; ring
      rw [hr]; exact ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id' t)).hasDerivWithinAt
    · have hr : totMoleRHS (witnessCtrl 1 1) (witnessTraj n H L V) ⟨1, by decide⟩ t = 0 + 1 := by
        rw [totMoleRHS_def, totMoleVal_head (by decide)]
        simp [witnessCtrl, witnessTraj, L, V]; ring
      rw [hr]; exact ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).hasDerivWithinAt
  · fin_cases j <;> fin_cases i
    · rw [compNumVal_pot (S := 2) (by decide)]; simp [witnessTraj, L, V]
    · rw [compNumVal_pot (S := 2) (by decide)]; simp [witnessTraj, L, V]
    · rw [compNumVal_head (S := 2) (by decide)]; simp [witnessTraj, L, V]
    · rw [compNumVal_head (S := 2) (by decide)]; simp [witnessTraj, L, V]
  · fin_cases j
    · have hr : enthRHS (witnessLaws 1 1) (witnessCtrl 1 1)
          (witnessTraj n H L V) ⟨0, by decide⟩ t = (0 - 1) * 1 := by
        rw [enthRHS_def, enthVal_pot (by decide)]
        simp [witnessLaws, witnessCtrl, witnessTraj, L, V]; ring
      rw [hr]
      exact (((hasDerivAt_const t (2 : ℝ)).sub
        (hasDerivAt_id' t)).mul_const (1 : ℝ)).hasDerivWithinAt
    · have hr : enthRHS (witnessLaws 1 1) (witnessCtrl 1 1)
          (witnessTraj n H L V) ⟨1, by decide⟩ t = (0 + 1) * 2 := by
        rw [enthRHS_def, enthVal_head (by decide)]
        simp [witnessLaws, witnessCtrl, witnessTraj, L, V]; ring
      rw [hr]
      exact (((hasDerivAt_const t (1 : ℝ)).add
        (hasDerivAt_id' t)).mul_const (2 : ℝ)).hasDerivWithinAt

end Papers.arxiv_2506_21483
