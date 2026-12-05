module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, Walaa Moursi,
   Tyler Weames, Henry Wolkowicz, "A necessary condition for the guarantee of the
   superiorization method", arXiv:2502.03867, https://arxiv.org/abs/2502.03867. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kay Barshad, Yair Censor, Walaa Moursi,
Tyler Weames, and Henry Wolkowicz, "A necessary condition for the guarantee of the
superiorization method", arXiv:2502.03867 (v1), https://arxiv.org/abs/2502.03867. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2502_03867/README.md.
-/

public import Papers.arxiv_2502_03867.Defs

import PaperLib.Optimization.FirstOrder.StringAveraging

/-!
# The Negative Condition on the Superiorization Method

This module formalizes Section 4 ("The 'negative condition' on the superiorization method") and the
Section 5 same-initialization level-set analysis of Kay Barshad, Yair Censor, Walaa Moursi,
Tyler Weames, and Henry Wolkowicz, *A necessary condition for the guarantee of the superiorization
method* (`arXiv:2502.03867v1`):

- **Unperturbed DSAP benchmark when the superiorized limit minimizes `φ` on `C`**: whenever the
  superiorized limit `yStar` belongs to `constrainedMinSet (⋂ i, Cfam i) φ`, any
  unperturbed Dynamic String-Averaging Projection (DSAP) trajectory converges to a feasible point
  `xStar ∈ ⋂ i, Cfam i` satisfying `φ yStar ≤ φ xStar`
  (`dsap_unperturbed_limit_ge_of_mem_constrainedMinSet`,
  `dsap_ge_of_mem_constrainedMinSet_of_tendsto`).
- **Cumulative step-size distance bounds and exclusion from target subsets**: single-step and
  prefix norm bounds from any anchor `cHat ∈ ⋂ i, Cfam i` along superiorized DSAP trajectories
  (`superiorizedDSAP_norm_succ_sub_le`,
  `superiorizedDSAP_norm_sub_le_add_sum`,
  `superiorizedDSAP_norm_sub_le`,
  `superiorizedDSAP_norm_sub_le_of_boundedStringPairs`), asymptotic norm bounds and
  target-set exclusion `yStar ∉ D` whenever `r * ∑' l, ∑ n, β l n < Metric.infDist cHat D`
  (`superiorizedDSAP_norm_limit_sub_le`,
  `superiorizedDSAP_notMem_of_tendsto`,
  `superiorizedDSAP_exists_limit_and_notMem`), feasible-initialization collapse at
  `r = 1` (`superiorizedDSAP_init_eq_of_r_eq_one`,
  `superiorizedDSAP_init_mem_of_r_eq_one`), and specialization excluding `yStar` from
  `constrainedMinSet (⋂ i, Cfam i) φ` (`superiorizedDSAP_not_mem_constrainedMinSet`).
- **Necessary initialization condition for convergence to `D` and `C_min`**: lower bound
  `(d(cHat, D) * B⁻¹ - 1) * B₀ ≤ ‖y 0 - cHat‖` necessary for any superiorized DSAP trajectory to
  converge to a point in `D` (`superiorizedDSAP_init_bound_of_tendsto_mem`,
  `superiorizedDSAP_necessary_init_bound`,
  `superiorizedDSAP_necessary_init_bound_of_boundedStringPairs`) and its
  specialization to `D = constrainedMinSet (⋂ i, Cfam i) φ`
  (`superiorizedDSAP_necessary_init_bound_constrainedMinSet`).
- **Sublevel-set failure criterion**: sufficient condition forcing the superiorized DSAP limit
  `yStar` outside `{c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar}`, hence `φ xStar < φ yStar`, for a given
  benchmark point `xStar ∈ ⋂ i, Cfam i`
  (`superiorizedDSAP_exists_limit_gt_of_levelSet_bound`,
  `superiorizedDSAP_gt_of_tendsto_of_levelSet_bound`).
- **Same-initialization incompatibility at `k = 0` and step-`1` repaired condition**: canonical
  unperturbed DSAP orbits (`dsapOrbit`), nonexpansive distance preservation toward
  `cHat ∈ ⋂ i, Cfam i` (`dsap_unperturbed_norm_sub_le`,
  `dsap_unperturbed_norm_limit_sub_le`), mutual incompatibility of the `k = 0`
  sublevel-set inequality when the unperturbed and superiorized DSAP runs share the initial point
  `x 0 = y 0` (`not_levelSet_init_bound_of_unperturbedDSAP_same_init`,
  `not_levelSet_cond_of_unperturbedDSAP_same_init`), shift invariance of superiorized
  processes (`IsSuperiorizedProcess.shift`, `IsSuperiorizedDSAP.shift`),
  and the repaired sufficient condition anchored at outer step `k = 1`
  (`superiorizedDSAP_gt_dsapOrbit_of_stepOne`,
  `superiorizedDSAP_gt_unperturbed_same_init_of_stepOne`).

## Main declarations

- `dsap_unperturbed_limit_ge_of_mem_constrainedMinSet`,
  `dsap_ge_of_mem_constrainedMinSet_of_tendsto`.
- `superiorizedDSAP_norm_succ_sub_le`,
  `superiorizedDSAP_norm_sub_le_add_sum`,
  `superiorizedDSAP_norm_sub_le`,
  `superiorizedDSAP_norm_sub_le_of_boundedStringPairs`,
  `IsSuperiorizedProcess.nonempty_of_tsum_lt_infDist`,
  `superiorizedDSAP_norm_limit_sub_le`,
  `superiorizedDSAP_notMem_of_tendsto`,
  `superiorizedDSAP_exists_limit_and_notMem`.
- `superiorizedDSAP_init_eq_of_r_eq_one`,
  `superiorizedDSAP_init_mem_of_r_eq_one`,
  `superiorizedDSAP_not_mem_constrainedMinSet`.
- `superiorizedDSAP_init_bound_of_tendsto_mem`,
  `superiorizedDSAP_necessary_init_bound`,
  `superiorizedDSAP_necessary_init_bound_of_boundedStringPairs`,
  `superiorizedDSAP_necessary_init_bound_constrainedMinSet`.
- `superiorizedDSAP_exists_limit_gt_of_levelSet_bound`,
  `superiorizedDSAP_gt_of_tendsto_of_levelSet_bound`.
- `dsapOrbit`, `dsapOrbit_def`, `dsapOrbit_zero`,
  `dsapOrbit_succ`, `eq_dsapOrbit_of_succ`,
  `dsap_unperturbed_norm_sub_le`,
  `dsap_unperturbed_norm_limit_sub_le`,
  `not_levelSet_init_bound_of_unperturbedDSAP_same_init`,
  `not_levelSet_cond_of_unperturbedDSAP_same_init`,
  `IsSuperiorizedProcess.shift`, `IsSuperiorizedDSAP.shift`,
  `superiorizedDSAP_gt_dsapOrbit_of_stepOne`,
  `superiorizedDSAP_gt_unperturbed_same_init_of_stepOne`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2502.03867v1`):

- Section 4 opening observation (`\label{sec:negative}`, lines 665–672):
  `dsap_unperturbed_limit_ge_of_mem_constrainedMinSet`,
  `dsap_ge_of_mem_constrainedMinSet_of_tendsto`.
- Lemma 4.1 (`\label{lem:divergeSM}`, lines 693–773):
  `superiorizedDSAP_norm_succ_sub_le`,
  `superiorizedDSAP_norm_sub_le_add_sum`,
  `superiorizedDSAP_norm_sub_le`,
  `superiorizedDSAP_norm_sub_le_of_boundedStringPairs`,
  `superiorizedDSAP_norm_limit_sub_le`,
  `superiorizedDSAP_notMem_of_tendsto`,
  `superiorizedDSAP_exists_limit_and_notMem`.
- Remark 4.2 (lines 774–782): `superiorizedDSAP_init_eq_of_r_eq_one`,
  `superiorizedDSAP_init_mem_of_r_eq_one`,
  `superiorizedDSAP_not_mem_constrainedMinSet`.
- Corollary 4.3 (`\label{cor:chioceip}`, lines 787–816)
  and Remark 4.4 (lines 817–821):
  `superiorizedDSAP_init_bound_of_tendsto_mem`,
  `superiorizedDSAP_necessary_init_bound`,
  `superiorizedDSAP_necessary_init_bound_of_boundedStringPairs`,
  `superiorizedDSAP_necessary_init_bound_constrainedMinSet`.
- Corollary 4.6 (`\label{cor:levelsetex}`, lines 871–887):
  `superiorizedDSAP_exists_limit_gt_of_levelSet_bound`,
  `superiorizedDSAP_gt_of_tendsto_of_levelSet_bound`.
- Section 5 concluding discussion (lines 890–900, read alongside lines 675–681):
  `not_levelSet_init_bound_of_unperturbedDSAP_same_init`,
  `not_levelSet_cond_of_unperturbedDSAP_same_init`,
  `superiorizedDSAP_gt_dsapOrbit_of_stepOne`,
  `superiorizedDSAP_gt_unperturbed_same_init_of_stepOne`.

## Formalization Notes

Every numbered result in Section 4 holds as stated. In the concluding prose of Section 5 (`main.tex`
lines 894–899, referring back to the shared-parameter comparison in lines 675–681), applying
`\label{cor:levelsetex}` directly at `k = 0` when `xStar` is the limit of the unperturbed DSAP
algorithm started from the same initialization `x 0 = y 0` makes `\label{eq:cond2}` unattainable
(`not_levelSet_init_bound_of_unperturbedDSAP_same_init`), since nonexpansiveness of
`stringAvgProj` toward `cHat ∈ ⋂ i, Cfam i` forces
`Metric.infDist cHat {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar} ≤ ‖y 0 - cHat‖`. Anchoring the trajectory
estimate at outer step `k = 1` (`superiorizedDSAP_gt_unperturbed_same_init_of_stepOne`)
provides the corresponding same-initialization sufficient condition. See
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2502_03867

open Optimization

/-! ### Unperturbed DSAP Benchmark When the Superiorized Limit Lies in $C_{\min}$ -/

section OpeningObservation

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- If `yStar` belongs to the constrained minimum set `constrainedMinSet (⋂ i, Cfam i) φ`, then any
unperturbed DSAP sequence `x` over a boundedly regular family `Cfam : Fin m → Set X` of nonempty
closed convex sets with string-weight pairs in `boundedStringPairs (Fin m) Δ qBar` (`0 < Δ`)
converges strongly to a feasible point `xStar ∈ ⋂ i, Cfam i` satisfying `φ yStar ≤ φ xStar`. -/
theorem dsap_unperturbed_limit_ge_of_mem_constrainedMinSet {m : ℕ} [NeZero m]
    {Cfam : Fin m → Set X} (hC_ne : ∀ i, (Cfam i).Nonempty)
    (hC_closed : ∀ i, IsClosed (Cfam i)) (hC_conv : ∀ i, Convex ℝ (Cfam i))
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {φ : X → ℝ} {yStar : X} (hyStar : yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ)
    {x : ℕ → X} (hx : ∀ k, x (k + 1) = stringAvgProj Cfam (Ω k) (w k) (x k)) :
    ∃ xStar ∈ ⋂ i, Cfam i, Filter.Tendsto x Filter.atTop (nhds xStar) ∧ φ yStar ≤ φ xStar := by
  have hInter : (⋂ i, Cfam i).Nonempty := ⟨yStar, constrainedMinSet_subset (⋂ i, Cfam i) φ hyStar⟩
  obtain ⟨xStar, hxStar, hx_lim⟩ :=
    dsap_tendsto hC_ne hC_closed hC_conv hInter hReg hΔ hMstar hx
  exact ⟨xStar, hxStar, hx_lim, le_of_mem_constrainedMinSet hyStar hxStar⟩

/-- If `yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ` and an unperturbed DSAP sequence `x` over a
boundedly regular family `Cfam : Fin m → Set X` with string-weight pairs in
`boundedStringPairs (Fin m) Δ qBar` (`0 < Δ`) converges to `xStar`, then `xStar ∈ ⋂ i, Cfam i`
and `φ yStar ≤ φ xStar`. -/
theorem dsap_ge_of_mem_constrainedMinSet_of_tendsto {m : ℕ} [NeZero m]
    {Cfam : Fin m → Set X} (hC_ne : ∀ i, (Cfam i).Nonempty)
    (hC_closed : ∀ i, IsClosed (Cfam i)) (hC_conv : ∀ i, Convex ℝ (Cfam i))
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {φ : X → ℝ} {yStar : X} (hyStar : yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ)
    {x : ℕ → X} (hx : ∀ k, x (k + 1) = stringAvgProj Cfam (Ω k) (w k) (x k))
    {xStar : X} (hx_lim : Filter.Tendsto x Filter.atTop (nhds xStar)) :
    xStar ∈ ⋂ i, Cfam i ∧ φ yStar ≤ φ xStar := by
  obtain ⟨x', hx'_mem, hx'_lim, hle⟩ :=
    dsap_unperturbed_limit_ge_of_mem_constrainedMinSet hC_ne hC_closed hC_conv hReg hΔ hMstar
      hyStar hx
  have heq : xStar = x' := tendsto_nhds_unique hx_lim hx'_lim
  exact heq ▸ ⟨hx'_mem, hle⟩

end OpeningObservation

/-! ### Step-Size Distance Bounds and Exclusion From Target Subsets -/

section DivergeSM

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Single-step distance bound for superiorized DSAP toward any feasible anchor
`cHat ∈ ⋂ i, Cfam i`: at outer step `k`,
`‖y (k + 1) - cHat‖ ≤ ‖y k - cHat‖ + ∑ n ∈ Finset.range (Nseq k), β k n`. -/
theorem superiorizedDSAP_norm_succ_sub_le {ι : Type*} {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i) {k : ℕ}
    (hAdm : IsAdmissibleStringWeights (Ω k) (w k)) :
    ‖y (k + 1) - cHat‖ ≤ ‖y k - cHat‖ + ∑ n ∈ Finset.range (Nseq k), β k n := by
  have hProc := hSup.isSuperiorizedProcess
  have hfix : stringAvgProj Cfam (Ω k) (w k) cHat = cHat :=
    hAdm.stringAvgProj_eq_self_of_mem_iInter hcHat
  calc ‖y (k + 1) - cHat‖
      = ‖stringAvgProj Cfam (Ω k) (w k) (yInner k (Nseq k)) -
          stringAvgProj Cfam (Ω k) (w k) cHat‖ := by
        rw [hSup.outer_succ k, hfix]
    _ ≤ ‖yInner k (Nseq k) - cHat‖ :=
        hAdm.norm_stringAvgProj_sub_le hC_ne hC_closed hC_conv (yInner k (Nseq k)) cHat
    _ = ‖(y k - cHat) + ∑ n ∈ Finset.range (Nseq k), β k n • v k n‖ := by
        rw [hProc.yInner_eq_add_sum le_rfl, add_sub_right_comm]
    _ ≤ ‖y k - cHat‖ + ‖∑ n ∈ Finset.range (Nseq k), β k n • v k n‖ :=
        norm_add_le _ _
    _ ≤ ‖y k - cHat‖ + ∑ n ∈ Finset.range (Nseq k), β k n :=
        add_le_add_right (hProc.norm_sum_step_le le_rfl) _

/-- Cumulative prefix distance bound for superiorized DSAP toward `cHat ∈ ⋂ i, Cfam i`: for all
`k : ℕ`,
`‖y k - cHat‖ ≤ ‖y 0 - cHat‖ + ∑ l ∈ Finset.range k, ∑ n ∈ Finset.range (Nseq l), β l n`. -/
theorem superiorizedDSAP_norm_sub_le_add_sum {ι : Type*} {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hAdm : ∀ k, IsAdmissibleStringWeights (Ω k) (w k))
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i) (k : ℕ) :
    ‖y k - cHat‖ ≤
      ‖y 0 - cHat‖ + ∑ l ∈ Finset.range k, ∑ n ∈ Finset.range (Nseq l), β l n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (superiorizedDSAP_norm_succ_sub_le hC_ne hC_closed hC_conv hSup hcHat (hAdm k)).trans
      (add_le_add_left ih _)

private lemma superiorizedDSAP_norm_sub_le_aux {ι : Type*} {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hAdm : ∀ k, IsAdmissibleStringWeights (Ω k) (w k))
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {r : ℝ} (hr : 1 ≤ r) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hy₀ : ‖y 0 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n) :
    ∀ k ≥ 1, ‖y k - cHat‖ ≤ r * ∑ l ∈ Finset.range k, ∑ n ∈ Finset.range (Nseq l), β l n := by
  have hProc := hSup.isSuperiorizedProcess
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    have hstep := superiorizedDSAP_norm_succ_sub_le hC_ne hC_closed hC_conv hSup hcHat (hAdm 0)
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    linarith
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hstep :=
      superiorizedDSAP_norm_succ_sub_le hC_ne hC_closed hC_conv hSup hcHat (hAdm (m + 1))
    have hβ_nn : 0 ≤ ∑ n ∈ Finset.range (Nseq (m + 1)), β (m + 1) n :=
      hProc.sum_beta_nonneg (m + 1)
    have hmul :
        ∑ n ∈ Finset.range (Nseq (m + 1)), β (m + 1) n ≤
          r * ∑ n ∈ Finset.range (Nseq (m + 1)), β (m + 1) n := by
      simpa using mul_le_mul_of_nonneg_right hr hβ_nn
    calc ‖y (m + 1 + 1) - cHat‖
        ≤ ‖y (m + 1) - cHat‖ + ∑ n ∈ Finset.range (Nseq (m + 1)), β (m + 1) n := hstep
      _ ≤ r * ∑ l ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (Nseq l), β l n +
            r * ∑ n ∈ Finset.range (Nseq (m + 1)), β (m + 1) n :=
          add_le_add (ih hm1) hmul
      _ = r * ∑ l ∈ Finset.range (m + 1 + 1), ∑ n ∈ Finset.range (Nseq l), β l n := by
          rw [Finset.sum_range_succ _ (m + 1), mul_add]

/-- Scaled cumulative step-size bound for superiorized DSAP over `m` nonempty closed convex sets
with admissible string weights: if `1 ≤ r`, `cHat ∈ ⋂ i, Cfam i`, and
`‖y 0 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n`, then
`‖y k - cHat‖ ≤ r * ∑ l ∈ Finset.range k, ∑ n ∈ Finset.range (Nseq l), β l n` for all `k ≥ 1`. -/
theorem superiorizedDSAP_norm_sub_le {m : ℕ} {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i))
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hAdm : ∀ k, IsAdmissibleStringWeights (Ω k) (w k))
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {r : ℝ} (hr : 1 ≤ r) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hy₀ : ‖y 0 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n) :
    ∀ k ≥ 1, ‖y k - cHat‖ ≤ r * ∑ l ∈ Finset.range k, ∑ n ∈ Finset.range (Nseq l), β l n :=
  superiorizedDSAP_norm_sub_le_aux hC_ne hC_closed hC_conv hAdm hSup hr hcHat hy₀

/-- Specialization of `superiorizedDSAP_norm_sub_le` to string-weight sequences in
`boundedStringPairs (Fin m) Δ qBar`. -/
theorem superiorizedDSAP_norm_sub_le_of_boundedStringPairs {m : ℕ} {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) {Δ : ℝ} {qBar : ℕ}
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {r : ℝ} (hr : 1 ≤ r) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hy₀ : ‖y 0 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n) :
    ∀ k ≥ 1, ‖y k - cHat‖ ≤ r * ∑ l ∈ Finset.range k, ∑ n ∈ Finset.range (Nseq l), β l n :=
  superiorizedDSAP_norm_sub_le hC_ne hC_closed hC_conv
    (fun k ↦ mem_admissibleStringPairs_iff.mp
      (boundedStringPairs_subset_admissibleStringPairs (Fin m) Δ qBar (hMstar k)))
    hSup hr hcHat hy₀

end DivergeSM

section NonemptyTarget

/-- Along any `IsSuperiorizedProcess`, strict positivity of the total step-size series guarantees
that `Metric.infDist cHat D` cannot take the empty-set default `0` whenever
`∑' k, ∑ n ∈ Finset.range (Nseq k), β k n < Metric.infDist cHat D`, forcing `D.Nonempty`. -/
theorem IsSuperiorizedProcess.nonempty_of_tsum_lt_infDist
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {φ : X → ℝ} {A : ℕ → X → X}
    {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) {cHat : X} {D : Set X}
    (hd : (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n) < Metric.infDist cHat D) :
    D.Nonempty := by
  by_contra hD
  rw [Set.not_nonempty_iff_eq_empty] at hD
  subst hD
  rw [Metric.infDist_empty] at hd
  exact lt_irrefl (0 : ℝ) (h.tsum_sum_beta_pos.trans hd)

end NonemptyTarget

section DivergeSMLimit

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Asymptotic distance bound for a convergent superiorized DSAP trajectory: if `y` converges to
`yStar`, `1 ≤ r`, `cHat ∈ ⋂ i, Cfam i`, and
`‖y 0 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n`, then
`‖yStar - cHat‖ ≤ r * ∑' l, ∑ n ∈ Finset.range (Nseq l), β l n`. -/
theorem superiorizedDSAP_norm_limit_sub_le {ι : Type*} {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hAdm : ∀ k, IsAdmissibleStringWeights (Ω k) (w k))
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {yStar : X} (hy_lim : Filter.Tendsto y Filter.atTop (nhds yStar))
    {r : ℝ} (hr : 1 ≤ r) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hy₀ : ‖y 0 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n) :
    ‖yStar - cHat‖ ≤ r * ∑' l, ∑ n ∈ Finset.range (Nseq l), β l n := by
  have hProc := hSup.isSuperiorizedProcess
  have hnorm_lim : Filter.Tendsto (fun k ↦ ‖y k - cHat‖) Filter.atTop (nhds ‖yStar - cHat‖) :=
    (hy_lim.sub_const cHat).norm
  have hr_nn : 0 ≤ r := zero_le_one.trans hr
  refine le_of_tendsto hnorm_lim (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  exact (superiorizedDSAP_norm_sub_le_aux hC_ne hC_closed hC_conv hAdm hSup hr hcHat hy₀ k hk).trans
    (mul_le_mul_of_nonneg_left (hProc.sum_range_sum_beta_le_tsum k) hr_nn)

/-- Target-set exclusion for a convergent superiorized DSAP trajectory: if `y` converges to `yStar`,
`1 ≤ r`, `cHat ∈ ⋂ i, Cfam i`, `‖y 0 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n`,
and `r * (∑' l, ∑ n ∈ Finset.range (Nseq l), β l n) < Metric.infDist cHat D`, then
`‖yStar - cHat‖ ≤ r * (∑' l, ∑ n ∈ Finset.range (Nseq l), β l n)` and `yStar ∉ D`. -/
theorem superiorizedDSAP_notMem_of_tendsto {m : ℕ} {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i))
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hAdm : ∀ k, IsAdmissibleStringWeights (Ω k) (w k))
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {yStar : X} (hy_lim : Filter.Tendsto y Filter.atTop (nhds yStar))
    {D : Set X} {r : ℝ} (hr : 1 ≤ r) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hy₀ : ‖y 0 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n)
    (hd : r * (∑' l, ∑ n ∈ Finset.range (Nseq l), β l n) < Metric.infDist cHat D) :
    ‖yStar - cHat‖ ≤ r * (∑' l, ∑ n ∈ Finset.range (Nseq l), β l n) ∧ yStar ∉ D := by
  have hle :=
    superiorizedDSAP_norm_limit_sub_le hC_ne hC_closed hC_conv hAdm hSup hy_lim hr hcHat hy₀
  refine ⟨hle, fun hyD ↦ ?_⟩
  have hdist : Metric.infDist cHat D ≤ ‖yStar - cHat‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_dist_of_mem hyD
  exact lt_irrefl _ ((hle.trans_lt hd).trans_le hdist)

/-- Combined norm-bound, convergence, and target-set exclusion theorem for superiorized DSAP over a
boundedly regular family `Cfam : Fin m → Set X` of nonempty closed convex sets containing a nonempty
subset `D ⊆ ⋂ i, Cfam i`: under `1 ≤ r`, `cHat ∈ ⋂ i, Cfam i`, and
`‖y 0 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n`, every outer iterate `k ≥ 1` obeys
`‖y k - cHat‖ ≤ r * ∑ l ∈ Finset.range k, ∑ n ∈ Finset.range (Nseq l), β l n`, and if additionally
`r * (∑' l, ∑ n ∈ Finset.range (Nseq l), β l n) < Metric.infDist cHat D`, then `y` converges in
norm to a feasible point `yStar ∈ ⋂ i, Cfam i` with `yStar ∉ D`. -/
theorem superiorizedDSAP_exists_limit_and_notMem {m : ℕ} [NeZero m]
    {Cfam : Fin m → Set X} (hC_ne : ∀ i, (Cfam i).Nonempty)
    (hC_closed : ∀ i, IsClosed (Cfam i)) (hC_conv : ∀ i, Convex ℝ (Cfam i))
    (hReg : IsBoundedlyRegularFamily Cfam) {D : Set X} (hDC : D ⊆ ⋂ i, Cfam i)
    (hD_ne : D.Nonempty) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {r : ℝ} (hr : 1 ≤ r) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hy₀ : ‖y 0 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n) :
    (∀ k ≥ 1, ‖y k - cHat‖ ≤ r * ∑ l ∈ Finset.range k, ∑ n ∈ Finset.range (Nseq l), β l n) ∧
      (r * (∑' l, ∑ n ∈ Finset.range (Nseq l), β l n) < Metric.infDist cHat D →
        ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) ∧ yStar ∉ D) := by
  have hAdm : ∀ k, IsAdmissibleStringWeights (Ω k) (w k) := fun k ↦
    mem_admissibleStringPairs_iff.mp
      (boundedStringPairs_subset_admissibleStringPairs (Fin m) Δ qBar (hMstar k))
  refine ⟨superiorizedDSAP_norm_sub_le hC_ne hC_closed hC_conv hAdm hSup hr hcHat hy₀, fun hd ↦ ?_⟩
  obtain ⟨yStar, hyStar_mem, hy_lim⟩ :=
    hSup.exists_mem_iInter_and_tendsto hC_ne hC_closed hC_conv (hD_ne.mono hDC) hReg hΔ hMstar
  exact ⟨yStar, hyStar_mem, hy_lim,
    (superiorizedDSAP_notMem_of_tendsto hC_ne hC_closed hC_conv hAdm hSup hy_lim hr hcHat hy₀
      hd).2⟩

end DivergeSMLimit

/-! ### Boundary Case $r = 1$ and Exclusion From $C_{\min}$ -/

section RemarkBoundaryAndCmin

/-- At the boundary parameter `r = 1`, the initialization bound
`‖y 0 - cHat‖ ≤ ((1 : ℝ) - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n` forces `y 0 = cHat`. -/
theorem superiorizedDSAP_init_eq_of_r_eq_one {X : Type*} [NormedAddCommGroup X]
    {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {y : ℕ → X} {cHat : X}
    (hy₀ : ‖y 0 - cHat‖ ≤ ((1 : ℝ) - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n) :
    y 0 = cHat := by
  rw [sub_self, zero_mul] at hy₀
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hy₀ (norm_nonneg _)))

/-- At `r = 1`, if `cHat ∈ C` and
`‖y 0 - cHat‖ ≤ ((1 : ℝ) - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n`, then the initial iterate
`y 0` already belongs to the feasible set `C`. -/
theorem superiorizedDSAP_init_mem_of_r_eq_one {X : Type*} [NormedAddCommGroup X]
    {C : Set X} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {y : ℕ → X} {cHat : X}
    (hcHat : cHat ∈ C)
    (hy₀ : ‖y 0 - cHat‖ ≤ ((1 : ℝ) - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n) :
    y 0 ∈ C := by
  rw [superiorizedDSAP_init_eq_of_r_eq_one hy₀]
  exact hcHat

/-- Specialization of target-set exclusion to the constrained minimum set
`constrainedMinSet (⋂ i, Cfam i) φ`: when `(constrainedMinSet (⋂ i, Cfam i) φ).Nonempty`, `1 ≤ r`,
`cHat ∈ ⋂ i, Cfam i`, `‖y 0 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n`, and
`r * ∑' l, ∑ n, β l n < Metric.infDist cHat (constrainedMinSet (⋂ i, Cfam i) φ)`, the superiorized
DSAP trajectory converges to a feasible point `yStar ∈ ⋂ i, Cfam i` outside
`constrainedMinSet (⋂ i, Cfam i) φ`. -/
theorem superiorizedDSAP_not_mem_constrainedMinSet
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {m : ℕ} [NeZero m] {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hReg : IsBoundedlyRegularFamily Cfam)
    {φ : X → ℝ} (hCmin_ne : (constrainedMinSet (⋂ i, Cfam i) φ).Nonempty)
    {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {r : ℝ} (hr : 1 ≤ r) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hy₀ : ‖y 0 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 0), β 0 n)
    (hd : r * (∑' l, ∑ n ∈ Finset.range (Nseq l), β l n) <
      Metric.infDist cHat (constrainedMinSet (⋂ i, Cfam i) φ)) :
    ∃ yStar ∈ ⋂ i, Cfam i,
      Filter.Tendsto y Filter.atTop (nhds yStar) ∧
        yStar ∉ constrainedMinSet (⋂ i, Cfam i) φ :=
  (superiorizedDSAP_exists_limit_and_notMem hC_ne hC_closed hC_conv hReg
    (constrainedMinSet_subset (⋂ i, Cfam i) φ) hCmin_ne hΔ hMstar hSup hr hcHat hy₀).2 hd

end RemarkBoundaryAndCmin

/-! ### Necessary Initialization Condition for Convergence to $D$ and $C_{\min}$ -/

section NecessaryInitCondition

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Unconditional form of the initialization lower bound for a superiorized DSAP trajectory
converging to `yStar ∈ D` (holding trivially with nonpositive left-hand side whenever
`Metric.infDist cHat D ≤ ∑' k, ∑ n ∈ Finset.range (Nseq k), β k n`). -/
theorem superiorizedDSAP_init_bound_of_tendsto_mem {m : ℕ} {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i))
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hAdm : ∀ k, IsAdmissibleStringWeights (Ω k) (w k))
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {D : Set X} {yStar : X} (hy_lim : Filter.Tendsto y Filter.atTop (nhds yStar))
    (hyD : yStar ∈ D) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i) :
    (Metric.infDist cHat D * (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n)⁻¹ - 1) *
      ∑ n ∈ Finset.range (Nseq 0), β 0 n ≤ ‖y 0 - cHat‖ := by
  have hProc := hSup.isSuperiorizedProcess
  set B : ℝ := ∑' k, ∑ n ∈ Finset.range (Nseq k), β k n
  set B₀ : ℝ := ∑ n ∈ Finset.range (Nseq 0), β 0 n
  set d : ℝ := Metric.infDist cHat D
  have hB_pos : 0 < B := hProc.tsum_sum_beta_pos
  have hB₀_pos : 0 < B₀ := hProc.sum_beta_pos 0
  by_contra hlt
  push Not at hlt
  have h1_lt : 1 + ‖y 0 - cHat‖ * B₀⁻¹ < d * B⁻¹ := by
    have hdiv : ‖y 0 - cHat‖ * B₀⁻¹ < d * B⁻¹ - 1 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hB₀_pos]
      exact hlt
    linarith
  set r : ℝ := (1 + ‖y 0 - cHat‖ * B₀⁻¹ + d * B⁻¹) / 2 with hr_def
  have hr_ge : 1 ≤ r := by
    have hnn : 0 ≤ ‖y 0 - cHat‖ * B₀⁻¹ := mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hB₀_pos.le)
    linarith [hr_def]
  have hy₀_le : ‖y 0 - cHat‖ ≤ (r - 1) * B₀ := by
    have hle_r : 1 + ‖y 0 - cHat‖ * B₀⁻¹ ≤ r := by linarith [hr_def]
    have hsub : ‖y 0 - cHat‖ * B₀⁻¹ ≤ r - 1 := by linarith
    calc ‖y 0 - cHat‖
        = ‖y 0 - cHat‖ * B₀⁻¹ * B₀ := by rw [inv_mul_cancel_right₀ hB₀_pos.ne']
      _ ≤ (r - 1) * B₀ := mul_le_mul_of_nonneg_right hsub hB₀_pos.le
  have hrd : r * B < d := by
    have hr_lt : r < d * B⁻¹ := by linarith [hr_def]
    calc r * B < d * B⁻¹ * B := mul_lt_mul_of_pos_right hr_lt hB_pos
      _ = d := inv_mul_cancel_right₀ hB_pos.ne' d
  exact (superiorizedDSAP_notMem_of_tendsto hC_ne hC_closed hC_conv hAdm hSup hy_lim hr_ge hcHat
    hy₀_le hrd).2 hyD

/-- Necessary initialization bound for convergence of superiorized DSAP to a point `yStar ∈ D`:
when `(∑' k, ∑ n ∈ Finset.range (Nseq k), β k n) < Metric.infDist cHat D` for some
`cHat ∈ ⋂ i, Cfam i`, the initial iterate must satisfy the nontrivial positive lower bound
`(Metric.infDist cHat D * B⁻¹ - 1) * B₀ ≤ ‖y 0 - cHat‖`, where `B` is the total step-size series
and `B₀ = ∑ n ∈ Finset.range (Nseq 0), β 0 n`. -/
theorem superiorizedDSAP_necessary_init_bound {m : ℕ} {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i))
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hAdm : ∀ k, IsAdmissibleStringWeights (Ω k) (w k))
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {D : Set X} {yStar : X} (hy_lim : Filter.Tendsto y Filter.atTop (nhds yStar))
    (hyD : yStar ∈ D) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hd : (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n) < Metric.infDist cHat D) :
    (Metric.infDist cHat D * (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n)⁻¹ - 1) *
      ∑ n ∈ Finset.range (Nseq 0), β 0 n ≤ ‖y 0 - cHat‖ := by
  have hProc := hSup.isSuperiorizedProcess
  set B : ℝ := ∑' k, ∑ n ∈ Finset.range (Nseq k), β k n
  set B₀ : ℝ := ∑ n ∈ Finset.range (Nseq 0), β 0 n
  set d : ℝ := Metric.infDist cHat D
  have hB_pos : 0 < B := hProc.tsum_sum_beta_pos
  have hB₀_pos : 0 < B₀ := hProc.sum_beta_pos 0
  have h1_lt : 1 < d * B⁻¹ := by
    rw [← div_eq_mul_inv, one_lt_div hB_pos]
    exact hd
  refine le_of_forall_lt fun u hu ↦ ?_
  set r : ℝ := max 1 (u * B₀⁻¹ + 1)
  have hr_ge : 1 ≤ r := le_max_left 1 _
  have hu_lt : u * B₀⁻¹ + 1 < d * B⁻¹ := by
    have hdiv : u * B₀⁻¹ < d * B⁻¹ - 1 := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hB₀_pos]
      exact hu
    linarith
  have hr_lt : r < d * B⁻¹ := max_lt h1_lt hu_lt
  have hrd : r * B < d := by
    calc r * B < d * B⁻¹ * B := mul_lt_mul_of_pos_right hr_lt hB_pos
      _ = d := inv_mul_cancel_right₀ hB_pos.ne' d
  have hnot_le : ¬ ‖y 0 - cHat‖ ≤ (r - 1) * B₀ := fun hy₀_le ↦
    (superiorizedDSAP_notMem_of_tendsto hC_ne hC_closed hC_conv hAdm hSup hy_lim hr_ge hcHat
      hy₀_le hrd).2 hyD
  have hgt : (r - 1) * B₀ < ‖y 0 - cHat‖ := lt_of_not_ge hnot_le
  have hu_le : u ≤ (r - 1) * B₀ := by
    have hle_max : u * B₀⁻¹ + 1 ≤ r := le_max_right 1 _
    have hsub : u * B₀⁻¹ ≤ r - 1 := by linarith
    calc u = u * B₀⁻¹ * B₀ := by rw [inv_mul_cancel_right₀ hB₀_pos.ne']
      _ ≤ (r - 1) * B₀ := mul_le_mul_of_nonneg_right hsub hB₀_pos.le
  exact hu_le.trans_lt hgt

/-- Specialization of `superiorizedDSAP_necessary_init_bound` to string-weight sequences in
`boundedStringPairs (Fin m) Δ qBar`. -/
theorem superiorizedDSAP_necessary_init_bound_of_boundedStringPairs
    {m : ℕ} {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) {Δ : ℝ} {qBar : ℕ}
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {D : Set X} {yStar : X} (hy_lim : Filter.Tendsto y Filter.atTop (nhds yStar))
    (hyD : yStar ∈ D) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hd : (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n) < Metric.infDist cHat D) :
    (Metric.infDist cHat D * (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n)⁻¹ - 1) *
      ∑ n ∈ Finset.range (Nseq 0), β 0 n ≤ ‖y 0 - cHat‖ :=
  superiorizedDSAP_necessary_init_bound hC_ne hC_closed hC_conv
    (fun k ↦ mem_admissibleStringPairs_iff.mp
      (boundedStringPairs_subset_admissibleStringPairs (Fin m) Δ qBar (hMstar k)))
    hSup hy_lim hyD hcHat hd

/-- Specialization of `superiorizedDSAP_necessary_init_bound` to the constrained minimum set
`D = constrainedMinSet (⋂ i, Cfam i) φ`. -/
theorem superiorizedDSAP_necessary_init_bound_constrainedMinSet
    {m : ℕ} {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i))
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hAdm : ∀ k, IsAdmissibleStringWeights (Ω k) (w k))
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {yStar : X} (hy_lim : Filter.Tendsto y Filter.atTop (nhds yStar))
    (hy_min : yStar ∈ constrainedMinSet (⋂ i, Cfam i) φ)
    {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hd : (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n) <
      Metric.infDist cHat (constrainedMinSet (⋂ i, Cfam i) φ)) :
    (Metric.infDist cHat (constrainedMinSet (⋂ i, Cfam i) φ) *
        (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n)⁻¹ - 1) *
      ∑ n ∈ Finset.range (Nseq 0), β 0 n ≤ ‖y 0 - cHat‖ :=
  superiorizedDSAP_necessary_init_bound hC_ne hC_closed hC_conv hAdm hSup hy_lim hy_min hcHat hd

end NecessaryInitCondition

/-! ### Sublevel-Set Failure Criterion -/

section SublevelSetFailure

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Sublevel-set failure criterion for superiorized DSAP: given `xStar ∈ ⋂ i, Cfam i` and
`cHat ∈ ⋂ i, Cfam i`, if the total step-size series is strictly smaller than the distance from
`cHat` to the feasible sublevel set `{c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar}` and `‖y 0 - cHat‖` is
strictly below the necessary initialization threshold, then `y` converges to a feasible point
`yStar ∈ ⋂ i, Cfam i` lying outside `{c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar}`, so `φ xStar < φ yStar`. -/
theorem superiorizedDSAP_exists_limit_gt_of_levelSet_bound {m : ℕ} [NeZero m]
    {Cfam : Fin m → Set X} (hC_ne : ∀ i, (Cfam i).Nonempty)
    (hC_closed : ∀ i, IsClosed (Cfam i)) (hC_conv : ∀ i, Convex ℝ (Cfam i))
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {xStar cHat : X} (hxStar : xStar ∈ ⋂ i, Cfam i) (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hcond1 : (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n) <
      Metric.infDist cHat {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar})
    (hcond2 : ‖y 0 - cHat‖ <
      (Metric.infDist cHat {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar} *
          (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n)⁻¹ - 1) *
        ∑ n ∈ Finset.range (Nseq 0), β 0 n) :
    ∃ yStar ∈ ⋂ i, Cfam i,
      Filter.Tendsto y Filter.atTop (nhds yStar) ∧
        yStar ∉ {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar} ∧ φ xStar < φ yStar := by
  obtain ⟨yStar, hyStar_mem, hy_lim⟩ :=
    hSup.exists_mem_iInter_and_tendsto hC_ne hC_closed hC_conv ⟨xStar, hxStar⟩ hReg hΔ hMstar
  have hy_notMem : yStar ∉ {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar} := fun hyD ↦
    not_le_of_gt hcond2
      (superiorizedDSAP_necessary_init_bound_of_boundedStringPairs hC_ne hC_closed hC_conv hMstar
        hSup hy_lim hyD hcHat hcond1)
  have hlt : φ xStar < φ yStar := by
    by_contra hle
    push Not at hle
    exact hy_notMem ⟨hyStar_mem, hle⟩
  exact ⟨yStar, hyStar_mem, hy_lim, hy_notMem, hlt⟩

/-- Limit-point form of the sublevel-set failure criterion: under the hypotheses of
`superiorizedDSAP_exists_limit_gt_of_levelSet_bound`, any limit `yStar` of `y` belongs to
`⋂ i, Cfam i`, lies outside `{c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar}`, and satisfies
`φ xStar < φ yStar`. -/
theorem superiorizedDSAP_gt_of_tendsto_of_levelSet_bound {m : ℕ} [NeZero m]
    {Cfam : Fin m → Set X} (hC_ne : ∀ i, (Cfam i).Nonempty)
    (hC_closed : ∀ i, IsClosed (Cfam i)) (hC_conv : ∀ i, Convex ℝ (Cfam i))
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {xStar cHat yStar : X} (hxStar : xStar ∈ ⋂ i, Cfam i) (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hcond1 : (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n) <
      Metric.infDist cHat {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar})
    (hcond2 : ‖y 0 - cHat‖ <
      (Metric.infDist cHat {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar} *
          (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n)⁻¹ - 1) *
        ∑ n ∈ Finset.range (Nseq 0), β 0 n)
    (hy_lim : Filter.Tendsto y Filter.atTop (nhds yStar)) :
    yStar ∈ ⋂ i, Cfam i ∧ yStar ∉ {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar} ∧ φ xStar < φ yStar := by
  obtain ⟨y', hy'_mem, hy'_lim, hy'_not, hlt⟩ :=
    superiorizedDSAP_exists_limit_gt_of_levelSet_bound hC_ne hC_closed hC_conv hReg hΔ hMstar hSup
      hxStar hcHat hcond1 hcond2
  have heq : yStar = y' := tendsto_nhds_unique hy_lim hy'_lim
  exact heq ▸ ⟨hy'_mem, hy'_not, hlt⟩

end SublevelSetFailure

/-! ### Same-Initialization Analysis at $k = 0$ and Step-$1$ Repaired Sufficient Condition -/

section SameInitAndStepOne

/-- Canonical unperturbed DSAP orbit starting at `x₀ : X` under dynamic string sets `Ω` and
weights `w`, recursively applying `stringAvgProj Cfam (Ω k) (w k)` at step `k`. -/
noncomputable def dsapOrbit {X : Type*} [PseudoMetricSpace X] [AddCommMonoid X] [Module ℝ X]
    {ι : Type*} (Cfam : ι → Set X) (Ω : ℕ → Finset (List ι)) (w : ℕ → List ι → ℝ) (x₀ : X) :
    ℕ → X
  | 0 => x₀
  | k + 1 => stringAvgProj Cfam (Ω k) (w k) (dsapOrbit Cfam Ω w x₀ k)

/-- Stepwise definitional equation for `dsapOrbit`. -/
theorem dsapOrbit_def {X : Type*} [PseudoMetricSpace X] [AddCommMonoid X] [Module ℝ X]
    {ι : Type*} (Cfam : ι → Set X) (Ω : ℕ → Finset (List ι)) (w : ℕ → List ι → ℝ) (x₀ : X) :
    ∀ k, dsapOrbit Cfam Ω w x₀ k =
      match k with
      | 0 => x₀
      | k + 1 => stringAvgProj Cfam (Ω k) (w k) (dsapOrbit Cfam Ω w x₀ k)
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =]
theorem dsapOrbit_zero {X : Type*} [PseudoMetricSpace X] [AddCommMonoid X] [Module ℝ X]
    {ι : Type*} (Cfam : ι → Set X) (Ω : ℕ → Finset (List ι)) (w : ℕ → List ι → ℝ) (x₀ : X) :
    dsapOrbit Cfam Ω w x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem dsapOrbit_succ {X : Type*} [PseudoMetricSpace X] [AddCommMonoid X] [Module ℝ X]
    {ι : Type*} (Cfam : ι → Set X) (Ω : ℕ → Finset (List ι)) (w : ℕ → List ι → ℝ) (x₀ : X)
    (k : ℕ) :
    dsapOrbit Cfam Ω w x₀ (k + 1) =
      stringAvgProj Cfam (Ω k) (w k) (dsapOrbit Cfam Ω w x₀ k) :=
  rfl

/-- Any sequence `x : ℕ → X` satisfying `x 0 = x₀` and
`∀ k, x (k + 1) = stringAvgProj Cfam (Ω k) (w k) (x k)` coincides with `dsapOrbit Cfam Ω w x₀`. -/
theorem eq_dsapOrbit_of_succ {X : Type*} [PseudoMetricSpace X] [AddCommMonoid X] [Module ℝ X]
    {ι : Type*} {Cfam : ι → Set X} {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ} {x₀ : X}
    {x : ℕ → X} (hx₀ : x 0 = x₀)
    (hx : ∀ k, x (k + 1) = stringAvgProj Cfam (Ω k) (w k) (x k)) :
    x = dsapOrbit Cfam Ω w x₀ := by
  ext k
  induction k with
  | zero => exact hx₀
  | succ k ih => rw [hx k, ih, dsapOrbit_succ]

section HilbertSameInit

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Every unperturbed DSAP sequence with admissible string weights is Fejér-nonexpansive toward
any feasible point `cHat ∈ ⋂ i, Cfam i`: `‖x k - cHat‖ ≤ ‖x 0 - cHat‖` for all `k : ℕ`. -/
theorem dsap_unperturbed_norm_sub_le {ι : Type*} {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i))
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hAdm : ∀ k, IsAdmissibleStringWeights (Ω k) (w k))
    {x : ℕ → X} (hx : ∀ k, x (k + 1) = stringAvgProj Cfam (Ω k) (w k) (x k))
    {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i) (k : ℕ) :
    ‖x k - cHat‖ ≤ ‖x 0 - cHat‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hfix : stringAvgProj Cfam (Ω k) (w k) cHat = cHat :=
      (hAdm k).stringAvgProj_eq_self_of_mem_iInter hcHat
    have hstep : ‖x (k + 1) - cHat‖ ≤ ‖x k - cHat‖ :=
      calc ‖x (k + 1) - cHat‖
          = ‖stringAvgProj Cfam (Ω k) (w k) (x k) -
              stringAvgProj Cfam (Ω k) (w k) cHat‖ := by rw [hx k, hfix]
        _ ≤ ‖x k - cHat‖ :=
            (hAdm k).norm_stringAvgProj_sub_le hC_ne hC_closed hC_conv (x k) cHat
    exact hstep.trans ih

/-- If an unperturbed DSAP sequence with admissible string weights converges to `xStar`, then
`‖xStar - cHat‖ ≤ ‖x 0 - cHat‖` for every `cHat ∈ ⋂ i, Cfam i`. -/
theorem dsap_unperturbed_norm_limit_sub_le {ι : Type*} {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i))
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hAdm : ∀ k, IsAdmissibleStringWeights (Ω k) (w k))
    {x : ℕ → X} (hx : ∀ k, x (k + 1) = stringAvgProj Cfam (Ω k) (w k) (x k))
    {xStar : X} (hx_lim : Filter.Tendsto x Filter.atTop (nhds xStar))
    {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i) :
    ‖xStar - cHat‖ ≤ ‖x 0 - cHat‖ :=
  le_of_tendsto (hx_lim.sub_const cHat).norm <|
    Filter.Eventually.of_forall fun k ↦
      dsap_unperturbed_norm_sub_le hC_ne hC_closed hC_conv hAdm hx hcHat k

/-- When an unperturbed DSAP sequence `x` and a superiorized DSAP trajectory `y` share the same
initialization `x 0 = y 0` and `x` converges to `xStar ∈ ⋂ i, Cfam i`, the `k = 0` sublevel-set
initialization inequality
`‖y 0 - cHat‖ < (Metric.infDist cHat {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar} * B⁻¹ - 1) * B₀` fails for
every `cHat ∈ ⋂ i, Cfam i`. -/
theorem not_levelSet_init_bound_of_unperturbedDSAP_same_init {m : ℕ} {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i))
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hAdm : ∀ k, IsAdmissibleStringWeights (Ω k) (w k))
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {x : ℕ → X} (hx₀ : x 0 = y 0)
    (hx : ∀ k, x (k + 1) = stringAvgProj Cfam (Ω k) (w k) (x k))
    {xStar : X} (hx_lim : Filter.Tendsto x Filter.atTop (nhds xStar))
    (hxStar : xStar ∈ ⋂ i, Cfam i) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i) :
    ¬ (‖y 0 - cHat‖ <
      (Metric.infDist cHat {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar} *
          (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n)⁻¹ - 1) *
        ∑ n ∈ Finset.range (Nseq 0), β 0 n) := by
  have hProc := hSup.isSuperiorizedProcess
  set D : Set X := {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar}
  set d : ℝ := Metric.infDist cHat D
  set B : ℝ := ∑' k, ∑ n ∈ Finset.range (Nseq k), β k n
  set B₀ : ℝ := ∑ n ∈ Finset.range (Nseq 0), β 0 n
  have hd_le_xStar : d ≤ ‖xStar - cHat‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_dist_of_mem ⟨hxStar, le_rfl⟩
  have hxStar_le : ‖xStar - cHat‖ ≤ ‖y 0 - cHat‖ := by
    rw [← hx₀]
    exact dsap_unperturbed_norm_limit_sub_le hC_ne hC_closed hC_conv hAdm hx hx_lim hcHat
  have hd_le : d ≤ ‖y 0 - cHat‖ := hd_le_xStar.trans hxStar_le
  have hB₀_pos : 0 < B₀ := hProc.sum_beta_pos 0
  have hB_pos : 0 < B := hProc.tsum_sum_beta_pos
  have hB₀_le_B : B₀ ≤ B := (hProc.sum_beta_lt_tsum 0).le
  have hratio_le : B⁻¹ * B₀ ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one hB_pos]
    exact hB₀_le_B
  have hmul_le : d * (B⁻¹ * B₀) ≤ d :=
    mul_le_of_le_one_right Metric.infDist_nonneg hratio_le
  have hrhs_lt : (d * B⁻¹ - 1) * B₀ < d := by
    have hexp : (d * B⁻¹ - 1) * B₀ = d * (B⁻¹ * B₀) - B₀ := by ring
    linarith
  exact not_lt.mpr (hrhs_lt.le.trans hd_le)

/-- Joint incompatibility of the `k = 0` sublevel-set conditions when `x` and `y` share the same
initial point `x 0 = y 0` and `x` converges to `xStar ∈ ⋂ i, Cfam i`. -/
theorem not_levelSet_cond_of_unperturbedDSAP_same_init {m : ℕ} {Cfam : Fin m → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i))
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hAdm : ∀ k, IsAdmissibleStringWeights (Ω k) (w k))
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {x : ℕ → X} (hx₀ : x 0 = y 0)
    (hx : ∀ k, x (k + 1) = stringAvgProj Cfam (Ω k) (w k) (x k))
    {xStar : X} (hx_lim : Filter.Tendsto x Filter.atTop (nhds xStar))
    (hxStar : xStar ∈ ⋂ i, Cfam i) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i) :
    ¬ ((∑' k, ∑ n ∈ Finset.range (Nseq k), β k n) <
        Metric.infDist cHat {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar} ∧
      ‖y 0 - cHat‖ <
        (Metric.infDist cHat {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar} *
            (∑' k, ∑ n ∈ Finset.range (Nseq k), β k n)⁻¹ - 1) *
          ∑ n ∈ Finset.range (Nseq 0), β 0 n) :=
  fun h ↦ not_levelSet_init_bound_of_unperturbedDSAP_same_init hC_ne hC_closed hC_conv hAdm hSup
    hx₀ hx hx_lim hxStar hcHat h.2

end HilbertSameInit

section ShiftTrajectory

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Shift invariance of `IsSuperiorizedProcess`: shifting all outer-iteration sequences by `d : ℕ`
produces a valid `IsSuperiorizedProcess` for the shifted operator `fun k ↦ A (k + d)`. -/
theorem IsSuperiorizedProcess.shift {φ : X → ℝ} {A : ℕ → X → X} {N : ℕ} {Nseq : ℕ → ℕ}
    {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (h : IsSuperiorizedProcess φ A N Nseq β yInner s v y) (d : ℕ) :
    IsSuperiorizedProcess φ (fun k ↦ A (k + d)) N (fun k ↦ Nseq (k + d))
      (fun k n ↦ β (k + d) n) (fun k n ↦ yInner (k + d) n)
      (fun k n ↦ s (k + d) n) (fun k n ↦ v (k + d) n) (fun k ↦ y (k + d)) :=
  ⟨fun k ↦ h.1 (k + d),
   fun k n hn ↦ h.2.1 (k + d) n hn,
   h.summable_sum_beta.comp_injective (add_left_injective d),
   fun k ↦ h.yInner_zero (k + d),
   fun k n hn ↦ h.subgrad_mem hn,
   fun k n hn ↦ h.dir_eq hn,
   fun k n hn ↦ h.yInner_succ hn,
   fun k ↦ by simpa [Nat.add_right_comm k 1 d] using h.outer_succ (k + d)⟩

/-- Shift invariance of `IsSuperiorizedDSAP`: shifting all outer-iteration sequences by `d : ℕ`
produces a valid `IsSuperiorizedDSAP` over `(fun k ↦ Ω (k + d), fun k ↦ w (k + d))`. -/
theorem IsSuperiorizedDSAP.shift {ι : Type*} {φ : X → ℝ} {Cfam : ι → Set X}
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ} {N : ℕ} {Nseq : ℕ → ℕ}
    {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (h : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y) (d : ℕ) :
    IsSuperiorizedDSAP φ Cfam (fun k ↦ Ω (k + d)) (fun k ↦ w (k + d)) N
      (fun k ↦ Nseq (k + d)) (fun k n ↦ β (k + d) n) (fun k n ↦ yInner (k + d) n)
      (fun k n ↦ s (k + d) n) (fun k n ↦ v (k + d) n) (fun k ↦ y (k + d)) :=
  h.isSuperiorizedProcess.shift d

end ShiftTrajectory

section StepOneRepaired

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Step-`1` anchored sufficient condition comparing superiorized DSAP against the canonical
unperturbed orbit `dsapOrbit Cfam Ω w (y 0)` from the same initial point `y 0`: if `1 ≤ r`,
`cHat ∈ ⋂ i, Cfam i`, `‖y 1 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 1), β 1 n`, and the tail
series `r * ∑' k, ∑ n ∈ Finset.range (Nseq (k + 1)), β (k + 1) n` is strictly smaller than the
distance from `cHat` to `{c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar}` for the limit `xStar` of
`dsapOrbit Cfam Ω w (y 0)`, then both orbits converge in norm to feasible points `xStar` and
`yStar` satisfying `φ xStar < φ yStar`. -/
theorem superiorizedDSAP_gt_dsapOrbit_of_stepOne {m : ℕ} [NeZero m]
    {Cfam : Fin m → Set X} (hC_ne : ∀ i, (Cfam i).Nonempty)
    (hC_closed : ∀ i, IsClosed (Cfam i)) (hC_conv : ∀ i, Convex ℝ (Cfam i))
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {r : ℝ} (hr : 1 ≤ r) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hy₁ : ‖y 1 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 1), β 1 n)
    (hd : ∀ xStar ∈ ⋂ i, Cfam i,
      Filter.Tendsto (dsapOrbit Cfam Ω w (y 0)) Filter.atTop (nhds xStar) →
        r * (∑' k, ∑ n ∈ Finset.range (Nseq (k + 1)), β (k + 1) n) <
          Metric.infDist cHat {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar}) :
    ∃ xStar ∈ ⋂ i, Cfam i, ∃ yStar ∈ ⋂ i, Cfam i,
      Filter.Tendsto (dsapOrbit Cfam Ω w (y 0)) Filter.atTop (nhds xStar) ∧
        Filter.Tendsto y Filter.atTop (nhds yStar) ∧ φ xStar < φ yStar := by
  obtain ⟨xStar, hxStar_mem, hx_lim⟩ :=
    dsap_tendsto hC_ne hC_closed hC_conv ⟨cHat, hcHat⟩ hReg hΔ hMstar
      (dsapOrbit_succ Cfam Ω w (y 0))
  set D : Set X := {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar}
  have hD_sub : D ⊆ ⋂ i, Cfam i := fun _ hc ↦ hc.1
  have hD_ne : D.Nonempty := ⟨xStar, hxStar_mem, le_rfl⟩
  have hSup1 := hSup.shift 1
  have hMstar1 : ∀ k, (Ω (k + 1), w (k + 1)) ∈ boundedStringPairs (Fin m) Δ qBar :=
    fun k ↦ hMstar (k + 1)
  have hy₁' : ‖(fun k ↦ y (k + 1)) 0 - cHat‖ ≤
      (r - 1) * ∑ n ∈ Finset.range ((fun k ↦ Nseq (k + 1)) 0), (fun k n ↦ β (k + 1) n) 0 n := by
    simpa using hy₁
  obtain ⟨yStar, hyStar_mem, hy1_lim, hy_notMem⟩ :=
    (superiorizedDSAP_exists_limit_and_notMem hC_ne hC_closed hC_conv hReg hD_sub hD_ne hΔ
      hMstar1 hSup1 hr hcHat hy₁').2 (hd xStar hxStar_mem hx_lim)
  have hy_lim : Filter.Tendsto y Filter.atTop (nhds yStar) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hy1_lim
  have hlt : φ xStar < φ yStar := by
    by_contra hle
    push Not at hle
    exact hy_notMem ⟨hyStar_mem, hle⟩
  exact ⟨xStar, hxStar_mem, yStar, hyStar_mem, hx_lim, hy_lim, hlt⟩

/-- Same-initialization repaired sufficient condition anchored at outer step `k = 1` for an
arbitrary unperturbed DSAP sequence `x` satisfying `x 0 = y 0` and
`∀ k, x (k + 1) = stringAvgProj Cfam (Ω k) (w k) (x k)`. -/
theorem superiorizedDSAP_gt_unperturbed_same_init_of_stepOne {m : ℕ} [NeZero m]
    {Cfam : Fin m → Set X} (hC_ne : ∀ i, (Cfam i).Nonempty)
    (hC_closed : ∀ i, IsClosed (Cfam i)) (hC_conv : ∀ i, Convex ℝ (Cfam i))
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List (Fin m))} {w : ℕ → List (Fin m) → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs (Fin m) Δ qBar)
    {φ : X → ℝ} {N : ℕ} {Nseq : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {yInner s v : ℕ → ℕ → X} {y : ℕ → X}
    (hSup : IsSuperiorizedDSAP φ Cfam Ω w N Nseq β yInner s v y)
    {x : ℕ → X} (hx₀ : x 0 = y 0)
    (hx : ∀ k, x (k + 1) = stringAvgProj Cfam (Ω k) (w k) (x k))
    {r : ℝ} (hr : 1 ≤ r) {cHat : X} (hcHat : cHat ∈ ⋂ i, Cfam i)
    (hy₁ : ‖y 1 - cHat‖ ≤ (r - 1) * ∑ n ∈ Finset.range (Nseq 1), β 1 n)
    (hd : ∀ xStar ∈ ⋂ i, Cfam i,
      Filter.Tendsto x Filter.atTop (nhds xStar) →
        r * (∑' k, ∑ n ∈ Finset.range (Nseq (k + 1)), β (k + 1) n) <
          Metric.infDist cHat {c ∈ ⋂ i, Cfam i | φ c ≤ φ xStar}) :
    ∃ xStar ∈ ⋂ i, Cfam i, ∃ yStar ∈ ⋂ i, Cfam i,
      Filter.Tendsto x Filter.atTop (nhds xStar) ∧
        Filter.Tendsto y Filter.atTop (nhds yStar) ∧ φ xStar < φ yStar := by
  have hx_eq : x = dsapOrbit Cfam Ω w (y 0) := eq_dsapOrbit_of_succ hx₀ hx
  rw [hx_eq] at hd ⊢
  exact superiorizedDSAP_gt_dsapOrbit_of_stepOne hC_ne hC_closed hC_conv hReg hΔ hMstar hSup hr
    hcHat hy₁ hd

end StepOneRepaired

end SameInitAndStepOne

end Papers.arxiv_2502_03867
