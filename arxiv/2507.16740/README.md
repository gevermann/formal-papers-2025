# Slow convergence of Birkhoff ergodic averages

Lean 4 formalization of Valery V. Ryzhikov, *"Slow convergence of Birkhoff ergodic averages"*
(`arXiv:2507.16740v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Overview

For an ergodic automorphism $T$ of a standard (countably separated, atomless) probability space
$(X, \mu)$, any non-negative integrable function $f_0 \in L^1(X, \mu)$ with $\int f_0\,d\mu > 0$,
any sequence $a_k > 0$ with $\sum_{k=0}^\infty a_k < \infty$, and any scale sequence
$M_k \to +\infty$, Ryzhikov constructs strictly increasing scales $N_k > M_k$ and a measurable set
$C \subseteq X$ of measure arbitrarily close to $1$ such that the modified observable
$f = f_0 \mathbf{1}_C$ exhibits arbitrarily slow convergence in probability along $(N_k)$:
$$\mu\!\left(\left\{x \in X : \left|A(x, N_k, f) - \int_X f\,d\mu\right| > a_k\right\}\right)
  \longrightarrow 1 \quad (k \to \infty).$$
The paper (bilingual English Sections 1–2 and Russian mirror Sections 3–4 in `e00slow.tex`) proves
this result both for ergodic $\mathbb{Z}$-actions (**Theorem 1**, Section 1 / Russian Section 3)
with 1-indexed averages $A(x, N, f) = N^{-1} \sum_{i=1}^N f(T^i x)$ and for ergodic essentially
free $\mathbb{Z}^n$-actions (**Theorem 2**, Section 2 / Russian Section 4) with cubic averages
$A(x, N, f) = N^{-n} \sum_{z \in Q_N} f(T^z x)$ over $Q_N = \{1, \dots, N\}^n$.

## Module Map

- `Papers/arxiv_2507_16740/Defs.lean` (`Papers.arxiv_2507_16740.Defs`):
  - `zBirkhoffAverage` (`_def`, `_apply`, `_zero_left`, `_zero`, `_add`, `_sub`, `_smul`, `_const`,
    `_nonneg`, `abs_zBirkhoffAverage_le`): 1-indexed Birkhoff ergodic average
    $N^{-1} \sum_{i=1}^N f(T^i x)$.
  - `zBirkhoffAverage_eq_birkhoffAverage_apply`, `zBirkhoffAverage_eq_birkhoffAverage_comp`:
    identities relating `zBirkhoffAverage` to Mathlib's 0-indexed `birkhoffAverage`.
  - `equivFinOneVAdd`, `zBirkhoffAverage_eq_cubeErgodicAverage_one`: bridge between 1-indexed
    single-map averages and 1-dimensional cubic ergodic averages `MeasureTheory.cubeErgodicAverage 1`.
  - `cubeOrbitBoundary` (`_def`, `mem_cubeOrbitBoundary_iff`, `measurableSet_cubeOrbitBoundary`,
    `cubeOrbitBoundary_mono`): $Q_N$-orbit boundary of a tower $E$.
  - `cubeErgodicAverage_indicator_compl_eq_of_notMem_cubeOrbitBoundary`,
    `cubeErgodicAverage_indicator_iInter_compl_dichotomy`: single-step and multi-step trajectory
    dichotomies outside the $Q_{N_k}$-orbit boundaries.
- `Papers/arxiv_2507_16740/TowerSlowdown.lean` (`Papers.arxiv_2507_16740.TowerSlowdown`):
  - `aestronglyMeasurable_cubeErgodicAverage`, `integrable_cubeErgodicAverage`,
    `integral_cubeErgodicAverage`: measurability, integrability, and spatial-integral invariance of
    `MeasureTheory.cubeErgodicAverage`.
  - `tendsto_measureReal_cubeErgodicAverage_sub_lt`, `exists_gt_measureReal_cubeErgodicAverage_sub_lt`:
    convergence in probability of cubic Birkhoff averages from pointwise ergodic convergence.
  - `measureReal_cubeOrbitBoundary_tower_le`, `tendsto_tower_boundary_bound`: upper bound
    $((h + N)/h)^n - ((h - N)/h)^n$ on the $Q_N$-orbit boundary measure of a height-$h$ Rokhlin
    cube tower.
  - `exists_height_tower_integral_indicator_compl_sub_lt`, `integral_sub_integral_indicator_compl_gt`:
    von Neumann mean-ergodic decorrelation $\int_{X \setminus E} g\,d\mu \approx (1 - \varepsilon)\int_X g\,d\mu$
    on the complement of a sufficiently tall Rokhlin cube tower.
  - `exists_single_step_slowdown_tower`, `measureReal_single_step_deviation_gt`: single-step
    Rokhlin tower slowdown construction and deviation estimate.
- `Papers/arxiv_2507_16740/MultiStepSlowdown.lean` (`Papers.arxiv_2507_16740.MultiStepSlowdown`):
  - `tendsto_tsum_nat_add_zero`, `measureReal_iUnion_le_tsum`,
    `tendsto_integral_indicator_iInter_lt`: tail series convergence, real-measure countable
    subadditivity, and dominated convergence of stage truncation integrals.
  - `exists_multi_step_slowdown_towers`: inductive multi-step construction of strictly increasing
    scales $N_k > M_k$ and Rokhlin cube towers $E_k$ of measure $\varepsilon_k$.
  - `exists_slow_convergence_cubeErgodicAverage_indicator`,
    `exists_slow_convergence_cubeErgodicAverage`,
    `exists_slow_convergence_cubeErgodicAverage_l1` (**Theorem 2**): slow convergence of cubic
    Birkhoff averages for essentially free ergodic $\mathbb{Z}^n$-actions (`Fin n → ℤ`, $n \ge 1$),
    in indicator-of-$f_0$ and literal $L^1$ forms.
- `Papers/arxiv_2507_16740/MainResults.lean` (`Papers.arxiv_2507_16740.MainResults`):
  - `ergodic_measure_iterate_eq_self_zero`, `ergodic_isAperiodic_of_isAtomless`: automatic
    aperiodicity of ergodic transformations on countably separated atomless probability spaces.
  - `equivFinOneAddAction`, `measurePreserving_equivFinOneVAdd`,
    `measure_fixedPts_equivFinOneVAdd_zero`: induced essentially free ergodic `Fin 1 → ℤ` action of
    an ergodic measurable equivalence `T : X ≃ᵐ X`.
  - `exists_slow_convergence_zBirkhoffAverage_indicator`,
    `exists_slow_convergence_zBirkhoffAverage`,
    `exists_slow_convergence_birkhoffAverage_indicator`,
    `exists_slow_convergence_birkhoffAverage` (**Theorem 1**): slow convergence of 1-indexed
    (`zBirkhoffAverage`) and 0-indexed (`birkhoffAverage`) Birkhoff averages for ergodic
    $\mathbb{Z}$-actions.
  - `exists_slow_convergence_irrationalRotation_witness`,
    `exists_slow_convergence_cubeErgodicAverage_two_witness`,
    `not_exists_slow_convergence_dirac_unit`: intended-domain non-vacuity witnesses on
    `AddCircle (1 : ℝ)` for Theorem 1 (irrational rotation by $\sqrt{2}$) and Theorem 2 ($n = 2$,
    free ergodic $\mathbb{Z}^2$-action generated by $\sqrt{2}$ and $\sqrt{3}$), plus atomic
    sharpness witness on `Unit`.

## Source Correspondence

| Source Location (`e00slow.tex`) | Mathematical Content | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Sec. 1, l. 31 (Sec. 3, l. 101) | 1-indexed Birkhoff average $A(x, N, f) = N^{-1} \sum_{i=1}^N f(T^i x)$ | `zBirkhoffAverage`, `zBirkhoffAverage_eq_birkhoffAverage_apply`, `zBirkhoffAverage_eq_cubeErgodicAverage_one` | `Defs.lean` |
| Sec. 1, l. 42 & 64 (Sec. 3, l. 115 & 137) | Birkhoff concentration in probability at scale $N_k$ | `tendsto_measureReal_cubeErgodicAverage_sub_lt`, `exists_gt_measureReal_cubeErgodicAverage_sub_lt` | `TowerSlowdown.lean` |
| Sec. 1, l. 44–57 (Sec. 3, l. 116–129) | Rokhlin tower $E_k$, almost-invariance, and von Neumann decorrelation on $C_k = X \setminus E_k$ | `measureReal_cubeOrbitBoundary_tower_le`, `exists_height_tower_integral_indicator_compl_sub_lt`, `cubeErgodicAverage_indicator_compl_eq_of_notMem_cubeOrbitBoundary` | `Defs.lean`, `TowerSlowdown.lean` |
| Sec. 1, l. 58–69 (Sec. 3, l. 130–142) | Single-step slowdown estimate on $f_1 = f_0 \mathbf{1}_{C_1}$ | `exists_single_step_slowdown_tower`, `measureReal_single_step_deviation_gt` | `TowerSlowdown.lean` |
| Sec. 1, l. 68–74 (Sec. 3, l. 141–147) | Multi-step inductive slowdown construction on $C = X \setminus \bigcup_k E_k$ | `cubeErgodicAverage_indicator_iInter_compl_dichotomy`, `tendsto_integral_indicator_iInter_lt`, `exists_multi_step_slowdown_towers` | `Defs.lean`, `MultiStepSlowdown.lean` |
| **Theorem 1**, Sec. 1, l. 77–82 (Sec. 3, l. 150–155) | Slow convergence of Birkhoff averages for ergodic $\mathbb{Z}$-actions | `exists_slow_convergence_zBirkhoffAverage_indicator`, `exists_slow_convergence_zBirkhoffAverage`, `exists_slow_convergence_birkhoffAverage_indicator`, `exists_slow_convergence_birkhoffAverage` | `MainResults.lean` |
| Sec. 2, l. 86 & 93–96 (Sec. 4, l. 159 & 166–169) | Cubic averages over $Q_N = \{1, \dots, N\}^n$ and $\mathbb{Z}^n$-Rokhlin cube towers | `MeasureTheory.cubeBox`, `MeasureTheory.cubeErgodicAverage`, `MeasureTheory.exists_rokhlin_cube_tower_measure_eq` | `PaperLib.Dynamics.Ergodic.CubeRokhlinTower` |
| **Theorem 2**, Sec. 2, l. 89–93 (Sec. 4, l. 162–166) | Slow convergence of cubic Birkhoff averages for ergodic $\mathbb{Z}^n$-actions | `exists_slow_convergence_cubeErgodicAverage_indicator`, `exists_slow_convergence_cubeErgodicAverage`, `exists_slow_convergence_cubeErgodicAverage_l1` | `MultiStepSlowdown.lean` |

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Slow convergence of Birkhoff ergodic averages*
- **Author(s)**: Valery V. Ryzhikov
- **Copyright**: Copyright © 2025 Valery V. Ryzhikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16740 (`arXiv:2507.16740v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.
