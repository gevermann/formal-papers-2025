# Irrational Eigenvalues of $D$-Dimensional Cellular Automata (`arXiv:2509.00933`)

Lean 4 formalization of the topological and ergodic spectral theory of $D$-dimensional cellular
automata from Nassima Ait Sadi and Rezki Chemlal, *Irrational eigenvalues of D-Dimensional Cellular
automata* (`arXiv:2509.00933v2`).

## Formalization Notes

All references below are to the compiled LaTeX source
`Some_spectrale_properties_of_D_dimensional_CA.tex`
(`arXiv:2509.00933v2`, using its shared `\newtheorem` numbering across notations, definitions,
theorems, propositions, lemmas, remarks, and corollaries).

### 1. Section 3.1, Proposition 11 (lines 303–369): Global vs. Subsystem Periodic Factor and Boundary Branch Value

- **Source statement and proof**: Proposition 11 (lines 303–305) states that if a cellular
  automaton `(A^{\mathbb{Z}^d}, F)` admits a fully blocking pattern `w` of period `p ≠ 1` such
  that `F^n(w)` is fully blocking for every `n`, then `F` admits a nontrivial periodic factor. The
  proof (lines 325–368) defines `W = \bigcup_{k=m}^{m+p-1} W_k` and constructs a continuous
  surjective factor map `\pi : W \to \mathbb{Z}/p\mathbb{Z}` intertwining `F|_W` with
  `P(x) = (x + 1) \bmod p`, concluding that the restriction `F|_W` admits `(\mathbb{Z}/p\mathbb{Z}, P)`
  as a periodic factor. In addition, the piecewise formulas at lines 348 and 355 write `1` rather
  than `0` on the boundary branch `x \in W_{m+p-1}`.
- **Note**: A global periodic factor `(\mathbb{Z}/p\mathbb{Z}, P)` (`p \ge 2`) on all of
  `A^{\mathbb{Z}^d}` need not exist under the hypotheses of Proposition 11, because `F` may also
  possess a fixed point outside the blocking cycle `W`, whereas `P` is fixed-point-free for
  `p \ge 2`. On the last cycle step `W_{m+p-1}`, `\pi(x) = p - 1` maps under `+1 \pmod p` to `0`,
  not `1`.
- **Lean counterexample**: `Papers.arxiv_2509_00933.counterexample_global_periodicFactor` (in
  `TopologicalResults.lean`) considers the surjective radius-`0` cellular automaton `F_counter d`
  over `Fin 3` acting pointwise by `swap12` (`0 ↦ 0`, `1 ↔ 2`), together with the unit-box pattern
  `counterPattern d` (constant `1`). Every pattern is fully blocking for `F_counter d`,
  `counterPattern d` has minimal blocking period `(0, 2)`, yet `fun _ ↦ 0` is a fixed point, so
  `F_counter d` has no global topological factor onto `(ZMod p, zmodSucc p)` for any `p ≥ 2`
  (`not_isTopologicalFactor_F_counter`).
- **Amended formalization**: `Papers.arxiv_2509_00933.exists_periodicFactor_of_fullyBlocking`
  proves the subsystem statement on the nonempty clopen forward-invariant blocking cycle
  `blockingCycle F k w m p`, with `blockingCycleMap_last_step` verifying the boundary value `0` on
  `W_{m+p-1}`.

### 2. Section 3.2, Definition 13 (lines 412–413): Arithmetic-Progression Equality vs. Eventual Periodicity

- **Source statement**: Line 412 writes
  `Q_n = \{x \in A^{\mathbb{Z}^d} : \exists m, p \in \mathbb{N}, \forall i \in \mathbb{N}, F^{m+ip}(x)_{[-n,n]^d} = F^m(x)_{[-n,n]^d}\}`,
  and line 413 equates this set with
  `\{x \in A^{\mathbb{Z}^d} : (F^t(x)_{[-n,n]^d})_{t \in \mathbb{N}} \text{ is eventually periodic}\}`
  (and similarly line 416 for `Q_n(k)`).
- **Note**: Even when `p > 0`, equality of the central block along a single arithmetic
  progression `m + i p` does not imply that the full sequence `t ↦ F^t(x)_{[-n,n]^d}` is
  eventually periodic (it leaves all residue classes other than `m \bmod p` unconstrained).
- **Lean counterexample**:
  `Papers.arxiv_2509_00933.pointwiseProgression_ne_periodicTraceSet_counterexample` (in
  `BlockingSpectral.lean`) constructs, for the surjective 1D left shift over `Fin 2`, a configuration
  equal to `1` on `{2k^2 + 1 : k ∈ ℕ}` and `0` elsewhere; it satisfies the line-412 condition at
  `n = 0` with `m = 0, p = 2`, yet its central trace is not eventually periodic
  (`x ∉ periodicTraceSet F 0`).
- **Resolution**: `periodicTraceSet` and `periodicTraceSetBounded` formalize the intended
  eventually periodic trace condition of line 413
  (`∃ m p, 0 < p ∧ ∀ t ≥ m, ∀ v ∈ symBox d n, F^[t + p] x v = F^[t] x v`).

### 3. Section 3.2, Proof of Lemma 14 (lines 478–482; reused in Proposition 17, lines 566–575): Uniform Preperiod on `Q_n(k)`

- **Source proof step**: After defining `Q_n(k)` as the set of configurations in `Q_n` with period
  bounded by `k`, lines 478–482 claim that for fixed `k` all configurations in `Q_n(k)` share a
  common period `p` starting at time `k`:
  `\forall x \in Q_n(k), \forall N \in \mathbb{N}, F^k(x)_{[-n,n]^d} = F^{k+Np}(x)_{[-n,n]^d}`.
  The same step is invoked in the proof of Proposition 17 (line 567).
- **Note**: Bounding the eventual period by `k` places no upper bound on the preperiod `m`
  at which periodicity begins.
- **Lean counterexample**:
  `Papers.arxiv_2509_00933.boundedPeriod_unboundedPreperiod_counterexample` (in
  `BlockingSpectral.lean`) shows that for the surjective 1D left shift over `Fin 2` and every
  `k ≥ 1`, the configuration `Function.update 0 (fun _ ↦ k) 1` belongs to `Q_0(k)` (period `1`,
  preperiod `k + 1`), yet for every `p > 0`, `F^[k + p] x 0 = 0 ≠ 1 = F^[k] x 0`.
- **Amended proof**: The statements of Lemma 14
  (`not_irrational_of_forall_measure_periodicTraceSet_eq_one`) and Proposition 17
  (`not_irrational_of_measure_equicontinuityPts_pos` and its unconditional strengthening
  `not_irrational_of_measure_equicontinuityPts_pos_unconditional`) hold unconditionally and are
  proved without bounding preperiods via Koopman `L²` Cesàro averaging and Lusin cylinder
  approximation (`ae_eq_zero_on_of_subset_periodicTraceSet`).

### 4. Section 3.2, Proposition 19 (lines 585–613): Overlapping Shell `τ(w, n)` and Higher-Dimensional Scope

- **Source proof step (lines 593–600)**: To obtain a positive-measure subset of `Q_n` from a fully
  blocking pattern `w`, the proof defines `\tau(w, n)` by placing `w` at every lattice coordinate
  `i \in \mathbb{Z}^d` with `n \le \|i\| \le n + r` and asserts `\mu(\tau(w, n)) > 0`.
- **Discrepancy in shell construction**: Translates of `w` placed at adjacent integer sites
  `\|i\| = n` and `\|i\| = n + 1` overlap whenever `w` has side length at least `2`, which makes
  `\tau(w, n)` empty for non-constant patterns.
- **Lean counterexample**: `Papers.arxiv_2509_00933.overlappingShell_empty_counterexample` (in
  `BlockingSpectral.lean`) verifies that for the surjective radius-`1` identity cellular automaton
  over `Fin 2` and the fully blocking pattern `w = (0, 1)` of width `2`, requiring `x ∈ [w]_i` for
  all `i` with `n ≤ ‖i‖ ≤ n + 1` yields the empty set for every `n : ℕ`.
- **Higher-dimensional intersection step (lines 587–588 vs. lines 611–612)**: Replacing the
  overlapping shell with the disjoint-block protective collar `blockingShellCylinder` recovers
  `0 < \mu(Q_n)` for all `n` in every dimension `d`
  (`measure_periodicTraceSet_pos_of_fullyBlocking`). In dimension `d ≤ 1`, shift ergodicity yields
  `\mu(Q_n) = 1` for every `n`, establishing Proposition 19 unconditionally
  (`not_irrational_of_fullyBlocking_of_dim_le_one`, `not_irrational_of_fullyBlocking_dim_one`).
  In arbitrary dimension `d`, the proof at line 612 concludes only under non-vanishing of the
  eigenfunction on `\bigcap_{n \in \mathbb{N}} Q_n` (while `∀ n, 0 < \mu(Q_n)` alone does not imply
  `0 < \mu(\bigcap_n Q_n)`, which by shift ergodicity takes values in `{0, 1}`,
  `measure_iInter_periodicTraceSet_eq_zero_or_one`). We formalize the repaired general-dimension
  results in `not_irrational_of_measure_iInter_periodicTraceSet_pos_unconditional`,
  `not_irrational_of_measure_iInter_periodicTraceSet_ne_zero`, and
  `not_irrational_of_measure_iInter_periodicTraceSet_pos`.

## Source & Attribution

- **Title**: *Irrational eigenvalues of D-Dimensional Cellular automata*
- **Author(s)**: Nassima Ait Sadi, Rezki Chemlal
- **Copyright**: Copyright © 2025 Nassima Ait Sadi, Rezki Chemlal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00933 (`arXiv:2509.00933v2`, submitted 2025-08-31, updated 2025-09-03); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2509_00933`, are re-exported by
`Papers/arxiv_2509_00933.lean`, and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

- **Unconditionally proved results**:
  - Section 2 topological and symbolic foundations: metric `caDist`, compactness, total
    disconnectedness, Baire and perfectness properties, Curtis–Hedlund–Lyndon characterization,
    Kůrka's 1D classification (Theorem 5), Burkhead's higher-dimensional blocking theorem
    (Theorem 6), Hedlund's measure-preservation characterization (`MeasurePreserving ↔ Surjective`),
    and Gilman's 1D measurable equicontinuity classification (Proposition 9).
  - Section 3.1: absence of topological irrational eigenvalues in arbitrary dimension
    (Proposition 12).
  - Section 3.2: measurability and invariance of periodic trace sets `Q_n`, `Q_n(k)`
    (Definition 13), Lemma 14 (`∀ n, μ(Q_n) = 1 → ¬ Irrational α`), Remark 15 separation witness
    (`xorCA`), Proposition 16 (surjective equicontinuous automata satisfy `∃ p > 0, F^[p] = id` and
    have no irrational measurable eigenvalues), Proposition 17 and Corollary 18 (together with the
    stronger unconditional obstruction `0 < μ(equicontinuityPts F) → ¬ Irrational α` matching the
    Abstract via a shift-ergodicity zero–one law).
- **Scoped / amended results** (documented in `## Formalization Notes` with compiling
  counterexamples):
  - **Proposition 11 (Section 3.1)**: the global periodic-factor claim is refuted by `F_counter`
    (`counterexample_global_periodicFactor`); the amended theorem constructs the nontrivial cyclic
    factor `(ZMod p, +1)` on the clopen forward-invariant blocking cycle subsystem `W`
    (`exists_periodicFactor_of_fullyBlocking`).
  - **Proposition 19 (Section 3.2)**: proved unconditionally for dimension `d ≤ 1`
    (`not_irrational_of_fullyBlocking_of_dim_le_one`, `not_irrational_of_fullyBlocking_dim_one`).
    In arbitrary dimension `d`, disjoint-block protective collars yield `0 < μ(Q_n)` for all `n`
    (`measure_periodicTraceSet_pos_of_fullyBlocking`), and shift ergodicity yields the spectral
    obstruction whenever `0 < μ(⋂ n, Q_n)` (`not_irrational_of_measure_iInter_periodicTraceSet_pos_unconditional`,
    `not_irrational_of_measure_iInter_periodicTraceSet_ne_zero`,
    `not_irrational_of_measure_iInter_periodicTraceSet_pos`). The unconditional higher-dimensional (`d ≥ 2`)
    spectral claim without `0 < μ(⋂ n, Q_n)` is not established by the source proof and remains
    outside the unconditional scope.

## Module Structure

| Module | Source section (`Some_spectrale_properties_of_D_dimensional_CA.tex`) | Key declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Section 2 (Notation 1, Defs. 2–4, 7–8; Sec. 2.2–2.3) | `latticeNorm`, `symBox`, `rectBox`, `patternCylinder`, `caDist`, `caMetricSpace`, `caOfLocalRule`, `IsCellularAutomaton`, `IsBlockingPattern`, `IsFullyBlockingPattern`, `equicontinuityPts`, `IsAlmostEquicontinuousCA`, `IsSensitiveCA`, `IsTopologicalFactor`, `uniformBernoulliMeasure`, `IsTopologicalEigenvalue`, `IsMeasurableEigenvalue`, `bernoulliEqClass`, `IsMuEquicontinuousPt`, `IsAlmostExpansive`, `GilmanClass` |
| `TopologyDynamics.lean` | Section 2 (Def. 2, Def. 3, Defs. 4) | `compactSpace_config`, `totallyDisconnectedSpace_config`, `baireSpace_config`, `perfectSpace_config`, `isCellularAutomaton_iff_exists_caOfLocalRule`, `caOfLocalRule_iterate_eq_of_wall`, `dense_isSpatiallyPeriodic`, `isEventuallyPeriodic_of_isSpatiallyPeriodic`, `eventuallyPeriodic_trace_of_equicontinuityPt` |
| `BlockingTheorems.lean` | Section 2.1 (Theorems 5–6) & Sec. 3.2 collar geometry | `exists_blockingPattern_of_not_isSensitiveCA`, `kurka_tfae`, `isAlmostEquicontinuousCA_of_exists_fullyBlockingPattern`, `blockingShellCylinder`, `eventuallyPeriodic_trace_of_mem_blockingShellCylinder` |
| `TopologicalResults.lean` | Section 3.1 (Def. 10, Propositions 11–12) | `blockingIteratePattern`, `HasMinimalBlockingPeriod`, `blockingCycle`, `blockingCycleMap`, `exists_periodicFactor_of_fullyBlocking`, `counterexample_global_periodicFactor`, `not_isTopologicalEigenvalue_of_irrational` |
| `HedlundTheorem.lean` | Introduction & Section 2.3 (Hedlund's theorem) | `uniformBernoulliMeasure_cylinder`, `isOpenPosMeasure_uniformBernoulliMeasure`, `IsCellularAutomaton.isPreinjective_of_surjective`, `natCard_preimage_caBoxMap_eq_of_isPreinjective`, `hedlund_measurePreserving_iff_surjective` |
| `GilmanClassification.lean` | Section 2.3.1 (Proposition 9) | `isStronglyMixing_shift_uniformBernoulli`, `ergodic_shift_uniformBernoulli`, `ae_tendsto_symCylinder1D_density_of_mem`, `ae_isMuEquicontinuousPt_of_not_isAlmostExpansive`, `gilman_classification_existsUnique`, `inGilmanClass_id_classA`, `inGilmanClass_shift_classC` |
| `ErgodicResults.lean` | Abstract, Intro & Section 3.2 (Def. 13, Lemma 14, Remark 15, Propositions 16–17, Corollary 18) | `periodicTraceSet`, `periodicTraceSetBounded`, `ae_eq_zero_on_of_subset_periodicTraceSet`, `not_irrational_of_forall_measure_periodicTraceSet_eq_one`, `xorCA`, `remark1_separation_witness`, `exists_iterate_eq_id_of_surjective_isEquicontinuousCA`, `not_irrational_of_surjective_isEquicontinuousCA`, `measure_equicontinuityPts_eq_zero_or_one`, `not_irrational_of_measure_equicontinuityPts_pos_unconditional`, `not_irrational_of_measure_equicontinuityPts_pos`, `ae_eq_zero_or_rational_of_patternCylinder_subset_equicontinuityPts` |
| `BlockingSpectral.lean` | Section 3.2 (Proposition 19 & formalization notes witnesses) | `blockingShellCylinder_subset_periodicTraceSet`, `measure_blockingShellCylinder_pos`, `measure_periodicTraceSet_pos_of_fullyBlocking`, `preimage_shift_iInter_periodicTraceSet_eq`, `measure_iInter_periodicTraceSet_eq_zero_or_one`, `not_irrational_of_fullyBlocking_dim_one`, `not_irrational_of_fullyBlocking_of_dim_le_one`, `not_irrational_of_measure_iInter_periodicTraceSet_pos_unconditional`, `not_irrational_of_measure_iInter_periodicTraceSet_ne_zero`, `not_irrational_of_measure_iInter_periodicTraceSet_pos`, `boundedPeriod_unboundedPreperiod_counterexample`, `overlappingShell_empty_counterexample`, `pointwiseProgression_ne_periodicTraceSet_counterexample` |
| `HighDimAutomaton.lean` | Section 3.2 (Proposition 19 higher-dimensional witness) | `Step4`, `stepVec`, `Alpha5`, `F5`, `w5`, `isCellularAutomaton_F5`, `surjective_F5`, `isFullyBlockingPattern_w5`, `measure_periodicTraceSet_pos_F5`, `assemble5`, `measurePreserving_assemble5`, `bitIter5`, `linCoeff5`, `layerCoeff5`, `good5`, `measure_bit_periodicTraceSet_eq_zero_of_mem_good5` |
