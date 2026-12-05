module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Jesse Chan, Akil Narayan,
   "Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures",
   arXiv:2510.14916 (v3), https://arxiv.org/abs/2510.14916v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14916.GivensStreamingPruning
public import Papers.arxiv_2510_14916.ScspStabilitySetup

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# GSCSP Measure Operator and SCSP Stability Trace Constants

This module defines the measure-level Givens-QR streaming Carathéodory–Steinitz pruning operator
`gscspMeasure`, proves its equivalence with `scspMeasure` and permutation invariance under
`SCSPAssumptions`, and constructs the Appendix A trace constants ($\epsilon_j$, $N_j$, $C_j$,
$S_p$, $\underline{u}$, $\kappa$, $\delta_0$, $C$) required for `thm:muM-perturbation`.

## Main declarations

* `gscspMeasure`, `gscspMeasure_def`, `gscspMeasure_eq_scspMeasure_of_unique`,
  `gscspMeasure_eq_scspMeasure`, `gscspMeasure_comp_perm`: measure-level `GSCSP` operator,
  equivalence with `scspMeasure`, and permutation invariance under `SCSPAssumptions`.
* `scspStepCokernelPair`, `scspStepCokernelPair_spec`: canonical minimal-ratio cokernel vector and
  pruning index at step `j < M - N`.
* `scspGapEps`, `scspRatioN`, `scspGeomConst`, `scspTerminalIdx`, `scspMinOutputWeight`,
  `scspKappa`, `scspStabilityRadius`, `scspStabilityLipConst`: unperturbed step gaps
  $\epsilon_j$, cokernel ratios $N_j$, geometric factors $C_j$, terminal support $S_p$, minimum
  output weight $\underline{u}$, condition parameter $\kappa$, stability radius $\delta_0 > 0$,
  and Lipschitz constant $C > 0$.

## Source correspondence

* `contents.tex` (`arXiv:2510.14916`, lines 291, 379–388):
  `gscspMeasure`, `gscspMeasure_eq_scspMeasure`.
* `appendix.tex` (`arXiv:2510.14916`, lines 6–55, 160):
  `scspGapEps`, `scspRatioN`, `scspGeomConst`, `scspTerminalIdx`, `scspMinOutputWeight`,
  `invNormalizedNorm_scspTerminalIdx_pos`, `scspKappa`, `scspStabilityRadius`,
  `scspStabilityLipConst`.
-/

public section

open MeasureTheory InnerProductSpace
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2510_14916

/-! ### 1. Measure-Level GSCSP Operator and Permutation Invariance -/

section GSCSPMeasureOperator

/-- Measure-level Givens-QR streaming Carathéodory–Steinitz pruning operator
$\mathrm{GSCSP}(\mu, V, \Sigma)$ using `k = 1` and `minNormSigSelect` (`contents.tex:386`). -/
noncomputable def gscspMeasure {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    Measure X :=
  discreteMeasure x
    (gscspAlgorithm (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm w).2

/-- Definitional unfolding of `gscspMeasure`. -/
theorem gscspMeasure_def {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    gscspMeasure v x perm w = discreteMeasure x
      (gscspAlgorithm (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm w).2 := by
  rfl

/-- Every measure produced by `gscspMeasure` is finite. -/
instance isFiniteMeasure_gscspMeasure {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    IsFiniteMeasure (gscspMeasure v x perm w) := by
  rw [gscspMeasure_def]; infer_instance

/-- Every measure produced by `gscspMeasure` on positive weights is finitely supported. -/
theorem isFinitelySupportedMeasure_gscspMeasure {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (perm : Equiv.Perm (Fin M))
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    IsFinitelySupportedMeasure (gscspMeasure v x perm w) := by
  rw [gscspMeasure_def]; classical
  have hspec := gscspAlgorithm_spec (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm hw
  refine isFinitelySupportedMeasure_discreteMeasure x fun m ↦ ?_
  by_cases hm : m ∈ (gscspAlgorithm (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm w).1
  · exact (hspec.2.1 m hm).le
  · rw [hspec.2.2.1 m hm]

/-- Measure-level equivalence `gscspMeasure = scspMeasure` under step-wise rank-`N` active
submatrices and unique minimizers (`contents.tex:292-295, 386`). -/
theorem gscspMeasure_eq_scspMeasure_of_unique {X : Type*} [MeasurableSpace X] {M N : ℕ}
    (v : Fin N → X → ℝ) (x : Fin M → X) (perm : Equiv.Perm (Fin M))
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (hunique : ∀ j : ℕ, j < M - N → let V := vandermondeMatrix v x
      let st := scspStateAt V minNormSigSelect 1 perm w j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
        (V.submatrix idx id).rank = N ∧ ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
          (V.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
          ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
            st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i|) :
    gscspMeasure v x perm w = scspMeasure v x perm w := by
  rw [gscspMeasure_def, scspMeasure_def,
    (gscspAlgorithm_eq_scspAlgorithm (vandermondeMatrix v x) perm hw hunique).2.2.1]

/-- Measure-level equivalence `gscspMeasure = scspMeasure` under `SCSPAssumptions`
(`contents.tex:386`). -/
theorem gscspMeasure_eq_scspMeasure {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) :
    gscspMeasure v x perm w = scspMeasure v x perm w :=
  gscspMeasure_eq_scspMeasure_of_unique v x perm hA.weights_pos fun j hj hlen ↦ by
    have hnodup := (scspInvariant_iff.mp (scspLoop_invariant (vandermondeMatrix v x)
      minNormSigSelect (le_refl 1) perm hA.weights_pos j)).1
    exact ⟨(hA.chebyshev.rank_submatrix_eq
      ((List.nodup_iff_injective_get.mp hnodup).comp (Fin.cast_injective _))
      (Nat.le_succ N)).1, hA.unique_minimizer j hj hlen⟩

/-- Permutation invariance of `gscspMeasure` under `SCSPAssumptions`. -/
theorem gscspMeasure_comp_perm {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) :
    gscspMeasure v (x ∘ perm) (Equiv.refl (Fin M)) (w ∘ perm) = gscspMeasure v x perm w := by
  rw [gscspMeasure_eq_scspMeasure hA.comp_perm, gscspMeasure_eq_scspMeasure hA,
    scspMeasure_comp_perm hA]

end GSCSPMeasureOperator

/-! ### 2. Unperturbed Trace Constants and Stability Thresholds -/

section UnperturbedConstants

/-- Injectivity of the active-index embedding at step `j` under `SCSPAssumptions`. -/
theorem scspActiveIdx_injective {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (j : ℕ) {K : ℕ}
    (hlen : (scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j).active.length = K) :
    Function.Injective
      ((scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j).active.get ∘
        Fin.cast hlen.symm) :=
  (List.nodup_iff_injective_get.mp (scspInvariant_iff.mp (scspLoop_invariant
    (vandermondeMatrix v x) minNormSigSelect (le_refl 1) perm hA.weights_pos j)).1).comp
    (Fin.cast_injective _)

/-- Canonical minimal-ratio cokernel vector and pruning index `(n₀, m₀)` at step `j < M - N`
of unperturbed `SCSP` under `SCSPAssumptions` (`appendix.tex:6-19`). -/
noncomputable def scspStepCokernelPair {X : Type*} [MeasurableSpace X] {μX : Measure X}
    {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (j : ℕ) (hj : j < M - N) :
    (Fin (N + 1) → ℝ) × Fin (N + 1) :=
  let hlen := (hA.exact_steps.2.2.1 j hj).1
  let h := hA.unique_minimizer j hj hlen
  ⟨h.choose, h.choose_spec.choose⟩

/-- Defining properties of `scspStepCokernelPair hA j hj` (`appendix.tex:16-29`). -/
theorem scspStepCokernelPair_spec {X : Type*} [MeasurableSpace X] {μX : Measure X}
    {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (j : ℕ) (hj : j < M - N) :
    let st := scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j
    let hlen := (hA.exact_steps.2.2.1 j hj).1
    let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
    let n₀ := (scspStepCokernelPair hA j hj).1
    let m₀ := (scspStepCokernelPair hA j hj).2
    n₀ ≠ 0 ∧ ((vandermondeMatrix v x).submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧
      (∀ q : Fin (N + 1), n₀ q ≠ 0) ∧
      ∀ i : Fin (N + 1), i ≠ m₀ →
        st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i| := by
  have hlen := (hA.exact_steps.2.2.1 j hj).1
  have hspec := (hA.unique_minimizer j hj hlen).choose_spec.choose_spec
  have hnz : ∀ q : Fin (N + 1), (scspStepCokernelPair hA j hj).1 q ≠ 0 :=
    hA.chebyshev.ker_transpose_entry_ne_zero (scspActiveIdx_injective hA j hlen) hspec.1 hspec.2.1
  exact ⟨hspec.1, hspec.2.1, hnz, fun i hi ↦ hspec.2.2.2 i hi (hnz i)⟩

/-- Scaled optimality gap $\epsilon_j > 0$ at step $j < M - N$ of unperturbed `SCSP`
(`appendix.tex:23`). -/
noncomputable def scspGapEps {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (j : ℕ) (hj : j < M - N) : ℝ :=
  let st := scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j
  let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast (hA.exact_steps.2.2.1 j hj).1.symm
  let n₀ := (scspStepCokernelPair hA j hj).1
  let m₀ := (scspStepCokernelPair hA j hj).2
  have hne : (Finset.univ.erase m₀).Nonempty := by
    have hcard : 1 ≤ (Finset.univ.erase m₀ : Finset (Fin (N + 1))).card := by
      have hdim := hA.dim_pos
      rw [Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_fin]; omega
    exact Finset.card_pos.mp hcard
  (Finset.univ.erase m₀).inf' hne fun k ↦
    st.wCurr (idx k) - |n₀ k / n₀ m₀| * st.wCurr (idx m₀)

/-- Definitional unfolding of `scspGapEps`. -/
theorem scspGapEps_def {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (j : ℕ) (hj : j < M - N) :
    let st := scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j
    let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast (hA.exact_steps.2.2.1 j hj).1.symm
    let n₀ := (scspStepCokernelPair hA j hj).1
    let m₀ := (scspStepCokernelPair hA j hj).2
    scspGapEps hA j hj = (Finset.univ.erase m₀).inf' (by
      refine Finset.card_pos.mp ?_; have := hA.dim_pos
      rw [Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_fin]; omega)
      fun k ↦ st.wCurr (idx k) - |n₀ k / n₀ m₀| * st.wCurr (idx m₀) := by
  rfl

/-- Strict positivity `0 < scspGapEps hA j hj` (`appendix.tex:23-29`). -/
theorem scspGapEps_pos {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (j : ℕ) (hj : j < M - N) :
    0 < scspGapEps hA j hj := by
  rw [scspGapEps_def, Finset.lt_inf'_iff]
  intro k hk
  obtain ⟨_, _, hnz, hlt⟩ := scspStepCokernelPair_spec hA j hj
  have hne : k ≠ (scspStepCokernelPair hA j hj).2 := (Finset.mem_erase.mp hk).1
  have hrm : 0 < |(scspStepCokernelPair hA j hj).1 (scspStepCokernelPair hA j hj).2| :=
    abs_pos.mpr (hnz _)
  have hrk : 0 < |(scspStepCokernelPair hA j hj).1 k| := abs_pos.mpr (hnz k)
  have hlt_k := hlt k hne
  rw [div_lt_div_iff₀ hrm hrk] at hlt_k
  rw [abs_div, div_mul_eq_mul_div, sub_pos, div_lt_iff₀ hrm]
  linarith

/-- Each gap bound `scspGapEps hA j hj ≤ w_{j,k} - |n_{j,k}/n_{j,m_j}| w_{j,m_j}` for
`k ≠ m_j`. -/
theorem scspGapEps_le {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (j : ℕ) (hj : j < M - N)
    {k : Fin (N + 1)} (hk : k ≠ (scspStepCokernelPair hA j hj).2) :
    let st := scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j
    let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast (hA.exact_steps.2.2.1 j hj).1.symm
    let n₀ := (scspStepCokernelPair hA j hj).1
    let m₀ := (scspStepCokernelPair hA j hj).2
    scspGapEps hA j hj ≤ st.wCurr (idx k) - |n₀ k / n₀ m₀| * st.wCurr (idx m₀) :=
  Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)

/-- Cokernel $\ell_1$-to-pivot ratio $N_j = \|\mathbf{n}_j\|_1 / |n_{j,m_j}| \geq 1$ at step
$j < M - N$ (`appendix.tex:23`). -/
noncomputable def scspRatioN {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (j : ℕ) (hj : j < M - N) : ℝ :=
  let n₀ := (scspStepCokernelPair hA j hj).1
  let m₀ := (scspStepCokernelPair hA j hj).2
  (∑ k : Fin (N + 1), |n₀ k|) / |n₀ m₀|

/-- Definitional unfolding of `scspRatioN`. -/
theorem scspRatioN_def {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (j : ℕ) (hj : j < M - N) :
    scspRatioN hA j hj =
      (∑ k : Fin (N + 1), |(scspStepCokernelPair hA j hj).1 k|) /
        |(scspStepCokernelPair hA j hj).1 (scspStepCokernelPair hA j hj).2| := by
  rfl

/-- Lower bound `1 ≤ scspRatioN hA j hj`. -/
theorem one_le_scspRatioN {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (j : ℕ) (hj : j < M - N) :
    1 ≤ scspRatioN hA j hj := by
  rw [scspRatioN_def]
  let n₀ := (scspStepCokernelPair hA j hj).1
  let m₀ := (scspStepCokernelPair hA j hj).2
  have hm : 0 < |n₀ m₀| := abs_pos.mpr ((scspStepCokernelPair_spec hA j hj).2.2.1 m₀)
  refine (one_le_div hm).mpr ?_
  exact Finset.single_le_sum (f := fun k : Fin (N + 1) ↦ |n₀ k|)
    (fun k _ ↦ abs_nonneg (n₀ k)) (Finset.mem_univ m₀)

/-- Geometrically growing Phase-1 constants $C_0 = 1$, $C_{j+1} = (1 + N_j) C_j + 1$
(`appendix.tex:30-32`, `0`-indexed). -/
noncomputable def scspGeomConst {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) : ℕ → ℝ :=
  Nat.rec 1 fun j prev ↦
    if hj : j < M - N then (1 + scspRatioN hA j hj) * prev + 1 else prev

/-- Base case $C_0 = 1$ for `scspGeomConst`. -/
@[simp]
theorem scspGeomConst_zero {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) : scspGeomConst hA 0 = 1 := by
  dsimp [scspGeomConst]

/-- Recursive step relation $C_{j+1} = (1 + N_j) C_j + 1$ for $j < M - N$. -/
theorem scspGeomConst_succ_of_lt {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) {j : ℕ} (hj : j < M - N) :
    scspGeomConst hA (j + 1) = (1 + scspRatioN hA j hj) * scspGeomConst hA j + 1 := by
  dsimp [scspGeomConst]
  split_ifs; rfl

/-- Lower bound $1 \leq C_j$ for all $j$. -/
theorem one_le_scspGeomConst {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (j : ℕ) : 1 ≤ scspGeomConst hA j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < M - N
    · rw [scspGeomConst_succ_of_lt hA hj]
      nlinarith [one_le_scspRatioN hA j hj]
    · dsimp [scspGeomConst]; split_ifs; exact ih

/-- Terminal size-$N$ support index embedding $S_p : \mathrm{Fin}\, N \to \mathrm{Fin}\, M$
(`contents.tex:357`, `appendix.tex:9, 39`). -/
noncomputable def scspTerminalIdx {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) : Fin N → Fin M :=
  (scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w (M - N)).active.get ∘
    Fin.cast hA.exact_steps.2.2.2.2.symm

/-- Definitional unfolding of `scspTerminalIdx`. -/
theorem scspTerminalIdx_def {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) :
    scspTerminalIdx hA =
      (scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w (M - N)).active.get ∘
        Fin.cast hA.exact_steps.2.2.2.2.symm := by
  rfl

/-- Injectivity of `scspTerminalIdx`. -/
theorem scspTerminalIdx_injective {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) : Function.Injective (scspTerminalIdx hA) :=
  scspActiveIdx_injective hA (M - N) hA.exact_steps.2.2.2.2

/-- Minimum unperturbed output weight $\underline{u} = \min_{\ell \in [N]} u_\ell > 0$
(`appendix.tex:37`). -/
noncomputable def scspMinOutputWeight {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) : ℝ :=
  let _ : Nonempty (Fin N) := ⟨⟨0, hA.dim_pos⟩⟩
  let stEnd := scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w (M - N)
  Finset.univ.inf' Finset.univ_nonempty fun l ↦ stEnd.wCurr (scspTerminalIdx hA l)

/-- Definitional unfolding of `scspMinOutputWeight`. -/
theorem scspMinOutputWeight_def {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) :
    let _ : Nonempty (Fin N) := ⟨⟨0, hA.dim_pos⟩⟩
    scspMinOutputWeight hA = Finset.univ.inf' Finset.univ_nonempty fun l ↦
      (scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w (M - N)).wCurr
        (scspTerminalIdx hA l) := by
  rfl

/-- Strict positivity `0 < scspMinOutputWeight hA`. -/
theorem scspMinOutputWeight_pos {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) : 0 < scspMinOutputWeight hA := by
  have : Nonempty (Fin N) := ⟨⟨0, hA.dim_pos⟩⟩
  rw [scspMinOutputWeight_def, Finset.lt_inf'_iff]
  intro l _
  have hpos := (scspInvariant_iff.mp (scspLoop_invariant (vandermondeMatrix v x)
    minNormSigSelect (le_refl 1) perm hA.weights_pos (M - N))).2.2.2.2.1
  exact hpos _ (List.get_mem _ _)

/-- Each terminal output weight satisfies `scspMinOutputWeight hA ≤ u_l`. -/
theorem scspMinOutputWeight_le {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (l : Fin N) :
    scspMinOutputWeight hA ≤
      (scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w (M - N)).wCurr
        (scspTerminalIdx hA l) := by
  have : Nonempty (Fin N) := ⟨⟨0, hA.dim_pos⟩⟩
  rw [scspMinOutputWeight_def]
  exact Finset.inf'_le _ (Finset.mem_univ l)

/-- Strict positivity of $\|\mathbf{U}^{-1}\|_2$ on the nonsingular $N \times N$ terminal
submatrix (`appendix.tex:41-45`). -/
theorem invNormalizedNorm_scspTerminalIdx_pos {X : Type*} [MeasurableSpace X] {μX : Measure X}
    {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) :
    0 < invNormalizedNorm μX v (x ∘ scspTerminalIdx hA) := by
  let z := x ∘ scspTerminalIdx hA
  have hdet : (vandermondeMatrix v z).det ≠ 0 := by
    rw [show vandermondeMatrix v z = (vandermondeMatrix v x).submatrix (scspTerminalIdx hA) id from
      by ext i q; simp [z]]
    exact hA.chebyshev.det_ne_zero (scspTerminalIdx_injective hA)
  let U := normalizedBasisSubmatrix μX v z
  have hU_unit := isUnit_normalizedBasisSubmatrix μX v z hdet hA.basis_l1_pos
  let e₀ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single ⟨0, hA.dim_pos⟩ 1)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  let T := (U⁻¹).toEuclideanLin.toContinuousLinearMap
  have hTe₀_ne : T e₀ ≠ 0 := fun h0 ↦ by
    have hmul : U *ᵥ (U⁻¹ *ᵥ e₀.ofLp) = 0 := by
      have hof : U⁻¹ *ᵥ e₀.ofLp = 0 := by simpa [T, e₀] using congrArg WithLp.ofLp h0
      rw [hof, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U
      ((Matrix.isUnit_iff_isUnit_det _).mp hU_unit), Matrix.one_mulVec] at hmul
    have h1 := congrFun hmul ⟨0, hA.dim_pos⟩
    simp [e₀] at h1
  have hpos : 0 < ‖T e₀‖ := norm_pos_iff.mpr hTe₀_ne
  have hle : ‖T e₀‖ ≤ ‖T‖ * ‖e₀‖ := T.le_opNorm e₀
  rw [he₀_norm, mul_one] at hle
  rw [invNormalizedNorm_def]
  exact lt_of_lt_of_le hpos hle

/-- Condition-number abbreviation $\kappa = \frac{\sqrt{N} \|\mathbf{U}^{-1}\|_2}{\tau}$
(`appendix.tex:44-46`, `\eqref{eq:kappa-def}`). -/
noncomputable def scspKappa {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (τ : ℝ) : ℝ :=
  Real.sqrt N * invNormalizedNorm μX v (x ∘ scspTerminalIdx hA) / τ

/-- Definitional unfolding of `scspKappa`. -/
theorem scspKappa_def {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (τ : ℝ) :
    scspKappa hA τ = Real.sqrt N * invNormalizedNorm μX v (x ∘ scspTerminalIdx hA) / τ := by
  rfl

/-- Strict positivity `0 < scspKappa hA τ` for `0 < τ`. -/
theorem scspKappa_pos {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) {τ : ℝ} (hτ : 0 < τ) :
    0 < scspKappa hA τ := by
  rw [scspKappa_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hA.dim_pos
  exact div_pos (mul_pos (Real.sqrt_pos.mpr hNpos) (invNormalizedNorm_scspTerminalIdx_pos hA)) hτ

/-- Stability radius $\delta_0 = \min_{d \in [5]} \delta_d > 0$ (`appendix.tex:48-55`), with
$\delta_3 = \underline{u} / (12 \kappa |\mu_M|)$ and
$\delta_4 = \underline{u} / (6 |\mu_M| C_{M-N})$. -/
noncomputable def scspStabilityRadius {X : Type*} [MeasurableSpace X] {μX : Measure X}
    {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (τ : ℝ) : ℝ :=
  let muNorm := tvNorm (discreteMeasure x w)
  let nuNorm := tvNorm (scspMeasure v x perm w)
  let uBar := scspMinOutputWeight hA
  let invU := invNormalizedNorm μX v (x ∘ scspTerminalIdx hA)
  let Cend := scspGeomConst hA (M - N)
  let delta1 : ℝ := 1 / 3
  let delta2 : ℝ := if hMN : N < M then
    let _ : Nonempty (Fin (M - N)) := ⟨⟨0, Nat.sub_pos_of_lt hMN⟩⟩
    (1 / (3 * muNorm)) * (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (M - N) ↦
      scspGapEps hA j.1 j.2 / scspGeomConst hA (j.1 + 1)) else 1
  let delta3 : ℝ := (uBar * τ) / (12 * Real.sqrt N * muNorm * invU)
  let delta4 : ℝ := uBar / (6 * muNorm * Cend)
  let delta5 : ℝ := nuNorm / (6 * muNorm * (Cend + (N : ℝ) ^ (3 / 2 : ℝ) * invU / τ))
  min delta1 (min delta2 (min delta3 (min delta4 delta5)))

/-- Definitional unfolding of `scspStabilityRadius`. -/
theorem scspStabilityRadius_def {X : Type*} [MeasurableSpace X] {μX : Measure X}
    {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (τ : ℝ) :
    let muNorm := tvNorm (discreteMeasure x w)
    let nuNorm := tvNorm (scspMeasure v x perm w)
    let uBar := scspMinOutputWeight hA
    let invU := invNormalizedNorm μX v (x ∘ scspTerminalIdx hA)
    let Cend := scspGeomConst hA (M - N)
    let delta2 : ℝ := if hMN : N < M then
      let _ : Nonempty (Fin (M - N)) := ⟨⟨0, Nat.sub_pos_of_lt hMN⟩⟩
      (1 / (3 * muNorm)) * (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (M - N) ↦
        scspGapEps hA j.1 j.2 / scspGeomConst hA (j.1 + 1)) else 1
    scspStabilityRadius hA τ = min (1 / 3) (min delta2 (min
      ((uBar * τ) / (12 * Real.sqrt N * muNorm * invU))
      (min (uBar / (6 * muNorm * Cend))
        (nuNorm / (6 * muNorm * (Cend + (N : ℝ) ^ (3 / 2 : ℝ) * invU / τ)))))) := by
  rfl

/-- Lipschitz constant $C = \frac{2|\mu_M|}{|\nu|} \left[C_{M-N} +
\frac{N^{3/2}}{\tau}\|\mathbf{U}^{-1}\|_2\right] \geq 0$ from `thm:muM-perturbation`
(`appendix.tex:160`). -/
noncomputable def scspStabilityLipConst {X : Type*} [MeasurableSpace X] {μX : Measure X}
    {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (τ : ℝ) : ℝ :=
  let muNorm := tvNorm (discreteMeasure x w)
  let nuNorm := tvNorm (scspMeasure v x perm w)
  let invU := invNormalizedNorm μX v (x ∘ scspTerminalIdx hA)
  (2 * muNorm / nuNorm) * (scspGeomConst hA (M - N) + (N : ℝ) ^ (3 / 2 : ℝ) * invU / τ)

/-- Definitional unfolding of `scspStabilityLipConst`. -/
theorem scspStabilityLipConst_def {X : Type*} [MeasurableSpace X] {μX : Measure X}
    {M N : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) (τ : ℝ) :
    scspStabilityLipConst hA τ =
      (2 * tvNorm (discreteMeasure x w) / tvNorm (scspMeasure v x perm w)) *
        (scspGeomConst hA (M - N) +
          (N : ℝ) ^ (3 / 2 : ℝ) * invNormalizedNorm μX v (x ∘ scspTerminalIdx hA) / τ) := by
  rfl

/-- Strict positivity `0 < scspStabilityRadius hA τ` for `0 < τ`. -/
theorem scspStabilityRadius_pos {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) {τ : ℝ} (hτ : 0 < τ) :
    0 < scspStabilityRadius hA τ := by
  rw [scspStabilityRadius_def]
  have hmu := hA.tvNorm_pos
  have hnu := hA.tvNorm_scspMeasure_pos
  have hu := scspMinOutputWeight_pos hA
  have hinv := invNormalizedNorm_scspTerminalIdx_pos hA
  have hC := one_le_scspGeomConst hA (M - N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hA.dim_pos
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hrpow : (0 : ℝ) < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  refine lt_min (by norm_num) (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))
  · split_ifs with hMN
    · refine mul_pos (div_pos one_pos (by positivity)) ?_
      rw [Finset.lt_inf'_iff]; intro j _
      exact div_pos (scspGapEps_pos hA j.1 j.2)
        (lt_of_lt_of_le zero_lt_one (one_le_scspGeomConst hA _))
    · exact one_pos
  · exact div_pos (mul_pos hu hτ) (by positivity)
  · exact div_pos hu (by positivity)
  · exact div_pos hnu (mul_pos (by positivity) (by positivity))

/-- Positivity `0 < scspStabilityLipConst hA τ` for `0 < τ`. -/
theorem scspStabilityLipConst_pos {X : Type*} [MeasurableSpace X] {μX : Measure X} {M N : ℕ}
    {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) {τ : ℝ} (hτ : 0 < τ) :
    0 < scspStabilityLipConst hA τ := by
  rw [scspStabilityLipConst_def]
  have hmu := hA.tvNorm_pos
  have hnu := hA.tvNorm_scspMeasure_pos
  have hinv := invNormalizedNorm_scspTerminalIdx_pos hA
  have hC := one_le_scspGeomConst hA (M - N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hA.dim_pos
  have hrpow : (0 : ℝ) < (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  exact mul_pos (div_pos (by positivity) hnu) (by positivity)

end UnperturbedConstants

end Papers.arxiv_2510_14916
