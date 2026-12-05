module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongzhang Li, M. Kanat Camlibel,
   "Data-driven Synchronization for Network Systems with Noiseless Data", arXiv:2512.06136 (v1),
   https://arxiv.org/abs/2512.06136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06136.Defs
public import Papers.arxiv_2512_06136.NetworkDynamics
public import Papers.arxiv_2512_06136.ModelSync
public import Papers.arxiv_2512_06136.RiccatiSync
public import Papers.arxiv_2512_06136.ExampleTopology

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Closed-Loop Dynamics and Trajectory Behavior of the Illustrative Network

This module formalizes the closed-loop synchronization certification and trajectory behavior for
the four-agent illustrative example in Section 4 of Yongzhang Li and M. Kanat Camlibel,
*Data-driven Synchronization for Network Systems with Noiseless Data* (`arXiv:2512.06136v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical
`Matrix.IsSchurStable`, `isSchurStable_of_posDef_stein`, and
`isSynchronized_iff_forall_isSchurStable`.

## Main declarations

- `Papers.«arxiv-2512.06136».minNonSyncEigenvalue_exampleC`,
  `Papers.«arxiv-2512.06136».maxNonSyncEigenvalue_exampleC`: extremal non-synchronization
  eigenvalues $\lambda_{\min} = 1$ and $\lambda_{\max} = 4$ of `exampleC`.
- `Papers.«arxiv-2512.06136».exampleK`: synchronizing feedback gain $K \in \mathbb{R}^{2 \times 3}$.
- `Papers.«arxiv-2512.06136».isSchurStable_exampleATrue_add_smul_exampleK`,
  `Papers.«arxiv-2512.06136».isSynchronized_exampleATrue`: Stein discrete-time Lyapunov Schur
  certificates for $\lambda \in \{1, 3, 4\}$ and closed-loop synchronization of
  `(exampleATrue, exampleBTrue, exampleC)` under `exampleK`.
- `Papers.«arxiv-2512.06136».exampleInitState`,
  `Papers.«arxiv-2512.06136».tendsto_diff_exampleInitState`,
  `Papers.«arxiv-2512.06136».tendsto_agentState_two_exampleInitState`,
  `Papers.«arxiv-2512.06136».not_tendsto_zero_agentState_exampleInitState`: trajectory
  synchronization to consensus value $3 / 4$ on the third coordinate without stabilization to $0$.

## Source correspondence

- Extremal eigenvalues of $C$ (`ifacconf.tex`, lines 424 and 521–528):
  `minNonSyncEigenvalue_exampleC`, `maxNonSyncEigenvalue_exampleC`.
- Feedback gain $K$, modal Schur stability, and closed-loop synchronization (`ifacconf.tex`,
  Eq. `\label{eq:Ch1_ex_gain}`, lines 521–529): `exampleK`,
  `isSchurStable_exampleATrue_add_smul_exampleK`, `isSynchronized_exampleATrue`.
- Initial network state and synchronization without stabilization (`ifacconf.tex`, lines 530–550):
  `exampleInitState`, `tendsto_diff_exampleInitState`,
  `tendsto_agentState_two_exampleInitState`, `not_tendsto_zero_agentState_exampleInitState`.

## Formalization notes

None.
-/

public section

open Filter
open scoped Topology Matrix

namespace Papers.arxiv_2512_06136

/-! ### Extremal Non-Synchronization Eigenvalues and Feedback Gain -/

/-- Smallest non-synchronization eigenvalue $\lambda_{\min} = 1$ of `exampleC`. -/
theorem minNonSyncEigenvalue_exampleC : minNonSyncEigenvalue exampleC 0 = 1 := by
  apply le_antisymm
  · exact (isInterconnectionTopology_exampleC.isLeast_minNonSyncEigenvalue (by decide)).2
      (by rw [spectrum_exampleC_diff_zero]; simp)
  · have hmem := (isInterconnectionTopology_exampleC.isLeast_minNonSyncEigenvalue (by decide)).1
    rw [spectrum_exampleC_diff_zero] at hmem
    rcases hmem with h | h | h
    · linarith
    · linarith
    · linarith [Set.mem_singleton_iff.mp h]

/-- Largest non-synchronization eigenvalue $\lambda_{\max} = 4$ of `exampleC`. -/
theorem maxNonSyncEigenvalue_exampleC : maxNonSyncEigenvalue exampleC 0 = 4 := by
  apply le_antisymm
  · have hmem :=
      (isInterconnectionTopology_exampleC.isGreatest_maxNonSyncEigenvalue (by decide)).1
    rw [spectrum_exampleC_diff_zero] at hmem
    rcases hmem with h | h | h
    · linarith
    · linarith
    · linarith [Set.mem_singleton_iff.mp h]
  · exact (isInterconnectionTopology_exampleC.isGreatest_maxNonSyncEigenvalue (by decide)).2
      (by rw [spectrum_exampleC_diff_zero]; simp)

/-- Synchronizing state-feedback gain $K \in \mathbb{R}^{2 \times 3}$ designed from measured data
in the illustrative example. -/
noncomputable def exampleK : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1 / 12, 1 / 2, 41 / 36], ![-1 / 12, -1 / 2, -41 / 36]]

/-- Definitional formula for `exampleK`. -/
theorem exampleK_def :
    exampleK = Matrix.of ![![1 / 12, 1 / 2, 41 / 36], ![-1 / 12, -1 / 2, -41 / 36]] := by
  rfl

/-- Entrywise evaluation of `exampleK`. -/
@[simp, grind =]
theorem exampleK_apply (i : Fin 2) (j : Fin 3) :
    exampleK i j =
      (![![1 / 12, 1 / 2, 41 / 36], ![-1 / 12, -1 / 2, -41 / 36]] : Fin 2 → Fin 3 → ℝ) i j := by
  rfl

/-! ### Closed-Loop Modal Schur Certificates and Network Synchronization -/

-- Sylvester-minor positive-definiteness criterion for symmetric 3 × 3 real matrices via
-- completing the square.
private lemma posDef_fin3_of_minors {P : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : P.IsSymm)
    (hd₁ : 0 < P 0 0)
    (hd₂ : 0 < P 0 0 * P 1 1 - P 0 1 ^ 2)
    (hd₃ : 0 < P 0 0 * (P 1 1 * P 2 2 - P 1 2 ^ 2) -
      P 0 1 * (P 0 1 * P 2 2 - P 1 2 * P 0 2) +
      P 0 2 * (P 0 1 * P 1 2 - P 1 1 * P 0 2)) :
    P.PosDef := by
  have hH : P.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  rw [star_trivial]
  have h10 : P 1 0 = P 0 1 := congrFun (congrFun hsymm.eq 0) 1
  have h20 : P 2 0 = P 0 2 := congrFun (congrFun hsymm.eq 0) 2
  have h21 : P 2 1 = P 1 2 := congrFun (congrFun hsymm.eq 1) 2
  set d₁ : ℝ := P 0 0 with hd₁_def
  set d₂ : ℝ := P 0 0 * P 1 1 - P 0 1 ^ 2 with hd₂_def
  set d₃ : ℝ := P 0 0 * (P 1 1 * P 2 2 - P 1 2 ^ 2) -
    P 0 1 * (P 0 1 * P 2 2 - P 1 2 * P 0 2) +
    P 0 2 * (P 0 1 * P 1 2 - P 1 1 * P 0 2) with hd₃_def
  set q₀ : ℝ := d₁ * x 0 + P 0 1 * x 1 + P 0 2 * x 2 with hq₀_def
  set q₁ : ℝ := d₂ * x 1 + (d₁ * P 1 2 - P 0 1 * P 0 2) * x 2 with hq₁_def
  have hquad :
      (d₁ * d₂) * (x ⬝ᵥ (P *ᵥ x)) = d₂ * q₀ ^ 2 + q₁ ^ 2 + (d₁ * d₃) * (x 2) ^ 2 := by
    simp only [hd₁_def, hd₂_def, hd₃_def, hq₀_def, hq₁_def, dotProduct, Matrix.mulVec,
      Fin.sum_univ_three, h10, h20, h21]
    ring
  have hd12 : 0 < d₁ * d₂ := mul_pos hd₁ hd₂
  have hd13 : 0 < d₁ * d₃ := mul_pos hd₁ hd₃
  by_contra! hle
  have hprod_le : (d₁ * d₂) * (x ⬝ᵥ (P *ᵥ x)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hd12.le hle
  rw [hquad] at hprod_le
  have hsq1 : 0 ≤ d₂ * q₀ ^ 2 := mul_nonneg hd₂.le (sq_nonneg q₀)
  have hsq2 : 0 ≤ q₁ ^ 2 := sq_nonneg q₁
  have hsq3 : 0 ≤ (d₁ * d₃) * (x 2) ^ 2 := mul_nonneg hd13.le (sq_nonneg (x 2))
  have hterm3 : (d₁ * d₃) * (x 2) ^ 2 = 0 := by linarith
  have hx2 : x 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm3).resolve_left hd13.ne')
  have hterm2 : q₁ ^ 2 = 0 := by linarith
  have hq₁_zero : q₁ = 0 := sq_eq_zero_iff.mp hterm2
  rw [hq₁_def, hx2, mul_zero, add_zero] at hq₁_zero
  have hx1 : x 1 = 0 := (mul_eq_zero.mp hq₁_zero).resolve_left hd₂.ne'
  have hterm1 : d₂ * q₀ ^ 2 = 0 := by linarith
  have hq₀_zero : q₀ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm1).resolve_left hd₂.ne')
  rw [hq₀_def, hx1, hx2, mul_zero, mul_zero, add_zero, add_zero] at hq₀_zero
  have hx0 : x 0 = 0 := (mul_eq_zero.mp hq₀_zero).resolve_left hd₁.ne'
  apply hx
  ext j
  fin_cases j
  · exact hx0
  · exact hx1
  · exact hx2

/-- Every modal closed-loop matrix $A_{\mathrm{true}} + \lambda_i B_{\mathrm{true}} K$ for
$i \in \{0, 1, 2\}$ ($\lambda_i \in \{1, 3, 4\}$) is Schur stable, certified via exact
integer-scaled Stein discrete-time Lyapunov matrices. -/
theorem isSchurStable_exampleATrue_add_smul_exampleK (i : Fin 3) :
    (exampleATrue + exampleEig i • (exampleBTrue * exampleK)).IsSchurStable := by
  fin_cases i
  · change (exampleATrue + exampleEig 0 • (exampleBTrue * exampleK)).IsSchurStable
    let P₁ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of
        ![![157146, 567267, 814479],
          ![567267, 2852926, 4818706],
          ![814479, 4818706, 10405510]]
    have hP₁ : P₁.PosDef := by
      refine posDef_fin3_of_minors ?_ (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
      ext r s
      fin_cases r <;> fin_cases s <;> simp [P₁]
    have hStein₁ :
        P₁ - (exampleATrue + exampleEig 0 • (exampleBTrue * exampleK))ᵀ * P₁ *
          (exampleATrue + exampleEig 0 • (exampleBTrue * exampleK)) =
          (16056 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [P₁, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
    refine isSchurStable_of_posDef_stein hP₁ ?_
    rw [hStein₁]
    exact Matrix.PosDef.one.smul (by norm_num)
  · change (exampleATrue + exampleEig 1 • (exampleBTrue * exampleK)).IsSchurStable
    let P₂ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of
        ![![51234, 116619, 148911],
          ![116619, 402286, 554410],
          ![148911, 554410, 822022]]
    have hP₂ : P₂.PosDef := by
      refine posDef_fin3_of_minors ?_ (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [P₂])
      ext r s
      fin_cases r <;> fin_cases s <;> simp [P₂]
    have hStein₂ :
        P₂ - (exampleATrue + exampleEig 1 • (exampleBTrue * exampleK))ᵀ * P₂ *
          (exampleATrue + exampleEig 1 • (exampleBTrue * exampleK)) =
          (8928 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [P₂, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
    refine isSchurStable_of_posDef_stein hP₂ ?_
    rw [hStein₂]
    exact Matrix.PosDef.one.smul (by norm_num)
  · change (exampleATrue + exampleEig 2 • (exampleBTrue * exampleK)).IsSchurStable
    let P₃ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of
        ![![1887, 4551, 6090],
          ![4551, 16624, 24310],
          ![6090, 24310, 38395]]
    have hP₃ : P₃.PosDef := by
      refine posDef_fin3_of_minors ?_ (by norm_num [P₃]) (by norm_num [P₃]) (by norm_num [P₃])
      ext r s
      fin_cases r <;> fin_cases s <;> simp [P₃]
    have hStein₃ :
        P₃ - (exampleATrue + exampleEig 2 • (exampleBTrue * exampleK))ᵀ * P₃ *
          (exampleATrue + exampleEig 2 • (exampleBTrue * exampleK)) =
          (315 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [P₃, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
    refine isSchurStable_of_posDef_stein hP₃ ?_
    rw [hStein₃]
    exact Matrix.PosDef.one.smul (by norm_num)

/-- The illustrative four-agent network `(exampleATrue, exampleBTrue, exampleC)` is synchronized by
the feedback gain `exampleK`. -/
theorem isSynchronized_exampleATrue :
    IsSynchronized exampleATrue exampleBTrue exampleC exampleK := by
  rw [isSynchronized_iff_forall_isSchurStable isInterconnectionTopology_exampleC,
    ← range_exampleEig]
  rintro _ ⟨i, rfl⟩
  exact isSchurStable_exampleATrue_add_smul_exampleK i

/-! ### Synchronization Without Stabilization From the Simulation Initial State -/

/-- Stacked twelve-dimensional initial state
$\begin{bmatrix} 3 & 5 & 2 & 3 & 4 & 0 & -2 & 4 & -2 & 5 & -4 & 3 \end{bmatrix}^\top$ of the
four-agent illustrative network simulation. -/
def exampleInitState : (Fin 4 × Fin 3) → ℝ :=
  fun ir ↦
    (![![3, 5, 2], ![3, 4, 0], ![-2, 4, -2], ![5, -4, 3]] : Fin 4 → Fin 3 → ℝ) ir.1 ir.2

/-- Definitional formula for `exampleInitState`. -/
theorem exampleInitState_def :
    exampleInitState = fun ir : Fin 4 × Fin 3 ↦
      (![![3, 5, 2], ![3, 4, 0], ![-2, 4, -2], ![5, -4, 3]] : Fin 4 → Fin 3 → ℝ) ir.1 ir.2 := by
  rfl

/-- Entrywise evaluation of `exampleInitState`. -/
@[simp, grind =]
theorem exampleInitState_apply (ir : Fin 4 × Fin 3) :
    exampleInitState ir =
      (![![3, 5, 2], ![3, 4, 0], ![-2, 4, -2], ![5, -4, 3]] : Fin 4 → Fin 3 → ℝ) ir.1 ir.2 := by
  rfl

/-- Agent-level initial state vectors `(![3, 5, 2], ![3, 4, 0], ![-2, 4, -2], ![5, -4, 3])`
extracted from `exampleInitState`. -/
@[simp, grind =]
theorem agentState_exampleInitState (i : Fin 4) :
    agentState exampleInitState i =
      (![![3, 5, 2], ![3, 4, 0], ![-2, 4, -2], ![5, -4, 3]] : Fin 4 → Fin 3 → ℝ) i := by
  ext r
  simp

/-- From `exampleInitState`, the state difference $x_i(k) - x_j(k)$ between every pair of agents
$i, j \in \{0, 1, 2, 3\}$ converges to $0$ as $k \to \infty$. -/
theorem tendsto_diff_exampleInitState (i j : Fin 4) :
    Tendsto (fun k : ℕ ↦
      agentState
        ((networkMatrix exampleATrue exampleBTrue exampleC exampleK ^ k) *ᵥ exampleInitState) i -
      agentState
        ((networkMatrix exampleATrue exampleBTrue exampleC exampleK ^ k) *ᵥ exampleInitState) j)
      atTop (𝓝 0) :=
  (isSynchronized_iff_forall_pow.mp isSynchronized_exampleATrue) exampleInitState i j

private lemma sum_agentState_two_exampleInitState (k : ℕ) :
    (∑ l : Fin 4,
      agentState
        ((networkMatrix exampleATrue exampleBTrue exampleC exampleK ^ k) *ᵥ
          exampleInitState) l 2) = 3 := by
  let M := networkMatrix exampleATrue exampleBTrue exampleC exampleK
  let x : ℕ → (Fin 4 × Fin 3) → ℝ := fun t ↦ (M ^ t) *ᵥ exampleInitState
  change (∑ l : Fin 4, agentState (x k) l 2) = 3
  induction k with
  | zero =>
    simp [x, Fin.sum_univ_four]
  | succ t ih =>
    have hstep : x (t + 1) = M *ᵥ x t := by
      simp [x, pow_succ', Matrix.mulVec_mulVec]
    have hagent := networkMatrix_step_iff.mp hstep
    have hcol_sum : ∀ j : Fin 4, ∑ l : Fin 4, exampleC l j = 0 := by
      intro j
      fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num
    have hcoupling_sum :
        (∑ l : Fin 4,
          exampleBTrue *ᵥ (exampleK *ᵥ ∑ j : Fin 4, exampleC l j • agentState (x t) j)) = 0 := by
      rw [← Matrix.mulVec_sum, ← Matrix.mulVec_sum]
      have hinner : (∑ l : Fin 4, ∑ j : Fin 4, exampleC l j • agentState (x t) j) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← Finset.sum_smul, hcol_sum j, zero_smul]
      rw [hinner, Matrix.mulVec_zero, Matrix.mulVec_zero]
    have hsum_vec :
        (∑ l : Fin 4, agentState (x (t + 1)) l) =
          ∑ l : Fin 4, exampleATrue *ᵥ agentState (x t) l := by
      have hcongr :
          (∑ l : Fin 4, agentState (x (t + 1)) l) =
            (∑ l : Fin 4, exampleATrue *ᵥ agentState (x t) l) +
              ∑ l : Fin 4,
                exampleBTrue *ᵥ
                  (exampleK *ᵥ ∑ j : Fin 4, exampleC l j • agentState (x t) j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ hagent l
      rw [hcongr, hcoupling_sum, add_zero]
    have hcoord := congrFun hsum_vec 2
    simp only [Finset.sum_apply] at hcoord
    have hrow2 : ∀ v : Fin 3 → ℝ, (exampleATrue *ᵥ v) 2 = v 2 := by
      intro v
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp_rw [hrow2] at hcoord
    rw [hcoord, ih]

/-- Along the closed-loop trajectory starting at `exampleInitState`, the third state component
$x_{i, 3}(k)$ of every agent $i \in \{0, 1, 2, 3\}$ converges to the nonzero consensus value
$3 / 4$. -/
theorem tendsto_agentState_two_exampleInitState (i : Fin 4) :
    Tendsto (fun k : ℕ ↦
      agentState
        ((networkMatrix exampleATrue exampleBTrue exampleC exampleK ^ k) *ᵥ
          exampleInitState) i 2)
      atTop (𝓝 (3 / 4)) := by
  let y : ℕ → Fin 4 → Fin 3 → ℝ := fun k l ↦
    agentState
      ((networkMatrix exampleATrue exampleBTrue exampleC exampleK ^ k) *ᵥ exampleInitState) l
  have hdiff2 : ∀ l : Fin 4, Tendsto (fun k : ℕ ↦ y k i 2 - y k l 2) atTop (𝓝 0) := by
    intro l
    have h := (tendsto_pi_nhds.mp (tendsto_diff_exampleInitState i l)) 2
    simpa [y] using h
  have hsum_diff :
      Tendsto (fun k : ℕ ↦ ∑ l : Fin 4, (y k i 2 - y k l 2)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun l _ ↦ hdiff2 l
  have hlin :
      Tendsto (fun k : ℕ ↦ (3 + ∑ l : Fin 4, (y k i 2 - y k l 2)) / 4) atTop (𝓝 (3 / 4)) := by
    have hadd := tendsto_const_nhds (x := (3 : ℝ)).add hsum_diff
    have hdiv := hadd.div_const (4 : ℝ)
    simpa using hdiv
  refine hlin.congr fun k ↦ ?_
  have hsum3 : ∑ l : Fin 4, y k l 2 = 3 := sum_agentState_two_exampleInitState k
  have hsub : (∑ l : Fin 4, (y k i 2 - y k l 2)) = 4 * y k i 2 - ∑ l : Fin 4, y k l 2 := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [hsub, hsum3]
  ring

/-- Although synchronized, none of the four agents is stabilized to the origin along the
closed-loop trajectory starting at `exampleInitState`: for every `i : Fin 4`, `x_i(k)` does not
converge to `0`. -/
theorem not_tendsto_zero_agentState_exampleInitState (i : Fin 4) :
    ¬ Tendsto (fun k : ℕ ↦
      agentState
        ((networkMatrix exampleATrue exampleBTrue exampleC exampleK ^ k) *ᵥ exampleInitState) i)
      atTop (𝓝 0) := by
  intro hzero
  have hzero2 :
      Tendsto (fun k : ℕ ↦
        agentState
          ((networkMatrix exampleATrue exampleBTrue exampleC exampleK ^ k) *ᵥ
            exampleInitState) i 2)
        atTop (𝓝 0) := by
    simpa using (tendsto_pi_nhds.mp hzero) 2
  have heq : (3 / 4 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_agentState_two_exampleInitState i) hzero2
  norm_num at heq

end Papers.arxiv_2512_06136
