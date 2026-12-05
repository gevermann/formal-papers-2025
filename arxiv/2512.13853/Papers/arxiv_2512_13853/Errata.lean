module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finley Devlin, Jaron Sanders, "Dropout
   Neural Network Training Viewed from a Percolation Perspective", arXiv:2512.13853 (v3),
   https://arxiv.org/abs/2512.13853v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13853.BondPercolationBounds
public import Papers.arxiv_2512_13853.BiasFreeDropout

/-!
# Counterexamples for Literal Source Statements in `arXiv:2512.13853v3`

This module formalizes compiling counterexamples on the canonical network and percolation carriers
documenting the literal statement discrepancies in Finley Devlin and Jaron Sanders, *Dropout
Neural Network Training Viewed from a Percolation Perspective* (`arXiv:2512.13853v3`),
corresponding to `Papers/arxiv_2512_13853/README.md` (`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_2512_13853.transposedConnectivityDigraph`,
  `Papers.arxiv_2512_13853.transposedConnectedOutputs`,
  `Papers.arxiv_2512_13853.exists_transposedConnectedOutputs_empty_eval_ne_zero`: transposed
  connectivity digraph with edge rule $((i, \ell), (j, \ell + 1)) \in E \iff
  [A_{\ell + 1}]_{i, j} \neq 0$ and a bias-free width-$2$, $L = 1$
  counterexample with empty `transposedConnectedOutputs` yet `eval arch w ![1, 0] ≠ eval arch w 0`
  (contrasting with `\label{lemma:4:no_path}`).
- `Papers.arxiv_2512_13853.fig2Layer1`, `Papers.arxiv_2512_13853.fig2Params`,
  `Papers.arxiv_2512_13853.fig2_nncongraph_mismatch`: network parameters with $a = b = c = 1$
  from `\label{fig:2:nncongraph}` (`img/2_NN_con_graph.pdf`), showing that `connectedOutputs` is
  `{1}` (`eval ... ![1, 0] 1 = 1`, `eval ... ![1, 0] 0 = 0`) whereas `transposedConnectedOutputs`
  yields `{0}`.
- `Papers.arxiv_2512_13853.not_tendsto_natCast_sub_mul_log_zero`,
  `Papers.arxiv_2512_13853.not_tendsto_thetaSite_floor_exp_neg_one`: proof that $W(n) - c \log n
  \to 0$ ($c > 0$) is uninhabited for integer widths $W : \mathbb{N} \to \mathbb{N}$ and that
  $W(n) = \lfloor c \log n \rfloor$ fails to give $\theta^{\mathrm{site}}(\exp(-1/c), W(n), n)
  \to e^{-1}$.
- `Papers.arxiv_2512_13853.thetaBond_half_two_one`,
  `Papers.arxiv_2512_13853.prop3_5_lower_bound_counterexample`: exact evaluation
  $\theta^{\mathrm{bond}}(1/2, 2, 1) = 207 / 256$ and counterexample showing that the unclipped
  Chernoff lower bound evaluates to $(-1)^2 = 1 > 207 / 256$ at $p = 1/2, W = 2, L = 1$.
- `Papers.arxiv_2512_13853.prop3_7_literal_site_counterexample`: counterexample at
  $p = e^{-5} < e^{-4}$, $c = 1$, $W(n) = \lfloor \sqrt{\log n} \rfloor$ satisfying
  $W(n) / \sqrt{\log n} \to \sqrt{c}$ while $\theta^{\mathrm{site}}(p, W(n), n) \to 0$.

## Source correspondence

- `background.tex:54,58-66` (`\label{def:2:NN_connec}`, `img/2_NN_con_graph.pdf`)
- `remaining_proofs.tex:536,542`
- `percolation_theory.tex:41,47`,
  `introduction.tex:65`
- `percolation_theory.tex:113-124`
- `percolation_theory.tex:153-154`,
  `remaining_proofs.tex:224,239,275`

## Formalization notes

1. **`background.tex:54` (`\label{def:2:NN_connec}`, Definition 2.2) & `fig:2:nncongraph`**:
   Definition 2.2 places an edge `((i, \ell), (j, \ell + 1))` when `[A_\ell]_{ij} \ne 0` rather
   than `[A_{\ell + 1}]_{j, i} \ne 0` (used in the proof of Lemma 4.7,
   `remaining_proofs.tex:536,542`). Besides the layer-index shift (no $A_0$ exists at $\ell = 0$),
   `exists_transposedConnectedOutputs_empty_eval_ne_zero` proves that the transposed condition
   `[A_{\ell + 1}]_{i, j} \ne 0` refutes Lemma 4.7 even on a
   bias-free constant-width network with $L = 1, W = 2$, and `fig2_nncongraph_mismatch` proves
   that the literal weights of `Figure 2` (`img/2_NN_con_graph.pdf`) depend on the input at
   output neuron `1` rather than the transposed graph's output `0`.
2. **`percolation_theory.tex:41,47` (`\label{prop:3:site:2:critical}`, Prop 3.3(iii)) &
   `introduction.tex:65`**:
   For integer-valued widths $W : \mathbb{N} \to \mathbb{N}$ and $c > 0$,
   `not_tendsto_natCast_sub_mul_log_zero` proves that $W(n) - c \log n \to 0$ is uninhabited, and
   `not_tendsto_thetaSite_floor_exp_neg_one` proves that the canonical integer width
   $W(n) = \lfloor c \log n \rfloor$ fails to satisfy $\theta^{\mathrm{site}}(\exp(-1/c), W(n), n)
   \to e^{-1}$.
3. **`percolation_theory.tex:113-124` (`\label{prop:3:bond:1}`, Proposition 3.5)**:
   The lower bound omits non-negativity clipping on $1 - p^{W^2 / 4 + W \log 2 / \log p}$;
   `prop3_5_lower_bound_counterexample` refutes the unclipped bound at $p = 1/2, W = 2, L = 1$
   via `thetaBond_half_two_one` ($\theta^{\mathrm{bond}}(1/2, 2, 1) = 207 / 256 < 1 = (-1)^2$).
4. **`percolation_theory.tex:153-154` (`\label{prop:3:bond:2:critical}`, Prop 3.7(i)–(ii)) &
   `remaining_proofs.tex:224,239,275`**:
   The source prints $\theta_n^{\mathrm{site}}(p)$ instead of $\theta_n^{\mathrm{bond}}(p)$;
   `prop3_7_literal_site_counterexample` exhibits $p = e^{-5} < e^{-4}$, $c = 1$, and
   $W(n) = \lfloor \sqrt{\log n} \rfloor$ with $W(n) / \sqrt{\log n} \to \sqrt{c}$ yet
   $\theta^{\mathrm{site}}(p, W(n), n) \to 0$.
-/

public section

namespace Papers.arxiv_2512_13853

open scoped BigOperators
open Filter Asymptotics NeuralNetwork

/-! ### Note 1: Transposed Edge Rule (`background.tex:54`) -/

/-- Transposed variant of the connectivity digraph obtained by shifting the layer index
$\ell \mapsto \ell + 1$ in `background.tex:54` while retaining the
row-first indexing $((i, \ell), (j, \ell + 1)) \in E \iff [A_{\ell + 1}]_{i, j} \neq 0$. -/
def transposedConnectivityDigraph {L : ℕ} (arch : Architecture L) (w : NetworkParams arch) :
    Digraph (Neuron arch) where
  Adj u v :=
    ∃ (ℓ : Fin (L + 1)) (i : Fin (arch.width ℓ.castSucc)) (j : Fin (arch.width ℓ.succ)),
      u = ⟨ℓ.castSucc, i⟩ ∧ v = ⟨ℓ.succ, j⟩ ∧
        ∃ (hi : i.val < arch.width ℓ.succ) (hj : j.val < arch.width ℓ.castSucc),
          (w ℓ).weight ⟨i.val, hi⟩ ⟨j.val, hj⟩ ≠ 0

/-- Output neurons reachable from the input layer under `transposedConnectivityDigraph`. -/
noncomputable def transposedConnectedOutputs {L : ℕ} (arch : Architecture L)
    (w : NetworkParams arch) : Finset (Fin (arch.width (Fin.last (L + 1)))) := by
  classical
  exact Finset.univ.filter fun j ↦
    ∃ i₀ : Fin (arch.width 0),
      Relation.ReflTransGen (transposedConnectivityDigraph arch w).Adj
        ⟨0, i₀⟩ ⟨Fin.last (L + 1), j⟩

private noncomputable def erratumLayer1 : AffineLayer 2 2 where
  weight := Matrix.of fun j i : Fin 2 ↦ if j = 0 ∧ i = 0 then (1 : ℝ) else 0
  bias := 0

private noncomputable def erratumLayer2 : AffineLayer 2 2 where
  weight := Matrix.of fun j i : Fin 2 ↦ if j = 1 ∧ i = 0 then (1 : ℝ) else 0
  bias := 0

private noncomputable def erratumParams : NetworkParams (linearDeepArch 1 2) :=
  fun ℓ ↦ if ℓ = 0 then erratumLayer1 else erratumLayer2

private lemma erratumParams_biasFree : IsBiasFreeParams erratumParams := by
  rw [isBiasFreeParams_iff]
  intro ℓ
  fin_cases ℓ <;> rfl

private lemma eval_linearDeepArch_one_two (p : NetworkParams (linearDeepArch 1 2))
    (x : Fin 2 → ℝ) (k : Fin 2) :
    eval (linearDeepArch 1 2) p x k =
      ((p 1).weight k 0 *
          ((p 0).weight 0 0 * x 0 + (p 0).weight 0 1 * x 1 + (p 0).bias 0) +
        (p 1).weight k 1 *
          ((p 0).weight 1 0 * x 0 + (p 0).weight 1 1 * x 1 + (p 0).bias 1)) +
        (p 1).bias k := by
  have hLast : (Fin.last 2 : Fin 3) = (1 : Fin 2).succ := rfl
  have hCast1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
  have hCast0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  rw [eval_def, hLast, evalUpTo_succ, layerMap_apply, hCast1, evalUpTo_succ, hCast0,
    evalUpTo_zero]
  simp [Fin.sum_univ_two]

/-- Counterexample showing that if `\label{def:2:NN_connec}` (`background.tex:54`) is read with the
transposed entry condition $[A_{\ell + 1}]_{i, j} \neq 0$ rather than
$[A_{\ell + 1}]_{j, i} \neq 0$, input-output disconnection does not imply input invariance
(`breakdown_dropout.tex:214`) on a bias-free constant-width network
(`L = 1, W = 2`): `transposedConnectedOutputs` is empty, yet
`eval arch w ![1, 0] ≠ eval arch w 0`. -/
theorem exists_transposedConnectedOutputs_empty_eval_ne_zero :
    ∃ (arch : Architecture 1) (w : NetworkParams arch) (x : Fin (arch.width 0) → ℝ),
      HasZeroAtOriginActivations arch ∧ IsBiasFreeParams w ∧
        transposedConnectedOutputs arch w = ∅ ∧ eval arch w x ≠ eval arch w 0 := by
  refine ⟨linearDeepArch 1 2, erratumParams, ![1, 0],
    hasZeroAtOriginActivations_linearDeepArch 1 2, erratumParams_biasFree, ?_, ?_⟩
  · classical
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [transposedConnectedOutputs, Finset.mem_filter] at hj
    rcases hj.2 with ⟨i₀, hWalk⟩
    rcases hWalk.cases_tail with hEq | ⟨u, hPrev, hEdge⟩
    · have hFst := congrArg Sigma.fst hEq
      simp at hFst
    · rcases hEdge with ⟨ℓ, i, j', rfl, hTarget, _, _, hne⟩
      have hℓ : ℓ = (1 : Fin 2) := by
        have hFst : ℓ.succ = (Fin.last 2 : Fin 3) := congrArg Sigma.fst hTarget.symm
        fin_cases ℓ <;> simp at hFst ⊢
      subst hℓ
      have hW1 : (erratumParams (1 : Fin 2)).weight =
          Matrix.of fun r c : Fin 2 ↦ if r = 1 ∧ c = 0 then (1 : ℝ) else 0 := rfl
      fin_cases i
      · rw [hW1, Matrix.of_apply] at hne
        split_ifs at hne with hCond
        · exact Nat.zero_ne_one (congrArg Fin.val hCond.1)
        · exact hne rfl
      · rcases hPrev.cases_tail with hEq0 | ⟨u0, _, hEdge0⟩
        · have hFst0 := congrArg Sigma.fst hEq0
          simp at hFst0
        · rcases hEdge0 with ⟨ℓ0, i0, j0, rfl, hT0, _, _, hne0⟩
          have hℓ0 : ℓ0 = (0 : Fin 2) := by
            have hFst0 : ℓ0.succ = (1 : Fin 2).castSucc := congrArg Sigma.fst hT0.symm
            fin_cases ℓ0 <;> simp at hFst0 ⊢
          subst hℓ0
          have hj0 : j0 = (1 : Fin 2) := eq_of_heq (Sigma.ext_iff.mp hT0.symm).2
          subst hj0
          have hW0 : (erratumParams (0 : Fin 2)).weight =
              Matrix.of fun r c : Fin 2 ↦ if r = 0 ∧ c = 0 then (1 : ℝ) else 0 := rfl
          rw [hW0, Matrix.of_apply] at hne0
          split_ifs at hne0 with hCond
          · exact Nat.one_ne_zero (congrArg Fin.val hCond.2)
          · exact hne0 rfl
  · intro hEq
    have h1 := congrFun hEq 1
    rw [eval_linearDeepArch_one_two, eval_linearDeepArch_one_two] at h1
    simp [erratumParams, erratumLayer1, erratumLayer2] at h1

/-- First-layer weights $A_1 = \bigl(\begin{smallmatrix} 1 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$
and zero bias from `background.tex:58-66` (`\label{fig:2:nncongraph}`, `img/2_NN_con_graph.pdf`
with $a = b = 1$). -/
noncomputable def fig2Layer1 : AffineLayer 2 2 where
  weight := Matrix.of fun (j : Fin 2) (_ : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0
  bias := 0

/-- Network parameters for `background.tex:58-66` (`\label{fig:2:nncongraph}`,
`img/2_NN_con_graph.pdf` with $a = b = c = 1$):
$A_1 = \bigl(\begin{smallmatrix} 1 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$,
$A_2 = \bigl(\begin{smallmatrix} 0 & 0 \\ 1 & 0 \end{smallmatrix}\bigr)$, zero biases. -/
noncomputable def fig2Params : NetworkParams (linearDeepArch 1 2) :=
  fun ℓ ↦ if ℓ = 0 then fig2Layer1 else erratumLayer2

/-- For the concrete weights of `background.tex:58-66` (`\label{fig:2:nncongraph}`,
`img/2_NN_con_graph.pdf` with $a = b = c = 1$), the matrix-action connectivity graph connects to
output neuron `1` (`eval ... ![1, 0] 1 = 1`), whereas `transposedConnectedOutputs` connects
only to output neuron `0` (`eval ... ![1, 0] 0 = 0`). -/
theorem fig2_nncongraph_mismatch :
    connectedOutputs (linearDeepArch 1 2) fig2Params = {1} ∧
      transposedConnectedOutputs (linearDeepArch 1 2) fig2Params = {0} ∧
        eval (linearDeepArch 1 2) fig2Params ![1, 0] 0 = 0 ∧
          eval (linearDeepArch 1 2) fig2Params ![1, 0] 1 = 1 := by
  have hLast : (Fin.last 2 : Fin 3) = (1 : Fin 2).succ := rfl
  have hCast1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext j
    fin_cases j
    · simp only [Finset.mem_singleton]
      rw [mem_connectedOutputs, hLast, isReachableAt_succ]
      constructor
      · rintro ⟨i, _, hne⟩
        exfalso
        have hW1 : (fig2Params (1 : Fin 2)).weight =
            Matrix.of fun r c : Fin 2 ↦ if r = 1 ∧ c = 0 then (1 : ℝ) else 0 := rfl
        rw [hW1, Matrix.of_apply] at hne
        split_ifs at hne with hCond
        · exact Nat.zero_ne_one (congrArg Fin.val hCond.1)
        · exact hne rfl
      · intro h
        exact False.elim (by cases h)
    · simp only [Finset.mem_singleton]
      rw [mem_connectedOutputs, hLast, isReachableAt_succ]
      refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, ?_, by simp [fig2Params, erratumLayer2]⟩⟩
      rw [hCast1, isReachableAt_succ]
      exact ⟨0, isReachableAt_zero _ _ _, by simp [fig2Params, fig2Layer1]⟩
  · classical
    ext j
    fin_cases j
    · simp only [transposedConnectedOutputs, Finset.mem_filter, Finset.mem_univ,
        Finset.mem_singleton, true_and]
      refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨0,
        Relation.ReflTransGen.tail (b := (⟨(0 : Fin 2).succ, 1⟩ : Neuron (linearDeepArch 1 2)))
          (Relation.ReflTransGen.single ?_) ?_⟩⟩
      · refine ⟨0, 0, 1, rfl, rfl, by simp, by simp, ?_⟩
        change (1 : ℝ) ≠ 0
        exact one_ne_zero
      · refine ⟨1, 1, 0, rfl, rfl, by simp, by simp, ?_⟩
        change (1 : ℝ) ≠ 0
        exact one_ne_zero
    · simp only [transposedConnectedOutputs, Finset.mem_filter, Finset.mem_univ,
        Finset.mem_singleton, true_and]
      constructor
      · rintro ⟨i₀, hWalk⟩
        rcases hWalk.cases_tail with hEq | ⟨u, _, hEdge⟩
        · have hFst := congrArg Sigma.fst hEq
          simp at hFst
        · rcases hEdge with ⟨ℓ, i, j', rfl, hTarget, _, _, hne⟩
          have hℓ : ℓ = (1 : Fin 2) := by
            have hFst : ℓ.succ = (Fin.last 2 : Fin 3) := congrArg Sigma.fst hTarget.symm
            fin_cases ℓ <;> simp at hFst ⊢
          subst hℓ
          have hj' : j' = (1 : Fin 2) := eq_of_heq (Sigma.ext_iff.mp hTarget.symm).2
          subst hj'
          exfalso
          have hW1 : (fig2Params (1 : Fin 2)).weight =
              Matrix.of fun r c : Fin 2 ↦ if r = 1 ∧ c = 0 then (1 : ℝ) else 0 := rfl
          rw [hW1, Matrix.of_apply] at hne
          split_ifs at hne with hCond
          · exact Nat.one_ne_zero (congrArg Fin.val hCond.2)
          · exact hne rfl
      · intro h
        exact False.elim (by cases h)
  · rw [eval_linearDeepArch_one_two]
    simp [fig2Params, fig2Layer1, erratumLayer2]
  · rw [eval_linearDeepArch_one_two]
    simp [fig2Params, fig2Layer1, erratumLayer2]

/-! ### Note 2: Integer-Width Boundary (`percolation_theory.tex:41,47`) -/

/-- Counterexample showing that for any $c > 0$, no integer-valued width sequence
$W : \mathbb{N} \to \mathbb{N}$ can satisfy $W(n) - c \log n \to 0$ as $n \to \infty$
(`percolation_theory.tex:41,47`, `introduction.tex:65`). -/
theorem not_tendsto_natCast_sub_mul_log_zero {c : ℝ} (hc : 0 < c) (W : ℕ → ℕ) :
    ¬ Tendsto (fun n : ℕ ↦ (W n : ℝ) - c * Real.log (n : ℝ)) atTop (nhds 0) := by
  intro hLim
  have hShift :
      Tendsto (fun n : ℕ ↦ (W (n + 1) : ℝ) - c * Real.log ((n + 1 : ℕ) : ℝ))
        atTop (nhds 0) :=
    hLim.comp (tendsto_add_atTop_nat 1)
  have hLogDiff :
      Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
        atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
      exact sub_nonneg.mpr (Real.log_le_log hnPos (by exact_mod_cast Nat.le_succ n))
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1Pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hn1Pos.ne' hnPos.ne']
      calc
        Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))
          ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos (div_pos hn1Pos hnPos)
        _ = 1 / (n : ℝ) := by push_cast; field_simp [hnPos.ne']; ring
  have hWStep : Tendsto (fun n : ℕ ↦ (W (n + 1) : ℝ) - (W n : ℝ)) atTop (nhds 0) := by
    have hComb := (hShift.sub hLim).add (hLogDiff.const_mul c)
    simp only [sub_self, mul_zero, add_zero] at hComb
    refine hComb.congr fun n ↦ ?_
    ring
  have hEvSmall : ∀ᶠ n : ℕ in atTop, |(W (n + 1) : ℝ) - (W n : ℝ)| < 1 / 2 := by
    have hBall : Metric.ball (0 : ℝ) (1 / 2) ∈ nhds (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [hWStep.eventually hBall] with n hn
    simpa [Metric.mem_ball, dist_zero_right] using hn
  rw [eventually_atTop] at hEvSmall
  rcases hEvSmall with ⟨N, hN⟩
  have hConstStep : ∀ n ≥ N, W (n + 1) = W n := by
    intro n hn
    have hLt := hN n hn
    rw [abs_lt] at hLt
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with h1 | h2
    · have hLe : (W (n + 1) : ℝ) + 1 ≤ (W n : ℝ) := by exact_mod_cast h1
      linarith
    · have hLe : (W n : ℝ) + 1 ≤ (W (n + 1) : ℝ) := by exact_mod_cast h2
      linarith
  have hConst : ∀ k : ℕ, W (N + k) = W N := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, hConstStep (N + k) (Nat.le_add_right N k), ih]
  have hWTend : Tendsto (fun n : ℕ ↦ (W n : ℝ)) atTop (nhds (W N : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [hConst k]
  have hLogLim : Tendsto (fun n : ℕ ↦ c * Real.log (n : ℝ)) atTop (nhds (W N : ℝ)) := by
    have hSub := hWTend.sub hLim
    rw [sub_zero] at hSub
    refine hSub.congr fun n ↦ ?_
    ring
  have hLogAtTop : Tendsto (fun n : ℕ ↦ c * Real.log (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hContra :=
    (hLogAtTop.eventually_gt_atTop ((W N : ℝ) + 1)).and
      (hLogLim.eventually (Iio_mem_nhds (by linarith : (W N : ℝ) < (W N : ℝ) + 1)))
  rcases hContra.exists with ⟨n, hn1, hn2⟩
  linarith

/-- Counterexample showing that for the canonical integer width $W(n) = \lfloor c \log n \rfloor$
($c > 0$) and $p = \exp(-1/c)$, $\theta^{\mathrm{site}}(p, W(n), n)$ fails to converge to $e^{-1}$
(`percolation_theory.tex:41,47`, `introduction.tex:65`). -/
theorem not_tendsto_thetaSite_floor_exp_neg_one {c : ℝ} (hc : 0 < c) :
    ¬ Tendsto
      (fun n : ℕ ↦ thetaSite (Real.exp (-1 / c)) (Nat.floor (c * Real.log (n : ℝ))) n)
      atTop (nhds (Real.exp (-1))) := by
  intro hLim
  let n : ℕ → ℕ := fun k ↦ Nat.floor (Real.exp (((k : ℝ) + 1 / 2) / c))
  have hEAtTop : Tendsto (fun k : ℕ ↦ Real.exp (((k : ℝ) + 1 / 2) / c)) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp ?_
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const hc
  have hNTend : Tendsto n atTop atTop := by
    rw [tendsto_atTop]
    intro B
    filter_upwards [hEAtTop.eventually_ge_atTop (B : ℝ)] with k hk
    exact Nat.le_floor hk
  have hSubLim := hLim.comp hNTend
  set δ : ℝ := Real.exp (1 / (2 * c)) - 1
  have hδPos : 0 < δ := by
    have hArg : 0 < 1 / (2 * c) := by positivity
    linarith [Real.one_lt_exp_iff.mpr hArg]
  set M : ℝ := (1 + Real.exp (1 / (2 * c))) / 2
  have hMLt : 1 < M := by
    have : 1 < Real.exp (1 / (2 * c)) := Real.one_lt_exp_iff.mpr (by positivity)
    dsimp [M]
    linarith
  have hKExpAtTop : Tendsto (fun k : ℕ ↦ Real.exp ((k : ℝ) / c)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hc)
  have hBound :
      ∀ᶠ k : ℕ in atTop,
        thetaSite (Real.exp (-1 / c)) (Nat.floor (c * Real.log (n k : ℝ))) (n k) ≤
          Real.exp (-M) := by
    filter_upwards [eventually_ge_atTop 1, hKExpAtTop.eventually_ge_atTop (2 / δ)] with k hk1 hkExp
    have hkPos : 0 < k := hk1
    have hEPos : 0 < Real.exp ((k : ℝ) / c) := Real.exp_pos _
    have hEHalfPos : 0 < Real.exp (((k : ℝ) + 1 / 2) / c) := Real.exp_pos _
    have hNPosR : (0 : ℝ) < (n k : ℝ) := by
      have h1 : 1 ≤ Real.exp (((k : ℝ) + 1 / 2) / c) := Real.one_le_exp (by positivity)
      have h1N : 0 < n k := Nat.floor_pos.mpr h1
      exact_mod_cast h1N
    have hProdGe2 : 2 ≤ Real.exp ((k : ℝ) / c) * δ := by
      calc
        2 = (2 / δ) * δ := by field_simp [hδPos.ne']
        _ ≤ Real.exp ((k : ℝ) / c) * δ := mul_le_mul_of_nonneg_right hkExp hδPos.le
    have hSplitE :
        Real.exp (((k : ℝ) + 1 / 2) / c) =
          Real.exp ((k : ℝ) / c) * Real.exp (1 / (2 * c)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hc.ne']
    have hExpLtN : Real.exp ((k : ℝ) / c) < (n k : ℝ) := by
      have hDiff : Real.exp ((k : ℝ) / c) + 1 ≤ Real.exp (((k : ℝ) + 1 / 2) / c) := by
        rw [hSplitE]
        dsimp [δ] at hProdGe2
        linarith
      have hFloor := Nat.sub_one_lt_floor (Real.exp (((k : ℝ) + 1 / 2) / c))
      change Real.exp (((k : ℝ) + 1 / 2) / c) - 1 < (n k : ℝ) at hFloor
      linarith
    have hNLeExp : (n k : ℝ) ≤ Real.exp (((k : ℝ) + 1 / 2) / c) :=
      Nat.floor_le hEHalfPos.le
    have hFloorEq : Nat.floor (c * Real.log (n k : ℝ)) = k := by
      have hLow : (k : ℝ) < c * Real.log (n k : ℝ) := by
        have hLogLt := Real.log_lt_log hEPos hExpLtN
        rw [Real.log_exp] at hLogLt
        have hMul := mul_lt_mul_of_pos_left hLogLt hc
        rwa [mul_div_cancel₀ _ hc.ne'] at hMul
      have hHigh : c * Real.log (n k : ℝ) < (k : ℝ) + 1 := by
        have hLogLe := Real.log_le_log hNPosR hNLeExp
        rw [Real.log_exp] at hLogLe
        have hMul := mul_le_mul_of_nonneg_left hLogLe hc.le
        rw [mul_div_cancel₀ _ hc.ne'] at hMul
        linarith
      exact (Nat.floor_eq_iff (by positivity : 0 ≤ c * Real.log (n k : ℝ))).mpr
        ⟨hLow.le, hHigh⟩
    change thetaSite (Real.exp (-1 / c)) (Nat.floor (c * Real.log (n k : ℝ))) (n k) ≤ Real.exp (-M)
    rw [hFloorEq, thetaSite_eq (Real.exp (-1 / c)) hkPos (n k)]
    have hp₀ : 0 ≤ Real.exp (-1 / c) := (Real.exp_pos _).le
    have hp₁ : Real.exp (-1 / c) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hc.le)
    have hOneSubNonneg : 0 ≤ 1 - (Real.exp (-1 / c)) ^ k :=
      sub_nonneg.mpr (pow_le_one₀ hp₀ hp₁)
    have hOneSubLe : 1 - (Real.exp (-1 / c)) ^ k ≤ Real.exp (-((Real.exp (-1 / c)) ^ k)) := by
      linarith [Real.add_one_le_exp (-((Real.exp (-1 / c)) ^ k))]
    have hPowLe :
        (1 - (Real.exp (-1 / c)) ^ k) ^ (n k) ≤
          Real.exp (-((n k : ℝ) * (Real.exp (-1 / c)) ^ k)) := by
      calc
        (1 - (Real.exp (-1 / c)) ^ k) ^ (n k)
          ≤ (Real.exp (-((Real.exp (-1 / c)) ^ k))) ^ (n k) :=
            pow_le_pow_left₀ hOneSubNonneg hOneSubLe (n k)
        _ = Real.exp (-((n k : ℝ) * (Real.exp (-1 / c)) ^ k)) := by
            rw [← Real.exp_nat_mul]
            ring_nf
    have hProdGeM : M ≤ (n k : ℝ) * (Real.exp (-1 / c)) ^ k := by
      have hPowEq : (Real.exp (-1 / c)) ^ k = Real.exp (-((k : ℝ) / c)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hPowEq]
      have hInvPos : 0 < Real.exp (-((k : ℝ) / c)) := Real.exp_pos _
      have hInvLe : Real.exp (-((k : ℝ) / c)) ≤ δ / 2 := by
        rw [Real.exp_neg]
        calc
          (Real.exp ((k : ℝ) / c))⁻¹ ≤ (2 / δ)⁻¹ := inv_anti₀ (by positivity) hkExp
          _ = δ / 2 := by rw [inv_div]
      have hEInv :
          Real.exp (((k : ℝ) + 1 / 2) / c) * Real.exp (-((k : ℝ) / c)) =
            Real.exp (1 / (2 * c)) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hc.ne']
        ring
      have hFloor := Nat.sub_one_lt_floor (Real.exp (((k : ℝ) + 1 / 2) / c))
      change Real.exp (((k : ℝ) + 1 / 2) / c) - 1 < (n k : ℝ) at hFloor
      have hMulLt :
          (Real.exp (((k : ℝ) + 1 / 2) / c) - 1) * Real.exp (-((k : ℝ) / c)) ≤
            (n k : ℝ) * Real.exp (-((k : ℝ) / c)) :=
        mul_le_mul_of_nonneg_right hFloor.le hInvPos.le
      rw [sub_mul, one_mul, hEInv] at hMulLt
      have hMLt' : M ≤ Real.exp (1 / (2 * c)) - δ / 2 := by
        dsimp [M, δ]
        linarith
      linarith
    exact hPowLe.trans (Real.exp_le_exp.mpr (neg_le_neg hProdGeM))
  have hLeExp : Real.exp (-1) ≤ Real.exp (-M) := le_of_tendsto hSubLim hBound
  have hLe : -1 ≤ -M := Real.exp_le_exp.mp hLeExp
  linarith

/-! ### Note 3: Unclipped Bond Percolation Lower Bound (`percolation_theory.tex:113-124`) -/

/-- Exact value $\theta^{\mathrm{bond}}(1/2, 2, 1) = 207 / 256$ via `thetaBond_eq_sum_prod`. -/
lemma thetaBond_half_two_one : thetaBond (1 / 2 : ℝ) 2 1 = 207 / 256 := by
  rw [thetaBond_eq_sum_prod]
  have h1 : ∀ f : Fin 2 → Fin 2,
      (∏ ℓ : Fin 2,
        bondTransitionProb (1 / 2 : ℝ) 2
          (Fin.cases (motive := fun _ ↦ ℕ) 2 (fun k ↦ (f k).val + 1) ℓ.castSucc)
          (Fin.cases (motive := fun _ ↦ ℕ) 2 (fun k ↦ (f k).val + 1) ℓ.succ)) =
      bondTransitionProb (1 / 2 : ℝ) 2 2 ((f 0).val + 1) *
        bondTransitionProb (1 / 2 : ℝ) 2 ((f 0).val + 1) ((f 1).val + 1) := fun _ ↦ by
    rw [Fin.prod_univ_two]
    rfl
  simp_rw [h1]
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  have hSum :
      (∑ f : Fin 2 → Fin 2,
        bondTransitionProb (1 / 2 : ℝ) 2 2 ((f 0).val + 1) *
          bondTransitionProb (1 / 2 : ℝ) 2 ((f 0).val + 1) ((f 1).val + 1)) =
        ∑ p : Fin 2 × Fin 2,
          bondTransitionProb (1 / 2 : ℝ) 2 2 (p.1.val + 1) *
            bondTransitionProb (1 / 2 : ℝ) 2 (p.1.val + 1) (p.2.val + 1) :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hSum, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  norm_num [bondTransitionProb_def]

/-- Counterexample refuting the unclipped bond percolation lower bound
$(1 - p^{W^2 / 4 + W \log 2 / \log p})^{L + 1} \le \theta^{\mathrm{bond}}(p, W, L)$
(`percolation_theory.tex:113-124`) at $p = 1/2, W = 2, L = 1$:
by `rpow_bondChernoffExponent_eq`, the base equals $1 - 2^2 \cdot (1/2)^1 = -1$, so the printed
lower bound equals $(-1)^2 = 1 > 207 / 256 = \theta^{\mathrm{bond}}(1/2, 2, 1)$. -/
theorem prop3_5_lower_bound_counterexample :
    ∃ (p : ℝ) (W L : ℕ),
      0 < p ∧ p < 1 ∧ 0 < W ∧ 0 < L ∧
        thetaBond p W L <
          (1 - p ^ ((W : ℝ) ^ 2 / 4 + (W : ℝ) * Real.log 2 / Real.log p)) ^ (L + 1) := by
  refine ⟨1 / 2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [rpow_bondChernoffExponent_eq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≠ 1) 2, thetaBond_half_two_one]
  have hPow : ((1 / 2 : ℝ) ^ (((2 : ℕ) : ℝ) ^ 2 / 4)) = 1 / 2 := by
    rw [show (((2 : ℕ) : ℝ) ^ 2 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [hPow]
  norm_num

/-! ### Note 4: Literal `thetaSite` Critical Bond Scaling (`percolation_theory.tex:153`) -/

/-- Counterexample refuting the literal $\theta_n^{\mathrm{site}}(p) \to 1$ statement under
critical bond scaling (`percolation_theory.tex:153`): taking
$p = e^{-5} < e^{-4}$, $c = 1$, and $W(n) = \lfloor \sqrt{\log n} \rfloor$ gives
$W(n) / \sqrt{\log n} \to \sqrt{c}$ while $W(n) = o(\log n)$, so
$\theta^{\mathrm{site}}(p, W(n), n) \to 0$ rather than $1$. -/
theorem prop3_7_literal_site_counterexample :
    ∃ (p c : ℝ) (W : ℕ → ℕ),
      0 < p ∧ p < 1 ∧ 0 < c ∧
        Tendsto (fun n : ℕ ↦ (W n : ℝ) / Real.sqrt (Real.log (n : ℝ))) atTop
          (nhds (Real.sqrt c)) ∧
        p < Real.exp (-4 / c) ∧
        Tendsto (fun n : ℕ ↦ thetaSite p (W n) n) atTop (nhds 0) := by
  let W : ℕ → ℕ := fun n ↦ Nat.floor (Real.sqrt (Real.log (n : ℝ)))
  have hp₀ : 0 < Real.exp (-5) := Real.exp_pos _
  have hp₁ : Real.exp (-5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hSqrtLog : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨Real.exp (-5), 1, W, hp₀, hp₁, by norm_num, ?_, ?_, ?_⟩
  · have hLowLim :
        Tendsto (fun n : ℕ ↦ 1 - 1 / Real.sqrt (Real.log (n : ℝ))) atTop (nhds (Real.sqrt 1)) := by
      simpa only [Real.sqrt_one, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hSqrtLog)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowLim
      (by simpa only [Real.sqrt_one] using tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with n hn1
      have hSqrtPos : 0 < Real.sqrt (Real.log (n : ℝ)) :=
        Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hn1))
      rw [le_div_iff₀ hSqrtPos, sub_mul, one_mul, div_mul_cancel₀ _ hSqrtPos.ne']
      exact (Nat.sub_one_lt_floor (Real.sqrt (Real.log (n : ℝ)))).le
    · filter_upwards [eventually_gt_atTop 1] with n hn1
      have hSqrtPos : 0 < Real.sqrt (Real.log (n : ℝ)) :=
        Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hn1))
      rw [div_le_one hSqrtPos]
      exact Nat.floor_le hSqrtPos.le
  · exact Real.exp_lt_exp.mpr (by norm_num)
  · refine tendsto_thetaSite_zero_of_isLittleO_log hp₀ hp₁ ?_
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [eventually_gt_atTop 1, hSqrtLog.eventually_ge_atTop ε⁻¹] with n hn1 hSqrt
    have hLogPos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hSqrtNonneg : 0 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_nonneg _
    have hBound : (W n : ℝ) ≤ ε * Real.log (n : ℝ) := by
      calc
        (W n : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := Nat.floor_le hSqrtNonneg
        _ = 1 * Real.sqrt (Real.log (n : ℝ)) := (one_mul _).symm
        _ ≤ (ε * Real.sqrt (Real.log (n : ℝ))) * Real.sqrt (Real.log (n : ℝ)) := by
          gcongr
          exact (inv_le_iff_one_le_mul₀' hε).mp hSqrt
        _ = ε * (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := mul_assoc _ _ _
        _ = ε * Real.log (n : ℝ) := by rw [Real.mul_self_sqrt hLogPos.le]
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hLogPos.le] using hBound

end Papers.arxiv_2512_13853
