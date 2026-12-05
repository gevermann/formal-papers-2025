module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi, Enrique
   Zuazua, "Exact Sequence Interpolation with Transformers", arXiv:2502.02270 (v4),
   https://arxiv.org/abs/2502.02270v4, DOI: https://doi.org/10.1007/s44439-026-00005-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02270.Architecture
public import Papers.arxiv_2502_02270.Asymptotics
public import Papers.arxiv_2502_02270.Tikhonov
public import Papers.arxiv_2502_02270.Separation
public import Papers.arxiv_2502_02270.LeaderInterpolation
public import Papers.arxiv_2502_02270.SoftmaxCollapse

/-!
# Main Exact Sequence Interpolation Theorems and Tikhonov Training Corollaries

This module assembles the separation, leader selection, collapse, and interpolation constructions to
prove the main hardmax and softmax exact sequence interpolation theorems, their deduplicated
consistent-dataset extensions, probability-vector output specialization, Tikhonov-regularized
training and causal prefix corollaries, and concrete intended-domain dataset witnesses under
standard Lean axioms for Albert Alcalde, Giovanni Fantuzzi, and Enrique Zuazua, *Exact Sequence
Interpolation with Transformers* (`arXiv:2502.02270v4`).

## Main declarations

* `exists_hardmax_interpolating_transformer`: exact sequence interpolation with a width-$4$,
  low-rank/scalar hardmax transformer of depth $2 \sum_{j=1}^N m_j + 2 N + 1$ and at most
  $65 d \sum_{j=1}^N m_j$ effective parameters.
* `exists_softmax_interpolating_transformer`, `exists_softmax_interpolating_transformer_tau_one`:
  existence of a positive temperature threshold $\tau^\star > 0$ such that for every
  $0 < \tau < \tau^\star$ there exists a width-$4$, low-rank/scalar softmax transformer of depth
  $2 \sum_{j=1}^N m_j + 3 N$ and at most $65 d \sum_{j=1}^N m_j$ effective parameters that exactly
  interpolates the dataset, together with the normalized $\tau = 1$ corollary obtained by rescaling
  $A \mapsto \tau^{-1} A$.
* `exists_hardmax_interpolating_transformer_of_consistent`,
  `exists_softmax_interpolating_transformer_of_consistent`: deduplication extensions replacing
  pairwise-distinct input sets by dataset consistency.
* `nonempty_interpolatingParamSet_decodeTransformer`,
  `nonempty_interpolatingParamSet_decodeLowRankTransformer`,
  `exists_tikhonov_convergence_for_admissible_dataset`,
  `exists_tikhonov_convergence_lowRank_for_admissible_dataset`: nonemptiness of the exact
  interpolating parameter set (for both full and low-rank/scalar parameter decodings) and global
  minimizer existence plus four-part Tikhonov regularization convergence for width $d' \ge 4$ and
  block depth $L \ge 2 \sum_{j=1}^N m_j + 3 N$.
* `exists_probVector_hardmax_interpolating_transformer`,
  `exists_probVector_softmax_interpolating_transformer`: probability vector output specialization
  for vocabulary size $V \ge 2$ (`d = V`).
* `exists_causal_hardmax_interpolating_transformer`,
  `exists_causal_softmax_interpolating_transformer`,
  `exists_causal_hardmax_interpolating_transformer_of_consistent`,
  `exists_causal_softmax_interpolating_transformer_of_consistent`: masked/causal
  self-attention prefix reformulation with $\mathcal{O}(N n)$ blocks and $\mathcal{O}(d N n)$
  effective parameters, including under prefix consistency alone.
* `exampleDataset`, `isAdmissibleDataset_exampleDataset`, `not_exists_ffOnly_exampleDataset`,
  `exists_hardmax_transformer_exampleDataset`, `exists_softmax_transformer_exampleDataset`,
  `exists_softmax_tau_one_exampleDataset`, `causalExampleDataset`,
  `isAdmissibleDataset_causalExampleDataset`, `not_exists_ffOnly_causalExampleDataset`,
  `exists_causal_hardmax_transformer_exampleDataset`,
  `exists_causal_softmax_transformer_exampleDataset`: concrete non-degenerate datasets in
  $\mathbb{R}^2$ witnessing feed-forward-only impossibility alongside exact hardmax, softmax,
  normalized-temperature, and causal transformer interpolation.

## Source correspondence

* Section 1.2 (Assumption 1.5 / `\label{ass:dataset}`, `sn-article.tex` line 278):
  `exists_hardmax_interpolating_transformer_of_consistent`,
  `exists_softmax_interpolating_transformer_of_consistent`.
* Section 1.3 (Theorem 1.6 / `\label{thm:mainResult}`) & Section 5.6:
  `exists_hardmax_interpolating_transformer`.
* Section 1.3 (Theorem 1.8 / `\label{thm:mainResultSoftmax}`,
  `sn-article.tex` line 331) & Section 6.1–6.3:
  `exists_softmax_interpolating_transformer`, `exists_softmax_interpolating_transformer_tau_one`.
* Section 2 (`\label{sec:implicationsTraining}`, Proposition 2.1, `sn-article.tex` line 433 &
  lines 529–533): `nonempty_interpolatingParamSet_decodeTransformer`,
  `nonempty_interpolatingParamSet_decodeLowRankTransformer`,
  `exists_tikhonov_convergence_for_admissible_dataset`,
  `exists_tikhonov_convergence_lowRank_for_admissible_dataset`.
* Section 7.2.2 (`\label{sss:extensionProbVectorOutputs}`, `sn-article.tex` lines 1185–1192):
  `exists_probVector_hardmax_interpolating_transformer`,
  `exists_probVector_softmax_interpolating_transformer`.
* Section 7.2.4 (`\label{sss:maskedSA}`, `sn-article.tex` lines 1201–1216):
  `exists_causal_hardmax_interpolating_transformer`,
  `exists_causal_softmax_interpolating_transformer`,
  `exists_causal_hardmax_interpolating_transformer_of_consistent`,
  `exists_causal_softmax_interpolating_transformer_of_consistent`.
* Section 1.2 (Assumption 1.5 / `\label{ass:dataset}`) & Section 1.5:
  `exampleDataset`, `isAdmissibleDataset_exampleDataset`, `not_exists_ffOnly_exampleDataset`,
  `exists_hardmax_transformer_exampleDataset`, `exists_softmax_transformer_exampleDataset`,
  `exists_softmax_tau_one_exampleDataset`, `causalExampleDataset`,
  `isAdmissibleDataset_causalExampleDataset`, `not_exists_ffOnly_causalExampleDataset`,
  `exists_causal_hardmax_transformer_exampleDataset`,
  `exists_causal_softmax_transformer_exampleDataset`.

## Formalization notes

None in the statements proved in this module; see `SoftmaxCollapse` and `README.md` regarding the
intermediate feed-forward matrix display in Section 6.3.
-/

public section

open scoped RealInnerProductSpace Matrix BigOperators Topology

namespace Papers.arxiv_2502_02270

/-! ### Auxiliary Combinatorial and Complexity Estimates -/

private lemma sigma_injective_of_injective_and_disjoint {d N : ℕ} {n : Fin N → ℕ}
    {Y : ∀ j : Fin N, TokenSeq d (n j)}
    (hinj : ∀ j : Fin N, Function.Injective (Y j))
    (hdisj : ∀ ⦃j j' : Fin N⦄, j ≠ j' → Disjoint (Set.range (Y j)) (Set.range (Y j'))) :
    Function.Injective (fun p : (j : Fin N) × Fin (n j) ↦ Y p.1 p.2) := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
  by_cases hjj : j₁ = j₂
  · subst hjj
    exact congrArg (Sigma.mk j₁) (hinj j₁ h)
  · exact False.elim (Set.disjoint_left.mp (hdisj hjj) ⟨i₁, rfl⟩ ⟨i₂, h.symm⟩)

private lemma abs_ofLp_le_norm' {d : ℕ} (x : Token d) (c : Fin d) :
    |x.ofLp c| ≤ ‖x‖ := by
  have hsq : (x.ofLp c) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, ← sq]
    exact Finset.single_le_sum (f := fun i : Fin d ↦ (x.ofLp i) ^ 2)
      (fun i _ ↦ sq_nonneg (x.ofLp i)) (Finset.mem_univ c)
  simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt hsq

private lemma sum_outputs_ge_N {N : ℕ} {m : Fin N → ℕ} (hm : ∀ j : Fin N, 0 < m j) :
    N ≤ ∑ j : Fin N, m j := by
  calc N = ∑ _j : Fin N, 1 := by simp
    _ ≤ ∑ j : Fin N, m j := Finset.sum_le_sum fun j _ ↦ hm j

private lemma effectiveParamCount_le_65 {d N L : ℕ} (hd : 2 ≤ d)
    {m : Fin N → ℕ} (T : Transformer d 4) (hTL : T.length = L)
    (hL : L ≤ 5 * ∑ j : Fin N, m j) :
    Transformer.effectiveParamCount d 4 T ≤ 65 * (d * ∑ j : Fin N, m j) := by
  change (2 * d * 4 + 4 + d + 4) * T.length ≤ 65 * (d * ∑ j : Fin N, m j)
  rw [hTL]
  have hd_fac : 2 * d * 4 + 4 + d + 4 ≤ 13 * d := by omega
  calc (2 * d * 4 + 4 + d + 4) * L
      ≤ (13 * d) * (5 * ∑ j : Fin N, m j) := Nat.mul_le_mul hd_fac hL
    _ = 65 * (d * ∑ j : Fin N, m j) := by ring

private lemma norm_output_le_sum {d N : ℕ} {n m : Fin N → ℕ}
    (D : SeqDataset d N n m) (j : Fin N) (k : Fin (m j)) :
    ‖D.outputs j k‖ ≤ ∑ j' : Fin N, ∑ k' : Fin (m j'), ‖D.outputs j' k'‖ := by
  have h₁ : ‖D.outputs j k‖ ≤ ∑ k' : Fin (m j), ‖D.outputs j k'‖ :=
    Finset.single_le_sum (f := fun k' : Fin (m j) ↦ ‖D.outputs j k'‖)
      (fun k' _ ↦ norm_nonneg _) (Finset.mem_univ k)
  have h₂ : ∑ k' : Fin (m j), ‖D.outputs j k'‖ ≤
      ∑ j' : Fin N, ∑ k' : Fin (m j'), ‖D.outputs j' k'‖ :=
    Finset.single_le_sum (f := fun j' : Fin N ↦ ∑ k' : Fin (m j'), ‖D.outputs j' k'‖)
      (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
  exact h₁.trans h₂

/-! ### Section 1.3 & Section 5.6: Exact Interpolation with Hardmax Transformers (Theorem 1.6) -/

/-- For $d \ge 2$, $N \ge 1$, and any admissible sequential dataset $D$ in $\mathbb{R}^d$, there
exists a width-$4$, low-rank/scalar hardmax transformer of exact block depth
$2 \sum_{j=1}^N m_j + 2 N + 1$ and at most $65 d \sum_{j=1}^N m_j$ effective parameters that maps
each input sequence $X^j$ onto the exact target token set $Y^j$ (equivalently, at zero Hausdorff
distance). -/
theorem exists_hardmax_interpolating_transformer {d N : ℕ} [NeZero N] (hd : 2 ≤ d)
    {n m : Fin N → ℕ} (D : SeqDataset d N n m) (hD : IsAdmissibleDataset D) :
    ∃ T : Transformer d 4,
      T.length = 2 * (∑ j : Fin N, m j) + 2 * N + 1 ∧
      T.IsLowRankOrScalar ∧
      Transformer.effectiveParamCount d 4 T ≤ 65 * (d * ∑ j : Fin N, m j) ∧
      (∀ j : Fin N, Set.range (T.evalHardmax (D.inputs j)) = Set.range (D.outputs j)) ∧
      (∀ j : Fin N,
        Metric.hausdorffDist (Set.range (T.evalHardmax (D.inputs j)))
          (Set.range (D.outputs j)) = 0) := by
  have _ : NeZero d := ⟨by omega⟩
  have hn : ∀ j : Fin N, NeZero (n j) := hD.neZero_inputs
  obtain ⟨T_sep, hlen_sep, hlr_sep, _, hinj_sep, hdisj_sep, _⟩ :=
    exists_hardmax_separation_transformer hn D.inputs hD.inputs_tokens_injective
      hD.inputs_pairwise_distinct
  let X_sep : ∀ j : Fin N, TokenSeq d (n j) := fun j ↦ T_sep.evalHardmax (D.inputs j)
  have hX_sep_inj : Function.Injective (fun p : (j : Fin N) × Fin (n j) ↦ X_sep p.1 p.2) :=
    sigma_injective_of_injective_and_disjoint hinj_sep hdisj_sep
  obtain ⟨u, a₁, a₂, ha₁_pos, ha₁₂_lt, hBox⟩ := exists_shift_mem_closedHypercube X_sep
  let M_out : ℝ := ∑ j : Fin N, ∑ k : Fin (m j), ‖D.outputs j k‖
  have hM_out : 0 ≤ M_out :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨_, R, _, pLead, _, _, _, _, _, _, hp0_upper, hpk_mem, _, _, hpLead_inj, hpLead_norm⟩ :=
    exists_delta_separated_leader_targets hd hD.outputs_pos (lt_trans ha₁_pos ha₁₂_lt)
      zero_lt_one hM_out
  have hpLead_inj_j : ∀ j : Fin N, Function.Injective (pLead j) := fun j k₁ k₂ heq ↦ by
    have hp := @hpLead_inj ⟨j, k₁⟩ ⟨j, k₂⟩ heq
    exact eq_of_heq (Sigma.mk.inj_iff.mp hp).2
  have hpLead_out : ∀ (j : Fin N) (k : Fin (m j)), pLead j k ∉ closedHypercube d a₁ a₂ :=
    fun j k ↦ not_mem_closedHypercube_of_leader_targets (hD.outputs_pos j) ha₁_pos (hp0_upper j)
      (fun k' hk' ↦ (hpk_mem j k' hk').1) k
  obtain ⟨ffs, _, hlen_ffs, heval_ffs⟩ :=
    exists_leader_placement_ff_chain hD.outputs_le_inputs X_sep hX_sep_inj u hBox pLead
      hpLead_inj hpLead_out
  let T_lead : Transformer d 4 := ffChainToIdTransformer ffs
  let T_col : Transformer d 4 := [hardmaxCollapseBlock d 4]
  let Z : ∀ j : Fin N, TokenSeq d (n j) :=
    fun j ↦ T_col.evalHardmax (T_lead.evalHardmax (X_sep j))
  have hZ_range : ∀ j : Fin N, Set.range (Z j) = Set.range (pLead j) := fun j ↦ by
    have hlead_eq : T_lead.evalHardmax (X_sep j) = leaderPlacedSeq (X_sep j) u (pLead j) := by
      rw [evalHardmax_ffChainToIdTransformer, heval_ffs j]
    have hcol_eq : Z j =
        (hardmaxCollapseBlock d 4).evalHardmax (leaderPlacedSeq (X_sep j) u (pLead j)) := by
      simp [Z, T_col, hlead_eq]
    rw [hcol_eq]
    exact range_evalHardmax_hardmaxCollapseBlock_leaderPlacedSeq 4 (hD.outputs_pos j)
      (hD.outputs_le_inputs j) ha₁_pos ha₁₂_lt.le (hinj_sep j) (hBox j) (hpLead_inj_j j)
      (hp0_upper j) (fun k hk ↦ (hpk_mem j k hk).1)
  have hdisj_out : ∀ (j : Fin N) (k : Fin (m j)) (j' : Fin N) (k' : Fin (m j')),
      pLead j k ≠ D.outputs j' k' := fun j k j' k' heq ↦ by
    have hle := norm_output_le_sum D j' k'
    have hgt := hpLead_norm j k
    rw [heq] at hgt
    linarith
  obtain ⟨T_int, hlen_int, hlr_int, _, hrange_int⟩ :=
    exists_interpolation_transformer Z D.outputs pLead hZ_range hpLead_inj hdisj_out
  let S : ℕ := ∑ j : Fin N, m j
  let L : ℕ := 2 * S + 2 * N + 1
  let T_raw : Transformer d 4 := T_sep ++ T_lead ++ T_col ++ T_int
  have hN_pos : 0 < N := NeZero.pos N
  have hraw_len : T_raw.length ≤ L := by
    have hlead_len : T_lead.length = 1 + S := by
      rw [length_ffChainToIdTransformer, hlen_ffs]
    have hcol_len : T_col.length = 1 := rfl
    simp only [T_raw, List.length_append, hlead_len, hcol_len, hlen_int]
    omega
  let T : Transformer d 4 := T_raw.padBlocks L
  have hTL : T.length = L := Transformer.length_padBlocks hraw_len
  have hT_lr : T.IsLowRankOrScalar := by
    refine Transformer.isLowRankOrScalar_padBlocks L ?_
    simp only [T_raw, Transformer.isLowRankOrScalar_append]
    refine ⟨⟨⟨hlr_sep, isLowRankOrScalar_ffChainToIdTransformer ffs⟩, ?_⟩, hlr_int⟩
    simp [T_col, isLowRankOrScalar_hardmaxCollapseBlock]
  have hS_ge_N : N ≤ S := sum_outputs_ge_N hD.outputs_pos
  have hL_le : L ≤ 5 * S := by dsimp [L]; omega
  have hrange : ∀ j : Fin N, Set.range (T.evalHardmax (D.inputs j)) = Set.range (D.outputs j) :=
    fun j ↦ by
      simp only [T, T_raw, Transformer.evalHardmax_padBlocks, Transformer.evalHardmax_append]
      exact hrange_int j
  refine ⟨T, hTL, hT_lr, effectiveParamCount_le_65 hd T hTL hL_le, hrange,
    fun j ↦ ?_⟩
  rw [hrange j, Metric.hausdorffDist_self_zero]

/-! ### Section 1.3 & Section 6: Exact Interpolation with Softmax Transformers (Theorem 1.8) -/

/-- For $d \ge 2$, $N \ge 1$, and any admissible sequential dataset $D$ in $\mathbb{R}^d$, there
exists a positive temperature threshold $\tau^\star > 0$ such that for every $0 < \tau < \tau^\star$
there exists a width-$4$, low-rank/scalar softmax transformer of exact block depth
$2 \sum_{j=1}^N m_j + 3 N$ and at most $65 d \sum_{j=1}^N m_j$ effective parameters that maps each
input sequence $X^j$ at temperature $\tau$ onto the exact target token set $Y^j$ (equivalently, at
zero Hausdorff distance). -/
theorem exists_softmax_interpolating_transformer {d N : ℕ} [NeZero N] (hd : 2 ≤ d)
    {n m : Fin N → ℕ} (D : SeqDataset d N n m) (hD : IsAdmissibleDataset D) :
    ∃ τStar : ℝ, 0 < τStar ∧
      ∀ τ : ℝ, 0 < τ → τ < τStar →
        ∃ T : Transformer d 4,
          T.length = 2 * (∑ j : Fin N, m j) + 3 * N ∧
          T.IsLowRankOrScalar ∧
          Transformer.effectiveParamCount d 4 T ≤ 65 * (d * ∑ j : Fin N, m j) ∧
          (∀ j : Fin N, Set.range (T.evalSoftmax τ (D.inputs j)) = Set.range (D.outputs j)) ∧
          (∀ j : Fin N,
            Metric.hausdorffDist (Set.range (T.evalSoftmax τ (D.inputs j)))
              (Set.range (D.outputs j)) = 0) := by
  have _ : NeZero d := ⟨by omega⟩
  have hn : ∀ j : Fin N, NeZero (n j) := hD.neZero_inputs
  obtain ⟨T_sep, τ₀, hτ₀_pos, hlen_sep, hlr_sep, hinj0, _, htend_sep, hsep_τ⟩ :=
    exists_softmax_separation_transformer hn D.inputs hD.inputs_tokens_injective
      hD.inputs_pairwise_distinct zero_lt_one
  let X₀ : ∀ j : Fin N, TokenSeq d (n j) := fun j ↦ T_sep.evalHardmax (D.inputs j)
  let Xτ : ℝ → ∀ j : Fin N, TokenSeq d (n j) := fun τ j ↦ T_sep.evalSoftmax τ (D.inputs j)
  let M_box : ℝ := 1 + ∑ j : Fin N, ∑ i : Fin (n j), ‖X₀ j i‖
  have hM_box_ge : 1 ≤ M_box := by
    have hsum : 0 ≤ ∑ j : Fin N, ∑ i : Fin (n j), ‖X₀ j i‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [M_box]; linarith
  have hX₀_norm : ∀ (j : Fin N) (i : Fin (n j)), ‖X₀ j i‖ ≤ M_box - 1 := fun j i ↦ by
    have h₁ : ‖X₀ j i‖ ≤ ∑ i' : Fin (n j), ‖X₀ j i'‖ :=
      Finset.single_le_sum (f := fun i' : Fin (n j) ↦ ‖X₀ j i'‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have h₂ : ∑ i' : Fin (n j), ‖X₀ j i'‖ ≤ ∑ j' : Fin N, ∑ i' : Fin (n j'), ‖X₀ j' i'‖ :=
      Finset.single_le_sum (f := fun j' : Fin N ↦ ∑ i' : Fin (n j'), ‖X₀ j' i'‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    dsimp [M_box]; linarith
  let u : Token d := (M_box + 1) • onesVec d
  let a₁ : ℝ := 1
  let a₂ : ℝ := 2 * M_box + 1
  have ha₁_pos : 0 < a₁ := zero_lt_one
  have ha₁₂_lt : a₁ < a₂ := by dsimp [a₁, a₂]; linarith
  have hmem_box_of_norm : ∀ x : Token d, ‖x‖ ≤ M_box → x + u ∈ closedHypercube d a₁ a₂ := by
    intro x hx
    rw [mem_closedHypercube_iff]
    intro c
    have habs := abs_le.mp ((abs_ofLp_le_norm' x c).trans hx)
    have hadd : (x + u).ofLp c = x.ofLp c + (M_box + 1) := by simp [u, ofLp_onesVec]
    rw [hadd]; dsimp [a₁, a₂]; constructor <;> linarith
  have hBox0 : ∀ (j : Fin N) (i : Fin (n j)), X₀ j i + u ∈ closedHypercube d a₁ a₂ :=
    fun j i ↦ hmem_box_of_norm _ ((hX₀_norm j i).trans (by linarith))
  let M_out : ℝ := ∑ j : Fin N, ∑ k : Fin (m j), ‖D.outputs j k‖
  have hM_out : 0 ≤ M_out :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨w, R, lamLead, pLead, hw_neg, hw_norm, _, hlam_pos, hlam_sep, hp0_eq, hp0_upper,
      hpk_mem, hp_sep, _, hpLead_inj, _⟩ :=
    exists_delta_separated_leader_targets hd hD.outputs_pos (lt_trans ha₁_pos ha₁₂_lt)
      zero_lt_one hM_out
  have hpLead_inj_j : ∀ j : Fin N, Function.Injective (pLead j) := fun j k₁ k₂ heq ↦ by
    have hp := @hpLead_inj ⟨j, k₁⟩ ⟨j, k₂⟩ heq
    exact eq_of_heq (Sigma.mk.inj_iff.mp hp).2
  have hpLead_out : ∀ (j : Fin N) (k : Fin (m j)), pLead j k ∉ closedHypercube d a₁ a₂ :=
    fun j k ↦ not_mem_closedHypercube_of_leader_targets (hD.outputs_pos j) ha₁_pos (hp0_upper j)
      (fun k' hk' ↦ (hpk_mem j k' hk').1) k
  let Z_placed : ℝ → ∀ j : Fin N, TokenSeq d (n j) :=
    fun τ j ↦ leaderPlacedSeq (Xτ τ j) u (pLead j)
  let Z_placed₀ : ∀ j : Fin N, TokenSeq d (n j) :=
    fun j ↦ leaderPlacedSeq (X₀ j) u (pLead j)
  have htend_placed : ∀ j : Fin N,
      Filter.Tendsto (fun τ : ℝ ↦ Z_placed τ j)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Z_placed₀ j)) := fun j ↦ by
    rw [tendsto_pi_nhds]
    intro i
    by_cases hi : i.val < m j
    · simp only [Z_placed, Z_placed₀, leaderPlacedSeq_apply_of_lt _ _ _ hi]
      exact tendsto_const_nhds
    · simp only [Z_placed, Z_placed₀, leaderPlacedSeq_apply_of_le _ _ _ (not_lt.mp hi)]
      exact ((tendsto_pi_nhds.mp (htend_sep j)) i).add tendsto_const_nhds
  let saCol : SALayer d := ⟨0, 1, 1⟩
  have hsaCol_lr : saCol.IsLowRankOrScalar :=
    ⟨⟨1, by simp [saCol]⟩, Or.inl ⟨1, by simp [saCol]⟩⟩
  have htend_col : ∀ j : Fin N,
      Filter.Tendsto (fun τ : ℝ ↦ saCol.evalSoftmax τ (Z_placed τ j))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (saCol.evalHardmax (Z_placed₀ j))) := fun j ↦ by
    refine saCol.tendsto_evalSoftmax_of_hardmaxCluster_eq_singleton (htend_placed j) fun i ↦ ?_
    have hcl := hardmaxCluster_leaderPlacedSeq (hD.outputs_pos j) (hD.outputs_le_inputs j)
      ha₁_pos ha₁₂_lt.le (hinj0 j) (hBox0 j) (hpLead_inj_j j) (hp0_upper j)
      (fun k hk ↦ (hpk_mem j k hk).1) i
    change ∃ j_cl : Fin (n j), hardmaxCluster (Z_placed₀ j) 1 i = {j_cl}
    rw [hcl]
    split_ifs <;> exact ⟨_, rfl⟩
  let targetTok : ∀ j : Fin N, Fin (n j) → Token d := fun j i ↦
    if hi : i.val < m j then pLead j ⟨i.val, hi⟩ else pLead j ⟨0, hD.outputs_pos j⟩
  have hcol_lim_eq : ∀ (j : Fin N) (i : Fin (n j)),
      saCol.evalHardmax (Z_placed₀ j) i = targetTok j i := fun j i ↦ by
    have hblk : saCol.evalHardmax (Z_placed₀ j) =
        (hardmaxCollapseBlock d 4).evalHardmax (Z_placed₀ j) := by
      rw [hardmaxCollapseBlock_def]
      change saCol.evalHardmax (Z_placed₀ j) =
        saCol.evalHardmax ((FFLayer.id d 4).evalSeq (Z_placed₀ j))
      rw [FFLayer.evalSeq_id]
    let i₀ : Fin (n j) := ⟨0, lt_of_lt_of_le (hD.outputs_pos j) (hD.outputs_le_inputs j)⟩
    rw [hblk, evalHardmax_hardmaxCollapseBlock_leaderPlacedSeq 4 (hD.outputs_pos j)
      (hD.outputs_le_inputs j) ha₁_pos ha₁₂_lt.le (hinj0 j) (hBox0 j) (hpLead_inj_j j)
      (hp0_upper j) (fun k hk ↦ (hpk_mem j k hk).1)]
    change (if i ∈ leaderIndexSet (m j) (n j) then Z_placed₀ j i else Z_placed₀ j i₀) =
      targetTok j i
    dsimp only [targetTok]
    by_cases hi : i.val < m j
    · have hmem : i ∈ leaderIndexSet (m j) (n j) := mem_leaderIndexSet_iff.mpr hi
      simp only [hmem, hi, ↓reduceIte, ↓reduceDIte]
      exact leaderPlacedSeq_apply_of_lt (X₀ j) u (pLead j) hi
    · have hnot : i ∉ leaderIndexSet (m j) (n j) := by rwa [mem_leaderIndexSet_iff]
      have h0_lt : i₀.val < m j := hD.outputs_pos j
      simp only [hnot, hi, ↓reduceIte, ↓reduceDIte]
      exact leaderPlacedSeq_apply_of_lt (X₀ j) u (pLead j) h0_lt
  let TokIdx := (j : Fin N) × Fin (n j)
  have hev_ball : ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ p : TokIdx, ‖saCol.evalSoftmax τ (Z_placed τ p.1) p.2 - targetTok p.1 p.2‖ < 1 := by
    refine Filter.eventually_all.mpr fun p ↦ ?_
    have hp_tend : Filter.Tendsto (fun τ : ℝ ↦ saCol.evalSoftmax τ (Z_placed τ p.1) p.2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (targetTok p.1 p.2)) := by
      rw [← hcol_lim_eq p.1 p.2]
      exact (tendsto_pi_nhds.mp (htend_col p.1)) p.2
    filter_upwards [hp_tend.eventually (Metric.ball_mem_nhds (targetTok p.1 p.2) zero_lt_one)]
      with τ hτ
    simpa only [Metric.mem_ball, dist_eq_norm] using hτ
  obtain ⟨τ₁, hτ₁_pos, hτ₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_ball
  refine ⟨min τ₀ τ₁, lt_min hτ₀_pos hτ₁_pos, fun τ hτ_pos hτ_lt ↦ ?_⟩
  have hτ_lt₀ : τ < τ₀ := lt_of_lt_of_le hτ_lt (min_le_left _ _)
  have hτ_lt₁ : τ < τ₁ := lt_of_lt_of_le hτ_lt (min_le_right _ _)
  obtain ⟨hinjτ, hdisjτ, hcloseτ⟩ := hsep_τ τ hτ_pos hτ_lt₀
  have hXτ_inj : Function.Injective (fun p : TokIdx ↦ Xτ τ p.1 p.2) :=
    sigma_injective_of_injective_and_disjoint hinjτ hdisjτ
  have hBoxτ : ∀ (j : Fin N) (i : Fin (n j)), Xτ τ j i + u ∈ closedHypercube d a₁ a₂ :=
    fun j i ↦ hmem_box_of_norm _ (by
      have htri : ‖Xτ τ j i‖ ≤ ‖Xτ τ j i - X₀ j i‖ + ‖X₀ j i‖ := by
        simpa only [sub_add_cancel] using norm_add_le (Xτ τ j i - X₀ j i) (X₀ j i)
      linarith [hcloseτ j i, hX₀_norm j i])
  obtain ⟨ffs, hffs_ne, hlen_ffs, heval_ffs⟩ :=
    exists_leader_placement_ff_chain hD.outputs_le_inputs (Xτ τ) hXτ_inj u hBoxτ pLead
      hpLead_inj hpLead_out
  let T_leadSA : Transformer d 4 := ffChainWithLastSA ffs saCol
  let Z : ∀ j : Fin N, TokenSeq d (n j) := fun j ↦ T_leadSA.evalSoftmax τ (Xτ τ j)
  have hZ_eq : ∀ j : Fin N, Z j = saCol.evalSoftmax τ (Z_placed τ j) := fun j ↦ by
    dsimp only [Z, T_leadSA, Z_placed]
    rw [evalSoftmax_ffChainWithLastSA τ hffs_ne saCol, heval_ffs j]
  have hballτ : ∀ (j : Fin N) (i : Fin (n j)), ‖Z j i - targetTok j i‖ < 1 := by
    have hmem : τ ∈ Metric.ball (0 : ℝ) τ₁ ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]; exact hτ_lt₁, hτ_pos⟩
    intro j i
    rw [hZ_eq j]
    exact hτ₁_sub hmem ⟨j, i⟩
  have hZ_primary : ∀ (j : Fin N) (i : Fin (n j)),
      (i.val = 0 ∨ m j ≤ i.val) → ‖Z j i - pLead j ⟨0, hD.outputs_pos j⟩‖ < 1 := by
    intro j i hprim
    have htarget : targetTok j i = pLead j ⟨0, hD.outputs_pos j⟩ := by
      rcases hprim with h0 | hge
      · have hi : i.val < m j := h0 ▸ hD.outputs_pos j
        simp only [targetTok, hi, ↓reduceDIte]
        exact congrArg (pLead j) (Fin.ext h0)
      · simp [targetTok, not_lt.mpr hge]
    simpa only [htarget] using hballτ j i
  have hZ_secondary : ∀ (j : Fin N) (i : Fin (n j)) (hi : i.val < m j),
      0 < i.val → ‖Z j i - pLead j ⟨i.val, hi⟩‖ < 1 := by
    intro j i hi _
    have htarget : targetTok j i = pLead j ⟨i.val, hi⟩ := by simp [targetTok, hi]
    simpa only [htarget] using hballτ j i
  obtain ⟨T_col, rep, hlen_col, hlr_col, hcol_sm_eq, hcol_range, hrep_inj, hrep_norm⟩ :=
    exists_softmax_ball_collapse_transformer hD.outputs_pos hD.outputs_le_inputs hw_neg hw_norm
      zero_lt_one hM_out hlam_pos hlam_sep hp0_eq (fun j k hk ↦ (hpk_mem j k hk).2) hp_sep Z
      hZ_primary hZ_secondary
  let Z_col : ∀ j : Fin N, TokenSeq d (n j) := fun j ↦ T_col.evalSoftmax τ (Z j)
  have hZ_col_range : ∀ j : Fin N, Set.range (Z_col j) = Set.range (rep j) := fun j ↦ by
    dsimp only [Z_col]
    rw [hcol_sm_eq τ j, hcol_range j]
  have hdisj_rep : ∀ (j : Fin N) (k : Fin (m j)) (j' : Fin N) (k' : Fin (m j')),
      rep j k ≠ D.outputs j' k' := fun j k j' k' heq ↦ by
    have hle := norm_output_le_sum D j' k'
    have hgt := hrep_norm j k
    rw [heq] at hgt
    linarith
  obtain ⟨T_int, hlen_int, hlr_int, hint_sm_eq, hint_range⟩ :=
    exists_interpolation_transformer Z_col D.outputs rep hZ_col_range hrep_inj hdisj_rep
  let S : ℕ := ∑ j : Fin N, m j
  let L : ℕ := 2 * S + 3 * N
  let T_raw : Transformer d 4 := T_sep ++ T_leadSA ++ T_col ++ T_int
  have hN_pos : 0 < N := NeZero.pos N
  have hraw_len : T_raw.length ≤ L := by
    have hlead_len : T_leadSA.length = 1 + S := by
      rw [length_ffChainWithLastSA, hlen_ffs]
    simp only [T_raw, List.length_append, hlead_len, hlen_col, hlen_int]
    omega
  let T : Transformer d 4 := T_raw.padBlocks L
  have hTL : T.length = L := Transformer.length_padBlocks hraw_len
  have hT_lr : T.IsLowRankOrScalar := by
    refine Transformer.isLowRankOrScalar_padBlocks L ?_
    simp only [T_raw, Transformer.isLowRankOrScalar_append]
    exact ⟨⟨⟨hlr_sep, isLowRankOrScalar_ffChainWithLastSA ffs hsaCol_lr⟩, hlr_col⟩, hlr_int⟩
  have hS_ge_N : N ≤ S := sum_outputs_ge_N hD.outputs_pos
  have hL_le : L ≤ 5 * S := by dsimp [L]; omega
  have hrange : ∀ j : Fin N, Set.range (T.evalSoftmax τ (D.inputs j)) = Set.range (D.outputs j) :=
    fun j ↦ by
      simp only [T, T_raw, Transformer.evalSoftmax_padBlocks, Transformer.evalSoftmax_append]
      change Set.range (T_int.evalSoftmax τ (Z_col j)) = Set.range (D.outputs j)
      rw [hint_sm_eq τ j, hint_range j]
  refine ⟨T, hTL, hT_lr, effectiveParamCount_le_65 hd T hTL hL_le, hrange,
    fun j ↦ ?_⟩
  rw [hrange j, Metric.hausdorffDist_self_zero]

/-- Normalized temperature corollary ($\tau = 1$, `sn-article.tex` line 331): rescaling each
attention score matrix $A \mapsto \tau^{-1} A$ absorbs any $0 < \tau < \tau^\star$ into the
transformer parameters while preserving depth, low-rank/scalar structure, and parameter count. -/
theorem exists_softmax_interpolating_transformer_tau_one {d N : ℕ} [NeZero N] (hd : 2 ≤ d)
    {n m : Fin N → ℕ} (D : SeqDataset d N n m) (hD : IsAdmissibleDataset D) :
    ∃ T : Transformer d 4,
      T.length = 2 * (∑ j : Fin N, m j) + 3 * N ∧
      T.IsLowRankOrScalar ∧
      Transformer.effectiveParamCount d 4 T ≤ 65 * (d * ∑ j : Fin N, m j) ∧
      (∀ j : Fin N, Set.range (T.evalSoftmax 1 (D.inputs j)) = Set.range (D.outputs j)) ∧
      (∀ j : Fin N,
        Metric.hausdorffDist (Set.range (T.evalSoftmax 1 (D.inputs j)))
          (Set.range (D.outputs j)) = 0) := by
  obtain ⟨τStar, hτStar_pos, hEx⟩ := exists_softmax_interpolating_transformer hd D hD
  have hhalf_pos : 0 < τStar / 2 := half_pos hτStar_pos
  have hhalf_lt : τStar / 2 < τStar := half_lt_self hτStar_pos
  obtain ⟨T, hlen, hlr, hparam, hrange, hdist⟩ := hEx (τStar / 2) hhalf_pos hhalf_lt
  refine ⟨T.rescaleTemp (τStar / 2), ?_, Transformer.isLowRankOrScalar_rescaleTemp hhalf_pos hlr,
    ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · simpa [Transformer.length_rescaleTemp] using hlen
  · simpa [Transformer.effectiveParamCount_rescaleTemp] using hparam
  · simpa [Transformer.evalSoftmax_one_rescaleTemp] using hrange j
  · simpa [Transformer.evalSoftmax_one_rescaleTemp] using hdist j

/-! ### Section 1.2 (Assumption 1.5): Deduplication under Dataset Consistency -/

private lemma range_comp_equiv {α β γ : Type*} (f : β → γ) (e : α ≃ β) :
    Set.range (f ∘ e) = Set.range f :=
  Set.ext fun _ ↦ ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨e.symm b, by simpa using hb⟩⟩

private lemma exists_equiv_comp_eq_of_range_eq {d n₁ n₂ : ℕ}
    {X₁ : TokenSeq d n₁} {X₂ : TokenSeq d n₂}
    (h₁ : Function.Injective X₁) (h₂ : Function.Injective X₂)
    (heq : Set.range X₁ = Set.range X₂) :
    ∃ e : Fin n₁ ≃ Fin n₂, X₁ = X₂ ∘ e := by
  classical
  have hfwd : ∀ i : Fin n₁, ∃ j : Fin n₂, X₂ j = X₁ i :=
    fun i ↦ Set.mem_range.mp (heq ▸ Set.mem_range_self i)
  have hbwd : ∀ j : Fin n₂, ∃ i : Fin n₁, X₁ i = X₂ j :=
    fun j ↦ Set.mem_range.mp (heq.symm ▸ Set.mem_range_self j)
  let f : Fin n₁ → Fin n₂ := fun i ↦ Classical.choose (hfwd i)
  let g : Fin n₂ → Fin n₁ := fun j ↦ Classical.choose (hbwd j)
  have hf : ∀ i, X₂ (f i) = X₁ i := fun i ↦ Classical.choose_spec (hfwd i)
  have hg : ∀ j, X₁ (g j) = X₂ j := fun j ↦ Classical.choose_spec (hbwd j)
  refine ⟨⟨f, g, fun i ↦ h₁ ((hg (f i)).trans (hf i)),
    fun j ↦ h₂ ((hf (g j)).trans (hg j))⟩, funext fun i ↦ (hf i).symm⟩

private lemma exists_dedup_dataset {d N : ℕ} [NeZero N] {n m : Fin N → ℕ}
    (D : SeqDataset d N n m)
    (hm_pos : ∀ j : Fin N, 0 < m j) (hmn : ∀ j : Fin N, m j ≤ n j)
    (hin_inj : ∀ j : Fin N, Function.Injective (D.inputs j))
    (hout_inj : ∀ j : Fin N, Function.Injective (D.outputs j)) :
    ∃ (N' : ℕ) (rep : Fin N' → Fin N)
      (D' : SeqDataset d N' (fun k ↦ n (rep k)) (fun k ↦ m (rep k))),
      0 < N' ∧ N' ≤ N ∧
      (∑ k : Fin N', m (rep k)) ≤ ∑ j : Fin N, m j ∧
      IsAdmissibleDataset D' ∧
      (∀ k : Fin N', D'.inputs k = D.inputs (rep k) ∧ D'.outputs k = D.outputs (rep k)) ∧
      (∀ j : Fin N, ∃ k : Fin N', Set.range (D.inputs (rep k)) = Set.range (D.inputs j)) := by
  classical
  let keep : Fin N → Prop :=
    fun j ↦ ∀ j' : Fin N, j' < j → Set.range (D.inputs j') ≠ Set.range (D.inputs j)
  let N' : ℕ := Fintype.card {j : Fin N // keep j}
  let e : {j : Fin N // keep j} ≃ Fin N' := Fintype.equivFin {j : Fin N // keep j}
  let rep : Fin N' → Fin N := fun k ↦ (e.symm k).1
  let D' : SeqDataset d N' (fun k ↦ n (rep k)) (fun k ↦ m (rep k)) :=
    { inputs := fun k ↦ D.inputs (rep k)
      outputs := fun k ↦ D.outputs (rep k) }
  have hkeep0 : keep 0 := fun j' hj' ↦ False.elim (Nat.not_lt_zero _ hj')
  have hN'_pos : 0 < N' := by
    let _ : Nonempty {j : Fin N // keep j} := ⟨⟨0, hkeep0⟩⟩
    exact Fintype.card_pos
  have hN'_le : N' ≤ N := by
    simpa [N', Fintype.card_fin] using Fintype.card_subtype_le keep
  have hrep_inj : Function.Injective rep := fun k₁ k₂ h ↦ e.symm.injective (Subtype.ext h)
  have hsum_le : (∑ k : Fin N', m (rep k)) ≤ ∑ j : Fin N, m j := by
    calc (∑ k : Fin N', m (rep k))
        = ∑ j ∈ Finset.univ.image rep, m j := by
          rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ hrep_inj h)]
      _ ≤ ∑ j : Fin N, m j :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hD' : IsAdmissibleDataset D' :=
    { outputs_pos := fun k ↦ hm_pos (rep k)
      outputs_le_inputs := fun k ↦ hmn (rep k)
      inputs_pairwise_distinct := fun k₁ k₂ hne heq ↦ by
        have hne_rep : rep k₁ ≠ rep k₂ := fun h ↦ hne (hrep_inj h)
        rcases lt_trichotomy (rep k₁) (rep k₂) with hlt | heq' | hgt
        · exact (e.symm k₂).2 (rep k₁) hlt heq
        · exact hne_rep heq'
        · exact (e.symm k₁).2 (rep k₂) hgt heq.symm
      inputs_tokens_injective := fun k ↦ hin_inj (rep k)
      outputs_tokens_injective := fun k ↦ hout_inj (rep k) }
  refine ⟨N', rep, D', hN'_pos, hN'_le, hsum_le, hD', fun _ ↦ ⟨rfl, rfl⟩, fun j ↦ ?_⟩
  let S : Finset (Fin N) :=
    Finset.univ.filter fun j' : Fin N ↦ Set.range (D.inputs j') = Set.range (D.inputs j)
  have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
  let j₀ : Fin N := S.min' ⟨j, hj_mem⟩
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S ⟨j, hj_mem⟩
  have hj₀_eq : Set.range (D.inputs j₀) = Set.range (D.inputs j) :=
    (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_keep : keep j₀ := by
    intro j' hj' heq'
    have hj'_mem : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j', heq'.trans hj₀_eq⟩
    exact absurd (Finset.min'_le S j' hj'_mem) (not_le_of_gt hj')
  refine ⟨e ⟨j₀, hj₀_keep⟩, ?_⟩
  dsimp only [rep]
  rw [e.symm_apply_apply]
  exact hj₀_eq

private lemma range_dedup_eval_eq {d N N' : ℕ} {n m : Fin N → ℕ}
    {D : SeqDataset d N n m} {rep : Fin N' → Fin N}
    {D' : SeqDataset d N' (fun k ↦ n (rep k)) (fun k ↦ m (rep k))}
    (hin_inj : ∀ j : Fin N, Function.Injective (D.inputs j))
    (hcons : ∀ j j' : Fin N, Set.range (D.inputs j) = Set.range (D.inputs j') →
      Set.range (D.outputs j) = Set.range (D.outputs j'))
    (hD'_eq : ∀ k : Fin N', D'.inputs k = D.inputs (rep k) ∧ D'.outputs k = D.outputs (rep k))
    (hrep_cov : ∀ j : Fin N, ∃ k : Fin N', Set.range (D.inputs (rep k)) = Set.range (D.inputs j))
    (eval : ∀ {n₀ : ℕ}, TokenSeq d n₀ → TokenSeq d n₀)
    (hequiv : ∀ {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) (X : TokenSeq d n₂),
      eval (X ∘ e) = eval X ∘ e)
    (hrange' : ∀ k : Fin N', Set.range (eval (D'.inputs k)) = Set.range (D'.outputs k))
    (j : Fin N) :
    Set.range (eval (D.inputs j)) = Set.range (D.outputs j) := by
  obtain ⟨k, hk⟩ := hrep_cov j
  obtain ⟨e, he⟩ := exists_equiv_comp_eq_of_range_eq (hin_inj j) (hin_inj (rep k)) hk.symm
  rw [he, hequiv e (D.inputs (rep k)), range_comp_equiv]
  have hk_range : Set.range (eval (D.inputs (rep k))) = Set.range (D.outputs (rep k)) := by
    simpa only [(hD'_eq k).1, (hD'_eq k).2] using hrange' k
  exact hk_range.trans (hcons (rep k) j hk)

/-- Deduplicated hardmax sequence interpolation (`sn-article.tex` line 278): Assumption 1.5(i)
(pairwise distinct input sequences) can be weakened to dataset consistency
($\mathrm{range}(X^j) = \mathrm{range}(X^{j'}) \implies \mathrm{range}(Y^j) =
\mathrm{range}(Y^{j'})$) by dropping duplicate pairs and padding blocks. -/
theorem exists_hardmax_interpolating_transformer_of_consistent {d N : ℕ} [NeZero N]
    (hd : 2 ≤ d) {n m : Fin N → ℕ} (D : SeqDataset d N n m)
    (hm_pos : ∀ j : Fin N, 0 < m j) (hmn : ∀ j : Fin N, m j ≤ n j)
    (hin_inj : ∀ j : Fin N, Function.Injective (D.inputs j))
    (hout_inj : ∀ j : Fin N, Function.Injective (D.outputs j))
    (hcons : ∀ j j' : Fin N,
      Set.range (D.inputs j) = Set.range (D.inputs j') →
      Set.range (D.outputs j) = Set.range (D.outputs j')) :
    ∃ T : Transformer d 4,
      T.length = 2 * (∑ j : Fin N, m j) + 2 * N + 1 ∧
      T.IsLowRankOrScalar ∧
      Transformer.effectiveParamCount d 4 T ≤ 65 * (d * ∑ j : Fin N, m j) ∧
      (∀ j : Fin N, Set.range (T.evalHardmax (D.inputs j)) = Set.range (D.outputs j)) ∧
      (∀ j : Fin N,
        Metric.hausdorffDist (Set.range (T.evalHardmax (D.inputs j)))
          (Set.range (D.outputs j)) = 0) := by
  obtain ⟨N', rep, D', hN'_pos, hN'_le, hsum_le, hD', hD'_eq, hrep_cov⟩ :=
    exists_dedup_dataset D hm_pos hmn hin_inj hout_inj
  have _ : NeZero N' := ⟨hN'_pos.ne'⟩
  obtain ⟨T', hTL', hlr', _, hrange', _⟩ :=
    exists_hardmax_interpolating_transformer hd D' hD'
  let S : ℕ := ∑ j : Fin N, m j
  let L : ℕ := 2 * S + 2 * N + 1
  have hT'_le : T'.length ≤ L := by
    rw [hTL']
    change 2 * (∑ k : Fin N', m (rep k)) + 2 * N' + 1 ≤ 2 * S + 2 * N + 1
    omega
  let T : Transformer d 4 := T'.padBlocks L
  have hTL : T.length = L := Transformer.length_padBlocks hT'_le
  have hT_lr : T.IsLowRankOrScalar := Transformer.isLowRankOrScalar_padBlocks L hlr'
  have hS_ge_N : N ≤ S := sum_outputs_ge_N hm_pos
  have hL_le : L ≤ 5 * S := by dsimp [L]; omega
  have hrange : ∀ j : Fin N, Set.range (T.evalHardmax (D.inputs j)) = Set.range (D.outputs j) :=
    range_dedup_eval_eq hin_inj hcons hD'_eq hrep_cov (fun X ↦ T.evalHardmax X)
      (fun e X ↦ T.evalHardmax_comp_equiv e X)
      (fun k ↦ by simpa only [T, Transformer.evalHardmax_padBlocks] using hrange' k)
  refine ⟨T, hTL, hT_lr, effectiveParamCount_le_65 hd T hTL hL_le, hrange, fun j ↦ ?_⟩
  rw [hrange j, Metric.hausdorffDist_self_zero]

/-- Deduplicated softmax sequence interpolation (`sn-article.tex` line 278): Assumption 1.5(i)
(pairwise distinct input sequences) can be weakened to dataset consistency
($\mathrm{range}(X^j) = \mathrm{range}(X^{j'}) \implies \mathrm{range}(Y^j) =
\mathrm{range}(Y^{j'})$) by dropping duplicate pairs and padding blocks. -/
theorem exists_softmax_interpolating_transformer_of_consistent {d N : ℕ} [NeZero N]
    (hd : 2 ≤ d) {n m : Fin N → ℕ} (D : SeqDataset d N n m)
    (hm_pos : ∀ j : Fin N, 0 < m j) (hmn : ∀ j : Fin N, m j ≤ n j)
    (hin_inj : ∀ j : Fin N, Function.Injective (D.inputs j))
    (hout_inj : ∀ j : Fin N, Function.Injective (D.outputs j))
    (hcons : ∀ j j' : Fin N,
      Set.range (D.inputs j) = Set.range (D.inputs j') →
      Set.range (D.outputs j) = Set.range (D.outputs j')) :
    ∃ τStar : ℝ, 0 < τStar ∧
      ∀ τ : ℝ, 0 < τ → τ < τStar →
        ∃ T : Transformer d 4,
          T.length = 2 * (∑ j : Fin N, m j) + 3 * N ∧
          T.IsLowRankOrScalar ∧
          Transformer.effectiveParamCount d 4 T ≤ 65 * (d * ∑ j : Fin N, m j) ∧
          (∀ j : Fin N, Set.range (T.evalSoftmax τ (D.inputs j)) = Set.range (D.outputs j)) ∧
          (∀ j : Fin N,
            Metric.hausdorffDist (Set.range (T.evalSoftmax τ (D.inputs j)))
              (Set.range (D.outputs j)) = 0) := by
  obtain ⟨N', rep, D', hN'_pos, hN'_le, hsum_le, hD', hD'_eq, hrep_cov⟩ :=
    exists_dedup_dataset D hm_pos hmn hin_inj hout_inj
  have _ : NeZero N' := ⟨hN'_pos.ne'⟩
  obtain ⟨τStar, hτStar_pos, hEx⟩ := exists_softmax_interpolating_transformer hd D' hD'
  refine ⟨τStar, hτStar_pos, fun τ hτ_pos hτ_lt ↦ ?_⟩
  obtain ⟨T', hTL', hlr', _, hrange', _⟩ := hEx τ hτ_pos hτ_lt
  let S : ℕ := ∑ j : Fin N, m j
  let L : ℕ := 2 * S + 3 * N
  have hT'_le : T'.length ≤ L := by
    rw [hTL']
    change 2 * (∑ k : Fin N', m (rep k)) + 3 * N' ≤ 2 * S + 3 * N
    omega
  let T : Transformer d 4 := T'.padBlocks L
  have hTL : T.length = L := Transformer.length_padBlocks hT'_le
  have hT_lr : T.IsLowRankOrScalar := Transformer.isLowRankOrScalar_padBlocks L hlr'
  have hS_ge_N : N ≤ S := sum_outputs_ge_N hm_pos
  have hL_le : L ≤ 5 * S := by dsimp [L]; omega
  have hrange : ∀ j : Fin N, Set.range (T.evalSoftmax τ (D.inputs j)) = Set.range (D.outputs j) :=
    range_dedup_eval_eq hin_inj hcons hD'_eq hrep_cov (fun X ↦ T.evalSoftmax τ X)
      (fun e X ↦ T.evalSoftmax_comp_equiv τ e X)
      (fun k ↦ by simpa only [T, Transformer.evalSoftmax_padBlocks] using hrange' k)
  refine ⟨T, hTL, hT_lr, effectiveParamCount_le_65 hd T hTL hL_le, hrange, fun j ↦ ?_⟩
  rw [hrange j, Metric.hausdorffDist_self_zero]

/-! ### Section 2: Tikhonov Regularized Training for Admissible Datasets -/

/-- For any admissible dataset $D$ in dimension $d \ge 2$, width $d' \ge 4$, and block depth
$L \ge 2 \sum_{j=1}^N m_j + 3 N$, there exists $\tau^\star > 0$ such that for every
$0 < \tau < \tau^\star$ the exact interpolating parameter set under `decodeTransformer d d' L` is
non-empty. -/
theorem nonempty_interpolatingParamSet_decodeTransformer {d d' L N : ℕ} [NeZero N]
    (hd : 2 ≤ d) (hd' : 4 ≤ d') {n m : Fin N → ℕ}
    (hL : 2 * (∑ j : Fin N, m j) + 3 * N ≤ L)
    (D : SeqDataset d N n m) (hD : IsAdmissibleDataset D) :
    ∃ τStar : ℝ, 0 < τStar ∧
      ∀ τ : ℝ, 0 < τ → τ < τStar →
        (interpolatingParamSet D (decodeTransformer d d' L) τ).Nonempty := by
  obtain ⟨τStar, hτStar_pos, hEx⟩ := exists_softmax_interpolating_transformer hd D hD
  refine ⟨τStar, hτStar_pos, fun τ hτ_pos hτ_lt ↦ ?_⟩
  obtain ⟨T₄, hT₄_len, _, _, hT₄_range, _⟩ := hEx τ hτ_pos hτ_lt
  let T' : Transformer d d' := (T₄.padWidth hd').padBlocks L
  have hT'_len : T'.length = L := by
    refine Transformer.length_padBlocks ?_
    rw [Transformer.length_padWidth, hT₄_len]
    exact hL
  obtain ⟨θ₀, hθ₀⟩ := decodeTransformer_surjective T' hT'_len
  refine ⟨θ₀, fun j ↦ ?_⟩
  rw [hθ₀]
  simp only [T', Transformer.evalSoftmax_padBlocks, Transformer.evalSoftmax_padWidth]
  exact hT₄_range j

/-- For any admissible dataset $D$ in dimension $d \ge 2$, width $d' \ge 4$, and block depth
$L \ge 2 \sum_{j=1}^N m_j + 3 N$, there exists $\tau^\star > 0$ such that for every
$0 < \tau < \tau^\star$ the exact interpolating parameter set under the low-rank/scalar parameter
decoding `decodeLowRankTransformer d d' L` (of Euclidean dimension
$L \cdot (2 d d' + d' + d + 4)$) is non-empty. -/
theorem nonempty_interpolatingParamSet_decodeLowRankTransformer {d d' L N : ℕ} [NeZero N]
    (hd : 2 ≤ d) (hd' : 4 ≤ d') {n m : Fin N → ℕ}
    (hL : 2 * (∑ j : Fin N, m j) + 3 * N ≤ L)
    (D : SeqDataset d N n m) (hD : IsAdmissibleDataset D) :
    ∃ τStar : ℝ, 0 < τStar ∧
      ∀ τ : ℝ, 0 < τ → τ < τStar →
        (interpolatingParamSet D (decodeLowRankTransformer d d' L) τ).Nonempty := by
  obtain ⟨τStar, hτStar_pos, hEx⟩ := exists_softmax_interpolating_transformer hd D hD
  refine ⟨τStar, hτStar_pos, fun τ hτ_pos hτ_lt ↦ ?_⟩
  obtain ⟨T₄, hT₄_len, hT₄_lr, _, hT₄_range, _⟩ := hEx τ hτ_pos hτ_lt
  let T' : Transformer d d' := (T₄.padWidth hd').padBlocks L
  have hT'_len : T'.length = L := by
    refine Transformer.length_padBlocks ?_
    rw [Transformer.length_padWidth, hT₄_len]
    exact hL
  have hT'_lr : T'.IsLowRankOrScalar :=
    Transformer.isLowRankOrScalar_padBlocks L
      ((Transformer.isLowRankOrScalar_padWidth hd' T₄).mpr hT₄_lr)
  obtain ⟨θ₀, hθ₀⟩ := exists_param_decodeLowRankTransformer_of_isLowRankOrScalar T' hT'_len hT'_lr
  refine ⟨θ₀, fun j ↦ ?_⟩
  rw [hθ₀]
  simp only [T', Transformer.evalSoftmax_padBlocks, Transformer.evalSoftmax_padWidth]
  exact hT₄_range j

/-- Combining exact softmax sequence interpolation with Tikhonov regularization convergence: for
any admissible dataset $D$ in dimension $d \ge 2$, width $d' \ge 4$, and block depth
$L \ge 2 \sum_{j=1}^N m_j + 3 N$, there exists $\tau^\star > 0$ such that for all
$0 < \tau < \tau^\star$, all four Tikhonov regularization convergence guarantees hold for the
squared Hausdorff loss and squared $\ell^2$ regularizer on `decodeTransformer d d' L`. -/
theorem exists_tikhonov_convergence_for_admissible_dataset {d d' L N : ℕ} [NeZero N]
    (hd : 2 ≤ d) (hd' : 4 ≤ d') {n m : Fin N → ℕ}
    (hL : 2 * (∑ j : Fin N, m j) + 3 * N ≤ L)
    (D : SeqDataset d N n m) (hD : IsAdmissibleDataset D) :
    let _ : ∀ j : Fin N, NeZero (n j) := hD.neZero_inputs
    let _ : ∀ j : Fin N, NeZero (m j) := hD.neZero_outputs
    ∃ τStar : ℝ, 0 < τStar ∧
      ∀ τ : ℝ, 0 < τ → τ < τStar →
        let T := decodeTransformer d d' L
        (∀ ε : ℝ, 0 < ε →
          ∃ θStar : Token (L * blockParamDim d d'),
            IsMinOn (tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer ε)
              Set.univ θStar) ∧
        (∃ θ₀Star ∈ interpolatingParamSet D T τ,
          IsMinOn l2SqRegularizer (interpolatingParamSet D T τ) θ₀Star) ∧
        (∀ (ε : ℝ) (θStar θ₀Star : Token (L * blockParamDim d d')), 0 < ε →
          IsMinOn (tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer ε)
            Set.univ θStar →
          θ₀Star ∈ interpolatingParamSet D T τ →
          tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer ε θStar ≤
            ε * l2SqRegularizer θ₀Star ∧ l2SqRegularizer θStar ≤ l2SqRegularizer θ₀Star) ∧
        (∀ (εSeq : ℕ → ℝ) (θSeq : ℕ → Token (L * blockParamDim d d')), (∀ k, 0 < εSeq k) →
          (∀ k,
            IsMinOn (tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer (εSeq k))
              Set.univ (θSeq k)) →
          ∃ θLim : Token (L * blockParamDim d d'), ∃ φ : ℕ → ℕ,
            StrictMono φ ∧ Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim)) ∧
        (∀ (εSeq : ℕ → ℝ) (θSeq : ℕ → Token (L * blockParamDim d d'))
            (θLim : Token (L * blockParamDim d d')) (φ : ℕ → ℕ),
          (∀ k, 0 < εSeq k) → Filter.Tendsto εSeq Filter.atTop (nhds 0) →
          (∀ k,
            IsMinOn (tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer (εSeq k))
              Set.univ (θSeq k)) →
          StrictMono φ → Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim) →
          θLim ∈ interpolatingParamSet D T τ ∧
            IsMinOn l2SqRegularizer (interpolatingParamSet D T τ) θLim) := by
  have _ : ∀ j : Fin N, NeZero (n j) := hD.neZero_inputs
  have _ : ∀ j : Fin N, NeZero (m j) := hD.neZero_outputs
  obtain ⟨τStar, hτStar_pos, hNonempty⟩ :=
    nonempty_interpolatingParamSet_decodeTransformer hd hd' hL D hD
  refine ⟨τStar, hτStar_pos, fun τ hτ_pos hτ_lt ↦ ?_⟩
  obtain ⟨θ₀, hθ₀⟩ := hNonempty τ hτ_pos hτ_lt
  refine ⟨fun ε hε ↦ ?_,
    tikhonov_regularization_convergence_sqHausdorff_l2 D (decodeTransformer d d' L) τ θ₀
      (fun j ↦ continuous_evalSoftmax_decodeTransformer τ (D.inputs j)) hθ₀⟩
  exact exists_isMinOn_tikhonovObjective D (decodeTransformer d d' L) τ
    (fun _ ↦ sqHausdorffLoss) l2SqRegularizer ε hε (fun _ Y ↦ sqHausdorffLoss_nonneg Y _)
    (fun j ↦ lowerSemicontinuous_sqHausdorffLoss_left (D.outputs j))
    (fun j ↦ continuous_evalSoftmax_decodeTransformer τ (D.inputs j))
    lowerSemicontinuous_l2SqRegularizer isCompact_sublevel_l2SqRegularizer

/-- Low-rank/scalar counterpart of `exists_tikhonov_convergence_for_admissible_dataset`
(`sn-article.tex` line 433 & lines 529–533): for any admissible dataset $D$ in dimension
$d \ge 2$, width $d' \ge 4$, and block depth $L \ge 2 \sum_{j=1}^N m_j + 3 N$, there exists
$\tau^\star > 0$ such that for every $0 < \tau < \tau^\star$, global minimizers of the
Tikhonov-regularized objective exist for all $\varepsilon > 0$ and satisfy all four convergence
guarantees of Proposition 2.1 on `decodeLowRankTransformer d d' L`. -/
theorem exists_tikhonov_convergence_lowRank_for_admissible_dataset {d d' L N : ℕ} [NeZero N]
    (hd : 2 ≤ d) (hd' : 4 ≤ d') {n m : Fin N → ℕ}
    (hL : 2 * (∑ j : Fin N, m j) + 3 * N ≤ L)
    (D : SeqDataset d N n m) (hD : IsAdmissibleDataset D) :
    let _ : ∀ j : Fin N, NeZero (n j) := hD.neZero_inputs
    let _ : ∀ j : Fin N, NeZero (m j) := hD.neZero_outputs
    ∃ τStar : ℝ, 0 < τStar ∧
      ∀ τ : ℝ, 0 < τ → τ < τStar →
        let T := decodeLowRankTransformer d d' L
        (∀ ε : ℝ, 0 < ε →
          ∃ θStar : Token (L * lowRankBlockParamDim d d'),
            IsMinOn (tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer ε)
              Set.univ θStar) ∧
        (∃ θ₀Star ∈ interpolatingParamSet D T τ,
          IsMinOn l2SqRegularizer (interpolatingParamSet D T τ) θ₀Star) ∧
        (∀ (ε : ℝ) (θStar θ₀Star : Token (L * lowRankBlockParamDim d d')), 0 < ε →
          IsMinOn (tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer ε)
            Set.univ θStar →
          θ₀Star ∈ interpolatingParamSet D T τ →
          tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer ε θStar ≤
            ε * l2SqRegularizer θ₀Star ∧ l2SqRegularizer θStar ≤ l2SqRegularizer θ₀Star) ∧
        (∀ (εSeq : ℕ → ℝ) (θSeq : ℕ → Token (L * lowRankBlockParamDim d d')), (∀ k, 0 < εSeq k) →
          (∀ k,
            IsMinOn (tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer (εSeq k))
              Set.univ (θSeq k)) →
          ∃ θLim : Token (L * lowRankBlockParamDim d d'), ∃ φ : ℕ → ℕ,
            StrictMono φ ∧ Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim)) ∧
        (∀ (εSeq : ℕ → ℝ) (θSeq : ℕ → Token (L * lowRankBlockParamDim d d'))
            (θLim : Token (L * lowRankBlockParamDim d d')) (φ : ℕ → ℕ),
          (∀ k, 0 < εSeq k) → Filter.Tendsto εSeq Filter.atTop (nhds 0) →
          (∀ k,
            IsMinOn (tikhonovObjective D T τ (fun _ ↦ sqHausdorffLoss) l2SqRegularizer (εSeq k))
              Set.univ (θSeq k)) →
          StrictMono φ → Filter.Tendsto (θSeq ∘ φ) Filter.atTop (nhds θLim) →
          θLim ∈ interpolatingParamSet D T τ ∧
            IsMinOn l2SqRegularizer (interpolatingParamSet D T τ) θLim) := by
  have _ : ∀ j : Fin N, NeZero (n j) := hD.neZero_inputs
  have _ : ∀ j : Fin N, NeZero (m j) := hD.neZero_outputs
  obtain ⟨τStar, hτStar_pos, hNonempty⟩ :=
    nonempty_interpolatingParamSet_decodeLowRankTransformer hd hd' hL D hD
  refine ⟨τStar, hτStar_pos, fun τ hτ_pos hτ_lt ↦ ?_⟩
  obtain ⟨θ₀, hθ₀⟩ := hNonempty τ hτ_pos hτ_lt
  refine ⟨fun ε hε ↦ ?_,
    tikhonov_regularization_convergence_lowRank_sqHausdorff_l2 D τ θ₀ hθ₀⟩
  exact exists_isMinOn_tikhonovObjective D (decodeLowRankTransformer d d' L) τ
    (fun _ ↦ sqHausdorffLoss) l2SqRegularizer ε hε (fun _ Y ↦ sqHausdorffLoss_nonneg Y _)
    (fun j ↦ lowerSemicontinuous_sqHausdorffLoss_left (D.outputs j))
    (fun j ↦ continuous_evalSoftmax_decodeLowRankTransformer τ (D.inputs j))
    lowerSemicontinuous_l2SqRegularizer isCompact_sublevel_l2SqRegularizer

/-! ### Section 7.2.2: Extension to Probability Vector Outputs -/

private lemma isAdmissibleDataset_probVector {V N : ℕ} {n : Fin N → ℕ}
    (hn : ∀ j : Fin N, 0 < n j) (X : ∀ j : Fin N, TokenSeq V (n j))
    (hX_inj : ∀ j : Fin N, Function.Injective (X j))
    (hX_dist : ∀ ⦃j j' : Fin N⦄, j ≠ j' → Set.range (X j) ≠ Set.range (X j'))
    (Y : Fin N → Token V) :
    IsAdmissibleDataset (⟨X, fun j _ ↦ Y j⟩ : SeqDataset V N n (fun _ ↦ 1)) where
  outputs_pos _ := zero_lt_one
  outputs_le_inputs := hn
  inputs_pairwise_distinct := hX_dist
  inputs_tokens_injective := hX_inj
  outputs_tokens_injective _ i₁ i₂ _ := Subsingleton.elim i₁ i₂

/-- Extension to probability vector outputs (Section 7.2.2, `sn-article.tex` lines 1185–1192):
for vocabulary size $V \ge 2$ (`d = V`), $N \ge 1$ admissible input sequences, and target
probability vectors $Y^1, \dots, Y^N \in \mathbb{R}^V$ with strictly positive entries summing
to $1$, there exists a width-$4$, low-rank/scalar hardmax transformer of block depth $4 N + 1$
and at most $65 V N$ effective parameters mapping each input sequence $X^j$ onto $\{Y^j\}$. -/
theorem exists_probVector_hardmax_interpolating_transformer {V N : ℕ} [NeZero N] (hV : 2 ≤ V)
    {n : Fin N → ℕ} (hn : ∀ j : Fin N, 0 < n j)
    (X : ∀ j : Fin N, TokenSeq V (n j))
    (hX_inj : ∀ j : Fin N, Function.Injective (X j))
    (hX_dist : ∀ ⦃j j' : Fin N⦄, j ≠ j' → Set.range (X j) ≠ Set.range (X j'))
    (Y : Fin N → Token V)
    (hY_pos : ∀ (j : Fin N) (c : Fin V), 0 < (Y j).ofLp c)
    (hY_sum : ∀ j : Fin N, ∑ c : Fin V, (Y j).ofLp c = 1) :
    ∃ T : Transformer V 4,
      T.length = 4 * N + 1 ∧
      T.IsLowRankOrScalar ∧
      Transformer.effectiveParamCount V 4 T ≤ 65 * (V * N) ∧
      (∀ j : Fin N, Set.range (T.evalHardmax (X j)) = {Y j}) ∧
      (∀ (j : Fin N) (i : Fin (n j)),
        (∀ c : Fin V, 0 < (T.evalHardmax (X j) i).ofLp c) ∧
        ∑ c : Fin V, (T.evalHardmax (X j) i).ofLp c = 1) := by
  let D : SeqDataset V N n (fun _ ↦ 1) := ⟨X, fun j _ ↦ Y j⟩
  obtain ⟨T, hTL, hlr, hparam, hrange, _⟩ :=
    exists_hardmax_interpolating_transformer hV D
      (isAdmissibleDataset_probVector hn X hX_inj hX_dist Y)
  have hsum : (∑ _j : Fin N, (1 : ℕ)) = N := by simp
  rw [hsum] at hTL hparam
  have hrange' : ∀ j : Fin N, Set.range (T.evalHardmax (X j)) = {Y j} := fun j ↦ by
    simpa only [D, Set.range_const] using hrange j
  refine ⟨T, by omega, hlr, hparam, hrange', fun j i ↦ ?_⟩
  have _ : NeZero (n j) := ⟨Nat.ne_of_gt (hn j)⟩
  rw [(range_eq_singleton_iff (T.evalHardmax (X j)) (Y j)).mp (hrange' j) i]
  exact ⟨hY_pos j, hY_sum j⟩

/-- Softmax counterpart of `exists_probVector_hardmax_interpolating_transformer` (Section 7.2.2,
`sn-article.tex` lines 1185–1192): there exists $\tau^\star > 0$ such that for all
$0 < \tau < \tau^\star$ there exists a width-$4$, low-rank/scalar softmax transformer of block
depth $5 N$ and at most $65 V N$ effective parameters mapping each input sequence $X^j$ onto
$\{Y^j\}$. -/
theorem exists_probVector_softmax_interpolating_transformer {V N : ℕ} [NeZero N] (hV : 2 ≤ V)
    {n : Fin N → ℕ} (hn : ∀ j : Fin N, 0 < n j)
    (X : ∀ j : Fin N, TokenSeq V (n j))
    (hX_inj : ∀ j : Fin N, Function.Injective (X j))
    (hX_dist : ∀ ⦃j j' : Fin N⦄, j ≠ j' → Set.range (X j) ≠ Set.range (X j'))
    (Y : Fin N → Token V)
    (hY_pos : ∀ (j : Fin N) (c : Fin V), 0 < (Y j).ofLp c)
    (hY_sum : ∀ j : Fin N, ∑ c : Fin V, (Y j).ofLp c = 1) :
    ∃ τStar : ℝ, 0 < τStar ∧
      ∀ τ : ℝ, 0 < τ → τ < τStar →
        ∃ T : Transformer V 4,
          T.length = 5 * N ∧
          T.IsLowRankOrScalar ∧
          Transformer.effectiveParamCount V 4 T ≤ 65 * (V * N) ∧
          (∀ j : Fin N, Set.range (T.evalSoftmax τ (X j)) = {Y j}) ∧
          (∀ (j : Fin N) (i : Fin (n j)),
            (∀ c : Fin V, 0 < (T.evalSoftmax τ (X j) i).ofLp c) ∧
            ∑ c : Fin V, (T.evalSoftmax τ (X j) i).ofLp c = 1) := by
  let D : SeqDataset V N n (fun _ ↦ 1) := ⟨X, fun j _ ↦ Y j⟩
  obtain ⟨τStar, hτStar_pos, hEx⟩ :=
    exists_softmax_interpolating_transformer hV D
      (isAdmissibleDataset_probVector hn X hX_inj hX_dist Y)
  have hsum : (∑ _j : Fin N, (1 : ℕ)) = N := by simp
  refine ⟨τStar, hτStar_pos, fun τ hτ_pos hτ_lt ↦ ?_⟩
  obtain ⟨T, hTL, hlr, hparam, hrange, _⟩ := hEx τ hτ_pos hτ_lt
  rw [hsum] at hTL hparam
  have hrange' : ∀ j : Fin N, Set.range (T.evalSoftmax τ (X j)) = {Y j} := fun j ↦ by
    simpa only [D, Set.range_const] using hrange j
  refine ⟨T, by omega, hlr, hparam, hrange', fun j i ↦ ?_⟩
  have _ : NeZero (n j) := ⟨Nat.ne_of_gt (hn j)⟩
  rw [(range_eq_singleton_iff (T.evalSoftmax τ (X j)) (Y j)).mp (hrange' j) i]
  exact ⟨hY_pos j, hY_sum j⟩

/-! ### Section 7.2.4: Causal / Masked Self-Attention Prefix Reformulation -/

private def prefixInputLen {N n : ℕ} (idx : Fin (N * n)) : ℕ :=
  (finProdFinEquiv.symm idx).2.val + 1

private def prefixDataset {d N n m : ℕ} [NeZero m]
    (D : SeqDataset d N (fun _ ↦ n) (fun _ ↦ m)) :
    SeqDataset d (N * n) prefixInputLen (fun _ ↦ 1) where
  inputs idx :=
    let jt := finProdFinEquiv.symm idx
    prefixSeq (D.inputs jt.1) jt.2
  outputs idx :=
    let jt := finProdFinEquiv.symm idx
    fun _ ↦ clampedTargetToken (D.outputs jt.1) jt.2.val

private lemma isAdmissibleDataset_prefixDataset {d N n m : ℕ} [NeZero m]
    (D : SeqDataset d N (fun _ ↦ n) (fun _ ↦ m)) (hD : IsAdmissibleDataset D)
    (hpref : ∀ ⦃j j' : Fin N⦄, j ≠ j' → ∀ t : Fin n,
      Set.range (prefixSeq (D.inputs j) t) ≠ Set.range (prefixSeq (D.inputs j') t)) :
    IsAdmissibleDataset (prefixDataset D) where
  outputs_pos _ := zero_lt_one
  outputs_le_inputs _ := Nat.succ_le_succ (Nat.zero_le _)
  inputs_tokens_injective idx i₁ i₂ heq := by
    let jt := finProdFinEquiv.symm idx
    have hinj := hD.inputs_tokens_injective jt.1 heq
    exact Fin.ext (by simpa using congrArg Fin.val hinj)
  outputs_tokens_injective _ i₁ i₂ _ := Subsingleton.elim i₁ i₂
  inputs_pairwise_distinct idx₁ idx₂ hne heq := by
    let jt₁ := finProdFinEquiv.symm idx₁
    let jt₂ := finProdFinEquiv.symm idx₂
    have hjt_ne : jt₁ ≠ jt₂ := (finProdFinEquiv.symm.injective).ne hne
    have hinj_pref : ∀ (j : Fin N) (t : Fin n), Function.Injective (prefixSeq (D.inputs j) t) :=
      fun j t a b hab ↦ Fin.ext (by simpa using congrArg Fin.val (hD.inputs_tokens_injective j hab))
    by_cases ht : jt₁.2 = jt₂.2
    · have hj_ne : jt₁.1 ≠ jt₂.1 := fun hj ↦ hjt_ne (Prod.ext hj ht)
      have heq' : Set.range (prefixSeq (D.inputs jt₁.1) jt₁.2) =
          Set.range (prefixSeq (D.inputs jt₂.1) jt₁.2) := by
        change Set.range (prefixSeq (D.inputs jt₁.1) jt₁.2) =
          Set.range (prefixSeq (D.inputs jt₂.1) jt₂.2) at heq
        rwa [← ht] at heq
      exact hpref hj_ne jt₁.2 heq'
    · have hcard₁ : (Set.range (prefixSeq (D.inputs jt₁.1) jt₁.2)).ncard = jt₁.2.val + 1 := by
        rw [Set.ncard_range_of_injective (hinj_pref jt₁.1 jt₁.2), Nat.card_fin]
      have hcard₂ : (Set.range (prefixSeq (D.inputs jt₂.1) jt₂.2)).ncard = jt₂.2.val + 1 := by
        rw [Set.ncard_range_of_injective (hinj_pref jt₂.1 jt₂.2), Nat.card_fin]
      have heq_card : jt₁.2.val + 1 = jt₂.2.val + 1 := by
        rw [← hcard₁, ← hcard₂]
        exact congrArg Set.ncard heq
      exact ht (Fin.ext (Nat.succ.inj heq_card))

private lemma prefixDataset_range_eval_eq {d N n m : ℕ} [NeZero m]
    (D : SeqDataset d N (fun _ ↦ n) (fun _ ↦ m))
    (eval : ∀ {k : ℕ}, TokenSeq d k → TokenSeq d k)
    (hrange : ∀ idx : Fin (N * n),
      Set.range (eval ((prefixDataset D).inputs idx)) =
        Set.range ((prefixDataset D).outputs idx))
    (j : Fin N) (t : Fin n) :
    Set.range (eval (prefixSeq (D.inputs j) t)) =
      {clampedTargetToken (D.outputs j) t.val} := by
  let idx : Fin (N * n) := finProdFinEquiv (j, t)
  have hidx :
      Set.range (eval (prefixSeq (D.inputs (finProdFinEquiv.symm idx).1)
        (finProdFinEquiv.symm idx).2)) =
      Set.range (fun _ : Fin 1 ↦ clampedTargetToken (D.outputs (finProdFinEquiv.symm idx).1)
        (finProdFinEquiv.symm idx).2.val) := hrange idx
  rw [finProdFinEquiv.symm_apply_apply (j, t)] at hidx
  simpa only [Set.range_const] using hidx

/-- Causal hardmax interpolation via the prefix dataset reformulation: for $d \ge 2$ and an
admissible dataset of $N$ sequences of length $n$ with outputs of length $m \le n$ whose equal-time
prefixes are pairwise distinct across distinct sequences, there exists a width-$4$, low-rank/scalar
transformer $T$ of block depth $4 N n + 1$ and at most $65 d N n$ effective parameters such that
`causalHardmaxFromPrefix T` maps every input sequence $X^j$ onto $Y^j$. -/
theorem exists_causal_hardmax_interpolating_transformer {d N n m : ℕ} [NeZero N] [NeZero n]
    [NeZero m] (hd : 2 ≤ d) (hmn : m ≤ n)
    (D : SeqDataset d N (fun _ ↦ n) (fun _ ↦ m)) (hD : IsAdmissibleDataset D)
    (hpref : ∀ ⦃j j' : Fin N⦄, j ≠ j' → ∀ t : Fin n,
      Set.range (prefixSeq (D.inputs j) t) ≠ Set.range (prefixSeq (D.inputs j') t)) :
    ∃ T : Transformer d 4,
      T.length = 4 * (N * n) + 1 ∧
      T.IsLowRankOrScalar ∧
      Transformer.effectiveParamCount d 4 T ≤ 65 * (d * (N * n)) ∧
      (∀ j : Fin N,
        Set.range (causalHardmaxFromPrefix T (D.inputs j)) = Set.range (D.outputs j)) := by
  have _ : NeZero (N * n) := ⟨Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne n)⟩
  obtain ⟨T, hTL, hlr, hparam, hrange, _⟩ :=
    exists_hardmax_interpolating_transformer hd (prefixDataset D)
      (isAdmissibleDataset_prefixDataset D hD hpref)
  have hsum : (∑ _idx : Fin (N * n), 1) = N * n := by simp
  rw [hsum] at hTL hparam
  refine ⟨T, by omega, hlr, hparam, fun j ↦ ?_⟩
  exact range_causalHardmaxFromPrefix_eq hmn T (D.inputs j) (D.outputs j)
    (prefixDataset_range_eval_eq D (fun X ↦ T.evalHardmax X) hrange j)

/-- Causal softmax interpolation via the prefix dataset reformulation: for $d \ge 2$ and an
admissible dataset of $N$ sequences of length $n$ with outputs of length $m \le n$ whose equal-time
prefixes are pairwise distinct across distinct sequences, there exists $\tau^\star > 0$ such that
for all $0 < \tau < \tau^\star$ there exists a width-$4$, low-rank/scalar transformer $T$ of block
depth $5 N n$ and at most $65 d N n$ effective parameters such that `causalSoftmaxFromPrefix τ T`
maps every input sequence $X^j$ onto $Y^j$. -/
theorem exists_causal_softmax_interpolating_transformer {d N n m : ℕ} [NeZero N] [NeZero n]
    [NeZero m] (hd : 2 ≤ d) (hmn : m ≤ n)
    (D : SeqDataset d N (fun _ ↦ n) (fun _ ↦ m)) (hD : IsAdmissibleDataset D)
    (hpref : ∀ ⦃j j' : Fin N⦄, j ≠ j' → ∀ t : Fin n,
      Set.range (prefixSeq (D.inputs j) t) ≠ Set.range (prefixSeq (D.inputs j') t)) :
    ∃ τStar : ℝ, 0 < τStar ∧
      ∀ τ : ℝ, 0 < τ → τ < τStar →
        ∃ T : Transformer d 4,
          T.length = 5 * (N * n) ∧
          T.IsLowRankOrScalar ∧
          Transformer.effectiveParamCount d 4 T ≤ 65 * (d * (N * n)) ∧
          (∀ j : Fin N,
            Set.range (causalSoftmaxFromPrefix τ T (D.inputs j)) = Set.range (D.outputs j)) := by
  have _ : NeZero (N * n) := ⟨Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne n)⟩
  obtain ⟨τStar, hτStar_pos, hEx⟩ :=
    exists_softmax_interpolating_transformer hd (prefixDataset D)
      (isAdmissibleDataset_prefixDataset D hD hpref)
  have hsum : (∑ _idx : Fin (N * n), 1) = N * n := by simp
  refine ⟨τStar, hτStar_pos, fun τ hτ_pos hτ_lt ↦ ?_⟩
  obtain ⟨T, hTL, hlr, hparam, hrange, _⟩ := hEx τ hτ_pos hτ_lt
  rw [hsum] at hTL hparam
  refine ⟨T, by omega, hlr, hparam, fun j ↦ ?_⟩
  exact range_causalSoftmaxFromPrefix_eq τ hmn T (D.inputs j) (D.outputs j)
    (prefixDataset_range_eval_eq D (fun X ↦ T.evalSoftmax τ X) hrange j)

private lemma prefixDataset_consistent {d N n m : ℕ} [NeZero m]
    (D : SeqDataset d N (fun _ ↦ n) (fun _ ↦ m))
    (hin_inj : ∀ j : Fin N, Function.Injective (D.inputs j))
    (hpref : ∀ j j' : Fin N, ∀ t : Fin n,
      Set.range (prefixSeq (D.inputs j) t) = Set.range (prefixSeq (D.inputs j') t) →
      clampedTargetToken (D.outputs j) t = clampedTargetToken (D.outputs j') t) :
    (∀ idx : Fin (N * n), Function.Injective ((prefixDataset D).inputs idx)) ∧
    (∀ idx₁ idx₂ : Fin (N * n),
      Set.range ((prefixDataset D).inputs idx₁) = Set.range ((prefixDataset D).inputs idx₂) →
      Set.range ((prefixDataset D).outputs idx₁) = Set.range ((prefixDataset D).outputs idx₂)) := by
  have hinj_pref : ∀ (j : Fin N) (t : Fin n), Function.Injective (prefixSeq (D.inputs j) t) :=
    fun j t a b hab ↦ Fin.ext (by simpa using congrArg Fin.val (hin_inj j hab))
  refine ⟨fun idx ↦ hinj_pref _ _, fun idx₁ idx₂ heq ↦ ?_⟩
  let jt₁ := finProdFinEquiv.symm idx₁
  let jt₂ := finProdFinEquiv.symm idx₂
  have hcard₁ : (Set.range (prefixSeq (D.inputs jt₁.1) jt₁.2)).ncard = jt₁.2.val + 1 := by
    rw [Set.ncard_range_of_injective (hinj_pref jt₁.1 jt₁.2), Nat.card_fin]
  have hcard₂ : (Set.range (prefixSeq (D.inputs jt₂.1) jt₂.2)).ncard = jt₂.2.val + 1 := by
    rw [Set.ncard_range_of_injective (hinj_pref jt₂.1 jt₂.2), Nat.card_fin]
  have ht : jt₁.2 = jt₂.2 := by
    have heq_card : jt₁.2.val + 1 = jt₂.2.val + 1 := by
      rw [← hcard₁, ← hcard₂]
      exact congrArg Set.ncard heq
    exact Fin.ext (Nat.succ.inj heq_card)
  have heq' : Set.range (prefixSeq (D.inputs jt₁.1) jt₁.2) =
      Set.range (prefixSeq (D.inputs jt₂.1) jt₁.2) := by
    change Set.range (prefixSeq (D.inputs jt₁.1) jt₁.2) =
      Set.range (prefixSeq (D.inputs jt₂.1) jt₂.2) at heq
    rwa [← ht] at heq
  have htok := hpref jt₁.1 jt₂.1 jt₁.2 heq'
  change Set.range (fun _ : Fin 1 ↦ clampedTargetToken (D.outputs jt₁.1) jt₁.2.val) =
    Set.range (fun _ : Fin 1 ↦ clampedTargetToken (D.outputs jt₂.1) jt₂.2.val)
  rw [← ht, htok]

/-- Causal hardmax interpolation under prefix consistency (`sn-article.tex` line 278 &
Section 7.2.4, lines 1201–1216): assuming only injective tokens within each input sequence and
equal-time prefix consistency (allowing identical input sequences or shared prefixes), there
exists a width-$4$, low-rank/scalar transformer $T$ of block depth $4 N n + 1$ and at most
$65 d N n$ effective parameters such that `causalHardmaxFromPrefix T` maps every $X^j$ onto
$Y^j$. -/
theorem exists_causal_hardmax_interpolating_transformer_of_consistent {d N n m : ℕ}
    [NeZero N] [NeZero n] [NeZero m] (hd : 2 ≤ d) (hmn : m ≤ n)
    (D : SeqDataset d N (fun _ ↦ n) (fun _ ↦ m))
    (hin_inj : ∀ j : Fin N, Function.Injective (D.inputs j))
    (hpref : ∀ j j' : Fin N, ∀ t : Fin n,
      Set.range (prefixSeq (D.inputs j) t) = Set.range (prefixSeq (D.inputs j') t) →
      clampedTargetToken (D.outputs j) t = clampedTargetToken (D.outputs j') t) :
    ∃ T : Transformer d 4,
      T.length = 4 * (N * n) + 1 ∧
      T.IsLowRankOrScalar ∧
      Transformer.effectiveParamCount d 4 T ≤ 65 * (d * (N * n)) ∧
      (∀ j : Fin N,
        Set.range (causalHardmaxFromPrefix T (D.inputs j)) = Set.range (D.outputs j)) := by
  have _ : NeZero (N * n) := ⟨Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne n)⟩
  obtain ⟨hin_pref, hcons_pref⟩ := prefixDataset_consistent D hin_inj hpref
  obtain ⟨T, hTL, hlr, hparam, hrange, _⟩ :=
    exists_hardmax_interpolating_transformer_of_consistent hd (prefixDataset D)
      (fun _ ↦ zero_lt_one) (fun _ ↦ Nat.succ_le_succ (Nat.zero_le _)) hin_pref
      (fun _ i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂) hcons_pref
  have hsum : (∑ _idx : Fin (N * n), 1) = N * n := by simp
  rw [hsum] at hTL hparam
  refine ⟨T, by omega, hlr, hparam, fun j ↦ ?_⟩
  exact range_causalHardmaxFromPrefix_eq hmn T (D.inputs j) (D.outputs j)
    (prefixDataset_range_eval_eq D (fun X ↦ T.evalHardmax X) hrange j)

/-- Causal softmax interpolation under prefix consistency (`sn-article.tex` line 278 &
Section 7.2.4, lines 1201–1216): assuming only injective tokens within each input sequence and
equal-time prefix consistency, there exists $\tau^\star > 0$ such that for all
$0 < \tau < \tau^\star$ there exists a width-$4$, low-rank/scalar transformer $T$ of block depth
$5 N n$ and at most $65 d N n$ effective parameters such that `causalSoftmaxFromPrefix τ T` maps
every $X^j$ onto $Y^j$. -/
theorem exists_causal_softmax_interpolating_transformer_of_consistent {d N n m : ℕ}
    [NeZero N] [NeZero n] [NeZero m] (hd : 2 ≤ d) (hmn : m ≤ n)
    (D : SeqDataset d N (fun _ ↦ n) (fun _ ↦ m))
    (hin_inj : ∀ j : Fin N, Function.Injective (D.inputs j))
    (hpref : ∀ j j' : Fin N, ∀ t : Fin n,
      Set.range (prefixSeq (D.inputs j) t) = Set.range (prefixSeq (D.inputs j') t) →
      clampedTargetToken (D.outputs j) t = clampedTargetToken (D.outputs j') t) :
    ∃ τStar : ℝ, 0 < τStar ∧
      ∀ τ : ℝ, 0 < τ → τ < τStar →
        ∃ T : Transformer d 4,
          T.length = 5 * (N * n) ∧
          T.IsLowRankOrScalar ∧
          Transformer.effectiveParamCount d 4 T ≤ 65 * (d * (N * n)) ∧
          (∀ j : Fin N,
            Set.range (causalSoftmaxFromPrefix τ T (D.inputs j)) = Set.range (D.outputs j)) := by
  have _ : NeZero (N * n) := ⟨Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne n)⟩
  obtain ⟨hin_pref, hcons_pref⟩ := prefixDataset_consistent D hin_inj hpref
  obtain ⟨τStar, hτStar_pos, hEx⟩ :=
    exists_softmax_interpolating_transformer_of_consistent hd (prefixDataset D)
      (fun _ ↦ zero_lt_one) (fun _ ↦ Nat.succ_le_succ (Nat.zero_le _)) hin_pref
      (fun _ i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂) hcons_pref
  have hsum : (∑ _idx : Fin (N * n), 1) = N * n := by simp
  refine ⟨τStar, hτStar_pos, fun τ hτ_pos hτ_lt ↦ ?_⟩
  obtain ⟨T, hTL, hlr, hparam, hrange, _⟩ := hEx τ hτ_pos hτ_lt
  rw [hsum] at hTL hparam
  refine ⟨T, by omega, hlr, hparam, fun j ↦ ?_⟩
  exact range_causalSoftmaxFromPrefix_eq τ hmn T (D.inputs j) (D.outputs j)
    (prefixDataset_range_eval_eq D (fun X ↦ T.evalSoftmax τ X) hrange j)

/-! ### Concrete Intended-Domain Dataset Witnesses -/

/-- Two-dimensional token constructor $(x, y) \in \mathbb{R}^2$. -/
noncomputable def token2 (x y : ℝ) : Token 2 :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `token2`. -/
theorem token2_def (x y : ℝ) : token2 x y = WithLp.toLp 2 ![x, y] := by
  unfold token2; rfl

@[simp] theorem token2_ofLp_zero (x y : ℝ) : (token2 x y).ofLp 0 = x := by
  unfold token2; rfl

@[simp] theorem token2_ofLp_one (x y : ℝ) : (token2 x y).ofLp 1 = y := by
  unfold token2; rfl

private lemma token2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    token2 x₁ y₁ = token2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun v : Token 2 ↦ v.ofLp 0) h,
      by simpa using congrArg (fun v : Token 2 ↦ v.ofLp 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Input sequence lengths $(3, 2)$ of `exampleDataset`. -/
abbrev exampleInputLen : Fin 2 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 2

/-- Output sequence lengths $(1, 2)$ of `exampleDataset`. -/
abbrev exampleOutputLen : Fin 2 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

/-- Concrete 2-sequence dataset in $\mathbb{R}^2$ with unequal input lengths $(3, 2)$, shorter
output lengths $(1, 2)$, a shared origin token $(0, 0)$ between $X^0$ and $X^1$, and disjoint
output token sets $Y^0 = \{(3, 3)\}$ and $Y^1 = \{(-1, 2), (2, -1)\}$. -/
noncomputable def exampleDataset : SeqDataset 2 2 exampleInputLen exampleOutputLen where
  inputs
    | ⟨0, _⟩ => ![token2 0 0, token2 1 0, token2 0 1]
    | ⟨1, _⟩ => ![token2 0 0, token2 2 1]
  outputs
    | ⟨0, _⟩ => ![token2 3 3]
    | ⟨1, _⟩ => ![token2 (-1) 2, token2 2 (-1)]

@[simp] theorem exampleDataset_inputs_zero :
    exampleDataset.inputs 0 = ![token2 0 0, token2 1 0, token2 0 1] := by
  unfold exampleDataset; rfl

@[simp] theorem exampleDataset_inputs_one :
    exampleDataset.inputs 1 = ![token2 0 0, token2 2 1] := by
  unfold exampleDataset; rfl

@[simp] theorem exampleDataset_outputs_zero :
    exampleDataset.outputs 0 = ![token2 3 3] := by
  unfold exampleDataset; rfl

@[simp] theorem exampleDataset_outputs_one :
    exampleDataset.outputs 1 = ![token2 (-1) 2, token2 2 (-1)] := by
  unfold exampleDataset; rfl

/-- The concrete two-sequence dataset `exampleDataset` satisfies all standing dataset admissibility
assumptions. -/
theorem isAdmissibleDataset_exampleDataset : IsAdmissibleDataset exampleDataset where
  outputs_pos j := by fin_cases j <;> decide
  outputs_le_inputs j := by fin_cases j <;> decide
  inputs_pairwise_distinct j₁ j₂ hne heq := by
    have hmem : token2 1 0 ∈ Set.range (exampleDataset.inputs 0) :=
      ⟨(1 : Fin 3), by simp⟩
    have hnot : token2 1 0 ∉ Set.range (exampleDataset.inputs 1) := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp [token2_eq_iff] at hi
    fin_cases j₁ <;> fin_cases j₂
    · exact hne rfl
    · exact hnot (heq ▸ hmem)
    · exact hnot (heq.symm ▸ hmem)
    · exact hne rfl
  inputs_tokens_injective j i₁ i₂ heq := by
    fin_cases j
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [token2_eq_iff] at heq ⊢
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [token2_eq_iff] at heq ⊢
  outputs_tokens_injective j i₁ i₂ heq := by
    fin_cases j
    · fin_cases i₁; fin_cases i₂; rfl
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [token2_eq_iff] at heq ⊢ <;> norm_num at heq

/-- No feed-forward-only architecture $\mathrm{T}_{\mathrm{FF}}(X)_i = \varphi(X_i)$ (of any width
or depth) can simultaneously interpolate both sequences of `exampleDataset`. -/
theorem not_exists_ffOnly_exampleDataset :
    ¬ ∃ φ : Token 2 → Token 2,
      Set.range (evalFFOnly φ (exampleDataset.inputs 0)) =
        Set.range (exampleDataset.outputs 0) ∧
      Set.range (evalFFOnly φ (exampleDataset.inputs 1)) =
        Set.range (exampleDataset.outputs 1) := by
  have hshare : exampleDataset.inputs 0 (0 : Fin 3) = exampleDataset.inputs 1 (0 : Fin 2) := by
    simp
  have hdisj : Disjoint (Set.range (exampleDataset.outputs 0))
      (Set.range (exampleDataset.outputs 1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i₀, rfl⟩ ⟨i₁, heq⟩
    fin_cases i₀
    fin_cases i₁ <;> simp [token2_eq_iff] at heq
  exact not_exists_evalFFOnly_interp_of_shared_token hshare hdisj

/-- Instantiation of hardmax sequence interpolation on `exampleDataset`: there exists an $11$-block
width-$4$ low-rank/scalar hardmax transformer with at most $390$ effective parameters that exactly
interpolates `exampleDataset`. -/
theorem exists_hardmax_transformer_exampleDataset :
    ∃ T : Transformer 2 4,
      T.length = 11 ∧
      T.IsLowRankOrScalar ∧
      Transformer.effectiveParamCount 2 4 T ≤ 390 ∧
      ∀ j : Fin 2,
        Set.range (T.evalHardmax (exampleDataset.inputs j)) =
          Set.range (exampleDataset.outputs j) := by
  obtain ⟨T, hL, hlr, hP, hrange, _⟩ :=
    exists_hardmax_interpolating_transformer (by decide : 2 ≤ 2) exampleDataset
      isAdmissibleDataset_exampleDataset
  have hsum : (∑ j : Fin 2, exampleOutputLen j) = 3 := by decide
  rw [hsum] at hL hP
  exact ⟨T, hL, hlr, hP, hrange⟩

/-- Instantiation of softmax sequence interpolation on `exampleDataset`: there exists
$\tau^\star > 0$ such that for all $0 < \tau < \tau^\star$ there exists a $12$-block width-$4$
low-rank/scalar softmax transformer with at most $390$ effective parameters that exactly
interpolates `exampleDataset`. -/
theorem exists_softmax_transformer_exampleDataset :
    ∃ τStar : ℝ, 0 < τStar ∧
      ∀ τ : ℝ, 0 < τ → τ < τStar →
        ∃ T : Transformer 2 4,
          T.length = 12 ∧
          T.IsLowRankOrScalar ∧
          Transformer.effectiveParamCount 2 4 T ≤ 390 ∧
          ∀ j : Fin 2,
            Set.range (T.evalSoftmax τ (exampleDataset.inputs j)) =
              Set.range (exampleDataset.outputs j) := by
  obtain ⟨τStar, hτStar, hEx⟩ :=
    exists_softmax_interpolating_transformer (by decide : 2 ≤ 2) exampleDataset
      isAdmissibleDataset_exampleDataset
  have hsum : (∑ j : Fin 2, exampleOutputLen j) = 3 := by decide
  refine ⟨τStar, hτStar, fun τ hτ_pos hτ_lt ↦ ?_⟩
  obtain ⟨T, hL, hlr, hP, hrange, _⟩ := hEx τ hτ_pos hτ_lt
  rw [hsum] at hL hP
  exact ⟨T, hL, hlr, hP, hrange⟩

/-- Instantiation of the normalized-temperature ($\tau = 1$) softmax interpolation theorem on
`exampleDataset`: there exists a $12$-block width-$4$ low-rank/scalar softmax transformer at
$\tau = 1$ with at most $390$ effective parameters that exactly interpolates `exampleDataset`. -/
theorem exists_softmax_tau_one_exampleDataset :
    ∃ T : Transformer 2 4,
      T.length = 12 ∧
      T.IsLowRankOrScalar ∧
      Transformer.effectiveParamCount 2 4 T ≤ 390 ∧
      ∀ j : Fin 2,
        Set.range (T.evalSoftmax 1 (exampleDataset.inputs j)) =
          Set.range (exampleDataset.outputs j) := by
  obtain ⟨T, hL, hlr, hP, hrange, _⟩ :=
    exists_softmax_interpolating_transformer_tau_one (by decide : 2 ≤ 2) exampleDataset
      isAdmissibleDataset_exampleDataset
  have hsum : (∑ j : Fin 2, exampleOutputLen j) = 3 := by decide
  rw [hsum] at hL hP
  exact ⟨T, hL, hlr, hP, hrange⟩

/-- Concrete 2-sequence dataset in $\mathbb{R}^2$ of uniform input length $3$ and output length $2$
for causal prefix interpolation, featuring distinct equal-time prefixes (since $(0, 0)$ lies in
$X^0_{\le t}$ for all $t$ and never in $X^1$) and a shared middle token $(1, 0)$ at index $1$. -/
noncomputable def causalExampleDataset : SeqDataset 2 2 (fun _ ↦ 3) (fun _ ↦ 2) where
  inputs
    | ⟨0, _⟩ => ![token2 0 0, token2 1 0, token2 0 1]
    | ⟨1, _⟩ => ![token2 2 0, token2 1 0, token2 2 1]
  outputs
    | ⟨0, _⟩ => ![token2 3 3, token2 4 4]
    | ⟨1, _⟩ => ![token2 (-1) 2, token2 2 (-1)]

@[simp] theorem causalExampleDataset_inputs_zero :
    causalExampleDataset.inputs 0 = ![token2 0 0, token2 1 0, token2 0 1] := by
  unfold causalExampleDataset; rfl

@[simp] theorem causalExampleDataset_inputs_one :
    causalExampleDataset.inputs 1 = ![token2 2 0, token2 1 0, token2 2 1] := by
  unfold causalExampleDataset; rfl

@[simp] theorem causalExampleDataset_outputs_zero :
    causalExampleDataset.outputs 0 = ![token2 3 3, token2 4 4] := by
  unfold causalExampleDataset; rfl

@[simp] theorem causalExampleDataset_outputs_one :
    causalExampleDataset.outputs 1 = ![token2 (-1) 2, token2 2 (-1)] := by
  unfold causalExampleDataset; rfl

/-- The concrete two-sequence dataset `causalExampleDataset` satisfies all standing dataset
admissibility assumptions. -/
theorem isAdmissibleDataset_causalExampleDataset : IsAdmissibleDataset causalExampleDataset where
  outputs_pos _ := by decide
  outputs_le_inputs _ := by decide
  inputs_pairwise_distinct j₁ j₂ hne heq := by
    have hmem : token2 0 0 ∈ Set.range (causalExampleDataset.inputs 0) :=
      ⟨(0 : Fin 3), by simp⟩
    have hnot : token2 0 0 ∉ Set.range (causalExampleDataset.inputs 1) := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp [token2_eq_iff] at hi
    fin_cases j₁ <;> fin_cases j₂
    · exact hne rfl
    · exact hnot (heq ▸ hmem)
    · exact hnot (heq.symm ▸ hmem)
    · exact hne rfl
  inputs_tokens_injective j i₁ i₂ heq := by
    fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> simp [token2_eq_iff] at heq ⊢
  outputs_tokens_injective j i₁ i₂ heq := by
    fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
      simp [token2_eq_iff] at heq ⊢ <;> norm_num at heq

private lemma causalExampleDataset_prefixes_distinct :
    ∀ ⦃j j' : Fin 2⦄, j ≠ j' → ∀ t : Fin 3,
      Set.range (prefixSeq (causalExampleDataset.inputs j) t) ≠
        Set.range (prefixSeq (causalExampleDataset.inputs j') t) := by
  intro j j' hne t heq
  have hmem : token2 0 0 ∈ Set.range (prefixSeq (causalExampleDataset.inputs 0) t) :=
    ⟨⟨0, Nat.zero_lt_succ t.val⟩, by change causalExampleDataset.inputs 0 0 = token2 0 0; simp⟩
  have hnot : token2 0 0 ∉ Set.range (prefixSeq (causalExampleDataset.inputs 1) t) := by
    rintro ⟨i, hi⟩
    have hidx : ∃ idx : Fin 3, causalExampleDataset.inputs 1 idx = token2 0 0 :=
      ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt t.isLt)⟩, hi⟩
    rcases hidx with ⟨idx, hidx⟩
    fin_cases idx <;> simp [token2_eq_iff] at hidx
  fin_cases j <;> fin_cases j'
  · exact hne rfl
  · exact hnot (heq ▸ hmem)
  · exact hnot (heq.symm ▸ hmem)
  · exact hne rfl

/-- No feed-forward-only architecture $\mathrm{T}_{\mathrm{FF}}(X)_i = \varphi(X_i)$ can
simultaneously interpolate both sequences of `causalExampleDataset` because they share the token
$(1, 0)$ at index $1$ while having disjoint outputs. -/
theorem not_exists_ffOnly_causalExampleDataset :
    ¬ ∃ φ : Token 2 → Token 2,
      Set.range (evalFFOnly φ (causalExampleDataset.inputs 0)) =
        Set.range (causalExampleDataset.outputs 0) ∧
      Set.range (evalFFOnly φ (causalExampleDataset.inputs 1)) =
        Set.range (causalExampleDataset.outputs 1) := by
  have hshare :
      causalExampleDataset.inputs 0 (1 : Fin 3) = causalExampleDataset.inputs 1 (1 : Fin 3) := by
    simp
  have hdisj : Disjoint (Set.range (causalExampleDataset.outputs 0))
      (Set.range (causalExampleDataset.outputs 1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i₀, rfl⟩ ⟨i₁, heq⟩
    fin_cases i₀ <;> fin_cases i₁ <;> simp [token2_eq_iff] at heq
  exact not_exists_evalFFOnly_interp_of_shared_token hshare hdisj

/-- Instantiation of causal hardmax sequence interpolation on `causalExampleDataset`: there exists
a $25$-block width-$4$ low-rank/scalar transformer with at most $780$ effective parameters such
that `causalHardmaxFromPrefix T` interpolates `causalExampleDataset`. -/
theorem exists_causal_hardmax_transformer_exampleDataset :
    ∃ T : Transformer 2 4,
      T.length = 25 ∧
      T.IsLowRankOrScalar ∧
      Transformer.effectiveParamCount 2 4 T ≤ 780 ∧
      ∀ j : Fin 2,
        Set.range (causalHardmaxFromPrefix T (causalExampleDataset.inputs j)) =
          Set.range (causalExampleDataset.outputs j) := by
  simpa using exists_causal_hardmax_interpolating_transformer (by decide : 2 ≤ 2)
    (by decide : 2 ≤ 3) causalExampleDataset isAdmissibleDataset_causalExampleDataset
    causalExampleDataset_prefixes_distinct

/-- Instantiation of causal softmax sequence interpolation on `causalExampleDataset`: there exists
$\tau^\star > 0$ such that for all $0 < \tau < \tau^\star$ there exists a $30$-block width-$4$
low-rank/scalar transformer with at most $780$ effective parameters such that
`causalSoftmaxFromPrefix τ T` interpolates `causalExampleDataset`. -/
theorem exists_causal_softmax_transformer_exampleDataset :
    ∃ τStar : ℝ, 0 < τStar ∧
      ∀ τ : ℝ, 0 < τ → τ < τStar →
        ∃ T : Transformer 2 4,
          T.length = 30 ∧
          T.IsLowRankOrScalar ∧
          Transformer.effectiveParamCount 2 4 T ≤ 780 ∧
          ∀ j : Fin 2,
            Set.range (causalSoftmaxFromPrefix τ T (causalExampleDataset.inputs j)) =
              Set.range (causalExampleDataset.outputs j) := by
  simpa using exists_causal_softmax_interpolating_transformer (by decide : 2 ≤ 2)
    (by decide : 2 ≤ 3) causalExampleDataset isAdmissibleDataset_causalExampleDataset
    causalExampleDataset_prefixes_distinct

end Papers.arxiv_2502_02270

end
