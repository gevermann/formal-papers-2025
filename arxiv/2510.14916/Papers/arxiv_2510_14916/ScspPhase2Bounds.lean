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

public import Papers.arxiv_2510_14916.ScspPhase1Bounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Phase-2 Perturbation Trace and Weight Drift Bounds for SCSP Stability

This module proves Phase 2 of Appendix A of `arXiv:2510.14916` (`scsp_stability_phase2`):
after the first $M - N$ iterations recover the mapped terminal support $S_p$, the remaining
$\widetilde{M} - M$ iterations prune every newly added tail node $q \in [M, \widetilde{M}) \subset
X_\tau(V)$ one by one with unique minimizers while keeping the terminal weights bounded below by
$\underline{u} / 4$ and cumulative weight drift bounded by
$3 |\mu_M| \delta \frac{N^{3/2}}{\tau} \|\mathbf{U}^{-1}\|_2$ (`\eqref{eq:inductive}`,
`\eqref{eq:C-bound-2}`).

## Main declarations

* `scsp_stability_phase2`: Phase-2 induction establishing uniqueness of every tail-pruning step,
  terminal active set matching $S_p$, empty terminal stream, and the cumulative $\ell_1$ drift
  bound `\eqref{eq:C-bound-2}`.
* `scsp_stability_phase2_weight_lower_bound`: Phase-2 inductive terminal-weight lower bound
  $\widetilde{w}_{j,q} > \underline{u} / 4$ (`\eqref{eq:inductive}`).

## Source correspondence

* `appendix.tex` (`arXiv:2510.14916`, lines 111–152):
  `scsp_stability_phase2`, `scsp_stability_phase2_weight_lower_bound`.
-/

public section

open MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2510_14916

section Phase2Helpers

private lemma real_sqrt_mul_self_rpow {N : ℕ} :
    Real.sqrt N * (N : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    calc Real.sqrt N * (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_one]
      _ = (N : ℝ) ^ ((1 / 2 : ℝ) + (1 : ℝ)) := (Real.rpow_add hpos _ _).symm
      _ = (N : ℝ) ^ (3 / 2 : ℝ) := by norm_num

private lemma scspStateAt_wCurr_eq_init_of_notMem_active {M N : ℕ}
    (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) (m : Fin M) :
    ∀ J : ℕ, (∀ t < J, m ∉ (scspStateAt V sigSelect k perm w t).active) →
      (scspStateAt V sigSelect k perm w J).wCurr m = w m := by
  intro J
  induction J with
  | zero => intro _; rw [scspStateAt_zero, scspInit_wCurr]
  | succ J ih =>
    intro hnot
    rw [scspStateAt_succ]; dsimp only
    have ihJ := ih fun t ht ↦ hnot t (Nat.lt_succ_of_lt ht)
    split_ifs
    · rw [scspStep_wCurr_of_notMem V sigSelect (hnot J (Nat.lt_succ_self J)), ihJ]
    · exact ihJ

private lemma scsp_phase2_step_of_mem {X : Type*} [MeasurableSpace X] {μX : Measure X}
    {M N Mtilde : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)}
    {w : Fin M → ℝ} (hA : SCSPAssumptions μX v x perm w) {τ : ℝ} (hτ : 0 < τ)
    {seqTilde : Fin Mtilde → X} {hMM : M ≤ Mtilde}
    (hseq_ι : ∀ m : Fin M, seqTilde (Fin.castLE hMM (perm.symm m)) = x m)
    {S₀_list : List (Fin M)} (hS₀_len : S₀_list.length = N)
    (hS₀_eq : (S₀_list.get ∘ Fin.cast hS₀_len.symm) = scspTerminalIdx hA)
    {stT : SCSPState Mtilde} (hnodup : stT.active.Nodup)
    {q : Fin Mtilde} (hq_xTau : seqTilde q ∈ xTau μX v τ)
    (hact_eq : stT.active = S₀_list.map (fun m ↦ Fin.castLE hMM (perm.symm m)) ++ [q])
    (hw_pos : ∀ i ∈ stT.active, 0 < stT.wCurr i)
    (hw_low : ∀ l : Fin N,
      scspMinOutputWeight hA / 4 < stT.wCurr (Fin.castLE hMM (perm.symm (scspTerminalIdx hA l))))
    (hq_bound : Real.sqrt N * invNormalizedNorm μX v (x ∘ scspTerminalIdx hA) / τ * stT.wCurr q <
      scspMinOutputWeight hA / 4) :
    let Vtilde := vandermondeMatrix v seqTilde
    have hlen : stT.active.length = N + 1 := by
      rw [hact_eq, List.length_append, List.length_map, hS₀_len]; rfl
    let idxT : Fin (N + 1) → Fin Mtilde := stT.active.get ∘ Fin.cast hlen.symm
    let ι : Fin M → Fin Mtilde := fun m ↦ Fin.castLE hMM (perm.symm m)
    (Vtilde.submatrix idxT id).rank = N ∧
    (∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
      (Vtilde.submatrix idxT id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
      ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
        stT.wCurr (idxT m₀) / |n₀ m₀| < stT.wCurr (idxT i) / |n₀ i|) ∧
    (scspStep Vtilde minNormSigSelect stT).active =
      S₀_list.map ι ++ stT.stream.take (min 1 stT.stream.length) ∧
    (scspStep Vtilde minNormSigSelect stT).stream = stT.stream.drop (min 1 stT.stream.length) ∧
    ∀ l : Fin N,
      |(scspStep Vtilde minNormSigSelect stT).wCurr (ι (scspTerminalIdx hA l)) -
          stT.wCurr (ι (scspTerminalIdx hA l))| ≤
        (Real.sqrt N * invNormalizedNorm μX v (x ∘ scspTerminalIdx hA) / τ) * stT.wCurr q := by
  intro Vtilde hlen idxT ι
  let z : Fin N → X := x ∘ scspTerminalIdx hA
  have hsnoc : seqTilde ∘ idxT = Fin.snoc (α := fun _ ↦ X) z (seqTilde q) := by
    ext i
    refine Fin.lastCases ?_ (fun l ↦ ?_) i
    · have hlast : idxT (Fin.last N) = q := by
        simp only [idxT, Function.comp_apply, List.get_eq_getElem, Fin.val_cast, Fin.val_last,
          hact_eq]
        rw [List.getElem_append_right (by simp [hS₀_len])]; simp [hS₀_len]
      simp [hlast]
    · have hcast : idxT l.castSucc = ι (scspTerminalIdx hA l) := by
        simp only [idxT, Function.comp_apply, List.get_eq_getElem, Fin.val_cast,
          Fin.val_castSucc, hact_eq]
        rw [List.getElem_append_left (by simp [hS₀_len, l.isLt]), List.getElem_map]
        have hS₀_l : S₀_list[l.1]'(by omega) = scspTerminalIdx hA l := by
          simpa [List.get_eq_getElem] using congrFun hS₀_eq l
        rw [hS₀_l]
      simp only [Function.comp_apply, Fin.snoc_castSucc, hcast, ι, hseq_ι, z]
  have hVmat : Vtilde.submatrix idxT id = vandermondeMatrix v (Fin.snoc z (seqTilde q)) := by
    ext i k
    simp only [Vtilde, Matrix.submatrix_apply, id_eq, vandermondeMatrix_apply]
    congr 1
    exact congrFun hsnoc i
  have hdet_z : (vandermondeMatrix v z).det ≠ 0 := by
    rw [show vandermondeMatrix v z = (vandermondeMatrix v x).submatrix (scspTerminalIdx hA) id from
      by ext i k; simp [z]]
    exact hA.chebyshev.det_ne_zero (scspTerminalIdx_injective hA)
  have hrank : (Vtilde.submatrix idxT id).rank = N := by
    have hsub_z : (Vtilde.submatrix idxT id).submatrix Fin.castSucc id =
        vandermondeMatrix v z := by ext l k; simp [hVmat, Fin.snoc_castSucc]
    have hunit : IsUnit ((Vtilde.submatrix idxT id).submatrix Fin.castSucc id) := by
      rw [hsub_z, Matrix.isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.mpr hdet_z
    have hsub_rk : ((Vtilde.submatrix idxT id).submatrix Fin.castSucc id).rank = N := by
      simpa using (Matrix.linearIndependent_rows_of_isUnit hunit).rank_matrix
    have hle := Matrix.rank_submatrix_le (Vtilde.submatrix idxT id) Fin.castSucc id
    rw [hsub_rk] at hle
    exact le_antisymm (Vtilde.submatrix idxT id).rank_le_width hle
  obtain ⟨n₀, hn₀_ne, hn₀_ker⟩ :=
    exists_ker_transpose_ne_zero (Vtilde.submatrix idxT id) (Nat.lt_succ_self N)
  have hker_snoc : (vandermondeMatrix v (Fin.snoc z (seqTilde q)))ᵀ *ᵥ n₀ = 0 := hVmat ▸ hn₀_ker
  obtain ⟨hn_last, hratio⟩ := phase2_cokernel_entry_ratio_le hdet_z hτ hq_xTau
    hA.basis_l1_pos hn₀_ne hker_snoc
  have hidx_last : idxT (Fin.last N) = q := by
    simp only [idxT, Function.comp_apply, List.get_eq_getElem, hact_eq, Fin.val_cast, Fin.val_last]
    rw [List.getElem_append_right (by simp [hS₀_len])]; simp [hS₀_len]
  have hidx_cast : ∀ l : Fin N, idxT l.castSucc = ι (scspTerminalIdx hA l) := fun l ↦ by
    simp only [idxT, Function.comp_apply, List.get_eq_getElem, hact_eq, Fin.val_cast,
      Fin.val_castSucc]
    rw [List.getElem_append_left (by simp [hS₀_len, l.isLt]), List.getElem_map]
    have hS₀_l : S₀_list[l.1]'(by omega) = scspTerminalIdx hA l := by
      simpa [List.get_eq_getElem] using congrFun hS₀_eq l
    rw [hS₀_l]
  have hlt_min : ∀ i : Fin (N + 1), i ≠ Fin.last N → n₀ i ≠ 0 →
      stT.wCurr (idxT (Fin.last N)) / |n₀ (Fin.last N)| < stT.wCurr (idxT i) / |n₀ i| := by
    intro i hi hni
    obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    have hrat := hratio l
    have hq_pos : 0 ≤ stT.wCurr q := (hw_pos q (by simp [hact_eq])).le
    have hbd1 : (|n₀ l.castSucc| / |n₀ (Fin.last N)|) * stT.wCurr q <
        scspMinOutputWeight hA / 4 := by
      have h1 : |n₀ l.castSucc| / |n₀ (Fin.last N)| * stT.wCurr q ≤
          (Real.sqrt N * invNormalizedNorm μX v z / τ) * stT.wCurr q :=
        mul_le_mul_of_nonneg_right (by simpa [abs_div] using hrat) hq_pos
      exact lt_of_le_of_lt h1 hq_bound
    have hbd2 : (|n₀ l.castSucc| / |n₀ (Fin.last N)|) * stT.wCurr q <
        stT.wCurr (idxT l.castSucc) := by rw [hidx_cast l]; exact lt_trans hbd1 (hw_low l)
    rw [lt_div_iff₀ (abs_pos.mpr hni), hidx_last]
    calc stT.wCurr q / |n₀ (Fin.last N)| * |n₀ l.castSucc|
        = (|n₀ l.castSucc| / |n₀ (Fin.last N)|) * stT.wCurr q := by ring
      _ < stT.wCurr (idxT l.castSucc) := hbd2
  have hstep := scspStep_eq_of_unique Vtilde hnodup hlen hrank
    (fun i ↦ hw_pos _ (List.get_mem _ _)) hn₀_ne hn₀_ker hn_last hlt_min
  have herase : stT.active.eraseIdx ((Fin.last N : Fin (N + 1)) : ℕ) = S₀_list.map ι := by
    rw [hact_eq, Fin.val_last, ← show (S₀_list.map ι).length = N from by simp [hS₀_len]]
    simp [List.eraseIdx_append_of_length_le, ι]
  refine ⟨hrank, ⟨n₀, Fin.last N, hn₀_ne, hn₀_ker, hn_last, hlt_min⟩,
    by rw [hstep.2.2.1, herase], hstep.2.2.2.1, fun l ↦ ?_⟩
  rw [hstep.1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hidx_cast l]
  have hidx_inj : Function.Injective idxT :=
    (List.nodup_iff_injective_get.mp hnodup).comp (Fin.cast_injective _)
  rw [zeroExtendSubvec_apply_idx hidx_inj]
  have heq_sub :
      (stT.wCurr (idxT l.castSucc) -
          (stT.wCurr (idxT (Fin.last N)) / n₀ (Fin.last N)) * n₀ l.castSucc) -
        stT.wCurr (idxT l.castSucc) =
      -(stT.wCurr q * (n₀ l.castSucc / n₀ (Fin.last N))) := by rw [hidx_last]; ring
  rw [heq_sub, abs_neg, abs_mul, abs_of_pos (hw_pos q (by simp [hact_eq])), mul_comm]
  exact mul_le_mul_of_nonneg_right (hratio l) (hw_pos q (by simp [hact_eq])).le

private lemma scsp_phase2_induction {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μX : Measure X} {M N Mtilde : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X}
    {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) {τ : ℝ} (hτ : 0 < τ)
    {μtilde : Measure X} [IsFiniteMeasure μtilde] {seqTilde : Fin Mtilde → X}
    (hAdm : IsAdmissibleScspPerturbation μX v x perm τ μtilde seqTilde)
    (hdlt : dTV (discreteMeasure x w) μtilde < scspStabilityRadius hA τ) :
    let hMM := (isAdmissibleScspPerturbation_iff.mp hAdm).2.2.2.choose
    let ι : Fin M → Fin Mtilde := fun m ↦ Fin.castLE hMM (perm.symm m)
    let wTilde : Fin Mtilde → ℝ := fun m ↦ μtilde.real {seqTilde m}
    let V := vandermondeMatrix v x
    let Vtilde := vandermondeMatrix v seqTilde
    let δ := dTV (discreteMeasure x w) μtilde
    let stEnd := scspStateAt V minNormSigSelect 1 perm w (M - N)
    let stTilde0 := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde (M - N)
    (∀ t : ℕ, t < Mtilde - M →
      let stT := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde (M - N + t)
      stT.active.length = N + 1 ∧
      (∀ hlen : stT.active.length = N + 1,
        let idxT : Fin (N + 1) → Fin Mtilde := stT.active.get ∘ Fin.cast hlen.symm
        (Vtilde.submatrix idxT id).rank = N ∧
        ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
          (Vtilde.submatrix idxT id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
          ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
            stT.wCurr (idxT m₀) / |n₀ m₀| < stT.wCurr (idxT i) / |n₀ i|)) ∧
    (scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde (Mtilde - N)).active =
      stEnd.active.map ι ∧
    (scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde
      (Mtilde - N)).stream = [] ∧
    (∑ l : Fin N,
      |(scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde
          (Mtilde - N)).wCurr (ι (scspTerminalIdx hA l)) -
        stTilde0.wCurr (ι (scspTerminalIdx hA l))|) ≤
      3 * tvNorm (discreteMeasure x w) * δ *
        ((N : ℝ) ^ (3 / 2 : ℝ) * invNormalizedNorm μX v (x ∘ scspTerminalIdx hA) / τ) ∧
    (∀ (t : ℕ), t ≤ Mtilde - M → ∀ l : Fin N,
      scspMinOutputWeight hA / 4 <
        (scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde (M - N + t)).wCurr
          (ι (scspTerminalIdx hA l))) := by
  have hAdm' := hAdm
  rcases isAdmissibleScspPerturbation_iff.mp hAdm with ⟨_, _, _, hex⟩
  let hMM : M ≤ Mtilde := hex.choose
  have hfirst : ∀ i : Fin M, seqTilde (Fin.castLE hMM i) = x (perm i) := hex.choose_spec.1
  let ι : Fin M → Fin Mtilde := fun m ↦ Fin.castLE hMM (perm.symm m)
  let wTilde : Fin Mtilde → ℝ := fun m ↦ μtilde.real {seqTilde m}
  let V := vandermondeMatrix v x
  let Vtilde := vandermondeMatrix v seqTilde
  let δ := dTV (discreteMeasure x w) μtilde
  let stEnd := scspStateAt V minNormSigSelect 1 perm w (M - N)
  let stTilde0 := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde (M - N)
  have hseq_ι : ∀ m : Fin M, seqTilde (ι m) = x m := fun m ↦ by
    dsimp only [ι]; rw [hfirst (perm.symm m), perm.apply_symm_apply]
  have hd1 : δ < 1 / 3 := by
    have hd := hdlt; rw [scspStabilityRadius_def] at hd
    exact lt_of_lt_of_le hd (min_le_left _ _)
  have hadm_w := admissible_perturbation_weights_bound hA.nodes_injective
    (fun m ↦ (hA.weights_pos m).le) hAdm' hd1
  have hw_pos : ∀ m : Fin Mtilde, 0 < wTilde m := hadm_w.1
  have htail_xTau := hadm_w.2.2.2.1
  have htail_sum : scspTailSupportWeight M μtilde seqTilde ≤
      3 * tvNorm (discreteMeasure x w) * δ := by
    have h1 := hadm_w.2.2.2.2.choose_spec.2
    have h2 : 0 ≤ ∑ i : Fin M, |w (perm i) - wTilde (Fin.castLE hMM i)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  obtain ⟨hp1_j, hp1_eq, hp1_lt, hp1_sum⟩ := phase1_trace_and_bound hA hAdm' hdlt
  have hinv_T (j : ℕ) :=
    scspInvariant_iff.mp (scspLoop_invariant Vtilde minNormSigSelect (le_refl 1)
      (Equiv.refl (Fin Mtilde)) hw_pos j)
  have hS₀_len : stEnd.active.length = N := hA.exact_steps.2.2.2.2
  have hS₀_eq : (stEnd.active.get ∘ Fin.cast hS₀_len.symm) = scspTerminalIdx hA :=
    (scspTerminalIdx_def hA).symm
  let invU := invNormalizedNorm μX v (x ∘ scspTerminalIdx hA)
  let uBar := scspMinOutputWeight hA
  let Cend := scspGeomConst hA (M - N)
  have hdelta3 : δ < (uBar * τ) / (12 * Real.sqrt N * tvNorm (discreteMeasure x w) * invU) := by
    have hd := hdlt; rw [scspStabilityRadius_def] at hd
    exact lt_of_lt_of_le hd ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hdelta4 : δ < uBar / (6 * tvNorm (discreteMeasure x w) * Cend) := by
    have hd := hdlt; rw [scspStabilityRadius_def] at hd
    exact lt_of_lt_of_le hd ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hmu_pos := hA.tvNorm_pos
  have hu_pos := scspMinOutputWeight_pos hA
  have hinv_pos := invNormalizedNorm_scspTerminalIdx_pos hA
  have hC_pos : 0 < Cend := lt_of_lt_of_le zero_lt_one (one_le_scspGeomConst hA _)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hA.dim_pos
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hkappa_lt : 3 * tvNorm (discreteMeasure x w) * δ * (Real.sqrt N * invU / τ) < uBar / 4 := by
    have hden : 0 < 12 * Real.sqrt N * tvNorm (discreteMeasure x w) * invU := by positivity
    have hm : δ * (12 * Real.sqrt N * tvNorm (discreteMeasure x w) * invU) < uBar * τ :=
      (lt_div_iff₀ hden).mp hdelta3
    have h1 : 4 * (3 * tvNorm (discreteMeasure x w) * δ * (Real.sqrt N * invU / τ)) =
        (δ * (12 * Real.sqrt N * tvNorm (discreteMeasure x w) * invU)) / τ := by ring
    have h2 : (δ * (12 * Real.sqrt N * tvNorm (discreteMeasure x w) * invU)) / τ <
        (uBar * τ) / τ := div_lt_div_of_pos_right hm hτ
    have h3 : (uBar * τ) / τ = uBar := mul_div_cancel_right₀ uBar hτ.ne'
    linarith
  have hinit_diff : ∀ l : Fin N, |stEnd.wCurr (scspTerminalIdx hA l) -
      stTilde0.wCurr (ι (scspTerminalIdx hA l))| ≤
      3 * tvNorm (discreteMeasure x w) * δ * Cend := fun l ↦ by
    have hl_eq : scspTerminalIdx hA l = stEnd.active.get (l.cast hS₀_len.symm) :=
      (congrFun hS₀_eq l).symm
    rw [hl_eq]
    exact (Finset.single_le_sum (f := fun l' : Fin stEnd.active.length ↦
        |stEnd.wCurr (stEnd.active.get l') - stTilde0.wCurr (ι (stEnd.active.get l'))|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (l.cast hS₀_len.symm))).trans hp1_sum
  have htail_partial : ∀ {t : ℕ} (ht : t ≤ Mtilde - M),
      (∑ r : Fin t, wTilde ⟨M + r.1, by have := r.isLt; omega⟩) ≤
        scspTailSupportWeight M μtilde seqTilde := by
    intro t ht; rw [scspTailSupportWeight_def]
    let f : Fin t → Fin Mtilde := fun r ↦ ⟨M + r.1, by have := r.isLt; omega⟩
    have hf_inj : Function.Injective f := fun a b hab ↦
      Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega)
    calc (∑ r : Fin t, wTilde (f r))
        = ∑ m ∈ Finset.univ.image f, (if M ≤ m.1 then wTilde m else 0) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [f]
      _ ≤ ∑ m : Fin Mtilde, (if M ≤ m.1 then wTilde m else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ by
            split_ifs <;> [exact (hw_pos m).le; exact le_rfl]
  have h_w_tail0 : ∀ r : Fin Mtilde, M ≤ r.1 → stTilde0.wCurr r = wTilde r := fun r hr ↦ by
    refine scspStateAt_wCurr_eq_init_of_notMem_active Vtilde minNormSigSelect 1
      (Equiv.refl (Fin Mtilde)) wTilde r (M - N) fun k hk hm ↦ ?_
    rw [(hp1_j k hk).1, List.mem_map] at hm
    rcases hm with ⟨m, _, hm_eq⟩
    have hm_val := congrArg Fin.val hm_eq
    simp only [Fin.val_castLE] at hm_val
    have : (perm.symm m).1 < M := (perm.symm m).isLt; omega
  have hq_bd_of_lt : ∀ {q : Fin Mtilde} (hq : M ≤ q.1),
      Real.sqrt N * invU / τ * wTilde q < uBar / 4 := fun {q} hq ↦ by
    have hq_le : wTilde q ≤ scspTailSupportWeight M μtilde seqTilde := by
      rw [scspTailSupportWeight_def]
      calc wTilde q = if M ≤ q.1 then wTilde q else 0 := by simp [hq]
        _ ≤ _ := Finset.single_le_sum (f := fun m : Fin Mtilde ↦ if M ≤ m.1 then wTilde m else 0)
            (fun m _ ↦ by split_ifs <;> [exact (hw_pos m).le; exact le_rfl]) (Finset.mem_univ q)
    have h1 : Real.sqrt N * invU / τ * wTilde q ≤
        3 * tvNorm (discreteMeasure x w) * δ * (Real.sqrt N * invU / τ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hq_le.trans htail_sum) (by positivity)
    exact lt_of_le_of_lt h1 hkappa_lt
  have hw_low_of_drift : ∀ {stT : SCSPState Mtilde} {t : ℕ} (ht : t ≤ Mtilde - M),
      (∀ l : Fin N, |stT.wCurr (ι (scspTerminalIdx hA l)) -
        stTilde0.wCurr (ι (scspTerminalIdx hA l))| ≤
          (Real.sqrt N * invU / τ) *
            (∑ r : Fin t, wTilde ⟨M + r.1, by have := r.isLt; omega⟩)) →
      ∀ l : Fin N, uBar / 4 < stT.wCurr (ι (scspTerminalIdx hA l)) := by
    intro stT t ht hdrift l
    have h1 := hinit_diff l
    have h2 := hdrift l
    have h2' : Real.sqrt N * invU / τ *
        (∑ r : Fin t, wTilde ⟨M + r.1, by have := r.isLt; omega⟩) ≤
        3 * tvNorm (discreteMeasure x w) * δ * (Real.sqrt N * invU / τ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((htail_partial ht).trans htail_sum) (by positivity)
    have hp1_half : 3 * tvNorm (discreteMeasure x w) * δ * Cend < uBar / 2 := by
      have hden_pos : 0 < 6 * tvNorm (discreteMeasure x w) * Cend := by positivity
      have hm : 2 * (3 * tvNorm (discreteMeasure x w) * δ * Cend) < uBar := by
        simpa only [show 2 * (3 * tvNorm (discreteMeasure x w) * δ * Cend) =
          δ * (6 * tvNorm (discreteMeasure x w) * Cend) by ring] using
          (lt_div_iff₀ hden_pos).mp hdelta4
      linarith
    have h_p1_lt : |stEnd.wCurr (scspTerminalIdx hA l) -
        stTilde0.wCurr (ι (scspTerminalIdx hA l))| < uBar / 2 := h1.trans_lt hp1_half
    have h_p2_lt : |stT.wCurr (ι (scspTerminalIdx hA l)) -
        stTilde0.wCurr (ι (scspTerminalIdx hA l))| < uBar / 4 :=
      (h2.trans h2').trans_lt hkappa_lt
    linarith [scspMinOutputWeight_le hA l, abs_sub_lt_iff.mp h_p1_lt,
      abs_sub_lt_iff.mp h_p2_lt]
  have h_phase2 : ∀ (t : ℕ) (ht : t ≤ Mtilde - M),
      let stT := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde
        (M - N + t)
      (∀ ht_lt : t < Mtilde - M,
        stT.active = stEnd.active.map ι ++ [⟨M + t, by omega⟩] ∧
        stT.stream = (List.finRange Mtilde).drop (M + t + 1)) ∧
      (t = Mtilde - M → stT.active = stEnd.active.map ι ∧ stT.stream = []) ∧
      (∀ r : Fin Mtilde, M + t ≤ r.1 → stT.wCurr r = wTilde r) ∧
      (∀ l : Fin N,
        |stT.wCurr (ι (scspTerminalIdx hA l)) - stTilde0.wCurr (ι (scspTerminalIdx hA l))| ≤
          (Real.sqrt N * invU / τ) *
            (∑ r : Fin t, wTilde ⟨M + r.1, by have := r.isLt; omega⟩)) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, fun r hr ↦ h_w_tail0 r (by omega),
        fun l ↦ by simp [stTilde0]⟩
      · obtain ⟨hact, hstr⟩ := hp1_lt (by omega : M < Mtilde)
        exact ⟨by simpa using hact, by simpa using hstr⟩
      · exact hp1_eq (by omega : M = Mtilde)
    | succ t ih =>
      have ht_lt : t < Mtilde - M := by omega
      obtain ⟨ih_lt, _, ih_tail, ih_drift⟩ := ih ht_lt.le
      obtain ⟨hact_t, hstr_t⟩ := ih_lt ht_lt
      let stT := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde
        (M - N + t)
      let q : Fin Mtilde := ⟨M + t, by omega⟩
      have hq0 : seqTilde q ∈ xTau μX v τ := htail_xTau q (by simp [q])
      have hq_val : stT.wCurr q = wTilde q := ih_tail q (by simp [q])
      have hw_low := hw_low_of_drift ht_lt.le ih_drift
      have hq_bd : Real.sqrt N * invU / τ * stT.wCurr q < uBar / 4 := by
        rw [hq_val]; exact hq_bd_of_lt (by simp [q])
      have hstep := scsp_phase2_step_of_mem hA hτ hseq_ι hS₀_len hS₀_eq (hinv_T (M - N + t)).1
        hq0 hact_t (hinv_T (M - N + t)).2.2.2.2.1 hw_low hq_bd
      have hsucc : scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde
          (M - N + (t + 1)) = scspStep Vtilde minNormSigSelect stT := by
        rw [show M - N + (t + 1) = (M - N + t) + 1 by omega]
        exact scspStateAt_succ_of_step _ _ _ _ _
          (Or.inr (by rw [hact_t, List.length_append, List.length_map, hS₀_len]; simp))
      refine ⟨fun ht1_lt ↦ ?_, fun ht1_eq ↦ ?_, fun r hr ↦ ?_, fun l ↦ ?_⟩
      · have hdrop_cons : (List.finRange Mtilde).drop (M + t + 1) =
            ⟨M + t + 1, by omega⟩ :: (List.finRange Mtilde).drop (M + (t + 1) + 1) := by
          have hcons := List.getElem_cons_drop
            (as := List.finRange Mtilde) (i := M + t + 1) (by simp; omega)
          simp only [List.getElem_finRange] at hcons
          rw [← hcons]; simp [Nat.add_assoc]
        rw [hsucc, hstep.2.2.1, hstep.2.2.2.1, hstr_t, hdrop_cons]
        dsimp only [ι]; simp [Nat.add_assoc]
      · have hdrop_nil : (List.finRange Mtilde).drop (M + t + 1) = [] := by
          rw [List.drop_eq_nil_iff, List.length_finRange]; omega
        rw [hsucc, hstep.2.2.1, hstep.2.2.2.1, hstr_t, hdrop_nil]
        dsimp only [ι]; simp
      · have hr_not : r ∉ stT.active := by
          rw [hact_t, List.mem_append]; rintro (hm | hm)
          · rcases List.mem_map.mp hm with ⟨m, _, hm_eq⟩
            have hm_val := congrArg Fin.val hm_eq
            simp only [ι, Fin.val_castLE] at hm_val
            have : (perm.symm m).1 < M := (perm.symm m).isLt; omega
          · have hm_val := congrArg Fin.val (List.mem_singleton.mp hm)
            dsimp at hm_val; omega
        rw [hsucc, scspStep_wCurr_of_notMem _ _ hr_not]
        exact ih_tail r (by omega)
      · rw [hsucc]
        have htri := abs_sub_le
          ((scspStep Vtilde minNormSigSelect stT).wCurr (ι (scspTerminalIdx hA l)))
          (stT.wCurr (ι (scspTerminalIdx hA l))) (stTilde0.wCurr (ι (scspTerminalIdx hA l)))
        have hstep_l := (hstep.2.2.2.2 l).trans_eq (by rw [hq_val])
        have ih_l := ih_drift l
        have hsum_t1 : (∑ r : Fin (t + 1), wTilde ⟨M + r.1, by have := r.isLt; omega⟩) =
            (∑ r : Fin t, wTilde ⟨M + r.1, by have := r.isLt; omega⟩) + wTilde q := by
          rw [Fin.sum_univ_castSucc]; simp [q]
        rw [hsum_t1, mul_add]
        linarith
  have hdone := h_phase2 (Mtilde - M) le_rfl
  have hMt_eq : M - N + (Mtilde - M) = Mtilde - N := by
    have := hA.dim_le; omega
  refine ⟨fun t ht ↦ ?_, hMt_eq ▸ (hdone.2.1 rfl).1, hMt_eq ▸ (hdone.2.1 rfl).2, ?_,
      fun t ht l ↦ hw_low_of_drift ht (h_phase2 t ht).2.2.2 l⟩
  · obtain ⟨ih_lt, _, ih_tail, ih_drift⟩ := h_phase2 t ht.le
    obtain ⟨hact_t, _⟩ := ih_lt ht
    refine ⟨by rw [hact_t, List.length_append, List.length_map, hS₀_len]; rfl, fun _ ↦ ?_⟩
    let stT := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde (M - N + t)
    let q : Fin Mtilde := ⟨M + t, by omega⟩
    have hq_val : stT.wCurr q = wTilde q := ih_tail q (by simp [q])
    have hstep := scsp_phase2_step_of_mem hA hτ hseq_ι hS₀_len hS₀_eq (hinv_T (M - N + t)).1
      (htail_xTau q (by simp [q])) hact_t (hinv_T (M - N + t)).2.2.2.2.1
      (hw_low_of_drift ht.le ih_drift) (by rw [hq_val]; exact hq_bd_of_lt (by simp [q]))
    exact ⟨hstep.1, hstep.2.1⟩
  · calc (∑ l : Fin N, |(scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde))
            wTilde (Mtilde - N)).wCurr (ι (scspTerminalIdx hA l)) -
          stTilde0.wCurr (ι (scspTerminalIdx hA l))|)
        ≤ ∑ l : Fin N, (Real.sqrt N * invU / τ) *
            (∑ r : Fin (Mtilde - M), wTilde ⟨M + r.1, by have := r.isLt; omega⟩) :=
          Finset.sum_le_sum fun l _ ↦ hMt_eq ▸ hdone.2.2.2 l
      _ = (N : ℝ) * (Real.sqrt N * invU / τ *
            (∑ r : Fin (Mtilde - M), wTilde ⟨M + r.1, by have := r.isLt; omega⟩)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ((N : ℝ) ^ (3 / 2 : ℝ) * invU / τ) *
            (∑ r : Fin (Mtilde - M), wTilde ⟨M + r.1, by have := r.isLt; omega⟩) := by
          rw [← real_sqrt_mul_self_rpow]; ring
      _ ≤ ((N : ℝ) ^ (3 / 2 : ℝ) * invU / τ) * scspTailSupportWeight M μtilde seqTilde :=
          mul_le_mul_of_nonneg_left (htail_partial le_rfl) (by positivity)
      _ ≤ ((N : ℝ) ^ (3 / 2 : ℝ) * invU / τ) * (3 * tvNorm (discreteMeasure x w) * δ) :=
          mul_le_mul_of_nonneg_left htail_sum (by positivity)
      _ = 3 * tvNorm (discreteMeasure x w) * δ * ((N : ℝ) ^ (3 / 2 : ℝ) * invU / τ) := by ring

end Phase2Helpers

section Phase2Main

/-- Phase-2 tail-pruning induction and cumulative $\ell_1$ drift bound (`appendix.tex:111-152`,
`\eqref{eq:inductive}`, `\eqref{eq:C-bound-2}`): every step `M - N + t` (`t < Mtilde - M`) has
active set size `N + 1` and a unique pruning target, terminates at step `Mtilde - N` with mapped
active set `S_p` and empty stream, and bounds cumulative terminal-weight drift by
$3 |\mu_M| \delta \frac{N^{3/2}}{\tau} \|\mathbf{U}^{-1}\|_2$. -/
theorem scsp_stability_phase2 {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μX : Measure X} {M N Mtilde : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X}
    {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) {τ : ℝ} (hτ : 0 < τ)
    {μtilde : Measure X} [IsFiniteMeasure μtilde] {seqTilde : Fin Mtilde → X}
    (hAdm : IsAdmissibleScspPerturbation μX v x perm τ μtilde seqTilde)
    (hdlt : dTV (discreteMeasure x w) μtilde < scspStabilityRadius hA τ) :
    let hMM := (isAdmissibleScspPerturbation_iff.mp hAdm).2.2.2.choose
    let ι : Fin M → Fin Mtilde := fun m ↦ Fin.castLE hMM (perm.symm m)
    let wTilde : Fin Mtilde → ℝ := fun m ↦ μtilde.real {seqTilde m}
    let V := vandermondeMatrix v x
    let Vtilde := vandermondeMatrix v seqTilde
    let δ := dTV (discreteMeasure x w) μtilde
    let stEnd := scspStateAt V minNormSigSelect 1 perm w (M - N)
    let stTilde0 := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde (M - N)
    (∀ t : ℕ, t < Mtilde - M →
      let stT := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde (M - N + t)
      stT.active.length = N + 1 ∧
      (∀ hlen : stT.active.length = N + 1,
        let idxT : Fin (N + 1) → Fin Mtilde := stT.active.get ∘ Fin.cast hlen.symm
        (Vtilde.submatrix idxT id).rank = N ∧
        ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
          (Vtilde.submatrix idxT id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
          ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
            stT.wCurr (idxT m₀) / |n₀ m₀| < stT.wCurr (idxT i) / |n₀ i|)) ∧
    (scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde (Mtilde - N)).active =
      stEnd.active.map ι ∧
    (scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde
      (Mtilde - N)).stream = [] ∧
    (∑ l : Fin N,
      |(scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde
          (Mtilde - N)).wCurr (ι (scspTerminalIdx hA l)) -
        stTilde0.wCurr (ι (scspTerminalIdx hA l))|) ≤
      3 * tvNorm (discreteMeasure x w) * δ *
        ((N : ℝ) ^ (3 / 2 : ℝ) * invNormalizedNorm μX v (x ∘ scspTerminalIdx hA) / τ) := by
  have h := scsp_phase2_induction hA hτ hAdm hdlt
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Phase-2 inductive terminal-weight lower bound (`appendix.tex:117-146`, `\eqref{eq:inductive}`):
at every Phase-2 step `M - N + t` (`0 ≤ t ≤ Mtilde - M`), each retained weight on `S_p` remains
strictly above `scspMinOutputWeight hA / 4`. -/
theorem scsp_stability_phase2_weight_lower_bound {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μX : Measure X} {M N Mtilde : ℕ} {v : Fin N → X → ℝ}
    {x : Fin M → X} {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) {τ : ℝ} (hτ : 0 < τ)
    {μtilde : Measure X} [IsFiniteMeasure μtilde] {seqTilde : Fin Mtilde → X}
    (hAdm : IsAdmissibleScspPerturbation μX v x perm τ μtilde seqTilde)
    (hdlt : dTV (discreteMeasure x w) μtilde < scspStabilityRadius hA τ) :
    let hMM := (isAdmissibleScspPerturbation_iff.mp hAdm).2.2.2.choose
    let ι : Fin M → Fin Mtilde := fun m ↦ Fin.castLE hMM (perm.symm m)
    let wTilde : Fin Mtilde → ℝ := fun m ↦ μtilde.real {seqTilde m}
    let Vtilde := vandermondeMatrix v seqTilde
    ∀ (t : ℕ), t ≤ Mtilde - M → ∀ l : Fin N,
      scspMinOutputWeight hA / 4 <
        (scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde (M - N + t)).wCurr
          (ι (scspTerminalIdx hA l)) :=
  (scsp_phase2_induction hA hτ hAdm hdlt).2.2.2.2

end Phase2Main

end Papers.arxiv_2510_14916
