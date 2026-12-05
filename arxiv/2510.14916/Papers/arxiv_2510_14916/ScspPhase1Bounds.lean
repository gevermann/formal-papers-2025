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

public import Papers.arxiv_2510_14916.ScspStabilityConstants

/-!
# Phase-1 Perturbation Trace and Geometric Bounds for SCSP Stability

This module proves Phase 1 of Appendix A of `arXiv:2510.14916` (`phase1_trace_and_bound`):
for any admissible perturbation $(\widetilde{\mu}, \widetilde{\Sigma}) \in P_\tau(\mu_M, \Sigma)$
within distance $d_{\mathrm{TV}}(\mu_M, \widetilde{\mu}) < \delta_0$, the first $M - N$ iterations
of `SCSP` on $\widetilde{\mu}$ match the unperturbed active sets $S_j = \widetilde{S}_j$, preserve
the unique minimizer property at every step, and satisfy the geometric $\ell_1$ weight bound
$\|\mathbf{w}_j - \widetilde{\mathbf{w}}_j\|_1 \leq 3 |\mu_M| \delta C_j$
(`\eqref{eq:inductive-hypothesis}`, `\eqref{eq:C-bound-1}`).

## Main declarations

* `phase1_trace_and_bound`: joint Phase-1 active-set coupling, step-wise uniqueness, and
  geometric $\ell_1$ weight deviation bound over `0 ≤ j ≤ M - N`.

## Source correspondence

* `appendix.tex` (`arXiv:2510.14916`, lines 72–110):
  `phase1_trace_and_bound`.
-/

public section

open MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2510_14916

section Phase1Helpers

private lemma list_take_min_castLE {M Mtilde : ℕ} (hMM : M ≤ Mtilde) {k : ℕ} (hk : k ≤ M) :
    (List.finRange Mtilde).take k = ((List.finRange M).take k).map (Fin.castLE hMM) := by
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · simp [Nat.min_eq_left (hk.trans hMM), Nat.min_eq_left hk]
  · simp [List.getElem_take, List.getElem_finRange]

private lemma list_finRange_take_append_singleton {M Mtilde : ℕ} (hMM : M < Mtilde) :
    (List.finRange Mtilde).take (M + 1) =
      (List.finRange M).map (Fin.castLE hMM.le) ++ [⟨M, hMM⟩] := by
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · simp [Nat.min_eq_left (Nat.succ_le_of_lt hMM)]
  · simp only [List.getElem_take, List.getElem_finRange] at hi1 ⊢
    by_cases him : i < M
    · rw [List.getElem_append_left (by simp [him]), List.getElem_map, List.getElem_finRange]
      rfl
    · have him_eq : i = M := by
        simp only [List.length_append, List.length_map, List.length_finRange,
          List.length_singleton] at hi2
        omega
      subst him_eq
      rw [List.getElem_append_right (by simp)]; simp

private lemma list_drop_finRange_eq {M Mtilde : ℕ} (hMM : M ≤ Mtilde) {k : ℕ} (hk : k ≤ M) :
    (List.finRange Mtilde).drop k =
      ((List.finRange M).drop k).map (Fin.castLE hMM) ++
        List.ofFn (fun q : Fin (Mtilde - M) ↦ ⟨M + q.1, by omega⟩) := by
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · simp only [List.length_drop, List.length_finRange, List.length_append, List.length_map,
      List.length_ofFn]; omega
  · simp only [List.getElem_drop, List.getElem_finRange]
    by_cases him : i < M - k
    · rw [List.getElem_append_left (by simp [him]), List.getElem_map, List.getElem_drop,
        List.getElem_finRange]
      rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      simp only [List.length_map, List.length_drop, List.length_finRange]
      ext; dsimp; omega

private lemma list_drop_finRange_succ_eq {M Mtilde : ℕ} (hMM : M < Mtilde) :
    List.ofFn (fun q : Fin (Mtilde - M) ↦ (⟨M + q.1, by omega⟩ : Fin Mtilde)) =
      (⟨M, hMM⟩ : Fin Mtilde) :: (List.finRange Mtilde).drop (M + 1) := by
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · simp only [List.length_ofFn, List.length_cons, List.length_drop, List.length_finRange]; omega
  · cases i with
    | zero => simp [List.getElem_ofFn]
    | succ i =>
      simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_drop,
        List.getElem_finRange]
      ext; dsimp; omega

private lemma list_get_eraseIdx_sum_abs {α : Type*} (l : List α) {m₀ : Fin l.length}
    {f : α → ℝ} (hf0 : f (l.get m₀) = 0) :
    (∑ i : Fin (l.eraseIdx (m₀ : ℕ)).length, |f ((l.eraseIdx (m₀ : ℕ)).get i)|) =
      ∑ k ∈ Finset.univ.erase m₀, |f (l.get k)| := by
  let n := l.length - 1
  have hlen_pos : 1 ≤ l.length := Nat.lt_of_le_of_lt (Nat.zero_le _) m₀.isLt
  have hn : l.length = n + 1 := (Nat.sub_add_cancel hlen_pos).symm
  have hlen : (l.eraseIdx (m₀ : ℕ)).length = n := List.length_eraseIdx_of_lt m₀.isLt
  let m₀' : Fin (n + 1) := m₀.cast hn
  have hcast : ∀ i : Fin (l.eraseIdx (m₀ : ℕ)).length,
      (l.eraseIdx (m₀ : ℕ)).get i = l.get ((m₀'.succAbove (i.cast hlen)).cast hn.symm) := by
    intro i
    simp only [List.get_eq_getElem]
    by_cases hi : i.1 < m₀.1
    · rw [List.getElem_eraseIdx_of_lt i.isLt hi,
        Fin.succAbove_of_castSucc_lt _ _ (by simpa [m₀', Fin.lt_def] using hi)]
      rfl
    · rw [List.getElem_eraseIdx_of_ge i.isLt (not_lt.mp hi),
        Fin.succAbove_of_le_castSucc _ _ (by simpa [m₀', Fin.le_def] using not_lt.mp hi)]
      rfl
  calc (∑ i : Fin (l.eraseIdx (m₀ : ℕ)).length, |f ((l.eraseIdx (m₀ : ℕ)).get i)|)
      = ∑ r : Fin n, |f (l.get ((m₀'.succAbove r).cast hn.symm))| := by
        refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
        rw [hcast i]; rfl
    _ = (∑ k : Fin (n + 1), |f (l.get (k.cast hn.symm))|) -
          |f (l.get (m₀'.cast hn.symm))| := by
        linarith [Fin.sum_univ_succAbove (fun k : Fin (n + 1) ↦ |f (l.get (k.cast hn.symm))|) m₀']
    _ = (∑ k : Fin l.length, |f (l.get k)|) - |f (l.get m₀)| := by
        congr 1
        refine Fintype.sum_equiv (finCongr hn.symm) _ _ fun _ ↦ rfl
    _ = ∑ k ∈ Finset.univ.erase m₀, |f (l.get k)| := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ m₀), hf0, abs_zero, sub_zero]

private lemma list_sum_append_abs {α : Type*} (l₁ l₂ : List α) (f : α → ℝ) :
    (∑ i : Fin (l₁ ++ l₂).length, |f ((l₁ ++ l₂).get i)|) =
      (∑ i : Fin l₁.length, |f (l₁.get i)|) + (∑ i : Fin l₂.length, |f (l₂.get i)|) := by
  have hl : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
  rw [Fintype.sum_equiv (finCongr hl) (fun i ↦ |f ((l₁ ++ l₂).get i)|)
    (fun i ↦ |f ((l₁ ++ l₂).get (i.cast hl.symm))|) fun _ ↦ rfl, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      simp [List.get_eq_getElem, List.getElem_append_left i.isLt]
  · exact Finset.sum_congr rfl fun i _ ↦ by
      simp [List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _)]

private lemma phase1_perturbed_min_step {N : ℕ}
    {a b n : Fin (N + 1) → ℝ} {m₀ : Fin (N + 1)} (hm₀ : n m₀ ≠ 0)
    {eps rN : ℝ} (hgap : ∀ k ≠ m₀, eps ≤ a k - |n k / n m₀| * a m₀)
    (hrN : rN = (∑ k : Fin (N + 1), |n k|) / |n m₀|)
    (hsum_lt : (1 + rN) * (∑ k : Fin (N + 1), |a k - b k|) < eps) :
    ∀ k : Fin (N + 1), k ≠ m₀ → n k ≠ 0 → b m₀ / |n m₀| < b k / |n k| := by
  intro k hk hnk
  have hrm : 0 < |n m₀| := abs_pos.mpr hm₀
  have hrk : 0 < |n k| := abs_pos.mpr hnk
  have hratio_le : |n k / n m₀| ≤ rN := by
    rw [hrN, abs_div]
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (f := fun q : Fin (N + 1) ↦ |n q|)
        (fun q _ ↦ abs_nonneg (n q)) (Finset.mem_univ k)) hrm.le
  have hdiff_m : |a m₀ - b m₀| ≤ ∑ q : Fin (N + 1), |a q - b q| :=
    Finset.single_le_sum (f := fun q : Fin (N + 1) ↦ |a q - b q|)
      (fun q _ ↦ abs_nonneg _) (Finset.mem_univ m₀)
  have hdiff_k : |a k - b k| ≤ ∑ q : Fin (N + 1), |a q - b q| :=
    Finset.single_le_sum (f := fun q : Fin (N + 1) ↦ |a q - b q|)
      (fun q _ ↦ abs_nonneg _) (Finset.mem_univ k)
  have hrN_nn : 0 ≤ rN := by
    rw [hrN]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hrm.le
  have herr : |n k / n m₀| * (b m₀ - a m₀) - (b k - a k) < eps := by
    have h1 : |n k / n m₀| * (b m₀ - a m₀) - (b k - a k) ≤
        rN * |a m₀ - b m₀| + |a k - b k| := by
      have hm1 : |n k / n m₀| * (b m₀ - a m₀) ≤ rN * |a m₀ - b m₀| :=
        calc |n k / n m₀| * (b m₀ - a m₀)
            ≤ |n k / n m₀| * |b m₀ - a m₀| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
          _ = |n k / n m₀| * |a m₀ - b m₀| := by rw [abs_sub_comm]
          _ ≤ rN * |a m₀ - b m₀| := mul_le_mul_of_nonneg_right hratio_le (abs_nonneg _)
      have hk1 : -(b k - a k) ≤ |a k - b k| := by simpa [neg_sub] using le_abs_self (a k - b k)
      linarith
    have h2 : rN * |a m₀ - b m₀| + |a k - b k| ≤ (1 + rN) * ∑ q, |a q - b q| := by
      nlinarith [abs_nonneg (a m₀ - b m₀)]
    exact lt_of_le_of_lt (h1.trans h2) hsum_lt
  have hgap_k := hgap k hk
  have hb_gt : |n k / n m₀| * b m₀ < b k := by linarith
  rw [abs_div, div_mul_eq_mul_div, div_lt_iff₀ hrm] at hb_gt
  rw [div_lt_div_iff₀ hrm hrk]
  linarith

private lemma phase1_unique_at_step {X : Type*} [MeasurableSpace X] {μX : Measure X}
    {M N Mtilde : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X} {perm : Equiv.Perm (Fin M)}
    {w : Fin M → ℝ} (hA : SCSPAssumptions μX v x perm w) {τ : ℝ}
    {seqTilde : Fin Mtilde → X} {ι : Fin M → Fin Mtilde}
    (hV_ι : ∀ {K : ℕ} (idx : Fin K → Fin M),
      (vandermondeMatrix v seqTilde).submatrix (ι ∘ idx) id =
        (vandermondeMatrix v x).submatrix idx id)
    (δ : ℝ) (hd2_lt : δ < scspStabilityRadius hA τ)
    {j : ℕ} (hj : j < M - N) {wTilde : Fin Mtilde → ℝ}
    (hact : (scspStateAt (vandermondeMatrix v seqTilde) minNormSigSelect 1
        (Equiv.refl (Fin Mtilde)) wTilde j).active =
      (scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j).active.map ι)
    (hsum : (∑ l : Fin
          (scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j).active.length,
        |(scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j).wCurr
            ((scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j).active.get l) -
          (scspStateAt (vandermondeMatrix v seqTilde) minNormSigSelect 1
              (Equiv.refl (Fin Mtilde)) wTilde j).wCurr
            (ι ((scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j).active.get l))|) ≤
        3 * tvNorm (discreteMeasure x w) * δ * scspGeomConst hA j) :
    ∀ hlenT : (scspStateAt (vandermondeMatrix v seqTilde) minNormSigSelect 1
        (Equiv.refl (Fin Mtilde)) wTilde j).active.length = N + 1,
      let stTilde := scspStateAt (vandermondeMatrix v seqTilde) minNormSigSelect 1
        (Equiv.refl (Fin Mtilde)) wTilde j
      let idxTilde : Fin (N + 1) → Fin Mtilde := stTilde.active.get ∘ Fin.cast hlenT.symm
      let n₀ := (scspStepCokernelPair hA j hj).1
      let m₀ := (scspStepCokernelPair hA j hj).2
      ((vandermondeMatrix v seqTilde).submatrix idxTilde id).rank = N ∧
      n₀ ≠ 0 ∧ ((vandermondeMatrix v seqTilde).submatrix idxTilde id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
      ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
        stTilde.wCurr (idxTilde m₀) / |n₀ m₀| < stTilde.wCurr (idxTilde i) / |n₀ i| := by
  intro hlenT stTilde idxTilde n₀ m₀
  have hlen := (hA.exact_steps.2.2.1 j hj).1
  let st := scspStateAt (vandermondeMatrix v x) minNormSigSelect 1 perm w j
  let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
  have hidxT : idxTilde = ι ∘ idx := funext fun i ↦ by
    simp only [idxTilde, idx, Function.comp_apply, List.get_eq_getElem, Fin.val_cast]
    have helem : stTilde.active[i.1]'(by dsimp only [stTilde]; omega) =
        ι (st.active[i.1]'(by dsimp only [st]; omega)) := by simp [stTilde, st, hact]
    exact helem
  have hmat : (vandermondeMatrix v seqTilde).submatrix idxTilde id =
      (vandermondeMatrix v x).submatrix idx id := by
    rw [hidxT]; exact hV_ι idx
  have hrank : ((vandermondeMatrix v seqTilde).submatrix idxTilde id).rank = N := by
    rw [hmat]
    exact (hA.chebyshev.rank_submatrix_eq (scspActiveIdx_injective hA j hlen) (Nat.le_succ N)).1
  obtain ⟨hn₀_ne, hn₀_ker, hnz, _⟩ := scspStepCokernelPair_spec hA j hj
  have hd2 : δ < (1 / (3 * tvNorm (discreteMeasure x w))) *
      (scspGapEps hA j hj / scspGeomConst hA (j + 1)) := by
    rw [scspStabilityRadius_def] at hd2_lt
    have hd2_min : δ < if hMN : N < M then
        let _ : Nonempty (Fin (M - N)) := ⟨⟨0, Nat.sub_pos_of_lt hMN⟩⟩
        (1 / (3 * tvNorm (discreteMeasure x w))) * (Finset.univ.inf' Finset.univ_nonempty
          fun k : Fin (M - N) ↦ scspGapEps hA k.1 k.2 / scspGeomConst hA (k.1 + 1)) else 1 :=
      lt_of_lt_of_le hd2_lt ((min_le_right _ _).trans (min_le_left _ _))
    have hMN : N < M := by omega
    have hmu_pos := hA.tvNorm_pos
    split_ifs at hd2_min
    refine lt_of_lt_of_le hd2_min (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.inf'_le (fun k : Fin (M - N) ↦
      scspGapEps hA k.1 k.2 / scspGeomConst hA (k.1 + 1)) (Finset.mem_univ ⟨j, hj⟩)
  have hsum_cast : ∑ k : Fin (N + 1), |st.wCurr (idx k) - stTilde.wCurr (idxTilde k)| ≤
      3 * tvNorm (discreteMeasure x w) * δ * scspGeomConst hA j := by
    have hsub : ∀ k : Fin (N + 1), stTilde.wCurr (idxTilde k) =
        stTilde.wCurr (ι (idx k)) := fun k ↦ by rw [hidxT]; rfl
    simp_rw [hsub]
    have hequiv : ∑ k : Fin (N + 1), |st.wCurr (idx k) - stTilde.wCurr (ι (idx k))| =
        ∑ l : Fin st.active.length,
          |st.wCurr (st.active.get l) - stTilde.wCurr (ι (st.active.get l))| :=
      Fintype.sum_equiv (finCongr hlen.symm)
        (fun k ↦ |st.wCurr (idx k) - stTilde.wCurr (ι (idx k))|)
        (fun l ↦ |st.wCurr (st.active.get l) - stTilde.wCurr (ι (st.active.get l))|) fun _ ↦ rfl
    exact hequiv ▸ hsum
  have hsum_lt : (1 + scspRatioN hA j hj) *
      (∑ k : Fin (N + 1), |st.wCurr (idx k) - stTilde.wCurr (idxTilde k)|) <
      scspGapEps hA j hj := by
    have hcj1 : scspGeomConst hA (j + 1) = (1 + scspRatioN hA j hj) * scspGeomConst hA j + 1 :=
      scspGeomConst_succ_of_lt hA hj
    have hCj_pos : 0 < scspGeomConst hA j :=
      lt_of_lt_of_le zero_lt_one (one_le_scspGeomConst hA _)
    have hCj1_pos : 0 < scspGeomConst hA (j + 1) :=
      lt_of_lt_of_le zero_lt_one (one_le_scspGeomConst hA _)
    have hmu_pos := hA.tvNorm_pos
    calc (1 + scspRatioN hA j hj) *
            (∑ k : Fin (N + 1), |st.wCurr (idx k) - stTilde.wCurr (idxTilde k)|)
        ≤ (1 + scspRatioN hA j hj) *
            (3 * tvNorm (discreteMeasure x w) * δ * scspGeomConst hA j) :=
          mul_le_mul_of_nonneg_left hsum_cast (by linarith [one_le_scspRatioN hA j hj])
      _ < (1 + scspRatioN hA j hj) *
            (3 * tvNorm (discreteMeasure x w) *
              ((1 / (3 * tvNorm (discreteMeasure x w))) *
                (scspGapEps hA j hj / scspGeomConst hA (j + 1))) * scspGeomConst hA j) := by
          have hpos_r : 0 < 1 + scspRatioN hA j hj := by linarith [one_le_scspRatioN hA j hj]
          gcongr
      _ = scspGapEps hA j hj *
            ((1 + scspRatioN hA j hj) * scspGeomConst hA j / scspGeomConst hA (j + 1)) := by
          field_simp [hmu_pos.ne', hCj1_pos.ne']
      _ < scspGapEps hA j hj * 1 := by
          refine mul_lt_mul_of_pos_left ?_ (scspGapEps_pos hA j hj)
          rw [div_lt_one hCj1_pos, hcj1]; linarith
      _ = scspGapEps hA j hj := mul_one _
  exact ⟨hrank, hn₀_ne, hmat ▸ hn₀_ker, hnz m₀,
    phase1_perturbed_min_step (hnz m₀)
      (fun k hk ↦ scspGapEps_le hA j hj hk) (scspRatioN_def hA j hj) hsum_lt⟩

private lemma phase1_weight_update_l1_le {N : ℕ}
    {a b n : Fin (N + 1) → ℝ} {m₀ : Fin (N + 1)} :
    (∑ k ∈ Finset.univ.erase m₀,
      |(a k - (a m₀ / n m₀) * n k) - (b k - (b m₀ / n m₀) * n k)|) ≤
      (1 + (∑ k : Fin (N + 1), |n k|) / |n m₀|) * (∑ k : Fin (N + 1), |a k - b k|) := by
  have hterm : ∀ k ∈ Finset.univ.erase m₀,
      |(a k - (a m₀ / n m₀) * n k) - (b k - (b m₀ / n m₀) * n k)| ≤
        |a k - b k| + |a m₀ - b m₀| * (|n k| / |n m₀|) := fun k _ ↦ by
    have heq : (a k - (a m₀ / n m₀) * n k) - (b k - (b m₀ / n m₀) * n k) =
        (a k - b k) - ((a m₀ - b m₀) / n m₀) * n k := by ring
    rw [heq]; refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_div, div_mul_eq_mul_div, mul_div_assoc]
  calc (∑ k ∈ Finset.univ.erase m₀,
          |(a k - (a m₀ / n m₀) * n k) - (b k - (b m₀ / n m₀) * n k)|)
      ≤ ∑ k ∈ Finset.univ.erase m₀, (|a k - b k| + |a m₀ - b m₀| * (|n k| / |n m₀|)) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ k : Fin (N + 1), (|a k - b k| + |a m₀ - b m₀| * (|n k| / |n m₀|)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun _ _ _ ↦ add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by positivity))
    _ = (∑ k : Fin (N + 1), |a k - b k|) +
          |a m₀ - b m₀| * ((∑ k : Fin (N + 1), |n k|) / |n m₀|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    _ ≤ (∑ k : Fin (N + 1), |a k - b k|) +
          (∑ k : Fin (N + 1), |a k - b k|) * ((∑ k : Fin (N + 1), |n k|) / |n m₀|) := by
        gcongr
        exact Finset.single_le_sum (f := fun q : Fin (N + 1) ↦ |a q - b q|)
          (fun q _ ↦ abs_nonneg _) (Finset.mem_univ m₀)
    _ = (1 + (∑ k : Fin (N + 1), |n k|) / |n m₀|) * (∑ k : Fin (N + 1), |a k - b k|) := by ring

end Phase1Helpers

section Phase1Main

/-- Phase-1 trace coupling and geometric $\ell_1$ weight deviation bound (`appendix.tex:72-110`,
`\eqref{eq:inductive-hypothesis}`, `\eqref{eq:C-bound-1}`): for `0 ≤ j < M - N`, perturbed `SCSP`
keeps the exact mapped active set and unique pruning targets, and after $M - N$ steps reaches the
mapped terminal active set `S_p` with $\|\mathbf{w}_{M-N+1} - \widetilde{\mathbf{w}}_{M-N+1}\|_1
\leq 3 |\mu_M| \delta C_{M-N}$. -/
theorem phase1_trace_and_bound {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μX : Measure X} {M N Mtilde : ℕ} {v : Fin N → X → ℝ} {x : Fin M → X}
    {perm : Equiv.Perm (Fin M)} {w : Fin M → ℝ}
    (hA : SCSPAssumptions μX v x perm w) {τ : ℝ}
    {μtilde : Measure X} [IsFiniteMeasure μtilde] {seqTilde : Fin Mtilde → X}
    (hAdm : IsAdmissibleScspPerturbation μX v x perm τ μtilde seqTilde)
    (hdlt : dTV (discreteMeasure x w) μtilde < scspStabilityRadius hA τ) :
    let hMM := (isAdmissibleScspPerturbation_iff.mp hAdm).2.2.2.choose
    let ι : Fin M → Fin Mtilde := fun m ↦ Fin.castLE hMM (perm.symm m)
    let wTilde : Fin Mtilde → ℝ := fun m ↦ μtilde.real {seqTilde m}
    let V := vandermondeMatrix v x
    let Vtilde := vandermondeMatrix v seqTilde
    let δ := dTV (discreteMeasure x w) μtilde
    (∀ j : ℕ, j < M - N →
      let st := scspStateAt V minNormSigSelect 1 perm w j
      let stTilde := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde j
      stTilde.active = st.active.map ι ∧
        stTilde.stream = st.stream.map ι ++
          List.ofFn (fun q : Fin (Mtilde - M) ↦ (⟨M + q.1, by omega⟩ : Fin Mtilde)) ∧
        (∀ hlen : stTilde.active.length = N + 1,
          let idxTilde : Fin (N + 1) → Fin Mtilde := stTilde.active.get ∘ Fin.cast hlen.symm
          (Vtilde.submatrix idxTilde id).rank = N ∧
          ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
            (Vtilde.submatrix idxTilde id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
            ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
              stTilde.wCurr (idxTilde m₀) / |n₀ m₀| < stTilde.wCurr (idxTilde i) / |n₀ i|) ∧
        (∑ l : Fin st.active.length,
          |st.wCurr (st.active.get l) - stTilde.wCurr (ι (st.active.get l))|) ≤
          3 * tvNorm (discreteMeasure x w) * δ * scspGeomConst hA j) ∧
    (let stEnd := scspStateAt V minNormSigSelect 1 perm w (M - N)
     let stTildeEnd := scspStateAt Vtilde minNormSigSelect 1
       (Equiv.refl (Fin Mtilde)) wTilde (M - N)
     (M = Mtilde → stTildeEnd.active = stEnd.active.map ι ∧ stTildeEnd.stream = []) ∧
     (∀ hlt : M < Mtilde,
       stTildeEnd.active = stEnd.active.map ι ++ [⟨M, hlt⟩] ∧
       stTildeEnd.stream = (List.finRange Mtilde).drop (M + 1)) ∧
     (∑ l : Fin stEnd.active.length,
       |stEnd.wCurr (stEnd.active.get l) - stTildeEnd.wCurr (ι (stEnd.active.get l))|) ≤
       3 * tvNorm (discreteMeasure x w) * δ * scspGeomConst hA (M - N)) := by
  have hAdm' := hAdm
  rcases isAdmissibleScspPerturbation_iff.mp hAdm with ⟨hfs, hinj, hrange, hex⟩
  let hMM : M ≤ Mtilde := hex.choose
  have hfirst : ∀ i : Fin M, seqTilde (Fin.castLE hMM i) = x (perm i) := hex.choose_spec.1
  let ι : Fin M → Fin Mtilde := fun m ↦ Fin.castLE hMM (perm.symm m)
  let wTilde : Fin Mtilde → ℝ := fun m ↦ μtilde.real {seqTilde m}
  let V := vandermondeMatrix v x
  let Vtilde := vandermondeMatrix v seqTilde
  let δ := dTV (discreteMeasure x w) μtilde
  have hd1 : δ < 1 / 3 := by
    have hd := hdlt; rw [scspStabilityRadius_def] at hd
    exact lt_of_lt_of_le hd (min_le_left _ _)
  have hadm_w := admissible_perturbation_weights_bound hA.nodes_injective
    (fun m ↦ (hA.weights_pos m).le) hAdm' hd1
  have hw_pos : ∀ m : Fin Mtilde, 0 < wTilde m := hadm_w.1
  have hpad_bound : ∑ m : Fin Mtilde, |scspPaddedWeight perm w m - wTilde m| ≤
      3 * tvNorm (discreteMeasure x w) * δ := hadm_w.2.2.1
  have hι_inj : Function.Injective ι := (Fin.castLE_injective hMM).comp perm.symm.injective
  have hseq_ι : ∀ m : Fin M, seqTilde (ι m) = x m := fun m ↦ by
    dsimp only [ι]; rw [hfirst (perm.symm m), perm.apply_symm_apply]
  have hV_ι : ∀ {K : ℕ} (idx : Fin K → Fin M),
      Vtilde.submatrix (ι ∘ idx) id = V.submatrix idx id := fun idx ↦ by
    ext i q; simp [Vtilde, V, vandermondeMatrix_apply, hseq_ι]
  have hstream_w_le : ∀ m : Fin M,
      |w m - wTilde (ι m)| ≤ 3 * tvNorm (discreteMeasure x w) * δ := fun m ↦ by
    have hm_le : |scspPaddedWeight perm w (ι m) - wTilde (ι m)| ≤
        ∑ q : Fin Mtilde, |scspPaddedWeight perm w q - wTilde q| :=
      Finset.single_le_sum (f := fun q : Fin Mtilde ↦ |scspPaddedWeight perm w q - wTilde q|)
        (fun q _ ↦ abs_nonneg _) (Finset.mem_univ (ι m))
    have hpad_m : scspPaddedWeight perm w (ι m) = w m := by
      dsimp only [ι]; rw [scspPaddedWeight_castLE, perm.apply_symm_apply]
    exact (hpad_m ▸ hm_le).trans hpad_bound
  have hinv_T (j : ℕ) :=
    scspInvariant_iff.mp (scspLoop_invariant Vtilde minNormSigSelect (le_refl 1)
      (Equiv.refl (Fin Mtilde)) hw_pos j)
  have h_all : ∀ j : ℕ, j ≤ M - N →
      let st := scspStateAt V minNormSigSelect 1 perm w j
      let stTilde := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde j
      (j < M - N → stTilde.active = st.active.map ι ∧
        stTilde.stream = st.stream.map ι ++
          List.ofFn (fun q : Fin (Mtilde - M) ↦ (⟨M + q.1, by omega⟩ : Fin Mtilde))) ∧
      (j = M - N → (M = Mtilde → stTilde.active = st.active.map ι ∧ stTilde.stream = []) ∧
        (∀ hlt : M < Mtilde, stTilde.active = st.active.map ι ++ [⟨M, hlt⟩] ∧
          stTilde.stream = (List.finRange Mtilde).drop (M + 1))) ∧
      (∑ l : Fin st.active.length,
        |st.wCurr (st.active.get l) - stTilde.wCurr (ι (st.active.get l))|) ≤
        3 * tvNorm (discreteMeasure x w) * δ * scspGeomConst hA j := by
    intro j hj
    induction j with
    | zero =>
      have h0_sum : (∑ l : Fin (scspInit N 1 perm w).active.length,
          |w ((scspInit N 1 perm w).active.get l) -
            wTilde (ι ((scspInit N 1 perm w).active.get l))|) ≤
          3 * tvNorm (discreteMeasure x w) * δ * scspGeomConst hA 0 := by
        rw [scspGeomConst_zero, mul_one]
        have hinj_get := List.nodup_iff_injective_get.mp
          (scspInvariant_iff.mp (scspInit_invariant V 1 perm hA.weights_pos)).1
        let fGet := fun l : Fin (scspInit N 1 perm w).active.length ↦
          ι ((scspInit N 1 perm w).active.get l)
        have himg_eq : ∑ l : Fin (scspInit N 1 perm w).active.length,
            |w ((scspInit N 1 perm w).active.get l) -
              wTilde (ι ((scspInit N 1 perm w).active.get l))| =
            ∑ m ∈ Finset.univ.image fGet,
              |scspPaddedWeight perm w m - wTilde m| := by
          symm
          refine (Finset.sum_image (fun _ _ _ _ h ↦ hinj_get (hι_inj h))).trans ?_
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [ι, scspPaddedWeight_castLE, perm.apply_symm_apply]
        exact (himg_eq ▸ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ (Finset.univ.image fGet)) fun _ _ _ ↦ abs_nonneg _).trans hpad_bound
      have hof_refl (K : ℕ) : List.ofFn (Equiv.refl (Fin K)) = List.finRange K :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      have hof_perm : List.ofFn perm = (List.finRange M).map perm :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, ?_⟩
      · have hNM : N + 1 ≤ M := by omega
        refine ⟨?_, ?_⟩
        · simp only [scspStateAt_zero, scspInit_active]
          rw [hof_refl, hof_perm, List.map_take, List.map_map,
            show (ι ∘ perm) = Fin.castLE hMM from funext fun i ↦ by simp [ι], ← List.map_take,
            min_eq_left hNM, min_eq_left (hNM.trans hMM)]
          exact list_take_min_castLE hMM hNM
        · simp only [scspStateAt_zero, scspInit_stream, min_eq_left hNM,
            min_eq_left (hNM.trans hMM)]
          rw [hof_refl, hof_perm, ← List.map_drop, List.map_map,
            show (ι ∘ perm) = Fin.castLE hMM from funext fun i ↦ by simp [ι]]
          exact list_drop_finRange_eq hMM hNM
      · have hMN : M = N := by have := hA.dim_le; omega
        refine ⟨fun hMM' ↦ ?_, fun hlt ↦ ?_⟩
        · refine ⟨?_, by
              simp only [scspStateAt_zero, scspInit_stream]
              rw [List.drop_eq_nil_iff]; simp; omega⟩
          simp only [scspStateAt_zero, scspInit_active]
          rw [hof_refl, hof_perm, List.take_of_length_le (by simp; omega), List.map_take,
            List.take_of_length_le (by simp; omega), List.map_map,
            show (ι ∘ perm) = Fin.castLE hMM from funext fun i ↦ by simp [ι]]
          refine List.ext_getElem (by simp [hMM']) fun i hi1 hi2 ↦ ?_
          simp [List.getElem_finRange]
        · refine ⟨?_, ?_⟩
          · simp only [scspStateAt_zero, scspInit_active]
            rw [hof_refl, hof_perm, List.map_take, List.map_map,
              show (ι ∘ perm) = Fin.castLE hMM from funext fun i ↦ by simp [ι],
              show N + 1 = M + 1 by omega, min_eq_left (by omega : M + 1 ≤ Mtilde),
              min_eq_right (Nat.le_succ M),
              List.take_of_length_le (l := (List.finRange M).map (Fin.castLE hMM)) (by simp),
              list_finRange_take_append_singleton hlt]
          · simp only [scspStateAt_zero, scspInit_stream, hof_refl,
              show N + 1 = M + 1 by omega, min_eq_left (by omega : M + 1 ≤ Mtilde)]
      · have hact0 : (scspStateAt V minNormSigSelect 1 perm w 0).active =
            (scspInit N 1 perm w).active := by rw [scspStateAt_zero]
        have hw0s : (scspStateAt V minNormSigSelect 1 perm w 0).wCurr = w := by
          rw [scspStateAt_zero, scspInit_wCurr]
        have hw0t : (scspStateAt Vtilde minNormSigSelect 1
            (Equiv.refl (Fin Mtilde)) wTilde 0).wCurr = wTilde := by
          rw [scspStateAt_zero, scspInit_wCurr]
        simp_rw [hw0s, hw0t]
        refine (Fintype.sum_equiv (finCongr (congrArg List.length hact0)) _
          (fun l : Fin (scspInit N 1 perm w).active.length ↦
            |w ((scspInit N 1 perm w).active.get l) -
              wTilde (ι ((scspInit N 1 perm w).active.get l))|) fun l ↦ ?_).trans_le h0_sum
        simp [List.get_eq_getElem]
    | succ j ih =>
      have hj_lt : j < M - N := by omega
      obtain ⟨ih_lt, _, ih_sum⟩ := ih hj_lt.le
      obtain ⟨hact_j, hstr_j⟩ := ih_lt hj_lt
      obtain ⟨hlen_s, hstr_s⟩ := hA.exact_steps.2.2.1 j hj_lt
      have hlen_t : (scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde))
          wTilde j).active.length = N + 1 := by rw [hact_j, List.length_map, hlen_s]
      let st := scspStateAt V minNormSigSelect 1 perm w j
      let stTilde := scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde j
      let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen_s.symm
      let idxTilde : Fin (N + 1) → Fin Mtilde := stTilde.active.get ∘ Fin.cast hlen_t.symm
      have hidxT : idxTilde = ι ∘ idx := funext fun i ↦ by
        simp only [idxTilde, idx, Function.comp_apply, List.get_eq_getElem, Fin.val_cast]
        have hget := congrArg (fun l ↦ l[i.1]?) hact_j
        rw [List.getElem?_eq_getElem (by rw [hlen_t]; exact i.isLt),
          List.getElem?_map,
          List.getElem?_eq_getElem (by rw [hlen_s]; exact i.isLt),
          Option.map_some, Option.some.injEq] at hget
        exact hget
      have hmat : Vtilde.submatrix idxTilde id = V.submatrix idx id := by
        rw [hidxT]; exact hV_ι idx
      obtain ⟨hn₀_ne, hn₀_ker, hnz, hlt_s⟩ := scspStepCokernelPair_spec hA j hj_lt
      obtain ⟨hrank_t, _, _, _, hlt_same⟩ :=
        phase1_unique_at_step hA hV_ι δ hdlt hj_lt hact_j ih_sum hlen_t
      have hinv_s := scspInvariant_iff.mp
        (scspLoop_invariant V minNormSigSelect (le_refl 1) perm hA.weights_pos j)
      have hrank_s : (V.submatrix idx id).rank = N :=
        (hA.chebyshev.rank_submatrix_eq (scspActiveIdx_injective hA j hlen_s) (Nat.le_succ N)).1
      let n₀ := (scspStepCokernelPair hA j hj_lt).1
      let m₀ := (scspStepCokernelPair hA j hj_lt).2
      have hstep_s := scspStep_eq_of_unique V hinv_s.1 hlen_s hrank_s
        (fun i ↦ hinv_s.2.2.2.2.1 _ (List.get_mem _ _)) hn₀_ne hn₀_ker (hnz m₀)
        fun i hi _ ↦ hlt_s i hi
      have hstep_t := scspStep_eq_of_unique Vtilde (hinv_T j).1 hlen_t hrank_t
        (fun i ↦ (hinv_T j).2.2.2.2.1 _ (List.get_mem _ _)) hn₀_ne (hmat ▸ hn₀_ker) (hnz m₀)
        hlt_same
      have hsucc_s : scspStateAt V minNormSigSelect 1 perm w (j + 1) =
          scspStep V minNormSigSelect st :=
        scspStateAt_succ_of_step _ _ _ _ _ (Or.inr (hlen_s ▸ Nat.lt_succ_self N))
      have hsucc_t : scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde
          (j + 1) = scspStep Vtilde minNormSigSelect stTilde :=
        scspStateAt_succ_of_step _ _ _ _ _ (Or.inr (hlen_t ▸ Nat.lt_succ_self N))
      have hkept_l1 : (∑ i : Fin (st.active.eraseIdx (m₀ : ℕ)).length,
          |(scspStep V minNormSigSelect st).wCurr ((st.active.eraseIdx (m₀ : ℕ)).get i) -
            (scspStep Vtilde minNormSigSelect stTilde).wCurr
              (ι ((st.active.eraseIdx (m₀ : ℕ)).get i))|) ≤
          (1 + scspRatioN hA j hj_lt) *
            (3 * tvNorm (discreteMeasure x w) * δ * scspGeomConst hA j) := by
        let dFun : Fin M → ℝ := fun m ↦
          (scspStep V minNormSigSelect st).wCurr m -
            (scspStep Vtilde minNormSigSelect stTilde).wCurr (ι m)
        have hd_m0 : dFun (st.active.get (m₀.cast hlen_s.symm)) = 0 := by
          dsimp only [dFun]
          have h1 : st.active.get (m₀.cast hlen_s.symm) = idx m₀ := rfl
          have h2 : ι (idx m₀) = idxTilde m₀ := (congrFun hidxT m₀).symm
          rw [h1, h2, hstep_s.2.2.2.2.1, hstep_t.2.2.2.2.1, sub_zero]
        have hsum_erase := list_get_eraseIdx_sum_abs st.active (m₀ := m₀.cast hlen_s.symm) hd_m0
        simp only [Fin.val_cast] at hsum_erase
        have heq_l : (∑ i : Fin (st.active.eraseIdx (m₀ : ℕ)).length,
            |dFun ((st.active.eraseIdx (m₀ : ℕ)).get i)|) =
            ∑ k ∈ Finset.univ.erase m₀,
              |(st.wCurr (idx k) - (st.wCurr (idx m₀) / n₀ m₀) * n₀ k) -
                (stTilde.wCurr (idxTilde k) - (stTilde.wCurr (idxTilde m₀) / n₀ m₀) * n₀ k)| := by
          rw [hsum_erase]
          have hfin : ∀ k ∈ Finset.univ.erase m₀,
              |dFun (st.active.get (k.cast hlen_s.symm))| =
                |(st.wCurr (idx k) - (st.wCurr (idx m₀) / n₀ m₀) * n₀ k) -
                  (stTilde.wCurr (idxTilde k) -
                    (stTilde.wCurr (idxTilde m₀) / n₀ m₀) * n₀ k)| := by
            intro k _
            have hk_eq : ι (idx k) = idxTilde k := (congrFun hidxT k).symm
            dsimp only [dFun]
            change |(scspStep V minNormSigSelect st).wCurr (idx k) -
              (scspStep Vtilde minNormSigSelect stTilde).wCurr (ι (idx k))| = _
            rw [hk_eq, hstep_s.1, hstep_t.1]
            dsimp only [idx, idxTilde, st, stTilde]
            rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
              zeroExtendSubvec_apply_idx (scspActiveIdx_injective hA j hlen_s),
              zeroExtendSubvec_apply_idx ((List.nodup_iff_injective_get.mp (hinv_T j).1).comp
                (Fin.cast_injective _))]
          calc (∑ k ∈ Finset.univ.erase (m₀.cast hlen_s.symm), |dFun (st.active.get k)|)
              = ∑ k ∈ Finset.univ.erase m₀, |dFun (st.active.get (k.cast hlen_s.symm))| := by
                refine Finset.sum_bij (fun k _ ↦ k.cast hlen_s)
                  (fun k hk ↦ Finset.mem_erase.mpr ⟨fun h ↦
                    (Finset.mem_erase.mp hk).1 (Fin.ext (by simpa using congrArg Fin.val h)),
                    Finset.mem_univ _⟩)
                  (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                  (fun k hk ↦ ⟨k.cast hlen_s.symm, Finset.mem_erase.mpr ⟨fun h ↦
                    (Finset.mem_erase.mp hk).1 (Fin.ext (by simpa using congrArg Fin.val h)),
                    Finset.mem_univ _⟩, by ext; simp⟩) (fun _ _ ↦ rfl)
            _ = _ := Finset.sum_congr rfl hfin
        have hsum_cast : ∑ k : Fin (N + 1), |st.wCurr (idx k) - stTilde.wCurr (idxTilde k)| ≤
            3 * tvNorm (discreteMeasure x w) * δ * scspGeomConst hA j := by
          have hsub : ∀ k : Fin (N + 1), stTilde.wCurr (idxTilde k) =
              stTilde.wCurr (ι (idx k)) := fun k ↦ by rw [hidxT]; rfl
          simp_rw [hsub]
          have hequiv : ∑ k : Fin (N + 1), |st.wCurr (idx k) - stTilde.wCurr (ι (idx k))| =
              ∑ l : Fin st.active.length,
                |st.wCurr (st.active.get l) - stTilde.wCurr (ι (st.active.get l))| :=
            Fintype.sum_equiv (finCongr hlen_s.symm)
              (fun k ↦ |st.wCurr (idx k) - stTilde.wCurr (ι (idx k))|)
              (fun l ↦ |st.wCurr (st.active.get l) - stTilde.wCurr (ι (st.active.get l))|)
              fun _ ↦ rfl
          exact hequiv ▸ ih_sum
        refine (heq_l ▸ phase1_weight_update_l1_le).trans ?_
        rw [← scspRatioN_def hA j hj_lt]
        exact mul_le_mul_of_nonneg_left hsum_cast (by linarith [one_le_scspRatioN hA j hj_lt])
      have hsucc_sum :
          (∑ l : Fin (scspStateAt V minNormSigSelect 1 perm w (j + 1)).active.length,
            |(scspStateAt V minNormSigSelect 1 perm w (j + 1)).wCurr
                ((scspStateAt V minNormSigSelect 1 perm w (j + 1)).active.get l) -
              (scspStateAt Vtilde minNormSigSelect 1 (Equiv.refl (Fin Mtilde)) wTilde
                  (j + 1)).wCurr
                (ι ((scspStateAt V minNormSigSelect 1 perm w (j + 1)).active.get l))|) ≤
          3 * tvNorm (discreteMeasure x w) * δ * scspGeomConst hA (j + 1) := by
        rw [hsucc_s, hsucc_t]
        let kept := st.active.eraseIdx (m₀ : ℕ)
        let pop := st.stream.take (min 1 st.stream.length)
        have hlen_app : (scspStep V minNormSigSelect st).active = kept ++ pop := hstep_s.2.2.1
        have heq_app : (∑ l : Fin (scspStep V minNormSigSelect st).active.length,
              |(scspStep V minNormSigSelect st).wCurr
                  ((scspStep V minNormSigSelect st).active.get l) -
                (scspStep Vtilde minNormSigSelect stTilde).wCurr
                  (ι ((scspStep V minNormSigSelect st).active.get l))|) =
            (∑ l : Fin kept.length,
              |(scspStep V minNormSigSelect st).wCurr (kept.get l) -
                (scspStep Vtilde minNormSigSelect stTilde).wCurr (ι (kept.get l))|) +
            (∑ l : Fin pop.length,
              |(scspStep V minNormSigSelect st).wCurr (pop.get l) -
                (scspStep Vtilde minNormSigSelect stTilde).wCurr (ι (pop.get l))|) := by
          rw [hlen_app]
          exact list_sum_append_abs kept pop fun m ↦
            (scspStep V minNormSigSelect st).wCurr m -
              (scspStep Vtilde minNormSigSelect stTilde).wCurr (ι m)
        have hpop_le : (∑ l : Fin pop.length,
              |(scspStep V minNormSigSelect st).wCurr (pop.get l) -
                (scspStep Vtilde minNormSigSelect stTilde).wCurr (ι (pop.get l))|) ≤
            3 * tvNorm (discreteMeasure x w) * δ := by
          have hlen_pop : pop.length ≤ 1 := by dsimp only [pop]; rw [List.length_take]; omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlen_pop with h0 | h1
          · have : IsEmpty (Fin pop.length) := by rw [h0]; infer_instance
            simp only [Finset.univ_eq_empty, Finset.sum_empty]
            exact mul_nonneg (mul_nonneg (by positivity) (tvNorm_nonneg _)) (dTV_nonneg _ _)
          · have hpop_eq : (∑ l : Fin pop.length,
                |(scspStep V minNormSigSelect st).wCurr (pop.get l) -
                  (scspStep Vtilde minNormSigSelect stTilde).wCurr (ι (pop.get l))|) =
                |(scspStep V minNormSigSelect st).wCurr (pop.get ((0 : Fin 1).cast h1.symm)) -
                  (scspStep Vtilde minNormSigSelect stTilde).wCurr
                    (ι (pop.get ((0 : Fin 1).cast h1.symm)))| := by
              rw [Fintype.sum_equiv (finCongr h1)
                (fun l : Fin pop.length ↦
                  |(scspStep V minNormSigSelect st).wCurr (pop.get l) -
                    (scspStep Vtilde minNormSigSelect stTilde).wCurr (ι (pop.get l))|)
                (fun i : Fin 1 ↦
                  |(scspStep V minNormSigSelect st).wCurr (pop.get (i.cast h1.symm)) -
                    (scspStep Vtilde minNormSigSelect stTilde).wCurr
                      (ι (pop.get (i.cast h1.symm)))|) fun _ ↦ rfl]
              simp only [Fin.sum_univ_one]
            rw [hpop_eq]
            have ha_s : pop.get ((0 : Fin 1).cast h1.symm) ∈ st.stream :=
              List.mem_of_mem_take (List.get_mem pop _)
            have ha_not_a : pop.get ((0 : Fin 1).cast h1.symm) ∉ st.active :=
              fun h ↦ List.disjoint_of_nodup_append hinv_s.2.1 h ha_s
            have ha_not_t : ι (pop.get ((0 : Fin 1).cast h1.symm)) ∉ stTilde.active := fun ht ↦
              ha_not_a (by rwa [hact_j, List.mem_map_of_injective hι_inj] at ht)
            have ha_ts : ι (pop.get ((0 : Fin 1).cast h1.symm)) ∈ stTilde.stream := by
              rw [hstr_j]; exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem ha_s))
            rw [scspStep_wCurr_of_notMem V minNormSigSelect ha_not_a,
              scspStep_wCurr_of_notMem Vtilde minNormSigSelect ha_not_t,
              hinv_s.2.2.2.2.2.1 _ ha_s, (hinv_T j).2.2.2.2.2.1 _ ha_ts]
            exact hstream_w_le _
        rw [heq_app, scspGeomConst_succ_of_lt hA hj_lt]; linarith
      refine ⟨fun hj1_lt ↦ ?_, fun hj1_eq ↦ ?_, hsucc_sum⟩
      · have hs_cons : ∃ a tl, st.stream = a :: tl := List.exists_cons_of_ne_nil (by
          rw [hstr_s]
          exact List.ne_nil_of_length_pos (by rw [List.length_drop, List.length_ofFn]; omega))
        rcases hs_cons with ⟨a, tl, hst_cons⟩
        refine ⟨?_, ?_⟩
        · rw [hsucc_t, hsucc_s, hstep_t.2.2.1, hstep_s.2.2.1, hact_j, hstr_j, hst_cons,
            List.eraseIdx_map, List.map_append]; simp
        · rw [hsucc_t, hsucc_s, hstep_t.2.2.2.1, hstep_s.2.2.2.1, hstr_j, hst_cons]; simp
      · have hs_nil : st.stream = [] := by
          rw [hstr_s, List.drop_eq_nil_iff, List.length_ofFn]; omega
        refine ⟨fun hMM' ↦ ?_, fun hlt ↦ ?_⟩
        · have htail0 : List.ofFn
              (fun q : Fin (Mtilde - M) ↦ (⟨M + q.1, by omega⟩ : Fin Mtilde)) = [] :=
            List.eq_nil_of_length_eq_zero (by simp [← hMM'])
          rw [hsucc_t, hsucc_s, hstep_t.2.2.1, hstep_s.2.2.1, hstep_t.2.2.2.1,
            hact_j, hstr_j, hs_nil, htail0]
          simp [List.eraseIdx_map]
        · have htail_cons := list_drop_finRange_succ_eq hlt
          rw [hsucc_t, hsucc_s, hstep_t.2.2.1, hstep_s.2.2.1, hstep_t.2.2.2.1,
            hact_j, hstr_j, hs_nil, List.map_nil, List.nil_append, htail_cons]
          simp [List.eraseIdx_map]
  exact ⟨fun j hj ↦ ⟨(h_all j hj.le).1 hj |>.1, (h_all j hj.le).1 hj |>.2,
    fun hlenT ↦ by
      obtain ⟨hrk, hn₀_ne, hn₀_ker, hm₀_ne, hlt⟩ := phase1_unique_at_step hA hV_ι δ hdlt hj
        ((h_all j hj.le).1 hj).1 (h_all j hj.le).2.2 hlenT
      exact ⟨hrk, _, _, hn₀_ne, hn₀_ker, hm₀_ne, hlt⟩,
    (h_all j hj.le).2.2⟩,
    (h_all (M - N) le_rfl).2.1 rfl |>.1, (h_all (M - N) le_rfl).2.1 rfl |>.2,
    (h_all (M - N) le_rfl).2.2⟩

end Phase1Main

end Papers.arxiv_2510_14916
