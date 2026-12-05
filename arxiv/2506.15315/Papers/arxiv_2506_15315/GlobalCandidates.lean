module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Gagneux, Mathurin Massias, and Emmanuel
   Soubies, "Proximal Operators of Sorted Nonconvex Penalties", arXiv:2506.15315 (v1),
   https://arxiv.org/abs/2506.15315v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15315.ConcaveWeights
public import Papers.arxiv_2506_15315.LocalMinimizers

/-!
# Global Minimizer Necessary Conditions and PAV Last-Block Recovery

Formalization of Section IV-C and Appendix G of
`arXiv:2506.15315v1`:

1. **Block-merging exclusion under `IsGlobalMinWeightRegime`**:
   `not_nonconvChi_gt_and_ge_of_isMinOn`, `not_merging_strict_chain`, and
   `hasPAVSplitInv_of_isLocalMinMaximalBlock_of_isMinOn`.
2. **Necessary conditions on global minimizers**:
   `IsFeasibleLastBlockStart`, `optimalLastBlockStart`, `globalCandidateSet`, and
   `globalMinSet_subset_globalCandidateSet`.
3. **Exact last-block recovery by PAV**:
   `pavBlocks_getLast_lo_eq_optimalLastBlockStart`, `pavAlgo_correct_last_block`, and
   `pavAlgo_correct_last_block_of_mem_globalMinSet`.

## Main declarations

* `Papers.arxiv_2506_15315.not_nonconvChi_gt_and_ge_of_isMinOn`,
  `Papers.arxiv_2506_15315.not_merging_strict_chain`,
  `Papers.arxiv_2506_15315.hasPAVSplitInv_of_isLocalMinMaximalBlock_of_isMinOn`
* `Papers.arxiv_2506_15315.prefixVec`, `Papers.arxiv_2506_15315.prefixEuclid`,
  `Papers.arxiv_2506_15315.extendWithConst`, `Papers.arxiv_2506_15315.zeroPadCandidate`,
  `Papers.arxiv_2506_15315.tailBlock`, `Papers.arxiv_2506_15315.nonconvChi_prefixVec`
* `Papers.arxiv_2506_15315.IsFeasibleLastBlockStart`,
  `Papers.arxiv_2506_15315.optimalLastBlockStart`,
  `Papers.arxiv_2506_15315.globalCandidateSet`,
  `Papers.arxiv_2506_15315.globalMinSet_subset_globalCandidateSet`,
  `Papers.arxiv_2506_15315.globalMinSet_subset_globalCandidateSet_lqKernel_oscarWeights`
* `Papers.arxiv_2506_15315.pavBlocks_getLast_lo_eq_optimalLastBlockStart`,
  `Papers.arxiv_2506_15315.pavAlgo_correct_last_block`,
  `Papers.arxiv_2506_15315.pavAlgo_correct_last_block_of_mem_globalMinSet`

## Source correspondence

Read against `TSP_clean.tex` (`arXiv:2506.15315v1`):

* `\label{lemma:merging}`: `not_nonconvChi_gt_and_ge_of_isMinOn`, `not_merging_strict_chain`,
  `hasPAVSplitInv_of_isLocalMinMaximalBlock_of_isMinOn`.
* `\label{theorem:oscar_ell_q_global_nec}`, `\label{proof:theorem:oscar_ell_q_global_nec}`:
  `IsFeasibleLastBlockStart`, `optimalLastBlockStart`, `globalCandidateSet`,
  `globalMinSet_subset_globalCandidateSet`,
  `globalMinSet_subset_globalCandidateSet_lqKernel_oscarWeights`.
* `\label{propo:PAV_correct_last_block}`: `pavBlocks_getLast_lo_eq_optimalLastBlockStart`,
  `pavAlgo_correct_last_block`, `pavAlgo_correct_last_block_of_mem_globalMinSet`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set Topology

namespace Papers.arxiv_2506_15315

/-! ### 1. Appendix G Merging Lemma and Split-Invariance of Global-Min Blocks -/

section MergingLemma

variable {p : ℕ}

/-- Appendix G, `\label{lemma:merging}` (strengthened to non-strict right inequality): under
`IsGlobalMinWeightRegime ψ₀ lam`, if the pooled value on `M = B₁.merge B₂ hadj` is positive and
globally minimizes `blockNonconvObj` on `[0, ∞)`, then one cannot simultaneously have
`nonconvChi M < nonconvChi B₁` and `nonconvChi M ≤ nonconvChi B₂`. -/
theorem not_nonconvChi_gt_and_ge_of_isMinOn {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i)
    (hreg : IsGlobalMinWeightRegime ψ₀ lam) {B₁ B₂ : Block p} (hadj : B₁.hi + 1 = B₂.lo)
    (hposM : 0 < nonconvChi ψ₀ lam y (B₁.merge B₂ hadj))
    (hminM : IsMinOn (blockNonconvObj ψ₀ lam y (B₁.merge B₂ hadj)) (Set.Ici 0)
      (nonconvChi ψ₀ lam y (B₁.merge B₂ hadj))) :
    ¬ (nonconvChi ψ₀ lam y (B₁.merge B₂ hadj) < nonconvChi ψ₀ lam y B₁ ∧
        nonconvChi ψ₀ lam y (B₁.merge B₂ hadj) ≤ nonconvChi ψ₀ lam y B₂) := by
  set M := B₁.merge B₂ hadj
  set χM := nonconvChi ψ₀ lam y M
  set χ₁ := nonconvChi ψ₀ lam y B₁
  set χ₂ := nonconvChi ψ₀ lam y B₂
  rintro ⟨h₁, h₂⟩
  have hpos₁ : 0 < χ₁ := hposM.trans h₁
  have hpos₂ : 0 < χ₂ := hposM.trans_le h₂
  rcases (blockAvg_nonneg M fun i _ ↦ hlam_nn i).eq_or_lt with hlam0 | hlamM_pos
  · have hzeroM := (blockAvg_eq_zero_iff_of_nonneg M fun i _ ↦ hlam_nn i).mp hlam0.symm
    have hlam₁0 : blockAvg lam B₁ = 0 :=
      (blockAvg_eq_zero_iff_of_nonneg B₁ fun i _ ↦ hlam_nn i).mpr fun i hi ↦
        hzeroM i (B₁.finset_merge B₂ hadj ▸ Finset.mem_union_left _ hi)
    have hlam₂0 : blockAvg lam B₂ = 0 :=
      (blockAvg_eq_zero_iff_of_nonneg B₂ fun i _ ↦ hlam_nn i).mpr fun i hi ↦
        hzeroM i (B₁.finset_merge B₂ hadj ▸ Finset.mem_union_right _ hi)
    have hχM_eq : χM = max (blockAvg y M) 0 := by
      rw [show χM = nonconvChi ψ₀ lam y M from rfl, nonconvChi_def, ← hlam0]; simp
    have hχ₁_eq : χ₁ = max (blockAvg y B₁) 0 := by
      rw [show χ₁ = nonconvChi ψ₀ lam y B₁ from rfl, nonconvChi_def, hlam₁0]; simp
    have hχ₂_eq : χ₂ = max (blockAvg y B₂) 0 := by
      rw [show χ₂ = nonconvChi ψ₀ lam y B₂ from rfl, nonconvChi_def, hlam₂0]; simp
    have hyM : χM = blockAvg y M := by
      rcases le_or_gt (blockAvg y M) 0 with hle | hgt
      · rw [hχM_eq, max_eq_right hle] at hposM; exact absurd hposM (lt_irrefl 0)
      · rw [hχM_eq, max_eq_left hgt.le]
    have hy₁ : χM < blockAvg y B₁ := by
      rcases le_or_gt (blockAvg y B₁) 0 with hle | hgt
      · rw [hχ₁_eq, max_eq_right hle] at hpos₁; exact absurd hpos₁ (lt_irrefl 0)
      · rwa [hχ₁_eq, max_eq_left hgt.le] at h₁
    have hy₂ : χM ≤ blockAvg y B₂ := by
      rcases le_or_gt (blockAvg y B₂) 0 with hle | hgt
      · rw [hχ₂_eq, max_eq_right hle] at hpos₂; exact absurd hpos₂ (lt_irrefl 0)
      · rwa [hχ₂_eq, max_eq_left hgt.le] at h₂
    have hc₁ : (0 : ℝ) < B₁.finset.card := by exact_mod_cast B₁.card_pos
    have hc₂ : (0 : ℝ) < B₂.finset.card := by exact_mod_cast B₂.card_pos
    have hcM : (M.finset.card : ℝ) = B₁.finset.card + B₂.finset.card := by
      exact_mod_cast B₁.card_merge B₂ hadj
    have hw := card_mul_blockAvg_merge y B₁ B₂ hadj
    nlinarith
  · have hlam_bds := blockAvg_merge_bounds hlam_anti B₁ B₂ hadj
    have hlam₁_pos : 0 < blockAvg lam B₁ := hlamM_pos.trans_le hlam_bds.2
    have hlam₂_nn : 0 ≤ blockAvg lam B₂ := blockAvg_nonneg B₂ fun i _ ↦ hlam_nn i
    obtain ⟨hmM, hdM⟩ := inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn hposM
    obtain ⟨hm₁, hd₁⟩ := inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn hpos₁
    obtain ⟨hm₂, hd₂⟩ := inflectionPoint_lt_and_deriv_eq_zero_of_nonconvChi_pos hψ hlam_nn hpos₂
    have hf₂_le : blockNonconvDeriv ψ₀ lam y B₂ χM ≤ 0 := by
      rcases h₂.eq_or_lt with heq₂ | hlt₂
      · rw [heq₂, hd₂]
      · have hm₂_le : inflectionPoint ψ₀ (blockAvg lam B₂) ≤ χM :=
          (inflectionPoint_mono_Ici hψ hlam₂_nn hlamM_pos.le hlam_bds.1).trans hmM.le
        have hc₂ : (0 : ℝ) < B₂.finset.card := by exact_mod_cast B₂.card_pos
        rw [blockNonconvDeriv_eq_card_mul_scalarProxDeriv] at hd₂ ⊢
        have hs₂ := (mul_eq_zero.mp hd₂).resolve_left hc₂.ne'
        refine mul_nonpos_of_nonneg_of_nonpos hc₂.le ?_
        rcases hlam₂_nn.eq_or_lt with hl₂0 | hl₂_pos
        · rw [scalarProxDeriv_eq, ← hl₂0, zero_mul, add_zero] at hs₂ ⊢; linarith
        · rw [← hs₂]
          exact (scalarProxDeriv_strictMonoOn_Ici hψ hl₂_pos _ ⟨hm₂_le, hposM⟩
            ⟨hm₂.le, hpos₂⟩ hlt₂).le
    have hf₁_nn : 0 ≤ blockNonconvDeriv ψ₀ lam y B₁ χM := by
      have hadd := blockNonconvDeriv_merge ψ₀ lam y B₁ B₂ hadj χM
      linarith
    have hχM_lt_m₁ : χM < inflectionPoint ψ₀ (blockAvg lam B₁) := by
      by_contra hge_m₁; push Not at hge_m₁
      have hc₁ : (0 : ℝ) < B₁.finset.card := by exact_mod_cast B₁.card_pos
      rw [blockNonconvDeriv_eq_card_mul_scalarProxDeriv] at hd₁
      have hs₁ := (mul_eq_zero.mp hd₁).resolve_left hc₁.ne'
      have hs_lt := scalarProxDeriv_strictMonoOn_Ici hψ hlam₁_pos (blockAvg y B₁)
        ⟨hge_m₁, hposM⟩ ⟨hm₁.le, hpos₁⟩ h₁
      rw [hs₁] at hs_lt
      have hf₁_neg : blockNonconvDeriv ψ₀ lam y B₁ χM < 0 := by
        rw [blockNonconvDeriv_eq_card_mul_scalarProxDeriv]
        exact mul_neg_of_pos_of_neg hc₁ hs_lt
      linarith
    have hmin_s : IsMinOn (scalarProxObj ψ₀ (blockAvg lam M) (blockAvg y M)) (Set.Ici 0) χM :=
      fun z hz ↦ blockNonconvObj_le_iff.mp (hminM hz)
    have hyM_ge_T : globalThreshold ψ₀ (blockAvg lam M) ≤ blockAvg y M := by
      by_contra hlt_T; push Not at hlt_T
      exact hposM.ne'
        ((isMinOn_scalarProxObj_zero_of_lt_globalThreshold hψ hlamM_pos hlt_T).2 χM
          hposM.le hmin_s)
    have htau_le_T := localThreshold_le_globalThreshold hψ hlamM_pos
    have hgt_tau : localThreshold ψ₀ (blockAvg lam M) < blockAvg y M := by
      by_contra hle_tau
      have hχ0 : χM = 0 := by
        rw [show χM = nonconvChi ψ₀ lam y M from rfl, nonconvChi_def]
        simp [hlamM_pos, hle_tau]
      exact hposM.ne' hχ0
    have hχM_eq_pos : χM = posLocalMin ψ₀ (blockAvg lam M) (blockAvg y M) := by
      rw [show χM = nonconvChi ψ₀ lam y M from rfl, nonconvChi_def]
      simp [hlamM_pos, hgt_tau]
    have hr_mono := (posLocalMin_strictMonoOn_y hψ hlamM_pos).monotoneOn
      htau_le_T (htau_le_T.trans hyM_ge_T) hyM_ge_T
    have hreg_le := (isGlobalMinWeightRegime_iff.mp hreg) M B₁ rfl
      (by simp [M]; have := B₁.lo_le_hi; have := B₂.lo_le_hi; omega)
    linarith

/-- Literal statement of Appendix G, `\label{lemma:merging}`: under
`IsGlobalMinWeightRegime ψ₀ lam`, for adjacent blocks `B₁`, `B₂` whose merged `nonconvChi` value is
positive and globally minimizes `blockNonconvObj` on `[0, ∞)`, one cannot have
`nonconvChi (B₁.merge B₂ hadj) < nonconvChi B₂ < nonconvChi B₁`. -/
theorem not_merging_strict_chain {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀)
    {lam y : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i)
    (hreg : IsGlobalMinWeightRegime ψ₀ lam) {B₁ B₂ : Block p} (hadj : B₁.hi + 1 = B₂.lo)
    (hposM : 0 < nonconvChi ψ₀ lam y (B₁.merge B₂ hadj))
    (hminM : IsMinOn (blockNonconvObj ψ₀ lam y (B₁.merge B₂ hadj)) (Set.Ici 0)
      (nonconvChi ψ₀ lam y (B₁.merge B₂ hadj))) :
    ¬ (nonconvChi ψ₀ lam y (B₁.merge B₂ hadj) < nonconvChi ψ₀ lam y B₂ ∧
        nonconvChi ψ₀ lam y B₂ < nonconvChi ψ₀ lam y B₁) := by
  rintro ⟨h₁, h₂⟩
  exact not_nonconvChi_gt_and_ge_of_isMinOn hψ hlam_anti hlam_nn hreg hadj hposM hminM
    ⟨h₁.trans h₂, h₁.le⟩

/-- Under `IsGlobalMinWeightRegime ψ₀ lam`, any positive maximal block `B` satisfying
`IsLocalMinMaximalBlock` whose block value globally minimizes `blockNonconvObj` on `[0, ∞)`
satisfies the PAV split-monotonicity invariant `HasPAVSplitInv`. -/
theorem hasPAVSplitInv_of_isLocalMinMaximalBlock_of_isMinOn {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y u : Fin p → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hreg : IsGlobalMinWeightRegime ψ₀ lam) {B : Block p}
    (hB : IsLocalMinMaximalBlock ψ₀ lam y u B) (hu_pos : 0 < u B.loFin)
    (hmin : IsMinOn (blockNonconvObj ψ₀ lam y B) (Set.Ici 0) (u B.loFin)) :
    HasPAVSplitInv (nonconvChi ψ₀ lam y) B := by
  obtain ⟨hu_eq, hsplits⟩ := ((isLocalMinMaximalBlock_def ψ₀ lam y u B).mp hB).2 hu_pos
  intro j hq hj
  rcases (hsplits j hq hj).1 with ⟨hl, hr⟩ | ⟨h21, hr⟩
  · exact ⟨hl.trans_eq hu_eq, hu_eq.symm.trans_le hr⟩
  · refine ⟨?_, hu_eq.symm.trans_le hr⟩
    by_contra hgt; push Not at hgt
    have hmerge := B.merge_leftSplit_rightSplit j hq hj
    have hposM : 0 < nonconvChi ψ₀ lam y
        ((B.leftSplit j hq hj).merge (B.rightSplit j hq hj) rfl) := by
      rw [hmerge, ← hu_eq]; exact hu_pos
    have hminM : IsMinOn (blockNonconvObj ψ₀ lam y
        ((B.leftSplit j hq hj).merge (B.rightSplit j hq hj) rfl)) (Set.Ici 0)
        (nonconvChi ψ₀ lam y ((B.leftSplit j hq hj).merge (B.rightSplit j hq hj) rfl)) := by
      rw [hmerge, ← hu_eq]; exact hmin
    exact not_nonconvChi_gt_and_ge_of_isMinOn hψ hlam_anti hlam_nn hreg rfl hposM hminM
      ⟨by rwa [hmerge], by rwa [hmerge, ← hu_eq]⟩

private lemma isMinOn_blockNonconvObj_nonconvChi_of_le_zero {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam y : Fin p → ℝ} (hlam_nn : ∀ i, 0 ≤ lam i)
    {B : Block p} (hpos : 0 < nonconvChi ψ₀ lam y B)
    (hle0 : blockNonconvObj ψ₀ lam y B (nonconvChi ψ₀ lam y B) ≤
      blockNonconvObj ψ₀ lam y B 0) :
    IsMinOn (blockNonconvObj ψ₀ lam y B) (Set.Ici 0) (nonconvChi ψ₀ lam y B) := by
  intro z hz
  change blockNonconvObj ψ₀ lam y B (nonconvChi ψ₀ lam y B) ≤ blockNonconvObj ψ₀ lam y B z
  rw [blockNonconvObj_le_iff] at hle0 ⊢
  rcases (blockAvg_nonneg B fun i _ ↦ hlam_nn i).eq_or_lt with h0 | hlam_pos
  · have hχ_eq : nonconvChi ψ₀ lam y B = max (blockAvg y B) 0 := by
      rw [nonconvChi_def, ← h0]; simp
    have hy_pos : 0 < blockAvg y B := by
      rcases le_or_gt (blockAvg y B) 0 with hle | hgt
      · rw [hχ_eq, max_eq_right hle] at hpos; exact absurd hpos (lt_irrefl 0)
      · exact hgt
    rw [hχ_eq, max_eq_left hy_pos.le, scalarProxObj_eq, scalarProxObj_eq, ← h0]
    nlinarith
  · have hgt_tau : localThreshold ψ₀ (blockAvg lam B) < blockAvg y B := by
      by_contra hle_tau
      rw [nonconvChi_def] at hpos; simp [hlam_pos, hle_tau] at hpos
    have hχ_eq : nonconvChi ψ₀ lam y B = posLocalMin ψ₀ (blockAvg lam B) (blockAvg y B) := by
      rw [nonconvChi_def]; simp [hlam_pos, hgt_tau]
    rw [hχ_eq] at hle0 ⊢
    rcases lt_trichotomy (blockAvg y B) (globalThreshold ψ₀ (blockAvg lam B)) with hlt | heq | hgt
    · obtain ⟨hmin0, huniq0⟩ := isMinOn_scalarProxObj_zero_of_lt_globalThreshold hψ hlam_pos hlt
      have hmin_r : IsMinOn (scalarProxObj ψ₀ (blockAvg lam B) (blockAvg y B)) (Set.Ici 0)
          (posLocalMin ψ₀ (blockAvg lam B) (blockAvg y B)) :=
        fun w hw ↦ hle0.trans (hmin0 hw)
      exact absurd (huniq0 _ (hχ_eq ▸ hpos.le) hmin_r) (hχ_eq ▸ hpos.ne')
    · exact (isMinOn_scalarProxObj_of_eq_globalThreshold hψ hlam_pos heq).2.1 hz
    · exact (isMinOn_scalarProxObj_posLocalMin_of_gt_globalThreshold hψ hlam_pos hgt).1 hz

end MergingLemma

/-! ### 2. Necessary Conditions on Global Minimizers -/

section GlobalNecessaryConditions

/-- Restriction of a vector `v : Fin p → ℝ` to its first `k` coordinates (`k ≤ p`). -/
def prefixVec {p : ℕ} (v : Fin p → ℝ) (k : ℕ) (hk : k ≤ p) : Fin k → ℝ :=
  fun i ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

theorem prefixVec_def {p : ℕ} (v : Fin p → ℝ) (k : ℕ) (hk : k ≤ p) :
    prefixVec v k hk = fun i ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
  ext i; rw [prefixVec]

@[simp]
theorem prefixVec_apply {p : ℕ} (v : Fin p → ℝ) (k : ℕ) (hk : k ≤ p) (i : Fin k) :
    prefixVec v k hk i = v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by rw [prefixVec]

/-- Restriction of `v : EuclideanSpace ℝ (Fin p)` to `EuclideanSpace ℝ (Fin k)` (`k ≤ p`). -/
def prefixEuclid {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k ≤ p) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (prefixVec (fun i ↦ v i) k hk)

theorem prefixEuclid_def {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k ≤ p) :
    prefixEuclid v k hk = WithLp.toLp 2 (prefixVec (fun i ↦ v i) k hk) := by rw [prefixEuclid]

@[simp]
theorem prefixEuclid_apply {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (k : ℕ) (hk : k ≤ p)
    (i : Fin k) :
    prefixEuclid v k hk i = v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by rw [prefixEuclid_def]; simp

/-- Extend `u : Fin k → ℝ` (`k ≤ p`) to `EuclideanSpace ℝ (Fin p)` by filling indices `i ≥ k` with
a constant value `c`. -/
def extendWithConst {p k : ℕ} (_hk : k ≤ p) (u : Fin k → ℝ) (c : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i : Fin p ↦ if hi : i.val < k then u ⟨i.val, hi⟩ else c)

theorem extendWithConst_def {p k : ℕ} (hk : k ≤ p) (u : Fin k → ℝ) (c : ℝ) :
    extendWithConst hk u c =
      WithLp.toLp 2 (fun i : Fin p ↦ if hi : i.val < k then u ⟨i.val, hi⟩ else c) := by
  rw [extendWithConst]

theorem extendWithConst_apply_of_lt {p k : ℕ} (hk : k ≤ p) (u : Fin k → ℝ) (c : ℝ)
    {i : Fin p} (hi : i.val < k) :
    extendWithConst hk u c i = u ⟨i.val, hi⟩ := by
  rw [extendWithConst_def]; simp [hi]

theorem extendWithConst_apply_of_ge {p k : ℕ} (hk : k ≤ p) (u : Fin k → ℝ) (c : ℝ)
    {i : Fin p} (hi : k ≤ i.val) :
    extendWithConst hk u c i = c := by
  rw [extendWithConst_def]; simp [not_lt.mpr hi]

/-- Extend `u : EuclideanSpace ℝ (Fin k)` (`k ≤ p`) to `EuclideanSpace ℝ (Fin p)` by padding with
zeros on indices `i ≥ k`. -/
def zeroPadCandidate {p k : ℕ} (hk : k ≤ p) (u : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin p) :=
  extendWithConst hk (fun i ↦ u i) 0

theorem zeroPadCandidate_def {p k : ℕ} (hk : k ≤ p) (u : EuclideanSpace ℝ (Fin k)) :
    zeroPadCandidate hk u = extendWithConst hk (fun i ↦ u i) 0 := by rw [zeroPadCandidate]

theorem zeroPadCandidate_apply_of_lt {p k : ℕ} (hk : k ≤ p) (u : EuclideanSpace ℝ (Fin k))
    {i : Fin p} (hi : i.val < k) :
    zeroPadCandidate hk u i = u ⟨i.val, hi⟩ := by
  rw [zeroPadCandidate_def, extendWithConst_apply_of_lt hk _ 0 hi]

theorem zeroPadCandidate_apply_of_ge {p k : ℕ} (hk : k ≤ p) (u : EuclideanSpace ℝ (Fin k))
    {i : Fin p} (hi : k ≤ i.val) :
    zeroPadCandidate hk u i = 0 := by
  rw [zeroPadCandidate_def, extendWithConst_apply_of_ge hk _ 0 hi]

/-- Contiguous suffix block `[idx.val, p - 1]` starting at `idx : Fin p`. -/
def tailBlock {p : ℕ} (idx : Fin p) : Block p :=
  ⟨idx.val, p - 1, Nat.le_sub_one_of_lt idx.isLt,
    Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) idx.isLt) Nat.one_pos⟩

theorem tailBlock_def {p : ℕ} (idx : Fin p) :
    tailBlock idx =
      ⟨idx.val, p - 1, Nat.le_sub_one_of_lt idx.isLt,
        Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) idx.isLt) Nat.one_pos⟩ := by rw [tailBlock]

@[simp] theorem tailBlock_lo {p : ℕ} (idx : Fin p) : (tailBlock idx).lo = idx.val := by
  rw [tailBlock_def]

@[simp] theorem tailBlock_hi {p : ℕ} (idx : Fin p) : (tailBlock idx).hi = p - 1 := by
  rw [tailBlock_def]

@[simp] theorem tailBlock_loFin {p : ℕ} (idx : Fin p) : (tailBlock idx).loFin = idx := by
  ext; simp

theorem mem_tailBlock_finset_iff {p : ℕ} (idx i : Fin p) :
    i ∈ (tailBlock idx).finset ↔ idx.val ≤ i.val := by
  rw [Block.mem_finset_iff, tailBlock_lo, tailBlock_hi]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.le_sub_one_of_lt i.isLt⟩⟩

/-- Evaluating `nonconvChi` on the `k`-prefix problem at `B : Block k` coincides with evaluating
`nonconvChi` on the full problem at `B.castLE hk`. -/
theorem nonconvChi_prefixVec {p k : ℕ} (hk : k ≤ p) (ψ₀ : ℝ → ℝ) (lam y : Fin p → ℝ)
    (B : Block k) :
    nonconvChi ψ₀ (prefixVec lam k hk) (prefixVec y k hk) B =
      nonconvChi ψ₀ lam y (B.castLE hk) := by
  rw [nonconvChi_def, nonconvChi_def, prefixVec_def, prefixVec_def,
    blockAvg_castLE hk lam B, blockAvg_castLE hk y B]

/-- The `k`-prefix of an antitone weight vector is antitone. -/
theorem prefixVec_antitone {p k : ℕ} {lam : Fin p → ℝ} (hanti : Antitone lam) (hk : k ≤ p) :
    Antitone (prefixVec lam k hk) := by
  intro i j hij
  exact hanti (Fin.le_def.mpr (Fin.le_def.mp hij))

/-- The `k`-prefix of a nonnegative weight vector is nonnegative. -/
theorem prefixVec_nonneg {p k : ℕ} {lam : Fin p → ℝ} (hnn : ∀ i, 0 ≤ lam i) (hk : k ≤ p) :
    ∀ i : Fin k, 0 ≤ prefixVec lam k hk i :=
  fun i ↦ by rw [prefixVec_apply]; exact hnn _

/-- The `k`-prefix of a vector in `nonnegAntitoneCone p` lies in `nonnegAntitoneCone k`. -/
theorem prefixEuclid_mem_cone {p k : ℕ} {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ nonnegAntitoneCone p) (hk : k ≤ p) :
    prefixEuclid y k hk ∈ nonnegAntitoneCone k := by
  have hyK := mem_nonnegAntitoneCone_iff.mp hy
  exact mem_nonnegAntitoneCone_iff.mpr
    ⟨fun i j hij ↦ by simp only [prefixEuclid_apply]; exact hyK.1 (Fin.le_def.mp hij),
     fun i ↦ by simp only [prefixEuclid_apply]; exact hyK.2 _⟩

/-- Extending a nonnegative antitone `k`-prefix by a constant `c ≥ 0` bounded above by the last
prefix entry preserves membership in `nonnegAntitoneCone p`. -/
theorem extendWithConst_mem_cone {p k : ℕ} (hk : k ≤ p) {u : Fin k → ℝ}
    (hu_anti : Antitone u) (hu_nn : ∀ i, 0 ≤ u i) {c : ℝ} (hc_nn : 0 ≤ c)
    (hprev : ∀ hpos : 0 < k, k < p → c ≤ u ⟨k - 1, Nat.sub_lt hpos Nat.one_pos⟩) :
    extendWithConst hk u c ∈ nonnegAntitoneCone p := by
  rw [mem_nonnegAntitoneCone_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · rw [extendWithConst_apply_of_lt hk u c hi, extendWithConst_apply_of_lt hk u c hj]
      exact hu_anti (Fin.le_def.mp hij)
    · rw [extendWithConst_apply_of_lt hk u c hi,
        extendWithConst_apply_of_ge hk u c (not_lt.mp hj)]
      have hpos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hi
      have hkp : k < p := lt_of_le_of_lt (not_lt.mp hj) j.isLt
      exact (hprev hpos hkp).trans (hu_anti (show (⟨i.val, hi⟩ : Fin k) ≤ ⟨k - 1, _⟩ by
        change i.val ≤ k - 1; omega))
    · have : i.val ≤ j.val := hij; omega
    · rw [extendWithConst_apply_of_ge hk u c (not_lt.mp hi),
        extendWithConst_apply_of_ge hk u c (not_lt.mp hj)]
  · dsimp only
    by_cases hi : i.val < k
    · rw [extendWithConst_apply_of_lt hk u c hi]; exact hu_nn _
    · rw [extendWithConst_apply_of_ge hk u c (not_lt.mp hi)]; exact hc_nn

/-- Zero-padding a vector in `nonnegAntitoneCone k` produces a vector in `nonnegAntitoneCone p`. -/
theorem zeroPadCandidate_mem_cone {p k : ℕ} (hk : k ≤ p) {u : EuclideanSpace ℝ (Fin k)}
    (hu : u ∈ nonnegAntitoneCone k) :
    zeroPadCandidate hk u ∈ nonnegAntitoneCone p := by
  have huK := mem_nonnegAntitoneCone_iff.mp hu
  rw [zeroPadCandidate_def]
  exact extendWithConst_mem_cone hk huK.1 huK.2 le_rfl fun _ _ ↦ huK.2 _

private lemma dist_extendWithConst_eq {p k : ℕ} (hk : k ≤ p)
    (v u : EuclideanSpace ℝ (Fin k)) (c : ℝ) :
    dist (extendWithConst hk (fun i ↦ v i) c) (extendWithConst hk (fun i ↦ u i) c) =
      dist v u := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖extendWithConst hk (fun i ↦ v i) c - extendWithConst hk (fun i ↦ u i) c‖ ^ 2 =
      ‖v - u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let S : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ i.val < k
    have h0 : ∀ i ∈ (Finset.univ : Finset (Fin p)), i ∉ S →
        ‖(extendWithConst hk (fun j ↦ v j) c - extendWithConst hk (fun j ↦ u j) c) i‖ ^ 2 =
          0 := by
      intro i _ hi
      have hge : k ≤ i.val :=
        not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp [PiLp.sub_apply, extendWithConst_apply_of_ge hk _ c hge]
    rw [← Finset.sum_subset (Finset.subset_univ S) h0]
    refine Finset.sum_bij (fun (i : Fin p) (hi : i ∈ S) ↦
      (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      fun i hi ↦ ?_
    have hlt := (Finset.mem_filter.mp hi).2
    simp [PiLp.sub_apply, extendWithConst_apply_of_lt hk _ c hlt]
  nlinarith [norm_nonneg
    (extendWithConst hk (fun i ↦ v i) c - extendWithConst hk (fun i ↦ u i) c),
    norm_nonneg (v - u)]

private lemma nonconvProxObj_extendWithConst {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (idx : Fin p) (u : Fin idx.val → ℝ) (c : ℝ) :
    nonconvProxObj ψ₀ lam y (extendWithConst idx.isLt.le u c) =
      nonconvProxObj ψ₀ (prefixVec lam idx.val idx.isLt.le)
        (prefixEuclid y idx.val idx.isLt.le) (WithLp.toLp 2 u) +
      blockNonconvObj ψ₀ lam (fun i ↦ y i) (tailBlock idx) c := by
  rw [nonconvProxObj_eq_sum_scalarProxObj, nonconvProxObj_eq_sum_scalarProxObj,
    blockNonconvObj_eq_sum_scalarProxObj]
  let S : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ i.val < idx.val
  have hunion : S ∪ (tailBlock idx).finset = Finset.univ := by
    ext i; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_tailBlock_finset_iff]
    exact iff_true_intro (lt_or_ge i.val idx.val)
  have hdisj : Disjoint S (tailBlock idx).finset := by
    rw [Finset.disjoint_left]; intro i hi₁ hi₂
    exact not_le_of_gt (Finset.mem_filter.mp hi₁).2 ((mem_tailBlock_finset_iff idx i).mp hi₂)
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij (fun (i : Fin p) (hi : i ∈ S) ↦
      (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin idx.val))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.val, lt_trans j.isLt idx.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      fun i hi ↦ ?_
    have hlt := (Finset.mem_filter.mp hi).2
    rw [extendWithConst_apply_of_lt idx.isLt.le u c hlt, prefixVec_apply, prefixEuclid_apply]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [extendWithConst_apply_of_ge idx.isLt.le u c ((mem_tailBlock_finset_iff idx i).mp hi)]

private lemma eq_extendWithConst_of_const_tailBlock {p : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (idx : Fin p) (hconst : ∀ i ∈ (tailBlock idx).finset, x i = x idx) :
    x = extendWithConst idx.isLt.le (fun j ↦ prefixEuclid x idx.val idx.isLt.le j) (x idx) := by
  ext i
  by_cases hi : i.val < idx.val
  · rw [extendWithConst_apply_of_lt idx.isLt.le _ _ hi, prefixEuclid_apply]
  · rw [extendWithConst_apply_of_ge idx.isLt.le _ _ (not_lt.mp hi)]
    exact hconst i ((mem_tailBlock_finset_iff idx i).mpr (not_lt.mp hi))

private lemma prefixEuclid_mem_localMinSet_of_isMaximalBlock_tailBlock {p : ℕ}
    {ψ₀ : ℝ → ℝ} {lam : Fin p → ℝ} {y x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ localMinSet ψ₀ lam y) {idx : Fin p}
    (hmax : IsMaximalBlock (fun i ↦ x i) (tailBlock idx)) :
    prefixEuclid x idx.val idx.isLt.le ∈
      localMinSet ψ₀ (prefixVec lam idx.val idx.isLt.le) (prefixEuclid y idx.val idx.isLt.le) := by
  obtain ⟨hx_cone, hx_loc⟩ := mem_localMinSet_def.mp hx
  have hxK := mem_nonnegAntitoneCone_iff.mp hx_cone
  let x_pre := prefixEuclid x idx.val idx.isLt.le
  rw [mem_localMinSet_def]
  refine ⟨prefixEuclid_mem_cone hx_cone idx.isLt.le, ?_⟩
  have hx_eq : x = extendWithConst idx.isLt.le (fun j ↦ x_pre j) (x idx) :=
    eq_extendWithConst_of_const_tailBlock x idx fun i hi ↦ by
      simpa only [tailBlock_lo] using hmax.1 i hi
  obtain ⟨r_loc, hr_pos, hr_min⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hx_loc)
  rcases Nat.eq_zero_or_pos idx.val with h0 | hpos
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨1, one_pos, fun v _ _ ↦ ?_⟩
    have hv_eq : v = x_pre := by ext j; exact absurd j.isLt (by omega)
    rw [hv_eq]
  · have hprev_gt : x idx < x ⟨idx.val - 1, lt_trans (Nat.sub_lt hpos Nat.one_pos) idx.isLt⟩ := by
      have hgt := isMaximalBlock_antitone_prev_gt hxK.1 hmax (by simp [hpos])
      simpa only [tailBlock_lo] using hgt
    let gap := x_pre ⟨idx.val - 1, Nat.sub_lt hpos Nat.one_pos⟩ - x idx
    have hgap_pos : 0 < gap := by
      dsimp [gap, x_pre]; rw [prefixEuclid_apply]; linarith
    let δ := min r_loc gap
    have hδ_pos : 0 < δ := lt_min hr_pos hgap_pos
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun v hv_dist hv_cone ↦ ?_⟩
    have hvK := mem_nonnegAntitoneCone_iff.mp hv_cone
    let v_ext := extendWithConst idx.isLt.le (fun j ↦ v j) (x idx)
    have hv_ext_cone : v_ext ∈ nonnegAntitoneCone p := by
      refine extendWithConst_mem_cone idx.isLt.le hvK.1 hvK.2 (hxK.2 idx) fun _ _ ↦ ?_
      have hd := (PiLp.dist_apply_le v x_pre ⟨idx.val - 1, Nat.sub_lt hpos Nat.one_pos⟩).trans_lt
        (hv_dist.trans_le (min_le_right _ _))
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have hv_ext_dist : dist v_ext x < r_loc := by
      rw [hx_eq, dist_extendWithConst_eq]
      exact hv_dist.trans_le (min_le_left _ _)
    have hle := hr_min hv_ext_dist hv_ext_cone
    rw [hx_eq, nonconvProxObj_extendWithConst, nonconvProxObj_extendWithConst] at hle
    have hx_pre_eq : WithLp.toLp 2 (fun j ↦ x_pre j) = x_pre := rfl
    have hv_eq : WithLp.toLp 2 (fun j ↦ v j) = v := rfl
    rw [hx_pre_eq, hv_eq] at hle
    linarith

/-- Feasibility predicate for `idx : Fin p` as the starting index of a positive `nonconvChi` last
block in `\label{theorem:oscar_ell_q_global_nec}`: there exists a prefix local minimizer `u` on
`Fin idx.val` strictly exceeding `nonconvChi (tailBlock idx)` at `idx.val - 1` (whenever
`0 < idx.val`), so `tailBlock idx` forms the last maximal constant block of the extended vector. -/
def IsFeasibleLastBlockStart {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (idx : Fin p) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin idx.val),
    u ∈ localMinSet ψ₀ (prefixVec lam idx.val idx.isLt.le)
          (prefixEuclid y idx.val idx.isLt.le) ∧
    ∀ hpos : 0 < idx.val,
      nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock idx) <
        u ⟨idx.val - 1, Nat.sub_lt hpos Nat.one_pos⟩

theorem isFeasibleLastBlockStart_def {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (idx : Fin p) :
    IsFeasibleLastBlockStart ψ₀ lam y idx =
      ∃ u : EuclideanSpace ℝ (Fin idx.val),
        u ∈ localMinSet ψ₀ (prefixVec lam idx.val idx.isLt.le)
              (prefixEuclid y idx.val idx.isLt.le) ∧
        ∀ hpos : 0 < idx.val,
          nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock idx) <
            u ⟨idx.val - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
  rw [IsFeasibleLastBlockStart]

@[simp]
theorem isFeasibleLastBlockStart_iff {p : ℕ} {ψ₀ : ℝ → ℝ} {lam : Fin p → ℝ}
    {y : EuclideanSpace ℝ (Fin p)} {idx : Fin p} :
    IsFeasibleLastBlockStart ψ₀ lam y idx ↔
      ∃ u : EuclideanSpace ℝ (Fin idx.val),
        u ∈ localMinSet ψ₀ (prefixVec lam idx.val idx.isLt.le)
              (prefixEuclid y idx.val idx.isLt.le) ∧
        ∀ hpos : 0 < idx.val,
          nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock idx) <
            u ⟨idx.val - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
  rw [IsFeasibleLastBlockStart]

/-- Index `0` is always a feasible last-block start (the empty prefix is vacuously a local
minimizer on `Fin 0`). -/
theorem isFeasibleLastBlockStart_zero {p : ℕ} (hp : 0 < p) (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    IsFeasibleLastBlockStart ψ₀ lam y ⟨0, hp⟩ := by
  rw [isFeasibleLastBlockStart_iff]
  refine ⟨0, mem_localMinSet_def.mpr ⟨zero_mem_nonnegAntitoneCone 0, ?_⟩,
    fun hpos ↦ absurd hpos (lt_irrefl 0)⟩
  rw [IsLocalMinOn, IsMinFilter]
  refine Filter.Eventually.of_forall fun v ↦ ?_
  have hv : v = 0 := by ext i; exact Fin.elim0 i
  rw [hv]

/-- The largest index `i★ : Fin p` satisfying `IsFeasibleLastBlockStart ψ₀ lam y`. -/
noncomputable def optimalLastBlockStart {p : ℕ} (hp : 0 < p) (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : Fin p :=
  (@Finset.filter (Fin p) (IsFeasibleLastBlockStart ψ₀ lam y) (Classical.decPred _)
      Finset.univ).max'
    ⟨⟨0, hp⟩, (@Finset.mem_filter (Fin p) (IsFeasibleLastBlockStart ψ₀ lam y)
      (Classical.decPred _) Finset.univ ⟨0, hp⟩).mpr
      ⟨Finset.mem_univ _, isFeasibleLastBlockStart_zero hp ψ₀ lam y⟩⟩

/-- `optimalLastBlockStart` satisfies `IsFeasibleLastBlockStart`. -/
theorem isFeasibleLastBlockStart_optimalLastBlockStart {p : ℕ} (hp : 0 < p) (ψ₀ : ℝ → ℝ)
    (lam : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin p)) :
    IsFeasibleLastBlockStart ψ₀ lam y (optimalLastBlockStart hp ψ₀ lam y) := by
  let S := @Finset.filter (Fin p) (IsFeasibleLastBlockStart ψ₀ lam y) (Classical.decPred _)
    Finset.univ
  have hmem : optimalLastBlockStart hp ψ₀ lam y ∈ S := Finset.max'_mem S _
  exact ((@Finset.mem_filter (Fin p) (IsFeasibleLastBlockStart ψ₀ lam y) (Classical.decPred _)
    Finset.univ (optimalLastBlockStart hp ψ₀ lam y)).mp hmem).2

/-- Any feasible last-block start `idx` satisfies `idx ≤ optimalLastBlockStart hp ψ₀ lam y`. -/
theorem le_optimalLastBlockStart {p : ℕ} (hp : 0 < p) {ψ₀ : ℝ → ℝ} {lam : Fin p → ℝ}
    {y : EuclideanSpace ℝ (Fin p)} {idx : Fin p}
    (h : IsFeasibleLastBlockStart ψ₀ lam y idx) :
    idx ≤ optimalLastBlockStart hp ψ₀ lam y := by
  let S := @Finset.filter (Fin p) (IsFeasibleLastBlockStart ψ₀ lam y) (Classical.decPred _)
    Finset.univ
  exact Finset.le_max' S idx
    ((@Finset.mem_filter (Fin p) (IsFeasibleLastBlockStart ψ₀ lam y) (Classical.decPred _)
      Finset.univ idx).mpr ⟨Finset.mem_univ _, h⟩)

/-- Candidate set `𝒮_p` of `\label{theorem:oscar_ell_q_global_nec}`, consisting of feasible
extensions of local minimizers on `Fin i★` by `nonconvChi (tailBlock i★)` together with
zero-padded prefix local minimizers for `idx : Fin p`. -/
noncomputable def globalCandidateSet {p : ℕ} (hp : 0 < p) (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) : Set (EuclideanSpace ℝ (Fin p)) :=
  let iStar := optimalLastBlockStart hp ψ₀ lam y
  {x | ∃ u ∈ localMinSet ψ₀ (prefixVec lam iStar.val iStar.isLt.le)
        (prefixEuclid y iStar.val iStar.isLt.le),
      (∀ hpos : 0 < iStar.val,
        nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock iStar) <
          u ⟨iStar.val - 1, Nat.sub_lt hpos Nat.one_pos⟩) ∧
      x = extendWithConst iStar.isLt.le (fun i ↦ u i)
            (nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock iStar))} ∪
  ⋃ idx : Fin p,
    {x | ∃ u ∈ localMinSet ψ₀ (prefixVec lam idx.val idx.isLt.le)
          (prefixEuclid y idx.val idx.isLt.le),
        x = zeroPadCandidate idx.isLt.le u}

theorem globalCandidateSet_def {p : ℕ} (hp : 0 < p) (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin p)) :
    globalCandidateSet hp ψ₀ lam y =
      (let iStar := optimalLastBlockStart hp ψ₀ lam y
      {x | ∃ u ∈ localMinSet ψ₀ (prefixVec lam iStar.val iStar.isLt.le)
            (prefixEuclid y iStar.val iStar.isLt.le),
          (∀ hpos : 0 < iStar.val,
            nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock iStar) <
              u ⟨iStar.val - 1, Nat.sub_lt hpos Nat.one_pos⟩) ∧
          x = extendWithConst iStar.isLt.le (fun i ↦ u i)
                (nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock iStar))} ∪
      ⋃ idx : Fin p,
        {x | ∃ u ∈ localMinSet ψ₀ (prefixVec lam idx.val idx.isLt.le)
              (prefixEuclid y idx.val idx.isLt.le),
            x = zeroPadCandidate idx.isLt.le u}) := by
  rw [globalCandidateSet]

theorem mem_globalCandidateSet_iff {p : ℕ} {hp : 0 < p} {ψ₀ : ℝ → ℝ} {lam : Fin p → ℝ}
    {y x : EuclideanSpace ℝ (Fin p)} :
    x ∈ globalCandidateSet hp ψ₀ lam y ↔
      (∃ u ∈ localMinSet ψ₀
            (prefixVec lam (optimalLastBlockStart hp ψ₀ lam y).val
              (optimalLastBlockStart hp ψ₀ lam y).isLt.le)
            (prefixEuclid y (optimalLastBlockStart hp ψ₀ lam y).val
              (optimalLastBlockStart hp ψ₀ lam y).isLt.le),
          (∀ hpos : 0 < (optimalLastBlockStart hp ψ₀ lam y).val,
            nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock (optimalLastBlockStart hp ψ₀ lam y)) <
              u ⟨(optimalLastBlockStart hp ψ₀ lam y).val - 1, Nat.sub_lt hpos Nat.one_pos⟩) ∧
          x = extendWithConst (optimalLastBlockStart hp ψ₀ lam y).isLt.le (fun i ↦ u i)
                (nonconvChi ψ₀ lam (fun i ↦ y i)
                  (tailBlock (optimalLastBlockStart hp ψ₀ lam y)))) ∨
      ∃ idx : Fin p,
        ∃ u ∈ localMinSet ψ₀ (prefixVec lam idx.val idx.isLt.le)
              (prefixEuclid y idx.val idx.isLt.le),
          x = zeroPadCandidate idx.isLt.le u := by
  rw [globalCandidateSet_def]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion]

private lemma not_lt_of_hasPAVSplitInv_tailBlock_of_isFeasibleLastBlockStart {p : ℕ}
    {ψ₀ : ℝ → ℝ} (hψ : IsNonconvexScalarPenalty ψ₀) {lam : Fin p → ℝ}
    (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ nonnegAntitoneCone p)
    {idx k : Fin p}
    (hinv : HasPAVSplitInv (nonconvChi ψ₀ lam (fun i ↦ y i)) (tailBlock idx))
    (hfeas : IsFeasibleLastBlockStart ψ₀ lam y k) :
    ¬ idx < k := by
  intro hlt
  have hlt_val : idx.val < k.val := hlt
  have hk_pos : 0 < k.val := lt_of_le_of_lt (Nat.zero_le _) hlt_val
  set χ := nonconvChi ψ₀ lam (fun i ↦ y i)
  have hq_k : (tailBlock idx).lo ≤ k.val - 1 := by simp; omega
  have hj_k : k.val - 1 < (tailBlock idx).hi := by simp; have := k.isLt; omega
  have hright_k : (tailBlock idx).rightSplit (k.val - 1) hq_k hj_k = tailBlock k :=
    Block.ext (by simp; omega) (by simp)
  have hχ_idx_le_k : χ (tailBlock idx) ≤ χ (tailBlock k) := by
    have hr := (hinv (k.val - 1) hq_k hj_k).2
    rwa [hright_k] at hr
  obtain ⟨u, hu_loc, hu_gt⟩ := isFeasibleLastBlockStart_iff.mp hfeas
  obtain ⟨hu_cone, hu_blocks⟩ := (mem_localMinSet_iff hψ
    (prefixVec_antitone hlam_anti k.isLt.le) (prefixVec_nonneg hlam_nn k.isLt.le)
    (prefixEuclid_mem_cone hy k.isLt.le)).mp hu_loc
  have huK := mem_nonnegAntitoneCone_iff.mp hu_cone
  let idxFin : Fin k.val := ⟨idx.val, hlt_val⟩
  let B_u : Block k.val := maximalBlockOf (fun i ↦ u i) idxFin
  have hB_u_max : IsMaximalBlock (fun i ↦ u i) B_u := isMaximalBlock_maximalBlockOf _ idxFin
  have hidx_mem := (Block.mem_finset_iff B_u idxFin).mp (mem_maximalBlockOf _ idxFin)
  dsimp [idxFin] at hidx_mem
  have hB_u_loc := hu_blocks B_u hB_u_max
  set uVal := u B_u.loFin
  have hu_hi_eq : u B_u.hiFin = uVal := hB_u_max.1 B_u.hiFin B_u.hiFin_mem_finset
  have hu_last_le : u ⟨k.val - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ ≤ uVal := by
    rw [← hu_hi_eq]
    exact huK.1 (show B_u.hiFin ≤ ⟨k.val - 1, _⟩ by
      change B_u.hi ≤ k.val - 1; have := B_u.hi_lt; omega)
  have hχk_lt_uVal : χ (tailBlock k) < uVal := (hu_gt hk_pos).trans_le hu_last_le
  have huVal_pos : 0 < uVal := (nonconvChi_nonneg hψ lam _ (tailBlock k)).trans_lt hχk_lt_uVal
  let S : Block p := ⟨idx.val, B_u.hi, hidx_mem.2, lt_trans B_u.hi_lt k.isLt⟩
  have huVal_le_S : uVal ≤ χ S := by
    rcases (hidx_mem.1 : B_u.lo ≤ idx.val).eq_or_lt with hlo_eq | hlo_lt
    · have hu_eq_χ := (((isLocalMinMaximalBlock_def _ _ _ _ _).mp hB_u_loc).2 huVal_pos).1
      have hpre_eq : (fun i ↦ prefixEuclid y k.val k.isLt.le i) =
          prefixVec (fun i ↦ y i) k.val k.isLt.le := by ext i; simp
      dsimp [uVal]
      rw [hu_eq_χ, hpre_eq, nonconvChi_prefixVec]
      have hcast_eq : B_u.castLE k.isLt.le = S :=
        Block.ext (by rw [Block.castLE_lo]; dsimp [S]; exact hlo_eq)
          (by rw [Block.castLE_hi])
      rw [hcast_eq]
    · have hq_u : B_u.lo ≤ idx.val - 1 := by omega
      have hj_u : idx.val - 1 < B_u.hi := by have := hidx_mem.2; omega
      have hle_rs := hB_u_loc.le_rightSplit_of_pos huVal_pos (idx.val - 1) hq_u hj_u
      have hpre_eq : (fun i ↦ prefixEuclid y k.val k.isLt.le i) =
          prefixVec (fun i ↦ y i) k.val k.isLt.le := by ext i; simp
      rw [hpre_eq, nonconvChi_prefixVec] at hle_rs
      have hcast_eq : (B_u.rightSplit (idx.val - 1) hq_u hj_u).castLE k.isLt.le = S :=
        Block.ext (by rw [Block.castLE_lo, Block.rightSplit_lo]; dsimp [S]; omega)
          (by rw [Block.castLE_hi, Block.rightSplit_hi])
      rwa [hcast_eq] at hle_rs
  have hq_S : (tailBlock idx).lo ≤ B_u.hi := by simp only [tailBlock_lo]; exact hidx_mem.2
  have hj_S : B_u.hi < (tailBlock idx).hi := by
    simp only [tailBlock_hi]; have := B_u.hi_lt; have := k.isLt; omega
  have hleft_S : (tailBlock idx).leftSplit B_u.hi hq_S hj_S = S := Block.ext rfl rfl
  have hS_le_idx : χ S ≤ χ (tailBlock idx) := by
    have hl := (hinv B_u.hi hq_S hj_S).1
    rwa [hleft_S] at hl
  linarith

/-- Section IV-C, `\label{theorem:oscar_ell_q_global_nec}`: under `IsGlobalMinWeightRegime ψ₀ lam`,
every global minimizer of Problem `(P_p)` lies in the candidate set `globalCandidateSet`. -/
theorem globalMinSet_subset_globalCandidateSet {p : ℕ} (hp : 0 < p) {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam : Fin p → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hreg : IsGlobalMinWeightRegime ψ₀ lam)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ nonnegAntitoneCone p) :
    globalMinSet ψ₀ lam y ⊆ globalCandidateSet hp ψ₀ lam y := by
  intro x hx
  have hx_loc : x ∈ localMinSet ψ₀ lam y := globalMinSet_subset_localMinSet ψ₀ lam y hx
  obtain ⟨hx_cone, hx_min⟩ := mem_globalMinSet_iff.mp hx
  have hxK := mem_nonnegAntitoneCone_iff.mp hx_cone
  let lastFin : Fin p := ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
  let B_last : Block p := maximalBlockOf (fun i ↦ x i) lastFin
  have hB_last_max : IsMaximalBlock (fun i ↦ x i) B_last :=
    isMaximalBlock_maximalBlockOf (fun i ↦ x i) lastFin
  have hB_last_hi : B_last.hi = p - 1 := by
    have hmem := (Block.mem_finset_iff B_last lastFin).mp
      (mem_maximalBlockOf (fun i ↦ x i) lastFin)
    have hlt := B_last.hi_lt
    dsimp [lastFin] at hmem; omega
  let idx : Fin p := B_last.loFin
  have hB_eq_tail : B_last = tailBlock idx := Block.ext rfl hB_last_hi
  have hmax_tail : IsMaximalBlock (fun i ↦ x i) (tailBlock idx) := hB_eq_tail ▸ hB_last_max
  let x_pre := prefixEuclid x idx.val idx.isLt.le
  have hx_pre_loc : x_pre ∈ localMinSet ψ₀ (prefixVec lam idx.val idx.isLt.le)
      (prefixEuclid y idx.val idx.isLt.le) :=
    prefixEuclid_mem_localMinSet_of_isMaximalBlock_tailBlock hx_loc hmax_tail
  have hx_eq : x = extendWithConst idx.isLt.le (fun j ↦ x_pre j) (x idx) :=
    eq_extendWithConst_of_const_tailBlock x idx fun i hi ↦ by
      simpa only [tailBlock_lo] using hmax_tail.1 i hi
  rw [mem_globalCandidateSet_iff]
  rcases (hxK.2 idx).eq_or_lt with hx0 | hx_pos
  · right
    exact ⟨idx, x_pre, hx_pre_loc, by rw [hx_eq, ← hx0, ← zeroPadCandidate_def]⟩
  · left
    obtain ⟨_, hx_blocks⟩ := (mem_localMinSet_iff hψ hlam_anti hlam_nn hy).mp hx_loc
    have hloc_tail := hx_blocks (tailBlock idx) hmax_tail
    have hx_pos' : 0 < x (tailBlock idx).loFin := by simpa using hx_pos
    have hx_eq_χ : x idx = nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock idx) := by
      have h := (((isLocalMinMaximalBlock_def _ _ _ _ _).mp hloc_tail).2 hx_pos').1
      simpa using h
    have hpad_cone : zeroPadCandidate idx.isLt.le x_pre ∈ nonnegAntitoneCone p :=
      zeroPadCandidate_mem_cone idx.isLt.le (prefixEuclid_mem_cone hx_cone idx.isLt.le)
    have hobj_le0 : blockNonconvObj ψ₀ lam (fun i ↦ y i) (tailBlock idx)
        (nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock idx)) ≤
        blockNonconvObj ψ₀ lam (fun i ↦ y i) (tailBlock idx) 0 := by
      have hmin_pad : nonconvProxObj ψ₀ lam y x ≤
          nonconvProxObj ψ₀ lam y (zeroPadCandidate idx.isLt.le x_pre) := hx_min hpad_cone
      rw [hx_eq, hx_eq_χ, zeroPadCandidate_def, nonconvProxObj_extendWithConst,
        nonconvProxObj_extendWithConst] at hmin_pad
      linarith
    have hmin_tail : IsMinOn (blockNonconvObj ψ₀ lam (fun i ↦ y i) (tailBlock idx)) (Set.Ici 0)
        (x (tailBlock idx).loFin) := by
      rw [tailBlock_loFin, hx_eq_χ]
      exact isMinOn_blockNonconvObj_nonconvChi_of_le_zero hψ hlam_nn (hx_eq_χ ▸ hx_pos) hobj_le0
    have hinv_tail : HasPAVSplitInv (nonconvChi ψ₀ lam (fun i ↦ y i)) (tailBlock idx) :=
      hasPAVSplitInv_of_isLocalMinMaximalBlock_of_isMinOn hψ hlam_anti hlam_nn hreg
        hloc_tail hx_pos' hmin_tail
    have hprev_gt : ∀ hpos : 0 < idx.val,
        nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock idx) <
          x_pre ⟨idx.val - 1, Nat.sub_lt hpos Nat.one_pos⟩ := fun hpos ↦ by
      have hgt := isMaximalBlock_antitone_prev_gt hxK.1 hmax_tail (by simp [hpos])
      rw [← hx_eq_χ, prefixEuclid_apply]
      simpa only [tailBlock_lo] using hgt
    have hfeas_idx : IsFeasibleLastBlockStart ψ₀ lam y idx :=
      isFeasibleLastBlockStart_iff.mpr ⟨x_pre, hx_pre_loc, hprev_gt⟩
    let iStar := optimalLastBlockStart hp ψ₀ lam y
    have hle_iStar : idx ≤ iStar := le_optimalLastBlockStart hp hfeas_idx
    have hnot_lt : ¬ idx < iStar :=
      not_lt_of_hasPAVSplitInv_tailBlock_of_isFeasibleLastBlockStart hψ hlam_anti hlam_nn hy
        hinv_tail (isFeasibleLastBlockStart_optimalLastBlockStart hp ψ₀ lam y)
    have hidx_eq : idx = optimalLastBlockStart hp ψ₀ lam y :=
      le_antisymm hle_iStar (not_lt.mp hnot_lt)
    rw [← hidx_eq]
    exact ⟨x_pre, hx_pre_loc, hprev_gt, by rw [hx_eq, hx_eq_χ]⟩

/-- Specialization of `globalMinSet_subset_globalCandidateSet` to the sorted $\ell_q$ penalty
($0 < q < 1$) with OSCAR weights `oscarWeights α β` (`α ≥ 0`, `β ≥ 0`). -/
theorem globalMinSet_subset_globalCandidateSet_lqKernel_oscarWeights {p : ℕ} (hp : 0 < p)
    {q α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ nonnegAntitoneCone p) :
    globalMinSet (lqKernel q) (oscarWeights α β) y ⊆
      globalCandidateSet hp (lqKernel q) (oscarWeights α β) y :=
  globalMinSet_subset_globalCandidateSet hp (isNonconvexScalarPenalty_lqKernel hq0 hq1)
    (oscarWeights_antitone hβ) (oscarWeights_nonneg hα hβ)
    (isGlobalMinWeightRegime_lqKernel_oscarWeights hq0 hq1 hα hβ) hy

end GlobalNecessaryConditions

/-! ### 3. PAV Recovery of the Optimal Last Block -/

section CorrectLastBlock

/-- For `0 < p`, the last block of `pavBlocks (nonconvChi ψ₀ lam y)` coincides with
`tailBlock (optimalLastBlockStart hp ψ₀ lam y)` (without requiring `IsGlobalMinWeightRegime`). -/
theorem pavBlocks_getLast_lo_eq_optimalLastBlockStart {p : ℕ} (hp : 0 < p) {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam : Fin p → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ nonnegAntitoneCone p) :
    (pavBlocks (nonconvChi ψ₀ lam (fun i ↦ y i))).getLast
      (pavBlocks_ne_nil (nonconvChi ψ₀ lam (fun i ↦ y i)) hp) =
      tailBlock (optimalLastBlockStart hp ψ₀ lam y) := by
  set χ := nonconvChi ψ₀ lam (fun i ↦ y i)
  have hpool : IsPoolBracketRule χ := isPoolBracketRule_nonconvChi hψ hlam_anti hlam_nn _
  have hnn : ∀ B : Block p, 0 ≤ χ B := nonconvChi_nonneg hψ lam _
  set B_pav := (pavBlocks χ).getLast (pavBlocks_ne_nil χ hp)
  have hmem_pav : B_pav ∈ pavBlocks χ := List.getLast_mem (pavBlocks_ne_nil χ hp)
  have hhi_pav : B_pav.hi = p - 1 := pavBlocks_getLast_hi χ hp
  let jStar : Fin p := B_pav.loFin
  have hB_eq : B_pav = tailBlock jStar := Block.ext rfl hhi_pav
  have hmax_pav : IsMaximalBlock (pavAlgo χ) (tailBlock jStar) :=
    hB_eq ▸ (pavBlocks_eq_maximalBlocks χ hnn B_pav).mp hmem_pav
  have hinv_pav : HasPAVSplitInv χ (tailBlock jStar) :=
    hB_eq ▸ pavBlocks_hasPAVSplitInv hpool B_pav hmem_pav
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (pavAlgo χ)
  have hv_loc : v ∈ localMinSet ψ₀ lam y :=
    pavAlgo_nonconvChi_mem_localMinSet hψ hlam_anti hlam_nn hy
  have hv_pre_loc := prefixEuclid_mem_localMinSet_of_isMaximalBlock_tailBlock hv_loc hmax_pav
  have hv_jStar : pavAlgo χ jStar = χ (tailBlock jStar) := by
    rw [← hB_eq]
    exact pavAlgo_eq_chi_of_nonneg χ hnn hmem_pav B_pav.loFin_mem_finset
  have hfeas_jStar : IsFeasibleLastBlockStart ψ₀ lam y jStar := by
    refine isFeasibleLastBlockStart_iff.mpr ⟨prefixEuclid v jStar.val jStar.isLt.le, hv_pre_loc,
      fun hpos ↦ ?_⟩
    have hgt := isMaximalBlock_antitone_prev_gt (pavAlgo_antitone χ) hmax_pav (by simp [hpos])
    simp only [tailBlock_lo] at hgt
    rw [prefixEuclid_apply]
    change χ (tailBlock jStar) < pavAlgo χ ⟨jStar.val - 1, _⟩
    rwa [← hv_jStar]
  let iStar := optimalLastBlockStart hp ψ₀ lam y
  have hle : jStar ≤ iStar := le_optimalLastBlockStart hp hfeas_jStar
  have hnot_lt : ¬ jStar < iStar :=
    not_lt_of_hasPAVSplitInv_tailBlock_of_isFeasibleLastBlockStart hψ hlam_anti hlam_nn hy
      hinv_pav (isFeasibleLastBlockStart_optimalLastBlockStart hp ψ₀ lam y)
  have hj_eq : jStar = iStar := le_antisymm hle (not_lt.mp hnot_lt)
  rw [hB_eq, hj_eq]

/-- Section IV-C, `\label{propo:PAV_correct_last_block}`: if `x` has the positive-tail candidate
form `extendWithConst iStar.isLt.le (fun i ↦ u i) (nonconvChi (tailBlock iStar))` with
`iStar = optimalLastBlockStart hp ψ₀ lam y` and feasible gap condition `hfeas`, then
`tailBlock iStar` is the maximal last block of both `x` and `pavAlgo`, and `pavAlgo` agrees with `x`
throughout `tailBlock iStar`. -/
theorem pavAlgo_correct_last_block {p : ℕ} (hp : 0 < p) {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam : Fin p → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∈ nonnegAntitoneCone p)
    {u : EuclideanSpace ℝ (Fin (optimalLastBlockStart hp ψ₀ lam y).val)}
    (hfeas : ∀ hpos : 0 < (optimalLastBlockStart hp ψ₀ lam y).val,
      nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock (optimalLastBlockStart hp ψ₀ lam y)) <
        u ⟨(optimalLastBlockStart hp ψ₀ lam y).val - 1, Nat.sub_lt hpos Nat.one_pos⟩)
    {x : EuclideanSpace ℝ (Fin p)}
    (hx : x = extendWithConst (optimalLastBlockStart hp ψ₀ lam y).isLt.le (fun i ↦ u i)
      (nonconvChi ψ₀ lam (fun i ↦ y i) (tailBlock (optimalLastBlockStart hp ψ₀ lam y)))) :
    let iStar := optimalLastBlockStart hp ψ₀ lam y
    let χ := nonconvChi ψ₀ lam (fun i ↦ y i)
    IsMaximalBlock (fun i ↦ x i) (tailBlock iStar) ∧
      IsMaximalBlock (pavAlgo χ) (tailBlock iStar) ∧
      ∀ i ∈ (tailBlock iStar).finset, pavAlgo χ i = x i := by
  dsimp only
  set iStar := optimalLastBlockStart hp ψ₀ lam y
  set χ := nonconvChi ψ₀ lam (fun i ↦ y i)
  have hnn : ∀ B : Block p, 0 ≤ χ B := nonconvChi_nonneg hψ lam _
  have hlast_eq := pavBlocks_getLast_lo_eq_optimalLastBlockStart hp hψ hlam_anti hlam_nn hy
  have hmem_tail : tailBlock iStar ∈ pavBlocks χ :=
    hlast_eq ▸ List.getLast_mem (pavBlocks_ne_nil χ hp)
  have hmax_pav : IsMaximalBlock (pavAlgo χ) (tailBlock iStar) :=
    (pavBlocks_eq_maximalBlocks χ hnn (tailBlock iStar)).mp hmem_tail
  have hx_lo : x ⟨(tailBlock iStar).lo, lt_of_le_of_lt (tailBlock iStar).lo_le_hi
      (tailBlock iStar).hi_lt⟩ = χ (tailBlock iStar) := by
    rw [hx, extendWithConst_apply_of_ge iStar.isLt.le _ _ (by simp)]
  have hmax_x : IsMaximalBlock (fun i ↦ x i) (tailBlock iStar) := by
    refine ⟨fun i hi ↦ ?_, fun hpos ↦ ?_, fun hlt ↦ ?_⟩
    · dsimp only
      rw [hx_lo, hx,
        extendWithConst_apply_of_ge iStar.isLt.le _ _ ((mem_tailBlock_finset_iff iStar i).mp hi)]
    · have hpos' : 0 < iStar.val := by simpa using hpos
      have hlt_sub : (tailBlock iStar).lo - 1 < iStar.val := by simp; omega
      dsimp only
      rw [hx_lo, hx, extendWithConst_apply_of_lt iStar.isLt.le _ _ hlt_sub]
      have hidx : (⟨(tailBlock iStar).lo - 1, hlt_sub⟩ : Fin iStar.val) =
          ⟨iStar.val - 1, Nat.sub_lt hpos' Nat.one_pos⟩ := Fin.ext (by simp)
      rw [hidx]
      exact (hfeas hpos').ne'
    · rw [tailBlock_hi] at hlt; omega
  refine ⟨hmax_x, hmax_pav, fun i hi ↦ ?_⟩
  rw [pavAlgo_eq_chi_of_nonneg χ hnn hmem_tail hi, hx,
    extendWithConst_apply_of_ge iStar.isLt.le _ _ ((mem_tailBlock_finset_iff iStar i).mp hi)]

/-- Corollary of `globalMinSet_subset_globalCandidateSet` and `pavAlgo_correct_last_block`: under
`IsGlobalMinWeightRegime ψ₀ lam`, any global minimizer `x ∈ globalMinSet ψ₀ lam y` with positive
last coordinate has maximal last block `tailBlock (optimalLastBlockStart hp ψ₀ lam y)` matching that
of `pavAlgo`, with identical values on `tailBlock (optimalLastBlockStart hp ψ₀ lam y)`. -/
theorem pavAlgo_correct_last_block_of_mem_globalMinSet {p : ℕ} (hp : 0 < p) {ψ₀ : ℝ → ℝ}
    (hψ : IsNonconvexScalarPenalty ψ₀) {lam : Fin p → ℝ} (hlam_anti : Antitone lam)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hreg : IsGlobalMinWeightRegime ψ₀ lam)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ nonnegAntitoneCone p)
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ globalMinSet ψ₀ lam y)
    (hlast_pos : 0 < x ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩) :
    let iStar := optimalLastBlockStart hp ψ₀ lam y
    let χ := nonconvChi ψ₀ lam (fun i ↦ y i)
    IsMaximalBlock (fun i ↦ x i) (tailBlock iStar) ∧
      IsMaximalBlock (pavAlgo χ) (tailBlock iStar) ∧
      ∀ i ∈ (tailBlock iStar).finset, pavAlgo χ i = x i := by
  have hcand := globalMinSet_subset_globalCandidateSet hp hψ hlam_anti hlam_nn hreg hy hx
  rcases mem_globalCandidateSet_iff.mp hcand with ⟨u, _, hfeas, hx_eq⟩ | ⟨idx, u, _, hx_pad⟩
  · exact pavAlgo_correct_last_block hp hψ hlam_anti hlam_nn hy hfeas hx_eq
  · exfalso
    rw [hx_pad, zeroPadCandidate_apply_of_ge idx.isLt.le u
      (Nat.le_sub_one_of_lt idx.isLt)] at hlast_pos
    exact lt_irrefl 0 hlast_pos

end CorrectLastBlock

end Papers.arxiv_2506_15315
