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

public import Papers.arxiv_2512_13853.SitePercolation
import Mathlib.Data.Matrix.Mul

/-!
# Bond Percolation: Markov Chain Formulation and Two-Sided Bounds

This module formalizes Section 3.2 through Proposition 3.5 and Remark 3.8 of Finley Devlin and
Jaron Sanders, *Dropout Neural
Network Training Viewed from a Percolation Perspective* (`arXiv:2512.13853v3`). Monotonicity
couplings, the site–bond comparison, and asymptotic scaling regimes (Propositions 3.6–3.7 and
Lemmas 3.9–3.11) continue in `Papers.arxiv_2512_13853.BondPercolationBounds`.

## Main declarations

- `Papers.arxiv_2512_13853.bondTransitionProb`: single-step Markov transition probability
  $\mathbb{P}(N_{\ell + 1} = n_{\ell + 1} \mid N_\ell = n_\ell) =
  \mathbb{P}(\mathrm{Bin}(W, 1 - p^{n_\ell}) = n_{\ell + 1})$ for the number of reachable
  vertices per layer.
- `Papers.arxiv_2512_13853.thetaBond_eq_sum_prod`: Lemma 3.4,
  proving the exact path-sum Markov chain characterization
  $\theta^{\mathrm{bond}}(p, W, L) = \sum_{n_1, \dots, n_{L+1} = 1}^W \prod_{\ell = 0}^L
  \mathbb{P}(N_{\ell + 1} = n_{\ell + 1} \mid N_\ell = n_\ell)$ with $N_0 = W$.
- `Papers.arxiv_2512_13853.bondTransitionMatrix`,
  `Papers.arxiv_2512_13853.thetaBond_eq_one_sub_matrix_pow`: Remark 3.8, proving the Markov
  chain transition matrix formulation $\theta^{\mathrm{bond}}(p, W, L) = 1 - [P^{L + 1}]_{W, 0}$.
- `Papers.arxiv_2512_13853.one_sub_pow_le_thetaBond`: uniform single-step lower bound
  $(1 - p^W)^{L + 1} \le \theta^{\mathrm{bond}}(p, W, L)$.
- `thetaBond_le_one_sub_pow_sq`: Proposition 3.5 (upper bound), proving
  $\theta^{\mathrm{bond}}(p, W, L) \le (1 - p^{W^2})^{L + 1}$.
- `Papers.arxiv_2512_13853.rpow_bondChernoffExponent_eq`,
  `Papers.arxiv_2512_13853.one_sub_max_zero_chernoff_pow_le_thetaBond`,
  `one_sub_chernoff_pow_le_thetaBond`: Proposition 3.5 (lower bound), proving
  $(1 - p^{W^2 / 4 + W \log 2 / \log p})^{L + 1} \le \theta^{\mathrm{bond}}(p, W, L)$
  whenever $1 - p^{W^2 / 4 + W \log 2 / \log p} \ge 0$ (and with $\max(0, \cdot)$ unconditionally
  for $p \in (0, 1)$).

## Source correspondence

- `percolation_theory.tex` (lines 65–178):
  `\label{sec:3:bond}`, Remark 3.8.
- `remaining_proofs.tex` (lines 118–213):
  proofs of `\label{lemma:3:bond:complete}` (lines 118–141) and `\label{prop:3:bond:1}`
  (lines 143–213).

## Formalization notes

- **`percolation_theory.tex:110-125` (`\label{prop:3:bond:1}`, Proposition 3.5 lower bound)**:
  The lower bound $(1 - p^{W^2 / 4 + W \log 2 / \log p})^{L + 1} \le$
  $\theta^{\mathrm{bond}}(p, W, L)$ requires the nonnegativity sign condition
  $1 - p^{W^2 / 4 + W \log 2 / \log p} \ge 0$ (equivalently $2^W p^{W^2 / 4} \le 1$, i.e.,
  $p \le 2^{-4 / W}$ for $W > 0$): when $2^W p^{W^2 / 4} > 2$ and $L + 1$ is even, the unclipped
  left-hand side exceeds $1 \ge \theta^{\mathrm{bond}}(p, W, L)$ (see `README.md`
  `## Formalization Notes` and `Errata.lean`). Clipping at $0$ gives the unconditional bound
  `one_sub_max_zero_chernoff_pow_le_thetaBond`, and adding the sign hypothesis yields
  `one_sub_chernoff_pow_le_thetaBond`.
-/

public section

namespace Papers.arxiv_2512_13853

open scoped BigOperators
open Filter

/-! ### Section 3.2: Markov Chain Characterization (Lemma 3.4 & Remark 3.8) -/

/-- Exact binomial transition probability
$\mathbb{P}(N_{\ell + 1} = k' \mid N_\ell = k) = \mathbb{P}(\mathrm{Bin}(W, 1 - p^k) = k')
= \binom{W}{k'} (1 - p^k)^{k'} (p^k)^{W - k'}$ for the number of reachable vertices across one
layer in bond percolation. -/
def bondTransitionProb (p : ℝ) (W k k' : ℕ) : ℝ :=
  (Nat.choose W k' : ℝ) * (1 - p ^ k) ^ k' * (p ^ k) ^ (W - k')

lemma bondTransitionProb_def (p : ℝ) (W k k' : ℕ) :
    bondTransitionProb p W k k' =
      (Nat.choose W k' : ℝ) * (1 - p ^ k) ^ k' * (p ^ k) ^ (W - k') := by
  rfl

lemma bondTransitionProb_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W k k' : ℕ) :
    0 ≤ bondTransitionProb p W k k' := by
  unfold bondTransitionProb
  have hpPowLe : p ^ k ≤ 1 := pow_le_one₀ hp₀ hp₁
  have hpPowNonneg : 0 ≤ p ^ k := pow_nonneg hp₀ k
  have hOneSubNonneg : 0 ≤ 1 - p ^ k := sub_nonneg.mpr hpPowLe
  positivity

@[simp]
lemma bondTransitionProb_zero_left (p : ℝ) (W k' : ℕ) :
    bondTransitionProb p W 0 k' = if k' = 0 then 1 else 0 := by
  unfold bondTransitionProb
  rw [pow_zero, sub_self]
  rcases eq_or_ne k' 0 with rfl | hk'
  · simp
  · rw [zero_pow hk', mul_zero, zero_mul, ite_eq_right_iff.mpr (fun h ↦ (hk' h).elim)]

@[simp]
lemma bondTransitionProb_eq_zero_of_gt (p : ℝ) {W k k' : ℕ} (hk' : W < k') :
    bondTransitionProb p W k k' = 0 := by
  unfold bondTransitionProb
  simp [Nat.choose_eq_zero_of_lt hk']

@[simp]
lemma sum_bondTransitionProb_range (p : ℝ) (W k : ℕ) :
    ∑ k' ∈ Finset.range (W + 1), bondTransitionProb p W k k' = 1 := by
  unfold bondTransitionProb
  have hBin := (add_pow (1 - p ^ k) (p ^ k) W).symm
  rw [sub_add_cancel, one_pow] at hBin
  calc
    ∑ k' ∈ Finset.range (W + 1), (W.choose k' : ℝ) * (1 - p ^ k) ^ k' * (p ^ k) ^ (W - k')
      = ∑ k' ∈ Finset.range (W + 1),
          (1 - p ^ k) ^ k' * (p ^ k) ^ (W - k') * (W.choose k' : ℝ) := by
          refine Finset.sum_congr rfl fun k' _ ↦ by ring
    _ = 1 := hBin

/-- Sum of single-layer bond probabilities over all edge configurations that make the cardinality
of `bondStepReachable S layer` equal to `k'`, when `S.card = k`. -/
lemma sum_bondLayerProbWeight_card_eq (p : ℝ) (W : ℕ) (S : Finset (Fin W)) :
    ∀ k' : ℕ,
      (∑ layer : Fin W → Fin W → Bool,
        if (bondStepReachable S layer).card = k' then bondLayerProbWeight p W layer else 0) =
      bondTransitionProb p W S.card k' := by
  classical
  intro k'
  let colWeight : (Fin W → Bool) → ℝ := fun col ↦ ∏ i : Fin W, if col i then (1 - p) else p
  have hLayerWeight : ∀ layer : Fin W → Fin W → Bool,
      bondLayerProbWeight p W layer = ∏ j : Fin W, colWeight (fun i ↦ layer i j) := by
    intro layer
    rw [bondLayerProbWeight_def, Finset.prod_comm]
  have hSumColAll : ∑ col : Fin W → Bool, colWeight col = 1 := by
    have hEq : (fun col : Fin W → Bool ↦ colWeight col) = siteLayerProbWeight p W := by
      ext col
      rw [siteLayerProbWeight_def]
    rw [hEq]
    exact sum_siteLayerProbWeight p W
  have hSumColFail :
      (∑ col : Fin W → Bool, if (∀ i ∈ S, col i = false) then colWeight col else 0) =
        p ^ S.card := by
    have hRewrite :
        (∑ col : Fin W → Bool, if (∀ i ∈ S, col i = false) then colWeight col else 0) =
        ∑ col : Fin W → Bool,
          ∏ i : Fin W,
            if (i ∈ S → col i = false) then (if col i then (1 - p) else p) else 0 := by
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      split_ifs with h
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ S
        · have hFalse := h i hi
          simp [hi, hFalse]
        · simp [hi]
      · push Not at h
        rcases h with ⟨i₀, hi₀, hNe⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hNe])
    rw [hRewrite, ← Fintype.prod_sum (fun (i : Fin W) (b : Bool) ↦
      if (i ∈ S → b = false) then (if b then (1 - p) else p) else 0)]
    have hProd :
        (∏ i : Fin W, ∑ b : Bool,
          if (i ∈ S → b = false) then (if b then (1 - p) else p) else 0) =
        ∏ i : Fin W, if i ∈ S then p else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi]
    rw [hProd, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hSumColSucc :
      (∑ col : Fin W → Bool, if (∃ i ∈ S, col i = true) then colWeight col else 0) =
        1 - p ^ S.card := by
    have hAdd :
        (∑ col : Fin W → Bool, if (∃ i ∈ S, col i = true) then colWeight col else 0) +
        (∑ col : Fin W → Bool, if (∀ i ∈ S, col i = false) then colWeight col else 0) =
        ∑ col : Fin W → Bool, colWeight col := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      by_cases hEx : ∃ i ∈ S, col i = true
      · have hNotAll : ¬ ∀ i ∈ S, col i = false := by
          rcases hEx with ⟨i, hi, hTrue⟩
          intro hAll
          have := hAll i hi
          rw [hTrue] at this
          contradiction
        simp [hEx, hNotAll]
      · have hAll : ∀ i ∈ S, col i = false := by
          intro i hi
          by_contra hNe
          exact hEx ⟨i, hi, Bool.eq_true_of_not_eq_false hNe⟩
        simp [hEx]
    rw [hSumColFail, hSumColAll] at hAdd
    linarith
  have hLHS :
      (∑ layer : Fin W → Fin W → Bool,
        if (bondStepReachable S layer).card = k' then bondLayerProbWeight p W layer else 0) =
      ∑ cols : Fin W → (Fin W → Bool),
        if (Finset.univ.filter (fun j : Fin W ↦ ∃ i ∈ S, cols j i = true)).card = k'
        then ∏ j : Fin W, colWeight (cols j) else 0 := by
    refine Fintype.sum_equiv (Equiv.piComm fun _ _ ↦ Bool) _ _ fun layer ↦ ?_
    rw [hLayerWeight]
    have hSetEq :
        bondStepReachable S layer =
          Finset.univ.filter (fun j : Fin W ↦
            ∃ i ∈ S, (Equiv.piComm (fun _ _ ↦ Bool) layer) j i = true) := by
      ext j
      rw [mem_bondStepReachable]
      simp
    rw [hSetEq]
    rfl
  rw [hLHS]
  have hPartition :
      (∑ cols : Fin W → (Fin W → Bool),
        if (Finset.univ.filter (fun j : Fin W ↦ ∃ i ∈ S, cols j i = true)).card = k'
        then ∏ j : Fin W, colWeight (cols j) else 0) =
      ∑ T ∈ (Finset.univ : Finset (Fin W)).powersetCard k',
        ∑ cols : Fin W → (Fin W → Bool),
          if (∀ j : Fin W, j ∈ T ↔ ∃ i ∈ S, cols j i = true)
          then ∏ j : Fin W, colWeight (cols j) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun cols _ ↦ ?_
    set A := Finset.univ.filter (fun j : Fin W ↦ ∃ i ∈ S, cols j i = true)
    have hIff : ∀ T : Finset (Fin W),
        (∀ j : Fin W, j ∈ T ↔ ∃ i ∈ S, cols j i = true) ↔ T = A := by
      intro T
      rw [Finset.ext_iff]
      simp [A]
    by_cases hCard : A.card = k'
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hCard).elim)]
      have hAMem : A ∈ (Finset.univ : Finset (Fin W)).powersetCard k' :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hCard⟩
      symm
      rw [Finset.sum_eq_single A]
      · simp [(hIff A).mpr rfl]
      · intro T _ hNe
        exact ite_eq_right_iff.mpr fun h ↦ (hNe ((hIff T).mp h)).elim
      · intro hNot
        exact False.elim (hNot hAMem)
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hCard h).elim)]
      symm
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hNe : T ≠ A := by
        intro hEq
        subst hEq
        exact hCard (Finset.mem_powersetCard.mp hT).2
      exact ite_eq_right_iff.mpr fun h ↦ (hNe ((hIff T).mp h)).elim
  rw [hPartition]
  have hTerm : ∀ T ∈ (Finset.univ : Finset (Fin W)).powersetCard k',
      (∑ cols : Fin W → (Fin W → Bool),
        if (∀ j : Fin W, j ∈ T ↔ ∃ i ∈ S, cols j i = true)
        then ∏ j : Fin W, colWeight (cols j) else 0) =
      (1 - p ^ S.card) ^ k' * (p ^ S.card) ^ (W - k') := by
    intro T hT
    have hCardT : T.card = k' := (Finset.mem_powersetCard.mp hT).2
    have hFactorCols :
        (∑ cols : Fin W → (Fin W → Bool),
          if (∀ j : Fin W, j ∈ T ↔ ∃ i ∈ S, cols j i = true)
          then ∏ j : Fin W, colWeight (cols j) else 0) =
        ∑ cols : Fin W → (Fin W → Bool),
          ∏ j : Fin W,
            if (j ∈ T ↔ ∃ i ∈ S, cols j i = true) then colWeight (cols j) else 0 := by
      refine Finset.sum_congr rfl fun cols _ ↦ ?_
      split_ifs with h
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact (ite_eq_left_iff.mpr fun hFalse ↦ (hFalse (h j)).elim).symm
      · push Not at h
        rcases h with ⟨j₀, hj₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        exact ite_eq_right_iff.mpr fun hTrue ↦ by
          rcases hj₀ with ⟨hIn, hAll⟩ | ⟨hNot, i, hi, hCol⟩
          · obtain ⟨i, hi, hCol⟩ := hTrue.mp hIn
            exact False.elim (hAll i hi hCol)
          · exact False.elim (hNot (hTrue.mpr ⟨i, hi, hCol⟩))
    rw [hFactorCols, ← Fintype.prod_sum (fun (j : Fin W) (col : Fin W → Bool) ↦
      if (j ∈ T ↔ ∃ i ∈ S, col i = true) then colWeight col else 0)]
    have hProdEach :
        (∏ j : Fin W, ∑ col : Fin W → Bool,
          if (j ∈ T ↔ ∃ i ∈ S, col i = true) then colWeight col else 0) =
        ∏ j : Fin W, if j ∈ T then (1 - p ^ S.card) else (p ^ S.card) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ T
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
        convert hSumColSucc using 2 with col
        simp [hj]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
        convert hSumColFail using 2 with col
        have hNeg : (j ∈ T ↔ ∃ i ∈ S, col i = true) ↔ ∀ i ∈ S, col i = false := by
          simp only [hj, false_iff, not_exists, not_and]
          exact ⟨fun h i hi ↦ Bool.eq_false_iff.mpr (h i hi),
            fun h i hi hTrue ↦ by rw [h i hi] at hTrue; contradiction⟩
        exact if_ctx_congr hNeg (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hProdEach]
    have hProdSplit :
        (∏ j : Fin W, if j ∈ T then (1 - p ^ S.card) else (p ^ S.card)) =
        (∏ _j ∈ T, (1 - p ^ S.card)) * (∏ _j ∈ Finset.univ \ T, (p ^ S.card)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ j ∈ T)
        (fun j ↦ if j ∈ T then 1 - p ^ S.card else p ^ S.card)]
      congr 1
      · refine Finset.prod_congr (by ext j; simp) fun j hj ↦ ?_
        simp [hj]
      · refine Finset.prod_congr (by ext j; simp) fun j hj ↦ ?_
        have hj' : j ∉ T := (Finset.mem_sdiff.mp hj).2
        simp [hj']
    rw [hProdSplit, Finset.prod_const, Finset.prod_const]
    have hComplCard : (Finset.univ \ T).card = W - k' := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hCardT]
    rw [hCardT, hComplCard]
  rw [Finset.sum_congr rfl hTerm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rfl

private def natCons {m : ℕ} (a : ℕ) (v : Fin m → ℕ) : Fin (m + 1) → ℕ :=
  Fin.cases (motive := fun _ ↦ ℕ) a v

@[simp]
private lemma natCons_zero {m : ℕ} (a : ℕ) (v : Fin m → ℕ) : natCons a v 0 = a := by
  simp [natCons]

@[simp]
private lemma natCons_succ {m : ℕ} (a : ℕ) (v : Fin m → ℕ) (j : Fin m) :
    natCons a v j.succ = v j := by
  simp [natCons]

private def natSnoc {m : ℕ} (v : Fin m → ℕ) (a : ℕ) : Fin (m + 1) → ℕ :=
  Fin.lastCases (motive := fun _ ↦ ℕ) a v

@[simp]
private lemma natSnoc_castSucc {m : ℕ} (v : Fin m → ℕ) (a : ℕ) (j : Fin m) :
    natSnoc v a j.castSucc = v j := by
  simp [natSnoc]

@[simp]
private lemma natSnoc_last {m : ℕ} (v : Fin m → ℕ) (a : ℕ) :
    natSnoc v a (Fin.last m) = a := by
  simp [natSnoc]

private def bondConfigSnocEquiv (W m : ℕ) :
    (BondConfig W m × (Fin W → Fin W → Bool)) ≃ BondConfig W (m + 1) where
  toFun p := Fin.snoc p.1 p.2
  invFun cfg := ⟨Fin.init cfg, cfg (Fin.last (m + 1))⟩
  left_inv p := by ext ℓ i j <;> simp
  right_inv cfg := Fin.snoc_init_self cfg

@[simp]
private lemma bondConfigSnocEquiv_apply {W m : ℕ}
    (p : BondConfig W m × (Fin W → Fin W → Bool)) :
    bondConfigSnocEquiv W m p = Fin.snoc p.1 p.2 := rfl

private lemma bondReachableAt_snoc {W m : ℕ} (initCfg : BondConfig W m)
    (lastLayer : Fin W → Fin W → Bool) :
    ∀ ℓ : Fin (m + 2),
      bondReachableAt (Fin.snoc initCfg lastLayer) ℓ.castSucc = bondReachableAt initCfg ℓ := by
  refine Fin.induction (by simp) fun k hk ↦ ?_
  have hCast : k.succ.castSucc = k.castSucc.succ := rfl
  rw [hCast, bondReachableAt_succ, hk, bondReachableAt_succ]
  have hLayer : (Fin.snoc initCfg lastLayer : BondConfig W (m + 1)) k.castSucc = initCfg k := by
    simp
  rw [hLayer]

private lemma bondReachableAt_snoc_last {W m : ℕ} (initCfg : BondConfig W m)
    (lastLayer : Fin W → Fin W → Bool) :
    bondReachableAt (Fin.snoc initCfg lastLayer) (Fin.last (m + 2)) =
      bondStepReachable (bondReachableAt initCfg (Fin.last (m + 1))) lastLayer := by
  have hLast : (Fin.last (m + 2) : Fin (m + 3)) = (Fin.last (m + 1)).succ := rfl
  rw [hLast, bondReachableAt_succ, bondReachableAt_snoc initCfg lastLayer (Fin.last (m + 1)),
    Fin.snoc_last]

private lemma bondConnectedOutputs_snoc {W m : ℕ} (initCfg : BondConfig W m)
    (lastLayer : Fin W → Fin W → Bool) :
    bondConnectedOutputs (Fin.snoc initCfg lastLayer) =
      bondStepReachable (bondConnectedOutputs initCfg) lastLayer := by
  rw [bondConnectedOutputs_def, bondConnectedOutputs_def]
  exact bondReachableAt_snoc_last initCfg lastLayer

private lemma bondProbWeight_snoc (p : ℝ) {W m : ℕ} (initCfg : BondConfig W m)
    (lastLayer : Fin W → Fin W → Bool) :
    bondProbWeight p W (m + 1) (Fin.snoc initCfg lastLayer) =
      bondProbWeight p W m initCfg * bondLayerProbWeight p W lastLayer := by
  rw [bondProbWeight_def, bondProbWeight_def, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hLayer : (Fin.snoc initCfg lastLayer : BondConfig W (m + 1)) k.castSucc = initCfg k := by
      simp
    rw [hLayer]
  · rw [Fin.snoc_last]

/-- Prefix layer-reachability cardinality law by induction on the network depth `m`: the
probability that $|C_\ell| = n_\ell$ for all $1 \le \ell \le m + 1$ in a $(W, m)$-layered bond
percolation network equals $\prod_{\ell = 0}^{m} \mathrm{bondTransitionProb}(p, W, n_\ell,
n_{\ell + 1})$ with $n_0 = W$. -/
private lemma sum_bondConfig_reachCard_eq (p : ℝ) (W : ℕ) :
    ∀ (m : ℕ) (n : Fin (m + 2) → ℕ),
      n 0 = W →
      (∑ cfg : BondConfig W m,
        if (∀ ℓ : Fin (m + 1), (bondReachableAt cfg ℓ.succ).card = n ℓ.succ)
        then bondProbWeight p W m cfg else 0) =
      ∏ ℓ : Fin (m + 1), bondTransitionProb p W (n ℓ.castSucc) (n ℓ.succ) := by
  classical
  intro m
  induction m with
  | zero =>
    intro n hn0
    rw [← Fintype.sum_equiv (bondConfigZeroEquiv W) _ _ (fun _ ↦ rfl)]
    have hCast0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have hSucc0 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    rw [Fin.prod_univ_one, hCast0, hSucc0, hn0]
    have hSingle := sum_bondLayerProbWeight_card_eq p W Finset.univ (n 1)
    rw [Finset.card_univ, Fintype.card_fin] at hSingle
    rw [← hSingle]
    refine Finset.sum_congr rfl fun layer _ ↦ ?_
    refine if_ctx_congr ?_ (fun _ ↦ ?_) (fun _ ↦ rfl)
    · have hReach1 :
          bondReachableAt (bondConfigZeroEquiv W layer) 1 =
            bondStepReachable Finset.univ layer := by
        rw [← hSucc0, bondReachableAt_succ, hCast0, bondReachableAt_zero,
          bondConfigZeroEquiv_apply]
      constructor
      · intro h
        have h0 := h 0
        rw [hSucc0, hReach1] at h0
        exact h0
      · intro h ℓ
        rw [Fin.eq_zero ℓ, hSucc0, hReach1]
        exact h
    · rw [bondProbWeight_def, Fin.prod_univ_one, bondConfigZeroEquiv_apply]
  | succ m ih =>
    intro n hn0
    rw [← Fintype.sum_equiv (bondConfigSnocEquiv W m)
      (fun x ↦
        if (∀ ℓ : Fin (m + 2), (bondReachableAt (Fin.snoc x.1 x.2) ℓ.succ).card = n ℓ.succ)
        then bondProbWeight p W (m + 1) (Fin.snoc x.1 x.2) else 0)
      _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hInner :
        ∀ initCfg : BondConfig W m,
          (∑ lastLayer : Fin W → Fin W → Bool,
            if (∀ ℓ : Fin (m + 2),
                (bondReachableAt (Fin.snoc initCfg lastLayer) ℓ.succ).card = n ℓ.succ)
            then bondProbWeight p W (m + 1) (Fin.snoc initCfg lastLayer) else 0) =
          (if (∀ ℓ : Fin (m + 1),
              (bondReachableAt initCfg ℓ.succ).card = n ℓ.castSucc.succ)
          then bondProbWeight p W m initCfg else 0) *
            bondTransitionProb p W (n (Fin.last (m + 1)).castSucc) (n (Fin.last (m + 2))) := by
      intro initCfg
      have hLastIdx : (Fin.last m : Fin (m + 1)).castSucc.succ = (Fin.last (m + 1)).castSucc := by
        ext
        simp
      have hLastSucc : (Fin.last (m + 1) : Fin (m + 2)).succ = Fin.last (m + 2) := rfl
      by_cases hPref : ∀ ℓ : Fin (m + 1),
          (bondReachableAt initCfg ℓ.succ).card = n ℓ.castSucc.succ
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hPref).elim)]
        have hCardPrev : (bondReachableAt initCfg (Fin.last (m + 1))).card =
            n (Fin.last (m + 1)).castSucc := by
          rw [← hLastIdx]
          exact hPref (Fin.last m)
        have hSumLast :=
          sum_bondLayerProbWeight_card_eq p W (bondReachableAt initCfg (Fin.last (m + 1)))
            (n (Fin.last (m + 2)))
        rw [hCardPrev] at hSumLast
        rw [← hSumLast, Finset.mul_sum]
        refine Finset.sum_congr rfl fun lastLayer _ ↦ ?_
        have hAllIff :
            (∀ ℓ : Fin (m + 2),
              (bondReachableAt (Fin.snoc initCfg lastLayer) ℓ.succ).card = n ℓ.succ) ↔
            (bondStepReachable (bondReachableAt initCfg (Fin.last (m + 1))) lastLayer).card =
              n (Fin.last (m + 2)) := by
          constructor
          · intro hAll
            have hL := hAll (Fin.last (m + 1))
            simpa [bondReachableAt_snoc_last initCfg lastLayer, hLastSucc] using hL
          · intro hLast ℓ
            refine Fin.lastCases ?_ ?_ ℓ
            · simpa [bondReachableAt_snoc_last initCfg lastLayer, hLastSucc] using hLast
            · intro j
              have hSuccCast : j.castSucc.succ = j.succ.castSucc := rfl
              rw [hSuccCast, bondReachableAt_snoc initCfg lastLayer j.succ]
              exact hPref j
        rw [if_ctx_congr hAllIff (fun _ ↦ bondProbWeight_snoc p initCfg lastLayer) (fun _ ↦ rfl)]
        split_ifs <;> simp [mul_comm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hPref h).elim), zero_mul]
        refine Finset.sum_eq_zero fun lastLayer _ ↦ ?_
        refine ite_eq_right_iff.mpr fun hAll ↦ False.elim (hPref fun j ↦ ?_)
        have hSuccCast : j.castSucc.succ = j.succ.castSucc := rfl
        have hj := hAll j.castSucc
        rwa [hSuccCast, bondReachableAt_snoc initCfg lastLayer j.succ] at hj
    simp_rw [hInner, ← Finset.sum_mul]
    have ih' := ih (fun ℓ ↦ n ℓ.castSucc) hn0
    have hCong :
        (∑ initCfg : BondConfig W m,
          if ∀ (ℓ : Fin (m + 1)), (bondReachableAt initCfg ℓ.succ).card = n ℓ.castSucc.succ then
            bondProbWeight p W m initCfg
          else 0) =
        ∏ ℓ : Fin (m + 1), bondTransitionProb p W (n ℓ.castSucc.castSucc) (n ℓ.succ.castSucc) := by
      simpa using ih'
    rw [hCong, Fin.prod_univ_castSucc (n := m + 1)
      (f := fun ℓ : Fin (m + 2) ↦ bondTransitionProb p W (n ℓ.castSucc) (n ℓ.succ))]
    rfl

/-- For any $p \in \mathbb{R}$ and $W, L \in \mathbb{N}$, the bond percolation function equals
the path sum over positive layer-reachability counts $n_1, \dots, n_{L + 1} \in \{1, \dots, W\}$
(with $n_0 = W$): $\theta^{\mathrm{bond}}(p, W, L) = \sum_{n_1, \dots, n_{L + 1} = 1}^W
\prod_{\ell = 0}^L \mathbb{P}(\mathrm{Bin}(W, 1 - p^{n_\ell}) = n_{\ell + 1})$. -/
theorem thetaBond_eq_sum_prod (p : ℝ) (W L : ℕ) :
    thetaBond p W L =
      ∑ n : Fin (L + 1) → Fin W,
        let state : Fin (L + 2) → ℕ := Fin.cases (motive := fun _ ↦ ℕ) W (fun ℓ ↦ (n ℓ).val + 1)
        ∏ ℓ : Fin (L + 1), bondTransitionProb p W (state ℓ.castSucc) (state ℓ.succ) := by
  classical
  have hReachCardLe : ∀ (cfg : BondConfig W L) (ℓ : Fin (L + 2)),
      (bondReachableAt cfg ℓ).card ≤ W := by
    intro cfg ℓ
    simpa using (Finset.card_le_univ (bondReachableAt cfg ℓ))
  have hTotal :
      thetaBond p W L =
      ∑ n : Fin (L + 1) → Fin (W + 1),
        if 0 < (n (Fin.last L)).val then
          ∏ ℓ : Fin (L + 1),
            bondTransitionProb p W
              (natCons W (fun k ↦ (n k).val) ℓ.castSucc)
              (natCons W (fun k ↦ (n k).val) ℓ.succ)
        else 0 := by
    have hSwap :
        (∑ n : Fin (L + 1) → Fin (W + 1),
          if 0 < (n (Fin.last L)).val then
            ∏ ℓ : Fin (L + 1),
              bondTransitionProb p W
                (natCons W (fun k ↦ (n k).val) ℓ.castSucc)
                (natCons W (fun k ↦ (n k).val) ℓ.succ)
          else 0) =
        ∑ cfg : BondConfig W L,
          ∑ n : Fin (L + 1) → Fin (W + 1),
            if (∀ ℓ : Fin (L + 1), (bondReachableAt cfg ℓ.succ).card = (n ℓ).val) ∧
                0 < (n (Fin.last L)).val
            then bondProbWeight p W L cfg else 0 := by
      have hTerm : ∀ n : Fin (L + 1) → Fin (W + 1),
          (if 0 < (n (Fin.last L)).val then
            ∏ ℓ : Fin (L + 1),
              bondTransitionProb p W
                (natCons W (fun k ↦ (n k).val) ℓ.castSucc)
                (natCons W (fun k ↦ (n k).val) ℓ.succ)
          else 0) =
          ∑ cfg : BondConfig W L,
            if (∀ ℓ : Fin (L + 1), (bondReachableAt cfg ℓ.succ).card = (n ℓ).val) ∧
                0 < (n (Fin.last L)).val
            then bondProbWeight p W L cfg else 0 := by
        intro n
        by_cases hPos : 0 < (n (Fin.last L)).val
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hPos).elim)]
          let state : Fin (L + 2) → ℕ := natCons W (fun k ↦ (n k).val)
          have h0 : state 0 = W := rfl
          have hSucc : ∀ ℓ : Fin (L + 1), state ℓ.succ = (n ℓ).val := fun ℓ ↦ natCons_succ _ _ ℓ
          have hCard := sum_bondConfig_reachCard_eq p W L state h0
          rw [← hCard]
          refine Finset.sum_congr rfl fun cfg _ ↦ ?_
          have hIff :
              (∀ ℓ : Fin (L + 1), (bondReachableAt cfg ℓ.succ).card = state ℓ.succ) ↔
                (∀ ℓ : Fin (L + 1), (bondReachableAt cfg ℓ.succ).card = (n ℓ).val) ∧
                  0 < (n (Fin.last L)).val := by
            simp [hPos, hSucc]
          exact if_ctx_congr hIff (fun _ ↦ rfl) (fun _ ↦ rfl)
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hPos h).elim)]
          symm
          refine Finset.sum_eq_zero fun cfg _ ↦ ?_
          exact ite_eq_right_iff.mpr fun h ↦ (hPos h.2).elim
      rw [Finset.sum_congr rfl (fun n _ ↦ hTerm n), Finset.sum_comm]
    rw [hSwap, thetaBond_def]
    refine Finset.sum_congr rfl fun cfg _ ↦ ?_
    let n₀ : Fin (L + 1) → Fin (W + 1) := fun ℓ ↦
      ⟨(bondReachableAt cfg ℓ.succ).card, Nat.lt_succ_of_le (hReachCardLe cfg ℓ.succ)⟩
    have hUnique : ∀ n : Fin (L + 1) → Fin (W + 1),
        (∀ ℓ : Fin (L + 1), (bondReachableAt cfg ℓ.succ).card = (n ℓ).val) ↔ n = n₀ := by
      intro n
      constructor
      · intro h
        ext ℓ
        exact (h ℓ).symm
      · intro h ℓ
        subst h
        rfl
    have hLastEquiv : (bondConnectedOutputs cfg).Nonempty ↔ 0 < (n₀ (Fin.last L)).val := by
      rw [bondConnectedOutputs_def]
      change (bondReachableAt cfg (Fin.last L).succ).Nonempty ↔
        0 < (bondReachableAt cfg (Fin.last L).succ).card
      exact Finset.card_pos.symm
    by_cases hConn : (bondConnectedOutputs cfg).Nonempty
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hConn).elim)]
      have hPos₀ : 0 < (n₀ (Fin.last L)).val := hLastEquiv.mp hConn
      symm
      rw [Finset.sum_eq_single n₀]
      · exact ite_eq_left_iff.mpr fun h ↦ (h ⟨(hUnique n₀).mpr rfl, hPos₀⟩).elim
      · intro n _ hNe
        exact ite_eq_right_iff.mpr fun h ↦ (hNe ((hUnique n).mp h.1)).elim
      · intro hNot
        exact False.elim (hNot (Finset.mem_univ n₀))
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hConn h).elim)]
      have hNotPos₀ : ¬ 0 < (n₀ (Fin.last L)).val := hLastEquiv.not.mp hConn
      symm
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      refine ite_eq_right_iff.mpr fun h ↦ False.elim ?_
      have hEq := (hUnique n).mp h.1
      subst hEq
      exact hNotPos₀ h.2
  rw [hTotal]
  have hDropZeros :
      (∑ n : Fin (L + 1) → Fin (W + 1),
        if 0 < (n (Fin.last L)).val then
          ∏ ℓ : Fin (L + 1),
            bondTransitionProb p W
              (natCons W (fun k ↦ (n k).val) ℓ.castSucc)
              (natCons W (fun k ↦ (n k).val) ℓ.succ)
        else 0) =
      ∑ n : Fin (L + 1) → Fin (W + 1),
        if (∀ ℓ : Fin (L + 1), 0 < (n ℓ).val) then
          ∏ ℓ : Fin (L + 1),
            bondTransitionProb p W
              (natCons W (fun k ↦ (n k).val) ℓ.castSucc)
              (natCons W (fun k ↦ (n k).val) ℓ.succ)
        else 0 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hAll : ∀ ℓ : Fin (L + 1), 0 < (n ℓ).val
    · have hLast : 0 < (n (Fin.last L)).val := hAll (Fin.last L)
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hLast).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hAll).elim)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hAll h).elim)]
      by_cases hLast : 0 < (n (Fin.last L)).val
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hLast).elim)]
        let S : Finset (Fin (L + 1)) := Finset.univ.filter fun ℓ ↦ (n ℓ).val = 0
        have hS : S.Nonempty := by
          push Not at hAll
          rcases hAll with ⟨ℓ, hℓ⟩
          exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, Nat.eq_zero_of_le_zero hℓ⟩⟩
        let ℓ₀ := S.max' hS
        have hℓ₀Mem : ℓ₀ ∈ S := S.max'_mem hS
        have hZero : (n ℓ₀).val = 0 := (Finset.mem_filter.mp hℓ₀Mem).2
        have hNeLast : ℓ₀ ≠ Fin.last L := by
          intro hEq
          rw [hEq] at hZero
          omega
        have hLtL : ℓ₀.val < L :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ℓ₀.isLt) (Fin.val_ne_of_ne hNeLast)
        let ℓ₁ : Fin (L + 1) := ⟨ℓ₀.val + 1, by omega⟩
        have hℓ₁NotMem : ℓ₁ ∉ S := by
          intro hMem
          have hLe : ℓ₁ ≤ ℓ₀ := S.le_max' ℓ₁ hMem
          change ℓ₀.val + 1 ≤ ℓ₀.val at hLe
          omega
        have hNextPos : (n ℓ₁).val ≠ 0 := by
          intro hZ
          apply hℓ₁NotMem
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ₁, hZ⟩
        refine Finset.prod_eq_zero (Finset.mem_univ ℓ₁) ?_
        have hCast : ℓ₁.castSucc = ℓ₀.succ := by ext; rfl
        have hState0 : natCons W (fun k ↦ (n k).val) ℓ₁.castSucc = 0 := by
          rw [hCast, natCons_succ]
          exact hZero
        have hState1 : natCons W (fun k ↦ (n k).val) ℓ₁.succ = (n ℓ₁).val := natCons_succ _ _ ℓ₁
        rw [hState0, hState1, bondTransitionProb_zero_left]
        exact ite_eq_right_iff.mpr (fun h ↦ (hNextPos h).elim)
      · exact ite_eq_right_iff.mpr (fun h ↦ (hLast h).elim)
  rw [hDropZeros, ← Finset.sum_filter]
  let liftFn : (Fin (L + 1) → Fin W) → (Fin (L + 1) → Fin (W + 1)) :=
    fun n ℓ ↦ (n ℓ).succ
  symm
  refine Finset.sum_bij (fun n _ ↦ liftFn n) ?_ ?_ ?_ ?_
  · intro n _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ℓ ↦ ?_⟩
    simp [liftFn]
  · intro n₁ _ n₂ _ hEq
    ext ℓ
    have h := congrFun hEq ℓ
    exact Nat.succ.inj (congrArg Fin.val h)
  · intro m hm
    have hmPos := (Finset.mem_filter.mp hm).2
    refine ⟨fun ℓ ↦ ⟨(m ℓ).val - 1, by have := hmPos ℓ; omega⟩, Finset.mem_univ _, ?_⟩
    ext ℓ
    have := hmPos ℓ
    dsimp [liftFn]
    omega
  · intro n _
    rfl

/-- Transition matrix $P \in \mathbb{R}^{(W + 1) \times (W + 1)}$ of the Markov chain $(N_\ell)$ on
state space $\{0, \dots, W\}$ with entries $P_{k, k'} = \mathbb{P}(\mathrm{Bin}(W, 1 - p^k) = k')$
(`percolation_theory.tex` lines 174–178). -/
def bondTransitionMatrix (p : ℝ) (W : ℕ) : Matrix (Fin (W + 1)) (Fin (W + 1)) ℝ :=
  Matrix.of fun k k' ↦ bondTransitionProb p W k.val k'.val

@[simp]
lemma bondTransitionMatrix_apply (p : ℝ) (W : ℕ) (k k' : Fin (W + 1)) :
    bondTransitionMatrix p W k k' = bondTransitionProb p W k.val k'.val := by
  rfl

/-- Chapman–Kolmogorov matrix-power law for the $(m + 1)$-step transition probabilities of
`bondTransitionMatrix`: the $(k, k')$-th entry of $P^{m + 1}$ equals the probability sum over
intermediate states $n_1, \dots, n_m \in \{0, \dots, W\}$ starting at $k$ and ending at $k'$. -/
private lemma matrix_pow_succ_bondTransitionMatrix (p : ℝ) (W : ℕ) :
    ∀ (m : ℕ) (k k' : Fin (W + 1)),
      (bondTransitionMatrix p W ^ (m + 1)) k k' =
        ∑ path : Fin m → Fin (W + 1),
          ∏ ℓ : Fin (m + 1),
            bondTransitionProb p W
              (natCons k.val (natSnoc (fun j ↦ (path j).val) k'.val) ℓ.castSucc)
              (natCons k.val (natSnoc (fun j ↦ (path j).val) k'.val) ℓ.succ) := by
  intro m
  induction m with
  | zero =>
    intro k k'
    rw [pow_one, Fintype.sum_unique]
    rw [Fin.prod_univ_one]
    have hCast0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have hSucc0 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    rw [hCast0, hSucc0, natCons_zero]
    have hOneZero : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [hOneZero, natCons_succ]
    have hZeroLast : (0 : Fin 1) = Fin.last 0 := rfl
    rw [hZeroLast, natSnoc_last]
    rfl
  | succ m ih =>
    intro k k'
    rw [pow_succ, Matrix.mul_apply]
    let g : Fin (W + 1) → (Fin m → Fin (W + 1)) → ℝ := fun x path ↦
      (∏ ℓ : Fin (m + 1),
        bondTransitionProb p W
          (natCons k.val (natSnoc (fun j ↦ (path j).val) x.val) ℓ.castSucc)
          (natCons k.val (natSnoc (fun j ↦ (path j).val) x.val) ℓ.succ)) *
        bondTransitionMatrix p W x k'
    calc
      ∑ x : Fin (W + 1), (bondTransitionMatrix p W ^ (m + 1)) k x * bondTransitionMatrix p W x k'
        = ∑ x : Fin (W + 1),
            (∑ path : Fin m → Fin (W + 1),
              ∏ ℓ : Fin (m + 1),
                bondTransitionProb p W
                  (natCons k.val (natSnoc (fun j ↦ (path j).val) x.val) ℓ.castSucc)
                  (natCons k.val (natSnoc (fun j ↦ (path j).val) x.val) ℓ.succ)) *
              bondTransitionMatrix p W x k' := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [ih k x]
      _ = ∑ x : Fin (W + 1), ∑ path : Fin m → Fin (W + 1), g x path := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          exact Finset.sum_mul Finset.univ _ _
      _ = ∑ pair : Fin (W + 1) × (Fin m → Fin (W + 1)), g pair.1 pair.2 :=
          (Fintype.sum_prod_type (fun pair : Fin (W + 1) × (Fin m → Fin (W + 1)) ↦
            g pair.1 pair.2)).symm
      _ = ∑ path : Fin (m + 1) → Fin (W + 1),
            ∏ ℓ : Fin (m + 2),
              bondTransitionProb p W
                (natCons k.val (natSnoc (fun j ↦ (path j).val) k'.val) ℓ.castSucc)
                (natCons k.val (natSnoc (fun j ↦ (path j).val) k'.val) ℓ.succ) := by
          let e : (Fin (W + 1) × (Fin m → Fin (W + 1))) ≃ (Fin (m + 1) → Fin (W + 1)) :=
            { toFun := fun ⟨x, p0⟩ ↦ Fin.snoc (α := fun _ ↦ Fin (W + 1)) p0 x
              invFun := fun p1 ↦ ⟨p1 (Fin.last m), Fin.init p1⟩
              left_inv := fun ⟨x, p0⟩ ↦ by ext i <;> simp
              right_inv := fun p1 ↦ Fin.snoc_init_self p1 }
          refine Fintype.sum_equiv e _ _ fun ⟨x, p0⟩ ↦ ?_
          rw [Fin.prod_univ_castSucc (n := m + 1)]
          change g x p0 =
            (∏ ℓ : Fin (m + 1),
              bondTransitionProb p W
                (natCons k.val (natSnoc (fun j ↦ (Fin.snoc (α := fun _ ↦ Fin (W + 1)) p0 x j).val)
                  k'.val) ℓ.castSucc.castSucc)
                (natCons k.val (natSnoc (fun j ↦ (Fin.snoc (α := fun _ ↦ Fin (W + 1)) p0 x j).val)
                  k'.val) ℓ.castSucc.succ)) *
              bondTransitionProb p W
                (natCons k.val (natSnoc (fun j ↦ (Fin.snoc (α := fun _ ↦ Fin (W + 1)) p0 x j).val)
                  k'.val) (Fin.last (m + 1)).castSucc)
                (natCons k.val (natSnoc (fun j ↦ (Fin.snoc (α := fun _ ↦ Fin (W + 1)) p0 x j).val)
                  k'.val) (Fin.last (m + 1)).succ)
          dsimp only [g]
          have hSnocCast :
              ∀ j : Fin (m + 2),
                natCons k.val (natSnoc (fun r : Fin (m + 1) ↦
                    (Fin.snoc (α := fun _ ↦ Fin (W + 1)) p0 x r).val) k'.val)
                    j.castSucc =
                  natCons k.val (natSnoc (fun r : Fin m ↦ (p0 r).val) x.val) j := by
            refine Fin.cases rfl fun r ↦ ?_
            have hSucc : r.succ.castSucc = r.castSucc.succ := rfl
            rw [hSucc, natCons_succ, natCons_succ]
            refine Fin.lastCases ?_ ?_ r
            · simp
            · intro s
              simp
          congr 1
          · refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
            have hSuccCast : (ℓ.castSucc.succ : Fin (m + 3)) = ℓ.succ.castSucc := rfl
            rw [hSnocCast ℓ.castSucc, hSuccCast, hSnocCast ℓ.succ]
          · have hLast1 : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := rfl
            have hLast2 :
                ((Fin.last m).succ.succ : Fin (m + 3)) = (Fin.last (m + 1)).succ := rfl
            rw [hSnocCast (Fin.last (m + 1)), hLast1, natCons_succ, natSnoc_last]
            rw [hLast2, natCons_succ, natSnoc_last]
            rfl

/-- In terms of the Markov chain transition matrix $P = \mathrm{bondTransitionMatrix}(p, W)$ on
$\{0, \dots, W\}$, the bond percolation function satisfies
$\theta^{\mathrm{bond}}(p, W, L) = 1 - [P^{L + 1}]_{W, 0}$ (`percolation_theory.tex` lines
174–178). -/
theorem thetaBond_eq_one_sub_matrix_pow (p : ℝ) (W L : ℕ) :
    thetaBond p W L =
      1 - (bondTransitionMatrix p W ^ (L + 1)) (Fin.last W) 0 := by
  classical
  have hReachCardLe : ∀ (cfg : BondConfig W L) (ℓ : Fin (L + 2)),
      (bondReachableAt cfg ℓ).card ≤ W := by
    intro cfg ℓ
    simpa using (Finset.card_le_univ (bondReachableAt cfg ℓ))
  have hZeroEntry :
      (bondTransitionMatrix p W ^ (L + 1)) (Fin.last W) 0 =
        ∑ cfg : BondConfig W L,
          if (bondConnectedOutputs cfg).card = 0 then bondProbWeight p W L cfg else 0 := by
    rw [matrix_pow_succ_bondTransitionMatrix]
    have hTerm : ∀ path : Fin L → Fin (W + 1),
        (∏ ℓ : Fin (L + 1),
          bondTransitionProb p W
            (natCons (Fin.last W).val (natSnoc (fun j ↦ (path j).val) (0 : Fin (W + 1)).val)
              ℓ.castSucc)
            (natCons (Fin.last W).val (natSnoc (fun j ↦ (path j).val) (0 : Fin (W + 1)).val)
              ℓ.succ)) =
        ∑ cfg : BondConfig W L,
          if (∀ ℓ : Fin (L + 1),
            (bondReachableAt cfg ℓ.succ).card =
              natSnoc (fun j ↦ (path j).val) 0 ℓ)
          then bondProbWeight p W L cfg else 0 := by
      intro path
      let state : Fin (L + 2) → ℕ := natCons W (natSnoc (fun j ↦ (path j).val) 0)
      have h0 : state 0 = W := rfl
      have hCard := sum_bondConfig_reachCard_eq p W L state h0
      simpa [state] using hCard.symm
    rw [Finset.sum_congr rfl (fun path _ ↦ hTerm path), Finset.sum_comm]
    refine Finset.sum_congr rfl fun cfg _ ↦ ?_
    by_cases hOut0 : (bondConnectedOutputs cfg).card = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hOut0).elim)]
      let path₀ : Fin L → Fin (W + 1) := fun j ↦
        ⟨(bondReachableAt cfg j.castSucc.succ).card,
          Nat.lt_succ_of_le (hReachCardLe cfg j.castSucc.succ)⟩
      symm
      rw [Finset.sum_eq_single path₀]
      · have hCond : ∀ ℓ : Fin (L + 1),
            (bondReachableAt cfg ℓ.succ).card = natSnoc (fun j ↦ (path₀ j).val) 0 ℓ := by
          refine Fin.lastCases ?_ ?_
          · simpa [bondConnectedOutputs_def] using hOut0
          · intro j
            simp [path₀]
        exact (ite_eq_left_iff.mpr fun hNot ↦ (hNot hCond).elim).symm
      · intro path _ hNe
        refine ite_eq_right_iff.mpr fun hEq ↦ False.elim (hNe ?_)
        ext j
        have hj := hEq j.castSucc
        simp only [natSnoc_castSucc] at hj
        exact hj.symm
      · intro hNot
        exact False.elim (hNot (Finset.mem_univ path₀))
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hOut0 h).elim)]
      have hZeroSum :
          (∑ path : Fin L → Fin (W + 1),
            if (∀ ℓ : Fin (L + 1),
              (bondReachableAt cfg ℓ.succ).card = natSnoc (fun j ↦ (path j).val) 0 ℓ)
            then bondProbWeight p W L cfg else 0) = 0 := by
        refine Finset.sum_eq_zero fun path _ ↦ ?_
        refine ite_eq_right_iff.mpr fun hEq ↦ False.elim ?_
        have hLast := hEq (Fin.last L)
        simp only [natSnoc_last] at hLast
        apply hOut0
        simpa [bondConnectedOutputs_def] using hLast
      exact hZeroSum
  have hSumOne := sum_bondProbWeight p W L
  have hSplit :
      thetaBond p W L + (bondTransitionMatrix p W ^ (L + 1)) (Fin.last W) 0 = 1 := by
    rw [hZeroEntry, thetaBond_def, ← Finset.sum_add_distrib]
    calc
      ∑ cfg : BondConfig W L,
          ((if (bondConnectedOutputs cfg).Nonempty then bondProbWeight p W L cfg else 0) +
           (if (bondConnectedOutputs cfg).card = 0 then bondProbWeight p W L cfg else 0))
        = ∑ cfg : BondConfig W L, bondProbWeight p W L cfg := by
            refine Finset.sum_congr rfl fun cfg _ ↦ ?_
            by_cases hNon : (bondConnectedOutputs cfg).Nonempty
            · have hNe0 : (bondConnectedOutputs cfg).card ≠ 0 := Finset.card_pos.mpr hNon |>.ne'
              simp [hNon, hNe0]
            · have hEq0 : (bondConnectedOutputs cfg).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hNon)
              simp [hNon, hEq0]
      _ = 1 := hSumOne
  linarith

/-! ### Section 3.2: Two-Sided Bounds on `thetaBond` (Proposition 3.5) -/

private lemma sum_bondLayerProbWeight_exists_true (p : ℝ) {W : ℕ} (S : Finset (Fin W)) :
    (∑ layer : Fin W → Fin W → Bool,
      if (bondStepReachable S layer).Nonempty then bondLayerProbWeight p W layer else 0) =
      1 - p ^ (S.card * W) := by
  classical
  have hNone :
      (∑ layer : Fin W → Fin W → Bool,
        if ¬ (bondStepReachable S layer).Nonempty then bondLayerProbWeight p W layer else 0) =
      p ^ (S.card * W) := by
    have hIff : ∀ layer : Fin W → Fin W → Bool,
        (¬ (bondStepReachable S layer).Nonempty) ↔
          (∀ i : Fin W, ∀ j : Fin W, i ∈ S → layer i j = false) := by
      intro layer
      simp only [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem,
        mem_bondStepReachable, not_exists, not_and, Bool.not_eq_true]
      exact ⟨fun h i j hi ↦ h j i hi, fun h j i hi ↦ h i j hi⟩
    have hRewrite :
        (∑ layer : Fin W → Fin W → Bool,
          if ¬ (bondStepReachable S layer).Nonempty then bondLayerProbWeight p W layer else 0) =
        ∑ layer : Fin W → Fin W → Bool,
          ∏ i : Fin W,
            if (i ∈ S → ∀ j : Fin W, layer i j = false) then
              ∏ j : Fin W, (if layer i j then (1 - p) else p)
            else 0 := by
      refine Finset.sum_congr rfl fun layer _ ↦ ?_
      rw [if_ctx_congr (hIff layer) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      split_ifs with h
      · rw [bondLayerProbWeight_def]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : i ∈ S → ∀ j : Fin W, layer i j = false := fun hi j ↦ h i j hi
        exact (ite_eq_left_iff.mpr fun hNot ↦ (hNot hi).elim).symm
      · push Not at h
        rcases h with ⟨i₀, j₀, hi₀, hj₀⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        have hNot : ¬ (i₀ ∈ S → ∀ j : Fin W, layer i₀ j = false) := by
          intro hImp
          exact hj₀ (hImp hi₀ j₀)
        exact ite_eq_right_iff.mpr fun hImp ↦ (hNot hImp).elim
    rw [hRewrite]
    rw [← Fintype.prod_sum (fun (i : Fin W) (row : Fin W → Bool) ↦
      if (i ∈ S → ∀ j : Fin W, row j = false) then ∏ j : Fin W, (if row j then (1 - p) else p)
      else 0)]
    have hRow : ∀ i : Fin W,
        (∑ row : Fin W → Bool,
          if (i ∈ S → ∀ j : Fin W, row j = false) then
            ∏ j : Fin W, (if row j then (1 - p) else p)
          else 0) =
        if i ∈ S then p ^ W else 1 := by
      intro i
      by_cases hi : i ∈ S
      · have hTmp :
            (∑ row : Fin W → Bool,
              if (i ∈ S → ∀ j : Fin W, row j = false) then
                ∏ j : Fin W, (if row j then (1 - p) else p)
              else 0) =
            ∑ row : Fin W → Bool,
              if (∀ j : Fin W, row j = false) then siteLayerProbWeight p W row else 0 := by
          refine Finset.sum_congr rfl fun row _ ↦ ?_
          have hIff' : (i ∈ S → ∀ j : Fin W, row j = false) ↔ ∀ j : Fin W, row j = false := by
            simp [hi]
          exact if_ctx_congr hIff' (fun _ ↦ (siteLayerProbWeight_def p W row).symm) (fun _ ↦ rfl)
        rw [hTmp, sum_siteLayerProbWeight_all_false]
        simp [hi]
      · have hTmp :
            (∑ row : Fin W → Bool,
              if (i ∈ S → ∀ j : Fin W, row j = false) then
                ∏ j : Fin W, (if row j then (1 - p) else p)
              else 0) =
            ∑ row : Fin W → Bool, siteLayerProbWeight p W row := by
          refine Finset.sum_congr rfl fun row _ ↦ ?_
          simp [hi, siteLayerProbWeight_def]
        rw [hTmp, sum_siteLayerProbWeight]
        simp [hi]
    simp_rw [hRow]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← pow_mul, mul_comm S.card W]
  have hAdd :
      (∑ layer : Fin W → Fin W → Bool,
        if (bondStepReachable S layer).Nonempty then bondLayerProbWeight p W layer else 0) +
      (∑ layer : Fin W → Fin W → Bool,
        if ¬ (bondStepReachable S layer).Nonempty then bondLayerProbWeight p W layer else 0) =
      ∑ layer : Fin W → Fin W → Bool, bondLayerProbWeight p W layer := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun layer _ ↦ ?_
    by_cases hNon : (bondStepReachable S layer).Nonempty <;> simp [hNon]
  rw [hNone, sum_bondLayerProbWeight] at hAdd
  linarith

private lemma thetaBond_eq_sum_prefix (p : ℝ) (W L : ℕ) :
    thetaBond p W (L + 1) =
      ∑ initCfg : BondConfig W L,
        if (bondConnectedOutputs initCfg).Nonempty then
          bondProbWeight p W L initCfg * (1 - p ^ ((bondConnectedOutputs initCfg).card * W))
        else 0 := by
  classical
  rw [thetaBond_def, ← Fintype.sum_equiv (bondConfigSnocEquiv W L) _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun initCfg _ ↦ ?_
  by_cases hConn : (bondConnectedOutputs initCfg).Nonempty
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hConn).elim)]
    have hSumLast := sum_bondLayerProbWeight_exists_true p (bondConnectedOutputs initCfg)
    calc
      (∑ lastLayer : Fin W → Fin W → Bool,
          if (bondConnectedOutputs (bondConfigSnocEquiv W L (initCfg, lastLayer))).Nonempty then
            bondProbWeight p W (L + 1) (bondConfigSnocEquiv W L (initCfg, lastLayer))
          else 0)
        = ∑ lastLayer : Fin W → Fin W → Bool,
            bondProbWeight p W L initCfg *
              (if (bondStepReachable (bondConnectedOutputs initCfg) lastLayer).Nonempty then
                bondLayerProbWeight p W lastLayer
              else 0) := by
          refine Finset.sum_congr rfl fun lastLayer _ ↦ ?_
          change (if (bondConnectedOutputs (Fin.snoc initCfg lastLayer)).Nonempty then
            bondProbWeight p W (L + 1) (Fin.snoc initCfg lastLayer) else 0) = _
          rw [bondConnectedOutputs_snoc, bondProbWeight_snoc]
          split_ifs <;> ring
      _ = bondProbWeight p W L initCfg *
            (1 - p ^ ((bondConnectedOutputs initCfg).card * W)) := by
          rw [← Finset.mul_sum, hSumLast]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hConn h).elim)]
    refine Finset.sum_eq_zero fun lastLayer _ ↦ ?_
    change (if (bondConnectedOutputs (Fin.snoc initCfg lastLayer)).Nonempty then
      bondProbWeight p W (L + 1) (Fin.snoc initCfg lastLayer) else 0) = 0
    rw [bondConnectedOutputs_snoc]
    have hEmpty : bondConnectedOutputs initCfg = ∅ := Finset.not_nonempty_iff_eq_empty.mp hConn
    simp [hEmpty]

@[simp]
lemma thetaBond_zero_width (p : ℝ) (L : ℕ) :
    thetaBond p 0 L = 0 := by
  rw [thetaBond_def]
  refine Finset.sum_eq_zero fun cfg _ ↦ ?_
  have hEmpty : ¬ (bondConnectedOutputs cfg).Nonempty := by
    rintro ⟨j, _⟩
    exact Fin.elim0 j
  simp [hEmpty]

@[simp]
lemma thetaBond_zero_prob {W : ℕ} (hW : 0 < W) (L : ℕ) :
    thetaBond 0 W L = 1 := by
  have hBase : thetaBond 0 W 0 = 1 := by
    rw [thetaBond_zero_depth_eq]
    have hSum := sum_bondLayerProbWeight_exists_true (0 : ℝ) (Finset.univ : Finset (Fin W))
    rwa [Finset.card_univ, Fintype.card_fin, zero_pow (by positivity), sub_zero] at hSum
  induction L with
  | zero => exact hBase
  | succ L ih =>
    rw [thetaBond_eq_sum_prefix]
    have hTerm :
        ∀ initCfg : BondConfig W L,
          (if (bondConnectedOutputs initCfg).Nonempty then
            bondProbWeight 0 W L initCfg * (1 - (0 : ℝ) ^ ((bondConnectedOutputs initCfg).card * W))
          else 0) =
          if (bondConnectedOutputs initCfg).Nonempty then
            bondProbWeight 0 W L initCfg
          else 0 := by
      intro initCfg
      split_ifs with hConn
      · have hPos : 0 < (bondConnectedOutputs initCfg).card * W :=
          Nat.mul_pos (Finset.card_pos.mpr hConn) hW
        rw [zero_pow (Nat.ne_of_gt hPos), sub_zero, mul_one]
      · rfl
    simp_rw [hTerm, ← thetaBond_def]
    exact ih

@[simp]
lemma thetaBond_one_prob (W L : ℕ) :
    thetaBond 1 W L = 0 := by
  rw [thetaBond_def]
  refine Finset.sum_eq_zero fun cfg _ ↦ ?_
  split_ifs with hConn
  · rcases hConn with ⟨j, hj⟩
    rw [bondConnectedOutputs_def] at hj
    have h1 : (Fin.last (L + 1) : Fin (L + 2)) = (Fin.last L).succ := rfl
    rw [h1, bondReachableAt_succ, mem_bondStepReachable] at hj
    rcases hj with ⟨i, _, hTrue⟩
    rw [bondProbWeight_def]
    refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last L)) ?_
    rw [bondLayerProbWeight_def]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hTrue]
  · rfl

/-- Uniform single-step lower bound: for all $p \in [0, 1]$ and $W, L \in \mathbb{N}$,
$(1 - p^W)^{L + 1} \le \theta^{\mathrm{bond}}(p, W, L)$. -/
theorem one_sub_pow_le_thetaBond {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ) :
    (1 - p ^ W) ^ (L + 1) ≤ thetaBond p W L := by
  classical
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp
  · have hpPowNonneg : 0 ≤ p ^ W := pow_nonneg hp₀ W
    have hpPowLe : p ^ W ≤ 1 := pow_le_one₀ hp₀ hp₁
    have hOneSubNonneg : 0 ≤ 1 - p ^ W := sub_nonneg.mpr hpPowLe
    induction L with
    | zero =>
      rw [pow_one, thetaBond_zero_depth_eq]
      have hSum := sum_bondLayerProbWeight_exists_true p (Finset.univ : Finset (Fin W))
      rw [Finset.card_univ, Fintype.card_fin] at hSum
      rw [hSum]
      have hLePow : p ^ (W * W) ≤ p ^ W :=
        pow_le_pow_of_le_one hp₀ hp₁ (Nat.le_mul_self W)
      linarith
    | succ L ih =>
      rw [thetaBond_eq_sum_prefix]
      have hStep :
          (1 - p ^ W) * thetaBond p W L ≤
            ∑ initCfg : BondConfig W L,
              if (bondConnectedOutputs initCfg).Nonempty then
                bondProbWeight p W L initCfg *
                  (1 - p ^ ((bondConnectedOutputs initCfg).card * W))
              else 0 := by
        rw [thetaBond_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun initCfg _ ↦ ?_
        split_ifs with hConn
        · have hCardGe : 1 ≤ (bondConnectedOutputs initCfg).card := Finset.card_pos.mpr hConn
          have hExpGe : W ≤ (bondConnectedOutputs initCfg).card * W :=
            Nat.le_mul_of_pos_left W hCardGe
          have hPowLe : p ^ ((bondConnectedOutputs initCfg).card * W) ≤ p ^ W :=
            pow_le_pow_of_le_one hp₀ hp₁ hExpGe
          have hFacLe : 1 - p ^ W ≤ 1 - p ^ ((bondConnectedOutputs initCfg).card * W) := by
            linarith
          have hWtNonneg : 0 ≤ bondProbWeight p W L initCfg :=
            bondProbWeight_nonneg hp₀ hp₁ W L initCfg
          calc
            (1 - p ^ W) * bondProbWeight p W L initCfg
              = bondProbWeight p W L initCfg * (1 - p ^ W) := mul_comm _ _
            _ ≤ bondProbWeight p W L initCfg *
                  (1 - p ^ ((bondConnectedOutputs initCfg).card * W)) :=
                mul_le_mul_of_nonneg_left hFacLe hWtNonneg
        · simp
      calc
        (1 - p ^ W) ^ (L + 1 + 1)
          = (1 - p ^ W) * (1 - p ^ W) ^ (L + 1) := by ring
        _ ≤ (1 - p ^ W) * thetaBond p W L :=
            mul_le_mul_of_nonneg_left ih hOneSubNonneg
        _ ≤ ∑ initCfg : BondConfig W L,
              if (bondConnectedOutputs initCfg).Nonempty then
                bondProbWeight p W L initCfg *
                  (1 - p ^ ((bondConnectedOutputs initCfg).card * W))
              else 0 := hStep

/-- For all $p \in [0, 1]$ and $W, L \in \mathbb{N}$,
$\theta^{\mathrm{bond}}(p, W, L) \le (1 - p^{W^2})^{L + 1}$. -/
theorem thetaBond_le_one_sub_pow_sq {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (W L : ℕ) :
    thetaBond p W L ≤ (1 - p ^ (W ^ 2)) ^ (L + 1) := by
  classical
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp
  · have hpPowNonneg : 0 ≤ p ^ (W ^ 2) := pow_nonneg hp₀ (W ^ 2)
    have hpPowLe : p ^ (W ^ 2) ≤ 1 := pow_le_one₀ hp₀ hp₁
    have hOneSubNonneg : 0 ≤ 1 - p ^ (W ^ 2) := sub_nonneg.mpr hpPowLe
    induction L with
    | zero =>
      rw [pow_one, thetaBond_zero_depth_eq]
      have hSum := sum_bondLayerProbWeight_exists_true p (Finset.univ : Finset (Fin W))
      rw [Finset.card_univ, Fintype.card_fin, ← sq] at hSum
      rw [hSum]
    | succ L ih =>
      rw [thetaBond_eq_sum_prefix]
      have hStep :
          (∑ initCfg : BondConfig W L,
            if (bondConnectedOutputs initCfg).Nonempty then
              bondProbWeight p W L initCfg *
                (1 - p ^ ((bondConnectedOutputs initCfg).card * W))
            else 0) ≤
            (1 - p ^ (W ^ 2)) * thetaBond p W L := by
        rw [thetaBond_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun initCfg _ ↦ ?_
        split_ifs with hConn
        · have hCardLe : (bondConnectedOutputs initCfg).card ≤ W := by
            simpa using (Finset.card_le_univ (bondConnectedOutputs initCfg))
          have hExpLe : (bondConnectedOutputs initCfg).card * W ≤ W ^ 2 := by
            calc
              (bondConnectedOutputs initCfg).card * W ≤ W * W := Nat.mul_le_mul_right W hCardLe
              _ = W ^ 2 := (sq W).symm
          have hPowGe : p ^ (W ^ 2) ≤ p ^ ((bondConnectedOutputs initCfg).card * W) :=
            pow_le_pow_of_le_one hp₀ hp₁ hExpLe
          have hFacLe : 1 - p ^ ((bondConnectedOutputs initCfg).card * W) ≤ 1 - p ^ (W ^ 2) := by
            linarith
          have hWtNonneg : 0 ≤ bondProbWeight p W L initCfg :=
            bondProbWeight_nonneg hp₀ hp₁ W L initCfg
          calc
            bondProbWeight p W L initCfg *
                (1 - p ^ ((bondConnectedOutputs initCfg).card * W))
              ≤ bondProbWeight p W L initCfg * (1 - p ^ (W ^ 2)) :=
                  mul_le_mul_of_nonneg_left hFacLe hWtNonneg
            _ = (1 - p ^ (W ^ 2)) * bondProbWeight p W L initCfg := mul_comm _ _
        · simp
      calc
        (∑ initCfg : BondConfig W L,
            if (bondConnectedOutputs initCfg).Nonempty then
              bondProbWeight p W L initCfg *
                (1 - p ^ ((bondConnectedOutputs initCfg).card * W))
            else 0)
          ≤ (1 - p ^ (W ^ 2)) * thetaBond p W L := hStep
        _ ≤ (1 - p ^ (W ^ 2)) * (1 - p ^ (W ^ 2)) ^ (L + 1) :=
            mul_le_mul_of_nonneg_left ih hOneSubNonneg
        _ = (1 - p ^ (W ^ 2)) ^ (L + 1 + 1) := by ring

/-! ### Section 3.2: Chernoff Lower Bound on `thetaBond` (Proposition 3.5) -/

/-- Exponential identity rewriting the Chernoff lower-bound exponent in multiplicative form:
for $p > 0$, $p \neq 1$, and $W \in \mathbb{N}$,
$p^{W^2 / 4 + W \log 2 / \log p} = 2^W p^{W^2 / 4}$. -/
theorem rpow_bondChernoffExponent_eq {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≠ 1) (W : ℕ) :
    p ^ ((W : ℝ) ^ 2 / 4 + (W : ℝ) * Real.log 2 / Real.log p) =
      (2 : ℝ) ^ W * p ^ ((W : ℝ) ^ 2 / 4) := by
  rw [Real.rpow_add hp₀, mul_comm ((2 : ℝ) ^ W)]
  congr 1
  rw [Real.rpow_def_of_pos hp₀]
  have hLogNe : Real.log p ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hp₀ hp₁
  have hArg : Real.log p * ((W : ℝ) * Real.log 2 / Real.log p) = Real.log 2 * (W : ℝ) := by
    field_simp [hLogNe]
  rw [hArg, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]

/-- Purely algebraic binomial lower-tail Chernoff bound: for $0 < q \le 1 / 2$ and
$W \in \mathbb{N}$,
$\sum_{k' = 0}^{\lfloor W / 2 \rfloor} \binom{W}{k'} (1 - q)^{k'} q^{W - k'} \le 2^W q^{W / 2}$. -/
private lemma sum_choose_one_sub_mul_pow_le {q : ℝ} (hq₀ : 0 < q) (hqHalf : q ≤ 1 / 2)
    (W : ℕ) :
    ∑ k' ∈ Finset.range (W / 2 + 1),
        (Nat.choose W k' : ℝ) * (1 - q) ^ k' * q ^ (W - k') ≤
      (2 : ℝ) ^ W * q ^ ((W : ℝ) / 2) := by
  have hOneSubPos : 0 < 1 - q := by linarith
  have hqLeOneSub : q ≤ 1 - q := by linarith
  have hTermLe : ∀ k' ∈ Finset.range (W / 2 + 1),
      (Nat.choose W k' : ℝ) * (1 - q) ^ k' * q ^ (W - k') ≤
        (Nat.choose W k' : ℝ) * (q ^ ((W : ℝ) / 2) * (1 - q) ^ ((W : ℝ) / 2)) := by
    intro k' hk'
    have hkLeHalf : k' ≤ W / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')
    have h2kLe : 2 * k' ≤ W := by omega
    have hkLeW : k' ≤ W := by omega
    set δ : ℝ := (W : ℝ) / 2 - (k' : ℝ)
    have hδNonneg : 0 ≤ δ := by
      have : 2 * (k' : ℝ) ≤ (W : ℝ) := by exact_mod_cast h2kLe
      linarith [show δ = (W : ℝ) / 2 - (k' : ℝ) from rfl]
    have hHalfEq : (W : ℝ) / 2 = (k' : ℝ) + δ := by dsimp [δ]; ring
    have hSubEq : ((W - k' : ℕ) : ℝ) = (W : ℝ) / 2 + δ := by
      rw [Nat.cast_sub hkLeW]; dsimp [δ]; ring
    have hPowEq1 : (1 - q) ^ k' * q ^ (W - k') =
        (1 - q) ^ (k' : ℝ) * q ^ ((W : ℝ) / 2) * q ^ δ := by
      rw [← Real.rpow_natCast (1 - q) k', ← Real.rpow_natCast q (W - k'), hSubEq,
        Real.rpow_add hq₀]
      ring
    have hPowEq2 : q ^ ((W : ℝ) / 2) * (1 - q) ^ ((W : ℝ) / 2) =
        (1 - q) ^ (k' : ℝ) * q ^ ((W : ℝ) / 2) * (1 - q) ^ δ := by
      nth_rw 2 [hHalfEq]
      rw [Real.rpow_add hOneSubPos]
      ring
    have hProdLe : (1 - q) ^ k' * q ^ (W - k') ≤
        q ^ ((W : ℝ) / 2) * (1 - q) ^ ((W : ℝ) / 2) := by
      rw [hPowEq1, hPowEq2]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq₀.le hqLeOneSub hδNonneg)
        (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hProdLe (Nat.cast_nonneg _)
  have hSumChooseLe :
      ∑ k' ∈ Finset.range (W / 2 + 1), (Nat.choose W k' : ℝ) ≤ (2 : ℝ) ^ W :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show W / 2 + 1 ≤ W + 1 by omega))
      (fun _ _ _ ↦ Nat.cast_nonneg _)).trans_eq (by exact_mod_cast Nat.sum_range_choose W)
  calc
    ∑ k' ∈ Finset.range (W / 2 + 1), (Nat.choose W k' : ℝ) * (1 - q) ^ k' * q ^ (W - k')
      ≤ (∑ k' ∈ Finset.range (W / 2 + 1), (Nat.choose W k' : ℝ)) *
          (q ^ ((W : ℝ) / 2) * (1 - q) ^ ((W : ℝ) / 2)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum hTermLe
    _ ≤ (2 : ℝ) ^ W * (q ^ ((W : ℝ) / 2) * 1) := by
        gcongr
        exact Real.rpow_le_one hOneSubPos.le (by linarith) (by positivity)
    _ = (2 : ℝ) ^ W * q ^ ((W : ℝ) / 2) := by ring

/-- Single-layer survival bound for the $> W / 2$ reachability event: if $|S| > W / 2$ and
$2^W p^{W^2 / 4} \le 1$, then the probability that `bondStepReachable S layer` also has
cardinality $> W / 2$ is at least $1 - 2^W p^{W^2 / 4}$. -/
private lemma one_sub_chernoff_le_sum_bondLayerProbWeight_gt_half {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) {W : ℕ} (hW : 0 < W) (S : Finset (Fin W)) (hS : (W : ℝ) / 2 < (S.card : ℝ))
    (hBound : (2 : ℝ) ^ W * p ^ ((W : ℝ) ^ 2 / 4) ≤ 1) :
    1 - (2 : ℝ) ^ W * p ^ ((W : ℝ) ^ 2 / 4) ≤
      ∑ layer : Fin W → Fin W → Bool,
        if (W : ℝ) / 2 < ((bondStepReachable S layer).card : ℝ)
        then bondLayerProbWeight p W layer else 0 := by
  classical
  have hPowBase : (2 * p ^ ((W : ℝ) / 4)) ^ W = (2 : ℝ) ^ W * p ^ ((W : ℝ) ^ 2 / 4) := by
    rw [mul_pow, ← Real.rpow_natCast (p ^ ((W : ℝ) / 4)) W, ← Real.rpow_mul hp₀.le]
    congr 2; ring
  have hQuarterLe : p ^ ((W : ℝ) / 4) ≤ 1 / 2 := by
    have hTwoMul : 2 * p ^ ((W : ℝ) / 4) ≤ 1 :=
      le_of_pow_le_pow_left₀ hW.ne' zero_le_one (by simpa [one_pow] using hPowBase.symm ▸ hBound)
    linarith
  let q : ℝ := p ^ S.card
  have hq₀ : 0 < q := pow_pos hp₀ S.card
  have hqHalf : q ≤ 1 / 2 := by
    have hqPow : q ≤ p ^ ((W : ℝ) / 2) := by
      change p ^ S.card ≤ p ^ ((W : ℝ) / 2)
      rw [← Real.rpow_natCast p S.card]
      exact Real.rpow_le_rpow_of_exponent_ge hp₀ hp₁.le hS.le
    have hHalfEq : p ^ ((W : ℝ) / 2) = (p ^ ((W : ℝ) / 4)) ^ 2 := by
      rw [← Real.rpow_natCast (p ^ ((W : ℝ) / 4)) 2, ← Real.rpow_mul hp₀.le]
      congr 1; ring
    have hSqLe : (p ^ ((W : ℝ) / 4)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      nlinarith [Real.rpow_nonneg hp₀.le ((W : ℝ) / 4)]
    linarith [show (1 / 2 : ℝ) ^ 2 ≤ 1 / 2 by norm_num]
  have hTailLe :
      ∑ k' ∈ Finset.range (W / 2 + 1), bondTransitionProb p W S.card k' ≤
        (2 : ℝ) ^ W * p ^ ((W : ℝ) ^ 2 / 4) := by
    have hExp : (W : ℝ) ^ 2 / 4 ≤ (S.card : ℝ) * ((W : ℝ) / 2) :=
      calc
        (W : ℝ) ^ 2 / 4 = ((W : ℝ) / 2) * ((W : ℝ) / 2) := by ring
        _ ≤ (S.card : ℝ) * ((W : ℝ) / 2) := mul_le_mul_of_nonneg_right hS.le (by positivity)
    have hqPowLe : q ^ ((W : ℝ) / 2) ≤ p ^ ((W : ℝ) ^ 2 / 4) := by
      change (p ^ S.card) ^ ((W : ℝ) / 2) ≤ p ^ ((W : ℝ) ^ 2 / 4)
      rw [← Real.rpow_natCast p S.card, ← Real.rpow_mul hp₀.le]
      exact Real.rpow_le_rpow_of_exponent_ge hp₀ hp₁.le hExp
    exact (sum_choose_one_sub_mul_pow_le hq₀ hqHalf W).trans
      (mul_le_mul_of_nonneg_left hqPowLe (by positivity))
  have hCompEq :
      (∑ layer : Fin W → Fin W → Bool,
        if ¬ (W : ℝ) / 2 < ((bondStepReachable S layer).card : ℝ)
        then bondLayerProbWeight p W layer else 0) =
      ∑ k' ∈ Finset.range (W / 2 + 1), bondTransitionProb p W S.card k' := by
    simp_rw [← sum_bondLayerProbWeight_card_eq p W S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun layer _ ↦ ?_
    rw [Finset.sum_ite_eq]
    refine if_ctx_congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [Finset.mem_range, Nat.lt_succ_iff, not_lt]
    exact ⟨fun hk ↦ by
      have : (2 * (bondStepReachable S layer).card : ℕ) ≤ W := by
        exact_mod_cast (by linarith : 2 * ((bondStepReachable S layer).card : ℝ) ≤ (W : ℝ))
      omega, fun hk ↦ by
      have : (2 * (bondStepReachable S layer).card : ℕ) ≤ W := by omega
      have : 2 * ((bondStepReachable S layer).card : ℝ) ≤ (W : ℝ) := by exact_mod_cast this
      linarith⟩
  have hAdd :
      (∑ layer : Fin W → Fin W → Bool,
        if (W : ℝ) / 2 < ((bondStepReachable S layer).card : ℝ)
        then bondLayerProbWeight p W layer else 0) +
      (∑ layer : Fin W → Fin W → Bool,
        if ¬ (W : ℝ) / 2 < ((bondStepReachable S layer).card : ℝ)
        then bondLayerProbWeight p W layer else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_bondLayerProbWeight p W]
    refine Finset.sum_congr rfl fun layer _ ↦ ?_
    by_cases h : (W : ℝ) / 2 < ((bondStepReachable S layer).card : ℝ) <;> simp [h]
  rw [hCompEq] at hAdd
  linarith

/-- Clipped Chernoff lower bound: for all $p \in (0, 1)$ and $W, L \in \mathbb{N}$,
$\max\bigl(0, 1 - p^{W^2 / 4 + W \log 2 / \log p}\bigr)^{L + 1} \le
\theta^{\mathrm{bond}}(p, W, L)$. -/
theorem one_sub_max_zero_chernoff_pow_le_thetaBond {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (W L : ℕ) :
    (max 0 (1 - p ^ ((W : ℝ) ^ 2 / 4 + (W : ℝ) * Real.log 2 / Real.log p))) ^ (L + 1) ≤
      thetaBond p W L := by
  classical
  rw [rpow_bondChernoffExponent_eq hp₀ hp₁.ne W]
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp
  · by_cases hBound : (2 : ℝ) ^ W * p ^ ((W : ℝ) ^ 2 / 4) ≤ 1
    · have hcNonneg : 0 ≤ 1 - (2 : ℝ) ^ W * p ^ ((W : ℝ) ^ 2 / 4) := sub_nonneg.mpr hBound
      rw [max_eq_right hcNonneg]
      set c : ℝ := 1 - (2 : ℝ) ^ W * p ^ ((W : ℝ) ^ 2 / 4)
      have hHalfGe : ∀ m : ℕ,
          c ^ (m + 1) ≤
            ∑ cfg : BondConfig W m,
              if (W : ℝ) / 2 < ((bondConnectedOutputs cfg).card : ℝ)
              then bondProbWeight p W m cfg else 0 := by
        intro m
        induction m with
        | zero =>
          rw [pow_one, ← Fintype.sum_equiv (bondConfigZeroEquiv W) _ _ (fun _ ↦ rfl)]
          have hStep := one_sub_chernoff_le_sum_bondLayerProbWeight_gt_half hp₀ hp₁ hW
            (Finset.univ : Finset (Fin W)) (by
              rw [Finset.card_univ, Fintype.card_fin]
              have : 0 < (W : ℝ) := Nat.cast_pos.mpr hW; linarith) hBound
          refine hStep.trans_eq (Finset.sum_congr rfl fun layer _ ↦ ?_)
          have hConn :
              bondConnectedOutputs (bondConfigZeroEquiv W layer) =
                bondStepReachable Finset.univ layer := by
            rw [bondConnectedOutputs_def]
            change bondReachableAt (bondConfigZeroEquiv W layer) (0 : Fin 1).succ = _
            rw [bondReachableAt_succ, show (0 : Fin 1).castSucc = 0 from rfl,
              bondReachableAt_zero, bondConfigZeroEquiv_apply]
          have hProb :
              bondProbWeight p W 0 (bondConfigZeroEquiv W layer) =
                bondLayerProbWeight p W layer := by
            simp [bondProbWeight_def]
          rw [hConn, hProb]
        | succ m ih =>
          rw [← Fintype.sum_equiv (bondConfigSnocEquiv W m) _ _ (fun _ ↦ rfl),
            Fintype.sum_prod_type]
          have hStep :
              c * (∑ initCfg : BondConfig W m,
                if (W : ℝ) / 2 < ((bondConnectedOutputs initCfg).card : ℝ)
                then bondProbWeight p W m initCfg else 0) ≤
              ∑ initCfg : BondConfig W m, ∑ lastLayer : Fin W → Fin W → Bool,
                if (W : ℝ) / 2 <
                    ((bondConnectedOutputs (bondConfigSnocEquiv W m (initCfg, lastLayer))).card : ℝ)
                then bondProbWeight p W (m + 1) (bondConfigSnocEquiv W m (initCfg, lastLayer))
                else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun initCfg _ ↦ ?_
            have hWtNonneg : 0 ≤ bondProbWeight p W m initCfg :=
              bondProbWeight_nonneg hp₀.le hp₁.le W m initCfg
            by_cases hGt : (W : ℝ) / 2 < ((bondConnectedOutputs initCfg).card : ℝ)
            · rw [ite_eq_left_iff.mpr (fun h ↦ (h hGt).elim)]
              have hLayer := one_sub_chernoff_le_sum_bondLayerProbWeight_gt_half hp₀ hp₁ hW
                (bondConnectedOutputs initCfg) hGt hBound
              calc
                c * bondProbWeight p W m initCfg
                  = bondProbWeight p W m initCfg * c := mul_comm _ _
                _ ≤ bondProbWeight p W m initCfg *
                      (∑ lastLayer : Fin W → Fin W → Bool,
                        if (W : ℝ) / 2 <
                            ((bondStepReachable (bondConnectedOutputs initCfg)
                              lastLayer).card : ℝ)
                        then bondLayerProbWeight p W lastLayer else 0) :=
                    mul_le_mul_of_nonneg_left hLayer hWtNonneg
                _ = ∑ lastLayer : Fin W → Fin W → Bool,
                      if (W : ℝ) / 2 <
                          ((bondConnectedOutputs
                            (bondConfigSnocEquiv W m (initCfg, lastLayer))).card : ℝ)
                      then bondProbWeight p W (m + 1)
                        (bondConfigSnocEquiv W m (initCfg, lastLayer)) else 0 := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun lastLayer _ ↦ ?_
                    change _ = if (W : ℝ) / 2 <
                        ((bondConnectedOutputs (Fin.snoc initCfg lastLayer)).card : ℝ)
                      then bondProbWeight p W (m + 1) (Fin.snoc initCfg lastLayer) else 0
                    rw [bondConnectedOutputs_snoc, bondProbWeight_snoc]
                    split_ifs <;> ring
            · rw [ite_eq_right_iff.mpr (fun h ↦ (hGt h).elim), mul_zero]
              refine Finset.sum_nonneg fun lastLayer _ ↦ ?_
              split_ifs
              · exact bondProbWeight_nonneg hp₀.le hp₁.le W (m + 1) _
              · exact le_rfl
          calc
            c ^ (m + 1 + 1) = c * c ^ (m + 1) := by ring
            _ ≤ c * (∑ initCfg : BondConfig W m,
                  if (W : ℝ) / 2 < ((bondConnectedOutputs initCfg).card : ℝ)
                  then bondProbWeight p W m initCfg else 0) :=
                mul_le_mul_of_nonneg_left ih hcNonneg
            _ ≤ _ := hStep
      refine (hHalfGe L).trans ?_
      rw [thetaBond_def]
      refine Finset.sum_le_sum fun cfg _ ↦ ?_
      have hWtNonneg : 0 ≤ bondProbWeight p W L cfg :=
        bondProbWeight_nonneg hp₀.le hp₁.le W L cfg
      split_ifs with hGt hConn hConn
      · exact le_rfl
      · exfalso
        have : 0 < (W : ℝ) := Nat.cast_pos.mpr hW
        exact hConn (Finset.card_pos.mp (by exact_mod_cast (by linarith :
          (0 : ℝ) < ((bondConnectedOutputs cfg).card : ℝ))))
      · exact hWtNonneg
      · exact le_rfl
    · have hMax : max 0 (1 - (2 : ℝ) ^ W * p ^ ((W : ℝ) ^ 2 / 4)) = 0 :=
        max_eq_left (by linarith)
      rw [hMax, zero_pow (Nat.succ_ne_zero L)]
      exact thetaBond_nonneg hp₀.le hp₁.le W L

/-- For all $p \in (0, 1)$ and $W, L \in \mathbb{N}$ satisfying
$0 \le 1 - p^{W^2 / 4 + W \log 2 / \log p}$,
$(1 - p^{W^2 / 4 + W \log 2 / \log p})^{L + 1} \le \theta^{\mathrm{bond}}(p, W, L)$. -/
theorem one_sub_chernoff_pow_le_thetaBond {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {W : ℕ} (L : ℕ)
    (hSign : 0 ≤ 1 - p ^ ((W : ℝ) ^ 2 / 4 + (W : ℝ) * Real.log 2 / Real.log p)) :
    (1 - p ^ ((W : ℝ) ^ 2 / 4 + (W : ℝ) * Real.log 2 / Real.log p)) ^ (L + 1) ≤
      thetaBond p W L := by
  have h := one_sub_max_zero_chernoff_pow_le_thetaBond hp₀ hp₁ W L
  rwa [max_eq_right hSign] at h

end Papers.arxiv_2512_13853
