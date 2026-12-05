module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadar Tal, Oron Sabag, "Optimal Online
   Bookmaking for Any Number of Outcomes", arXiv:2506.16253 (v1),
   https://arxiv.org/abs/2506.16253v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16253.HermiteBounds
public import Papers.arxiv_2506_16253.NashEquilibrium
public import Papers.arxiv_2506_16253.RegretPoly

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Optimal Bookmaking Loss, Bellman-Pareto Characterization, Algorithm 1, and Asymptotic Regret

This module formalizes the main results of Tal and Sabag (`arXiv:2506.16253v1`) under standard Lean
axioms:

1. **Theorem 12**: identification of
   $L^\star_{H,K}(s) = \arg\max\mathrm{Roots}(\mathcal{F}_{H,s})$ for all $H \ge 0, K \ge 1$ and
   the Bellman-Pareto frontier $\mathfrak{P}_{H,K} = \{L^\star_{H,K}(s)\mathbf{1}_K - s \mid
   \min_k s(k) = 0\}$ for $H, K \ge 1$.
2. **Algorithm 1 and Theorem C**: the forward stateful bookmaking algorithm,
   equality with `nashOptimalStrategy`, optimal odds formula, and
   opportunistic optimality at every time step.
3. **Theorem A, regret, and overround fairness**:
   $L^\star_{T,K} = \arg\max\mathrm{Roots}(\mathcal{P}_{T,K})$, exact $K = 2, 3$ formulas,
   nonnegative regret, and vanishing excess overround $L^\star_{T,K}/T \to 1$.
4. **Theorem B, Lemma 43, and Remark 2**:
   $\lim_{T\to\infty} R_{T,K}/\sqrt{T} = \beta_K$, Krasikov–Szegő bounds and $\beta_K = 2\sqrt{K}
   + o(\sqrt{K})$, subadditivity $L^\star_{mT,K} \le m L^\star_{T,K}$, outcome-count monotonicity,
   $R_{T,K} \ge K - 1$, $\lim_{K\to\infty} R_{T,K}/\sqrt{T} = \infty$, and a counterexample to
   the over-quantified intermediate bound `(D.13)` at $K = 1, 2$.

## Main declarations

- `Papers.arxiv_2506_16253.opportunisticOptimalLoss_eq_largestRealRoot`,
  `Papers.arxiv_2506_16253.bellmanParetoFrontier_eq_image`.
- `Papers.arxiv_2506_16253.algoStateStep`, `Papers.arxiv_2506_16253.algoOddsSeq`,
  `Papers.arxiv_2506_16253.algoBookmakerStrategy`,
  `Papers.arxiv_2506_16253.optimal_bookmaking_algorithm`.
- `Papers.arxiv_2506_16253.optimalBookmakingLoss_eq_largestRealRoot`,
  `Papers.arxiv_2506_16253.optimalBookmakingLoss_two`,
  `Papers.arxiv_2506_16253.optimalBookmakingLoss_three`,
  `Papers.arxiv_2506_16253.regret`, `Papers.arxiv_2506_16253.tendsto_regret_div_sqrt`,
  `Papers.arxiv_2506_16253.optimalBookmakingLoss_mul_le`,
  `Papers.arxiv_2506_16253.tendsto_regret_div_sqrt_outcomes_atTop`,
  `Papers.arxiv_2506_16253.lower_bound_on_redundancy_counterexample`.

## Source correspondence

Source file: `main.tex` (`arXiv:2506.16253v1`)

- Section 1 (`\label{sec:introduction}`, fairness overround), Section 3.
- Section 4.2–4.3, Appendix D.2.

## Formalization Notes

In Appendix D.2 (`main.tex`, lines 2866–2868,
display `(D.13)`), the proof of Remark 2 claims $\exists m \in \mathbb{N}_+,\, \forall K \in
\mathbb{N}_+,\, \beta_{m\widehat{T}, K} \ge \sqrt{K}$, which fails for every $\widehat{T}, m \ge 1$
at $K = 1$ ($\beta_{m\widehat{T},1} = 0 < 1$) and $K = 2$ ($\beta_{m\widehat{T},2} = 1 < \sqrt{2}$);
see `lower_bound_on_redundancy_counterexample`. Remark 2 itself holds unconditionally via
$R_{T,K} \ge K - 1$ (`regret_ge_sub_one`, `tendsto_regret_div_sqrt_outcomes_atTop`).
-/

public section

namespace Papers.arxiv_2506_16253

open Finset Filter Polynomial Topology
open scoped Asymptotics

/-! ### 1. Bellman-Pareto Frontier and Polynomial Root Characterization -/

private lemma eval_biasedDenomPoly_zero_eq_prod {K : ℕ} (s : Fin K → ℝ) (x : ℝ) :
    (biasedDenomPoly 0 s).eval x = ∏ k : Fin K, (x - s k) := by
  rw [eval_biasedDenomPoly_eq_denomVal, denomVal_zero_left, esp_self]
  refine prod_congr rfl fun k _ ↦ ?_
  simp [Pi.sub_apply, constVec_apply]

/-- For $K \ge 1$, $L^\star_{H,K}(s)$ is the largest real root (`IsLargestRealRoot`) of
$\mathcal{F}_{H,s}$ for every horizon $H \in \mathbb{N}$. -/
theorem isLargestRealRoot_biasedDenomPoly_opportunisticOptimalLoss {H K : ℕ} (hK : 1 ≤ K)
    (s : Fin K → ℝ) :
    IsLargestRealRoot (biasedDenomPoly H s) (opportunisticOptimalLoss H K s) := by
  rw [isLargestRealRoot_iff]
  cases H with
  | zero =>
    rw [← valueFunc_eq_opportunisticOptimalLoss hK 0 s, valueFunc_zero]
    simp_rw [eval_biasedDenomPoly_zero_eq_prod]
    obtain ⟨k₀, hk₀⟩ := exists_eq_valueFunc_zero hK s
    rw [valueFunc_zero] at hk₀
    refine ⟨prod_eq_zero (mem_univ k₀) (by rw [hk₀, sub_self]), fun x hx ↦ ?_⟩
    obtain ⟨k, _, hxk⟩ := prod_eq_zero_iff.mp hx
    rw [sub_eq_zero.mp hxk]
    exact le_csSup (Set.finite_range s).bddAbove ⟨k, rfl⟩
  | succ H =>
    have hH : 1 ≤ H + 1 := Nat.succ_pos H
    have hv := constVec_opportunisticOptimalLoss_sub_mem_bellmanParetoFrontier hH hK s
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [eval_biasedDenomPoly_eq_denomVal]
      exact denomVal_eq_zero_of_mem_bellmanParetoFrontier hH hv
    · by_contra! hlt
      have hvu : constVec K (opportunisticOptimalLoss (H + 1) K s) - s < constVec K x - s :=
        Pi.lt_def.mpr ⟨fun k ↦ by simp only [Pi.sub_apply, constVec_apply]; linarith,
          ⟨0, by omega⟩, by simp only [Pi.sub_apply, constVec_apply]; linarith⟩
      have hpos := denomVal_pos_of_mem_bellmanParetoFrontier_of_lt hH hv hvu
      rw [← eval_biasedDenomPoly_eq_denomVal] at hpos
      linarith

/-- **Polynomial characterization of $L^\star_{H,K}(s)$**: for $H \in \mathbb{N}$, $K \ge 1$,
and $s \in \mathbb{R}^K$, $L^\star_{H,K}(s) = \arg\max\mathrm{Roots}(\mathcal{F}_{H,s})$. -/
theorem opportunisticOptimalLoss_eq_largestRealRoot (H : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (s : Fin K → ℝ) :
    opportunisticOptimalLoss H K s = largestRealRoot (biasedDenomPoly H s) :=
  (isLargestRealRoot_biasedDenomPoly_opportunisticOptimalLoss hK s).largestRealRoot_eq.symm

/-- For $H \in \mathbb{N}$, $K \ge 1$, and any $L > L^\star_{H,K}(s)$,
$\mathcal{F}_{H,s}(L) > 0$. -/
theorem biasedDenomPoly_eval_pos_of_gt {H K : ℕ} (hK : 1 ≤ K) {s : Fin K → ℝ} {L : ℝ}
    (hL : opportunisticOptimalLoss H K s < L) :
    0 < (biasedDenomPoly H s).eval L := by
  cases H with
  | zero =>
    rw [eval_biasedDenomPoly_zero_eq_prod]
    rw [← valueFunc_eq_opportunisticOptimalLoss hK 0 s, valueFunc_zero] at hL
    refine prod_pos fun k _ ↦ sub_pos.mpr ?_
    exact (le_csSup (Set.finite_range s).bddAbove ⟨k, rfl⟩).trans_lt hL
  | succ H =>
    have hH : 1 ≤ H + 1 := Nat.succ_pos H
    have hv := constVec_opportunisticOptimalLoss_sub_mem_bellmanParetoFrontier hH hK s
    have hvu : constVec K (opportunisticOptimalLoss (H + 1) K s) - s < constVec K L - s :=
      Pi.lt_def.mpr ⟨fun k ↦ by simp only [Pi.sub_apply, constVec_apply]; linarith,
        ⟨0, by omega⟩, by simp only [Pi.sub_apply, constVec_apply]; linarith⟩
    rw [eval_biasedDenomPoly_eq_denomVal]
    exact denomVal_pos_of_mem_bellmanParetoFrontier_of_lt hH hv hvu

/-- Uniform translation of `opportunisticOptimalLoss` for $K \ge 1$. -/
theorem opportunisticOptimalLoss_add_constVec {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ)
    (c : ℝ) :
    opportunisticOptimalLoss H K (s + constVec K c) = opportunisticOptimalLoss H K s + c := by
  simp_rw [← valueFunc_eq_opportunisticOptimalLoss hK H]
  exact valueFunc_add_constVec hK H s c

/-- Characterization of $\min_{k \in [K]} s(k) = 0$ (`sInf (Set.range s) = 0`) for $K \ge 1$. -/
theorem sInf_range_eq_zero_iff {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) :
    sInf (Set.range s) = 0 ↔ (∀ k : Fin K, 0 ≤ s k) ∧ ∃ k : Fin K, s k = 0 := by
  obtain ⟨k₀, hk₀⟩ := exists_eq_sInf_range hK s
  refine ⟨fun h ↦ ⟨fun k ↦ h ▸ sInf_range_le s k, k₀, hk₀.symm.trans h⟩, ?_⟩
  rintro ⟨hle, k₁, hk₁⟩
  exact le_antisymm (hk₁ ▸ sInf_range_le s k₁)
    (le_csInf ⟨s ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩ (Set.forall_mem_range.mpr hle))

/-- Characterization of the Bellman-Pareto frontier: for $H, K \ge 1$,
$\mathfrak{P}_{H,K} = \{L^\star_{H,K}(s)\mathbf{1}_K - s \mid s \in \mathbb{R}^K,\
\min_{k \in [K]} s(k) = 0\}$. -/
theorem bellmanParetoFrontier_eq_image {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) :
    bellmanParetoFrontier H K =
      {v : Fin K → ℝ | ∃ s : Fin K → ℝ,
        sInf (Set.range s) = 0 ∧ v = constVec K (opportunisticOptimalLoss H K s) - s} := by
  ext v
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have h0 := opportunisticOptimalLoss_neg_eq_zero_of_mem_bellmanParetoFrontier hH hK hv
    set c : ℝ := sInf (Set.range (-v))
    let s : Fin K → ℝ := -v + constVec K (-c)
    have hs_min : sInf (Set.range s) = 0 := by
      rw [sInf_range_eq_zero_iff hK s]
      obtain ⟨k₀, hk₀⟩ := exists_eq_sInf_range hK (-v)
      refine ⟨fun k ↦ ?_, k₀, ?_⟩
      · simp only [s, Pi.add_apply, constVec_apply]; linarith [sInf_range_le (-v) k]
      · simp only [s, Pi.add_apply, constVec_apply]; linarith [hk₀]
    have hloss : opportunisticOptimalLoss H K s = -c := by
      rw [show s = -v + constVec K (-c) from rfl,
        opportunisticOptimalLoss_add_constVec hK H (-v) (-c), h0, zero_add]
    refine ⟨s, hs_min, ?_⟩
    ext k
    simp only [s, hloss, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, constVec_apply]
    ring
  · rintro ⟨s, _, rfl⟩
    exact constVec_opportunisticOptimalLoss_sub_mem_bellmanParetoFrontier hH hK s

/-- Equivalent coordinate-minimum form of `bellmanParetoFrontier_eq_image`. -/
theorem mem_bellmanParetoFrontier_iff_exists_min_eq_zero {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {v : Fin K → ℝ} :
    v ∈ bellmanParetoFrontier H K ↔
      ∃ s : Fin K → ℝ,
        ((∀ k : Fin K, 0 ≤ s k) ∧ ∃ k : Fin K, s k = 0) ∧
          v = constVec K (opportunisticOptimalLoss H K s) - s := by
  rw [bellmanParetoFrontier_eq_image hH hK]
  exact exists_congr fun s ↦ and_congr_left fun _ ↦ sInf_range_eq_zero_iff hK s

/-! ### 2. Forward Optimal Opportunistic Bookmaking Algorithm -/

/-- When `c · 1_K` has nonzero reduced denominator polynomial $\mathcal{D}_{H-1,K-1}$,
`normalizedOdds H (constVec K c)` is the uniform vector $\frac{1}{K}\mathbf{1}_K$. -/
theorem normalizedOdds_constVec {H K : ℕ} (hK : 1 ≤ K) {c : ℝ}
    (hne : denomVal (H - 1) (K - 1) (constVec (K - 1) c) ≠ 0) :
    normalizedOdds H (constVec K c) = constVec K (K : ℝ)⁻¹ := by
  ext k
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [normalizedOdds_apply, deleteAt_constVec]
  simp only [deleteAt_constVec, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    constVec_apply]
  field_simp [hne, hK0]

/-- Whenever `v ∈ bellmanParetoFrontier (H + 1) K`, every coordinate of `r = denomVal H (K - 1) ∘
deleteAt v` is nonnegative, so `r / ‖r‖₁ = normalizedOdds (H + 1) v`. -/
theorem normalizedOdds_eq_div_sum_abs_of_nonneg {H K : ℕ} (v : Fin K → ℝ)
    (hnn : ∀ k : Fin K, 0 ≤ denomVal (H - 1) (K - 1) (deleteAt v k)) (k : Fin K) :
    denomVal (H - 1) (K - 1) (deleteAt v k) /
        ∑ j : Fin K, |denomVal (H - 1) (K - 1) (deleteAt v j)| =
      normalizedOdds H v k := by
  rw [normalizedOdds_apply]
  congr 1
  exact sum_congr rfl fun j _ ↦ abs_of_nonneg (hnn j)

/-- One forward state-and-loss update step of the exact optimal bookmaking algorithm: updates
$s \gets s + q \oslash r$, and if $q \notin \mathcal{E}_K$ recomputes
$L \gets \arg\max\mathrm{Roots}(\mathcal{F}_{H, s})$. -/
noncomputable def algoStateStep (H : ℕ) {K : ℕ} (s : Fin K → ℝ) (L : ℝ) (r q : Fin K → ℝ) :
    (Fin K → ℝ) × ℝ :=
  (s + vecDiv q r,
    @ite _ (q ∈ stdBasis K) (Classical.propDecidable _)
      L (largestRealRoot (biasedDenomPoly H (s + vecDiv q r))))

@[simp]
theorem algoStateStep_fst (H : ℕ) {K : ℕ} (s : Fin K → ℝ) (L : ℝ) (r q : Fin K → ℝ) :
    (algoStateStep H s L r q).1 = s + vecDiv q r := by rfl

theorem algoStateStep_snd_of_mem (H : ℕ) {K : ℕ} (s : Fin K → ℝ) (L : ℝ) (r q : Fin K → ℝ)
    (hq : q ∈ stdBasis K) : (algoStateStep H s L r q).2 = L := by
  dsimp only [algoStateStep]
  split_ifs
  rfl

theorem algoStateStep_snd_of_not_mem (H : ℕ) {K : ℕ} (s : Fin K → ℝ) (L : ℝ) (r q : Fin K → ℝ)
    (hq : q ∉ stdBasis K) :
    (algoStateStep H s L r q).2 = largestRealRoot (biasedDenomPoly H (s + vecDiv q r)) := by
  dsimp only [algoStateStep]
  split_ifs
  rfl

/-- Explicit forward execution trace of the exact optimal bookmaking algorithm, returning the
sequence of odds vectors `Fin (H + 1) → Fin K → ℝ` against bet sequence `q`. -/
noncomputable def algoOddsSeqFrom :
    (H : ℕ) → {K : ℕ} → (Fin K → ℝ) → ℝ → (Fin K → ℝ) → (Fin (H + 1) → Fin K → ℝ) →
      Fin (H + 1) → Fin K → ℝ
  | 0, _, _, _, r, _ => fun _ ↦ r
  | H + 1, K, s, L, r, q =>
      let st := algoStateStep (H + 1) s L r (q 0)
      let v' := constVec K st.2 - st.1
      let r' := normalizedOdds (H + 1) v'
      Fin.cons r (algoOddsSeqFrom H st.1 st.2 r' (Fin.tail q))

/-- Forward odds sequence produced by the exact optimal bookmaking algorithm starting from
$s = \mathbf{0}_K$, $L = \arg\max\mathrm{Roots}(\mathcal{P}_{T,K})$, and
$r_1 = \frac{1}{K}\mathbf{1}_K$ for $T \ge 1$. -/
noncomputable def algoOddsSeq (T : ℕ) (hT : 1 ≤ T) (K : ℕ) (q : Fin T → Fin K → ℝ)
    (t : Fin T) : Fin K → ℝ :=
  algoOddsSeqFrom (T - 1) (0 : Fin K → ℝ) (largestRealRoot (optimalCostPoly T K))
    (constVec K (K : ℝ)⁻¹) (fun i ↦ q (i.cast (Nat.sub_add_cancel hT)))
    (t.cast (Nat.sub_add_cancel hT).symm)

private lemma algoStep_invariant {H K : ℕ} (hK : 1 ≤ K) {s : Fin K → ℝ} {L : ℝ}
    (hL : L = opportunisticOptimalLoss (H + 2) K s) (q : Fin K → ℝ) :
    let r := normalizedOdds (H + 2) (constVec K L - s)
    let st := algoStateStep (H + 1) s L r q
    r = nashOptimalAction (H + 2) (Nat.succ_pos (H + 1)) hK s ∧
      r ∈ openSimplex K ∧
      st.2 = opportunisticOptimalLoss (H + 1) K st.1 ∧
      normalizedOdds (H + 1) (constVec K st.2 - st.1) =
        nashOptimalAction (H + 1) (Nat.succ_pos H) hK st.1 := by
  have hH2 : 1 ≤ H + 2 := Nat.succ_pos (H + 1)
  have hH1 : 1 ≤ H + 1 := Nat.succ_pos H
  have hv : constVec K L - s ∈ bellmanParetoFrontier (H + 2) K := by
    rw [hL]; exact constVec_opportunisticOptimalLoss_sub_mem_bellmanParetoFrontier hH2 hK s
  have hD0 : denomVal (H + 2) K (constVec K L - s) = 0 :=
    denomVal_eq_zero_of_mem_bellmanParetoFrontier hH2 hv
  have hr_opt : normalizedOdds (H + 2) (constVec K L - s) =
      optimalOdds (H + 2) (constVec K L - s) :=
    normalizedOdds_eq_optimalOdds hH2 hD0
  have hr_nash :
      normalizedOdds (H + 2) (constVec K L - s) = nashOptimalAction (H + 2) hH2 hK s := by
    rw [hr_opt, hL, ← valueFunc_eq_opportunisticOptimalLoss hK (H + 2) s,
      nashOptimalAction_eq_optimalOdds hH2 hK s]
  have hr_mem : normalizedOdds (H + 2) (constVec K L - s) ∈ openSimplex K := by
    rw [hr_nash]; exact nashOptimalAction_mem_openSimplex hH2 hK s
  have hL'_eq : (algoStateStep (H + 1) s L
      (normalizedOdds (H + 2) (constVec K L - s)) q).2 =
      opportunisticOptimalLoss (H + 1) K (s + vecDiv q
        (normalizedOdds (H + 2) (constVec K L - s))) := by
    by_cases hq : q ∈ stdBasis K
    · rw [algoStateStep_snd_of_mem _ _ _ _ _ hq, hr_nash, hL,
        ← valueFunc_eq_opportunisticOptimalLoss hK (H + 2) s,
        ← valueFunc_eq_opportunisticOptimalLoss hK (H + 1) _]
      exact (valueFunc_add_vecDiv_nashOptimalAction hH2 hK s (isDecisiveAction_iff.mpr hq)).symm
    · rw [algoStateStep_snd_of_not_mem _ _ _ _ _ hq]
      exact (opportunisticOptimalLoss_eq_largestRealRoot (H + 1) hK _).symm
  refine ⟨hr_nash, hr_mem, hL'_eq, ?_⟩
  rw [algoStateStep_fst, hL'_eq]
  have hv' := constVec_opportunisticOptimalLoss_sub_mem_bellmanParetoFrontier hH1 hK
    (s + vecDiv q (normalizedOdds (H + 2) (constVec K L - s)))
  rw [normalizedOdds_eq_optimalOdds hH1 (denomVal_eq_zero_of_mem_bellmanParetoFrontier hH1 hv'),
    ← valueFunc_eq_opportunisticOptimalLoss hK (H + 1) _, nashOptimalAction_eq_optimalOdds hH1 hK _]

private noncomputable def algoAuxStrategy :
    (H : ℕ) → {K : ℕ} → (hK : 1 ≤ K) → (s : Fin K → ℝ) → (L : ℝ) →
      L = opportunisticOptimalLoss (H + 1) K s → BookmakerStrategy K (H + 1)
  | 0, _, hK, s, L, hL =>
      let hv : constVec _ L - s ∈ bellmanParetoFrontier 1 _ := by
        rw [hL]; exact constVec_opportunisticOptimalLoss_sub_mem_bellmanParetoFrontier le_rfl hK s
      let hr : normalizedOdds 1 (constVec _ L - s) ∈ openSimplex _ := by
        rw [normalizedOdds_eq_optimalOdds le_rfl
          (denomVal_eq_zero_of_mem_bellmanParetoFrontier le_rfl hv)]
        exact optimalOdds_mem_openSimplex_of_mem_bellmanParetoFrontier le_rfl hK hv
      .cons (normalizedOdds 1 (constVec _ L - s)) hr (fun _ ↦ .nil)
  | H + 1, _, hK, s, L, hL =>
      let r := normalizedOdds (H + 2) (constVec _ L - s)
      let hr : r ∈ openSimplex _ := (algoStep_invariant hK hL 0).2.1
      .cons r hr fun q ↦
        let st := algoStateStep (H + 1) s L r q
        algoAuxStrategy H hK st.1 st.2 (algoStep_invariant hK hL q).2.2.1

private lemma algoAuxStrategy_eq_nashOptimalStrategy (H : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (s : Fin K → ℝ) (L : ℝ) (hL : L = opportunisticOptimalLoss (H + 1) K s) :
    algoAuxStrategy H hK s L hL = nashOptimalStrategy (H + 1) hK s := by
  induction H generalizing s L with
  | zero =>
    rw [algoAuxStrategy, nashOptimalStrategy_succ]
    have hv : constVec K L - s ∈ bellmanParetoFrontier 1 K := by
      rw [hL]; exact constVec_opportunisticOptimalLoss_sub_mem_bellmanParetoFrontier le_rfl hK s
    have hr_eq : normalizedOdds 1 (constVec K L - s) =
        nashOptimalAction 1 (Nat.succ_pos 0) hK s := by
      rw [normalizedOdds_eq_optimalOdds le_rfl
          (denomVal_eq_zero_of_mem_bellmanParetoFrontier le_rfl hv),
        hL, ← valueFunc_eq_opportunisticOptimalLoss hK 1 s,
        nashOptimalAction_eq_optimalOdds le_rfl hK s]
    congr 1; funext _; rw [nashOptimalStrategy_zero]
  | succ H ih =>
    rw [algoAuxStrategy, nashOptimalStrategy_succ]
    have hinv := fun q ↦ algoStep_invariant hK hL q
    have hr_eq := (hinv 0).1
    congr 1
    funext q
    rw [ih _ _ (hinv q).2.2.1, ← hr_eq]
    rfl

private lemma oddsSeq_algoAuxStrategy_eq_algoOddsSeqFrom (H : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (s : Fin K → ℝ) (L : ℝ) (hL : L = opportunisticOptimalLoss (H + 1) K s)
    (q : Fin (H + 1) → Fin K → ℝ) :
    oddsSeq (algoAuxStrategy H hK s L hL) q =
      algoOddsSeqFrom H s L (normalizedOdds (H + 1) (constVec K L - s)) q := by
  induction H generalizing s L with
  | zero =>
    ext t k
    rw [Fin.eq_zero t]
    simp [algoAuxStrategy, algoOddsSeqFrom]
  | succ H ih =>
    ext t k
    refine Fin.cases (by simp [algoAuxStrategy, algoOddsSeqFrom]) (fun i ↦ ?_) t
    rw [algoAuxStrategy, algoOddsSeqFrom, oddsSeq_cons_succ, Fin.cons_succ]
    exact congrFun (congrFun (ih _ _ (algoStep_invariant hK hL (q 0)).2.2.1 (Fin.tail q)) i) k

/-- Stateful root-based bookmaking algorithm realized as a valid `BookmakerStrategy K T` for
`1 ≤ T` and `1 ≤ K`. -/
noncomputable def algoBookmakerStrategy : (T : ℕ) → (1 ≤ T) → {K : ℕ} → (1 ≤ K) →
    BookmakerStrategy K T
  | 0, hT, _, _ => absurd hT (by omega)
  | H + 1, _, _, hK =>
      algoAuxStrategy H hK 0 (largestRealRoot (optimalCostPoly (H + 1) _))
        (by rw [← biasedDenomPoly_zero_eq_optimalCostPoly,
          ← opportunisticOptimalLoss_eq_largestRealRoot (H + 1) hK 0])

/-- At initial state $s = \mathbf{0}_K$, `algoBookmakerStrategy T hT hK` plays
`constVec K (K : ℝ)⁻¹` in round $1$ and coincides with `nashOptimalStrategy T hK 0`. -/
theorem algoBookmakerStrategy_eq_nashOptimalStrategy (T : ℕ) (hT : 1 ≤ T) {K : ℕ} (hK : 1 ≤ K) :
    algoBookmakerStrategy T hT hK = nashOptimalStrategy T hK 0 := by
  cases T with
  | zero => omega
  | succ H =>
    exact algoAuxStrategy_eq_nashOptimalStrategy H hK (0 : Fin K → ℝ)
      (largestRealRoot (optimalCostPoly (H + 1) K)) (by
        rw [← biasedDenomPoly_zero_eq_optimalCostPoly,
          ← opportunisticOptimalLoss_eq_largestRealRoot (H + 1) hK 0])

/-- Exact step-by-step equivalence between `oddsSeq (algoBookmakerStrategy T hT hK) q` and the
imperative forward trace `algoOddsSeq T hT K q`. -/
theorem oddsSeq_algoBookmakerStrategy_eq_algoOddsSeq (T : ℕ) (hT : 1 ≤ T) {K : ℕ} (hK : 1 ≤ K)
    (q : Fin T → Fin K → ℝ) :
    oddsSeq (algoBookmakerStrategy T hT hK) q = algoOddsSeq T hT K q := by
  cases T with
  | zero => omega
  | succ H =>
    have hloss : largestRealRoot (optimalCostPoly (H + 1) K) =
        opportunisticOptimalLoss (H + 1) K (0 : Fin K → ℝ) := by
      rw [← biasedDenomPoly_zero_eq_optimalCostPoly,
        ← opportunisticOptimalLoss_eq_largestRealRoot (H + 1) hK 0]
    have h0_mem : constVec K (opportunisticOptimalLoss (H + 1) K 0) - 0 ∈
        bellmanParetoFrontier (H + 1) K :=
      constVec_opportunisticOptimalLoss_sub_mem_bellmanParetoFrontier (Nat.succ_pos H) hK 0
    have hD_pos : denomVal H (K - 1)
        (constVec (K - 1) (largestRealRoot (optimalCostPoly (H + 1) K))) ≠ 0 := by
      have hk₀ : Fin K := ⟨0, by omega⟩
      have hpos := denomVal_sub_one_deleteAt_pos_of_mem_bellmanParetoFrontier
        (Nat.succ_pos H) h0_mem hk₀
      rw [sub_zero, deleteAt_constVec, Nat.succ_sub_one, ← hloss] at hpos
      exact hpos.ne'
    have hr1 : normalizedOdds (H + 1)
        (constVec K (largestRealRoot (optimalCostPoly (H + 1) K)) - 0) =
        constVec K (K : ℝ)⁻¹ := by
      rw [sub_zero]
      exact normalizedOdds_constVec hK (by simpa using hD_pos)
    have haux := oddsSeq_algoAuxStrategy_eq_algoOddsSeqFrom H hK (0 : Fin K → ℝ)
      (largestRealRoot (optimalCostPoly (H + 1) K)) hloss q
    rw [hr1] at haux
    ext t k
    rw [algoBookmakerStrategy, haux]
    rfl

/-- Optimal opportunistic bookmaking characterization: for $H \ge 1, K \ge 1, s \in \mathbb{R}^K$,
(1) $L^\star_{H,K}(s) = \arg\max\mathrm{Roots}(\mathcal{F}_{H,s})$;
(2) the optimal action satisfies $r^\star(k) =
\frac{\mathcal{D}_{H-1,K-1}(v^{\setminus k})}{\mathcal{D}_{H-1,K}(v)}$ for
$v = L^\star_{H,K}(s)\mathbf{1}_K - s$;
(3) `algoBookmakerStrategy` (outputting `algoOddsSeq`) equals `nashOptimalStrategy`,
achieves worst-case loss $L^\star_{H,K}$ globally, and from any state `s`
with remaining horizon `H` ($1 \le H$) achieves `opportunisticOptimalLoss H K s`. -/
theorem optimal_bookmaking_algorithm {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (s : Fin K → ℝ) :
    opportunisticOptimalLoss H K s = largestRealRoot (biasedDenomPoly H s) ∧
      nashOptimalAction H hH hK s =
        optimalOdds H (constVec K (opportunisticOptimalLoss H K s) - s) ∧
      strategyLoss 0 (algoBookmakerStrategy H hH hK) = optimalBookmakingLoss H K ∧
      ∃ (Ψs : BookmakerStrategy K H),
        Ψs = nashOptimalStrategy H hK s ∧
        strategyLoss s Ψs = opportunisticOptimalLoss H K s := by
  refine ⟨opportunisticOptimalLoss_eq_largestRealRoot H hK s, ?_, ?_,
    nashOptimalStrategy H hK s, rfl,
    strategyLoss_nashOptimalStrategy_eq_opportunisticOptimalLoss H hK s⟩
  · rw [← valueFunc_eq_opportunisticOptimalLoss hK H s, nashOptimalAction_eq_optimalOdds hH hK s]
  · rw [algoBookmakerStrategy_eq_nashOptimalStrategy H hH hK, optimalBookmakingLoss_def]
    exact strategyLoss_nashOptimalStrategy_eq_opportunisticOptimalLoss H hK 0

/-! ### 3. The Optimal Bookmaking Loss, Small-$K$ Exact Formulas, and Fairness (Theorem A) -/

/-- For all $T \in \mathbb{N}$ and $K \ge 1$,
$L^\star_{T,K} = \arg\max\mathrm{Roots}(\mathcal{P}_{T,K})$. -/
theorem optimalBookmakingLoss_eq_largestRealRoot (T : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    optimalBookmakingLoss T K = largestRealRoot (optimalCostPoly T K) := by
  rw [optimalBookmakingLoss_def, opportunisticOptimalLoss_eq_largestRealRoot T hK 0,
    biasedDenomPoly_zero_eq_optimalCostPoly]

/-- Closed-form binary optimal bookmaking loss $L^\star_{T,2} = T + \sqrt{T}$. -/
theorem optimalBookmakingLoss_two (T : ℕ) :
    optimalBookmakingLoss T 2 = (T : ℝ) + Real.sqrt (T : ℝ) := by
  rw [optimalBookmakingLoss_eq_largestRealRoot T (by omega), largestRealRoot_optimalCostPoly_two]

/-- Closed-form ternary optimal bookmaking loss
$L^\star_{T,3} = T + 2\sqrt{T}\cos(\frac{1}{3}\arccos(T^{-1/2}))$ for $T \ge 1$. -/
theorem optimalBookmakingLoss_three {T : ℕ} (hT : 1 ≤ T) :
    optimalBookmakingLoss T 3 = (T : ℝ) + 2 * Real.sqrt (T : ℝ) *
      Real.cos ((1 / 3 : ℝ) * Real.arccos ((T : ℝ) ^ (-(1 : ℝ) / 2))) := by
  rw [optimalBookmakingLoss_eq_largestRealRoot T (by omega),
    largestRealRoot_optimalCostPoly_three hT]

/-- The online bookmaking regret $R_{T,K} = L^\star_{T,K} - T$. -/
noncomputable def regret (T K : ℕ) : ℝ := optimalBookmakingLoss T K - (T : ℝ)

theorem regret_def (T K : ℕ) : regret T K = optimalBookmakingLoss T K - (T : ℝ) := by rfl

/-- Regret decomposition $L^\star_{T,K} = T + R_{T,K}$. -/
theorem optimalBookmakingLoss_eq_add_regret (T K : ℕ) :
    optimalBookmakingLoss T K = (T : ℝ) + regret T K := by
  rw [regret_def]; ring

/-- Nonnegativity of regret $R_{T,K} \ge 0$ for $K \ge 1$. -/
theorem regret_nonneg (T : ℕ) {K : ℕ} (hK : 1 ≤ K) : 0 ≤ regret T K := by
  rw [regret_def, ← valueFunc_zero_vec_eq_optimalBookmakingLoss hK T]
  have h := sSup_range_add_le_valueFunc hK T (0 : Fin K → ℝ)
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have h0 : sSup (Set.range (0 : Fin K → ℝ)) = 0 := by
    change sSup (Set.range fun _ : Fin K ↦ (0 : ℝ)) = 0
    rw [Set.range_const, csSup_singleton]
  linarith

/-- Binary regret formula $R_{T,2} = \sqrt{T}$. -/
@[simp]
theorem regret_two (T : ℕ) : regret T 2 = Real.sqrt (T : ℝ) := by
  rw [regret_def, optimalBookmakingLoss_two]; ring

/-- Ternary normalized regret limit $\lim_{T \to \infty} R_{T,3}/\sqrt{T} = \sqrt{3}$. -/
theorem tendsto_regret_div_sqrt_three :
    Tendsto (fun T : ℕ ↦ regret T 3 / Real.sqrt (T : ℝ)) atTop (nhds (Real.sqrt 3)) := by
  simpa only [regret_def, optimalBookmakingLoss_eq_largestRealRoot _ (by omega : 1 ≤ 3)] using
    tendsto_regret_three_div_sqrt

/-- Overround profitability equivalence: after collecting $T$ money units and paying worst-case
loss $\frac{1}{\Gamma} L^\star_{T,K}$, net bookmaker profit is positive iff
$\Gamma > L^\star_{T,K}/T$ (for $\Gamma > 0, T \ge 1$). -/
theorem overround_positive_profit_iff {T K : ℕ} (hT : 1 ≤ T) {Γ : ℝ} (hΓ : 0 < Γ) :
    0 < (T : ℝ) - (1 / Γ) * optimalBookmakingLoss T K ↔
      optimalBookmakingLoss T K / (T : ℝ) < Γ := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [sub_pos, one_div, inv_mul_lt_iff₀ hΓ, div_lt_iff₀ hT_pos]

/-! ### 4. Asymptotic Regret Factor, Subadditivity, and Outcome Divergence -/

/-- Asymptotic regret factor: for every fixed $K \ge 1$,
$\lim_{T \to \infty} \frac{R_{T,K}}{\sqrt{T}} = \beta_K = \arg\max\mathrm{Roots}(\mathrm{He}_K)$,
where $\mathrm{He}_K(x) = (-1)^K \frac{1}{\varphi(x)} \frac{\mathrm{d}^K}{\mathrm{d}x^K}
\varphi(x)$ is the $K$-th probabilists' Hermite polynomial. -/
theorem tendsto_regret_div_sqrt {K : ℕ} (hK : 1 ≤ K) :
    Tendsto (fun T : ℕ ↦ regret T K / Real.sqrt (T : ℝ)) atTop (nhds (hermiteLargestRoot K)) := by
  simpa only [regret_def, optimalBookmakingLoss_eq_largestRealRoot _ hK] using
    tendsto_largestRealRoot_optimalCostPoly_sub_div_sqrt hK

/-- Asymptotic vanishing of average excess overround $\lim_{T \to \infty} L^\star_{T,K} / T = 1$. -/
theorem tendsto_optimalBookmakingLoss_div_atTop_one {K : ℕ} (hK : 1 ≤ K) :
    Tendsto (fun T : ℕ ↦ optimalBookmakingLoss T K / (T : ℝ)) atTop (nhds 1) := by
  have hpow : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-(1 : ℝ) / 2)) atTop (nhds 0) := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring]
    exact (by simpa only [neg_neg] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2) :
      Tendsto (fun x : ℝ ↦ x ^ (-((1 : ℝ) / 2))) atTop (nhds 0)).comp
        tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun T : ℕ ↦ (regret T K / Real.sqrt (T : ℝ)) *
      ((T : ℝ) ^ (-(1 : ℝ) / 2))) atTop (nhds (hermiteLargestRoot K * 0)) :=
    (tendsto_regret_div_sqrt hK).mul hpow
  rw [mul_zero] at h1
  have h2 := tendsto_const_nhds (x := (1 : ℝ)) |>.add h1
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqrt : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  rw [optimalBookmakingLoss_eq_add_regret, add_div, div_self hT_pos.ne']
  congr 1
  rw [Real.sqrt_eq_rpow, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hT_pos.le,
    div_eq_mul_inv, mul_assoc, ← mul_inv, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt hT_pos.le,
    div_eq_mul_inv]

/-- For every fixed $K \ge 1$ and any fair-overround threshold $\Gamma > 1$, there exists a
horizon $T \ge 1$ guaranteeing positive profit with overround $\Gamma$. -/
theorem exists_horizon_overround_lt {K : ℕ} (hK : 1 ≤ K) {Γ : ℝ} (hΓ : 1 < Γ) :
    ∃ T : ℕ, 1 ≤ T ∧ optimalBookmakingLoss T K / (T : ℝ) < Γ ∧
      0 < (T : ℝ) - (1 / Γ) * optimalBookmakingLoss T K := by
  have h_ev := (tendsto_optimalBookmakingLoss_div_atTop_one hK).eventually (eventually_lt_nhds hΓ)
  obtain ⟨T, hT, hlt⟩ := ((eventually_ge_atTop 1).and h_ev).exists
  exact ⟨T, hT, hlt, (overround_positive_profit_iff hT (zero_lt_one.trans hΓ)).mpr hlt⟩

private lemma valueFunc_add_le_add_zero {K : ℕ} (hK : 1 ≤ K) (a b : ℕ) (s : Fin K → ℝ) :
    valueFunc (a + b) K s ≤ valueFunc a K s + valueFunc b K 0 := by
  induction a generalizing s with
  | zero =>
    rw [Nat.zero_add, valueFunc_zero]
    have hle : s ≤ (0 : Fin K → ℝ) + constVec K (sSup (Set.range s)) := fun k ↦ by
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, constVec_apply]
      exact le_csSup (Set.finite_range s).bddAbove ⟨k, rfl⟩
    calc valueFunc b K s
        ≤ valueFunc b K ((0 : Fin K → ℝ) + constVec K (sSup (Set.range s))) :=
          valueFunc_mono hle
      _ = sSup (Set.range s) + valueFunc b K 0 := by
          rw [valueFunc_add_constVec hK b 0 _]; ring
  | succ a ih =>
    rw [Nat.succ_add]
    let r := nashOptimalAction (a + 1) (Nat.succ_pos a) hK s
    have hr := nashOptimalAction_mem_openSimplex (Nat.succ_pos a) hK s
    refine (valueFunc_succ_le_stepWorstCaseLoss hK (a + b) s hr).trans ?_
    rw [stepWorstCaseLoss_def]
    refine csSup_le ⟨_, constVec K (K : ℝ)⁻¹, constVec_inv_mem_simplex hK, rfl⟩
      (Set.forall_mem_image.mpr fun q hq ↦ ?_)
    calc valueFunc (a + b) K (s + vecDiv q r)
        ≤ valueFunc a K (s + vecDiv q r) + valueFunc b K 0 := ih _
      _ ≤ stepWorstCaseLoss (valueFunc a K) s r + valueFunc b K 0 := by
          linarith [le_stepWorstCaseLoss_valueFunc hK a s hr hq]
      _ = valueFunc (a + 1) K s + valueFunc b K 0 := by
          have hstep := stepWorstCaseLoss_nashOptimalAction (Nat.succ_pos a) hK s
          rw [Nat.succ_sub_one] at hstep
          dsimp only [r]
          rw [hstep]

/-- Subadditivity of optimal bookmaking loss: for all $T, m \in \mathbb{N}$ and $K \ge 1$,
$L^\star_{mT, K} \le m \cdot L^\star_{T, K}$. -/
theorem optimalBookmakingLoss_mul_le (T K m : ℕ) (hK : 1 ≤ K) :
    optimalBookmakingLoss (m * T) K ≤ (m : ℝ) * optimalBookmakingLoss T K := by
  simp_rw [← valueFunc_zero_vec_eq_optimalBookmakingLoss hK]
  induction m with
  | zero =>
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    rw [Nat.zero_mul, Nat.cast_zero, zero_mul, valueFunc_zero]
    change sSup (Set.range fun _ : Fin K ↦ (0 : ℝ)) ≤ 0
    rw [Set.range_const, csSup_singleton]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (valueFunc_add_le_add_zero hK (m * T) T 0).trans (by linarith)

private lemma valueFunc_mono_outcomes {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) (T : ℕ) :
    ∀ (s₁ : Fin K₁ → ℝ) (s₂ : Fin K₂ → ℝ), (∀ i : Fin K₁, s₁ i ≤ s₂ (Fin.castLE hK i)) →
      valueFunc T K₁ s₁ ≤ valueFunc T K₂ s₂ := by
  have hK₂ : 1 ≤ K₂ := hK₁.trans hK
  induction T with
  | zero =>
    intro s₁ s₂ hs
    rw [valueFunc_zero_le_iff hK₁]
    intro i
    exact (hs i).trans (le_valueFunc_zero s₂ (Fin.castLE hK i))
  | succ T ih =>
    intro s₁ s₂ hs
    obtain ⟨r₂, hr₂Z, hr₂_eq⟩ := exists_mem_compactActionCorr_eq_valueFunc hK₂ T s₂
    have hr₂ := compactActionCorr_subset_openSimplex (Nat.succ_pos T) hK₂ s₂ hr₂Z
    have hr₂_pos := (mem_openSimplex_iff.mp hr₂).1
    let S : ℝ := ∑ i : Fin K₁, r₂ (Fin.castLE hK i)
    have hS_pos : 0 < S :=
      sum_pos (fun i _ ↦ hr₂_pos (Fin.castLE hK i)) ⟨⟨0, hK₁⟩, mem_univ _⟩
    have hS_le : S ≤ 1 := by
      have hmap : S = ∑ j ∈ (univ : Finset (Fin K₁)).map (Fin.castLEEmb hK), r₂ j := by
        simp [S]
      rw [hmap, ← (mem_openSimplex_iff.mp hr₂).2]
      exact sum_le_univ_sum_of_nonneg fun j ↦ (hr₂_pos j).le
    let r₁ : Fin K₁ → ℝ := fun i ↦ r₂ (Fin.castLE hK i) / S
    have hr₁ : r₁ ∈ openSimplex K₁ := by
      refine mem_openSimplex_iff.mpr ⟨fun i ↦ div_pos (hr₂_pos _) hS_pos, ?_⟩
      simp_rw [r₁, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hS_pos.ne'
    refine (valueFunc_succ_le_stepWorstCaseLoss hK₁ T s₁ hr₁).trans ?_
    rw [stepWorstCaseLoss_def]
    refine csSup_le ⟨_, constVec K₁ (K₁ : ℝ)⁻¹, constVec_inv_mem_simplex hK₁, rfl⟩
      (Set.forall_mem_image.mpr fun q₁ hq₁ ↦ ?_)
    let q₂ : Fin K₂ → ℝ := fun j ↦ if h : (j : ℕ) < K₁ then q₁ ⟨j, h⟩ else 0
    have hq₂ : q₂ ∈ simplex K₂ := by
      refine mem_simplex_iff.mpr ⟨fun j ↦ ?_, ?_⟩
      · dsimp only [q₂]; split_ifs with h
        · exact (mem_simplex_iff.mp hq₁).1 ⟨j, h⟩
        · exact le_rfl
      · have hq1_eq : ∑ i : Fin K₁, q₁ i =
            ∑ i : Fin K₁, (if h : (i : ℕ) < K₁ then q₁ ⟨i, h⟩ else 0) :=
          sum_congr rfl fun i _ ↦ by simp [i.isLt]
        have hsum : ∑ j : Fin K₂, q₂ j = ∑ i : Fin K₁, q₁ i := by
          dsimp only [q₂]
          rw [hq1_eq,
            Fin.sum_univ_eq_sum_range (fun j ↦ if h : j < K₁ then q₁ ⟨j, h⟩ else 0),
            Fin.sum_univ_eq_sum_range (fun j ↦ if h : j < K₁ then q₁ ⟨j, h⟩ else 0),
            ← Nat.add_sub_of_le hK, sum_range_add]
          have hhi : ∑ j ∈ range (K₂ - K₁),
              (if h : K₁ + j < K₁ then q₁ ⟨K₁ + j, h⟩ else 0) = 0 :=
            sum_eq_zero fun j _ ↦ by simp [show ¬ (K₁ + j < K₁) by omega]
          rw [hhi, add_zero]
        rw [hsum, (mem_simplex_iff.mp hq₁).2]
    have hcoord : ∀ i : Fin K₁,
        (s₁ + vecDiv q₁ r₁) i ≤ (s₂ + vecDiv q₂ r₂) (Fin.castLE hK i) := fun i ↦ by
      simp only [Pi.add_apply, vecDiv_apply, q₂, Fin.val_castLE, i.isLt, ↓reduceDIte, r₁]
      have hdiv_le : q₁ i / (r₂ (Fin.castLE hK i) / S) ≤ q₁ i / r₂ (Fin.castLE hK i) := by
        rw [div_div_eq_mul_div, mul_comm (q₁ i) S, mul_div_assoc]
        exact mul_le_of_le_one_left (div_nonneg ((mem_simplex_iff.mp hq₁).1 i)
          (hr₂_pos (Fin.castLE hK i)).le) hS_le
      linarith [hs i]
    calc valueFunc T K₁ (s₁ + vecDiv q₁ r₁)
        ≤ valueFunc T K₂ (s₂ + vecDiv q₂ r₂) := ih _ _ hcoord
      _ ≤ stepWorstCaseLoss (valueFunc T K₂) s₂ r₂ :=
          le_stepWorstCaseLoss_valueFunc hK₂ T s₂ hr₂ hq₂
      _ = valueFunc (T + 1) K₂ s₂ := hr₂_eq

/-- Outcome monotonicity of optimal bookmaking loss: for $1 \le K_1 \le K_2$ and any
$T \in \mathbb{N}$, $L^\star_{T, K_1} \le L^\star_{T, K_2}$. -/
theorem optimalBookmakingLoss_mono_outcomes {T K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) :
    optimalBookmakingLoss T K₁ ≤ optimalBookmakingLoss T K₂ := by
  have hK₂ : 1 ≤ K₂ := hK₁.trans hK
  rw [← valueFunc_zero_vec_eq_optimalBookmakingLoss hK₁ T,
    ← valueFunc_zero_vec_eq_optimalBookmakingLoss hK₂ T]
  exact valueFunc_mono_outcomes hK₁ hK T 0 0 fun _ ↦ le_rfl

/-- Exact linear-in-$K$ regret lower bound: for all $T \ge 1$ and $K \ge 1$,
$R_{T,K} \ge K - 1$. -/
theorem regret_ge_sub_one {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K) :
    (K : ℝ) - 1 ≤ regret T K := by
  obtain ⟨T', rfl⟩ := Nat.exists_eq_add_of_le' hT
  rw [regret_def, optimalBookmakingLoss_def, ← valueFunc_eq_opportunisticOptimalLoss hK (T' + 1) 0]
  obtain ⟨r_opt, hrZ, hr_eq⟩ := exists_mem_compactActionCorr_eq_valueFunc hK T' 0
  have hro := compactActionCorr_subset_openSimplex (Nat.succ_pos T') hK 0 hrZ
  have hr_pos := (mem_openSimplex_iff.mp hro).1
  have hr_sum := (mem_openSimplex_iff.mp hro).2
  have hex : ∃ k : Fin K, r_opt k ≤ (K : ℝ)⁻¹ := by
    by_contra! hgt
    have h1 : (1 : ℝ) < ∑ k : Fin K, r_opt k := by
      have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc (1 : ℝ) = ∑ _ : Fin K, (K : ℝ)⁻¹ := by simp [hK0]
        _ < ∑ k : Fin K, r_opt k := sum_lt_sum_of_nonempty ⟨⟨0, hK⟩, mem_univ _⟩ fun k _ ↦ hgt k
    linarith
  obtain ⟨k, hk⟩ := hex
  have hk_inv : (K : ℝ) ≤ 1 / r_opt k := by
    rw [le_div_iff₀ (hr_pos k)]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    calc (K : ℝ) * r_opt k ≤ (K : ℝ) * (K : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hk hK_pos.le
      _ = 1 := mul_inv_cancel₀ hK_pos.ne'
  have hstep : (T' : ℝ) + (K : ℝ) ≤ valueFunc T' K (0 + vecDiv (basisVec K k) r_opt) := by
    have hlo := sSup_range_add_le_valueFunc hK T' (0 + vecDiv (basisVec K k) r_opt)
    have hle_k : 1 / r_opt k ≤ sSup (Set.range (0 + vecDiv (basisVec K k) r_opt)) := by
      refine (le_csSup (Set.finite_range _).bddAbove ⟨k, rfl⟩).trans' ?_
      simp [Pi.add_apply, vecDiv_apply]
    linarith
  have hle_val : valueFunc T' K (0 + vecDiv (basisVec K k) r_opt) ≤ valueFunc (T' + 1) K 0 := by
    have := le_stepWorstCaseLoss_valueFunc hK T' (0 : Fin K → ℝ) hro (basisVec_mem_simplex K k)
    rwa [hr_eq] at this
  push_cast
  linarith

/-- Fixed-horizon divergence in $K$: for any fixed $T \ge 1$,
$\lim_{K \to \infty} \frac{R_{T,K}}{\sqrt{T}} = \infty$. -/
theorem tendsto_regret_div_sqrt_outcomes_atTop {T : ℕ} (hT : 1 ≤ T) :
    Tendsto (fun K : ℕ ↦ regret T K / Real.sqrt (T : ℝ)) atTop atTop := by
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hlim : Tendsto (fun K : ℕ ↦ ((K : ℝ) - 1) / Real.sqrt (T : ℝ)) atTop atTop := by
    have hsub := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    exact (hsub.atTop_div_const hsqrt_pos).congr fun K ↦ by ring
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with K hK
  exact div_le_div_of_nonneg_right (regret_ge_sub_one hT hK) hsqrt_pos.le

/-- Counterexample to the over-quantified intermediate asymptotic regret bound claiming
$\exists m \in \mathbb{N}_+,\, \forall K \in \mathbb{N}_+,\, \beta_{m\widehat{T}, K} \ge
\sqrt{K}$: for every $\widehat{T}, m \ge 1$, this fails both at $K = 1$
($\beta_{m\widehat{T},1} = 0 < 1$) and at $K = 2$ ($\beta_{m\widehat{T},2} = 1 < \sqrt{2}$). -/
theorem lower_bound_on_redundancy_counterexample {T_hat m : ℕ} (hT : 1 ≤ T_hat) (hm : 1 ≤ m) :
    regret (m * T_hat) 1 / Real.sqrt ((m * T_hat : ℕ) : ℝ) < Real.sqrt 1 ∧
      regret (m * T_hat) 2 / Real.sqrt ((m * T_hat : ℕ) : ℝ) < Real.sqrt 2 := by
  have hmT_pos : 0 < ((m * T_hat : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm hT)
  have hsqrt_pos : 0 < Real.sqrt ((m * T_hat : ℕ) : ℝ) := Real.sqrt_pos.mpr hmT_pos
  have h1 : regret (m * T_hat) 1 = 0 := by
    rw [regret_def, optimalBookmakingLoss_eq_largestRealRoot _ le_rfl,
      largestRealRoot_optimalCostPoly_one, sub_self]
  constructor
  · rw [h1, zero_div, Real.sqrt_one]; exact zero_lt_one
  · rw [regret_two, div_self hsqrt_pos.ne']
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)

end Papers.arxiv_2506_16253
