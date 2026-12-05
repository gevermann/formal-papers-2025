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

public import Papers.arxiv_2506_16253.AlgorithmComparison

import Mathlib.Topology.Order.IntermediateValue

/-!
# Repaired $\varepsilon$-Approximate Bookmaking Algorithm and $2\varepsilon$ Regret Bounds

This module formalizes the correctness and sharp regret bounds of the repaired approximate
root-finding bookmaking strategy (`remark:approximate_root_finding`,
`algo:oracle_optimal_bookmaking` in `arXiv:2506.16253v1`) under standard Lean axioms:

1. **Positivity and strict continuation decrease above the optimal loss**: for $1 \le K$ and any
   upper threshold $L > L^\star_{H+1,K}(s)$, `normalizedOdds (H + 1) (constVec K L - s)` lies in
   $\mathrm{Int}(\Delta^{K-1})$ (`normalizedOdds_mem_openSimplex_of_gt_loss`) and strictly reduces
   worst-case continuation value $\mathcal{V}_{H,K}(s + q \oslash r) < L$ for all
   $q \in \Delta^{K-1}$ (`valueFunc_add_vecDiv_normalizedOdds_lt`).
2. **Repaired Algorithm 3 and exact $2\varepsilon$-per-call / $2T\varepsilon$ guarantees**:
   querying $\mathbf{O}_\varepsilon(\mathcal{F}_{H, s + \varepsilon\mathbf{1}_K})$ without mutating
   the true committed-payout state $s$ yields valid interior odds at every round
   (`repairedOracleStrategy`, `oddsSeq_repairedOracleStrategy_eq`), incurs strictly less than
   $2\varepsilon$ additional worst-case loss per oracle call
   (`repairedOracleStrategy_worstCaseOutcomePayout_lt`,
   `repairedOracleAuxStrategy_nondecisive_subgame_bound`), and satisfies
   `strategyLoss 0 (repairedOracleStrategy ...) ≤ optimalBookmakingLoss T K + 2 * T * ε`
   (`repairedOracleStrategy_loss_le`).
3. **Joint non-vacuity witness**: non-degenerate instantiation on $T = 3, K = 3$, non-constant
   state $s = (0, 1, 2)$, and an explicit $\varepsilon$-approximate root oracle.

## Main declarations

- `Papers.arxiv_2506_16253.denomVal_sub_one_deleteAt_pos_of_gt_loss`,
  `Papers.arxiv_2506_16253.normalizedOdds_mem_openSimplex_of_gt_loss`,
  `Papers.arxiv_2506_16253.valueFunc_add_vecDiv_normalizedOdds_lt`.
- `Papers.arxiv_2506_16253.repairedOracleStep`,
  `Papers.arxiv_2506_16253.repairedOracleOddsSeq`,
  `Papers.arxiv_2506_16253.repairedOracleAuxStrategy`,
  `Papers.arxiv_2506_16253.repairedOracleStrategy`,
  `Papers.arxiv_2506_16253.oddsSeq_repairedOracleStrategy_eq`,
  `Papers.arxiv_2506_16253.repairedOracleCallCount`,
  `Papers.arxiv_2506_16253.repairedOracleAuxStrategy_nondecisive_subgame_bound`,
  `Papers.arxiv_2506_16253.repairedOracleStrategy_worstCaseOutcomePayout_lt`,
  `Papers.arxiv_2506_16253.repairedOracleStrategy_loss_le`.
- `Papers.arxiv_2506_16253.approximate_bookmaking_nonvacuity_witness`.

## Source correspondence

Source file: `main.tex` (arXiv:2506.16253v1): Section 3.2 and Appendix D.6.

## Formalization Notes

Printed Algorithm 3 (`main.tex:3233, 3245`) adds $\varepsilon\mathbf{1}_K$ directly to $s$ rather
than only in the oracle query argument $\mathcal{F}_{H, s + \varepsilon\mathbf{1}_K}$
(counterexamples in `AlgorithmComparison.lean`). Here `repairedOracleStep`, `repairedOracleOddsSeq`,
and `repairedOracleStrategy` separate the query shift $s + \varepsilon\mathbf{1}_K$ from the true
state $s$, restoring validity and the exact $2\varepsilon$-per-call and $2T\varepsilon$ regret
bounds.
-/

public section

namespace Papers.arxiv_2506_16253

open Finset Filter Polynomial Set

/-! ### 1. Positivity and Strict Continuation Improvement Above Optimal Loss -/

private lemma denomVal_deleteSet_mono_of_nonempty_pos {H K : ℕ} (hH : 1 ≤ H)
    {v : Fin K → ℝ}
    (hpos : ∀ (I : Finset (Fin K)), I.Nonempty → 0 < denomVal H (K - I.card) (deleteSet v I)) :
    ∀ (A : Finset (Fin K)) (w : Fin K → ℝ),
      v ≤ w → (∀ j ∉ A, w j = v j) → ∀ (S : Finset (Fin K)),
        denomVal H (K - S.card) (deleteSet v S) ≤ denomVal H (K - S.card) (deleteSet w S) := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro w _ hw_eq S
    have hweq : w = v := funext fun j ↦ hw_eq j (notMem_empty j)
    rw [hweq]
  | @insert k A hk ih =>
    intro w hvw hw_eq S
    let w' : Fin K → ℝ := Function.update w k (v k)
    have hvw' : v ≤ w' := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [w']
      · simp [w', hjk, hvw j]
    have hw'_eq : ∀ j ∉ A, w' j = v j := fun j hjA ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [w']
      · simp [w', hjk, hw_eq j (by simp [hjk, hjA])]
    by_cases hkS : k ∈ S
    · rw [(deleteSet_update_of_mem w hkS (v k)).symm]
      exact ih w' hvw' hw'_eq S
    · have hrec_w := denomVal_deleteSet_recurrence hH w S hkS
      have hrec_w' := denomVal_deleteSet_recurrence hH w' S hkS
      have hdel_ins : deleteSet w' (insert k S) = deleteSet w (insert k S) :=
        deleteSet_update_of_mem w (mem_insert_self k S) (v k)
      have hw'k : w' k = v k := Function.update_self k (v k) w
      rw [hw'k, hdel_ins] at hrec_w'
      have h1 := ih w' hvw' hw'_eq S
      have h2 := hpos (insert k S) (insert_nonempty k S)
      have h3 : denomVal H (K - (insert k S).card) (deleteSet v (insert k S)) ≤
          denomVal H (K - (insert k S).card) (deleteSet w (insert k S)) := by
        rw [← hdel_ins]; exact ih w' hvw' hw'_eq (insert k S)
      have hnonneg : 0 ≤ (w k - v k) *
          denomVal H (K - (insert k S).card) (deleteSet w (insert k S)) :=
        mul_nonneg (sub_nonneg.mpr (hvw k)) (le_trans h2.le h3)
      linarith

private lemma denomVal_sub_one_deleteSet_pos_of_mem_bpf {H K : ℕ} (hH : 1 ≤ H)
    {w : Fin K → ℝ} (hw : w ∈ bellmanParetoFrontier (H + 1) K) {I : Finset (Fin K)}
    (hI : I.Nonempty) :
    0 < denomVal H (K - I.card) (deleteSet w I) := by
  obtain ⟨k, hk⟩ := hI
  have hstep := stepResidualVec_optimalOdds_mem_bellmanParetoFrontier hH hw k
  rw [← deleteSet_stepResidualVec_of_mem w (optimalOdds (H + 1) w) hk]
  exact denomVal_deleteSet_pos_of_mem_bellmanParetoFrontier hH hstep ⟨k, hk⟩

/-- Whenever $L > L^\star_{H,K}(s)$ with $1 \le H, 1 \le K$, every coordinate
$\mathcal{D}_{H-1,K-1}((L\mathbf{1}_K - s)^{\setminus k})$ is strictly positive, so
`normalizedOdds H (constVec K L - s) ∈ openSimplex K`. -/
theorem denomVal_sub_one_deleteAt_pos_of_gt_loss {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (s : Fin K → ℝ) {L : ℝ} (hL : opportunisticOptimalLoss H K s < L) (k : Fin K) :
    0 < denomVal (H - 1) (K - 1) (deleteAt (constVec K L - s) k) := by
  have hw := constVec_opportunisticOptimalLoss_sub_mem_bellmanParetoFrontier hH hK s
  set w := constVec K (opportunisticOptimalLoss H K s) - s
  set v := constVec K L - s
  have hlt : w < v := Pi.lt_def.mpr
    ⟨fun j ↦ by simp only [w, v, Pi.sub_apply, constVec_apply]; linarith,
     ⟨0, by omega⟩, by simp only [w, v, Pi.sub_apply, constVec_apply]; linarith⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hH
  cases n with
  | zero =>
    rw [Nat.zero_add, Nat.sub_self, denomVal_zero_left]
    refine esp_pos le_rfl fun i ↦ ?_
    cases K with
    | zero => exact (Nat.not_lt_zero 0 hK).elim
    | succ K' =>
      rw [deleteAt_succ]
      exact (pos_of_mem_bellmanParetoFrontier le_rfl hw (k.succAbove i)).trans
        (by simp [w, v, Pi.sub_apply, constVec_apply, hL])
  | succ H' =>
    rw [show (H' + 1 + 1) - 1 = H' + 1 by omega]
    have hH' : 1 ≤ H' + 1 := Nat.succ_pos H'
    have hpos_w : ∀ I : Finset (Fin K), I.Nonempty →
        0 < denomVal (H' + 1) (K - I.card) (deleteSet w I) :=
      fun I hI ↦ denomVal_sub_one_deleteSet_pos_of_mem_bpf hH' hw hI
    have hmono := denomVal_deleteSet_mono_of_nonempty_pos hH' hpos_w univ v hlt.le
      (fun _ h ↦ (h (mem_univ _)).elim) {k}
    rw [denomVal_deleteSet_singleton, denomVal_deleteSet_singleton] at hmono
    exact (denomVal_sub_one_deleteAt_pos_of_mem_bellmanParetoFrontier (by omega : 1 ≤ H' + 2)
      hw k).trans_le (by simpa using hmono)

theorem normalizedOdds_mem_openSimplex_of_gt_loss {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (s : Fin K → ℝ) {L : ℝ} (hL : opportunisticOptimalLoss H K s < L) :
    normalizedOdds H (constVec K L - s) ∈ openSimplex K :=
  normalizedOdds_mem_openSimplex hK (denomVal_sub_one_deleteAt_pos_of_gt_loss hH hK s hL)

private lemma monic_poly_eval_Icc {P : ℝ[X]} {d : ℕ} (hM : P.Monic) (hdeg : P.natDegree = d)
    {t : ℝ} (ht2 : 2 ≤ t) (htB : 2 * ∑ m ∈ range d, |P.coeff m| ≤ t) :
    (1 / 2 : ℝ) * t ^ d ≤ P.eval t ∧ P.eval t ≤ (3 / 2 : ℝ) * t ^ d := by
  have heval : P.eval t = (∑ m ∈ range d, P.coeff m * t ^ m) + t ^ d := by
    rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq hdeg)), sum_range_succ,
      show P.coeff d = 1 by rw [← hdeg]; exact hM, one_mul]
  cases d with
  | zero =>
    simp only [range_zero, sum_empty, zero_add, pow_zero, mul_one] at heval ⊢
    rw [heval]; norm_num
  | succ d' =>
    have ht1 : 1 ≤ t := by linarith
    have ht0 : 0 ≤ t := by linarith
    have habs : |∑ m ∈ range (d' + 1), P.coeff m * t ^ m| ≤ (1 / 2 : ℝ) * t ^ (d' + 1) := by
      calc |∑ m ∈ range (d' + 1), P.coeff m * t ^ m|
          ≤ ∑ m ∈ range (d' + 1), |P.coeff m * t ^ m| := abs_sum_le_sum_abs _ _
        _ = ∑ m ∈ range (d' + 1), |P.coeff m| * t ^ m := by
            refine sum_congr rfl fun m _ ↦ by rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 m)]
        _ ≤ ∑ m ∈ range (d' + 1), |P.coeff m| * t ^ d' := sum_le_sum fun m hm ↦ by
            have hm' : m ≤ d' := Nat.lt_succ_iff.mp (mem_range.mp hm)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hm') (abs_nonneg _)
        _ = (∑ m ∈ range (d' + 1), |P.coeff m|) * t ^ d' := (sum_mul _ _ _).symm
        _ ≤ ((1 / 2 : ℝ) * t) * t ^ d' :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht0 d')
        _ = (1 / 2 : ℝ) * t ^ (d' + 1) := by rw [pow_succ]; ring
    rw [heval]
    have hab := abs_le.mp habs
    exact ⟨by linarith, by linarith⟩

private lemma deleteAt_constVec_sub {K : ℕ} (s : Fin K → ℝ) (t : ℝ) (j : Fin K) :
    deleteAt (constVec K t - s) j = constVec (K - 1) t - deleteAt s j := by
  cases K with
  | zero => exact j.elim0
  | succ K' => ext i; simp [deleteAt_succ, constVec_apply]

private lemma valueFunc_add_basisVec_div_normalizedOdds_lt {H K : ℕ} (hK : 1 ≤ K)
    (s : Fin K → ℝ) {L : ℝ} (hL : valueFunc (H + 1) K s < L) (k : Fin K) :
    valueFunc H K (s + vecDiv (basisVec K k) (normalizedOdds (H + 1) (constVec K L - s))) < L := by
  have hLo : opportunisticOptimalLoss (H + 1) K s < L := by
    rwa [← valueFunc_eq_opportunisticOptimalLoss hK (H + 1) s]
  let v := constVec K L - s
  let r := normalizedOdds (H + 1) v
  cases H with
  | zero =>
    have hlt_all : ∀ j : Fin K, j ≠ k → (s + vecDiv (basisVec K k) r) j < L := fun j hjk ↦ by
      simp only [Pi.add_apply, vecDiv_apply, basisVec_ne K hjk, zero_div, add_zero]
      have hsj := le_csSup (Set.finite_range s).bddAbove ⟨j, rfl⟩
      linarith [sSup_range_add_le_valueFunc hK 1 s]
    have hD1_pos : 0 < denomVal 1 K v := by
      rw [← eval_biasedDenomPoly_eq_denomVal]
      exact biasedDenomPoly_eval_pos_of_gt hK hLo
    have hD0_eq : denomVal 0 K (stepResidualVec v r k) = denomVal 1 K v :=
      denomVal_sub_one_stepResidualVec_normalizedOdds le_rfl
        (denomVal_sub_one_deleteAt_pos_of_gt_loss le_rfl hK s hLo k).ne'
    have hprod_pos : 0 < ∏ j : Fin K, stepResidualVec v r k j := by
      rwa [← esp_self, ← denomVal_zero_left, hD0_eq]
    have herase_pos : 0 < ∏ j ∈ univ.erase k, stepResidualVec v r k j := by
      refine prod_pos fun j hj ↦ ?_
      have hjk : j ≠ k := (mem_erase.mp hj).1
      rw [stepResidualVec_ne v r hjk]
      have hlt := hlt_all j hjk
      simp only [Pi.add_apply, vecDiv_apply, basisVec_ne K hjk, zero_div, add_zero] at hlt
      simp only [v, Pi.sub_apply, constVec_apply]
      linarith
    have huk_pos : 0 < stepResidualVec v r k k := by
      rw [← mul_prod_erase univ (stepResidualVec v r k) (mem_univ k)] at hprod_pos
      exact pos_of_mul_pos_left hprod_pos herase_pos.le
    rw [stepResidualVec_self] at huk_pos
    obtain ⟨m, hm⟩ := exists_eq_valueFunc_zero hK (s + vecDiv (basisVec K k) r)
    rw [hm]
    by_cases hmk : m = k
    · subst hmk; simp only [Pi.add_apply, vecDiv_apply, basisVec_self]
      have hvm : v m = L - s m := by simp [v]
      linarith
    · exact hlt_all m hmk
  | succ H' =>
    have hH1 : 1 ≤ H' + 1 := Nat.succ_pos H'
    let rfn : ℝ → Fin K → ℝ := fun t ↦ normalizedOdds (H' + 2) (constVec K t - s)
    let φ : ℝ → ℝ := fun t ↦ valueFunc (H' + 1) K (s + vecDiv (basisVec K k) (rfn t)) - t
    have hnonneg : ∀ t ∈ Set.Ici L,
        (∀ j : Fin K, 0 < denomVal (H' + 1) (K - 1) (deleteAt (constVec K t - s) j)) ∧
        0 < ∑ j : Fin K, denomVal (H' + 1) (K - 1) (deleteAt (constVec K t - s) j) := by
      intro t ht
      have ht_gt : opportunisticOptimalLoss (H' + 2) K s < t :=
        hLo.trans_le (Set.mem_Ici.mp ht)
      have hp := denomVal_sub_one_deleteAt_pos_of_gt_loss (by omega : 1 ≤ H' + 2) hK s ht_gt
      exact ⟨hp, sum_pos (fun j _ ↦ hp j) ⟨⟨0, hK⟩, mem_univ _⟩⟩
    have hφ_ne : ∀ t, L ≤ t → φ t ≠ 0 := fun t ht h0 ↦ by
      have ht_eq : valueFunc (H' + 1) K (s + vecDiv (basisVec K k) (rfn t)) = t := sub_eq_zero.mp h0
      have hv_t : stepResidualVec (constVec K t - s) (rfn t) k =
          constVec K (valueFunc (H' + 1) K (s + vecDiv (basisVec K k) (rfn t))) -
            (s + vecDiv (basisVec K k) (rfn t)) := by
        rw [ht_eq]
        ext i; simp only [stepResidualVec_apply, Pi.sub_apply, Pi.add_apply, vecDiv_apply,
          constVec_apply, basisVec_apply]
        split_ifs with h <;> simp [h]; ring
      have hmem_bpf : stepResidualVec (constVec K t - s) (rfn t) k ∈
          bellmanParetoFrontier (H' + 1) K := by
        rw [hv_t]
        exact constVec_valueFunc_sub_mem_bellmanParetoFrontier hH1 hK _
      have hD_zero : denomVal (H' + 1) K (stepResidualVec (constVec K t - s) (rfn t) k) = 0 :=
        denomVal_eq_zero_of_mem_bellmanParetoFrontier hH1 hmem_bpf
      have hD_step : denomVal (H' + 1) K (stepResidualVec (constVec K t - s) (rfn t) k) =
          denomVal (H' + 2) K (constVec K t - s) :=
        denomVal_sub_one_stepResidualVec_normalizedOdds (by omega : 1 ≤ H' + 2)
          ((hnonneg t ht).1 k).ne'
      have hD_pos : 0 < denomVal (H' + 2) K (constVec K t - s) := by
        rw [← eval_biasedDenomPoly_eq_denomVal]
        exact biasedDenomPoly_eval_pos_of_gt hK (hLo.trans_le ht)
      linarith
    have hcoord : ∀ i : Fin K,
        Continuous (fun t : ℝ ↦ denomVal (H' + 1) (K - 1) (deleteAt (constVec K t - s) i)) :=
      fun i ↦ by
        refine (contDiff_denomVal (H' + 1) (K - 1)).continuous.comp ?_
        cases K with
        | zero => exact i.elim0
        | succ K' =>
          have h_eq : (fun t : ℝ ↦ deleteAt (constVec (K' + 1) t - s) i) =
              fun t j ↦ t - s (i.succAbove j) := by
            ext t j; simp [deleteAt_succ, constVec_apply]
          rw [h_eq]; exact continuous_pi fun j ↦ continuous_id.sub continuous_const
    have hsum_cont : Continuous (fun t : ℝ ↦
        ∑ i : Fin K, denomVal (H' + 1) (K - 1) (deleteAt (constVec K t - s) i)) := by
      classical
      induction (univ : Finset (Fin K)) using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a S _ ih => simp_rw [Finset.sum_cons]; exact (hcoord a).add ih
    have hrfn_cont : ∀ j : Fin K, ContinuousOn (fun t ↦ rfn t j) (Set.Ici L) := fun j ↦ by
      have hrfn_eq : (fun t ↦ rfn t j) = fun t ↦
          denomVal (H' + 1) (K - 1) (deleteAt (constVec K t - s) j) /
            ∑ i : Fin K, denomVal (H' + 1) (K - 1) (deleteAt (constVec K t - s) i) := by
        ext t; dsimp only [rfn]; rw [normalizedOdds_apply]; rfl
      rw [hrfn_eq]
      exact (hcoord j).continuousOn.div hsum_cont.continuousOn fun t ht ↦ ((hnonneg t ht).2).ne'
    have hφ_cont : ContinuousOn φ (Set.Ici L) := by
      have hs'_cont : ContinuousOn (fun t ↦ s + vecDiv (basisVec K k) (rfn t)) (Set.Ici L) := by
        refine continuousOn_const.add (continuousOn_pi.mpr fun j ↦ ?_)
        simp only [vecDiv_apply]
        exact continuousOn_const.div (hrfn_cont j) fun t ht ↦ by
          dsimp only [rfn]; rw [normalizedOdds_apply]
          exact div_ne_zero ((hnonneg t ht).1 j).ne' ((hnonneg t ht).2).ne'
      exact ((continuous_valueFunc (H' + 1) K).comp_continuousOn hs'_cont).sub continuousOn_id
    let Cmax : ℝ := ∑ j : Fin K, ∑ m ∈ range (K - 1),
      |(biasedDenomPoly (H' + 1) (deleteAt s j)).coeff m|
    let M₀ : ℝ := max L (max 2 (2 * Cmax))
    let M : ℝ := max M₀ (valueFunc (H' + 1) K s + 3 * (K : ℝ) + 1)
    have hLM : L ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM_ge_M₀ : M₀ ≤ M := le_max_left _ _
    have hM_bound : ∀ j : Fin K,
        (1 / 2 : ℝ) * M ^ (K - 1) ≤
          denomVal (H' + 1) (K - 1) (deleteAt (constVec K M - s) j) ∧
        denomVal (H' + 1) (K - 1) (deleteAt (constVec K M - s) j) ≤
          (3 / 2 : ℝ) * M ^ (K - 1) := fun j ↦ by
      rw [deleteAt_constVec_sub, ← eval_biasedDenomPoly_eq_denomVal]
      have hCj : ∑ m ∈ range (K - 1),
          |(biasedDenomPoly (H' + 1) (deleteAt s j)).coeff m| ≤ Cmax :=
        single_le_sum (f := fun i : Fin K ↦ ∑ m ∈ range (K - 1),
          |(biasedDenomPoly (H' + 1) (deleteAt s i)).coeff m|)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ j)
      have hM2 : 2 ≤ M := (le_max_left 2 _).trans ((le_max_right L _).trans hM_ge_M₀)
      have hMB : 2 * ∑ m ∈ range (K - 1),
          |(biasedDenomPoly (H' + 1) (deleteAt s j)).coeff m| ≤ M :=
        (mul_le_mul_of_nonneg_left hCj zero_le_two).trans
          ((le_max_right 2 _).trans ((le_max_right L _).trans hM_ge_M₀))
      exact monic_poly_eval_Icc (monic_biasedDenomPoly (H' + 1) (deleteAt s j)).1
        (monic_biasedDenomPoly (H' + 1) (deleteAt s j)).2 hM2 hMB
    have hM_pow : 0 < M ^ (K - 1) :=
      pow_pos (by linarith [(le_max_left 2 _).trans ((le_max_right L _).trans hM_ge_M₀)]) _
    have hrM_lo : (1 / (3 * (K : ℝ))) ≤ rfn M k := by
      have hden_le : ∑ j : Fin K, denomVal (H' + 1) (K - 1) (deleteAt (constVec K M - s) j) ≤
          (K : ℝ) * ((3 / 2 : ℝ) * M ^ (K - 1)) := by
        calc ∑ j : Fin K, denomVal (H' + 1) (K - 1) (deleteAt (constVec K M - s) j)
            ≤ ∑ _ : Fin K, (3 / 2 : ℝ) * M ^ (K - 1) := sum_le_sum fun j _ ↦ (hM_bound j).2
          _ = (K : ℝ) * ((3 / 2 : ℝ) * M ^ (K - 1)) := by simp
      have hden_pos : 0 < ∑ j : Fin K, denomVal (H' + 1) (K - 1) (deleteAt (constVec K M - s) j) :=
        (hnonneg M hLM).2
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hnum_lo := (hM_bound k).1
      dsimp only [rfn]; rw [normalizedOdds_apply, show H' + 2 - 1 = H' + 1 by rfl,
        le_div_iff₀ hden_pos]
      have h1 : (1 / (3 * (K : ℝ))) * ((K : ℝ) * ((3 / 2 : ℝ) * M ^ (K - 1))) =
          (1 / 2 : ℝ) * M ^ (K - 1) := by field_simp [hK_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_left hden_le (by positivity : (0 : ℝ) ≤ 1 / (3 * (K : ℝ)))]
    have hinv_le : 1 / rfn M k ≤ 3 * (K : ℝ) := by
      have hrk_pos : 0 < rfn M k := by
        dsimp only [rfn]; rw [normalizedOdds_apply]
        exact div_pos ((hnonneg M hLM).1 k) ((hnonneg M hLM).2)
      rw [div_le_iff₀ hrk_pos]
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hmul := mul_le_mul_of_nonneg_left hrM_lo (by positivity : (0 : ℝ) ≤ 3 * (K : ℝ))
      rw [mul_one_div_cancel (by positivity : 3 * (K : ℝ) ≠ 0)] at hmul
      linarith
    have hsM_le : s + vecDiv (basisVec K k) (rfn M) ≤ s + constVec K (3 * (K : ℝ)) := by
      intro j
      simp only [Pi.add_apply, vecDiv_apply, basisVec_apply, constVec_apply]
      split_ifs with h
      · subst h; linarith
      · have hK0 : 0 ≤ (3 : ℝ) * (K : ℝ) := by positivity
        linarith [show (0 : ℝ) / rfn M j = 0 from zero_div _]
    have hV_M : valueFunc (H' + 1) K (s + vecDiv (basisVec K k) (rfn M)) ≤
        valueFunc (H' + 1) K s + 3 * (K : ℝ) := by
      calc valueFunc (H' + 1) K (s + vecDiv (basisVec K k) (rfn M))
          ≤ valueFunc (H' + 1) K (s + constVec K (3 * (K : ℝ))) := valueFunc_mono hsM_le
        _ = valueFunc (H' + 1) K s + 3 * (K : ℝ) := valueFunc_add_constVec hK (H' + 1) s _
    have hφ_M : φ M < 0 := by
      dsimp only [φ]
      linarith [le_max_right M₀ (valueFunc (H' + 1) K s + 3 * (K : ℝ) + 1)]
    by_contra! hle_L
    have hφ_L : 0 ≤ φ L := sub_nonneg.mpr hle_L
    obtain ⟨t, ht_Icc, ht0⟩ := intermediate_value_Icc' hLM (hφ_cont.mono Set.Icc_subset_Ici_self)
      ⟨hφ_M.le, hφ_L⟩
    exact hφ_ne t ht_Icc.1 ht0

/-- For any $1 \le K$, $H \in \mathbb{N}$, $L > L^\star_{H+1,K}(s)$, and any gambler bet
$q \in \Delta^{K-1}$, playing `normalizedOdds (H + 1) (constVec K L - s)` strictly preserves
$\mathcal{V}_{H,K}(s + q \oslash r) < L$. -/
theorem valueFunc_add_vecDiv_normalizedOdds_lt {H K : ℕ} (hK : 1 ≤ K) {s : Fin K → ℝ} {L : ℝ}
    (hL : valueFunc (H + 1) K s < L) {q : Fin K → ℝ} (hq : q ∈ simplex K) :
    valueFunc H K (s + vecDiv q (normalizedOdds (H + 1) (constVec K L - s))) < L := by
  have hLo : opportunisticOptimalLoss (H + 1) K s < L := by
    rwa [← valueFunc_eq_opportunisticOptimalLoss hK (H + 1) s]
  set r := normalizedOdds (H + 1) (constVec K L - s)
  have hr := normalizedOdds_mem_openSimplex_of_gt_loss (Nat.succ_pos H) hK s hLo
  have hsup : stepWorstCaseLoss (valueFunc H K) s r < L := by
    rw [stepWorstCaseLoss_eq_sSup_stdBasis_of_convexOn hK (convexOn_valueFunc H K) s r]
    obtain ⟨k, hk⟩ := (Set.finite_range fun k : Fin K ↦
        valueFunc H K (s + vecDiv (basisVec K k) r)).isCompact.sSup_mem
      ⟨_, ⟨0, hK⟩, rfl⟩
    rw [← hk]
    exact valueFunc_add_basisVec_div_normalizedOdds_lt hK s hL k
  exact (le_stepWorstCaseLoss_valueFunc hK H s hr hq).trans_lt hsup

/-! ### 2. Repaired Algorithm 3 and Sharp $2\varepsilon$ Guarantees -/

/-- One forward step of the repaired $\varepsilon$-approximate root-finding bookmaking strategy:
updates true commitments $s' = s + q \oslash r$, and if $q \notin \mathcal{E}_K$ queries
$\mathbf{O}_\varepsilon(\mathcal{F}_{H, s' + \varepsilon\mathbf{1}_K})$ without mutating $s'$. -/
noncomputable def repairedOracleStep (H : ℕ) {K : ℕ} {ε : ℝ} (O : ApproxRootOracle ε)
    (s : Fin K → ℝ) (L : ℝ) (r q : Fin K → ℝ) : (Fin K → ℝ) × ℝ :=
  let s' := s + vecDiv q r
  (s', @ite _ (q ∈ stdBasis K) (Classical.propDecidable _)
    L (oracleReal O (biasedDenomPoly H (s' + constVec K ε))))

@[simp]
theorem repairedOracleStep_fst (H : ℕ) {K : ℕ} {ε : ℝ} (O : ApproxRootOracle ε)
    (s : Fin K → ℝ) (L : ℝ) (r q : Fin K → ℝ) :
    (repairedOracleStep H O s L r q).1 = s + vecDiv q r := by rfl

theorem repairedOracleStep_snd_of_mem (H : ℕ) {K : ℕ} {ε : ℝ} (O : ApproxRootOracle ε)
    (s : Fin K → ℝ) (L : ℝ) (r q : Fin K → ℝ) (hq : q ∈ stdBasis K) :
    (repairedOracleStep H O s L r q).2 = L := by
  dsimp only [repairedOracleStep]; split_ifs; rfl

theorem repairedOracleStep_snd_of_not_mem (H : ℕ) {K : ℕ} {ε : ℝ} (O : ApproxRootOracle ε)
    (s : Fin K → ℝ) (L : ℝ) (r q : Fin K → ℝ) (hq : q ∉ stdBasis K) :
    (repairedOracleStep H O s L r q).2 =
      oracleReal O (biasedDenomPoly H (s + vecDiv q r + constVec K ε)) := by
  dsimp only [repairedOracleStep]; split_ifs; rfl

/-- Explicit forward trace of the repaired $\varepsilon$-approximate bookmaking strategy from
state $s$, loss bound $L$, and current odds $r$. -/
noncomputable def repairedOracleOddsSeqFrom {ε : ℝ} (O : ApproxRootOracle ε) :
    (H : ℕ) → {K : ℕ} → (Fin K → ℝ) → ℝ → (Fin K → ℝ) → (Fin (H + 1) → Fin K → ℝ) →
      Fin (H + 1) → Fin K → ℝ
  | 0, _, _, _, r, _ => fun _ ↦ r
  | H + 1, K, s, L, r, q =>
      let st := repairedOracleStep (H + 1) O s L r (q 0)
      let v' := constVec K st.2 - st.1
      let r' := normalizedOdds (H + 1) v'
      Fin.cons r (repairedOracleOddsSeqFrom O H st.1 st.2 r' (Fin.tail q))

/-- Forward odds sequence of the repaired $\varepsilon$-approximate bookmaking strategy starting
from $s = \mathbf{0}_K$, $L_1 = \mathbf{O}_\varepsilon(\mathcal{F}_{T, \varepsilon\mathbf{1}_K})$,
and $r_1 = \frac{1}{K}\mathbf{1}_K$. -/
noncomputable def repairedOracleOddsSeq {ε : ℝ} (O : ApproxRootOracle ε) (T : ℕ) (hT : 1 ≤ T)
    (K : ℕ) (q : Fin T → Fin K → ℝ) (t : Fin T) : Fin K → ℝ :=
  let L₁ := oracleReal O (biasedDenomPoly T (constVec K ε))
  repairedOracleOddsSeqFrom O (T - 1) 0 L₁ (constVec K (K : ℝ)⁻¹)
    (fun i ↦ q (i.cast (Nat.sub_add_cancel hT))) (t.cast (Nat.sub_add_cancel hT).symm)

private lemma repairedStep_invariant {H K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (O : ApproxRootOracle ε)
    {s : Fin K → ℝ} {L : ℝ} (hL : opportunisticOptimalLoss (H + 2) K s < L)
    {q : Fin K → ℝ} (hq : q ∈ simplex K) :
    let r := normalizedOdds (H + 2) (constVec K L - s)
    let st := repairedOracleStep (H + 1) O s L r q
    r ∈ openSimplex K ∧
      opportunisticOptimalLoss (H + 1) K st.1 < st.2 ∧
      (q ∈ stdBasis K → st.2 = L) ∧
      (q ∉ stdBasis K →
        st.2 < L + 2 * ε ∧ st.2 < opportunisticOptimalLoss (H + 1) K st.1 + 2 * ε) := by
  have hV : valueFunc (H + 2) K s < L := by
    rwa [valueFunc_eq_opportunisticOptimalLoss hK (H + 2) s]
  have hr : normalizedOdds (H + 2) (constVec K L - s) ∈ openSimplex K :=
    normalizedOdds_mem_openSimplex_of_gt_loss (by omega) hK s hL
  have hdec : opportunisticOptimalLoss (H + 1) K
      (s + vecDiv q (normalizedOdds (H + 2) (constVec K L - s))) < L := by
    rw [← valueFunc_eq_opportunisticOptimalLoss hK (H + 1)]
    exact valueFunc_add_vecDiv_normalizedOdds_lt hK hV hq
  refine ⟨hr, ?_, fun hqm ↦ repairedOracleStep_snd_of_mem (H + 1) O s L _ q hqm, fun hqnm ↦ ?_⟩
  · by_cases hqm : q ∈ stdBasis K
    · rw [repairedOracleStep_fst, repairedOracleStep_snd_of_mem (H + 1) O s L _ q hqm]; exact hdec
    · rw [repairedOracleStep_fst, repairedOracleStep_snd_of_not_mem (H + 1) O s L _ q hqm]
      exact (oracleReal_biasedDenomPoly_bounds hK O _).1
  · rw [repairedOracleStep_fst, repairedOracleStep_snd_of_not_mem (H + 1) O s L _ q hqnm]
    have hbd := (oracleReal_biasedDenomPoly_bounds (H := H + 1) hK O
      (s + vecDiv q (normalizedOdds (H + 2) (constVec K L - s)))).2
    exact ⟨by linarith, hbd⟩

/-- Continuation `BookmakerStrategy` of the repaired $\varepsilon$-approximate bookmaking strategy
from reachable state $s$ and upper bound $L > L^\star_{H+1,K}(s)$. -/
noncomputable def repairedOracleAuxStrategy :
    (H : ℕ) → {K : ℕ} → (hK : 1 ≤ K) → {ε : ℝ} → (O : ApproxRootOracle ε) →
      (s : Fin K → ℝ) → (L : ℝ) → opportunisticOptimalLoss (H + 1) K s < L →
      BookmakerStrategy K (H + 1)
  | 0, _, hK, _, _, s, L, hL =>
      .cons (normalizedOdds 1 (constVec _ L - s))
        (normalizedOdds_mem_openSimplex_of_gt_loss le_rfl hK s hL) (fun _ ↦ .nil)
  | H + 1, K, hK, _, O, s, L, hL =>
      let r := normalizedOdds (H + 2) (constVec K L - s)
      let hr : r ∈ openSimplex K :=
        normalizedOdds_mem_openSimplex_of_gt_loss (by omega) hK s hL
      .cons r hr fun q ↦
        let st := repairedOracleStep (H + 1) O s L r q
        @dite _ (q ∈ stdBasis K) (Classical.propDecidable _)
          (fun _ ↦
            @dite _ (opportunisticOptimalLoss (H + 1) K st.1 < st.2) (Classical.propDecidable _)
              (fun hL' ↦ repairedOracleAuxStrategy H hK O st.1 st.2 hL')
              (fun _ ↦ nashOptimalStrategy (H + 1) hK st.1))
          (fun hq ↦ repairedOracleAuxStrategy H hK O st.1 st.2 (by
            dsimp only [st]
            rw [repairedOracleStep_fst, repairedOracleStep_snd_of_not_mem (H + 1) O s L r q hq]
            exact (oracleReal_biasedDenomPoly_bounds (H := H + 1) hK O _).1))

private lemma oddsSeq_repairedOracleAuxStrategy (H : ℕ) {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (O : ApproxRootOracle ε) (s : Fin K → ℝ) (L : ℝ) (hL : opportunisticOptimalLoss (H + 1) K s < L)
    {q : Fin (H + 1) → Fin K → ℝ} (hq : ∀ h, q h ∈ simplex K) :
    oddsSeq (repairedOracleAuxStrategy H hK O s L hL) q =
      repairedOracleOddsSeqFrom O H s L (normalizedOdds (H + 1) (constVec K L - s)) q := by
  induction H generalizing s L with
  | zero =>
    ext t k; rw [Fin.eq_zero t]; simp [repairedOracleAuxStrategy, repairedOracleOddsSeqFrom]
  | succ H ih =>
    ext t k
    refine Fin.cases (by simp [repairedOracleAuxStrategy, repairedOracleOddsSeqFrom]) (fun i ↦ ?_) t
    rw [repairedOracleAuxStrategy, repairedOracleOddsSeqFrom, oddsSeq_cons_succ, Fin.cons_succ]
    dsimp only
    by_cases hq0 : q 0 ∈ stdBasis K
    · have hinv := (repairedStep_invariant hK O hL (hq 0)).2.1
      split_ifs
      exact congrFun (congrFun (ih _ _ hinv fun j ↦ hq j.succ) i) k
    · split_ifs
      have hL' : opportunisticOptimalLoss (H + 1) K
          (repairedOracleStep (H + 1) O s L
            (normalizedOdds (H + 2) (constVec K L - s)) (q 0)).1 <
          (repairedOracleStep (H + 1) O s L
            (normalizedOdds (H + 2) (constVec K L - s)) (q 0)).2 := by
        rw [repairedOracleStep_fst,
          repairedOracleStep_snd_of_not_mem (H + 1) O s L _ (q 0) hq0]
        exact (oracleReal_biasedDenomPoly_bounds (H := H + 1) hK O _).1
      exact congrFun (congrFun (ih _ _ hL' fun j ↦ hq j.succ) i) k

/-- Repaired $\varepsilon$-approximate bookmaking strategy realized as a valid
`BookmakerStrategy K T` for $1 \le T, 1 \le K$. -/
noncomputable def repairedOracleStrategy (T : ℕ) (hT : 1 ≤ T) {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (O : ApproxRootOracle ε) : BookmakerStrategy K T :=
  match T, hT with
  | 0, hT => absurd hT (by omega)
  | H + 1, _ =>
      repairedOracleAuxStrategy H hK O 0 (oracleReal O (biasedDenomPoly (H + 1) (constVec K ε)))
        (by
          have hbd := (oracleReal_biasedDenomPoly_bounds (H := H + 1) hK O (0 : Fin K → ℝ)).1
          simpa using hbd)

/-- Exact step-by-step agreement between `oddsSeq (repairedOracleStrategy ...)` and the imperative
forward trace `repairedOracleOddsSeq`. -/
theorem oddsSeq_repairedOracleStrategy_eq (T : ℕ) (hT : 1 ≤ T) {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (O : ApproxRootOracle ε) {q : Fin T → Fin K → ℝ} (hq : ∀ t, q t ∈ simplex K) :
    oddsSeq (repairedOracleStrategy T hT hK O) q = repairedOracleOddsSeq O T hT K q := by
  cases T with
  | zero => omega
  | succ H =>
    have hL₁ : opportunisticOptimalLoss (H + 1) K (0 : Fin K → ℝ) <
        oracleReal O (biasedDenomPoly (H + 1) (constVec K ε)) := by
      have hbd := (oracleReal_biasedDenomPoly_bounds (H := H + 1) hK O (0 : Fin K → ℝ)).1
      simpa using hbd
    have hr₁ : normalizedOdds (H + 1)
        (constVec K (oracleReal O (biasedDenomPoly (H + 1) (constVec K ε))) - 0) =
        constVec K (K : ℝ)⁻¹ := by
      rw [sub_zero]
      refine normalizedOdds_constVec hK ?_
      have hpos := denomVal_sub_one_deleteAt_pos_of_gt_loss (Nat.succ_pos H) hK 0 hL₁ ⟨0, hK⟩
      rw [sub_zero, deleteAt_constVec, show H.succ - 1 = H from rfl] at hpos
      exact hpos.ne'
    have haux := oddsSeq_repairedOracleAuxStrategy H hK O 0
      (oracleReal O (biasedDenomPoly (H + 1) (constVec K ε))) hL₁ hq
    rw [hr₁] at haux
    ext t k
    rw [repairedOracleStrategy, haux]
    rfl

private noncomputable def nonDecisivePrefixCount {K : ℕ} :
    (H : ℕ) → (Fin (H + 1) → Fin K → ℝ) → ℕ
  | 0, _ => 0
  | H + 1, q =>
      @ite _ (q 0 ∈ stdBasis K) (Classical.propDecidable _) 0 1 +
        nonDecisivePrefixCount H (Fin.tail q)

/-- Total number of $\mathbf{O}_\varepsilon$ oracle queries made by `repairedOracleStrategy` on
bet sequence `q` ($1$ initial query plus $1$ query after each non-decisive bet before round $T$). -/
noncomputable def repairedOracleCallCount (T : ℕ) {K : ℕ} (q : Fin T → Fin K → ℝ) : ℕ :=
  1 + ∑ t : Fin (T - 1),
    @ite ℕ (q ⟨t.1, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le T 1)⟩ ∈ stdBasis K)
      (Classical.propDecidable _) 0 1

theorem repairedOracleCallCount_eq_one_add_card (T : ℕ) {K : ℕ} (q : Fin T → Fin K → ℝ)
    [DecidablePred fun t : Fin (T - 1) ↦
      q ⟨t.1, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le T 1)⟩ ∉ stdBasis K] :
    repairedOracleCallCount T q =
      1 + (Finset.univ.filter fun t : Fin (T - 1) ↦
        q ⟨t.1, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le T 1)⟩ ∉ stdBasis K).card := by
  rw [repairedOracleCallCount, Finset.card_filter]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp_all

private lemma nonDecisivePrefixCount_add_one_eq {K : ℕ} (H : ℕ) (q : Fin (H + 1) → Fin K → ℝ) :
    nonDecisivePrefixCount H q + 1 = repairedOracleCallCount (H + 1) q := by
  rw [repairedOracleCallCount, add_comm 1 _]
  congr 1
  induction H with
  | zero => simp [nonDecisivePrefixCount]
  | succ H ih =>
    rw [nonDecisivePrefixCount, ih (Fin.tail q)]
    change _ = ∑ t : Fin (H + 1),
      @ite ℕ (q ⟨t.1, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le (H + 2) 1)⟩ ∈ stdBasis K)
        (Classical.propDecidable _) 0 1
    rw [Fin.sum_univ_succ]
    congr 1

theorem repairedOracleCallCount_le {T K : ℕ} (hT : 1 ≤ T) (q : Fin T → Fin K → ℝ) :
    repairedOracleCallCount T q ≤ T := by
  rw [repairedOracleCallCount]
  have hle : ∑ t : Fin (T - 1),
      @ite ℕ (q ⟨t.1, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le T 1)⟩ ∈ stdBasis K)
        (Classical.propDecidable _) 0 1 ≤ ∑ _ : Fin (T - 1), 1 :=
    Finset.sum_le_sum fun t _ ↦ by split_ifs <;> omega
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  omega

private lemma worstCaseOutcomePayout_repairedOracleAuxStrategy_lt (H : ℕ) {K : ℕ} (hK : 1 ≤ K)
    {ε : ℝ} (O : ApproxRootOracle ε) (s : Fin K → ℝ) (L : ℝ)
    (hL : opportunisticOptimalLoss (H + 1) K s < L) {q : Fin (H + 1) → Fin K → ℝ}
    (hq : ∀ h, q h ∈ simplex K) :
    worstCaseOutcomePayout s (repairedOracleAuxStrategy H hK O s L hL) q <
      L + (nonDecisivePrefixCount H q : ℝ) * (2 * ε) := by
  induction H generalizing s L with
  | zero =>
    rw [repairedOracleAuxStrategy, worstCaseOutcomePayout_cons]
    have hV : valueFunc 1 K s < L := by rwa [valueFunc_eq_opportunisticOptimalLoss hK 1 s]
    have h0 := valueFunc_add_vecDiv_normalizedOdds_lt hK hV (hq 0)
    have hp : worstCaseOutcomePayout
        (s + vecDiv (q 0) (normalizedOdds 1 (constVec K L - s))) .nil (Fin.tail q) =
        valueFunc 0 K (s + vecDiv (q 0) (normalizedOdds 1 (constVec K L - s))) := by
      rw [worstCaseOutcomePayout_def, valueFunc_zero]; congr 1; ext y; simp [totalPayout_nil]
    rw [hp, nonDecisivePrefixCount, Nat.cast_zero, zero_mul, add_zero]
    exact h0
  | succ H ih =>
    rw [repairedOracleAuxStrategy, worstCaseOutcomePayout_cons]
    dsimp only
    have hinv := repairedStep_invariant hK O hL (hq 0)
    rw [nonDecisivePrefixCount]
    by_cases hq0 : q 0 ∈ stdBasis K
    · split_ifs
      · have ih_res := ih _ _ hinv.2.1 (q := Fin.tail q) fun j ↦ hq j.succ
        have hL_eq := hinv.2.2.1 hq0
        refine ih_res.trans_le (le_of_eq ?_)
        rw [hL_eq]; push_cast; ring
      · exact absurd hinv.2.1 ‹_›
    · split_ifs
      have hL' : opportunisticOptimalLoss (H + 1) K
          (repairedOracleStep (H + 1) O s L
            (normalizedOdds (H + 2) (constVec K L - s)) (q 0)).1 <
          (repairedOracleStep (H + 1) O s L
            (normalizedOdds (H + 2) (constVec K L - s)) (q 0)).2 := by
        rw [repairedOracleStep_fst,
          repairedOracleStep_snd_of_not_mem (H + 1) O s L _ (q 0) hq0]
        exact (oracleReal_biasedDenomPoly_bounds (H := H + 1) hK O _).1
      have ih_res := ih _ _ hL' (q := Fin.tail q) fun j ↦ hq j.succ
      have hstep_lt : (repairedOracleStep (H + 1) O s L
          (normalizedOdds (H + 2) (constVec K L - s)) (q 0)).2 < L + 2 * ε :=
        (hinv.2.2.2 hq0).1
      refine ih_res.trans_le ?_
      push_cast
      linarith

/-- Subgame bound for `repairedOracleAuxStrategy`: from any intermediate state `s'` reached after
a non-decisive action with remaining horizon $H + 1 \ge 1$, the repaired continuation threshold
$L' = \mathbf{O}_\varepsilon(\mathcal{F}_{H + 1, s' + \varepsilon \mathbf{1}_K})$ satisfies
$L^\star_{H+1,K}(s') < L' < L^\star_{H+1,K}(s') + 2\varepsilon$, and its continuation worst-case
payout never exceeds $L^\star_{H+1,K}(s') +
\mathrm{repairedOracleCallCount}\,(H+1)\,q \cdot 2\varepsilon$. -/
theorem repairedOracleAuxStrategy_nondecisive_subgame_bound (H : ℕ) {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (O : ApproxRootOracle ε) (s' : Fin K → ℝ) {q : Fin (H + 1) → Fin K → ℝ}
    (hq : ∀ h, q h ∈ simplex K) :
    let L' := oracleReal O (biasedDenomPoly (H + 1) (s' + constVec K ε))
    ∃ hL' : opportunisticOptimalLoss (H + 1) K s' < L',
      L' < opportunisticOptimalLoss (H + 1) K s' + 2 * ε ∧
        worstCaseOutcomePayout s' (repairedOracleAuxStrategy H hK O s' L' hL') q <
          opportunisticOptimalLoss (H + 1) K s' +
            (repairedOracleCallCount (H + 1) q : ℝ) * (2 * ε) := by
  have hbd := oracleReal_biasedDenomPoly_bounds (H := H + 1) hK O s'
  refine ⟨hbd.1, hbd.2, ?_⟩
  have hlt := worstCaseOutcomePayout_repairedOracleAuxStrategy_lt H hK O s' _ hbd.1 hq
  have hcnt := nonDecisivePrefixCount_add_one_eq H q
  have hcast : (repairedOracleCallCount (H + 1) q : ℝ) =
      (nonDecisivePrefixCount H q : ℝ) + 1 := by
    rw [← hcnt]; push_cast; ring
  rw [hcast]
  linarith

/-- Exact per-oracle-call loss bound for `repairedOracleStrategy`: for all $T, K \ge 1$,
$\varepsilon > 0$, any oracle `O : ApproxRootOracle ε`, and any gambler bet sequence
$q \in (\Delta^{K-1})^T$, the worst-case payout is strictly less than
$L^\star_{T,K} + 2\varepsilon \cdot \mathrm{repairedOracleCallCount}\,T\,q$. -/
theorem repairedOracleStrategy_worstCaseOutcomePayout_lt (T : ℕ) (hT : 1 ≤ T) {K : ℕ} (hK : 1 ≤ K)
    {ε : ℝ} (O : ApproxRootOracle ε) {q : Fin T → Fin K → ℝ} (hq : ∀ t, q t ∈ simplex K) :
    worstCaseOutcomePayout 0 (repairedOracleStrategy T hT hK O) q <
      optimalBookmakingLoss T K + (repairedOracleCallCount T q : ℝ) * (2 * ε) := by
  cases T with
  | zero => omega
  | succ H =>
    have hbd := oracleReal_biasedDenomPoly_bounds (H := H + 1) hK O (0 : Fin K → ℝ)
    simp only [zero_add] at hbd
    have hlt := worstCaseOutcomePayout_repairedOracleAuxStrategy_lt H hK O 0 _ hbd.1 hq
    have hcnt := nonDecisivePrefixCount_add_one_eq H q
    have hcast : (repairedOracleCallCount (H + 1) q : ℝ) =
        (nonDecisivePrefixCount H q : ℝ) + 1 := by
      rw [← hcnt]; push_cast; ring
    rw [repairedOracleStrategy, optimalBookmakingLoss_def, hcast]
    linarith

/-- Global $2T\varepsilon$ loss guarantee for `repairedOracleStrategy`:
`strategyLoss 0 (repairedOracleStrategy T hT hK O) ≤ optimalBookmakingLoss T K + 2 * (T : ℝ) * ε`,
with strict inequality `worstCaseOutcomePayout < optimalBookmakingLoss T K + 2 * (T : ℝ) * ε` on
every bet sequence `q ∈ (Δ^{K-1})^T`. -/
theorem repairedOracleStrategy_loss_le (T : ℕ) (hT : 1 ≤ T) {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (hε : 0 < ε) (O : ApproxRootOracle ε) :
    (∀ (q : Fin T → Fin K → ℝ), (∀ t, q t ∈ simplex K) →
      worstCaseOutcomePayout 0 (repairedOracleStrategy T hT hK O) q <
        optimalBookmakingLoss T K + 2 * (T : ℝ) * ε) ∧
      strategyLoss 0 (repairedOracleStrategy T hT hK O) ≤
        optimalBookmakingLoss T K + 2 * (T : ℝ) * ε := by
  have hpt : ∀ (q : Fin T → Fin K → ℝ), (∀ t, q t ∈ simplex K) →
      worstCaseOutcomePayout 0 (repairedOracleStrategy T hT hK O) q <
        optimalBookmakingLoss T K + 2 * (T : ℝ) * ε := fun q hq ↦ by
    have hlt := repairedOracleStrategy_worstCaseOutcomePayout_lt T hT hK O hq
    have hcnt : (repairedOracleCallCount T q : ℝ) ≤ (T : ℝ) :=
      Nat.cast_le.mpr (repairedOracleCallCount_le hT q)
    nlinarith
  refine ⟨hpt, ?_⟩
  rw [strategyLoss_def]
  refine csSup_le ⟨_, fun _ ↦ basisVec K ⟨0, hK⟩, fun _ ↦ basisVec_mem_simplex K _, rfl⟩
    (Set.forall_mem_image.mpr fun q hq ↦ (hpt q hq).le)

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint non-vacuity witness on non-degenerate `T = 3, K = 3`, non-constant state
`s = ![0, 1, 2]`, and a concrete `ApproxRootOracle (1 / 4)`: verifies non-vacuous joint
satisfaction of the optimal bookmaking algorithm, `pespDenomVal`, and
`repairedOracleStrategy_loss_le`. -/
theorem approximate_bookmaking_nonvacuity_witness :
    let s : Fin 3 → ℝ := ![0, 1, 2]
    let O : ApproxRootOracle (1 / 4 : ℝ) :=
      { call := fun P ↦
          @ite _ (realRoots P).Nonempty (Classical.propDecidable _)
            ((largestRealRoot P + 1 / 8 : ℝ) : EReal) ⊤
        call_eq_top_of_empty := fun P h ↦ by classical simp [h]
        call_approx_of_nonempty := fun P h ↦
          ⟨largestRealRoot P + 1 / 8, by classical simp [h], by norm_num⟩ }
    (∀ k : Fin 3, pespDenomVal 3 (constVec 3 (opportunisticOptimalLoss 3 3 s) - s) k =
        denomVal 2 2 (deleteAt (constVec 3 (opportunisticOptimalLoss 3 3 s) - s) k)) ∧
      opportunisticOptimalLoss 3 3 s = largestRealRoot (biasedDenomPoly 3 s) ∧
      strategyLoss 0 (algoBookmakerStrategy 3 (by omega) (by omega : 1 ≤ 3)) =
        optimalBookmakingLoss 3 3 ∧
      strategyLoss 0 (repairedOracleStrategy 3 (by omega) (by omega : 1 ≤ 3) O) ≤
        optimalBookmakingLoss 3 3 + 2 * (3 : ℝ) * (1 / 4 : ℝ) := by
  intro s O
  exact ⟨fun k ↦ pespDenomVal_eq_denomVal (by omega) _ k,
    opportunisticOptimalLoss_eq_largestRealRoot 3 (by omega) s,
    (optimal_bookmaking_algorithm (by omega : 1 ≤ 3) (by omega : 1 ≤ 3) s).2.2.1,
    (repairedOracleStrategy_loss_le 3 (by omega) (by omega : 1 ≤ 3) (by norm_num) O).2⟩

end Papers.arxiv_2506_16253
