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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2506_16253.ValueFunction
public import Papers.arxiv_2506_16253.BellmanPareto

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nash Equilibrium of the Online Bookmaking Game and Bellman-Pareto Bridges

This module formalizes the Nash equilibrium structure of the online bookmaking game under standard
Lean axioms: decisive gambler actions (`IsDecisiveAction`), Jensen's reduction under convexity,
last-round equalization, strict and weak coordinate-wise monotonicity and convexity of
$\mathcal{V}_{H,K}$, Theorem 9 (`nash_equilibrium`), the optimal bookmaker action and strategy
(`nashOptimalAction`, `nashOptimalStrategy`), Lemma 10 (`last_gamblers_bet`), and the equivalences
between optimal bookmaking loss and the Bellman-Pareto frontier $\mathfrak{P}_{H,K}$.

## Main declarations

- `Papers.arxiv_2506_16253.IsDecisiveAction`, `Papers.arxiv_2506_16253.nash_last_round`,
  `Papers.arxiv_2506_16253.stepWorstCaseLoss_eq_sSup_stdBasis_of_convexOn`,
  `Papers.arxiv_2506_16253.valueFunc_succ_eq_sInf_compactActionCorr_stdBasis_of_convexOn`,
  `Papers.arxiv_2506_16253.valueFunc_lt_of_lt`, `Papers.arxiv_2506_16253.valueFunc_mono`,
  `Papers.arxiv_2506_16253.opt_bookmaker_under_convexity`,
  `Papers.arxiv_2506_16253.convexOn_valueFunc`, `Papers.arxiv_2506_16253.nash_equilibrium`,
  `Papers.arxiv_2506_16253.nashOptimalAction`, `Papers.arxiv_2506_16253.nashOptimalStrategy`,
  `Papers.arxiv_2506_16253.worstCaseOutcomePayout_nashOptimalStrategy_eq_valueFunc`,
  `Papers.arxiv_2506_16253.last_gamblers_bet`,
  `Papers.arxiv_2506_16253.achievesResidualVec_nashOptimalStrategy`,
  `Papers.arxiv_2506_16253.constVec_opportunisticOptimalLoss_sub_mem_bellmanParetoFrontier`,
  `Papers.arxiv_2506_16253.nashOptimalAction_eq_optimalOdds`,
  `Papers.arxiv_2506_16253.opportunisticOptimalLoss_neg_eq_zero_of_mem_bellmanParetoFrontier`,
  `Papers.arxiv_2506_16253.mem_bellmanParetoFrontier_iff_opportunisticOptimalLoss_eq`.

## Source correspondence

Source file: `main.tex` (`arXiv:2506.16253v1`): Sections 4.1–4.2, Appendix B–B.3, and Appendix
E.2–E.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16253

open Finset Set

/-! ### 1. Decisive Gambler Actions and Reduction Under Convexity -/

/-- A gambler bet $q \in \Delta^{K-1}$ is decisive if $q \in \mathcal{E}_K$ concentrates unit mass
on a single outcome. -/
def IsDecisiveAction {K : ℕ} (q : Fin K → ℝ) : Prop := q ∈ stdBasis K
theorem isDecisiveAction_def {K : ℕ} (q : Fin K → ℝ) :
    IsDecisiveAction q = (q ∈ stdBasis K) := by rfl
@[simp, grind =] theorem isDecisiveAction_iff {K : ℕ} {q : Fin K → ℝ} :
    IsDecisiveAction q ↔ q ∈ stdBasis K := by rfl
theorem isDecisiveAction_basisVec (K : ℕ) (k : Fin K) : IsDecisiveAction (basisVec K k) :=
  basisVec_mem_stdBasis K k
theorem IsDecisiveAction.mem_simplex {K : ℕ} {q : Fin K → ℝ} (hq : IsDecisiveAction q) :
    q ∈ simplex K := stdBasis_subset_simplex K hq

private lemma vecDiv_basisVec_eq_smul {K : ℕ} (k : Fin K) (r : Fin K → ℝ) :
    vecDiv (basisVec K k) r = (1 / r k) • basisVec K k := by
  ext i; simp only [vecDiv_apply, Pi.smul_apply, smul_eq_mul, basisVec_apply]
  split_ifs with h <;> simp [h]

private lemma add_vecDiv_eq_sum_smul {K : ℕ} (s r : Fin K → ℝ) {q : Fin K → ℝ}
    (hq : q ∈ simplex K) : s + vecDiv q r = ∑ k : Fin K, q k • (s + vecDiv (basisVec K k) r) := by
  obtain ⟨_, hq_sum⟩ := mem_simplex_iff.mp hq
  ext i; simp only [Pi.add_apply, vecDiv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, sum_add_distrib, ← sum_mul, hq_sum, one_mul]; congr 1
  have hterm : ∀ k : Fin K, q k * (basisVec K k i / r i) = if i = k then q i / r i else 0 := by
    intro k; rw [basisVec_apply]; split_ifs with h
    · subst h; ring
    · simp
  simp_rw [hterm]; simp

private lemma finite_range_ne {K : ℕ} (hK : 1 ≤ K) (f : Fin K → ℝ) :
    (Set.range f).Nonempty := ⟨f ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩

private lemma sSup_range_lt_of_forall_lt {K : ℕ} (hK : 1 ≤ K) {f : Fin K → ℝ} {c : ℝ}
    (h : ∀ k : Fin K, f k < c) : sSup (Set.range f) < c := by
  obtain ⟨k, hk⟩ := (Set.finite_range f).isCompact.sSup_mem (finite_range_ne hK f)
  exact hk ▸ h k

/-- Decisive-gambler reduction under convexity: if $V : \mathbb{R}^K \to \mathbb{R}$ is convex
and $1 \le K$, then $\sup_{q \in \Delta^{K-1}} V(s + q \oslash r) =
\max_{k \in [K]} V(s + \mathbf{e}_k \oslash r)$. -/
theorem stepWorstCaseLoss_eq_sSup_stdBasis_of_convexOn {K : ℕ} (hK : 1 ≤ K)
    {V : (Fin K → ℝ) → ℝ} (hV : ConvexOn ℝ Set.univ V) (s r : Fin K → ℝ) :
    stepWorstCaseLoss V s r = sSup (Set.range fun k : Fin K ↦ V (s + vecDiv (basisVec K k) r)) := by
  set M := sSup (Set.range fun k : Fin K ↦ V (s + vecDiv (basisVec K k) r))
  have hle_M : ∀ q ∈ simplex K, V (s + vecDiv q r) ≤ M := fun q hq ↦ by
    obtain ⟨hq0, hqs⟩ := mem_simplex_iff.mp hq; rw [add_vecDiv_eq_sum_smul s r hq]
    calc V (∑ k : Fin K, q k • (s + vecDiv (basisVec K k) r))
        ≤ ∑ k : Fin K, q k • V (s + vecDiv (basisVec K k) r) :=
          hV.map_sum_le (fun k _ ↦ hq0 k) hqs (fun _ _ ↦ trivial)
      _ ≤ ∑ k : Fin K, q k * M := sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (le_csSup (Set.finite_range _).bddAbove ⟨k, rfl⟩) (hq0 k)
      _ = M := by rw [← sum_mul, hqs, one_mul]
  rw [stepWorstCaseLoss_def]; exact le_antisymm
    (csSup_le ⟨_, constVec K (K : ℝ)⁻¹, constVec_inv_mem_simplex hK, rfl⟩
      (Set.forall_mem_image.mpr hle_M))
    (csSup_le (finite_range_ne hK _) (forall_mem_range.mpr fun k ↦
      le_csSup ⟨M, Set.forall_mem_image.mpr hle_M⟩ ⟨basisVec K k, basisVec_mem_simplex K k, rfl⟩))

theorem exists_isDecisiveAction_eq_stepWorstCaseLoss_of_convexOn {K : ℕ} (hK : 1 ≤ K)
    {V : (Fin K → ℝ) → ℝ} (hV : ConvexOn ℝ Set.univ V) (s r : Fin K → ℝ) :
    ∃ q_opt, IsDecisiveAction q_opt ∧ V (s + vecDiv q_opt r) = stepWorstCaseLoss V s r := by
  rw [stepWorstCaseLoss_eq_sSup_stdBasis_of_convexOn hK hV s r]
  obtain ⟨k, hk⟩ := (Set.finite_range fun k : Fin K ↦ V (s + vecDiv (basisVec K k) r)).isCompact
    |>.sSup_mem (finite_range_ne hK _)
  exact ⟨basisVec K k, isDecisiveAction_basisVec K k, hk⟩

/-- Value-function representation over decisive gambler actions under convexity. -/
theorem valueFunc_succ_eq_sInf_compactActionCorr_stdBasis_of_convexOn {K H : ℕ} (hK : 1 ≤ K)
    (hV : ConvexOn ℝ Set.univ (valueFunc H K)) (s : Fin K → ℝ) :
    valueFunc (H + 1) K s = sInf ((fun r ↦
      sSup (Set.range fun k : Fin K ↦ valueFunc H K (s + vecDiv (basisVec K k) r))) ''
        compactActionCorr (H + 1) s) := by
  rw [valueFunc_succ_eq_sInf_compactActionCorr hK H s]; congr 1; ext y; simp only [Set.mem_image]
  exact exists_congr fun r ↦ and_congr_right fun _ ↦
    by rw [stepWorstCaseLoss_eq_sSup_stdBasis_of_convexOn hK hV s r]

/-! ### 2. Last-Round Nash Equilibrium and Coordinate-Wise Monotonicity -/

/-- Convexity of the terminal value function $\mathcal{V}_{0,K}(s) = \max_{k \in [K]} s(k)$. -/
theorem convexOn_valueFunc_zero (K : ℕ) : ConvexOn ℝ Set.univ (valueFunc 0 K) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  by_cases hK : 1 ≤ K
  · rw [valueFunc_zero_le_iff hK]; intro k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [le_valueFunc_zero x k, le_valueFunc_zero y k]
  · obtain rfl : K = 0 := by omega
    have h0 : ∀ z : Fin 0 → ℝ, valueFunc 0 0 z = 0 := fun z ↦ by
      rw [valueFunc_zero, show Set.range z = ∅ by ext; simp, Real.sSup_empty]
    simp [h0]

private lemma redistribute_mem_openSimplex {K : ℕ} (hK2 : 2 ≤ K) {r : Fin K → ℝ}
    (hr : r ∈ openSimplex K) (i : Fin K) {r_new : ℝ} (hpos : 0 < r_new) (hlt : r_new < r i) :
    (fun k ↦ if k = i then r_new else r k + (r i - r_new) / ((K : ℝ) - 1)) ∈ openSimplex K := by
  obtain ⟨hr_pos, hr_sum⟩ := mem_openSimplex_iff.mp hr
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK2]
  refine mem_openSimplex_iff.mpr ⟨fun k ↦ ?_, ?_⟩
  · split_ifs <;> linarith [hr_pos k, div_pos (sub_pos.mpr hlt) hK1_pos]
  · rw [← add_sum_erase univ _ (mem_univ i)]; simp only [↓reduceIte]
    have her : ∑ k ∈ univ.erase i,
        (if k = i then r_new else r k + (r i - r_new) / ((K : ℝ) - 1)) =
        (∑ k ∈ univ.erase i, r k) + ((K : ℝ) - 1) * ((r i - r_new) / ((K : ℝ) - 1)) := by
      have hcongr : ∀ k ∈ univ.erase i,
          (if k = i then r_new else r k + (r i - r_new) / ((K : ℝ) - 1)) =
            r k + (r i - r_new) / ((K : ℝ) - 1) := fun k hk ↦ by simp [(mem_erase.mp hk).1]
      rw [sum_congr rfl hcongr, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ i),
        card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    rw [her, show ∑ k ∈ univ.erase i, r k = 1 - r i by linarith [add_sum_erase univ r (mem_univ i)],
      mul_div_cancel₀ _ hK1_pos.ne']; ring

private lemma stepWorstCaseLoss_zero_eq_sSup_add_inv {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ)
    {r : Fin K → ℝ} (hr : r ∈ openSimplex K) :
    stepWorstCaseLoss (valueFunc 0 K) s r = sSup (Set.range fun k : Fin K ↦ s k + 1 / r k) := by
  rw [stepWorstCaseLoss_eq_sSup_stdBasis_of_convexOn hK (convexOn_valueFunc_zero K) s r]
  have hr_pos := (mem_openSimplex_iff.mp hr).1
  refine le_antisymm
    (csSup_le (finite_range_ne hK _) (forall_mem_range.mpr fun k ↦
      (valueFunc_zero_le_iff hK).mpr fun j ↦ ?_))
    (csSup_le (finite_range_ne hK _) (forall_mem_range.mpr fun k ↦ ?_))
  · simp only [Pi.add_apply, vecDiv_apply, basisVec_apply]
    have hj_le := le_csSup (Set.finite_range fun i : Fin K ↦ s i + 1 / r i).bddAbove ⟨j, rfl⟩
    split_ifs with h
    · subst h; linarith
    · rw [zero_div, add_zero]; linarith [one_div_pos.mpr (hr_pos j)]
  · exact (le_valueFunc_zero (s + vecDiv (basisVec K k) r) k).trans'
      (by simp [Pi.add_apply, vecDiv_apply]) |>.trans
      (le_csSup (Set.finite_range _).bddAbove ⟨k, rfl⟩)

private lemma nash_last_round_equalize {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) {r : Fin K → ℝ}
    (hr : r ∈ openSimplex K) (hmin : stepWorstCaseLoss (valueFunc 0 K) s r = valueFunc 1 K s)
    (i : Fin K) : s i + 1 / r i = valueFunc 1 K s := by
  have hr_pos := (mem_openSimplex_iff.mp hr).1
  have hsup := (stepWorstCaseLoss_zero_eq_sSup_add_inv hK s hr).symm.trans hmin
  have hle : ∀ k : Fin K, s k + 1 / r k ≤ valueFunc 1 K s := fun k ↦
    hsup ▸ le_csSup (Set.finite_range fun j : Fin K ↦ s j + 1 / r j).bddAbove ⟨k, rfl⟩
  by_cases hK2 : 2 ≤ K
  · by_contra hne
    have hlt : s i + 1 / r i < valueFunc 1 K s := lt_of_le_of_ne (hle i) hne
    set κ := valueFunc 1 K s - (s i + 1 / r i)
    have hκ : 0 < κ := sub_pos.mpr hlt; have hri : 0 < r i := hr_pos i
    have hden : 0 < 2 + κ * r i := by positivity
    set r_new := 2 * r i / (2 + κ * r i)
    have hr_new_pos : 0 < r_new := div_pos (by linarith) hden
    have hr_new_lt : r_new < r i := (div_lt_iff₀ hden).mpr (by nlinarith [mul_pos hκ hri])
    have hinv_new : 1 / r_new = 1 / r i + κ / 2 := by dsimp [r_new]; field_simp
    let r' : Fin K → ℝ := fun k ↦ if k = i then r_new else r k + (r i - r_new) / ((K : ℝ) - 1)
    have hr' : r' ∈ openSimplex K := redistribute_mem_openSimplex hK2 hr i hr_new_pos hr_new_lt
    have hstep_lt : stepWorstCaseLoss (valueFunc 0 K) s r' < valueFunc 1 K s := by
      rw [stepWorstCaseLoss_zero_eq_sSup_add_inv hK s hr']
      refine sSup_range_lt_of_forall_lt hK fun k ↦ ?_
      by_cases hk : k = i
      · subst hk; simp only [r', ↓reduceIte, hinv_new]; linarith
      · have hr'k : r' k = r k + (r i - r_new) / ((K : ℝ) - 1) := by simp [r', hk]
        have hδ : 0 < (r i - r_new) / ((K : ℝ) - 1) := div_pos (sub_pos.mpr hr_new_lt)
          (by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK2])
        linarith [hle k, one_div_lt_one_div_of_lt (hr_pos k) (by linarith : r k < r' k)]
    linarith [valueFunc_succ_le_stepWorstCaseLoss hK 0 s hr']
  · obtain rfl : K = 1 := by omega
    by_contra hne
    have hlt_all : ∀ k : Fin 1, s k + 1 / r k < valueFunc 1 1 s := fun k ↦
      Subsingleton.elim k i ▸ lt_of_le_of_ne (hle i) hne
    linarith [sSup_range_lt_of_forall_lt le_rfl hlt_all, hsup]

/-- Last-round minimax characterization: existence and uniqueness of the equalizing action
$r^\star \in \mathrm{Int}(\Delta^{K-1})$ attaining $\mathcal{V}_{1,K}(s)$. -/
theorem nash_last_round {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) :
    ∃ r_opt ∈ compactActionCorr 1 s,
      stepWorstCaseLoss (valueFunc 0 K) s r_opt = valueFunc 1 K s ∧
      (∀ k : Fin K, s k + 1 / r_opt k = valueFunc 1 K s) ∧
      (∀ k : Fin K, valueFunc 0 K (s + vecDiv (basisVec K k) r_opt) = valueFunc 1 K s) ∧
      ∀ r ∈ openSimplex K,
        stepWorstCaseLoss (valueFunc 0 K) s r = valueFunc 1 K s → r = r_opt := by
  obtain ⟨r_opt, hrZ, hr_eq⟩ := exists_mem_compactActionCorr_eq_valueFunc hK 0 s
  have hro := compactActionCorr_subset_openSimplex le_rfl hK s hrZ
  have heq : ∀ k : Fin K, s k + 1 / r_opt k = valueFunc 1 K s :=
    nash_last_round_equalize hK s hro hr_eq
  refine ⟨r_opt, hrZ, hr_eq, heq, fun k ↦ le_antisymm
    ((valueFunc_zero_le_iff hK).mpr fun j ↦ ?_) ?_, fun r hr hmin ↦ ?_⟩
  · simp only [Pi.add_apply, vecDiv_apply, basisVec_apply]; split_ifs with h
    · subst h; exact (heq j).le
    · rw [zero_div, add_zero, ← heq j]
      linarith [one_div_pos.mpr ((mem_openSimplex_iff.mp hro).1 j)]
  · exact (le_valueFunc_zero (s + vecDiv (basisVec K k) r_opt) k).trans'
      (by simp only [Pi.add_apply, vecDiv_apply, basisVec_self, heq k]; exact le_rfl)
  · ext k; exact inv_inj.mp (by
      simpa [one_div] using show 1 / r k = 1 / r_opt k by
        linarith [nash_last_round_equalize hK s hr hmin k, heq k])

/-- Strict coordinate-wise monotonicity of $\mathcal{V}_{H,K}$: for $1 \le H$ and $1 \le K$,
$s \prec \hat{s} \implies \mathcal{V}_{H,K}(s) < \mathcal{V}_{H,K}(\hat{s})$. -/
theorem valueFunc_lt_of_lt {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) {s s_hat : Fin K → ℝ}
    (hlt : s < s_hat) : valueFunc H K s < valueFunc H K s_hat := by
  obtain ⟨H', rfl⟩ := Nat.exists_eq_add_of_le' hH; clear hH
  induction H' generalizing s s_hat with
  | zero =>
    rw [Nat.zero_add]; obtain ⟨hle, i, hi_lt⟩ := Pi.lt_def.mp hlt
    obtain ⟨r, hrZ, _, hr_eq, _, _⟩ := nash_last_round hK s
    obtain ⟨r_hat, hr_hatZ, _, hr_hat_eq, _, _⟩ := nash_last_round hK s_hat
    obtain ⟨hr_pos, hr_sum⟩ := mem_openSimplex_iff.mp
      (compactActionCorr_subset_openSimplex le_rfl hK s hrZ)
    obtain ⟨hr_hat_pos, hr_hat_sum⟩ := mem_openSimplex_iff.mp
      (compactActionCorr_subset_openSimplex le_rfl hK s_hat hr_hatZ)
    by_contra hnot_lt; push Not at hnot_lt
    have hcoord_le : ∀ k : Fin K, r k ≤ r_hat k := fun k ↦
      (one_div_le_one_div (hr_hat_pos k) (hr_pos k)).mp (by linarith [hr_eq k, hr_hat_eq k, hle k])
    have hi_r : r i < r_hat i :=
      (one_div_lt_one_div (hr_hat_pos i) (hr_pos i)).mp (by linarith [hr_eq i, hr_hat_eq i, hi_lt])
    linarith [sum_lt_sum (fun k _ ↦ hcoord_le k) ⟨i, mem_univ i, hi_r⟩]
  | succ H' ih =>
    obtain ⟨hle, i, hi_lt⟩ := Pi.lt_def.mp hlt
    obtain ⟨r_hat, hr_hatZ, hr_hat_eq⟩ :=
      exists_mem_compactActionCorr_eq_valueFunc hK (H' + 1) s_hat
    have hr_hat := compactActionCorr_subset_openSimplex (Nat.succ_pos _) hK s_hat hr_hatZ
    have hcont : Continuous (fun q : Fin K → ℝ ↦ valueFunc (H' + 1) K (s + vecDiv q r_hat)) :=
      (continuous_valueFunc (H' + 1) K).comp (continuous_const.add (continuous_pi fun k ↦ by
        simp only [vecDiv_apply]; exact (continuous_apply k).div_const _))
    obtain ⟨q_bar, hq_bar, hq_max⟩ := (isCompact_simplex K).exists_isMaxOn
      ⟨constVec K (K : ℝ)⁻¹, constVec_inv_mem_simplex hK⟩ hcont.continuousOn
    have hstep_eq : stepWorstCaseLoss (valueFunc (H' + 1) K) s r_hat =
        valueFunc (H' + 1) K (s + vecDiv q_bar r_hat) := by
      refine le_antisymm ?_ (le_stepWorstCaseLoss_valueFunc hK (H' + 1) s hr_hat hq_bar)
      rw [stepWorstCaseLoss_def]
      exact csSup_le ⟨_, q_bar, hq_bar, rfl⟩ (Set.forall_mem_image.mpr fun q hq ↦ hq_max hq)
    have hnext_lt : s + vecDiv q_bar r_hat < s_hat + vecDiv q_bar r_hat :=
      Pi.lt_def.mpr ⟨fun k ↦ by simp only [Pi.add_apply]; linarith [hle k],
        i, by simp only [Pi.add_apply]; linarith⟩
    calc valueFunc (H' + 1 + 1) K s
        ≤ stepWorstCaseLoss (valueFunc (H' + 1) K) s r_hat :=
          valueFunc_succ_le_stepWorstCaseLoss hK (H' + 1) s hr_hat
      _ = valueFunc (H' + 1) K (s + vecDiv q_bar r_hat) := hstep_eq
      _ < valueFunc (H' + 1) K (s_hat + vecDiv q_bar r_hat) := ih hnext_lt
      _ ≤ stepWorstCaseLoss (valueFunc (H' + 1) K) s_hat r_hat :=
          le_stepWorstCaseLoss_valueFunc hK (H' + 1) s_hat hr_hat hq_bar
      _ = valueFunc (H' + 1 + 1) K s_hat := hr_hat_eq

/-- Weak coordinate-wise monotonicity of $\mathcal{V}_{H,K}$: for all $H, K \in \mathbb{N}$,
$s \preceq \hat{s} \implies \mathcal{V}_{H,K}(s) \le \mathcal{V}_{H,K}(\hat{s})$. -/
theorem valueFunc_mono {H K : ℕ} {s s_hat : Fin K → ℝ} (hle : s ≤ s_hat) :
    valueFunc H K s ≤ valueFunc H K s_hat := by
  by_cases hK : 1 ≤ K
  · cases H with
    | zero => exact (valueFunc_zero_le_iff hK).mpr fun k ↦ (hle k).trans (le_valueFunc_zero s_hat k)
    | succ H' =>
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (valueFunc_lt_of_lt (Nat.succ_pos H') hK hlt).le
  · obtain rfl : K = 0 := by omega
    rw [Subsingleton.elim s s_hat]

/-! ### 3. Optimal Bookmaker Under Convexity and Convexity of the Value Function -/

private lemma equalize_of_min_under_convexity {K H : ℕ} (hK : 1 ≤ K)
    (hV : ConvexOn ℝ Set.univ (valueFunc H K)) (s : Fin K → ℝ) {r : Fin K → ℝ}
    (hr : r ∈ openSimplex K) (hmin : stepWorstCaseLoss (valueFunc H K) s r = valueFunc (H + 1) K s)
    (i : Fin K) : valueFunc H K (s + vecDiv (basisVec K i) r) = valueFunc (H + 1) K s := by
  cases H with
  | zero =>
    obtain ⟨r_opt, _, _, _, h0_eq, huniq⟩ := nash_last_round hK s
    rw [huniq r hr hmin]; exact h0_eq i
  | succ H' =>
    have hH : 1 ≤ H' + 1 := Nat.succ_pos H'
    set ℓ := valueFunc (H' + 1 + 1) K s
    have hsup := (stepWorstCaseLoss_eq_sSup_stdBasis_of_convexOn hK hV s r).symm.trans hmin
    have hle : ∀ k : Fin K, valueFunc (H' + 1) K (s + vecDiv (basisVec K k) r) ≤ ℓ := fun k ↦
      hsup ▸ le_csSup (Set.finite_range _).bddAbove ⟨k, rfl⟩
    by_cases hK2 : 2 ≤ K
    · by_contra hne
      have hlt_i : valueFunc (H' + 1) K (s + vecDiv (basisVec K i) r) < ℓ :=
        lt_of_le_of_ne (hle i) hne
      have hr_pos := (mem_openSimplex_iff.mp hr).1
      have hri : 0 < r i := hr_pos i
      let g : ℝ → ℝ := fun t ↦ valueFunc (H' + 1) K (s + (1 / t) • basisVec K i)
      have hg_ri : g (r i) = valueFunc (H' + 1) K (s + vecDiv (basisVec K i) r) := by
        dsimp [g]; rw [← vecDiv_basisVec_eq_smul]
      set D := max (1 / r i) (ℓ - s i) + 1
      have hD_gt_inv : 1 / r i < D := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
      have ht₀_pos : 0 < 1 / D := one_div_pos.mpr ((one_div_pos.mpr hri).trans hD_gt_inv)
      have ht₀_lt : 1 / D < r i := by
        simpa using one_div_lt_one_div_of_lt (one_div_pos.mpr hri) hD_gt_inv
      have hg_t₀ : ℓ < g (1 / D) := by
        have hcoord : ℓ < (s + (1 / (1 / D)) • basisVec K i) i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec_self, mul_one,
            one_div_one_div]; linarith [le_max_right (1 / r i) (ℓ - s i)]
        exact hcoord.trans_le ((le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩).trans
          (sSup_range_le_valueFunc hK (H' + 1) _))
      have hg_cont : ContinuousOn g (Set.Icc (1 / D) (r i)) :=
        (continuous_valueFunc (H' + 1) K).comp_continuousOn <|
          continuousOn_const.add ((continuousOn_const.div continuousOn_id
            fun _ ht ↦ (ht₀_pos.trans_le (Set.mem_Icc.mp ht).1).ne').smul continuousOn_const)
      have hm_mem : (g (r i) + ℓ) / 2 ∈ Set.Icc (g (r i)) (g (1 / D)) :=
        ⟨by linarith [hg_ri], by linarith [hg_ri]⟩
      obtain ⟨r_new, hr_new_Icc, hr_new_eq⟩ := intermediate_value_Icc' ht₀_lt.le hg_cont hm_mem
      have hr_new_lt : r_new < r i := lt_of_le_of_ne hr_new_Icc.2 fun heq ↦ by
        rw [heq] at hr_new_eq; linarith [hg_ri]
      let r' : Fin K → ℝ :=
        fun k ↦ if k = i then r_new else r k + (r i - r_new) / ((K : ℝ) - 1)
      have hr' : r' ∈ openSimplex K :=
        redistribute_mem_openSimplex hK2 hr i (ht₀_pos.trans_le hr_new_Icc.1) hr_new_lt
      have hstep_lt : stepWorstCaseLoss (valueFunc (H' + 1) K) s r' < ℓ := by
        rw [stepWorstCaseLoss_eq_sSup_stdBasis_of_convexOn hK hV s r']
        refine sSup_range_lt_of_forall_lt hK fun k ↦ ?_
        by_cases hk : k = i
        · subst hk; rw [vecDiv_basisVec_eq_smul, show r' k = r_new by simp [r']]
          change g r_new < ℓ; rw [hr_new_eq]; linarith [hg_ri]
        · have hδ : 0 < (r i - r_new) / ((K : ℝ) - 1) := div_pos (sub_pos.mpr hr_new_lt)
            (by have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
                linarith)
          have hrk' : r' k = r k + (r i - r_new) / ((K : ℝ) - 1) := by simp [r', hk]
          have hinv_lt : 1 / r' k < 1 / r k := by
            rw [hrk']; exact one_div_lt_one_div_of_lt (hr_pos k) (by linarith)
          have hvec_lt : s + vecDiv (basisVec K k) r' < s + vecDiv (basisVec K k) r := by
            rw [vecDiv_basisVec_eq_smul k r', vecDiv_basisVec_eq_smul k r]
            refine Pi.lt_def.mpr ⟨fun j ↦ ?_, k, ?_⟩
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec_apply]
              split_ifs <;> linarith
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec_self, mul_one]
              linarith
          exact (valueFunc_lt_of_lt hH hK hvec_lt).trans_le (hle k)
      linarith [valueFunc_succ_le_stepWorstCaseLoss hK (H' + 1) s hr']
    · obtain rfl : K = 1 := by omega
      by_contra hne
      have hlt_all : ∀ k : Fin 1, valueFunc (H' + 1) 1 (s + vecDiv (basisVec 1 k) r) < ℓ :=
        fun k ↦ Subsingleton.elim k i ▸ lt_of_le_of_ne (hle i) hne
      linarith [sSup_range_lt_of_forall_lt le_rfl hlt_all, hsup]

private lemma eq_of_equalize_valueFunc {K H : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ)
    {r₁ r₂ : Fin K → ℝ} (hr₁ : r₁ ∈ openSimplex K) (hr₂ : r₂ ∈ openSimplex K) {c₁ c₂ : ℝ}
    (heq₁ : ∀ k : Fin K, valueFunc H K (s + vecDiv (basisVec K k) r₁) = c₁)
    (heq₂ : ∀ k : Fin K, valueFunc H K (s + vecDiv (basisVec K k) r₂) = c₂) : r₁ = r₂ := by
  have hle_of_le : ∀ {x y : Fin K → ℝ} {cx cy : ℝ}, x ∈ openSimplex K → y ∈ openSimplex K →
      (∀ k, valueFunc H K (s + vecDiv (basisVec K k) x) = cx) →
      (∀ k, valueFunc H K (s + vecDiv (basisVec K k) y) = cy) → cx ≤ cy → ∀ k, y k ≤ x k := by
    intro x y cx cy hx hy hx_eq hy_eq hc k
    have hx_pos := (mem_openSimplex_iff.mp hx).1; have hy_pos := (mem_openSimplex_iff.mp hy).1
    by_contra hnot; push Not at hnot
    have hinv_lt : 1 / y k < 1 / x k := one_div_lt_one_div_of_lt (hx_pos k) hnot
    cases H with
    | zero =>
      obtain ⟨k₀, hk₀⟩ := exists_eq_valueFunc_zero hK s; rw [valueFunc_zero] at hk₀
      have hcy_gt : sSup (Set.range s) < cy := by
        rw [← hy_eq k₀]; refine (le_valueFunc_zero (s + vecDiv (basisVec K k₀) y) k₀).trans_lt' ?_
        simp only [hk₀, Pi.add_apply, vecDiv_apply, basisVec_self]
        linarith [one_div_pos.mpr (hy_pos k₀)]
      obtain ⟨j, hj⟩ := exists_eq_valueFunc_zero hK (s + vecDiv (basisVec K k) y)
      rw [hy_eq k] at hj
      have hjk : j = k := by
        by_contra hne
        simp only [Pi.add_apply, vecDiv_apply, basisVec_ne K hne, zero_div, add_zero] at hj
        linarith [le_csSup (Set.finite_range s).bddAbove ⟨j, rfl⟩]
      subst hjk; simp only [Pi.add_apply, vecDiv_apply, basisVec_self] at hj
      have hcx_ge : s j + 1 / x j ≤ cx := by
        rw [← hx_eq j]
        simpa [Pi.add_apply, vecDiv_apply] using le_valueFunc_zero (s + vecDiv (basisVec K j) x) j
      linarith
    | succ H' =>
      have hvec_lt : s + vecDiv (basisVec K k) y < s + vecDiv (basisVec K k) x := by
        rw [vecDiv_basisVec_eq_smul k y, vecDiv_basisVec_eq_smul k x]
        refine Pi.lt_def.mpr ⟨fun j ↦ ?_, k, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec_apply]
          split_ifs <;> linarith
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec_self, mul_one]; linarith
      linarith [valueFunc_lt_of_lt (Nat.succ_pos H') hK hvec_lt, hx_eq k, hy_eq k]
  rcases le_total c₁ c₂ with hc | hc
  · have hle := hle_of_le hr₁ hr₂ heq₁ heq₂ hc
    have hsum : ∑ k : Fin K, r₂ k = ∑ k : Fin K, r₁ k := by
      rw [(mem_openSimplex_iff.mp hr₂).2, (mem_openSimplex_iff.mp hr₁).2]
    ext k; exact ((sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp hsum k (mem_univ k)).symm
  · have hle := hle_of_le hr₂ hr₁ heq₂ heq₁ hc
    have hsum : ∑ k : Fin K, r₁ k = ∑ k : Fin K, r₂ k := by
      rw [(mem_openSimplex_iff.mp hr₁).2, (mem_openSimplex_iff.mp hr₂).2]
    ext k; exact (sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp hsum k (mem_univ k)

/-- Optimal bookmaker action under convexity: if $\mathcal{V}_{H,K}$ is convex and $1 \le K$,
there exists a unique $r^\star \in \mathrm{Int}(\Delta^{K-1})$ attaining $\mathcal{V}_{H+1,K}(s)$;
moreover $r^\star \in \mathcal{Z}_{H+1}(s)$, $\mathcal{V}_{H+1,K}(s) =
\mathcal{V}_{H,K}(s + q \oslash r^\star)$ for all $q \in \mathcal{E}_K$, and any equalizer in
$\mathrm{Int}(\Delta^{K-1})$ coincides with $r^\star$. -/
theorem opt_bookmaker_under_convexity {K H : ℕ} (hK : 1 ≤ K)
    (hV : ConvexOn ℝ Set.univ (valueFunc H K)) (s : Fin K → ℝ) :
    ∃ r_opt ∈ compactActionCorr (H + 1) s,
      stepWorstCaseLoss (valueFunc H K) s r_opt = valueFunc (H + 1) K s ∧
      (∀ q, IsDecisiveAction q → valueFunc (H + 1) K s = valueFunc H K (s + vecDiv q r_opt)) ∧
      (∀ r ∈ openSimplex K,
        stepWorstCaseLoss (valueFunc H K) s r = valueFunc (H + 1) K s → r = r_opt) ∧
      ∀ r ∈ openSimplex K, ∀ c : ℝ,
        (∀ k : Fin K, valueFunc H K (s + vecDiv (basisVec K k) r) = c) → r = r_opt := by
  obtain ⟨r_opt, hrZ, hr_min⟩ := exists_mem_compactActionCorr_eq_valueFunc hK H s
  have hro := compactActionCorr_subset_openSimplex (Nat.succ_pos H) hK s hrZ
  have heq := equalize_of_min_under_convexity hK hV s hro hr_min
  refine ⟨r_opt, hrZ, hr_min, ?_, fun r hr hmin ↦ eq_of_equalize_valueFunc hK s hr hro
    (equalize_of_min_under_convexity hK hV s hr hmin) heq,
    fun r hr c hc ↦ eq_of_equalize_valueFunc hK s hr hro hc heq⟩
  intro q hq; obtain ⟨k, rfl⟩ := mem_stdBasis_iff.mp hq; exact (heq k).symm

/-- Convexity of the Bellman value function: for all $H, K \in \mathbb{N}$, $\mathcal{V}_{H,K}$
is convex on $\mathbb{R}^K$. -/
theorem convexOn_valueFunc (H K : ℕ) : ConvexOn ℝ Set.univ (valueFunc H K) := by
  by_cases hK : 1 ≤ K
  · induction H with
    | zero => exact convexOn_valueFunc_zero K
    | succ H ih =>
      refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · obtain rfl : b = 1 := by linarith
        simp
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · obtain rfl : a = 1 := by linarith
        simp
      obtain ⟨r₁, hr₁Z, _, heq₁, _, _⟩ := opt_bookmaker_under_convexity hK ih s₁
      obtain ⟨r₂, hr₂Z, _, heq₂, _, _⟩ := opt_bookmaker_under_convexity hK ih s₂
      have hr₁ := compactActionCorr_subset_openSimplex (Nat.succ_pos H) hK s₁ hr₁Z
      have hr₂ := compactActionCorr_subset_openSimplex (Nat.succ_pos H) hK s₂ hr₂Z
      let r := a • r₁ + b • r₂
      have hr : r ∈ openSimplex K := convex_openSimplex K hr₁ hr₂ ha hb hab
      refine (valueFunc_succ_le_stepWorstCaseLoss hK H (a • s₁ + b • s₂) hr).trans ?_
      rw [stepWorstCaseLoss_eq_sSup_stdBasis_of_convexOn hK ih _ r]
      refine csSup_le (finite_range_ne hK _) (forall_mem_range.mpr fun k ↦ ?_)
      have hx : 0 < r₁ k := (mem_openSimplex_iff.mp hr₁).1 k
      have hy : 0 < r₂ k := (mem_openSimplex_iff.mp hr₂).1 k
      have hxy_pos : 0 < a * r₁ k + b * r₂ k := by positivity
      have hinv_conv : 1 / (a * r₁ k + b * r₂ k) ≤ a * (1 / r₁ k) + b * (1 / r₂ k) := by
        rw [div_le_iff₀ hxy_pos, ← mul_le_mul_iff_right₀ (mul_pos hx hy)]
        have hid : (a * (1 / r₁ k) + b * (1 / r₂ k)) * (a * r₁ k + b * r₂ k) * (r₁ k * r₂ k) =
            (a * r₂ k + b * r₁ k) * (a * r₁ k + b * r₂ k) := by field_simp
        have hsq : (a * r₂ k + b * r₁ k) * (a * r₁ k + b * r₂ k) -
            (a + b) ^ 2 * (r₁ k * r₂ k) = a * b * (r₁ k - r₂ k) ^ 2 := by ring
        rw [hab] at hsq
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r₁ k - r₂ k))]
      have hcoord_le : (a • s₁ + b • s₂) + vecDiv (basisVec K k) r ≤
          a • (s₁ + vecDiv (basisVec K k) r₁) + b • (s₂ + vecDiv (basisVec K k) r₂) := by
        intro j; simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecDiv_apply,
          basisVec_apply]
        split_ifs with hjk
        · subst hjk; linarith
        · simp [zero_div]
      calc valueFunc H K ((a • s₁ + b • s₂) + vecDiv (basisVec K k) r)
          ≤ valueFunc H K
              (a • (s₁ + vecDiv (basisVec K k) r₁) + b • (s₂ + vecDiv (basisVec K k) r₂)) :=
            valueFunc_mono hcoord_le
        _ ≤ a * valueFunc H K (s₁ + vecDiv (basisVec K k) r₁) +
            b * valueFunc H K (s₂ + vecDiv (basisVec K k) r₂) := ih.2 trivial trivial ha hb hab
        _ = a * valueFunc (H + 1) K s₁ + b * valueFunc (H + 1) K s₂ := by
            rw [← heq₁ (basisVec K k) (isDecisiveAction_basisVec K k),
              ← heq₂ (basisVec K k) (isDecisiveAction_basisVec K k)]
  · obtain rfl : K = 0 := by omega
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    rw [Subsingleton.elim (a • x + b • y) x, Subsingleton.elim y x]; simp [← add_mul, hab]

/-! ### 4. Nash Equilibrium, Optimal Strategy, and Final-Bet Property -/

/-- Nash equilibrium of the online bookmaking game: for $1 \le H$, $1 \le K$, and
$s \in \mathbb{R}^K$, there exists a decisive maximizing gambler bet for every
$r \in \Delta^{K-1}$ and a unique optimal bookmaker odds vector
$r^\star \in \mathrm{Int}(\Delta^{K-1})$ (also unique over $\Delta^{K-1}$ in `EReal`) equalizing
$\mathcal{V}_{H-1,K}(s + q \oslash r^\star) = \mathcal{V}_{H,K}(s)$ over $q \in \mathcal{E}_K$. -/
theorem nash_equilibrium {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (s : Fin K → ℝ) :
    ((∀ r ∈ openSimplex K, ∃ q_opt, IsDecisiveAction q_opt ∧
        valueFunc (H - 1) K (s + vecDiv q_opt r) = stepWorstCaseLoss (valueFunc (H - 1) K) s r) ∧
      ∀ r ∈ simplex K, ∃ q_opt, IsDecisiveAction q_opt ∧
        erealStepPayout (valueFunc (H - 1) K) s r q_opt =
          ⨆ q ∈ simplex K, erealStepPayout (valueFunc (H - 1) K) s r q) ∧
    ∃ r_opt ∈ openSimplex K,
      r_opt ∈ compactActionCorr H s ∧
      stepWorstCaseLoss (valueFunc (H - 1) K) s r_opt = valueFunc H K s ∧
      (∀ q, IsDecisiveAction q →
        valueFunc H K s = valueFunc (H - 1) K (s + vecDiv q r_opt)) ∧
      (∀ r ∈ openSimplex K,
        stepWorstCaseLoss (valueFunc (H - 1) K) s r = valueFunc H K s → r = r_opt) ∧
      (∀ r ∈ simplex K,
        (⨆ q ∈ simplex K, erealStepPayout (valueFunc (H - 1) K) s r q) =
          (valueFunc H K s : EReal) → r = r_opt) ∧
      ∀ r ∈ openSimplex K, ∀ c : ℝ,
        (∀ q, IsDecisiveAction q → valueFunc (H - 1) K (s + vecDiv q r) = c) → r = r_opt := by
  obtain ⟨H', rfl⟩ := Nat.exists_eq_add_of_le' hH; rw [Nat.add_sub_cancel]
  have hconv := convexOn_valueFunc H' K
  refine ⟨⟨fun r _ ↦ exists_isDecisiveAction_eq_stepWorstCaseLoss_of_convexOn hK hconv s r,
    fun r hr ↦ ?_⟩, ?_⟩
  · by_cases hro : r ∈ openSimplex K
    · obtain ⟨q_opt, hq, hmax⟩ :=
        exists_isDecisiveAction_eq_stepWorstCaseLoss_of_convexOn hK hconv s r
      exact ⟨q_opt, hq, by rw [erealStepPayout_of_mem_openSimplex _ s hro,
        iSup_simplex_erealStepPayout_eq_coe hK H' s hro, hmax]⟩
    · have hr_s := mem_simplex_iff.mp hr
      have hnot_open := mt mem_openSimplex_iff.mpr hro; rw [not_and_or] at hnot_open
      rcases hnot_open with hnp | hns
      · push Not at hnp; obtain ⟨k, hrk_le⟩ := hnp
        refine ⟨basisVec K k, isDecisiveAction_basisVec K k, ?_⟩
        rw [iSup_simplex_erealStepPayout_eq_top _ s hr hro, erealStepPayout_def]
        have hex : ∃ i, r i = 0 ∧ 0 < basisVec K k i :=
          ⟨k, le_antisymm hrk_le (hr_s.1 k), by simp [basisVec_self]⟩
        simp [hex]
      · exact (hns hr_s.2).elim
  · obtain ⟨r_opt, hrZ, hr_min, heq, huniq_min, huniq_eq⟩ :=
      opt_bookmaker_under_convexity hK hconv s
    refine ⟨r_opt, compactActionCorr_subset_openSimplex (Nat.succ_pos H') hK s hrZ, hrZ, hr_min,
      heq, huniq_min, fun r hr h_er ↦ ?_,
      fun r hr c hc ↦ huniq_eq r hr c fun k ↦ hc (basisVec K k) (isDecisiveAction_basisVec K k)⟩
    by_cases hro : r ∈ openSimplex K
    · rw [iSup_simplex_erealStepPayout_eq_coe hK H' s hro, EReal.coe_eq_coe_iff] at h_er
      exact huniq_min r hro h_er
    · rw [iSup_simplex_erealStepPayout_eq_top _ s hr hro] at h_er
      exact (EReal.top_ne_coe _ h_er).elim

/-- The unique optimal bookmaker odds vector $r^\star \in \mathrm{Int}(\Delta^{K-1})$ at horizon
$H \ge 1$ and state $s \in \mathbb{R}^K$. -/
noncomputable def nashOptimalAction (H : ℕ) {K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (s : Fin K → ℝ) : Fin K → ℝ := Classical.choose (nash_equilibrium hH hK s).2
theorem nashOptimalAction_def (H : ℕ) {K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (s : Fin K → ℝ) :
    nashOptimalAction H hH hK s = Classical.choose (nash_equilibrium hH hK s).2 := by rfl

theorem nashOptimalAction_mem_openSimplex {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (s : Fin K → ℝ) :
    nashOptimalAction H hH hK s ∈ openSimplex K :=
  (Classical.choose_spec (nash_equilibrium hH hK s).2).1
theorem nashOptimalAction_mem_compactActionCorr {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (s : Fin K → ℝ) : nashOptimalAction H hH hK s ∈ compactActionCorr H s :=
  (Classical.choose_spec (nash_equilibrium hH hK s).2).2.1
theorem stepWorstCaseLoss_nashOptimalAction {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (s : Fin K → ℝ) :
    stepWorstCaseLoss (valueFunc (H - 1) K) s (nashOptimalAction H hH hK s) = valueFunc H K s :=
  (Classical.choose_spec (nash_equilibrium hH hK s).2).2.2.1
theorem valueFunc_add_vecDiv_nashOptimalAction {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (s : Fin K → ℝ) {q : Fin K → ℝ} (hq : IsDecisiveAction q) :
    valueFunc (H - 1) K (s + vecDiv q (nashOptimalAction H hH hK s)) = valueFunc H K s :=
  ((Classical.choose_spec (nash_equilibrium hH hK s).2).2.2.2.1 q hq).symm
theorem valueFunc_add_basisVec_nashOptimalAction {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (s : Fin K → ℝ) (k : Fin K) :
    valueFunc (H - 1) K (s + vecDiv (basisVec K k) (nashOptimalAction H hH hK s)) =
      valueFunc H K s :=
  valueFunc_add_vecDiv_nashOptimalAction hH hK s (isDecisiveAction_basisVec K k)
theorem eq_nashOptimalAction_of_stepWorstCaseLoss_eq {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {s r : Fin K → ℝ} (hr : r ∈ openSimplex K)
    (hmin : stepWorstCaseLoss (valueFunc (H - 1) K) s r = valueFunc H K s) :
    r = nashOptimalAction H hH hK s :=
  (Classical.choose_spec (nash_equilibrium hH hK s).2).2.2.2.2.1 r hr hmin
theorem eq_nashOptimalAction_of_forall_isDecisiveAction_eq {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {s r : Fin K → ℝ} (hr : r ∈ openSimplex K) {c : ℝ}
    (heq : ∀ q, IsDecisiveAction q → valueFunc (H - 1) K (s + vecDiv q r) = c) :
    r = nashOptimalAction H hH hK s :=
  (Classical.choose_spec (nash_equilibrium hH hK s).2).2.2.2.2.2.2 r hr c heq

/-- Recursive Nash-optimal sequential bookmaker strategy $\Psi^{\star,H}$ playing
`nashOptimalAction` at every visited state. -/
noncomputable def nashOptimalStrategy :
    (H : ℕ) → {K : ℕ} → (1 ≤ K) → (Fin K → ℝ) → BookmakerStrategy K H
  | 0, _, _, _ => .nil
  | H + 1, _, hK, s =>
      let r := nashOptimalAction (H + 1) (Nat.succ_pos H) hK s
      .cons r (nashOptimalAction_mem_openSimplex (Nat.succ_pos H) hK s)
        fun q₀ ↦ nashOptimalStrategy H hK (s + vecDiv q₀ r)
theorem nashOptimalStrategy_zero {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) :
    nashOptimalStrategy 0 hK s = .nil := by rfl
theorem nashOptimalStrategy_succ (H : ℕ) {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) :
    nashOptimalStrategy (H + 1) hK s =
      .cons (nashOptimalAction (H + 1) (Nat.succ_pos H) hK s)
        (nashOptimalAction_mem_openSimplex (Nat.succ_pos H) hK s)
        (fun q₀ ↦ nashOptimalStrategy H hK
          (s + vecDiv q₀ (nashOptimalAction (H + 1) (Nat.succ_pos H) hK s))) := by rfl

theorem worstCaseOutcomePayout_nashOptimalStrategy_le_valueFunc (H : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (s : Fin K → ℝ) {q : Fin H → Fin K → ℝ} (hq : ∀ h, q h ∈ simplex K) :
    worstCaseOutcomePayout s (nashOptimalStrategy H hK s) q ≤ valueFunc H K s := by
  induction H generalizing s with
  | zero => rw [nashOptimalStrategy_zero, worstCaseOutcomePayout_def, valueFunc_zero]
            exact le_of_eq (congrArg sSup (by ext y; simp [totalPayout_nil]))
  | succ H ih =>
    rw [nashOptimalStrategy_succ, worstCaseOutcomePayout_cons]
    exact (ih _ fun h ↦ hq h.succ).trans <| (le_stepWorstCaseLoss_valueFunc hK H s
      (nashOptimalAction_mem_openSimplex (Nat.succ_pos H) hK s) (hq 0)).trans
      (stepWorstCaseLoss_nashOptimalAction (Nat.succ_pos H) hK s).le
/-- Constant worst-case payout along decisive paths. -/
theorem worstCaseOutcomePayout_nashOptimalStrategy_eq_valueFunc (H : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (s : Fin K → ℝ) {q : Fin H → Fin K → ℝ} (hq : ∀ h, IsDecisiveAction (q h)) :
    worstCaseOutcomePayout s (nashOptimalStrategy H hK s) q = valueFunc H K s := by
  induction H generalizing s with
  | zero => rw [nashOptimalStrategy_zero, worstCaseOutcomePayout_def, valueFunc_zero]
            congr 1; ext y; simp [totalPayout_nil]
  | succ H ih =>
    rw [nashOptimalStrategy_succ, worstCaseOutcomePayout_cons,
      ih _ (q := Fin.tail q) fun h ↦ hq h.succ]
    exact valueFunc_add_vecDiv_nashOptimalAction (Nat.succ_pos H) hK s (hq 0)

theorem erealStrategyLoss_nashOptimalStrategy (H : ℕ) {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) :
    erealStrategyLoss s (nashOptimalStrategy H hK s) = (valueFunc H K s : EReal) := by
  rw [erealStrategyLoss_def]
  refine le_antisymm (iSup₂_le fun q hq ↦ EReal.coe_le_coe_iff.mpr
      (worstCaseOutcomePayout_nashOptimalStrategy_le_valueFunc H hK s hq)) ?_
  let q₀ : Fin H → Fin K → ℝ := fun _ ↦ basisVec K ⟨0, by omega⟩
  refine le_iSup₂_of_le q₀ (fun _ ↦ basisVec_mem_simplex K _) ?_
  rw [worstCaseOutcomePayout_nashOptimalStrategy_eq_valueFunc H hK s
    (fun _ ↦ isDecisiveAction_basisVec K _)]

theorem strategyLoss_nashOptimalStrategy (H : ℕ) {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) :
    strategyLoss s (nashOptimalStrategy H hK s) = valueFunc H K s := by
  rw [strategyLoss_def]
  let q₀ : Fin H → Fin K → ℝ := fun _ ↦ basisVec K ⟨0, by omega⟩
  have hq₀ : ∀ h : Fin H, q₀ h ∈ simplex K := fun _ ↦ basisVec_mem_simplex K _
  have hbdd : BddAbove (worstCaseOutcomePayout s (nashOptimalStrategy H hK s) ''
      {q : Fin H → Fin K → ℝ | ∀ h, q h ∈ simplex K}) :=
    ⟨valueFunc H K s, Set.forall_mem_image.mpr fun _ hq ↦
      worstCaseOutcomePayout_nashOptimalStrategy_le_valueFunc H hK s hq⟩
  refine le_antisymm (csSup_le ⟨_, q₀, hq₀, rfl⟩ (Set.forall_mem_image.mpr fun _ hq ↦
      worstCaseOutcomePayout_nashOptimalStrategy_le_valueFunc H hK s hq)) ?_
  exact (worstCaseOutcomePayout_nashOptimalStrategy_eq_valueFunc H hK s
    fun _ ↦ isDecisiveAction_basisVec K ⟨0, by omega⟩) ▸ le_csSup hbdd ⟨q₀, hq₀, rfl⟩

theorem strategyLoss_nashOptimalStrategy_eq_opportunisticOptimalLoss (H : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (s : Fin K → ℝ) :
    strategyLoss s (nashOptimalStrategy H hK s) = opportunisticOptimalLoss H K s := by
  rw [strategyLoss_nashOptimalStrategy H hK s, valueFunc_eq_opportunisticOptimalLoss hK H s]

/-- Under any decisive betting sequence, the maximizing outcome index at termination is the
outcome selected by the gambler's final bet $q_H = \mathbf{e}_k$. -/
theorem last_gamblers_bet (H : ℕ) {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ)
    {q : Fin (H + 1) → Fin K → ℝ} (hq : ∀ h, IsDecisiveAction (q h)) {k : Fin K}
    (hlast : q (Fin.last H) = basisVec K k) :
    totalPayout s (nashOptimalStrategy (H + 1) hK s) q k = valueFunc (H + 1) K s ∧
      ∀ j : Fin K, j ≠ k →
        totalPayout s (nashOptimalStrategy (H + 1) hK s) q j < valueFunc (H + 1) K s := by
  induction H generalizing s with
  | zero =>
    rw [nashOptimalStrategy_succ]
    have hq0 : q 0 = basisVec K k := hlast
    set r := nashOptimalAction (0 + 1) (Nat.succ_pos 0) hK s
    obtain ⟨r_opt, _, _, heq_opt, _, huniq_opt⟩ := nash_last_round hK s
    have hr_eq : r = r_opt := huniq_opt r (nashOptimalAction_mem_openSimplex (Nat.succ_pos 0) hK s)
      (stepWorstCaseLoss_nashOptimalAction (Nat.succ_pos 0) hK s)
    have hr_pos := (mem_openSimplex_iff.mp
      (nashOptimalAction_mem_openSimplex (Nat.succ_pos 0) hK s)).1
    refine ⟨?_, fun j hjk ↦ ?_⟩
    · rw [totalPayout_cons, nashOptimalStrategy_zero, totalPayout_nil]
      simp only [hq0, Pi.add_apply, vecDiv_apply, basisVec_self]
      rw [show nashOptimalAction (0 + 1) (Nat.succ_pos 0) hK s = r_opt from hr_eq]; exact heq_opt k
    · rw [totalPayout_cons, nashOptimalStrategy_zero, totalPayout_nil]
      simp only [hq0, Pi.add_apply, vecDiv_apply, basisVec_ne K hjk, zero_div, add_zero,
        ← heq_opt j]
      have hro_pos : 0 < r_opt j := hr_eq ▸ hr_pos j
      linarith [one_div_pos.mpr hro_pos]
  | succ H ih =>
    rw [nashOptimalStrategy_succ]
    set r := nashOptimalAction (H + 1 + 1) (Nat.succ_pos (H + 1)) hK s
    obtain ⟨hk_eq, hj_lt⟩ := ih (s + vecDiv (q 0) r) (q := Fin.tail q) (fun h ↦ hq h.succ) hlast
    have hv_eq : valueFunc (H + 1) K (s + vecDiv (q 0) r) = valueFunc (H + 1 + 1) K s :=
      valueFunc_add_vecDiv_nashOptimalAction (Nat.succ_pos (H + 1)) hK s (hq 0)
    exact ⟨by rw [totalPayout_cons, hk_eq, hv_eq],
      fun j hjk ↦ by rw [totalPayout_cons, ← hv_eq]; exact hj_lt j hjk⟩

/-! ### 5. Equivalence Between Optimal Loss and the Bellman-Pareto Frontier -/

/-- For $1 \le H$ and $1 \le K$, `nashOptimalStrategy H hK s` achieves
$\mathcal{V}_{H,K}(s)\mathbf{1}_K - s$. -/
theorem achievesResidualVec_nashOptimalStrategy {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (s : Fin K → ℝ) :
    AchievesResidualVec (nashOptimalStrategy H hK s) (constVec K (valueFunc H K s) - s) := by
  obtain ⟨H', rfl⟩ := Nat.exists_eq_add_of_le' hH
  exact achievesResidualVec_of_totalPayout_eq fun q hq k hlast ↦
    (last_gamblers_bet H' hK s hq hlast).1
theorem constVec_valueFunc_sub_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (s : Fin K → ℝ) : constVec K (valueFunc H K s) - s ∈ bellmanParetoFrontier H K :=
  mem_bellmanParetoFrontier_iff.mpr
    ⟨nashOptimalStrategy H hK s, achievesResidualVec_nashOptimalStrategy hH hK s⟩
/-- For $1 \le H$, $1 \le K$, and any $s \in \mathbb{R}^K$,
$L^\star_{H,K}(s)\mathbf{1}_K - s \in \mathfrak{P}_{H,K}$. -/
theorem constVec_opportunisticOptimalLoss_sub_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    (hK : 1 ≤ K) (s : Fin K → ℝ) :
    constVec K (opportunisticOptimalLoss H K s) - s ∈ bellmanParetoFrontier H K := by
  rw [← valueFunc_eq_opportunisticOptimalLoss hK H s]
  exact constVec_valueFunc_sub_mem_bellmanParetoFrontier hH hK s

/-- Identity connecting `nashOptimalAction` to `optimalOdds` on
$\mathcal{V}_{H,K}(s)\mathbf{1}_K - s$. -/
theorem nashOptimalAction_eq_optimalOdds {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (s : Fin K → ℝ) :
    nashOptimalAction H hH hK s = optimalOdds H (constVec K (valueFunc H K s) - s) := by
  obtain ⟨H', rfl⟩ := Nat.exists_eq_add_of_le' hH
  have hach := achievesResidualVec_nashOptimalStrategy (Nat.succ_pos H') hK s
  rw [nashOptimalStrategy_succ] at hach; ext k
  exact firstAction_eq_optimalOdds_of_achievesResidualVec
    (nashOptimalAction_mem_openSimplex (Nat.succ_pos H') hK s) hach k

theorem valueFunc_neg_eq_zero_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) : valueFunc H K (-v) = 0 := by
  set L := valueFunc H K (-v)
  have hw := constVec_valueFunc_sub_mem_bellmanParetoFrontier hH hK (-v)
  rcases lt_trichotomy L 0 with hlt | heq | hgt
  · exfalso; exact not_mem_bellmanParetoFrontier_of_gt hH hv (Pi.lt_def.mpr ⟨fun k ↦ by
      simp [constVec_apply]; linarith, ⟨0, by omega⟩, by simp [constVec_apply]; linarith⟩) hw
  · exact heq
  · exfalso; exact not_mem_bellmanParetoFrontier_of_lt hH hv (Pi.lt_def.mpr ⟨fun k ↦ by
      simp [constVec_apply]; linarith, ⟨0, by omega⟩, by simp [constVec_apply]; linarith⟩) hw

/-- For $1 \le H$, $1 \le K$, and $v \in \mathfrak{P}_{H,K}$, $L^\star_{H,K}(-v) = 0$. -/
theorem opportunisticOptimalLoss_neg_eq_zero_of_mem_bellmanParetoFrontier {H K : ℕ} (hH : 1 ≤ H)
    (hK : 1 ≤ K) {v : Fin K → ℝ} (hv : v ∈ bellmanParetoFrontier H K) :
    opportunisticOptimalLoss H K (-v) = 0 := by
  rw [← valueFunc_eq_opportunisticOptimalLoss hK H (-v)]
  exact valueFunc_neg_eq_zero_of_mem_bellmanParetoFrontier hH hK hv

/-- **Bellman-Pareto characterization of $\mathcal{V}_{H,K}(s)$**: for $1 \le H$ and $1 \le K$,
$L\mathbf{1}_K - s \in \mathfrak{P}_{H,K} \iff L = \mathcal{V}_{H,K}(s)$. -/
theorem mem_bellmanParetoFrontier_iff_valueFunc_eq {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {s : Fin K → ℝ} {L : ℝ} :
    constVec K L - s ∈ bellmanParetoFrontier H K ↔ L = valueFunc H K s := by
  refine ⟨fun hv ↦ ?_, fun hL ↦ hL ▸ constVec_valueFunc_sub_mem_bellmanParetoFrontier hH hK s⟩
  have h0 := valueFunc_neg_eq_zero_of_mem_bellmanParetoFrontier hH hK hv
  have hneg : -(constVec K L - s) = s + constVec K (-L) := by
    ext k; simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, constVec_apply]; ring
  rw [hneg, valueFunc_add_constVec hK H s (-L)] at h0; linarith

/-- **Bellman-Pareto characterization of $L^\star_{H,K}(s)$**: for $1 \le H$ and $1 \le K$,
$L\mathbf{1}_K - s \in \mathfrak{P}_{H,K} \iff L = L^\star_{H,K}(s)$. -/
theorem mem_bellmanParetoFrontier_iff_opportunisticOptimalLoss_eq {H K : ℕ} (hH : 1 ≤ H)
    (hK : 1 ≤ K) {s : Fin K → ℝ} {L : ℝ} :
    constVec K L - s ∈ bellmanParetoFrontier H K ↔ L = opportunisticOptimalLoss H K s := by
  rw [mem_bellmanParetoFrontier_iff_valueFunc_eq hH hK, valueFunc_eq_opportunisticOptimalLoss hK H]

end Papers.arxiv_2506_16253
