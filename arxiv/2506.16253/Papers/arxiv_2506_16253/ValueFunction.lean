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

public import Papers.arxiv_2506_16253.Defs

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Bellman Value Function, Dynamic Programming, and Compact Action Continuity

This module formalizes the recursive Bellman value function $\mathcal{V}_{H,K}(s)$, its
extended-real boundary-odds bridge over $\Delta^{K-1}$, equivalence with $L^\star_{H,K}(s)$ and
history-dependent bookmaker strategies, uniform state translation, and continuity via the compact
action correspondence $\mathcal{Z}_H(s)$ and Berge's maximum theorem.

## Main declarations

- `Papers.arxiv_2506_16253.stepWorstCaseLoss`, `Papers.arxiv_2506_16253.valueFunc`,
  `Papers.arxiv_2506_16253.erealStepPayout`,
  `Papers.arxiv_2506_16253.iInf_simplex_erealStepPayout_eq_valueFunc`,
  `Papers.arxiv_2506_16253.historyOddsSeq`, `Papers.arxiv_2506_16253.erealHistoryStrategyLoss`,
  `Papers.arxiv_2506_16253.sInf_historyBookmakerStrategy_eq_opportunisticOptimalLoss`,
  `Papers.arxiv_2506_16253.valueFunc_eq_opportunisticOptimalLoss`,
  `Papers.arxiv_2506_16253.valueFunc_zero_vec_eq_optimalBookmakingLoss`,
  `Papers.arxiv_2506_16253.valueFunc_add_constVec`,
  `Papers.arxiv_2506_16253.optimal_bookmaker_state_shift`,
  `Papers.arxiv_2506_16253.omegaLowerBound`, `Papers.arxiv_2506_16253.compactActionCorr`,
  `Papers.arxiv_2506_16253.isContinuousCorrespondence_compactActionCorr`,
  `Papers.arxiv_2506_16253.valueFunc_succ_eq_sInf_compactActionCorr`,
  `Papers.arxiv_2506_16253.exists_mem_compactActionCorr_eq_valueFunc`,
  `Papers.arxiv_2506_16253.continuous_valueFunc`.

## Source correspondence

Source file: `main.tex` (`arXiv:2506.16253v1`): Sections 2.2–2.3,
4.1, Appendix B–B.1, and Appendix E.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16253

open Finset Filter Set Topology

/-! ### 1. Bellman Value Function and Naive Uniform Bounds -/

/-- Worst-case one-step continuation value $\sup_{q \in \Delta^{K-1}} V(s + q \oslash r)$. -/
noncomputable def stepWorstCaseLoss {K : ℕ} (V : (Fin K → ℝ) → ℝ) (s r : Fin K → ℝ) : ℝ :=
  sSup ((fun q ↦ V (s + vecDiv q r)) '' simplex K)
theorem stepWorstCaseLoss_def {K : ℕ} (V : (Fin K → ℝ) → ℝ) (s r : Fin K → ℝ) :
    stepWorstCaseLoss V s r = sSup ((fun q ↦ V (s + vecDiv q r)) '' simplex K) := by rfl

/-- The recursive Bellman value function $\mathcal{V}_{H,K}(s)$. -/
noncomputable def valueFunc : ℕ → (K : ℕ) → (Fin K → ℝ) → ℝ
  | 0, _, s => sSup (Set.range s)
  | H + 1, K, s => sInf (stepWorstCaseLoss (valueFunc H K) s '' openSimplex K)
theorem valueFunc_zero (K : ℕ) (s : Fin K → ℝ) : valueFunc 0 K s = sSup (Set.range s) := by rfl
theorem valueFunc_succ (H K : ℕ) (s : Fin K → ℝ) :
    valueFunc (H + 1) K s = sInf (stepWorstCaseLoss (valueFunc H K) s '' openSimplex K) := by rfl

private lemma range_ne {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) : (Set.range s).Nonempty :=
  ⟨s ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩

theorem le_valueFunc_zero {K : ℕ} (s : Fin K → ℝ) (k : Fin K) : s k ≤ valueFunc 0 K s := by
  rw [valueFunc_zero]; exact le_csSup (Set.finite_range s).bddAbove ⟨k, rfl⟩
theorem valueFunc_zero_le_iff {K : ℕ} (hK : 1 ≤ K) {s : Fin K → ℝ} {c : ℝ} :
    valueFunc 0 K s ≤ c ↔ ∀ k : Fin K, s k ≤ c := by
  rw [valueFunc_zero]; exact ⟨fun h k ↦ (le_csSup (Set.finite_range s).bddAbove ⟨k, rfl⟩).trans h,
    fun h ↦ csSup_le (range_ne hK s) (forall_mem_range.mpr h)⟩
theorem exists_eq_valueFunc_zero {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) :
    ∃ k : Fin K, valueFunc 0 K s = s k := by
  rw [valueFunc_zero]
  obtain ⟨k, hk⟩ := (Set.finite_range s).isCompact.sSup_mem (range_ne hK s); exact ⟨k, hk.symm⟩
theorem sInf_range_le {K : ℕ} (s : Fin K → ℝ) (k : Fin K) : sInf (Set.range s) ≤ s k :=
  csInf_le (Set.finite_range s).bddBelow ⟨k, rfl⟩
theorem exists_eq_sInf_range {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) :
    ∃ k : Fin K, sInf (Set.range s) = s k := by
  obtain ⟨k, hk⟩ := (Set.finite_range s).isCompact.sInf_mem (range_ne hK s); exact ⟨k, hk.symm⟩

private lemma simplex_coord_le_one {K : ℕ} {q : Fin K → ℝ} (hq : q ∈ simplex K) (k : Fin K) :
    q k ≤ 1 := by
  obtain ⟨hq0, hqs⟩ := mem_simplex_iff.mp hq; rw [← hqs]
  exact single_le_sum (fun i _ ↦ hq0 i) (mem_univ k)

private lemma bddAbove_step_of_upper {K : ℕ} (hK : 1 ≤ K) {V : (Fin K → ℝ) → ℝ} {C : ℝ}
    (hV : ∀ s, V s ≤ sSup (Set.range s) + C) (s : Fin K → ℝ) {r : Fin K → ℝ}
    (hr : r ∈ openSimplex K) : BddAbove ((fun q ↦ V (s + vecDiv q r)) '' simplex K) := by
  refine ⟨sSup (Set.range s) + sSup (Set.range fun k : Fin K ↦ 1 / r k) + C,
    Set.forall_mem_image.mpr fun q hq ↦ (hV _).trans
      (add_le_add_left (csSup_le (range_ne hK _) (forall_mem_range.mpr fun k ↦ ?_)) C)⟩
  have hqr := div_le_div_of_nonneg_right (simplex_coord_le_one hq k)
    ((mem_openSimplex_iff.mp hr).1 k).le
  simp only [Pi.add_apply, vecDiv_apply]; linarith [le_csSup (Set.finite_range s).bddAbove
    ⟨k, rfl⟩, le_csSup (Set.finite_range fun i : Fin K ↦ 1 / r i).bddAbove ⟨k, rfl⟩]

private lemma stepWorstCaseLoss_unif_le_of_upper {K : ℕ} (hK : 1 ≤ K) {V : (Fin K → ℝ) → ℝ}
    {C : ℝ} (hV : ∀ s, V s ≤ sSup (Set.range s) + C) (s : Fin K → ℝ) :
    stepWorstCaseLoss V s (constVec K (K : ℝ)⁻¹) ≤ sSup (Set.range s) + (K : ℝ) + C := by
  rw [stepWorstCaseLoss_def]
  refine csSup_le ⟨_, constVec K (K : ℝ)⁻¹, constVec_inv_mem_simplex hK, rfl⟩
    (Set.forall_mem_image.mpr fun q hq ↦ (hV _).trans
      (add_le_add_left (csSup_le (range_ne hK _) (forall_mem_range.mpr fun k ↦ ?_)) C))
  simp only [Pi.add_apply, vecDiv_apply, constVec_apply, div_inv_eq_mul]
  nlinarith [le_csSup (Set.finite_range s).bddAbove ⟨k, rfl⟩, simplex_coord_le_one hq k,
    Nat.cast_nonneg (α := ℝ) K]

private lemma step_lower_of_bounds {K : ℕ} (hK : 1 ≤ K) {H : ℕ}
    (h_lo : ∀ s, sSup (Set.range s) + (H : ℝ) ≤ valueFunc H K s)
    (h_hi : ∀ s, valueFunc H K s ≤ sSup (Set.range s) + (H : ℝ) * (K : ℝ))
    (s : Fin K → ℝ) {r : Fin K → ℝ} (hr : r ∈ openSimplex K) :
    sSup (Set.range s) + ((H + 1 : ℕ) : ℝ) ≤ stepWorstCaseLoss (valueFunc H K) s r := by
  obtain ⟨k₀, hk₀⟩ := exists_eq_valueFunc_zero hK s; rw [valueFunc_zero] at hk₀
  have h1_inv := one_le_one_div ((mem_openSimplex_iff.mp hr).1 k₀)
    (simplex_coord_le_one (openSimplex_subset_simplex K hr) k₀)
  have hk₀_le : sSup (Set.range s) + 1 ≤ sSup (Set.range (s + vecDiv (basisVec K k₀) r)) := by
    refine (le_csSup (Set.finite_range _).bddAbove ⟨k₀, rfl⟩).trans' ?_
    simp only [hk₀, Pi.add_apply, vecDiv_apply, basisVec_self]; linarith
  rw [stepWorstCaseLoss_def]; refine (le_csSup (bddAbove_step_of_upper hK h_hi s hr)
    ⟨basisVec K k₀, basisVec_mem_simplex K k₀, rfl⟩).trans' ?_
  push_cast; linarith [h_lo (s + vecDiv (basisVec K k₀) r)]

private lemma valueFunc_bounds_aux {K : ℕ} (hK : 1 ≤ K) (H : ℕ) :
    (∀ s : Fin K → ℝ, sSup (Set.range s) + (H : ℝ) ≤ valueFunc H K s) ∧
    (∀ s : Fin K → ℝ, valueFunc H K s ≤ sSup (Set.range s) + (H : ℝ) * (K : ℝ)) := by
  induction H with
  | zero => exact ⟨fun s ↦ by simp [valueFunc_zero], fun s ↦ by simp [valueFunc_zero]⟩
  | succ H ih =>
    refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [valueFunc_succ]; exact le_csInf
        ⟨_, constVec K (K : ℝ)⁻¹, constVec_inv_mem_openSimplex hK, rfl⟩
        (Set.forall_mem_image.mpr fun _ hr ↦ step_lower_of_bounds hK ih.1 ih.2 s hr)
    · rw [valueFunc_succ]
      have h_bdd : BddBelow (stepWorstCaseLoss (valueFunc H K) s '' openSimplex K) :=
        ⟨sSup (Set.range s) + ((H + 1 : ℕ) : ℝ),
          Set.forall_mem_image.mpr fun _ hr ↦ step_lower_of_bounds hK ih.1 ih.2 s hr⟩
      refine (csInf_le h_bdd ⟨constVec K (K : ℝ)⁻¹, constVec_inv_mem_openSimplex hK, rfl⟩).trans ?_
      have hunif := stepWorstCaseLoss_unif_le_of_upper hK ih.2 s; push_cast; linarith

/-- **Lower bound on the Bellman value function**: $\max_k s(k) + H \le \mathcal{V}_{H,K}(s)$. -/
theorem sSup_range_add_le_valueFunc {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ) :
    sSup (Set.range s) + (H : ℝ) ≤ valueFunc H K s := (valueFunc_bounds_aux hK H).1 s
theorem sSup_range_le_valueFunc {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ) :
    sSup (Set.range s) ≤ valueFunc H K s := by
  linarith [sSup_range_add_le_valueFunc hK H s, Nat.cast_nonneg (α := ℝ) H]
theorem sInf_range_add_le_valueFunc {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ) :
    sInf (Set.range s) + (H : ℝ) ≤ valueFunc H K s := by
  have hk0 : Fin K := ⟨0, by omega⟩
  linarith [sInf_range_le s hk0, le_csSup (Set.finite_range s).bddAbove ⟨hk0, rfl⟩,
    sSup_range_add_le_valueFunc hK H s]

/-- Naive uniform upper bound $\mathcal{V}_{H,K}(s) \le \max_{k \in [K]} s(k) + H K$. -/
theorem valueFunc_le_sSup_range_add_mul {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ) :
    valueFunc H K s ≤ sSup (Set.range s) + (H : ℝ) * (K : ℝ) := (valueFunc_bounds_aux hK H).2 s
theorem bddAbove_image_simplex_valueFunc {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ)
    {r : Fin K → ℝ} (hr : r ∈ openSimplex K) :
    BddAbove ((fun q ↦ valueFunc H K (s + vecDiv q r)) '' simplex K) :=
  bddAbove_step_of_upper hK (valueFunc_le_sSup_range_add_mul hK H) s hr
theorem le_stepWorstCaseLoss_valueFunc {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ)
    {r : Fin K → ℝ} (hr : r ∈ openSimplex K) {q : Fin K → ℝ} (hq : q ∈ simplex K) :
    valueFunc H K (s + vecDiv q r) ≤ stepWorstCaseLoss (valueFunc H K) s r := by
  rw [stepWorstCaseLoss_def]
  exact le_csSup (bddAbove_image_simplex_valueFunc hK H s hr) ⟨q, hq, rfl⟩
theorem bddBelow_image_openSimplex_stepWorstCaseLoss {K : ℕ} (hK : 1 ≤ K) (H : ℕ)
    (s : Fin K → ℝ) : BddBelow (stepWorstCaseLoss (valueFunc H K) s '' openSimplex K) :=
  ⟨sSup (Set.range s) + ((H + 1 : ℕ) : ℝ), Set.forall_mem_image.mpr fun _ hr ↦
    step_lower_of_bounds hK (sSup_range_add_le_valueFunc hK H)
      (valueFunc_le_sSup_range_add_mul hK H) s hr⟩
theorem valueFunc_succ_le_stepWorstCaseLoss {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ)
    {r : Fin K → ℝ} (hr : r ∈ openSimplex K) :
    valueFunc (H + 1) K s ≤ stepWorstCaseLoss (valueFunc H K) s r := by
  rw [valueFunc_succ]
  exact csInf_le (bddBelow_image_openSimplex_stepWorstCaseLoss hK H s) ⟨r, hr, rfl⟩

/-! ### 2. Totalization-Safe Extended-Real Boundary-Odds Bridge -/

/-- Extended-real one-step continuation payout assigning `⊤` whenever $r(k) = 0$ and $q(k) > 0$. -/
noncomputable def erealStepPayout {K : ℕ} (V : (Fin K → ℝ) → ℝ) (s r q : Fin K → ℝ) : EReal :=
  if ∃ k, r k = 0 ∧ 0 < q k then ⊤ else (V (s + vecDiv q r) : EReal)
theorem erealStepPayout_def {K : ℕ} (V : (Fin K → ℝ) → ℝ) (s r q : Fin K → ℝ) :
    erealStepPayout V s r q =
      if ∃ k, r k = 0 ∧ 0 < q k then ⊤ else (V (s + vecDiv q r) : EReal) := by rfl
@[simp] theorem erealStepPayout_of_mem_openSimplex {K : ℕ} (V : (Fin K → ℝ) → ℝ) (s : Fin K → ℝ)
    {r : Fin K → ℝ} (hr : r ∈ openSimplex K) (q : Fin K → ℝ) :
    erealStepPayout V s r q = (V (s + vecDiv q r) : EReal) := by
  rw [erealStepPayout_def]; split_ifs with h
  · rcases h with ⟨k, hrk, _⟩; linarith [(mem_openSimplex_iff.mp hr).1 k]
  · rfl

private lemma iSup_coe_eq_coe_sSup {α : Type*} {S : Set α} (hne : S.Nonempty) {f : α → ℝ}
    (hbdd : BddAbove (f '' S)) : (⨆ x ∈ S, (f x : EReal)) = ((sSup (f '' S) : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩)) ?_
  rcases hne with ⟨x₀, hx₀⟩; generalize hy : (⨆ x ∈ S, (f x : EReal)) = y
  have hx₀_le : (f x₀ : EReal) ≤ y := hy ▸ le_iSup₂_of_le x₀ hx₀ le_rfl
  induction y using EReal.rec with
  | bot => exact (not_le_of_gt (EReal.bot_lt_coe (f x₀)) hx₀_le).elim
  | top => exact le_top
  | coe _ =>
    exact EReal.coe_le_coe_iff.mpr (csSup_le ⟨f x₀, x₀, hx₀, rfl⟩
      (Set.forall_mem_image.mpr fun x hx ↦
        EReal.coe_le_coe_iff.mp (hy ▸ le_iSup₂_of_le x hx le_rfl)))
private lemma ereal_le_coe_of_forall_pos_add {a : EReal} {b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((b + ε : ℝ) : EReal)) : a ≤ (b : EReal) := by
  induction a using EReal.rec with
  | bot => exact bot_le
  | top => exact (not_le_of_gt (EReal.coe_lt_top (b + 1)) (h 1 zero_lt_one)).elim
  | coe _ =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))

theorem iSup_simplex_erealStepPayout_eq_top {K : ℕ} (V : (Fin K → ℝ) → ℝ) (s : Fin K → ℝ)
    {r : Fin K → ℝ} (hr : r ∈ simplex K) (hr_not : r ∉ openSimplex K) :
    (⨆ q ∈ simplex K, erealStepPayout V s r q) = ⊤ := by
  rw [mem_simplex_iff] at hr; rw [mem_openSimplex_iff, not_and_or] at hr_not
  rcases hr_not with hnot_pos | hnot_sum
  · push Not at hnot_pos; obtain ⟨k, hrk_le⟩ := hnot_pos
    refine top_unique (le_iSup₂_of_le (basisVec K k) (basisVec_mem_simplex K k) ?_)
    have hex : ∃ i, r i = 0 ∧ 0 < basisVec K k i :=
      ⟨k, le_antisymm hrk_le (hr.1 k), by simp [basisVec_self]⟩
    simp [erealStepPayout_def, hex]
  · exact (hnot_sum hr.2).elim

theorem iSup_simplex_erealStepPayout_eq_coe {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ)
    {r : Fin K → ℝ} (hr : r ∈ openSimplex K) :
    (⨆ q ∈ simplex K, erealStepPayout (valueFunc H K) s r q) =
      (stepWorstCaseLoss (valueFunc H K) s r : EReal) := by
  have hcongr : ∀ q ∈ simplex K,
      erealStepPayout (valueFunc H K) s r q = (valueFunc H K (s + vecDiv q r) : EReal) :=
    fun q _ ↦ erealStepPayout_of_mem_openSimplex (valueFunc H K) s hr q
  rw [iSup_congr fun q ↦ iSup_congr (hcongr q), stepWorstCaseLoss_def]
  exact iSup_coe_eq_coe_sSup ⟨constVec K (K : ℝ)⁻¹, constVec_inv_mem_simplex hK⟩
    (bddAbove_image_simplex_valueFunc hK H s hr)

/-- **Full-simplex extended-real Bellman equation**: minimizing `erealStepPayout` over
$\Delta^{K-1}$ equals $\mathcal{V}_{H+1,K}(s)$. -/
theorem iInf_simplex_erealStepPayout_eq_valueFunc {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ) :
    (⨅ r ∈ simplex K, ⨆ q ∈ simplex K, erealStepPayout (valueFunc H K) s r q) =
      (valueFunc (H + 1) K s : EReal) := by
  refine le_antisymm (ereal_le_coe_of_forall_pos_add fun ε hε ↦ ?_) (le_iInf₂ fun r hr ↦ ?_)
  · have hne : (stepWorstCaseLoss (valueFunc H K) s '' openSimplex K).Nonempty :=
      ⟨_, constVec K (K : ℝ)⁻¹, constVec_inv_mem_openSimplex hK, rfl⟩
    have hlt : sInf (stepWorstCaseLoss (valueFunc H K) s '' openSimplex K) <
        valueFunc (H + 1) K s + ε := by rw [← valueFunc_succ]; linarith
    rcases exists_lt_of_csInf_lt hne hlt with ⟨_, ⟨r, hr, rfl⟩, hr_lt⟩
    refine iInf₂_le_of_le r (openSimplex_subset_simplex K hr) ?_
    rw [iSup_simplex_erealStepPayout_eq_coe hK H s hr, EReal.coe_le_coe_iff]; exact hr_lt.le
  · by_cases hro : r ∈ openSimplex K
    · rw [iSup_simplex_erealStepPayout_eq_coe hK H s hro, EReal.coe_le_coe_iff]
      exact valueFunc_succ_le_stepWorstCaseLoss hK H s hro
    · rw [iSup_simplex_erealStepPayout_eq_top _ s hr hro]; exact le_top

/-! ### 3. Dynamic Programming Equivalence -/

/-- Residual `HistoryBookmakerStrategy` after playing $r_0$ and observing gambler bet $q_0$. -/
def HistoryBookmakerStrategy.step {K T : ℕ} (Φ : HistoryBookmakerStrategy K (T + 1))
    (r₀ q₀ : Fin K → ℝ) : HistoryBookmakerStrategy K T where
  act t rH qH := Φ.act t.succ (Fin.cons r₀ rH) (Fin.cons q₀ qH)
  act_mem t rH qH := Φ.act_mem t.succ (Fin.cons r₀ rH) (Fin.cons q₀ qH)
theorem HistoryBookmakerStrategy.step_act {K T : ℕ} (Φ : HistoryBookmakerStrategy K (T + 1))
    (r₀ q₀ : Fin K → ℝ) (t : Fin T) (rH qH : Fin t.1 → Fin K → ℝ) :
    (Φ.step r₀ q₀).act t rH qH = Φ.act t.succ (Fin.cons r₀ rH) (Fin.cons q₀ qH) := by rfl

/-- Odds sequence $(r_1, \ldots, r_T)$ generated by a `HistoryBookmakerStrategy` against $q^T$. -/
def historyOddsSeq {K : ℕ} :
    {T : ℕ} → HistoryBookmakerStrategy K T → (Fin T → Fin K → ℝ) → Fin T → Fin K → ℝ
  | 0, _, _ => Fin.elim0
  | _ + 1, Φ, q =>
      let r₀ := Φ.act 0 Fin.elim0 Fin.elim0
      Fin.cons r₀ (historyOddsSeq (Φ.step r₀ (q 0)) (Fin.tail q))
@[simp] theorem historyOddsSeq_succ_zero {K T : ℕ} (Φ : HistoryBookmakerStrategy K (T + 1))
    (q : Fin (T + 1) → Fin K → ℝ) : historyOddsSeq Φ q 0 = Φ.act 0 Fin.elim0 Fin.elim0 := by rfl
@[simp] theorem historyOddsSeq_succ_succ {K T : ℕ} (Φ : HistoryBookmakerStrategy K (T + 1))
    (q : Fin (T + 1) → Fin K → ℝ) (t : Fin T) :
    historyOddsSeq Φ q t.succ =
      historyOddsSeq (Φ.step (Φ.act 0 Fin.elim0 Fin.elim0) (q 0)) (Fin.tail q) t := by rfl

private def stratActAt {K : ℕ} : {T : ℕ} → BookmakerStrategy K T → (t : Fin T) →
    (Fin t.1 → Fin K → ℝ) → {r : Fin K → ℝ // r ∈ openSimplex K}
  | 0, .nil, t, _ => t.elim0
  | _ + 1, .cons r hr _, ⟨0, _⟩, _ => ⟨r, hr⟩
  | _ + 1, .cons _ _ next, ⟨n + 1, hn⟩, qH =>
      stratActAt (next (qH ⟨0, Nat.zero_lt_succ n⟩)) ⟨n, Nat.lt_of_succ_lt_succ hn⟩
        (fun j ↦ qH j.succ)

/-- Canonical embedding of `BookmakerStrategy K T` into `HistoryBookmakerStrategy K T`. -/
def BookmakerStrategy.toHistoryBookmakerStrategy {K T : ℕ} (Ψ : BookmakerStrategy K T) :
    HistoryBookmakerStrategy K T where
  act t _ qH := (stratActAt Ψ t qH).1
  act_mem t _ qH := (stratActAt Ψ t qH).2
@[simp] theorem BookmakerStrategy.toHistoryBookmakerStrategy_act_zero {K T : ℕ} (r : Fin K → ℝ)
    (hr : r ∈ openSimplex K) (next : (Fin K → ℝ) → BookmakerStrategy K T)
    (rH qH : Fin 0 → Fin K → ℝ) :
    (BookmakerStrategy.cons r hr next).toHistoryBookmakerStrategy.act 0 rH qH = r := by rfl

private lemma step_toHistoryBookmakerStrategy {K T : ℕ} (r : Fin K → ℝ) (hr : r ∈ openSimplex K)
    (next : (Fin K → ℝ) → BookmakerStrategy K T) (r₀ q₀ : Fin K → ℝ) :
    (BookmakerStrategy.cons r hr next).toHistoryBookmakerStrategy.step r₀ q₀ =
      (next q₀).toHistoryBookmakerStrategy := by
  cases h1 : (BookmakerStrategy.cons r hr next).toHistoryBookmakerStrategy.step r₀ q₀ with
  | mk a1 m1 =>
    cases h2 : (next q₀).toHistoryBookmakerStrategy with
    | mk a2 m2 =>
      have ha : a1 = a2 := funext fun ⟨n, hn⟩ ↦ funext fun rH ↦ funext fun qH ↦
        (congrArg (fun x ↦ x.act ⟨n, hn⟩ rH qH) h1).symm.trans
          (congrArg (fun x ↦ x.act ⟨n, hn⟩ rH qH) h2)
      subst ha; rfl

private lemma historyOddsSeq_toHistoryBookmakerStrategy {K T : ℕ} (Ψ : BookmakerStrategy K T)
    (q : Fin T → Fin K → ℝ) : historyOddsSeq Ψ.toHistoryBookmakerStrategy q = oddsSeq Ψ q := by
  induction Ψ with
  | nil => ext t; exact t.elim0
  | cons r hr next ih =>
    ext t; refine Fin.cases (by simp) (fun i ↦ ?_) t
    rw [historyOddsSeq_succ_succ, oddsSeq_cons_succ, step_toHistoryBookmakerStrategy, ih]

private def seqOfHistory {K : ℕ} : {T : ℕ} → HistoryBookmakerStrategy K T → BookmakerStrategy K T
  | 0, _ => .nil
  | _ + 1, Φ =>
      let r₀ := Φ.act 0 Fin.elim0 Fin.elim0
      .cons r₀ (Φ.act_mem 0 Fin.elim0 Fin.elim0) fun q₀ ↦ seqOfHistory (Φ.step r₀ q₀)
private lemma oddsSeq_seqOfHistory {K T : ℕ} (Φ : HistoryBookmakerStrategy K T)
    (q : Fin T → Fin K → ℝ) : oddsSeq (seqOfHistory Φ) q = historyOddsSeq Φ q := by
  induction T with
  | zero => ext t; exact t.elim0
  | succ _ ih =>
    ext t; refine Fin.cases (by rw [seqOfHistory, oddsSeq_cons_zero, historyOddsSeq_succ_zero])
      (fun i ↦ by rw [seqOfHistory, oddsSeq_cons_succ, historyOddsSeq_succ_succ, ih]) t

/-- Extended-real worst-case loss of a general `HistoryBookmakerStrategy`. -/
noncomputable def erealHistoryStrategyLoss {K T : ℕ} (s : Fin K → ℝ)
    (Φ : HistoryBookmakerStrategy K T) : EReal :=
  ⨆ (q : Fin T → Fin K → ℝ) (_ : ∀ t, q t ∈ simplex K),
    ((sSup (Set.range fun k ↦ s k + ∑ t : Fin T, q t k / historyOddsSeq Φ q t k) : ℝ) : EReal)
theorem erealHistoryStrategyLoss_def {K T : ℕ} (s : Fin K → ℝ) (Φ : HistoryBookmakerStrategy K T) :
    erealHistoryStrategyLoss s Φ = ⨆ (q : Fin T → Fin K → ℝ) (_ : ∀ t, q t ∈ simplex K),
      ((sSup (Set.range fun k ↦ s k + ∑ t : Fin T, q t k / historyOddsSeq Φ q t k) : ℝ) : EReal) :=
  by rfl
private lemma erealHistoryStrategyLoss_eq_of_oddsSeq {K T : ℕ} (s : Fin K → ℝ)
    (Φ : HistoryBookmakerStrategy K T) (Ψ : BookmakerStrategy K T)
    (h : ∀ q, historyOddsSeq Φ q = oddsSeq Ψ q) :
    erealHistoryStrategyLoss s Φ = erealStrategyLoss s Ψ := by
  rw [erealHistoryStrategyLoss_def, erealStrategyLoss_def]
  refine iSup_congr fun q ↦ iSup_congr fun _ ↦ ?_
  rw [worstCaseOutcomePayout_def]; congr 2; ext y; simp [totalPayout_def, h q]

theorem iInf_historyBookmakerStrategy_eq_erealOpportunisticOptimalLoss (T K : ℕ) (s : Fin K → ℝ) :
    (⨅ Φ : HistoryBookmakerStrategy K T, erealHistoryStrategyLoss s Φ) =
      erealOpportunisticOptimalLoss T K s := by
  rw [erealOpportunisticOptimalLoss_def]
  exact le_antisymm (le_iInf fun Ψ ↦ iInf_le_of_le Ψ.toHistoryBookmakerStrategy
      (erealHistoryStrategyLoss_eq_of_oddsSeq s _ Ψ
        (historyOddsSeq_toHistoryBookmakerStrategy Ψ)).le)
    (le_iInf fun Φ ↦ iInf_le_of_le (seqOfHistory Φ)
      (erealHistoryStrategyLoss_eq_of_oddsSeq s Φ _ (fun q ↦ (oddsSeq_seqOfHistory Φ q).symm)).ge)
/-- Infimum of worst-case loss over `HistoryBookmakerStrategy K T` equals
`opportunisticOptimalLoss T K s`. -/
theorem sInf_historyBookmakerStrategy_eq_opportunisticOptimalLoss (T K : ℕ) (s : Fin K → ℝ) :
    (⨅ Φ : HistoryBookmakerStrategy K T, erealHistoryStrategyLoss s Φ).toReal =
      opportunisticOptimalLoss T K s := by
  rw [iInf_historyBookmakerStrategy_eq_erealOpportunisticOptimalLoss,
    opportunisticOptimalLoss_def, ← erealOpportunisticOptimalLoss_def]

private lemma erealStrategyLoss_cons {K H : ℕ} (s : Fin K → ℝ) {r : Fin K → ℝ}
    (hr : r ∈ openSimplex K) (next : (Fin K → ℝ) → BookmakerStrategy K H) :
    erealStrategyLoss s (.cons r hr next) =
      ⨆ q₀ ∈ simplex K, erealStrategyLoss (s + vecDiv q₀ r) (next q₀) := by
  simp_rw [erealStrategyLoss_def]
  refine le_antisymm (iSup₂_le fun q hq ↦ ?_) (iSup₂_le fun q₀ hq₀ ↦ iSup₂_le fun q' hq' ↦ ?_)
  · rw [worstCaseOutcomePayout_cons]
    exact le_iSup₂_of_le (q 0) (hq 0) (le_iSup₂_of_le (Fin.tail q) (fun h ↦ hq h.succ) le_rfl)
  · refine le_iSup₂_of_le (Fin.cons q₀ q') (Fin.cases hq₀ hq') ?_
    rw [worstCaseOutcomePayout_cons]; simp

/-- **Extended-real Bellman optimality**:
`erealOpportunisticOptimalLoss H K s = valueFunc H K s`. -/
theorem erealOpportunisticOptimalLoss_eq_valueFunc {K : ℕ} (hK : 1 ≤ K) (H : ℕ)
    (s : Fin K → ℝ) : erealOpportunisticOptimalLoss H K s = (valueFunc H K s : EReal) := by
  induction H generalizing s with
  | zero =>
    rw [erealOpportunisticOptimalLoss_def, valueFunc_zero]
    have hp : ∀ q : Fin 0 → Fin K → ℝ, worstCaseOutcomePayout s .nil q = sSup (Set.range s) := by
      intro q; rw [worstCaseOutcomePayout_def]; congr 1; ext y; simp [totalPayout_nil]
    have h_nil : erealStrategyLoss s (.nil : BookmakerStrategy K 0) =
        ((sSup (Set.range s) : ℝ) : EReal) := by
      rw [erealStrategyLoss_def]; exact le_antisymm (iSup₂_le fun q _ ↦ by rw [hp])
        (le_iSup₂_of_le Fin.elim0 (fun h ↦ h.elim0) (by rw [hp]))
    refine le_antisymm (iInf_le_of_le .nil h_nil.le) (le_iInf fun Ψ ↦ ?_); cases Ψ; exact h_nil.ge
  | succ H ih =>
    rw [erealOpportunisticOptimalLoss_def]
    refine le_antisymm (ereal_le_coe_of_forall_pos_add fun ε hε ↦ ?_) (le_iInf fun Ψ ↦ ?_)
    · have hne : (stepWorstCaseLoss (valueFunc H K) s '' openSimplex K).Nonempty :=
        ⟨_, constVec K (K : ℝ)⁻¹, constVec_inv_mem_openSimplex hK, rfl⟩
      have hlt : sInf (stepWorstCaseLoss (valueFunc H K) s '' openSimplex K) <
          valueFunc (H + 1) K s + ε / 2 := by rw [← valueFunc_succ]; linarith [half_pos hε]
      rcases exists_lt_of_csInf_lt hne hlt with ⟨_, ⟨r, hr, rfl⟩, _⟩
      have hex_next : ∀ q₀ : Fin K → ℝ, ∃ Ψ' : BookmakerStrategy K H,
          erealStrategyLoss (s + vecDiv q₀ r) Ψ' <
            ((valueFunc H K (s + vecDiv q₀ r) + ε / 2 : ℝ) : EReal) := fun q₀ ↦ by
        refine iInf_lt_iff.mp ?_
        rw [← erealOpportunisticOptimalLoss_def, ih (s + vecDiv q₀ r), EReal.coe_lt_coe_iff]
        linarith [half_pos hε]
      choose next hnext using hex_next
      refine iInf_le_of_le (.cons r hr next) ?_; rw [erealStrategyLoss_cons]
      refine iSup₂_le fun q₀ hq₀ ↦ (hnext q₀).le.trans ?_
      rw [EReal.coe_le_coe_iff]; linarith [le_stepWorstCaseLoss_valueFunc hK H s hr hq₀]
    · cases Ψ with
      | cons r hr next =>
        rw [erealStrategyLoss_cons]
        refine (EReal.coe_le_coe_iff.mpr (valueFunc_succ_le_stepWorstCaseLoss hK H s hr)).trans ?_
        rw [stepWorstCaseLoss_def, ← iSup_coe_eq_coe_sSup
          ⟨constVec K (K : ℝ)⁻¹, constVec_inv_mem_simplex hK⟩
          (bddAbove_image_simplex_valueFunc hK H s hr)]
        refine iSup₂_le fun q₀ hq₀ ↦ le_iSup₂_of_le q₀ hq₀ ?_
        rw [← ih (s + vecDiv q₀ r), erealOpportunisticOptimalLoss_def]; exact iInf_le _ (next q₀)

/-- Dynamic programming equivalence: $\mathcal{V}_{H,K}(s) = L^\star_{H,K}(s)$ for
$1 \le K$. -/
theorem valueFunc_eq_opportunisticOptimalLoss {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ) :
    valueFunc H K s = opportunisticOptimalLoss H K s := by
  rw [opportunisticOptimalLoss_def, ← erealOpportunisticOptimalLoss_def,
    erealOpportunisticOptimalLoss_eq_valueFunc hK H s, EReal.toReal_coe]

/-- Specialization to zero initial commitments:
$\mathcal{V}_{T,K}(\mathbf{0}_K) = L^\star_{T,K}$. -/
theorem valueFunc_zero_vec_eq_optimalBookmakingLoss {K : ℕ} (hK : 1 ≤ K) (T : ℕ) :
    valueFunc T K 0 = optimalBookmakingLoss T K := by
  rw [optimalBookmakingLoss_def, valueFunc_eq_opportunisticOptimalLoss hK T 0]

/-! ### 4. Uniform Translation and State Shift -/

private lemma csInf_image_eq_neg_csSup_neg {α : Type*} {S : Set α} (hne : S.Nonempty)
    {f : α → ℝ} (hbdd : BddBelow (f '' S)) : sInf (f '' S) = -sSup ((fun x ↦ -f x) '' S) := by
  rcases hbdd with ⟨m, hm⟩
  have hbn : BddAbove ((fun x ↦ -f x) '' S) :=
    ⟨-m, Set.forall_mem_image.mpr fun x hx ↦ by linarith [hm ⟨x, hx, rfl⟩]⟩
  exact le_antisymm
    (le_neg.mpr (csSup_le (hne.image _) (Set.forall_mem_image.mpr fun x hx ↦
      by linarith [csInf_le ⟨m, hm⟩ ⟨x, hx, rfl⟩])))
    (le_csInf (hne.image _) (Set.forall_mem_image.mpr fun x hx ↦
      by linarith [le_csSup hbn ⟨x, hx, rfl⟩]))

private lemma stepWorstCaseLoss_shift_le {K H : ℕ} (hK : 1 ≤ K) (c : ℝ)
    (ih : ∀ s', valueFunc H K (s' + constVec K c) ≤ valueFunc H K s' + c)
    (s : Fin K → ℝ) {r : Fin K → ℝ} (hr : r ∈ openSimplex K) :
    stepWorstCaseLoss (valueFunc H K) (s + constVec K c) r ≤
      stepWorstCaseLoss (valueFunc H K) s r + c := by
  rw [stepWorstCaseLoss_def]
  refine csSup_le ⟨_, constVec K (K : ℝ)⁻¹, constVec_inv_mem_simplex hK, rfl⟩
    (Set.forall_mem_image.mpr fun q hq ↦ ?_)
  have h_sh : s + constVec K c + vecDiv q r = s + vecDiv q r + constVec K c := by
    ext k; simp only [Pi.add_apply, constVec_apply]; ring
  rw [h_sh]; linarith [ih (s + vecDiv q r), le_stepWorstCaseLoss_valueFunc hK H s hr hq]

private lemma valueFunc_add_constVec_le {K : ℕ} (hK : 1 ≤ K) (H : ℕ) :
    ∀ (s : Fin K → ℝ) (c : ℝ), valueFunc H K (s + constVec K c) ≤ valueFunc H K s + c := by
  induction H with
  | zero =>
    intro s c; rw [valueFunc_zero_le_iff hK]; intro k
    simp only [Pi.add_apply, constVec_apply]; linarith [le_valueFunc_zero s k]
  | succ H ih =>
    intro s c; rw [valueFunc_succ H K s]
    exact sub_le_iff_le_add.mp (le_csInf
      ⟨_, constVec K (K : ℝ)⁻¹, constVec_inv_mem_openSimplex hK, rfl⟩
      (Set.forall_mem_image.mpr fun r hr ↦ by
        linarith [valueFunc_succ_le_stepWorstCaseLoss hK H (s + constVec K c) hr,
          stepWorstCaseLoss_shift_le hK c (fun s' ↦ ih s' c) s hr]))

/-- Uniform translation property:
$\mathcal{V}_{H,K}(s + c\mathbf{1}_K) = \mathcal{V}_{H,K}(s) + c$. -/
theorem valueFunc_add_constVec {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ) (c : ℝ) :
    valueFunc H K (s + constVec K c) = valueFunc H K s + c := by
  have hc : s + constVec K c + constVec K (-c) = s := by ext k; simp [Pi.add_apply, constVec_apply]
  have h2 := valueFunc_add_constVec_le hK H (s + constVec K c) (-c); rw [hc] at h2
  linarith [valueFunc_add_constVec_le hK H s c]

theorem stepWorstCaseLoss_valueFunc_add_constVec {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ)
    (c : ℝ) {r : Fin K → ℝ} (hr : r ∈ openSimplex K) :
    stepWorstCaseLoss (valueFunc H K) (s + constVec K c) r =
      stepWorstCaseLoss (valueFunc H K) s r + c := by
  have hc : s + constVec K c + constVec K (-c) = s := by ext k; simp [Pi.add_apply, constVec_apply]
  have h1 := stepWorstCaseLoss_shift_le hK c (fun s' ↦ (valueFunc_add_constVec hK H s' c).le) s hr
  have h2 := stepWorstCaseLoss_shift_le hK (-c)
    (fun s' ↦ (valueFunc_add_constVec hK H s' (-c)).le) (s + constVec K c) hr
  rw [hc] at h2; linarith

/-- Invariance of optimal bookmaker actions under uniform state shifts. -/
theorem optimal_bookmaker_state_shift {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ) (c : ℝ) :
    {r ∈ openSimplex K | stepWorstCaseLoss (valueFunc H K) (s + constVec K c) r =
      valueFunc (H + 1) K (s + constVec K c)} =
    {r ∈ openSimplex K | stepWorstCaseLoss (valueFunc H K) s r = valueFunc (H + 1) K s} := by
  ext r; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun hr ↦ ?_
  rw [stepWorstCaseLoss_valueFunc_add_constVec hK H s c hr, valueFunc_add_constVec hK (H + 1) s c]
  constructor <;> intro h <;> linarith

/-! ### 5. Compact Action Correspondence and Continuity of the Value Function -/

/-- Coordinate lower bound $\omega_H(s) = \frac{1}{\max_i s(i) - \min_j s(j) + H K}$. -/
noncomputable def omegaLowerBound (H : ℕ) {K : ℕ} (s : Fin K → ℝ) : ℝ :=
  1 / (sSup (Set.range s) - sInf (Set.range s) + (H : ℝ) * (K : ℝ))
theorem omegaLowerBound_def (H : ℕ) {K : ℕ} (s : Fin K → ℝ) :
    omegaLowerBound H s = 1 / (sSup (Set.range s) - sInf (Set.range s) + (H : ℝ) * (K : ℝ)) :=
  by rfl

private lemma spread_nonneg {K : ℕ} (hK : 1 ≤ K) (s : Fin K → ℝ) :
    0 ≤ sSup (Set.range s) - sInf (Set.range s) := by
  have hk0 : Fin K := ⟨0, by omega⟩
  linarith [sInf_range_le s hk0, le_csSup (Set.finite_range s).bddAbove ⟨hk0, rfl⟩]

private lemma omegaDenom_pos {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (s : Fin K → ℝ) :
    0 < sSup (Set.range s) - sInf (Set.range s) + (H : ℝ) * (K : ℝ) := by
  have hHK : (0 : ℝ) < (H : ℝ) * (K : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  linarith [spread_nonneg hK s]

theorem omegaLowerBound_pos {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (s : Fin K → ℝ) :
    0 < omegaLowerBound H s := by
  rw [omegaLowerBound_def]; exact div_pos zero_lt_one (omegaDenom_pos hH hK s)
theorem omegaLowerBound_le_inv_natCast {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (s : Fin K → ℝ) :
    omegaLowerBound H s ≤ (K : ℝ)⁻¹ := by
  rw [omegaLowerBound_def, ← one_div]; exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
    (by nlinarith [spread_nonneg hK s, Nat.one_le_cast (α := ℝ).mpr hH])

/-- Compact bookmaker action correspondence
$\mathcal{Z}_H(s) = \{r \in \Delta^{K-1} \mid r \succeq \omega_H(s)\mathbf{1}_K\}$. -/
noncomputable def compactActionCorr (H : ℕ) {K : ℕ} : Correspondence (Fin K → ℝ) (Fin K → ℝ) :=
  fun s ↦ {r ∈ simplex K | constVec K (omegaLowerBound H s) ≤ r}
theorem compactActionCorr_def (H : ℕ) {K : ℕ} (s : Fin K → ℝ) :
    compactActionCorr H s = {r ∈ simplex K | constVec K (omegaLowerBound H s) ≤ r} := by rfl
@[simp, grind =] theorem mem_compactActionCorr_iff {H K : ℕ} {s r : Fin K → ℝ} :
    r ∈ compactActionCorr H s ↔ r ∈ simplex K ∧ constVec K (omegaLowerBound H s) ≤ r := by rfl

theorem compactActionCorr_subset_openSimplex {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (s : Fin K → ℝ) : compactActionCorr H s ⊆ openSimplex K := fun _ hr ↦
  mem_openSimplex_iff.mpr ⟨fun k ↦ (omegaLowerBound_pos hH hK s).trans_le
    (by simpa using (mem_compactActionCorr_iff.mp hr).2 k),
    (mem_simplex_iff.mp (mem_compactActionCorr_iff.mp hr).1).2⟩
theorem uniform_mem_compactActionCorr {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (s : Fin K → ℝ) :
    constVec K (K : ℝ)⁻¹ ∈ compactActionCorr H s :=
  mem_compactActionCorr_iff.mpr ⟨constVec_inv_mem_simplex hK,
    fun k ↦ by simpa using omegaLowerBound_le_inv_natCast hH hK s⟩
theorem compactActionCorr_nonempty {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) (s : Fin K → ℝ) :
    (compactActionCorr H s).Nonempty :=
  ⟨constVec K (K : ℝ)⁻¹, uniform_mem_compactActionCorr hH hK s⟩

theorem isCompactValued_compactActionCorr (H K : ℕ) :
    IsCompactValued (compactActionCorr H (K := K)) := by
  rw [isCompactValued_iff]; intro s
  have h_eq : compactActionCorr H s =
      simplex K ∩ ⋂ k : Fin K, {r : Fin K → ℝ | omegaLowerBound H s ≤ r k} := by
    ext r; simp [mem_compactActionCorr_iff, Pi.le_def, constVec_apply]
  rw [h_eq]; exact (isCompact_simplex K).inter_right
    (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k))

private lemma continuous_sSup_range {K : ℕ} (hK : 1 ≤ K) :
    Continuous (fun s : Fin K → ℝ ↦ sSup (Set.range s)) := by
  have hne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have h_eq : (fun s : Fin K → ℝ ↦ sSup (Set.range s)) =
      univ.sup' hne (fun k (s : Fin K → ℝ) ↦ s k) := by
    ext s; rw [Finset.sup'_apply]; exact le_antisymm
      (csSup_le (range_ne hK s) (forall_mem_range.mpr fun k ↦ le_sup' (fun i ↦ s i) (mem_univ k)))
      (sup'_le hne _ fun k _ ↦ le_csSup (Set.finite_range s).bddAbove ⟨k, rfl⟩)
  rw [h_eq]; exact Continuous.finset_sup' hne fun k _ ↦ continuous_apply k

private lemma continuous_sInf_range {K : ℕ} (hK : 1 ≤ K) :
    Continuous (fun s : Fin K → ℝ ↦ sInf (Set.range s)) := by
  have hne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have h_eq : (fun s : Fin K → ℝ ↦ sInf (Set.range s)) =
      univ.inf' hne (fun k (s : Fin K → ℝ) ↦ s k) := by
    ext s; rw [Finset.inf'_apply]; exact le_antisymm (le_inf' hne _ fun k _ ↦ sInf_range_le s k)
      (le_csInf (range_ne hK s) (forall_mem_range.mpr fun k ↦ inf'_le (fun i ↦ s i) (mem_univ k)))
  rw [h_eq]; exact Continuous.finset_inf' hne fun k _ ↦ continuous_apply k

theorem continuous_omegaLowerBound {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) :
    Continuous (omegaLowerBound H (K := K)) := by
  have h_eq : omegaLowerBound H (K := K) =
      fun s ↦ 1 / (sSup (Set.range s) - sInf (Set.range s) + (H : ℝ) * (K : ℝ)) :=
    funext fun s ↦ omegaLowerBound_def H s
  rw [h_eq]; exact continuous_const.div
    (((continuous_sSup_range hK).sub (continuous_sInf_range hK)).add continuous_const)
    fun s ↦ (omegaDenom_pos hH hK s).ne'

private noncomputable def affineCorrMap (H : ℕ) {K : ℕ} (p : (Fin K → ℝ) × (Fin K → ℝ)) :
    Fin K → ℝ := (1 - (K : ℝ) * omegaLowerBound H p.1) • p.2 + constVec K (omegaLowerBound H p.1)
private lemma continuous_affineCorrMap {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) :
    Continuous (affineCorrMap H (K := K)) := by
  have hω : Continuous (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ omegaLowerBound H p.1) :=
    (continuous_omegaLowerBound hH hK).comp continuous_fst
  exact ((continuous_const.sub (continuous_const.mul hω)).smul continuous_snd).add
    (continuous_pi fun k ↦ by simpa [constVec_apply] using hω)

private lemma compactActionCorr_eq_affine_image {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    (s : Fin K → ℝ) : compactActionCorr H s = (fun u ↦ affineCorrMap H (s, u)) '' simplex K := by
  set ω := omegaLowerBound H s; have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_sub : 0 ≤ 1 - (K : ℝ) * ω := sub_nonneg.mpr <|
    (mul_le_mul_of_nonneg_left (omegaLowerBound_le_inv_natCast hH hK s) hK_pos.le).trans_eq
      (mul_inv_cancel₀ hK_pos.ne')
  ext r; simp only [mem_compactActionCorr_iff, Set.mem_image, affineCorrMap]; constructor
  · rintro ⟨hr_simp, hr_lo⟩; obtain ⟨_, hr_sum⟩ := mem_simplex_iff.mp hr_simp
    rcases eq_or_lt_of_le h1_sub with hzero | hpos
    · refine ⟨constVec K (K : ℝ)⁻¹, constVec_inv_mem_simplex hK, ?_⟩
      have hsum_ω : ∑ _ : Fin K, ω = 1 := by
        simp [eq_inv_of_mul_eq_one_right (by linarith : (K : ℝ) * ω = 1), hK_pos.ne']
      have heq_all := (sum_eq_sum_iff_of_le fun k _ ↦ by simpa [ω] using hr_lo k).mp
        (hsum_ω.trans hr_sum.symm)
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constVec_apply]
      rw [show 1 - (K : ℝ) * omegaLowerBound H s = 0 from hzero.symm, zero_mul, zero_add]
      exact heq_all k (mem_univ k)
    · refine ⟨fun k ↦ (r k - ω) / (1 - (K : ℝ) * ω), mem_simplex_iff.mpr ⟨fun k ↦ div_nonneg
        (sub_nonneg.mpr (by simpa [ω] using hr_lo k)) hpos.le, ?_⟩, ?_⟩
      · simp_rw [div_eq_mul_inv]; rw [← sum_mul, sum_sub_distrib, hr_sum]
        rw [show (∑ _ : Fin K, ω) = (K : ℝ) * ω by simp, mul_inv_cancel₀ hpos.ne']
      · ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constVec_apply]
        rw [mul_div_cancel₀ _ hpos.ne']; ring
  · rintro ⟨u, hu_simp, rfl⟩
    have h_conv := convex_simplex K hu_simp (constVec_inv_mem_simplex hK) h1_sub
      (mul_nonneg hK_pos.le (omegaLowerBound_pos hH hK s).le) (by ring)
    rw [show ((K : ℝ) * ω) • constVec K (K : ℝ)⁻¹ = constVec K ω by
      ext k; simp [constVec_apply, mul_assoc, mul_comm ω, hK_pos.ne']] at h_conv
    exact ⟨h_conv, fun k ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, constVec_apply]
      nlinarith [(mem_simplex_iff.mp hu_simp).1 k]⟩

/-- Continuity of the compact bookmaker action correspondence $\mathcal{Z}_H$. -/
theorem isContinuousCorrespondence_compactActionCorr {H K : ℕ} (hH : 1 ≤ H) (hK : 1 ≤ K) :
    IsContinuousCorrespondence (compactActionCorr H (K := K)) := by
  rw [isContinuousCorrespondence_iff]; have hg_cont := continuous_affineCorrMap (H := H) hH hK
  refine ⟨UpperHemicontinuous.of_forall_isOpen fun s₀ V hV hsub ↦ ?_,
    lowerHemicontinuous_iff.mpr fun s₀ ↦
      lowerHemicontinuousAt_iff.mpr fun V hV ⟨r₀, hr₀Z, hr₀V⟩ ↦ ?_⟩
  · have hsub_prod : ({s₀} : Set (Fin K → ℝ)) ×ˢ simplex K ⊆ affineCorrMap H ⁻¹' V := by
      rintro ⟨s, u⟩ ⟨hs, hu⟩; obtain rfl : s = s₀ := Set.mem_singleton_iff.mp hs
      apply hsub; rw [compactActionCorr_eq_affine_image hH hK s]; exact ⟨u, hu, rfl⟩
    obtain ⟨U, _, hU_open, _, hs₀U, hCW, hUW⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_simplex K) (hV.preimage hg_cont) hsub_prod
    filter_upwards [hU_open.mem_nhds (hs₀U rfl)] with s hs r hr
    rw [compactActionCorr_eq_affine_image hH hK s] at hr
    rcases hr with ⟨u, hu, rfl⟩; exact hUW ⟨hs, hCW hu⟩
  · rw [compactActionCorr_eq_affine_image hH hK s₀] at hr₀Z; rcases hr₀Z with ⟨u₀, hu₀, rfl⟩
    have hslice : Continuous (fun s : Fin K → ℝ ↦ affineCorrMap H (s, u₀)) :=
      hg_cont.comp (continuous_id.prodMk continuous_const)
    filter_upwards [(hV.preimage hslice).mem_nhds hr₀V] with s hs
    refine ⟨affineCorrMap H (s, u₀), ?_, hs⟩
    rw [compactActionCorr_eq_affine_image hH hK s]; exact ⟨u₀, hu₀, rfl⟩

private lemma stepWorstCaseLoss_gt_naive_of_not_mem {K H : ℕ} (hK : 1 ≤ K) {s r : Fin K → ℝ}
    (hr : r ∈ openSimplex K) (hrZ : r ∉ compactActionCorr (H + 1) s) :
    sSup (Set.range s) + ((H + 1 : ℕ) : ℝ) * (K : ℝ) <
      stepWorstCaseLoss (valueFunc H K) s r := by
  have hnot_le := (not_and.mp (mt mem_compactActionCorr_iff.mpr hrZ))
    (openSimplex_subset_simplex K hr)
  rw [Pi.le_def] at hnot_le; push Not at hnot_le; obtain ⟨k, hrk_lt⟩ := hnot_le
  rw [constVec_apply, omegaLowerBound_def] at hrk_lt
  have h_inv_gt := (lt_one_div ((mem_openSimplex_iff.mp hr).1 k)
    (omegaDenom_pos (Nat.succ_pos H) hK s)).mp hrk_lt
  have h_coord : sSup (Set.range s) + ((H + 1 : ℕ) : ℝ) * (K : ℝ) <
      (s + vecDiv (basisVec K k) r) k := by
    simp only [Pi.add_apply, vecDiv_apply, basisVec_self]; linarith [sInf_range_le s k]
  linarith [le_csSup (Set.finite_range (s + vecDiv (basisVec K k) r)).bddAbove ⟨k, rfl⟩,
    sSup_range_le_valueFunc hK H (s + vecDiv (basisVec K k) r),
    le_stepWorstCaseLoss_valueFunc hK H s hr (basisVec_mem_simplex K k)]
theorem stepWorstCaseLoss_gt_valueFunc_of_not_mem_compactActionCorr {K H : ℕ} (hK : 1 ≤ K)
    {s r : Fin K → ℝ} (hr : r ∈ openSimplex K) (hrZ : r ∉ compactActionCorr (H + 1) s) :
    valueFunc (H + 1) K s < stepWorstCaseLoss (valueFunc H K) s r :=
  (valueFunc_le_sSup_range_add_mul hK (H + 1) s).trans_lt
    (stepWorstCaseLoss_gt_naive_of_not_mem hK hr hrZ)

/-- Compact selection representation of the one-step Bellman value recursion. -/
theorem valueFunc_succ_eq_sInf_compactActionCorr {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ) :
    valueFunc (H + 1) K s =
      sInf (stepWorstCaseLoss (valueFunc H K) s '' compactActionCorr (H + 1) s) := by
  have hsub := compactActionCorr_subset_openSimplex (Nat.succ_pos H) hK s
  have h_bdd_Z := (bddBelow_image_openSimplex_stepWorstCaseLoss hK H s).mono (Set.image_mono hsub)
  rw [valueFunc_succ]; refine le_antisymm
    (csInf_le_csInf (bddBelow_image_openSimplex_stepWorstCaseLoss hK H s)
      ((compactActionCorr_nonempty (Nat.succ_pos H) hK s).image _) (Set.image_mono hsub))
    (le_csInf ⟨_, constVec K (K : ℝ)⁻¹, constVec_inv_mem_openSimplex hK, rfl⟩
      (Set.forall_mem_image.mpr fun r hr ↦ ?_))
  by_cases hrZ : r ∈ compactActionCorr (H + 1) s
  · exact csInf_le h_bdd_Z ⟨r, hrZ, rfl⟩
  · have h_Z_unif := csInf_le h_bdd_Z ⟨_, uniform_mem_compactActionCorr (Nat.succ_pos H) hK s, rfl⟩
    have h_unif := stepWorstCaseLoss_unif_le_of_upper hK (valueFunc_le_sSup_range_add_mul hK H) s
    have hgt := stepWorstCaseLoss_gt_naive_of_not_mem hK hr hrZ; push_cast at hgt ⊢; linarith

theorem continuousOn_stepWorstCaseLoss {K : ℕ} (hK : 1 ≤ K) {V : (Fin K → ℝ) → ℝ}
    (hV : Continuous V) :
    ContinuousOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ stepWorstCaseLoss V p.1 p.2)
      {p | ∀ k : Fin K, 0 < p.2 k} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let Γ : {p : (Fin K → ℝ) × (Fin K → ℝ) | ∀ k, 0 < p.2 k} → Set (Fin K → ℝ) := fun _ ↦ simplex K
  let F : {p : (Fin K → ℝ) × (Fin K → ℝ) | ∀ k, 0 < p.2 k} → (Fin K → ℝ) → ℝ :=
    fun p q ↦ V (p.1.1 + vecDiv q p.1.2)
  have hF : Continuous (Function.uncurry F) := hV.comp
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).add
      (continuous_pi fun k ↦ by
        simp only [vecDiv_apply]; exact ((continuous_apply k).comp continuous_snd).div
          ((continuous_apply k).comp (continuous_snd.comp
            (continuous_subtype_val.comp continuous_fst))) fun x ↦ (x.1.2 k).ne'))
  have hΓ : MeasureTheory.IsContinuousCorrespondence Γ :=
    ⟨fun _ ↦ ⟨constVec K (K : ℝ)⁻¹, constVec_inv_mem_simplex hK⟩, fun _ ↦ isCompact_simplex K,
      UpperHemicontinuous.of_forall_isOpen fun _ _ _ hsub ↦
        Filter.Eventually.of_forall fun _ ↦ hsub,
      lowerHemicontinuous_iff.mpr fun _ ↦
        lowerHemicontinuousAt_iff.mpr fun _ _ h ↦ Filter.Eventually.of_forall fun _ ↦ h⟩
  rw [show ({p : (Fin K → ℝ) × (Fin K → ℝ) | ∀ k, 0 < p.2 k}).domRestrict
      (fun p ↦ stepWorstCaseLoss V p.1 p.2) = MeasureTheory.correspondenceSup Γ F by
    ext p; rw [Set.domRestrict_apply, MeasureTheory.correspondenceSup_apply, stepWorstCaseLoss_def]]
  exact MeasureTheory.continuous_correspondenceSup hΓ hF

/-- Continuity of the Bellman value function $\mathcal{V}_{H,K}$. -/
theorem continuous_valueFunc (H K : ℕ) : Continuous (valueFunc H K) := by
  by_cases hK : 1 ≤ K
  · induction H with
    | zero =>
      rw [show valueFunc 0 K = fun s ↦ sSup (Set.range s) from funext (valueFunc_zero K)]
      exact continuous_sSup_range hK
    | succ H ih =>
      have hZc := isContinuousCorrespondence_iff.mp
        (isContinuousCorrespondence_compactActionCorr (K := K) (Nat.succ_pos H) hK)
      have hZ_cont : MeasureTheory.IsContinuousCorrespondence
          (compactActionCorr (H + 1) (K := K)) :=
        ⟨compactActionCorr_nonempty (Nat.succ_pos H) hK,
          isCompactValued_iff.mp (isCompactValued_compactActionCorr (H + 1) K), hZc.1, hZc.2⟩
      let F : (Fin K → ℝ) → (Fin K → ℝ) → ℝ := fun s r ↦ -stepWorstCaseLoss (valueFunc H K) s r
      have hF_graph : ContinuousOn (Function.uncurry F)
          (SetValuedMap.graph (compactActionCorr (H + 1) (K := K))) :=
        ContinuousOn.neg ((continuousOn_stepWorstCaseLoss hK ih).mono fun p hp ↦
          (mem_openSimplex_iff.mp (compactActionCorr_subset_openSimplex (Nat.succ_pos H) hK p.1
            (SetValuedMap.mem_graph_iff.mp hp))).1)
      rw [show valueFunc (H + 1) K =
          fun s ↦ -MeasureTheory.correspondenceSup (compactActionCorr (H + 1) (K := K)) F s by
        ext s
        rw [valueFunc_succ_eq_sInf_compactActionCorr hK H s, MeasureTheory.correspondenceSup_apply]
        exact csInf_image_eq_neg_csSup_neg (compactActionCorr_nonempty (Nat.succ_pos H) hK s)
          ((bddBelow_image_openSimplex_stepWorstCaseLoss hK H s).mono
            (Set.image_mono (compactActionCorr_subset_openSimplex (Nat.succ_pos H) hK s)))]
      exact (MeasureTheory.continuous_correspondenceSup_of_continuousOn_graph hZ_cont hF_graph).neg
  · obtain rfl : K = 0 := by omega
    have : Subsingleton (Fin 0 → ℝ) := inferInstance; exact continuous_of_discreteTopology

/-- Existence of an attained optimal bookmaker action in $\mathcal{Z}_{H+1}(s)$. -/
theorem exists_mem_compactActionCorr_eq_valueFunc {K : ℕ} (hK : 1 ≤ K) (H : ℕ) (s : Fin K → ℝ) :
    ∃ r ∈ compactActionCorr (H + 1) s,
      stepWorstCaseLoss (valueFunc H K) s r = valueFunc (H + 1) K s := by
  have hcomp := isCompactValued_iff.mp (isCompactValued_compactActionCorr (H + 1) K) s
  have hcont_on : ContinuousOn (stepWorstCaseLoss (valueFunc H K) s)
      (compactActionCorr (H + 1) s) :=
    (continuousOn_stepWorstCaseLoss hK (continuous_valueFunc H K)).comp
      (continuous_const.prodMk continuous_id).continuousOn fun r hr ↦
        (mem_openSimplex_iff.mp (compactActionCorr_subset_openSimplex (Nat.succ_pos H) hK s hr)).1
  obtain ⟨r, hrZ, hr_min⟩ := hcomp.exists_isMinOn
    (compactActionCorr_nonempty (Nat.succ_pos H) hK s) hcont_on
  refine ⟨r, hrZ, ?_⟩; rw [valueFunc_succ_eq_sInf_compactActionCorr hK H s]
  exact le_antisymm
    (le_csInf ⟨_, r, hrZ, rfl⟩ (Set.forall_mem_image.mpr fun r' hr' ↦ hr_min hr'))
    (csInf_le (hcomp.bddBelow_image hcont_on) ⟨r, hrZ, rfl⟩)

end Papers.arxiv_2506_16253
