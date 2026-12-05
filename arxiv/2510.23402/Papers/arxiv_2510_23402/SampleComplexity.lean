module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Hoang, Daniel Delahaye, "A Sequential
   Planning Framework for the Operational Reality of Interacting Air Traffic Flow Regulations
   and Traffic Flow Programs", arXiv:2510.23402, https://arxiv.org/abs/2510.23402v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalL1
public import Papers.arxiv_2510_23402.PolicyOptimization

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic

/-!
# Hierarchical MCTS Sample Complexity and End-to-End ATFM Non-Vacuity

Finite-time $\ell_\infty$ estimation error bounds for RegulationZero's hierarchical policy
$\hat{\pi}(h, r) = \hat{\pi}_H(h)\,\hat{\pi}_R(r \mid h)$ corresponding to Appendix A.2 of Hoang
and Delahaye (`arXiv:2510.23402v1`), together with an end-to-end multi-volume ATFM non-vacuity
theorem.

## Main declarations

- `Papers.arxiv_2510_23402.abs_factorizedPolicy_sub_le_weighted`,
  `Papers.arxiv_2510_23402.abs_factorizedPolicy_sub_le`,
  `Papers.arxiv_2510_23402.norm_factorizedPolicy_sub_le`: pointwise and $\ell_\infty$ (`‖·‖`)
  joint-to-hierarchical policy error reduction.
- `Papers.arxiv_2510_23402.IsReverseKLTrackingRun`,
  `Papers.arxiv_2510_23402.reverseKLTrackingRun`,
  `Papers.arxiv_2510_23402.IsConstantTargetPUCTRun`,
  `Papers.arxiv_2510_23402.constantTargetPUCTRun`,
  `Papers.arxiv_2510_23402.reverseKLTracking_count_le`,
  `Papers.arxiv_2510_23402.constantTargetPUCT_count_le`,
  `Papers.arxiv_2510_23402.reverseKLTracking_linf_bound`,
  `Papers.arxiv_2510_23402.constantTargetPUCT_linf_bound`: reversed-KL and constant-target PUCT
  visit-tracking trajectories, count invariants, and $\frac{|R| - 1}{|R| + n_H(h)}$ bounds.
- `Papers.arxiv_2510_23402.rootGateCount`,
  `Papers.arxiv_2510_23402.outer_hotspot_hoeffding_bound`,
  `Papers.arxiv_2510_23402.anytime_sample_complexity_reverseKL`,
  `Papers.arxiv_2510_23402.anytime_sample_complexity_bound`,
  `Papers.arxiv_2510_23402.exists_atfm_regulationZero_witness`: root gate counts, outer Hoeffding
  concentration, anytime sample complexity, and end-to-end ATFM non-vacuity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.23402v1`), Appendix A.2
(`\label{eq:joint-reduction}`, lines 1250–1299).

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2510_23402

open MeasureTheory Set
open scoped BigOperators

/-! ### 1. Pointwise and $\ell_\infty$ Joint Policy Factorization Reduction -/

/-- Weighted pointwise decomposition bound
$|\hat\pi(h, r) - \bar\pi(h, r)| \le |\hat\pi_H(h) - \bar\pi_H(h)|\,\hat\pi_R(r \mid h) +
\bar\pi_H(h)\,|\hat\pi_R(r \mid h) - \bar\pi_R(r \mid h)|$. -/
theorem abs_factorizedPolicy_sub_le_weighted {H R : Type*} {hatPiH barPiH : H → ℝ}
    {hatPiR barPiR : H → R → ℝ} {h : H} {r : R}
    (hHatR0 : 0 ≤ hatPiR h r) (hBarH0 : 0 ≤ barPiH h) :
    |factorizedPolicy hatPiH hatPiR (h, r) - factorizedPolicy barPiH barPiR (h, r)| ≤
      |hatPiH h - barPiH h| * hatPiR h r + barPiH h * |hatPiR h r - barPiR h r| := by
  rw [show factorizedPolicy hatPiH hatPiR (h, r) - factorizedPolicy barPiH barPiR (h, r) =
      (hatPiH h - barPiH h) * hatPiR h r + barPiH h * (hatPiR h r - barPiR h r) by
    simp only [factorizedPolicy_apply]; ring]
  exact (abs_add_le _ _).trans_eq
    (by rw [abs_mul, abs_mul, abs_of_nonneg hHatR0, abs_of_nonneg hBarH0])

/-- Pointwise hierarchical policy error bound
$|\hat\pi(h, r) - \bar\pi(h, r)| \le |\hat\pi_H(h) - \bar\pi_H(h)| +
|\hat\pi_R(r \mid h) - \bar\pi_R(r \mid h)|$ when $\hat\pi_R(h, r), \bar\pi_H(h) \in [0, 1]$. -/
theorem abs_factorizedPolicy_sub_le {H R : Type*} {hatPiH barPiH : H → ℝ}
    {hatPiR barPiR : H → R → ℝ} {h : H} {r : R}
    (hHatR0 : 0 ≤ hatPiR h r) (hHatR1 : hatPiR h r ≤ 1)
    (hBarH0 : 0 ≤ barPiH h) (hBarH1 : barPiH h ≤ 1) :
    |factorizedPolicy hatPiH hatPiR (h, r) - factorizedPolicy barPiH barPiR (h, r)| ≤
      |hatPiH h - barPiH h| + |hatPiR h r - barPiR h r| :=
  (abs_factorizedPolicy_sub_le_weighted hHatR0 hBarH0).trans
    (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hHatR1)
      (mul_le_of_le_one_left (abs_nonneg _) hBarH1))

/-- Canonical $\ell_\infty$ (`‖·‖` sup-norm on `H × R → ℝ`) hierarchical policy reduction
$\|\hat\pi - \bar\pi\|_\infty \le \|\hat\pi_H - \bar\pi_H\|_\infty +
\max_{h \in H} \|\hat\pi_R(\cdot \mid h) - \bar\pi_R(\cdot \mid h)\|_\infty$. -/
theorem norm_factorizedPolicy_sub_le {H R : Type*} [Fintype H] [Nonempty H]
    [Fintype R] {hatPiH barPiH : H → ℝ} {hatPiR barPiR : H → R → ℝ}
    (hBarH : ProbabilityTheory.IsProbDist barPiH)
    (hHatR : ∀ h, ProbabilityTheory.IsProbDist (hatPiR h)) :
    ‖factorizedPolicy hatPiH hatPiR - factorizedPolicy barPiH barPiR‖ ≤
      ‖hatPiH - barPiH‖ +
        Finset.univ.sup' Finset.univ_nonempty (fun h ↦ ‖hatPiR h - barPiR h‖) := by
  obtain ⟨h₀⟩ := ‹Nonempty H›
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun h ↦ ‖hatPiR h - barPiR h‖) :=
    (norm_nonneg (hatPiR h₀ - barPiR h₀)).trans
      (Finset.le_sup' (fun h ↦ ‖hatPiR h - barPiR h‖) (Finset.mem_univ h₀))
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) hsup_nn)]
  rintro ⟨h, r⟩; rw [Pi.sub_apply, Real.norm_eq_abs]
  have hpt := abs_factorizedPolicy_sub_le (hatPiH := hatPiH) (barPiR := barPiR)
    ((hHatR h).1 r) ((hHatR h).le_one r) (hBarH.1 h) (hBarH.le_one h)
  have hH : |hatPiH h - barPiH h| ≤ ‖hatPiH - barPiH‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (hatPiH - barPiH) h
  have hR : |hatPiR h r - barPiR h r| ≤ ‖hatPiR h - barPiR h‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (hatPiR h - barPiR h) r
  exact hpt.trans (add_le_add hH (hR.trans
    (Finset.le_sup' (fun h' ↦ ‖hatPiR h' - barPiR h'‖) (Finset.mem_univ h))))

/-! ### 2. Reversed-KL and Constant-Target PUCT Inner Visit Tracking -/

/-- Exact match between the constant-target PUCT selection score and `puctScore cPUCT PR q n b`
when $\sum_{c \in R} n(c) = t$ and $c_{\mathrm{PUCT}}\sqrt{t} = \lambda(|R| + t)$. -/
theorem constantTargetPUCTScore_eq_puctScore {R : Type*} [Fintype R]
    {lam cPUCT : ℝ} (PR q : R → ℝ) {n : R → ℕ} {t : ℕ} (hsum : ∑ c : R, n c = t)
    (hc : cPUCT * Real.sqrt (t : ℝ) = lam * ((Fintype.card R : ℝ) + (t : ℝ))) (b : R) :
    q b + lam * ((Fintype.card R : ℝ) + (t : ℝ)) * (PR b / (1 + (n b : ℝ))) =
      puctScore cPUCT PR q n b := by
  have hsum_cast : (∑ c : R, (n c : ℝ)) = (t : ℝ) := by exact_mod_cast hsum
  rw [puctScore_def, hsum_cast, ← hc]; ring

/-- Deterministic greedy reversed-KL visit-tracking trajectory for $\bar{\pi}_R$ on $R$: starting
from $n_0 = 0$, step $t$ increments an action maximizing $\frac{\bar{\pi}_R(b)}{1 + n_t(b)}$. -/
def IsReverseKLTrackingRun {R : Type*} [DecidableEq R] (barPiR : R → ℝ) (n : ℕ → R → ℕ) : Prop :=
  n 0 = 0 ∧ ∀ t : ℕ, ∃ rStar : R,
    (∀ b : R, barPiR b / (1 + (n t b : ℝ)) ≤ barPiR rStar / (1 + (n t rStar : ℝ))) ∧
      n (t + 1) = Function.update (n t) rStar (n t rStar + 1)
lemma isReverseKLTrackingRun_def {R : Type*} [DecidableEq R] (barPiR : R → ℝ) (n : ℕ → R → ℕ) :
    IsReverseKLTrackingRun barPiR n ↔ n 0 = 0 ∧ ∀ t : ℕ, ∃ rStar : R,
      (∀ b : R, barPiR b / (1 + (n t b : ℝ)) ≤ barPiR rStar / (1 + (n t rStar : ℝ))) ∧
        n (t + 1) = Function.update (n t) rStar (n t rStar + 1) := Iff.rfl

section TrackingDefs

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Deterministic constant-target PUCT visit-tracking trajectory for fixed inner reward $q$, prior
$P_R$, and temperature $\lambda$: starting from $n_0 = 0$, step $t$ increments an action maximizing
$q(b) + \lambda(|R| + t)\,\frac{P_R(b)}{1 + n_t(b)}$. -/
def IsConstantTargetPUCTRun (lam : ℝ) (PR q : R → ℝ) (n : ℕ → R → ℕ) : Prop :=
  n 0 = 0 ∧ ∀ t : ℕ, ∃ rStar : R,
    (∀ b : R,
      q b + lam * ((Fintype.card R : ℝ) + (t : ℝ)) * (PR b / (1 + (n t b : ℝ))) ≤
        q rStar + lam * ((Fintype.card R : ℝ) + (t : ℝ)) * (PR rStar / (1 + (n t rStar : ℝ)))) ∧
      n (t + 1) = Function.update (n t) rStar (n t rStar + 1)
lemma isConstantTargetPUCTRun_def (lam : ℝ) (PR q : R → ℝ) (n : ℕ → R → ℕ) :
    IsConstantTargetPUCTRun lam PR q n ↔ n 0 = 0 ∧ ∀ t : ℕ, ∃ rStar : R,
      (∀ b : R, q b + lam * ((Fintype.card R : ℝ) + (t : ℝ)) * (PR b / (1 + (n t b : ℝ))) ≤
        q rStar + lam * ((Fintype.card R : ℝ) + (t : ℝ)) * (PR rStar / (1 + (n t rStar : ℝ)))) ∧
        n (t + 1) = Function.update (n t) rStar (n t rStar + 1) := Iff.rfl

private lemma sum_visits_eq_of_unit_step {n : ℕ → R → ℕ} (h0 : n 0 = 0)
    (hstep : ∀ t : ℕ, ∃ rStar : R, n (t + 1) = Function.update (n t) rStar (n t rStar + 1))
    (t : ℕ) : ∑ r : R, n t r = t := by
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    obtain ⟨rStar, hup⟩ := hstep t
    rw [hup, ← Finset.add_sum_erase _ _ (Finset.mem_univ rStar), Function.update_self]
    have herase : (∑ r ∈ Finset.univ.erase rStar, Function.update (n t) rStar (n t rStar + 1) r) =
        ∑ r ∈ Finset.univ.erase rStar, n t r :=
      Finset.sum_congr rfl fun r hr ↦ Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
    have hprev := Finset.add_sum_erase Finset.univ (n t) (Finset.mem_univ rStar); omega

/-- After $t$ steps of `IsReverseKLTrackingRun`, total visits across $R$ equal $t$. -/
theorem IsReverseKLTrackingRun.sum_visits_eq {barPiR : R → ℝ} {n : ℕ → R → ℕ}
    (hRun : IsReverseKLTrackingRun barPiR n) (t : ℕ) : ∑ r : R, n t r = t :=
  sum_visits_eq_of_unit_step hRun.1 (fun k ↦ ⟨(hRun.2 k).choose, (hRun.2 k).choose_spec.2⟩) t

/-- After $t$ steps of `IsConstantTargetPUCTRun`, total visits across $R$ equal $t$. -/
theorem IsConstantTargetPUCTRun.sum_visits_eq {lam : ℝ} {PR q : R → ℝ} {n : ℕ → R → ℕ}
    (hRun : IsConstantTargetPUCTRun lam PR q n) (t : ℕ) : ∑ r : R, n t r = t :=
  sum_visits_eq_of_unit_step hRun.1 (fun k ↦ ⟨(hRun.2 k).choose, (hRun.2 k).choose_spec.2⟩) t

end TrackingDefs

private lemma exists_one_add_le_mul_prob {R : Type*} [Fintype R] [Nonempty R]
    {p : R → ℝ} (hp : ProbabilityTheory.IsProbDist p) {m : R → ℕ} {t : ℕ}
    (hsum : ∑ b : R, m b = t) :
    ∃ b₀ : R, 1 + (m b₀ : ℝ) ≤ ((Fintype.card R : ℝ) + (t : ℝ)) * p b₀ := by
  by_contra! hlt
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ ↦ hlt b
  have hlhs : (∑ b : R, ((Fintype.card R : ℝ) + (t : ℝ)) * p b) = (Fintype.card R : ℝ) + t := by
    rw [← Finset.mul_sum, hp.2, mul_one]
  have hm : (∑ b : R, (m b : ℝ)) = (t : ℝ) := by exact_mod_cast hsum
  have hrhs : (∑ b : R, (1 + (m b : ℝ))) = (Fintype.card R : ℝ) + t := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hm]
  linarith

/-- General $\ell_\infty$ smoothing-error bound: whenever $\sum_b m(b) = t$ and
$m(b) \le (|R| + t)\,\bar{\pi}_R(b)$, $\|\hat{\pi}_R - \bar{\pi}_R\|_\infty \le
\frac{|R| - 1}{|R| + t}$. -/
theorem norm_smoothedNatVisitPolicy_sub_le_of_count_le {R : Type*} [Fintype R] [Nonempty R]
    {barPiR : R → ℝ} (hBar : ProbabilityTheory.IsProbDist barPiR) {m : R → ℕ} {t : ℕ}
    (hsum : ∑ b : R, m b = t)
    (hle : ∀ b : R, (m b : ℝ) ≤ ((Fintype.card R : ℝ) + (t : ℝ)) * barPiR b) :
    ‖smoothedNatVisitPolicy m - barPiR‖ ≤
      ((Fintype.card R : ℝ) - 1) / ((Fintype.card R : ℝ) + (t : ℝ)) := by
  classical
  set S : ℝ := (Fintype.card R : ℝ) + (t : ℝ)
  have hcard1_nn : 0 ≤ (Fintype.card R : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Fintype.card R : ℝ) := by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    linarith
  have hS_pos : 0 < S :=
    add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)
  rw [pi_norm_le_iff_of_nonneg (div_nonneg hcard1_nn hS_pos.le)]
  intro r; rw [Pi.sub_apply, Real.norm_eq_abs]
  have hsum_cast : (∑ c : R, (m c : ℝ)) = (t : ℝ) := by exact_mod_cast hsum
  set δ : R → ℝ := fun b ↦ 1 + (m b : ℝ) - S * barPiR b
  have hdiff_eq : smoothedNatVisitPolicy m r - barPiR r = δ r / S := by
    rw [smoothedNatVisitPolicy_def, smoothedVisitPolicy_def, hsum_cast]
    dsimp [δ, S]; have := hS_pos.ne'; field_simp
  rw [hdiff_eq, abs_div, abs_of_pos hS_pos, div_le_div_iff_of_pos_right hS_pos]
  have hδ_le_one : ∀ b : R, δ b ≤ 1 := fun b ↦ by dsimp [δ]; linarith [hle b]
  have herase_sum : δ r + ∑ b ∈ Finset.univ.erase r, δ b = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    dsimp [δ]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hsum_cast, ← Finset.mul_sum, hBar.2, mul_one]
    dsimp [S]; ring
  have hc := Finset.card_erase_add_one (Finset.mem_univ r); rw [Finset.card_univ] at hc
  have herase_card : ((Finset.univ.erase r).card : ℝ) = (Fintype.card R : ℝ) - 1 := by
    have hcR : ((Finset.univ.erase r).card : ℝ) + 1 = (Fintype.card R : ℝ) := by exact_mod_cast hc
    linarith
  have hlow : -((Fintype.card R : ℝ) - 1) ≤ δ r := by
    have herase_le := (Finset.sum_le_sum fun b (_ : b ∈ Finset.univ.erase r) ↦ hδ_le_one b).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one, herase_card])
    linarith
  refine abs_le.mpr ⟨hlow, ?_⟩
  rcases lt_or_ge (Fintype.card R) 2 with hlt2 | hge2
  · have hcard_eq : Fintype.card R = 1 :=
      le_antisymm (Nat.le_of_lt_succ hlt2) (Nat.succ_le_of_lt Fintype.card_pos)
    have herase_empty : Finset.univ.erase r = ∅ :=
      Finset.card_eq_zero.mp (Nat.succ.inj (hc.trans hcard_eq))
    rw [herase_empty, Finset.sum_empty, add_zero] at herase_sum
    rw [herase_sum, hcard_eq]; norm_num
  · have hge2_R : (2 : ℝ) ≤ (Fintype.card R : ℝ) := by exact_mod_cast hge2
    linarith [hδ_le_one r]

section TrackingBounds

variable {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]

/-- Canonical greedy reversed-KL tracking sequence on nonempty finite `R`. -/
def reverseKLTrackingRun (barPiR : R → ℝ) : ℕ → R → ℕ
  | 0 => 0
  | t + 1 =>
    let nt := reverseKLTrackingRun barPiR t
    let rStar := (Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun b ↦ barPiR b / (1 + (nt b : ℝ)))).choose
    Function.update nt rStar (nt rStar + 1)

/-- `reverseKLTrackingRun barPiR` satisfies `IsReverseKLTrackingRun barPiR`. -/
theorem isReverseKLTrackingRun_reverseKLTrackingRun (barPiR : R → ℝ) :
    IsReverseKLTrackingRun barPiR (reverseKLTrackingRun barPiR) := by
  refine ⟨rfl, fun t ↦ ?_⟩
  let hs := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b ↦ barPiR b / (1 + (reverseKLTrackingRun barPiR t b : ℝ)))
  exact ⟨hs.choose, fun b ↦ (Finset.le_sup' _ (Finset.mem_univ b)).trans_eq hs.choose_spec.2, rfl⟩

/-- Canonical greedy constant-target PUCT visit sequence on nonempty finite `R`. -/
def constantTargetPUCTRun (lam : ℝ) (PR q : R → ℝ) : ℕ → R → ℕ
  | 0 => 0
  | t + 1 =>
    let nt := constantTargetPUCTRun lam PR q t
    let rStar := (Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun b ↦ q b + lam * ((Fintype.card R : ℝ) + (t : ℝ)) * (PR b / (1 + (nt b : ℝ))))).choose
    Function.update nt rStar (nt rStar + 1)

/-- `constantTargetPUCTRun lam PR q` satisfies `IsConstantTargetPUCTRun lam PR q`. -/
theorem isConstantTargetPUCTRun_constantTargetPUCTRun (lam : ℝ) (PR q : R → ℝ) :
    IsConstantTargetPUCTRun lam PR q (constantTargetPUCTRun lam PR q) := by
  refine ⟨rfl, fun t ↦ ?_⟩
  let nt := constantTargetPUCTRun lam PR q t
  let hs := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b ↦ q b + lam * ((Fintype.card R : ℝ) + (t : ℝ)) * (PR b / (1 + (nt b : ℝ))))
  exact ⟨hs.choose, fun b ↦ (Finset.le_sup' _ (Finset.mem_univ b)).trans_eq hs.choose_spec.2, rfl⟩

/-- Inductive visit-count upper bound $n_t(r) \le (|R| + t)\,\bar{\pi}_R(r)$ for reversed-KL
tracking. -/
theorem reverseKLTracking_count_le {barPiR : R → ℝ}
    (hBar : ProbabilityTheory.IsProbDist barPiR) {n : ℕ → R → ℕ}
    (hRun : IsReverseKLTrackingRun barPiR n) (t : ℕ) (r : R) :
    (n t r : ℝ) ≤ ((Fintype.card R : ℝ) + (t : ℝ)) * barPiR r := by
  induction t generalizing r with
  | zero =>
    rw [congrFun hRun.1 r]; simp only [Pi.zero_apply, Nat.cast_zero, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hBar.1 r)
  | succ t ih =>
    set S : ℝ := (Fintype.card R : ℝ) + (t : ℝ)
    have hS : 0 < S := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)
    obtain ⟨rStar, hmax, hup⟩ := hRun.2 t
    obtain ⟨b₀, hb₀⟩ := exists_one_add_le_mul_prob hBar (hRun.sum_visits_eq t)
    rw [hup, show (Fintype.card R : ℝ) + ((t + 1 : ℕ) : ℝ) = S + 1 by dsimp [S]; push_cast; ring]
    by_cases hr : r = rStar
    · subst hr; rw [Function.update_self, Nat.cast_add, Nat.cast_one]
      have hb₀_div : 1 / S ≤ barPiR b₀ / (1 + (n t b₀ : ℝ)) :=
        (div_le_div_iff₀ hS (by positivity)).mpr (by linarith)
      have hmul := (div_le_div_iff₀ hS (by positivity)).mp (hb₀_div.trans (hmax b₀))
      nlinarith [hBar.1 r]
    · rw [Function.update_of_ne hr]; nlinarith [ih r, hBar.1 r]

/-- Inductive visit-count upper bound $n_t(r) \le (|R| + t)\,\bar{\pi}_R(r)$ for constant-target
PUCT tracking toward $\bar{\pi}_R = \mathrm{optInnerPolicy}(\lambda, P_R, q)$. -/
theorem constantTargetPUCT_count_le {lam : ℝ} (hlam : 0 < lam) {PR q : R → ℝ}
    (hPR : IsPosProbVec PR) {n : ℕ → R → ℕ} (hRun : IsConstantTargetPUCTRun lam PR q n)
    (t : ℕ) (r : R) :
    (n t r : ℝ) ≤ ((Fintype.card R : ℝ) + (t : ℝ)) * optInnerPolicy lam PR q r := by
  set barPiR := optInnerPolicy lam PR q; set α := innerDualAlpha lam PR q
  have hbar : IsPosProbVec barPiR := isPosProbVec_optInnerPolicy hlam hPR q
  have hscore_eq : ∀ (m : R → ℕ) (S : ℝ) (b : R),
      q b + lam * S * (PR b / (1 + (m b : ℝ))) =
        α + lam * PR b * (S / (1 + (m b : ℝ)) - 1 / barPiR b) := fun m S b ↦ by
    have hα : 0 < α - q b := sub_pos.mpr
      ((Finset.le_sup' q (Finset.mem_univ b)).trans_lt (sup'_lt_innerDualAlpha hlam hPR q))
    have hqb : q b = α - lam * PR b / barPiR b := by
      have hopt : barPiR b = lam * PR b / (α - q b) := optInnerPolicy_def lam PR q b
      have := (hPR.1 b).ne'; have := hlam.ne'; have := hα.ne'
      rw [hopt]; field_simp; ring
    rw [hqb]; ring
  induction t generalizing r with
  | zero =>
    rw [congrFun hRun.1 r]; simp only [Pi.zero_apply, Nat.cast_zero, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hbar.1 r).le
  | succ t ih =>
    set S : ℝ := (Fintype.card R : ℝ) + (t : ℝ)
    obtain ⟨rStar, hmax, hup⟩ := hRun.2 t
    obtain ⟨b₀, hb₀⟩ := exists_one_add_le_mul_prob hbar.isProbDist (hRun.sum_visits_eq t)
    rw [hup, show (Fintype.card R : ℝ) + ((t + 1 : ℕ) : ℝ) = S + 1 by dsimp [S]; push_cast; ring]
    by_cases hr : r = rStar
    · subst hr; rw [Function.update_self, Nat.cast_add, Nat.cast_one]
      have hb₀_ge : 1 / barPiR b₀ ≤ S / (1 + (n t b₀ : ℝ)) :=
        (div_le_div_iff₀ (hbar.1 b₀) (by positivity)).mpr (by linarith)
      have hsc_b₀ : α ≤ q b₀ + lam * S * (PR b₀ / (1 + (n t b₀ : ℝ))) := by
        rw [hscore_eq]; linarith [mul_nonneg (mul_pos hlam (hPR.1 b₀)).le (sub_nonneg.mpr hb₀_ge)]
      have hsc_r : α ≤ α + lam * PR r * (S / (1 + (n t r : ℝ)) - 1 / barPiR r) := by
        rw [← hscore_eq]; exact hsc_b₀.trans (hmax b₀)
      have hdiff_nn : 0 ≤ S / (1 + (n t r : ℝ)) - 1 / barPiR r := by
        by_contra hneg; push Not at hneg
        linarith [mul_neg_of_pos_of_neg (mul_pos hlam (hPR.1 r)) hneg]
      have hmul := (div_le_div_iff₀ (hbar.1 r) (by positivity)).mp (sub_nonneg.mp hdiff_nn)
      nlinarith [(hbar.1 r).le]
    · rw [Function.update_of_ne hr]; nlinarith [ih r, (hbar.1 r).le]

/-- Inner $\ell_\infty$ tracking bound $\Vert\hat{\pi}_R - \bar{\pi}_R\Vert_\infty \le
\frac{|R| - 1}{|R| + t}$ for any reversed-KL tracking trajectory. -/
theorem reverseKLTracking_linf_bound {barPiR : R → ℝ}
    (hBar : ProbabilityTheory.IsProbDist barPiR) {n : ℕ → R → ℕ}
    (hRun : IsReverseKLTrackingRun barPiR n) (t : ℕ) :
    ‖smoothedNatVisitPolicy (n t) - barPiR‖ ≤
      ((Fintype.card R : ℝ) - 1) / ((Fintype.card R : ℝ) + (t : ℝ)) :=
  norm_smoothedNatVisitPolicy_sub_le_of_count_le hBar (hRun.sum_visits_eq t)
    (reverseKLTracking_count_le hBar hRun t)

/-- Inner $\ell_\infty$ tracking bound $\Vert\hat{\pi}_R - \bar{\pi}_R\Vert_\infty \le
\frac{|R| - 1}{|R| + t}$ for constant-target PUCT tracking toward
$\bar{\pi}_R = \mathrm{optInnerPolicy}(\lambda, P_R, q)$. -/
theorem constantTargetPUCT_linf_bound {lam : ℝ} (hlam : 0 < lam) {PR q : R → ℝ}
    (hPR : IsPosProbVec PR) {n : ℕ → R → ℕ} (hRun : IsConstantTargetPUCTRun lam PR q n) (t : ℕ) :
    ‖smoothedNatVisitPolicy (n t) - optInnerPolicy lam PR q‖ ≤
      ((Fintype.card R : ℝ) - 1) / ((Fintype.card R : ℝ) + (t : ℝ)) :=
  norm_smoothedNatVisitPolicy_sub_le_of_count_le
    (isPosProbVec_optInnerPolicy hlam hPR q).isProbDist
    (hRun.sum_visits_eq t) (constantTargetPUCT_count_le hlam hPR hRun t)

end TrackingBounds

/-! ### 3. Root Gate Counts, Outer Hoeffding Bound, and Anytime Sample Complexity -/

/-- Realized root gate count $n_H(h) = |\{k \in \{0,\dots,N-1\} : X_k(\omega) = h\}|$. -/
def rootGateCount {N : ℕ} {Ω H : Type*} [DecidableEq H]
    (X : Fin N → Ω → H) (ω : Ω) (h : H) : ℕ :=
  (Finset.univ.filter (fun k : Fin N ↦ X k ω = h)).card
lemma rootGateCount_def {N : ℕ} {Ω H : Type*} [DecidableEq H]
    (X : Fin N → Ω → H) (ω : Ω) (h : H) :
    rootGateCount X ω h = (Finset.univ.filter (fun k : Fin N ↦ X k ω = h)).card := rfl

/-- Root gate counts across all hotspots sum to $N$. -/
@[simp] theorem sum_rootGateCount_eq {N : ℕ} {Ω H : Type*} [Fintype H] [DecidableEq H]
    (X : Fin N → Ω → H) (ω : Ω) : ∑ h : H, rootGateCount X ω h = N := by
  simp only [rootGateCount, Finset.card_filter]; rw [Finset.sum_comm]; simp

/-- Empirical root hotspot frequency `ProbabilityTheory.empiricalFreq X ω h` equals
$n_H(h) / N$. -/
theorem empiricalFreq_eq_rootGateCount_div {N : ℕ} {Ω H : Type*} [DecidableEq H]
    (X : Fin N → Ω → H) (ω : Ω) (h : H) :
    ProbabilityTheory.empiricalFreq X ω h = (rootGateCount X ω h : ℝ) / (N : ℝ) := by
  rw [ProbabilityTheory.empiricalFreq_def, rootGateCount, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, div_eq_inv_mul]

private lemma integral_eq_singleton_prob_of_aemeasurable {Ω H : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSingletonClass H] [DecidableEq H]
    {μ : Measure Ω} {Z : Ω → H} (hZ : AEMeasurable Z μ) (h : H) :
    (∫ ω, (if Z ω = h then (1 : ℝ) else 0) ∂μ) = μ.real {ω | Z ω = h} := by
  have hfun_ae : (fun ω ↦ if Z ω = h then (1 : ℝ) else 0) =ᵐ[μ]
      (hZ.mk Z ⁻¹' {h}).indicator (1 : Ω → ℝ) := by
    filter_upwards [hZ.ae_eq_mk] with ω hω; by_cases hh : hZ.mk Z ω = h <;> simp [hω, hh]
  have hset_ae : ({ω | Z ω = h} : Set Ω) =ᵐ[μ] hZ.mk Z ⁻¹' {h} := by
    filter_upwards [hZ.ae_eq_mk] with ω hω; simp [hω]
  rw [integral_congr_ae hfun_ae,
    integral_indicator_one (hZ.measurable_mk (measurableSet_singleton h)),
    measureReal_congr hset_ae]

private lemma isProbDist_of_singleton_law {Ω H : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSingletonClass H]
    [Fintype H] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → H} (hZ : AEMeasurable Z μ)
    {barPiH : H → ℝ} (hlaw : ∀ h : H, μ.real {ω | Z ω = h} = barPiH h) :
    ProbabilityTheory.IsProbDist barPiH := by
  classical
  refine ⟨fun h ↦ hlaw h ▸ measureReal_nonneg, ?_⟩
  simp_rw [← hlaw, ← integral_eq_singleton_prob_of_aemeasurable hZ]
  have hint : ∀ h ∈ (Finset.univ : Finset H),
      Integrable (fun ω ↦ if Z ω = h then (1 : ℝ) else 0) μ := fun h _ ↦ by
    have hmeas : Measurable (fun x : H ↦ if x = h then (1 : ℝ) else 0) :=
      fun s _ ↦ (Set.toFinite ((fun x : H ↦ if x = h then (1 : ℝ) else 0) ⁻¹' s)).measurableSet
    exact Integrable.of_mem_Icc 0 1 (hmeas.comp_aemeasurable hZ)
      (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
  rw [← integral_finsetSum Finset.univ hint]; simp

section SampleComplexityBounds

variable {N : ℕ} [NeZero N] {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
  [MeasurableSingletonClass H] [Fintype H] [Nonempty H] [DecidableEq H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Outer hotspot uniform Hoeffding bound.** For $N \ge 1$ i.i.d. root hotspot samples
$X_0, \dots, X_{N-1}$ drawn from $\bar{\pi}_H$ and $\delta \in (0, 1]$,
$\|\hat{\pi}_H(\omega) - \bar{\pi}_H\|_\infty \le \sqrt{\frac{\log(2|H| / \delta)}{2N}}$ holds with
probability at least $1 - \delta$. -/
theorem outer_hotspot_hoeffding_bound {X : Fin N → Ω → H}
    (h_indep : ProbabilityTheory.iIndepFun X μ)
    (h_ident : ∀ k : Fin N, ProbabilityTheory.IdentDistrib (X k) (X 0) μ μ)
    {barPiH : H → ℝ} (hlaw : ∀ h : H, μ.real {ω | X 0 ω = h} = barPiH h)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | ‖ProbabilityTheory.empiricalFreq X ω - barPiH‖ ≤
      Real.sqrt (Real.log (2 * (Fintype.card H : ℝ) / δ) / (2 * (N : ℝ)))} := by
  let f : H → H → ℝ := fun h ξ ↦ if ξ = h then 1 else 0
  have hf_meas : ∀ h : H, Measurable (f h) := fun h ↦ by
    rw [show f h = ({h} : Set H).indicator (1 : H → ℝ) by
      ext ξ; by_cases hξ : ξ = h <;> simp [f, hξ]]
    exact measurable_const.indicator (measurableSet_singleton h)
  have hf_mem : ∀ h ξ : H, f h ξ ∈ Set.Icc (0 : ℝ) 1 := fun h ξ ↦ by dsimp [f]; split_ifs <;> simp
  refine (ProbabilityTheory.uniform_hoeffding_confidence h_indep h_ident hf_meas hf_mem
    hδ0 hδ1).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, one_mul] at hω ⊢
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro h; rw [Pi.sub_apply, Real.norm_eq_abs, ProbabilityTheory.empiricalFreq_def]
  have hint : (∫ ω', f h (X 0 ω') ∂μ) = barPiH h := by
    dsimp [f]; rw [integral_eq_singleton_prob_of_aemeasurable (h_ident 0).aemeasurable_snd h, hlaw]
  rw [← hint]; exact hω h

private lemma anytime_sample_complexity_of_inner_bound {R : Type*} [Fintype R] [Nonempty R]
    {X : Fin N → Ω → H} (h_indep : ProbabilityTheory.iIndepFun X μ)
    (h_ident : ∀ k : Fin N, ProbabilityTheory.IdentDistrib (X k) (X 0) μ μ) {barPiH : H → ℝ}
    (hlaw : ∀ h : H, μ.real {ω | X 0 ω = h} = barPiH h) {barPiR : H → R → ℝ}
    {nR : H → ℕ → R → ℕ} (hInnerBound : ∀ (h : H) (t : ℕ),
      ‖smoothedNatVisitPolicy (nR h t) - barPiR h‖ ≤
        ((Fintype.card R : ℝ) - 1) / ((Fintype.card R : ℝ) + (t : ℝ)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let hatPi : Ω → H × R → ℝ := fun ω ↦ factorizedPolicy (ProbabilityTheory.empiricalFreq X ω)
      (fun h ↦ smoothedNatVisitPolicy (nR h (rootGateCount X ω h)))
    1 - δ ≤ μ.real {ω | ‖hatPi ω - factorizedPolicy barPiH barPiR‖ ≤
      Real.sqrt (Real.log (2 * (Fintype.card H : ℝ) / δ) / (2 * (N : ℝ))) +
        Finset.univ.sup' Finset.univ_nonempty (fun h : H ↦
          ((Fintype.card R : ℝ) - 1) / ((Fintype.card R : ℝ) + (rootGateCount X ω h : ℝ)))} := by
  intro hatPi
  have hBarH : ProbabilityTheory.IsProbDist barPiH :=
    isProbDist_of_singleton_law (h_ident 0).aemeasurable_snd hlaw
  refine (outer_hotspot_hoeffding_bound h_indep h_ident hlaw hδ0 hδ1).trans
    (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine (norm_factorizedPolicy_sub_le (hatPiH := ProbabilityTheory.empiricalFreq X ω) hBarH
    (fun h ↦ (isPosProbVec_smoothedNatVisitPolicy (nR h (rootGateCount X ω h))).isProbDist)
    (barPiR := barPiR)).trans (add_le_add hω (Finset.sup'_le Finset.univ_nonempty _ fun h _ ↦ ?_))
  exact (hInnerBound h (rootGateCount X ω h)).trans (Finset.le_sup' (fun h' : H ↦
    ((Fintype.card R : ℝ) - 1) / ((Fintype.card R : ℝ) + (rootGateCount X ω h' : ℝ)))
    (Finset.mem_univ h))

/-- **Anytime sample complexity bound under reversed-KL inner tracking.** -/
theorem anytime_sample_complexity_reverseKL {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    {X : Fin N → Ω → H} (h_indep : ProbabilityTheory.iIndepFun X μ)
    (h_ident : ∀ k : Fin N, ProbabilityTheory.IdentDistrib (X k) (X 0) μ μ) {barPiH : H → ℝ}
    (hlaw : ∀ h : H, μ.real {ω | X 0 ω = h} = barPiH h) {barPiR : H → R → ℝ}
    (hBarR : ∀ h, ProbabilityTheory.IsProbDist (barPiR h)) {nR : H → ℕ → R → ℕ}
    (hInner : ∀ h, IsReverseKLTrackingRun (barPiR h) (nR h)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let hatPi : Ω → H × R → ℝ := fun ω ↦ factorizedPolicy (ProbabilityTheory.empiricalFreq X ω)
      (fun h ↦ smoothedNatVisitPolicy (nR h (rootGateCount X ω h)))
    1 - δ ≤ μ.real {ω | ‖hatPi ω - factorizedPolicy barPiH barPiR‖ ≤
      Real.sqrt (Real.log (2 * (Fintype.card H : ℝ) / δ) / (2 * (N : ℝ))) +
        Finset.univ.sup' Finset.univ_nonempty (fun h : H ↦
          ((Fintype.card R : ℝ) - 1) / ((Fintype.card R : ℝ) + (rootGateCount X ω h : ℝ)))} :=
  anytime_sample_complexity_of_inner_bound h_indep h_ident hlaw
    (fun h t ↦ reverseKLTracking_linf_bound (hBarR h) (hInner h) t) hδ0 hδ1

/-- **Anytime sample complexity bound for RegulationZero under constant-target PUCT tracking.** -/
theorem anytime_sample_complexity_bound {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    {X : Fin N → Ω → H} (h_indep : ProbabilityTheory.iIndepFun X μ)
    (h_ident : ∀ k : Fin N, ProbabilityTheory.IdentDistrib (X k) (X 0) μ μ) {barPiH : H → ℝ}
    (hlaw : ∀ h : H, μ.real {ω | X 0 ω = h} = barPiH h) {lamR : H → ℝ} (hlamR : ∀ h, 0 < lamR h)
    {PR : H → R → ℝ} (hPR : ∀ h, IsPosProbVec (PR h)) (q : H → R → ℝ) {nR : H → ℕ → R → ℕ}
    (hInner : ∀ h, IsConstantTargetPUCTRun (lamR h) (PR h) (q h) (nR h))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let hatPi : Ω → H × R → ℝ := fun ω ↦ factorizedPolicy (ProbabilityTheory.empiricalFreq X ω)
      (fun h ↦ smoothedNatVisitPolicy (nR h (rootGateCount X ω h)))
    let barPi : H × R → ℝ := factorizedPolicy barPiH (fun h ↦ optInnerPolicy (lamR h) (PR h) (q h))
    1 - δ ≤ μ.real {ω | ‖hatPi ω - barPi‖ ≤
      Real.sqrt (Real.log (2 * (Fintype.card H : ℝ) / δ) / (2 * (N : ℝ))) +
        Finset.univ.sup' Finset.univ_nonempty (fun h : H ↦
          ((Fintype.card R : ℝ) - 1) / ((Fintype.card R : ℝ) + (rootGateCount X ω h : ℝ)))} :=
  anytime_sample_complexity_of_inner_bound h_indep h_ident hlaw
    (fun h t ↦ constantTargetPUCT_linf_bound (hlamR h) (hPR h) (hInner h) t) hδ0 hδ1

end SampleComplexityBounds

/-! ### 4. End-to-End Multi-Sector ATFM and RegulationZero Joint Non-Vacuity -/

/-- Discrete measurable space structure on `Hotspot V` (`⊤`). -/
instance Hotspot.instMeasurableSpace {V : Type*} : MeasurableSpace (Hotspot V) := ⊤

/-- Singleton measurability for the discrete measurable space on `Hotspot V`. -/
instance Hotspot.instMeasurableSingletonClass {V : Type*} :
    MeasurableSingletonClass (Hotspot V) := ⟨fun _ ↦ trivial⟩

private lemma regulationZero_witness_of_two_hotspots {V F : Type*} [DecidableEq V] [Fintype V]
    [Fintype F] {S : TrafficSchedule V F} {C : V → ℤ → ℕ} {a b : Hotspot V} (hab : a ≠ b)
    (hact : S.activeHotspots C = {a, b}) (hsev : hotspotSeverity S C a ≠ hotspotSeverity S C b) :
    (S.activeHotspots C).card = 2 ∧ ∃ (instH : Nonempty ↥(S.activeHotspots C)),
      let H := ↥(S.activeHotspots C); let PH : H → ℝ := hotspotSoftmaxPrior S C 1
      IsPosProbVec PH ∧ (∃ h₁ h₂ : H, PH h₁ ≠ PH h₂) ∧
      (∀ (h : H) (r : Fin 3),
        (⟨h.1.volume, h.1.tStart, h.1.tEnd, r.val + 1⟩ : Regulation V).IsAdmissible) ∧
      ∃ (lamR : H → ℝ) (PR q : H → Fin 3 → ℝ) (nR : H → ℕ → Fin 3 → ℕ)
        (μ : Measure (Fin 64 → H)) (_ : IsProbabilityMeasure μ) (X : Fin 64 → (Fin 64 → H) → H),
        (∀ h, 0 < lamR h) ∧ (∀ h, IsPosProbVec (PR h)) ∧
        (∀ h, IsConstantTargetPUCTRun (lamR h) (PR h) (q h) (nR h)) ∧
        ProbabilityTheory.iIndepFun X μ ∧
        (∀ k : Fin 64, ProbabilityTheory.IdentDistrib (X k) (X 0) μ μ) ∧
        let U : H → ℝ := fun h ↦ innerOptimalValue (lamR h) (PR h) (q h)
        let barPiH : H → ℝ := optOuterPolicy 1 PH U
        let barPiR : H → Fin 3 → ℝ := fun h ↦ optInnerPolicy (lamR h) (PR h) (q h)
        let hatPi : (Fin 64 → H) → H × Fin 3 → ℝ := fun ω ↦
          factorizedPolicy (ProbabilityTheory.empiricalFreq X ω)
            (fun h ↦ smoothedNatVisitPolicy (nR h (rootGateCount X ω h)))
        (∀ h : H, μ.real {ω | X 0 ω = h} = barPiH h) ∧
        regularizedPolicyObj 1 PH lamR PR q barPiH barPiR = outerOptimalValue 1 PH U ∧
        Real.sqrt (Real.log (2 * (Fintype.card H : ℝ) / (1 / 2 : ℝ)) / (2 * (64 : ℝ))) < 1 / 4 ∧
        (1 / 2 : ℝ) ≤ μ.real {ω | ‖hatPi ω - factorizedPolicy barPiH barPiR‖ ≤
          Real.sqrt (Real.log (2 * (Fintype.card H : ℝ) / (1 / 2 : ℝ)) / (2 * (64 : ℝ))) +
            Finset.univ.sup' (@Finset.univ_nonempty H _ instH) (fun h : H ↦
              ((Fintype.card (Fin 3) : ℝ) - 1) /
                ((Fintype.card (Fin 3) : ℝ) + (rootGateCount X ω h : ℝ)))} := by
  have hcard : (S.activeHotspots C).card = 2 := by rw [hact, Finset.card_pair hab]
  let h₁ : ↥(S.activeHotspots C) := ⟨a, by rw [hact]; simp⟩
  let h₂ : ↥(S.activeHotspots C) := ⟨b, by rw [hact]; simp⟩
  let instH : Nonempty ↥(S.activeHotspots C) := ⟨h₁⟩
  refine ⟨hcard, instH, ?_⟩
  let H := ↥(S.activeHotspots C); have : Nonempty H := instH
  let PH : H → ℝ := hotspotSoftmaxPrior S C 1
  have hPH : IsPosProbVec PH := isPosProbVec_hotspotSoftmaxPrior S C 1
  have hPH_ne : PH h₁ ≠ PH h₂ := fun heq ↦ by
    dsimp [PH] at heq; rw [hotspotSoftmaxPrior_eq_div, hotspotSoftmaxPrior_eq_div] at heq
    have hden_pos : 0 < ∑ h' ∈ S.activeHotspots C, Real.exp (hotspotSeverity S C h' / 1) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨h₁.1, Finset.coe_mem h₁⟩
    have hinj := Real.exp_injective ((div_left_inj₀ hden_pos.ne').mp heq)
    dsimp [h₁, h₂] at hinj; exact hsev (by linarith)
  refine ⟨hPH, ⟨h₁, h₂, hPH_ne⟩, fun h r ↦ by
    have hh := (TrafficSchedule.mem_activeHotspots_iff S C h.1).mp (Finset.coe_mem h)
    exact ⟨hh.1, hh.2.1, Nat.succ_le_succ (Nat.zero_le r.val)⟩, ?_⟩
  let lamR : H → ℝ := fun _ ↦ 1
  let PR : H → Fin 3 → ℝ := fun _ r ↦ match r.val with | 0 => 1 / 2 | 1 => 1 / 3 | _ => 1 / 6
  let q : H → Fin 3 → ℝ := fun _ r ↦ (r.val : ℝ)
  let nR : H → ℕ → Fin 3 → ℕ := fun h ↦ constantTargetPUCTRun (lamR h) (PR h) (q h)
  have hlamR : ∀ h : H, 0 < lamR h := fun _ ↦ zero_lt_one
  have hPR : ∀ h : H, IsPosProbVec (PR h) := fun _ ↦
    ⟨fun r ↦ by fin_cases r <;> norm_num [PR], by rw [Fin.sum_univ_three]; norm_num [PR]⟩
  have hInner : ∀ h : H, IsConstantTargetPUCTRun (lamR h) (PR h) (q h) (nR h) :=
    fun h ↦ isConstantTargetPUCTRun_constantTargetPUCTRun (lamR h) (PR h) (q h)
  let barPiH : H → ℝ := optOuterPolicy 1 PH (fun h ↦ innerOptimalValue (lamR h) (PR h) (q h))
  have hbarH_pos : IsPosProbVec barPiH := isPosProbVec_optOuterPolicy 1 hPH _
  let ν : Measure H := MeasureTheory.finiteProbMeasure id barPiH
  have : IsProbabilityMeasure ν :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure id ⟨hbarH_pos.isProbDist.1, hbarH_pos.2⟩
  let μ : Measure (Fin 64 → H) := Measure.pi (fun _ : Fin 64 ↦ ν)
  let X : Fin 64 → (Fin 64 → H) → H := fun k ω ↦ ω k
  have hindep : ProbabilityTheory.iIndepFun X μ :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hident : ∀ k : Fin 64, ProbabilityTheory.IdentDistrib (X k) (X 0) μ μ := fun k ↦
    { aemeasurable_fst := (measurable_pi_apply k).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := (measurePreserving_eval (fun _ : Fin 64 ↦ ν) k).map_eq.trans
        (measurePreserving_eval (fun _ : Fin 64 ↦ ν) 0).map_eq.symm }
  have hlaw : ∀ h : H, μ.real {ω | X 0 ω = h} = barPiH h := fun h ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 64 ↦ ν) 0
    rw [show ({ω : Fin 64 → H | X 0 ω = h} : Set _) = X 0 ⁻¹' {h} from rfl, measureReal_def,
      hmp.measure_preimage (measurableSet_singleton h).nullMeasurableSet]
    dsimp only [ν]; rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    dsimp only [id]; rw [Finset.sum_eq_single h (fun b _ hbh ↦ by simp [hbh])
      (fun hh ↦ absurd (Finset.mem_univ h) hh)]
    simp [ENNReal.toReal_ofReal (hbarH_pos.1 h).le]
  have hrad_lt :
      Real.sqrt (Real.log (2 * (Fintype.card H : ℝ) / (1 / 2 : ℝ)) / (2 * (64 : ℝ))) < 1 / 4 := by
    rw [Fintype.card_coe, hcard]; push_cast
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num)
            (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog8 : Real.log 8 ≤ 3 := (Real.log_le_iff_le_exp (by norm_num)).mpr h8
    exact (Real.sqrt_lt' (by norm_num)).mpr
      (by rw [show (2 : ℝ) * 2 / (1 / 2 : ℝ) = 8 by norm_num]; linarith)
  have hanytime := anytime_sample_complexity_bound (N := 64) (R := Fin 3)
    hindep hident hlaw hlamR hPR q hInner (δ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨lamR, PR, q, nR, μ, inferInstance, X, hlamR, hPR, hInner, hindep, hident, hlaw,
    (proposition_one_pi_ref zero_lt_one hPH hlamR hPR q).2.1, hrad_lt,
    (show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num).trans_le hanytime⟩

private def witnessSchedule : TrafficSchedule Bool (Fin 4) where
  route f := if f.val < 2 then [false, true] else [true]
  entryTime v _ := match v with | false => 0 | true => 150
  exitTime v _ := match v with | false => 10 | true => 160
  lt_exit _ v _ := by cases v <;> norm_num
  route_chain f := by by_cases hf : f.val < 2 <;> simp [hf]

private lemma witnessSchedule_binEntryCount (v : Bool) (t : ℤ) :
    witnessSchedule.binEntryCount v t =
      match v with | false => if t = 0 then 2 else 0 | true => if t = 10 then 4 else 0 := by
  have he0 : entryBin 0 = 0 := by rw [entryBin_def, binWidth_def]; norm_num
  have he150 : entryBin 150 = 10 := by rw [entryBin_def, binWidth_def]; norm_num
  rw [TrafficSchedule.binEntryCount_def]; cases v
  · by_cases ht : t = 0
    · subst ht; rw [show witnessSchedule.flightsEnteringBin false 0 = {0, 1} by
        ext f; simp only [TrafficSchedule.mem_flightsEnteringBin_iff,
          TrafficSchedule.mem_footprint_iff, witnessSchedule, he0, and_true, Finset.mem_insert,
          Finset.mem_singleton]; fin_cases f <;> decide]; decide
    · simp only [ht, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro f hf; rw [TrafficSchedule.mem_flightsEnteringBin_iff] at hf
      exact ht (by simpa [witnessSchedule, he0] using hf.2.symm)
  · by_cases ht : t = 10
    · subst ht; rw [show witnessSchedule.flightsEnteringBin true 10 = Finset.univ by
        ext f; simp only [TrafficSchedule.mem_flightsEnteringBin_iff,
          TrafficSchedule.mem_footprint_iff, witnessSchedule, he150, and_true, Finset.mem_univ,
          iff_true]; by_cases hf : f.val < 2 <;> simp [hf]]; decide
    · simp only [ht, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro f hf; rw [TrafficSchedule.mem_flightsEnteringBin_iff] at hf
      exact ht (by simpa [witnessSchedule, he150] using hf.2.symm)

private lemma witnessSchedule_excessDemand (v : Bool) (t : ℤ) :
    witnessSchedule.excessDemand (fun _ _ ↦ 1) v t =
      if v then (if 7 ≤ t ∧ t ≤ 10 then 3 else -1) else (if -3 ≤ t ∧ t ≤ 0 then 1 else -1) := by
  rw [TrafficSchedule.excessDemand_def, TrafficSchedule.rollingDemand_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    witnessSchedule_binEntryCount, Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat]
  cases v <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases ht : -3 ≤ t ∧ t ≤ 0
    · rw [ite_eq_left ht]
      rcases (by omega : t = -3 ∨ t = -2 ∨ t = -1 ∨ t = 0) with rfl | rfl | rfl | rfl <;> norm_num
    · rw [ite_eq_right ht]; have : t ≠ 0 ∧ t + 1 ≠ 0 ∧ t + 2 ≠ 0 ∧ t + 3 ≠ 0 := by omega
      simp only [this.1, this.2.1, this.2.2.1, this.2.2.2, ↓reduceIte]; norm_num
  · by_cases ht : 7 ≤ t ∧ t ≤ 10
    · rw [ite_eq_left ht]
      rcases (by omega : t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10) with rfl | rfl | rfl | rfl <;> norm_num
    · rw [ite_eq_right ht]; have : t ≠ 10 ∧ t + 1 ≠ 10 ∧ t + 2 ≠ 10 ∧ t + 3 ≠ 10 := by omega
      simp only [this.1, this.2.1, this.2.2.1, this.2.2.2, ↓reduceIte]; norm_num

private lemma exists_witnessSchedule_specs :
    ∃ (S : TrafficSchedule Bool (Fin 4)) (C : Bool → ℤ → ℕ),
      S.IsInitialDaySchedule ∧ (∃ f : Fin 4, 2 ≤ (S.route f).length) ∧
      S.activeHotspots C = {(⟨false, 0, 0⟩ : Hotspot Bool), ⟨true, 7, 10⟩} ∧
      hotspotSeverity S C ⟨false, 0, 0⟩ = 1 ∧ hotspotSeverity S C ⟨true, 7, 10⟩ = 12 := by
  let C : Bool → ℤ → ℕ := fun _ _ ↦ 1
  have hh1 : witnessSchedule.IsHotspotSegment C ⟨false, 0, 0⟩ := by
    refine ⟨le_rfl, fun t ht ↦ ?_, fun t ht ↦ ?_, Or.inl rfl, Or.inr ?_⟩
    · rw [Hotspot.mem_bins_iff] at ht; rw [mem_planningBins_iff]; dsimp at ht; omega
    · rw [Hotspot.mem_bins_iff] at ht; dsimp at ht ⊢; obtain rfl : t = 0 := by omega
      rw [witnessSchedule_excessDemand]; norm_num
    · dsimp; rw [witnessSchedule_excessDemand]; norm_num
  have hh2 : witnessSchedule.IsHotspotSegment C ⟨true, 7, 10⟩ := by
    refine ⟨by decide, fun t ht ↦ ?_, fun t ht ↦ ?_, Or.inr ?_, Or.inr ?_⟩
    · rw [Hotspot.mem_bins_iff] at ht; rw [mem_planningBins_iff]; dsimp at ht; omega
    · rw [Hotspot.mem_bins_iff] at ht; dsimp at ht ⊢
      rw [witnessSchedule_excessDemand]; simp only [↓reduceIte]; rw [ite_eq_left ht]; norm_num
    · dsimp; rw [witnessSchedule_excessDemand]; norm_num
    · dsimp; rw [witnessSchedule_excessDemand]; norm_num
  have hInit : witnessSchedule.IsInitialDaySchedule := fun _ v _ ↦ by
    rw [planningHorizon_def]; cases v <;> norm_num [witnessSchedule]
  refine ⟨witnessSchedule, C, hInit, ⟨0, by simp [witnessSchedule]⟩, ?_, ?_, ?_⟩
  · ext h; rw [TrafficSchedule.mem_activeHotspots_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hh ↦ ?_, fun hmem ↦ by rcases hmem with rfl | rfl <;> assumption⟩
    have ht0_in : h.tStart ∈ h.bins := (Hotspot.mem_bins_iff h h.tStart).mpr ⟨le_rfl, hh.1⟩
    have ht0_plan : h.tStart ∈ planningBins := hh.2.1 ht0_in
    have ht0_pos : 0 < witnessSchedule.excessDemand C h.volume h.tStart := hh.2.2.1 h.tStart ht0_in
    cases hv : h.volume
    · rw [hv, witnessSchedule_excessDemand] at ht0_pos
      simp only [Bool.false_eq_true, ↓reduceIte] at ht0_pos
      have h0_plan := mem_planningBins_iff.mp ht0_plan
      have ht0_eq : h.tStart = 0 := by split_ifs at ht0_pos <;> omega
      have hex0 : 0 < witnessSchedule.excessDemand C false 0 := by
        rw [witnessSchedule_excessDemand]; norm_num
      exact Or.inl ((witnessSchedule.existsUnique_hotspot_of_excess_pos C (ht0_eq ▸ ht0_plan)
        hex0).unique ⟨hh, hv, ht0_eq ▸ ht0_in⟩
        ⟨hh1, rfl, (Hotspot.mem_bins_iff _ _).mpr ⟨le_rfl, le_rfl⟩⟩)
    · rw [hv, witnessSchedule_excessDemand] at ht0_pos; simp only [↓reduceIte] at ht0_pos
      have ht0_range : 7 ≤ h.tStart ∧ h.tStart ≤ 10 := by split_ifs at ht0_pos <;> omega
      exact Or.inr ((witnessSchedule.existsUnique_hotspot_of_excess_pos C ht0_plan
        (hv ▸ hh.2.2.1 h.tStart ht0_in)).unique ⟨hh, hv, ht0_in⟩
        ⟨hh2, rfl, (Hotspot.mem_bins_iff _ _).mpr ht0_range⟩)
  · rw [hotspotSeverity_def, Hotspot.bins_def]; dsimp only
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [show witnessSchedule.excessDemand C false 0 = 1 by
      rw [witnessSchedule_excessDemand]; norm_num]; norm_num
  · rw [hotspotSeverity_def, Hotspot.bins_def]; dsimp only
    have hsum : ∑ t ∈ Finset.Icc (7 : ℤ) 10, max (witnessSchedule.excessDemand C true t : ℝ) 0 =
        ∑ _t ∈ Finset.Icc (7 : ℤ) 10, (3 : ℝ) := Finset.sum_congr rfl fun t ht ↦ by
      rw [Finset.mem_Icc] at ht; rw [show witnessSchedule.excessDemand C true t = 3 by
        rw [witnessSchedule_excessDemand]; simp only [↓reduceIte]; rw [ite_eq_left ht]]; norm_num
    rw [hsum, Finset.sum_const, Int.card_Icc]; norm_num

/-- **End-to-end ATFM and RegulationZero joint non-vacuity theorem.** -/
theorem exists_atfm_regulationZero_witness :
    ∃ (S : TrafficSchedule Bool (Fin 4)) (C : Bool → ℤ → ℕ),
      S.IsInitialDaySchedule ∧ (∃ f : Fin 4, 2 ≤ (S.route f).length) ∧
      (S.activeHotspots C).card = 2 ∧ ∃ (instH : Nonempty ↥(S.activeHotspots C)),
        let H := ↥(S.activeHotspots C); let PH : H → ℝ := hotspotSoftmaxPrior S C 1
        IsPosProbVec PH ∧ (∃ h₁ h₂ : H, PH h₁ ≠ PH h₂) ∧
        (∀ (h : H) (r : Fin 3),
          (⟨h.1.volume, h.1.tStart, h.1.tEnd, r.val + 1⟩ : Regulation Bool).IsAdmissible) ∧
        ∃ (lamR : H → ℝ) (PR q : H → Fin 3 → ℝ) (nR : H → ℕ → Fin 3 → ℕ)
          (μ : Measure (Fin 64 → H)) (_ : IsProbabilityMeasure μ) (X : Fin 64 → (Fin 64 → H) → H),
          (∀ h, 0 < lamR h) ∧ (∀ h, IsPosProbVec (PR h)) ∧
          (∀ h, IsConstantTargetPUCTRun (lamR h) (PR h) (q h) (nR h)) ∧
          ProbabilityTheory.iIndepFun X μ ∧
          (∀ k : Fin 64, ProbabilityTheory.IdentDistrib (X k) (X 0) μ μ) ∧
          let U : H → ℝ := fun h ↦ innerOptimalValue (lamR h) (PR h) (q h)
          let barPiH : H → ℝ := optOuterPolicy 1 PH U
          let barPiR : H → Fin 3 → ℝ := fun h ↦ optInnerPolicy (lamR h) (PR h) (q h)
          let hatPi : (Fin 64 → H) → H × Fin 3 → ℝ := fun ω ↦
            factorizedPolicy (ProbabilityTheory.empiricalFreq X ω)
              (fun h ↦ smoothedNatVisitPolicy (nR h (rootGateCount X ω h)))
          (∀ h : H, μ.real {ω | X 0 ω = h} = barPiH h) ∧
          regularizedPolicyObj 1 PH lamR PR q barPiH barPiR = outerOptimalValue 1 PH U ∧
          Real.sqrt (Real.log (2 * (Fintype.card H : ℝ) / (1 / 2 : ℝ)) / (2 * (64 : ℝ))) < 1 / 4 ∧
          (1 / 2 : ℝ) ≤ μ.real {ω | ‖hatPi ω - factorizedPolicy barPiH barPiR‖ ≤
            Real.sqrt (Real.log (2 * (Fintype.card H : ℝ) / (1 / 2 : ℝ)) / (2 * (64 : ℝ))) +
              Finset.univ.sup' (@Finset.univ_nonempty H _ instH) (fun h : H ↦
                ((Fintype.card (Fin 3) : ℝ) - 1) /
                  ((Fintype.card (Fin 3) : ℝ) + (rootGateCount X ω h : ℝ)))} := by
  obtain ⟨S, C, hInit, hRoute, hact, hsev1, hsev2⟩ := exists_witnessSchedule_specs
  obtain ⟨hcard, hrest⟩ := regulationZero_witness_of_two_hotspots (by decide) hact
    (by rw [hsev1, hsev2]; norm_num)
  exact ⟨S, C, hInit, hRoute, hcard, hrest⟩

end Papers.arxiv_2510_23402

end
