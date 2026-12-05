module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christodoulos Karavasilis, "Interval
   Selection with Binary Predictions", arXiv:2502.10314, https://arxiv.org/abs/2502.10314.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2502_10314.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval Selection with Binary Predictions — `Revoke-Proportional`

Formalization of Algorithm 4 (`Revoke-Proportional`, `alg:prop-revoke2`, `main.tex:481-497`),
Theorem 4.10 (`theo:prop-consistent`, `main.tex:499-537`), Theorem 4.11 (`main.tex:540-565`),
the `1`-increasing property (`main.tex:479`), and the consistency threshold comparison against
`2φ + 1` (`main.tex:580`) for Christodoulos Karavasilis, *Interval Selection with Binary
Predictions* (`arXiv:2502.10314`).

## Main definitions

- `RevokePropState`, `revokePropAlg`: Algorithm 4 (`Revoke-Proportional`) with parameter `λ > 1`.

## Main results

- `revokePropAlg_one_increasing`: `Revoke-Proportional` is `1`-increasing for all `λ ≥ 1`
  (`main.tex:479`).
- `revokePropAlg_consistent`: Theorem 4.10 (`theo:prop-consistent`, `main.tex:499-537`),
  `Revoke-Proportional` is `(3λ / (λ - 1))`-consistent for `λ > 1`.
- `revokePropAlg_robust`: Theorem 4.11 (`main.tex:540-565`), `Revoke-Proportional` is
  `((4λ² + 2λ) / (λ - 1))`-robust for `λ > 1`.
- `revokePropAlg_consistency_lt_lr_iff`: exact threshold comparison (`main.tex:580`):
  `3λ / (λ - 1) < 2φ + 1 ↔ (2 + √5) / (√5 - 1) < λ` for `λ > 1`.
- `section4_prop_nonvacuity_witness`: concrete non-degenerate intended-domain witness.
-/

public section

namespace Papers.arxiv_2502_10314

/-! ### Algorithm 4: `Revoke-Proportional` -/

/-- Internal state of Algorithm `Revoke-Proportional` (`alg:prop-revoke2`, `main.tex:481-497`):
current solution `sol` and subset `prdTrue` of intervals in `sol` whose arrival prediction bit
was `true`. -/
@[ext]
public structure RevokePropState where
  /-- Current independent solution set `S`. -/
  sol : Finset RealInterval
  /-- Subset of intervals in `sol` predicted optimal (`Prd = 1`). -/
  prdTrue : Finset RealInterval

/-- Total proportional weight `w_c = ∑_{J ∈ I_s} w(J)` of intervals in `S` conflicting with `I`. -/
private noncomputable def conflictWeight (S : Finset RealInterval) (I : RealInterval) : ℝ := by
  classical
  exact ∑ J ∈ S.filter (fun J ↦ Conflicts I J), J.length

private theorem conflictWeight_eq_sum (S : Finset RealInterval) (I : RealInterval)
    [DecidablePred fun J ↦ Conflicts I J] :
    conflictWeight S I = ∑ J ∈ S.filter (fun J ↦ Conflicts I J), J.length := by
  classical
  unfold conflictWeight
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext J; simp

private theorem conflictWeight_nonneg (S : Finset RealInterval) (I : RealInterval) :
    0 ≤ conflictWeight S I := by
  classical
  rw [conflictWeight_eq_sum]
  exact Finset.sum_nonneg fun J _ ↦ J.length_nonneg

/-- Main replacement rule of `Revoke-Proportional` (`main.tex:487`): `w(I) ≥ λ * w_c`. -/
private def revokePropMain (lam : ℝ) (S : Finset RealInterval) (I : RealInterval) : Prop :=
  lam * conflictWeight S I ≤ I.length

/-- Predictions replacement rule of `Revoke-Proportional` (`main.tex:490-491`):
`Prd(I) = 1`, `w(I) ≥ w_c`, and no conflicting interval in `S` was predicted optimal. -/
private def revokePropPred (S P : Finset RealInterval) (I : RealInterval) (p : Bool) : Prop :=
  p = true ∧ conflictWeight S I ≤ I.length ∧ ∀ J ∈ S, Conflicts I J → J ∉ P

/-- One-step state transition of `Revoke-Proportional`. -/
private noncomputable def revokePropStep (lam : ℝ) (st : RevokePropState)
    (x : RealInterval × Bool) : RevokePropState := by
  classical
  let I := x.1
  let p := x.2
  if revokePropMain lam st.sol I then
    let sol' := insert I (st.sol.filter fun J ↦ ¬ Conflicts I J)
    let p' := if p = true
      then insert I (st.prdTrue.filter fun J ↦ ¬ Conflicts I J)
      else st.prdTrue.filter fun J ↦ ¬ Conflicts I J
    exact ⟨sol', p'⟩
  else if revokePropPred st.sol st.prdTrue I p then
    exact ⟨insert I (st.sol.filter fun J ↦ ¬ Conflicts I J),
      insert I (st.prdTrue.filter fun J ↦ ¬ Conflicts I J)⟩
  else
    exact st

/-- Folded state of `Revoke-Proportional` on a stream prefix. -/
private noncomputable def revokePropFold (lam : ℝ) (xs : List (RealInterval × Bool)) :
    RevokePropState :=
  xs.foldl (revokePropStep lam) ⟨∅, ∅⟩

/-- Algorithm 4 (`Revoke-Proportional`, `alg:prop-revoke2`, `main.tex:481-497`) with parameter
`lam : ℝ` (`λ > 1`) as an `OnlineAlg`. -/
public noncomputable def revokePropAlg (lam : ℝ) : OnlineAlg where
  decide hist I p := by
    classical
    let st := revokePropFold lam hist
    exact decide (revokePropMain lam st.sol I ∨ revokePropPred st.sol st.prdTrue I p)

private theorem revokePropAlg_run_eq_sol (lam : ℝ) (xs : List (RealInterval × Bool)) :
    (revokePropAlg lam).run xs = (revokePropFold lam xs).sol := by
  classical
  induction xs using List.reverseRecOn with
  | nil => simp [revokePropFold]
  | append_singleton hist x ih =>
    rcases x with ⟨I, p⟩
    have hfold : revokePropFold lam (hist ++ [(I, p)]) =
        revokePropStep lam (revokePropFold lam hist) (I, p) := by
      simp [revokePropFold]
    rw [hfold]
    ext J
    rw [OnlineAlg.mem_run_append_singleton, ih]
    dsimp only [revokePropStep]
    have hdec : (revokePropAlg lam).decide hist I p = true ↔
        revokePropMain lam (revokePropFold lam hist).sol I ∨
          revokePropPred (revokePropFold lam hist).sol (revokePropFold lam hist).prdTrue I p := by
      change decide _ = true ↔ _
      exact decide_eq_true_iff
    by_cases hm : revokePropMain lam (revokePropFold lam hist).sol I
    · have hd : (revokePropAlg lam).decide hist I p = true := hdec.mpr (Or.inl hm)
      simp [hd, hm]
    · by_cases hp : revokePropPred (revokePropFold lam hist).sol
          (revokePropFold lam hist).prdTrue I p
      · have hd : (revokePropAlg lam).decide hist I p = true := hdec.mpr (Or.inr hp)
        simp [hd, hm, hp]
      · have hd : ¬ ((revokePropAlg lam).decide hist I p = true) := fun h ↦ by
          rcases hdec.mp h with h1 | h2
          · exact hm h1
          · exact hp h2
        simp [hd, hm, hp]

/-- Algorithm `Revoke-Proportional` with `λ ≥ 1` is `1`-increasing (`main.tex:479`). -/
public theorem revokePropAlg_one_increasing {lam : ℝ} (hlam : 1 ≤ lam) :
    (revokePropAlg lam).IsAlphaIncreasing 1 := by
  classical
  rw [OnlineAlg.isAlphaIncreasing_iff]
  intro hist I p hd J hJ hc
  rw [revokePropAlg_run_eq_sol] at hJ
  have hdec : revokePropMain lam (revokePropFold lam hist).sol I ∨
      revokePropPred (revokePropFold lam hist).sol (revokePropFold lam hist).prdTrue I p := by
    change decide _ = true at hd
    exact decide_eq_true_iff.mp hd
  have hJle : J.length ≤ conflictWeight (revokePropFold lam hist).sol I := by
    rw [conflictWeight_eq_sum]
    exact Finset.single_le_sum (fun K _ ↦ K.length_nonneg) (Finset.mem_filter.mpr ⟨hJ, hc⟩)
  have hwc_nn : 0 ≤ conflictWeight (revokePropFold lam hist).sol I := conflictWeight_nonneg _ _
  rcases hdec with hm | hp
  · dsimp only [revokePropMain] at hm
    have : conflictWeight (revokePropFold lam hist).sol I ≤
        lam * conflictWeight (revokePropFold lam hist).sol I := by nlinarith
    linarith
  · linarith [hp.2.1]

/-! ### Shared Geometric Direct-Charge Bounds -/

/-- General geometric direct-charge bound (used for both `B = 1` in Theorem 4.10 and `B = λ` in
Theorem 4.11): if `opt` is independent and `c : RealInterval → ℝ` assigns nonnegative direct
charges from `opt` to `J` such that every nonzero charge comes from an interval `I_o ∈ opt`
conflicting with `J` with `c I_o ≤ min (I_o.length) (B * J.length)` (or `I_o = J` with
`c J ≤ J.length`), then `∑ I_o ∈ opt, c I_o ≤ (2 * B + 1) * J.length`. -/
private theorem sum_directCharge_le {opt : Finset RealInterval} (hopt : IsIndependent opt)
    {J : RealInterval} {B : ℝ} (hB : 0 ≤ B) {c : RealInterval → ℝ}
    (hc_nn : ∀ I_o ∈ opt, 0 ≤ c I_o)
    (hc_bound : ∀ I_o ∈ opt, c I_o = 0 ∨
      (Conflicts J I_o ∧
        ((I_o = J ∧ c I_o ≤ J.length) ∨ (c I_o ≤ I_o.length ∧ c I_o ≤ B * J.length)))) :
    ∑ I_o ∈ opt, c I_o ≤ (2 * B + 1) * J.length := by
  classical
  have hJnn : 0 ≤ J.length := J.length_nonneg
  by_cases hcov : ∃ I0 ∈ opt, J.toSet ⊆ I0.toSet
  · obtain ⟨I0, hI0opt, hJsub⟩ := hcov
    have hzero : ∀ I_o ∈ opt, I_o ≠ I0 → c I_o = 0 := by
      intro I_o hIo hne
      rcases hc_bound I_o hIo with h0 | ⟨hconf, _⟩
      · exact h0
      · exfalso
        exact hopt.not_conflicts hI0opt hIo (Ne.symm hne)
          (conflicts_of_subset_left hJsub hconf)
    rw [Finset.sum_eq_single I0 hzero (fun h ↦ (h hI0opt).elim)]
    rcases hc_bound I0 hI0opt with h0 | ⟨_, ⟨_, hle⟩ | ⟨_, hle⟩⟩
    · rw [h0]; nlinarith
    · nlinarith
    · nlinarith
  · push Not at hcov
    let subSet := opt.filter fun I_o ↦ I_o.toSet ⊆ J.toSet
    let leftSet := opt.filter (LeftPartialConflict J)
    let rightSet := opt.filter (RightPartialConflict J)
    let active := opt.filter fun I_o ↦ c I_o ≠ 0
    have hact_sub : active ⊆ subSet ∪ leftSet ∪ rightSet := by
      intro I_o hIo
      have ⟨hIo_opt, hne0⟩ := Finset.mem_filter.mp hIo
      rcases hc_bound I_o hIo_opt with h0 | ⟨hconf, _⟩
      · exact (hne0 h0).elim
      · by_cases hsub : I_o.toSet ⊆ J.toSet
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hIo_opt, hsub⟩))
        · have hpc : PartialConflict J I_o :=
            partialConflict_iff.mpr ⟨hconf, hcov I_o hIo_opt, hsub⟩
          rcases partialConflict_iff_left_or_right.mp hpc with hL | hR
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hIo_opt, hL⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hIo_opt, hR⟩)
    have hsum_act : ∑ I_o ∈ opt, c I_o = ∑ I_o ∈ active, c I_o := by
      rw [← Finset.sum_filter_add_sum_filter_not opt (fun I_o ↦ c I_o ≠ 0) c]
      have hrest : ∑ I_o ∈ opt.filter (fun I_o ↦ ¬ c I_o ≠ 0), c I_o = 0 := by
        apply Finset.sum_eq_zero
        intro I_o hIo
        have h := (Finset.mem_filter.mp hIo).2
        push Not at h
        exact h
      linarith
    have hsub_le : ∑ I_o ∈ subSet, c I_o ≤ J.length := by
      calc ∑ I_o ∈ subSet, c I_o
          ≤ ∑ I_o ∈ subSet, I_o.length := by
            apply Finset.sum_le_sum
            intro I_o hIo
            have hIo_opt := (Finset.mem_filter.mp hIo).1
            rcases hc_bound I_o hIo_opt with h0 | ⟨_, ⟨rfl, hle⟩ | ⟨hle, _⟩⟩
            · rw [h0]; exact I_o.length_nonneg
            · exact hle
            · exact hle
        _ ≤ J.length := sum_length_le_of_subset
            (isIndependent_subset hopt (Finset.filter_subset _ _)) J
            (fun I_o hIo ↦ (Finset.mem_filter.mp hIo).2)
    have hbound_side : ∀ S : Finset RealInterval, S ⊆ opt → S.card ≤ 1 →
        (∀ I_o ∈ S, I_o ≠ J) → ∑ I_o ∈ S, c I_o ≤ B * J.length := by
      intro S hSopt hcard hneJ
      rcases S.eq_empty_or_nonempty with rfl | ⟨I_o, hIo⟩
      · rw [Finset.sum_empty]; positivity
      · have hsub := Finset.card_le_one.mp hcard
        have hSeq : S = {I_o} := by
          ext K; simp only [Finset.mem_singleton]
          exact ⟨fun hK ↦ hsub K hK I_o hIo, fun heq ↦ heq ▸ hIo⟩
        rw [hSeq, Finset.sum_singleton]
        rcases hc_bound I_o (hSopt hIo) with h0 | ⟨_, ⟨heq, _⟩ | ⟨_, hle⟩⟩
        · rw [h0]; positivity
        · exact (hneJ I_o hIo heq).elim
        · exact hle
    have hleft_le : ∑ I_o ∈ leftSet, c I_o ≤ B * J.length :=
      hbound_side leftSet (Finset.filter_subset _ _)
        (card_filter_leftPartialConflict_le_one hopt J)
        (fun I_o hIo heq ↦ by
          have hL := leftPartialConflict_iff.mp (Finset.mem_filter.mp hIo).2
          rw [heq] at hL; linarith)
    have hright_le : ∑ I_o ∈ rightSet, c I_o ≤ B * J.length :=
      hbound_side rightSet (Finset.filter_subset _ _)
        (card_filter_rightPartialConflict_le_one hopt J)
        (fun I_o hIo heq ↦ by
          have hR := rightPartialConflict_iff.mp (Finset.mem_filter.mp hIo).2
          rw [heq] at hR; linarith)
    have hunion_le : ∑ I_o ∈ active, c I_o ≤
        (∑ I_o ∈ subSet, c I_o) + (∑ I_o ∈ leftSet, c I_o) + ∑ I_o ∈ rightSet, c I_o := by
      have h1 : ∑ I_o ∈ active, c I_o ≤ ∑ I_o ∈ subSet ∪ leftSet ∪ rightSet, c I_o :=
        Finset.sum_le_sum_of_subset_of_nonneg hact_sub fun I_o hIo _ ↦ by
          have hIo_opt : I_o ∈ opt := by
            simp only [Finset.mem_union, subSet, leftSet, rightSet, Finset.mem_filter] at hIo
            rcases hIo with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
          exact hc_nn I_o hIo_opt
      have h2 : ∑ I_o ∈ (subSet ∪ leftSet) ∪ rightSet, c I_o ≤
          (∑ I_o ∈ subSet ∪ leftSet, c I_o) + ∑ I_o ∈ rightSet, c I_o := by
        have hu := Finset.sum_union_inter (s₁ := subSet ∪ leftSet) (s₂ := rightSet) (f := c)
        have hi : 0 ≤ ∑ I_o ∈ (subSet ∪ leftSet) ∩ rightSet, c I_o :=
          Finset.sum_nonneg fun I_o hIo ↦
            hc_nn I_o (Finset.mem_filter.mp (Finset.mem_inter.mp hIo).2).1
        linarith
      have h3 : ∑ I_o ∈ subSet ∪ leftSet, c I_o ≤
          (∑ I_o ∈ subSet, c I_o) + ∑ I_o ∈ leftSet, c I_o := by
        have hu := Finset.sum_union_inter (s₁ := subSet) (s₂ := leftSet) (f := c)
        have hi : 0 ≤ ∑ I_o ∈ subSet ∩ leftSet, c I_o :=
          Finset.sum_nonneg fun I_o hIo ↦
            hc_nn I_o (Finset.mem_filter.mp (Finset.mem_inter.mp hIo).1).1
        linarith
      linarith
    linarith

/-- One-sided sharpened direct-charge bound for Theorem 4.10 Case 1 (`main.tex:514`):
if `J` conflicts with an arriving interval `I` without containing `I.toSet`, and every active
charging interval `I_o ∈ opt` is disjoint from `I` with `c I_o ≤ min (I_o.length) (J.length)`,
then `∑ I_o ∈ opt, c I_o ≤ 2 * J.length`. -/
private theorem sum_directCharge_le_two_of_disjoint {opt : Finset RealInterval}
    (hopt : IsIndependent opt) {I J : RealInterval} (hconfIJ : Conflicts I J)
    (hnot_sub : ¬ I.toSet ⊆ J.toSet) {c : RealInterval → ℝ}
    (hc_nn : ∀ I_o ∈ opt, 0 ≤ c I_o)
    (hc_disj : ∀ I_o ∈ opt, c I_o ≠ 0 → ¬ Conflicts I I_o)
    (hc_bound : ∀ I_o ∈ opt, c I_o = 0 ∨
      (Conflicts J I_o ∧ c I_o ≤ I_o.length ∧ c I_o ≤ J.length)) :
    ∑ I_o ∈ opt, c I_o ≤ 2 * J.length := by
  classical
  have hJnn : 0 ≤ J.length := J.length_nonneg
  by_cases hJsubI : J.toSet ⊆ I.toSet
  · have hzero : ∀ I_o ∈ opt, c I_o = 0 := by
      intro I_o hIo
      by_contra hne0
      rcases hc_bound I_o hIo with h0 | ⟨hconf, _⟩
      · exact hne0 h0
      · exact hc_disj I_o hIo hne0 (conflicts_of_subset_left hJsubI hconf)
    rw [Finset.sum_eq_zero hzero]
    linarith
  · have hpcIJ : PartialConflict I J := partialConflict_iff.mpr ⟨hconfIJ, hnot_sub, hJsubI⟩
    let subSet := opt.filter fun I_o ↦ I_o.toSet ⊆ J.toSet
    let active := opt.filter fun I_o ↦ c I_o ≠ 0
    have hsum_act : ∑ I_o ∈ opt, c I_o = ∑ I_o ∈ active, c I_o := by
      rw [← Finset.sum_filter_add_sum_filter_not opt (fun I_o ↦ c I_o ≠ 0) c]
      have hrest : ∑ I_o ∈ opt.filter (fun I_o ↦ ¬ c I_o ≠ 0), c I_o = 0 := by
        apply Finset.sum_eq_zero
        intro I_o hIo; have h := (Finset.mem_filter.mp hIo).2; push Not at h; exact h
      linarith
    have hsub_le : ∑ I_o ∈ subSet, c I_o ≤ J.length := by
      calc ∑ I_o ∈ subSet, c I_o
          ≤ ∑ I_o ∈ subSet, I_o.length := by
            apply Finset.sum_le_sum
            intro I_o hIo
            rcases hc_bound I_o (Finset.mem_filter.mp hIo).1 with h0 | ⟨_, hle, _⟩
            · rw [h0]; exact I_o.length_nonneg
            · exact hle
        _ ≤ J.length := sum_length_le_of_subset
            (isIndependent_subset hopt (Finset.filter_subset _ _)) J
            (fun I_o hIo ↦ (Finset.mem_filter.mp hIo).2)
    -- No active interval can contain J.toSet (since I ∩ J ≠ ∅ would then meet I_o)
    have hno_cov : ∀ I_o ∈ active, ¬ J.toSet ⊆ I_o.toSet := by
      intro I_o hIo hsub
      have ⟨hIo_opt, hne0⟩ := Finset.mem_filter.mp hIo
      exact hc_disj I_o hIo_opt hne0 (conflicts_of_subset_right hsub hconfIJ)
    rcases partialConflict_iff_left_or_right.mp hpcIJ with hLIJ | hRIJ
    · -- J partially conflicts with I on the left: J.start < I.start < J.finish < I.finish
      have ⟨hJs, hIs, hJf⟩ := leftPartialConflict_iff.mp hLIJ
      let leftSet := opt.filter (LeftPartialConflict J)
      have hact_sub : active ⊆ subSet ∪ leftSet := by
        intro I_o hIo
        have ⟨hIo_opt, hne0⟩ := Finset.mem_filter.mp hIo
        rcases hc_bound I_o hIo_opt with h0 | ⟨hconf, _⟩
        · exact (hne0 h0).elim
        · by_cases hsub : I_o.toSet ⊆ J.toSet
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hIo_opt, hsub⟩)
          · have hpc : PartialConflict J I_o :=
              partialConflict_iff.mpr ⟨hconf, hno_cov I_o hIo, hsub⟩
            rcases partialConflict_iff_left_or_right.mp hpc with hL | hR
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hIo_opt, hL⟩)
            · exfalso
              have ⟨h1, h2, h3⟩ := rightPartialConflict_iff.mp hR
              -- x = max I.start I_o.start lies in I.toSet ∩ I_o.toSet
              let x := max I.start I_o.start
              have hxI : x ∈ I.toSet :=
                RealInterval.mem_toSet_iff.mpr ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩
              have hxIo : x ∈ I_o.toSet :=
                RealInterval.mem_toSet_iff.mpr
                  ⟨le_max_right _ _, max_lt (by linarith) (by linarith)⟩
              exact hc_disj I_o hIo_opt hne0 (conflicts_of_mem_toSet hxI hxIo)
      have hleft_le : ∑ I_o ∈ leftSet, c I_o ≤ J.length := by
        have hcard := card_filter_leftPartialConflict_le_one hopt J
        rcases leftSet.eq_empty_or_nonempty with hem | ⟨I_o, hIo⟩
        · rw [hem, Finset.sum_empty]; exact hJnn
        · have hsub := Finset.card_le_one.mp hcard
          have hSeq : leftSet = {I_o} := by
            ext K; simp only [Finset.mem_singleton]
            exact ⟨fun hK ↦ hsub K hK I_o hIo, fun heq ↦ heq ▸ hIo⟩
          rw [hSeq, Finset.sum_singleton]
          rcases hc_bound I_o (Finset.mem_filter.mp hIo).1 with h0 | ⟨_, _, hle⟩
          · rw [h0]; exact hJnn
          · exact hle
      have h1 : ∑ I_o ∈ active, c I_o ≤ ∑ I_o ∈ subSet ∪ leftSet, c I_o :=
        Finset.sum_le_sum_of_subset_of_nonneg hact_sub fun I_o hIo _ ↦ by
          rcases Finset.mem_union.mp hIo with h | h <;> exact hc_nn I_o (Finset.mem_filter.mp h).1
      have h2 := Finset.sum_union_inter (s₁ := subSet) (s₂ := leftSet) (f := c)
      have hi : 0 ≤ ∑ I_o ∈ subSet ∩ leftSet, c I_o :=
        Finset.sum_nonneg fun I_o hIo ↦
          hc_nn I_o (Finset.mem_filter.mp (Finset.mem_inter.mp hIo).1).1
      linarith
    · -- J partially conflicts with I on the right: I.start < J.start < I.finish < J.finish
      have ⟨hIs, hJs, hIf⟩ := rightPartialConflict_iff.mp hRIJ
      let rightSet := opt.filter (RightPartialConflict J)
      have hact_sub : active ⊆ subSet ∪ rightSet := by
        intro I_o hIo
        have ⟨hIo_opt, hne0⟩ := Finset.mem_filter.mp hIo
        rcases hc_bound I_o hIo_opt with h0 | ⟨hconf, _⟩
        · exact (hne0 h0).elim
        · by_cases hsub : I_o.toSet ⊆ J.toSet
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hIo_opt, hsub⟩)
          · have hpc : PartialConflict J I_o :=
              partialConflict_iff.mpr ⟨hconf, hno_cov I_o hIo, hsub⟩
            rcases partialConflict_iff_left_or_right.mp hpc with hL | hR
            · exfalso
              have ⟨h1, h2, _⟩ := leftPartialConflict_iff.mp hL
              -- J.start lies in I.toSet ∩ I_o.toSet
              have hxI : J.start ∈ I.toSet := RealInterval.mem_toSet_iff.mpr ⟨le_of_lt hIs, hJs⟩
              have hxIo : J.start ∈ I_o.toSet := RealInterval.mem_toSet_iff.mpr ⟨le_of_lt h1, h2⟩
              exact hc_disj I_o hIo_opt hne0 (conflicts_of_mem_toSet hxI hxIo)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hIo_opt, hR⟩)
      have hright_le : ∑ I_o ∈ rightSet, c I_o ≤ J.length := by
        have hcard := card_filter_rightPartialConflict_le_one hopt J
        rcases rightSet.eq_empty_or_nonempty with hem | ⟨I_o, hIo⟩
        · rw [hem, Finset.sum_empty]; exact hJnn
        · have hsub := Finset.card_le_one.mp hcard
          have hSeq : rightSet = {I_o} := by
            ext K; simp only [Finset.mem_singleton]
            exact ⟨fun hK ↦ hsub K hK I_o hIo, fun heq ↦ heq ▸ hIo⟩
          rw [hSeq, Finset.sum_singleton]
          rcases hc_bound I_o (Finset.mem_filter.mp hIo).1 with h0 | ⟨_, _, hle⟩
          · rw [h0]; exact hJnn
          · exact hle
      have h1 : ∑ I_o ∈ active, c I_o ≤ ∑ I_o ∈ subSet ∪ rightSet, c I_o :=
        Finset.sum_le_sum_of_subset_of_nonneg hact_sub fun I_o hIo _ ↦ by
          rcases Finset.mem_union.mp hIo with h | h <;> exact hc_nn I_o (Finset.mem_filter.mp h).1
      have h2 := Finset.sum_union_inter (s₁ := subSet) (s₂ := rightSet) (f := c)
      have hi : 0 ≤ ∑ I_o ∈ subSet ∩ rightSet, c I_o :=
        Finset.sum_nonneg fun I_o hIo ↦
          hc_nn I_o (Finset.mem_filter.mp (Finset.mem_inter.mp hIo).1).1
      linarith

/-! ### Theorem 4.10: Consistency of `Revoke-Proportional` -/

/-- Inductive charging invariant for Theorem 4.10 (`theo:prop-consistent`, `main.tex:499-537`). -/
private theorem revokeProp_consistent_invariant [DecidableEq RealInterval]
    {lam : ℝ} (hlam : 1 < lam)
    (opt : Finset RealInterval) (hopt : IsIndependent opt)
    (seq : List RealInterval) (hnodup : seq.Nodup) (prd : RealInterval → Bool)
    (hacc : ∀ K ∈ seq, prd K = true ↔ K ∈ opt) :
    let st := revokePropFold lam (stream seq prd)
    let μ := 3 * lam / (lam - 1)
    ∃ (tc : RealInterval → ℝ) (dc : RealInterval → RealInterval → ℝ),
      st.sol ⊆ intervalFinset seq ∧
      (∀ J ∈ st.sol, J ∈ st.prdTrue ↔ prd J = true) ∧
      (∀ J ∈ st.sol, 0 ≤ tc J) ∧
      (∀ J ∈ st.sol, ∀ I_o ∈ opt, 0 ≤ dc J I_o) ∧
      (∀ J ∈ st.sol, ∀ I_o ∈ opt, dc J I_o ≠ 0 →
        I_o ∈ intervalFinset seq ∧ Conflicts J I_o ∧
        (if J ∈ opt then I_o = J ∧ dc J I_o = J.length
         else dc J I_o ≤ I_o.length ∧ dc J I_o ≤ J.length)) ∧
      (∀ J ∈ st.sol, J ∉ opt → tc J ≤ (μ / lam) * J.length) ∧
      (∀ J ∈ st.sol, tc J + ∑ I_o ∈ opt, dc J I_o ≤ μ * J.length) ∧
      (∑ J ∈ st.sol, (tc J + ∑ I_o ∈ opt, dc J I_o) =
        ∑ I_o ∈ opt.filter (fun K ↦ K ∈ intervalFinset seq), I_o.length) := by
  classical
  set μ : ℝ := 3 * lam / (lam - 1)
  have hlam_pos : 0 < lam := by linarith
  have hlam1_pos : 0 < lam - 1 := by linarith
  have hμ_eq : μ / lam + 3 = μ := by
    dsimp [μ]; field_simp; ring
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  induction seq using List.reverseRecOn with
  | nil =>
    simp only [stream_nil, intervalFinset_nil, revokePropFold, List.foldl_nil]
    refine ⟨fun _ ↦ 0, fun _ _ ↦ 0, Finset.empty_subset _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | append_singleton pre I ih =>
    have hpre_nodup : pre.Nodup := (List.nodup_append.mp hnodup).1
    have hInot_pre : I ∉ pre := by
      intro hmem
      exact (List.nodup_append.mp hnodup).2.2 I hmem I (List.mem_singleton_self I) rfl
    have hInot_inst : I ∉ intervalFinset pre := by simpa using hInot_pre
    have hacc_pre : ∀ K ∈ pre, prd K = true ↔ K ∈ opt := fun K hK ↦
      hacc K (List.mem_append_left _ hK)
    have hacc_I : prd I = true ↔ I ∈ opt :=
      hacc I (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨tc, dc, hS_sub, hP_iff, htc_nn, hdc_nn, hdc_prop, htc_nonopt, hphi_le, hcons⟩ :=
      ih hpre_nodup hacc_pre
    set st := revokePropFold lam (stream pre prd)
    set st' := revokePropFold lam (stream (pre ++ [I]) prd)
    have hstep : st' = revokePropStep lam st (I, prd I) := by
      simp [st', st, revokePropFold]
    have hInot_S : I ∉ st.sol := fun h ↦ hInot_inst (hS_sub h)
    have hinst_mem : ∀ K, K ∈ intervalFinset (pre ++ [I]) ↔ K ∈ intervalFinset pre ∨ K = I := by
      intro K; simp
    let conf := st.sol.filter fun J ↦ Conflicts I J
    let keep := st.sol.filter fun J ↦ ¬ Conflicts I J
    have hsol_split : ∑ J ∈ st.sol, (tc J + ∑ I_o ∈ opt, dc J I_o) =
        (∑ J ∈ conf, (tc J + ∑ I_o ∈ opt, dc J I_o)) +
        ∑ J ∈ keep, (tc J + ∑ I_o ∈ opt, dc J I_o) :=
      (Finset.sum_filter_add_sum_filter_not st.sol (fun J ↦ Conflicts I J) _).symm
    have hopt_seen_split :
        ∑ I_o ∈ opt.filter (fun K ↦ K ∈ intervalFinset (pre ++ [I])), I_o.length =
        (∑ I_o ∈ opt.filter (fun K ↦ K ∈ intervalFinset pre), I_o.length) +
          if I ∈ opt then I.length else 0 := by
      by_cases hIopt : I ∈ opt
      · have heq : opt.filter (fun K ↦ K ∈ intervalFinset (pre ++ [I])) =
            insert I (opt.filter fun K ↦ K ∈ intervalFinset pre) := by
          ext K; simp only [Finset.mem_filter, Finset.mem_insert, hinst_mem]
          constructor
          · rintro ⟨hKopt, hKpre | rfl⟩
            · exact Or.inr ⟨hKopt, hKpre⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hKopt, hKpre⟩)
            · exact ⟨hIopt, Or.inr rfl⟩
            · exact ⟨hKopt, Or.inl hKpre⟩
        have hnotm : I ∉ opt.filter (fun K ↦ K ∈ intervalFinset pre) := fun h ↦
          hInot_inst (Finset.mem_filter.mp h).2
        rw [heq, Finset.sum_insert hnotm, add_comm]
        simp only [hIopt, ↓reduceIte]
      · have heq : opt.filter (fun K ↦ K ∈ intervalFinset (pre ++ [I])) =
            opt.filter (fun K ↦ K ∈ intervalFinset pre) := by
          ext K; simp only [Finset.mem_filter, hinst_mem]
          constructor
          · rintro ⟨hKopt, hKpre | rfl⟩
            · exact ⟨hKopt, hKpre⟩
            · exact (hIopt hKopt).elim
          · rintro ⟨hKopt, hKpre⟩
            exact ⟨hKopt, Or.inl hKpre⟩
        rw [heq]
        simp only [hIopt, ↓reduceIte, add_zero]
    -- Helper for accepted step (`st'.sol = insert I keep`)
    have haccept_step :
        (st'.sol = insert I keep) →
        (∀ J ∈ st'.sol, J ∈ st'.prdTrue ↔ prd J = true) →
        (∑ J ∈ conf, (tc J + ∑ I_o ∈ opt, dc J I_o) ≤
          if I ∈ opt then (μ / lam + 2) * I.length else (μ / lam) * I.length) →
        ∃ (tc' : RealInterval → ℝ) (dc' : RealInterval → RealInterval → ℝ),
          st'.sol ⊆ intervalFinset (pre ++ [I]) ∧
          (∀ J ∈ st'.sol, J ∈ st'.prdTrue ↔ prd J = true) ∧
          (∀ J ∈ st'.sol, 0 ≤ tc' J) ∧
          (∀ J ∈ st'.sol, ∀ I_o ∈ opt, 0 ≤ dc' J I_o) ∧
          (∀ J ∈ st'.sol, ∀ I_o ∈ opt, dc' J I_o ≠ 0 →
            I_o ∈ intervalFinset (pre ++ [I]) ∧ Conflicts J I_o ∧
            (if J ∈ opt then I_o = J ∧ dc' J I_o = J.length
             else dc' J I_o ≤ I_o.length ∧ dc' J I_o ≤ J.length)) ∧
          (∀ J ∈ st'.sol, J ∉ opt → tc' J ≤ (μ / lam) * J.length) ∧
          (∀ J ∈ st'.sol, tc' J + ∑ I_o ∈ opt, dc' J I_o ≤ μ * J.length) ∧
          (∑ J ∈ st'.sol, (tc' J + ∑ I_o ∈ opt, dc' J I_o) =
            ∑ I_o ∈ opt.filter (fun K ↦ K ∈ intervalFinset (pre ++ [I])), I_o.length) := by
      intro hsol' hP' htcI_bound
      let tcI := ∑ J ∈ conf, (tc J + ∑ I_o ∈ opt, dc J I_o)
      let tc' := Function.update tc I tcI
      let dc' := Function.update dc I (fun I_o ↦ if I ∈ opt ∧ I_o = I then I.length else 0)
      have hdcI_sum : ∑ I_o ∈ opt, dc' I I_o = if I ∈ opt then I.length else 0 := by
        simp only [dc', Function.update_self]
        by_cases hIopt : I ∈ opt
        · simp only [hIopt, true_and, Finset.sum_ite_eq', ↓reduceIte]
        · simp [hIopt]
      have hInot_keep : I ∉ keep := fun h ↦ hInot_S (Finset.mem_filter.mp h).1
      refine ⟨tc', dc', ?_, hP', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro J hJ; rw [hsol', Finset.mem_insert] at hJ; rw [hinst_mem]
        rcases hJ with rfl | hJk
        · exact Or.inr rfl
        · exact Or.inl (hS_sub (Finset.mem_filter.mp hJk).1)
      · intro J hJ
        by_cases hJI : J = I
        · subst hJI; simp only [tc', Function.update_self]
          exact Finset.sum_nonneg fun K hK ↦
            add_nonneg (htc_nn K (Finset.mem_filter.mp hK).1)
              (Finset.sum_nonneg fun I_o hIo ↦ hdc_nn K (Finset.mem_filter.mp hK).1 I_o hIo)
        · simp only [tc', Function.update_of_ne hJI]
          rw [hsol', Finset.mem_insert] at hJ
          exact htc_nn J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1
      · intro J hJ I_o hIo
        by_cases hJI : J = I
        · subst hJI; simp only [dc', Function.update_self]
          split_ifs
          · exact J.length_nonneg
          · exact le_rfl
        · simp only [dc', Function.update_of_ne hJI]
          rw [hsol', Finset.mem_insert] at hJ
          exact hdc_nn J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1 I_o hIo
      · intro J hJ I_o hIo hne0
        by_cases hJI : J = I
        · subst hJI; simp only [dc', Function.update_self] at hne0 ⊢
          have ⟨hJopt, hIoJ⟩ : J ∈ opt ∧ I_o = J := by
            by_contra hnot
            simp only [hnot, ↓reduceIte] at hne0
            exact hne0 rfl
          rw [hIoJ]
          refine ⟨by rw [hinst_mem]; exact Or.inr rfl, conflicts_refl J, ?_⟩
          simp [hJopt]
        · simp only [dc', Function.update_of_ne hJI] at hne0 ⊢
          rw [hsol', Finset.mem_insert] at hJ
          have ⟨h1, h2, h3⟩ :=
            hdc_prop J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1 I_o hIo hne0
          exact ⟨by rw [hinst_mem]; exact Or.inl h1, h2, h3⟩
      · intro J hJ hJnot
        by_cases hJI : J = I
        · subst hJI; simp only [tc', Function.update_self]
          simpa [hJnot] using htcI_bound
        · simp only [tc', Function.update_of_ne hJI]
          rw [hsol', Finset.mem_insert] at hJ
          exact htc_nonopt J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1 hJnot
      · intro J hJ
        by_cases hJI : J = I
        · subst hJI
          rw [hdcI_sum]; simp only [tc', Function.update_self]
          by_cases hJopt : J ∈ opt
          · simp only [hJopt, ↓reduceIte] at htcI_bound ⊢
            have h1 : (μ / lam + 2) * J.length + J.length = (μ / lam + 3) * J.length := by ring
            rw [hμ_eq] at h1; linarith
          · simp only [hJopt, ↓reduceIte] at htcI_bound ⊢
            have h1 : (μ / lam) * J.length ≤ μ * J.length := by
              have := J.length_nonneg; nlinarith [hμ_eq]
            linarith
        · rw [hsol', Finset.mem_insert] at hJ
          simp only [tc', dc', Function.update_of_ne hJI]
          exact hphi_le J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1
      · rw [hsol', Finset.sum_insert hInot_keep, hdcI_sum]
        simp only [tc', Function.update_self]
        have hkeep_eq : ∑ J ∈ keep, (tc' J + ∑ I_o ∈ opt, dc' J I_o) =
            ∑ J ∈ keep, (tc J + ∑ I_o ∈ opt, dc J I_o) := by
          apply Finset.sum_congr rfl
          intro J hJ
          have hne : J ≠ I := fun heq ↦ hInot_keep (heq ▸ hJ)
          simp [tc', dc', Function.update_of_ne hne]
        rw [hkeep_eq, hopt_seen_split, ← hcons, hsol_split]
        dsimp only [tcI]
        ring
    by_cases hm : revokePropMain lam st.sol I
    · -- Main rule fires
      have hsol' : st'.sol = insert I keep := by
        rw [hstep]; dsimp only [revokePropStep]; simp only [hm, ↓reduceDIte]; ext K; simp [keep]
      have hP' : ∀ J ∈ st'.sol, J ∈ st'.prdTrue ↔ prd J = true := by
        intro J hJ
        rw [hstep]; dsimp only [revokePropStep]; simp only [hm, ↓reduceDIte]
        by_cases hJI : J = I
        · subst hJI
          split_ifs with hp
          · simp [hp]
          · simp [hp, conflicts_refl]
        · rw [hsol', Finset.mem_insert] at hJ
          have ⟨hJS, hnc⟩ := Finset.mem_filter.mp (hJ.resolve_left hJI)
          split_ifs
          · simp [hJI, hnc, hP_iff J hJS]
          · simp [hnc, hP_iff J hJS]
      apply haccept_step hsol' hP'
      have hsum_le : ∑ J ∈ conf, (tc J + ∑ I_o ∈ opt, dc J I_o) ≤ (μ / lam) * I.length := by
        calc ∑ J ∈ conf, (tc J + ∑ I_o ∈ opt, dc J I_o)
            ≤ ∑ J ∈ conf, μ * J.length :=
              Finset.sum_le_sum fun J hJ ↦ hphi_le J (Finset.mem_filter.mp hJ).1
          _ = μ * conflictWeight st.sol I := by
              rw [← Finset.mul_sum, conflictWeight_eq_sum]
          _ ≤ (μ / lam) * I.length := by
              have hwc : lam * conflictWeight st.sol I ≤ I.length := hm
              have h1 : μ * (lam * conflictWeight st.sol I) ≤ μ * I.length :=
                mul_le_mul_of_nonneg_left hwc (le_of_lt hμ_pos)
              have h2 : μ * conflictWeight st.sol I =
                  (μ * (lam * conflictWeight st.sol I)) / lam := by field_simp
              have h3 : (μ / lam) * I.length = (μ * I.length) / lam := by ring
              rw [h2, h3]
              exact div_le_div_of_nonneg_right h1 (le_of_lt hlam_pos)
      split_ifs
      · have := I.length_nonneg; linarith
      · exact hsum_le
    · by_cases hp : revokePropPred st.sol st.prdTrue I (prd I)
      · -- Predictions rule fires
        have hIopt : I ∈ opt := hacc_I.mp hp.1
        have hsol' : st'.sol = insert I keep := by
          rw [hstep]; dsimp only [revokePropStep]; simp only [hm, hp, ↓reduceDIte]
          ext K; simp [keep]
        have hP' : ∀ J ∈ st'.sol, J ∈ st'.prdTrue ↔ prd J = true := by
          intro J hJ
          rw [hstep]; dsimp only [revokePropStep]; simp only [hm, hp, ↓reduceDIte]
          by_cases hJI : J = I
          · subst hJI; simp [hp.1]
          · rw [hsol', Finset.mem_insert] at hJ
            have ⟨hJS, hnc⟩ := Finset.mem_filter.mp (hJ.resolve_left hJI)
            simp [hJI, hnc, hP_iff J hJS]
        apply haccept_step hsol' hP'
        simp only [hIopt, ↓reduceIte]
        have hwc_le : conflictWeight st.sol I ≤ I.length := hp.2.1
        calc ∑ J ∈ conf, (tc J + ∑ I_o ∈ opt, dc J I_o)
            ≤ ∑ J ∈ conf, ((μ / lam + 2) * J.length) := by
              apply Finset.sum_le_sum
              intro J hJ
              have ⟨hJS, hconfIJ⟩ := Finset.mem_filter.mp hJ
              have hJneI : J ≠ I := fun heq ↦ hInot_S (heq ▸ hJS)
              have hJnot_opt : J ∉ opt := fun hJopt ↦
                hopt.not_conflicts hIopt hJopt hJneI.symm hconfIJ
              have htcJ := htc_nonopt J hJS hJnot_opt
              have hnot_sub : ¬ I.toSet ⊆ J.toSet := by
                intro hsub
                have hlt : I.length < J.length :=
                  RealInterval.length_lt_of_toSet_ssubset
                    ⟨hsub, fun hback ↦ hJneI (RealInterval.toSet_inj
                      (Set.Subset.antisymm hback hsub))⟩
                have hJle : J.length ≤ conflictWeight st.sol I := by
                  rw [conflictWeight_eq_sum]
                  exact Finset.single_le_sum (fun K _ ↦ K.length_nonneg) hJ
                linarith
              have hdcJ : ∑ I_o ∈ opt, dc J I_o ≤ 2 * J.length := by
                apply sum_directCharge_le_two_of_disjoint hopt hconfIJ hnot_sub (hdc_nn J hJS)
                · intro I_o hIo hne0
                  have hIopre := (hdc_prop J hJS I_o hIo hne0).1
                  have hne : I ≠ I_o := fun heq ↦ hInot_inst (heq ▸ hIopre)
                  exact hopt.not_conflicts hIopt hIo hne
                · intro I_o hIo
                  by_cases h0 : dc J I_o = 0
                  · exact Or.inl h0
                  · have ⟨_, hcJI, hcase⟩ := hdc_prop J hJS I_o hIo h0
                    simp only [hJnot_opt, ↓reduceIte] at hcase
                    exact Or.inr ⟨hcJI, hcase⟩
              linarith
          _ = (μ / lam + 2) * conflictWeight st.sol I := by
              rw [← Finset.mul_sum, conflictWeight_eq_sum]
          _ ≤ (μ / lam + 2) * I.length := by
              have hpos : 0 ≤ μ / lam + 2 := by positivity
              exact mul_le_mul_of_nonneg_left hwc_le hpos
      · -- Reject
        have hst' : st' = st := by
          rw [hstep]; dsimp only [revokePropStep]; simp only [hm, hp, ↓reduceDIte]
        have hS'_sub : st'.sol ⊆ intervalFinset (pre ++ [I]) := by
          rw [hst']; intro J hJ; rw [hinst_mem]; exact Or.inl (hS_sub hJ)
        have hP' : ∀ J ∈ st'.sol, J ∈ st'.prdTrue ↔ prd J = true := by
          rw [hst']; exact hP_iff
        by_cases hIopt : I ∈ opt
        · -- Rejected optimal interval `I`: since predictions are accurate, `I.length < wc`
          have hprdI : prd I = true := hacc_I.mpr hIopt
          have hnoP : ∀ J ∈ st.sol, Conflicts I J → J ∉ st.prdTrue := by
            intro J hJS hc hJP
            have hprdJ : prd J = true := (hP_iff J hJS).mp hJP
            have hJopt : J ∈ opt := (hacc_pre J (mem_intervalFinset.mp (hS_sub hJS))).mp hprdJ
            have hne : I ≠ J := fun heq ↦ hInot_S (heq ▸ hJS)
            exact hopt.not_conflicts hIopt hJopt hne hc
          have hI_lt_wc : I.length < conflictWeight st.sol I := by
            by_contra hge
            push Not at hge
            exact hp ⟨hprdI, hge, hnoP⟩
          have hwc_pos : 0 < conflictWeight st.sol I := lt_trans I.length_pos hI_lt_wc
          set wc := conflictWeight st.sol I
          let dc' : RealInterval → RealInterval → ℝ := fun J I_o ↦
            if J ∈ conf ∧ I_o = I then I.length * (J.length / wc) else dc J I_o
          have hsum_add : ∑ J ∈ conf, I.length * (J.length / wc) = I.length := by
            have h : ∑ J ∈ conf, I.length * (J.length / wc) =
                (I.length / wc) * ∑ J ∈ conf, J.length := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro J _; ring
            rw [h, ← conflictWeight_eq_sum]
            change (I.length / wc) * wc = I.length
            field_simp [ne_of_gt hwc_pos]
          have hdc'_prop : ∀ J ∈ st'.sol, ∀ I_o ∈ opt, dc' J I_o ≠ 0 →
              I_o ∈ intervalFinset (pre ++ [I]) ∧ Conflicts J I_o ∧
              (if J ∈ opt then I_o = J ∧ dc' J I_o = J.length
               else dc' J I_o ≤ I_o.length ∧ dc' J I_o ≤ J.length) := by
            rw [hst']
            intro J hJS I_o hIo hne0
            by_cases hadd : J ∈ conf ∧ I_o = I
            · obtain ⟨hJconf, hIoI⟩ := hadd
              rw [hIoI]
              have hconfIJ := (Finset.mem_filter.mp hJconf).2
              have hJneI : J ≠ I := fun heq ↦ hInot_S (heq ▸ hJS)
              have hJnot_opt : J ∉ opt := fun hJopt ↦
                hopt.not_conflicts hIopt hJopt hJneI.symm hconfIJ
              refine ⟨by rw [hinst_mem]; exact Or.inr rfl, conflicts_symm hconfIJ, ?_⟩
              have hdc'_val : dc' J I = I.length * (J.length / wc) := by simp [dc', hJconf]
              rw [hdc'_val]
              simp only [hJnot_opt, ↓reduceIte]
              have hJle : J.length ≤ wc := by
                dsimp only [wc]
                rw [conflictWeight_eq_sum]
                exact Finset.single_le_sum (fun K _ ↦ K.length_nonneg) hJconf
              constructor
              · have hdiv : J.length / wc ≤ 1 := (div_le_one hwc_pos).mpr hJle
                nlinarith [I.length_pos]
              · have hdiv : I.length / wc ≤ 1 := (div_le_one hwc_pos).mpr (le_of_lt hI_lt_wc)
                have heq : I.length * (J.length / wc) = (I.length / wc) * J.length := by ring
                rw [heq]; nlinarith [J.length_pos]
            · simp only [dc', hadd, ↓reduceIte] at hne0 ⊢
              have ⟨h1, h2, h3⟩ := hdc_prop J hJS I_o hIo hne0
              exact ⟨by rw [hinst_mem]; exact Or.inl h1, h2, h3⟩
          have hdc'_nn : ∀ J ∈ st'.sol, ∀ I_o ∈ opt, 0 ≤ dc' J I_o := by
            rw [hst']
            intro J hJS I_o hIo
            dsimp only [dc']
            split_ifs
            · exact mul_nonneg I.length_nonneg (div_nonneg J.length_nonneg (le_of_lt hwc_pos))
            · exact hdc_nn J hJS I_o hIo
          have hdc'_sum_J : ∀ J ∈ st.sol, ∑ I_o ∈ opt, dc' J I_o =
              (∑ I_o ∈ opt, dc J I_o) + if J ∈ conf then I.length * (J.length / wc) else 0 := by
            intro J hJS
            have hdc_I_zero : dc J I = 0 := by
              by_contra hne0
              exact hInot_inst (hdc_prop J hJS I hIopt hne0).1
            rw [← Finset.add_sum_erase _ _ hIopt, ← Finset.add_sum_erase _ (dc J) hIopt,
              hdc_I_zero, zero_add]
            have her : ∑ I_o ∈ opt.erase I, dc' J I_o = ∑ I_o ∈ opt.erase I, dc J I_o := by
              apply Finset.sum_congr rfl
              intro I_o hIo
              have hne := (Finset.mem_erase.mp hIo).1
              simp [dc', hne]
            rw [her]
            dsimp only [dc']
            by_cases hJc : J ∈ conf
            · simp [hJc]; ring
            · simp [hJc, hdc_I_zero]
          refine ⟨tc, dc', hS'_sub, hP', by rw [hst']; exact htc_nn, hdc'_nn, hdc'_prop,
            by rw [hst']; exact htc_nonopt, ?_, ?_⟩
          · rw [hst']
            intro J hJS
            by_cases hJconf : J ∈ conf
            · have hJneI : J ≠ I := fun heq ↦ hInot_S (heq ▸ hJS)
              have hJnot_opt : J ∉ opt := fun hJopt ↦
                hopt.not_conflicts hIopt hJopt hJneI.symm (Finset.mem_filter.mp hJconf).2
              have htcJ := htc_nonopt J hJS hJnot_opt
              have hdcJ : ∑ I_o ∈ opt, dc' J I_o ≤ 3 * J.length := by
                have h := sum_directCharge_le hopt (J := J) (B := 1) zero_le_one
                  (hdc'_nn J (hst' ▸ hJS)) ?_
                · linarith
                · intro I_o hIo
                  by_cases h0 : dc' J I_o = 0
                  · exact Or.inl h0
                  · have ⟨_, hcJI, hcase⟩ := hdc'_prop J (hst' ▸ hJS) I_o hIo h0
                    simp only [hJnot_opt, ↓reduceIte] at hcase
                    exact Or.inr ⟨hcJI, Or.inr ⟨hcase.1, by linarith [hcase.2]⟩⟩
              have hμ_mul : (μ / lam) * J.length + 3 * J.length = μ * J.length := by
                have : (μ / lam + 3) * J.length = μ * J.length := by rw [hμ_eq]
                linarith
              linarith
            · rw [hdc'_sum_J J hJS]
              simp only [hJconf, ↓reduceIte, add_zero]
              exact hphi_le J hJS
          · rw [hst', hopt_seen_split]
            simp only [hIopt, ↓reduceIte]
            have htot : ∑ J ∈ st.sol, (tc J + ∑ I_o ∈ opt, dc' J I_o) =
                (∑ J ∈ st.sol, (tc J + ∑ I_o ∈ opt, dc J I_o)) +
                ∑ J ∈ conf, I.length * (J.length / wc) := by
              have h1 : ∑ J ∈ st.sol, (tc J + ∑ I_o ∈ opt, dc' J I_o) =
                  ∑ J ∈ st.sol, ((tc J + ∑ I_o ∈ opt, dc J I_o) +
                    if J ∈ conf then I.length * (J.length / wc) else 0) := by
                apply Finset.sum_congr rfl
                intro J hJS; rw [hdc'_sum_J J hJS]; ring
              rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem,
                Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
            rw [htot, hsum_add, hcons]
        · -- Rejected non-optimal interval `I`: nothing changes
          refine ⟨tc, dc, hS'_sub, hP', by rw [hst']; exact htc_nn, by rw [hst']; exact hdc_nn,
            ?_, by rw [hst']; exact htc_nonopt, by rw [hst']; exact hphi_le, ?_⟩
          · rw [hst']
            intro J hJS I_o hIo hne0
            have ⟨h1, h2, h3⟩ := hdc_prop J hJS I_o hIo hne0
            exact ⟨by rw [hinst_mem]; exact Or.inl h1, h2, h3⟩
          · rw [hst', hopt_seen_split]
            simp only [hIopt, ↓reduceIte, add_zero]
            exact hcons

/-- **Theorem 4.10** (`theo:prop-consistent`, `main.tex:499-537`): For `λ > 1`, Algorithm
`Revoke-Proportional` is `(3λ / (λ - 1))`-consistent for proportional weights. -/
public theorem revokePropAlg_consistent {lam : ℝ} (hlam : 1 < lam) :
    IsConsistent (revokePropAlg lam) propWeight (3 * lam / (lam - 1)) := by
  classical
  rw [isConsistent_iff]
  intro seq hnodup opt prd hopt hacc
  have hacc' : ∀ K ∈ seq, prd K = true ↔ K ∈ opt := fun K hK ↦
    (isAccurate_iff.mp hacc) K (mem_intervalFinset.mpr hK)
  obtain ⟨tc, dc, _, _, _, _, _, _, hphi_le, hcons⟩ :=
    revokeProp_consistent_invariant hlam opt hopt.isIndependent seq hnodup prd hacc'
  have hopt_filt : opt.filter (fun K ↦ K ∈ intervalFinset seq) = opt :=
    Finset.filter_true_of_mem fun K hK ↦ hopt.subset hK
  rw [hopt_filt] at hcons
  rw [revokePropAlg_run_eq_sol, totalWeight_propWeight, totalWeight_propWeight, ← hcons,
    Finset.mul_sum]
  exact Finset.sum_le_sum hphi_le

/-! ### Theorem 4.11: Robustness of `Revoke-Proportional` -/

/-- Inductive charging invariant for Theorem 4.11 (`main.tex:540-565`). -/
private theorem revokeProp_robust_invariant [DecidableEq RealInterval]
    {lam : ℝ} (hlam : 1 < lam)
    (opt : Finset RealInterval) (hopt : IsIndependent opt)
    (seq : List RealInterval) (hnodup : seq.Nodup) (prd : RealInterval → Bool) :
    let st := revokePropFold lam (stream seq prd)
    let μ := (2 * lam ^ 2 + 3 * lam + 1) / (lam - 1)
    let δ := 2 * lam + 1
    ∃ (byMain : Finset RealInterval) (tc : RealInterval → ℝ)
      (dc : RealInterval → RealInterval → ℝ),
      st.sol ⊆ intervalFinset seq ∧
      (∀ J ∈ st.sol, J ∉ st.prdTrue → J ∈ byMain) ∧
      (∀ J ∈ st.sol, 0 ≤ tc J) ∧
      (∀ J ∈ st.sol, ∀ I_o ∈ opt, 0 ≤ dc J I_o) ∧
      (∀ J ∈ st.sol, ∀ I_o ∈ opt, dc J I_o ≠ 0 →
        I_o ∈ intervalFinset seq ∧ Conflicts J I_o ∧
        ((I_o = J ∧ dc J I_o ≤ J.length) ∨
          (dc J I_o ≤ I_o.length ∧ dc J I_o ≤ lam * J.length))) ∧
      (∀ J ∈ st.sol, J ∈ byMain → tc J ≤ ((μ + δ) / lam) * J.length) ∧
      (∀ J ∈ st.sol, tc J ≤ μ * J.length) ∧
      (∑ J ∈ st.sol, (tc J + ∑ I_o ∈ opt, dc J I_o) =
        ∑ I_o ∈ opt.filter (fun K ↦ K ∈ intervalFinset seq), I_o.length) := by
  classical
  set μ : ℝ := (2 * lam ^ 2 + 3 * lam + 1) / (lam - 1)
  set δ : ℝ := 2 * lam + 1
  have hlam_pos : 0 < lam := by linarith
  have hlam1_pos : 0 < lam - 1 := by linarith
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hkey_eq : (μ + δ) / lam + δ = μ := by
    dsimp [μ, δ]; field_simp; ring
  have htc_main_le_μ : (μ + δ) / lam ≤ μ := by linarith
  induction seq using List.reverseRecOn with
  | nil =>
    simp only [stream_nil, intervalFinset_nil, revokePropFold, List.foldl_nil]
    refine ⟨∅, fun _ ↦ 0, fun _ _ ↦ 0, Finset.empty_subset _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  | append_singleton pre I ih =>
    have hpre_nodup : pre.Nodup := (List.nodup_append.mp hnodup).1
    have hInot_pre : I ∉ pre := by
      intro hmem
      exact (List.nodup_append.mp hnodup).2.2 I hmem I (List.mem_singleton_self I) rfl
    have hInot_inst : I ∉ intervalFinset pre := by simpa using hInot_pre
    obtain ⟨byMain, tc, dc, hS_sub, hMain_of_notP, htc_nn, hdc_nn, hdc_prop,
      htc_main, htc_all, hcons⟩ := ih hpre_nodup
    set st := revokePropFold lam (stream pre prd)
    set st' := revokePropFold lam (stream (pre ++ [I]) prd)
    have hstep : st' = revokePropStep lam st (I, prd I) := by
      simp [st', st, revokePropFold]
    have hInot_S : I ∉ st.sol := fun h ↦ hInot_inst (hS_sub h)
    have hinst_mem : ∀ K, K ∈ intervalFinset (pre ++ [I]) ↔ K ∈ intervalFinset pre ∨ K = I := by
      intro K; simp
    -- Direct-charge bound ≤ δ * J.length for every J ∈ st.sol
    have hdc_le_δ : ∀ J ∈ st.sol, ∑ I_o ∈ opt, dc J I_o ≤ δ * J.length := by
      intro J hJS
      apply sum_directCharge_le hopt (le_of_lt hlam_pos) (hdc_nn J hJS)
      intro I_o hIo
      by_cases h0 : dc J I_o = 0
      · exact Or.inl h0
      · have ⟨_, hcJI, hcase⟩ := hdc_prop J hJS I_o hIo h0
        exact Or.inr ⟨hcJI, hcase⟩
    have hphi_main : ∀ J ∈ st.sol, J ∈ byMain → tc J + ∑ I_o ∈ opt, dc J I_o ≤ μ * J.length := by
      intro J hJS hJm
      have h1 := htc_main J hJS hJm
      have h2 := hdc_le_δ J hJS
      have h3 : ((μ + δ) / lam) * J.length + δ * J.length = μ * J.length := by
        have := congrArg (· * J.length) hkey_eq; linarith
      linarith
    have hphi_all : ∀ J ∈ st.sol, tc J + ∑ I_o ∈ opt, dc J I_o ≤ (μ + δ) * J.length := by
      intro J hJS
      have h1 := htc_all J hJS
      have h2 := hdc_le_δ J hJS
      linarith
    let conf := st.sol.filter fun J ↦ Conflicts I J
    let keep := st.sol.filter fun J ↦ ¬ Conflicts I J
    have hInot_keep : I ∉ keep := fun h ↦ hInot_S (Finset.mem_filter.mp h).1
    have hsol_split : ∑ J ∈ st.sol, (tc J + ∑ I_o ∈ opt, dc J I_o) =
        (∑ J ∈ conf, (tc J + ∑ I_o ∈ opt, dc J I_o)) +
        ∑ J ∈ keep, (tc J + ∑ I_o ∈ opt, dc J I_o) :=
      (Finset.sum_filter_add_sum_filter_not st.sol (fun J ↦ Conflicts I J) _).symm
    have hopt_seen_split :
        ∑ I_o ∈ opt.filter (fun K ↦ K ∈ intervalFinset (pre ++ [I])), I_o.length =
        (∑ I_o ∈ opt.filter (fun K ↦ K ∈ intervalFinset pre), I_o.length) +
          if I ∈ opt then I.length else 0 := by
      by_cases hIopt : I ∈ opt
      · have heq : opt.filter (fun K ↦ K ∈ intervalFinset (pre ++ [I])) =
            insert I (opt.filter fun K ↦ K ∈ intervalFinset pre) := by
          ext K; simp only [Finset.mem_filter, Finset.mem_insert, hinst_mem]
          constructor
          · rintro ⟨hKopt, hKpre | rfl⟩
            · exact Or.inr ⟨hKopt, hKpre⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hKopt, hKpre⟩)
            · exact ⟨hIopt, Or.inr rfl⟩
            · exact ⟨hKopt, Or.inl hKpre⟩
        have hnotm : I ∉ opt.filter (fun K ↦ K ∈ intervalFinset pre) := fun h ↦
          hInot_inst (Finset.mem_filter.mp h).2
        rw [heq, Finset.sum_insert hnotm, add_comm]
        simp only [hIopt, ↓reduceIte]
      · have heq : opt.filter (fun K ↦ K ∈ intervalFinset (pre ++ [I])) =
            opt.filter (fun K ↦ K ∈ intervalFinset pre) := by
          ext K; simp only [Finset.mem_filter, hinst_mem]
          constructor
          · rintro ⟨hKopt, hKpre | rfl⟩
            · exact ⟨hKopt, hKpre⟩
            · exact (hIopt hKopt).elim
          · rintro ⟨hKopt, hKpre⟩
            exact ⟨hKopt, Or.inl hKpre⟩
        rw [heq]
        simp only [hIopt, ↓reduceIte, add_zero]
    by_cases hm : revokePropMain lam st.sol I
    · -- Main rule fires: I enters byMain with tc' I ≤ ((μ + δ) / lam) * I.length
      have hsol' : st'.sol = insert I keep := by
        rw [hstep]; dsimp only [revokePropStep]; simp only [hm, ↓reduceDIte]; ext K; simp [keep]
      let tcI := ∑ J ∈ conf, (tc J + ∑ I_o ∈ opt, dc J I_o)
      let tc' := Function.update tc I tcI
      let dc' := Function.update dc I (fun I_o ↦ if I ∈ opt ∧ I_o = I then I.length else 0)
      have hdcI_sum : ∑ I_o ∈ opt, dc' I I_o = if I ∈ opt then I.length else 0 := by
        simp only [dc', Function.update_self]
        by_cases hIopt : I ∈ opt
        · simp only [hIopt, true_and, Finset.sum_ite_eq', ↓reduceIte]
        · simp [hIopt]
      have htcI_le : tcI ≤ ((μ + δ) / lam) * I.length := by
        calc tcI
            ≤ ∑ J ∈ conf, (μ + δ) * J.length :=
              Finset.sum_le_sum fun J hJ ↦ hphi_all J (Finset.mem_filter.mp hJ).1
          _ = (μ + δ) * conflictWeight st.sol I := by
              rw [← Finset.mul_sum, conflictWeight_eq_sum]
          _ ≤ ((μ + δ) / lam) * I.length := by
              have h1 : (μ + δ) * (lam * conflictWeight st.sol I) ≤ (μ + δ) * I.length :=
                mul_le_mul_of_nonneg_left hm (by linarith)
              have h2 : (μ + δ) * conflictWeight st.sol I =
                  ((μ + δ) * (lam * conflictWeight st.sol I)) / lam := by field_simp
              have h3 : ((μ + δ) / lam) * I.length = ((μ + δ) * I.length) / lam := by ring
              rw [h2, h3]
              exact div_le_div_of_nonneg_right h1 (le_of_lt hlam_pos)
      refine ⟨insert I byMain, tc', dc', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro J hJ; rw [hsol', Finset.mem_insert] at hJ; rw [hinst_mem]
        rcases hJ with rfl | hJk
        · exact Or.inr rfl
        · exact Or.inl (hS_sub (Finset.mem_filter.mp hJk).1)
      · intro J hJ hJnP
        by_cases hJI : J = I
        · subst hJI; exact Finset.mem_insert_self _ _
        · rw [hsol', Finset.mem_insert] at hJ
          have ⟨hJS, hnc⟩ := Finset.mem_filter.mp (hJ.resolve_left hJI)
          apply Finset.mem_insert_of_mem
          apply hMain_of_notP J hJS
          intro hJP
          apply hJnP
          rw [hstep]; dsimp only [revokePropStep]; simp only [hm, ↓reduceDIte]
          split_ifs
          · simp [hJP, hnc]
          · simp [hJP, hnc]
      · intro J hJ
        by_cases hJI : J = I
        · subst hJI; simp only [tc', Function.update_self]
          exact Finset.sum_nonneg fun K hK ↦
            add_nonneg (htc_nn K (Finset.mem_filter.mp hK).1)
              (Finset.sum_nonneg fun I_o hIo ↦ hdc_nn K (Finset.mem_filter.mp hK).1 I_o hIo)
        · simp only [tc', Function.update_of_ne hJI]
          rw [hsol', Finset.mem_insert] at hJ
          exact htc_nn J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1
      · intro J hJ I_o hIo
        by_cases hJI : J = I
        · subst hJI; simp only [dc', Function.update_self]
          split_ifs
          · exact J.length_nonneg
          · exact le_rfl
        · simp only [dc', Function.update_of_ne hJI]
          rw [hsol', Finset.mem_insert] at hJ
          exact hdc_nn J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1 I_o hIo
      · intro J hJ I_o hIo hne0
        by_cases hJI : J = I
        · subst hJI; simp only [dc', Function.update_self] at hne0 ⊢
          have ⟨hJopt, hIoJ⟩ : J ∈ opt ∧ I_o = J := by
            by_contra hnot
            simp only [hnot, ↓reduceIte] at hne0
            exact hne0 rfl
          rw [hIoJ]
          refine ⟨by rw [hinst_mem]; exact Or.inr rfl, conflicts_refl J, Or.inl ⟨rfl, ?_⟩⟩
          simp [hJopt]
        · simp only [dc', Function.update_of_ne hJI] at hne0 ⊢
          rw [hsol', Finset.mem_insert] at hJ
          have ⟨h1, h2, h3⟩ :=
            hdc_prop J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1 I_o hIo hne0
          exact ⟨by rw [hinst_mem]; exact Or.inl h1, h2, h3⟩
      · intro J hJ hJm
        by_cases hJI : J = I
        · subst hJI; simpa [tc'] using htcI_le
        · simp only [tc', Function.update_of_ne hJI]
          rw [hsol', Finset.mem_insert] at hJ
          exact htc_main J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1
            ((Finset.mem_insert.mp hJm).resolve_left hJI)
      · intro J hJ
        by_cases hJI : J = I
        · subst hJI; simp only [tc', Function.update_self]
          have := mul_le_mul_of_nonneg_right htc_main_le_μ J.length_nonneg
          linarith
        · simp only [tc', Function.update_of_ne hJI]
          rw [hsol', Finset.mem_insert] at hJ
          exact htc_all J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1
      · rw [hsol', Finset.sum_insert hInot_keep, hdcI_sum]
        simp only [tc', Function.update_self]
        have hkeep_eq : ∑ J ∈ keep, (tc' J + ∑ I_o ∈ opt, dc' J I_o) =
            ∑ J ∈ keep, (tc J + ∑ I_o ∈ opt, dc J I_o) := by
          apply Finset.sum_congr rfl
          intro J hJ
          have hne : J ≠ I := fun heq ↦ hInot_keep (heq ▸ hJ)
          simp [tc', dc', Function.update_of_ne hne]
        rw [hkeep_eq, hopt_seen_split, ← hcons, hsol_split]
        dsimp only [tcI]
        ring
    · by_cases hp : revokePropPred st.sol st.prdTrue I (prd I)
      · -- Predictions rule fires: every conflicting J ∈ conf is in byMain, so Φ(J) ≤ μ * w(J)
        have hsol' : st'.sol = insert I keep := by
          rw [hstep]; dsimp only [revokePropStep]; simp only [hm, hp, ↓reduceDIte]
          ext K; simp [keep]
        let tcI := ∑ J ∈ conf, (tc J + ∑ I_o ∈ opt, dc J I_o)
        let tc' := Function.update tc I tcI
        let dc' := Function.update dc I (fun I_o ↦ if I ∈ opt ∧ I_o = I then I.length else 0)
        have hdcI_sum : ∑ I_o ∈ opt, dc' I I_o = if I ∈ opt then I.length else 0 := by
          simp only [dc', Function.update_self]
          by_cases hIopt : I ∈ opt
          · simp only [hIopt, true_and, Finset.sum_ite_eq', ↓reduceIte]
          · simp [hIopt]
        have htcI_le : tcI ≤ μ * I.length := by
          calc tcI
              ≤ ∑ J ∈ conf, μ * J.length := by
                apply Finset.sum_le_sum
                intro J hJ
                have ⟨hJS, hconfIJ⟩ := Finset.mem_filter.mp hJ
                exact hphi_main J hJS (hMain_of_notP J hJS (hp.2.2 J hJS hconfIJ))
            _ = μ * conflictWeight st.sol I := by
                rw [← Finset.mul_sum, conflictWeight_eq_sum]
            _ ≤ μ * I.length := mul_le_mul_of_nonneg_left hp.2.1 (le_of_lt hμ_pos)
        refine ⟨byMain.erase I, tc', dc', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro J hJ; rw [hsol', Finset.mem_insert] at hJ; rw [hinst_mem]
          rcases hJ with rfl | hJk
          · exact Or.inr rfl
          · exact Or.inl (hS_sub (Finset.mem_filter.mp hJk).1)
        · intro J hJ hJnP
          by_cases hJI : J = I
          · subst hJI
            exfalso; apply hJnP
            rw [hstep]; dsimp only [revokePropStep]; simp only [hm, hp, ↓reduceDIte]
            simp
          · rw [hsol', Finset.mem_insert] at hJ
            have ⟨hJS, hnc⟩ := Finset.mem_filter.mp (hJ.resolve_left hJI)
            refine Finset.mem_erase.mpr ⟨hJI, hMain_of_notP J hJS fun hJP ↦ hJnP ?_⟩
            rw [hstep]; dsimp only [revokePropStep]; simp only [hm, hp, ↓reduceDIte]
            simp [hJP, hnc]
        · intro J hJ
          by_cases hJI : J = I
          · subst hJI; simp only [tc', Function.update_self]
            exact Finset.sum_nonneg fun K hK ↦
              add_nonneg (htc_nn K (Finset.mem_filter.mp hK).1)
                (Finset.sum_nonneg fun I_o hIo ↦ hdc_nn K (Finset.mem_filter.mp hK).1 I_o hIo)
          · simp only [tc', Function.update_of_ne hJI]
            rw [hsol', Finset.mem_insert] at hJ
            exact htc_nn J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1
        · intro J hJ I_o hIo
          by_cases hJI : J = I
          · subst hJI; simp only [dc', Function.update_self]
            split_ifs
            · exact J.length_nonneg
            · exact le_rfl
          · simp only [dc', Function.update_of_ne hJI]
            rw [hsol', Finset.mem_insert] at hJ
            exact hdc_nn J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1 I_o hIo
        · intro J hJ I_o hIo hne0
          by_cases hJI : J = I
          · subst hJI; simp only [dc', Function.update_self] at hne0 ⊢
            have ⟨hJopt, hIoJ⟩ : J ∈ opt ∧ I_o = J := by
              by_contra hnot
              simp only [hnot, ↓reduceIte] at hne0
              exact hne0 rfl
            rw [hIoJ]
            refine ⟨by rw [hinst_mem]; exact Or.inr rfl, conflicts_refl J, Or.inl ⟨rfl, ?_⟩⟩
            simp [hJopt]
          · simp only [dc', Function.update_of_ne hJI] at hne0 ⊢
            rw [hsol', Finset.mem_insert] at hJ
            have ⟨h1, h2, h3⟩ :=
              hdc_prop J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1 I_o hIo hne0
            exact ⟨by rw [hinst_mem]; exact Or.inl h1, h2, h3⟩
        · intro J hJ hJm
          have ⟨hJI, hJm'⟩ := Finset.mem_erase.mp hJm
          simp only [tc', Function.update_of_ne hJI]
          rw [hsol', Finset.mem_insert] at hJ
          exact htc_main J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1 hJm'
        · intro J hJ
          by_cases hJI : J = I
          · subst hJI; simpa [tc'] using htcI_le
          · simp only [tc', Function.update_of_ne hJI]
            rw [hsol', Finset.mem_insert] at hJ
            exact htc_all J (Finset.mem_filter.mp (hJ.resolve_left hJI)).1
        · rw [hsol', Finset.sum_insert hInot_keep, hdcI_sum]
          simp only [tc', Function.update_self]
          have hkeep_eq : ∑ J ∈ keep, (tc' J + ∑ I_o ∈ opt, dc' J I_o) =
              ∑ J ∈ keep, (tc J + ∑ I_o ∈ opt, dc J I_o) := by
            apply Finset.sum_congr rfl
            intro J hJ
            have hne : J ≠ I := fun heq ↦ hInot_keep (heq ▸ hJ)
            simp [tc', dc', Function.update_of_ne hne]
          rw [hkeep_eq, hopt_seen_split, ← hcons, hsol_split]
          dsimp only [tcI]
          ring
      · -- Reject
        have hst' : st' = st := by
          rw [hstep]; dsimp only [revokePropStep]; simp only [hm, hp, ↓reduceDIte]
        have hS'_sub : st'.sol ⊆ intervalFinset (pre ++ [I]) := by
          rw [hst']; intro J hJ; rw [hinst_mem]; exact Or.inl (hS_sub hJ)
        by_cases hIopt : I ∈ opt
        · -- Rejected optimal interval `I`: Main rule failed, so `I.length < lam * wc`
          have hI_lt : I.length < lam * conflictWeight st.sol I := by
            by_contra hge; push Not at hge; exact hm hge
          have hwc_pos : 0 < conflictWeight st.sol I := by
            have := I.length_pos; nlinarith
          set wc := conflictWeight st.sol I
          let dc' : RealInterval → RealInterval → ℝ := fun J I_o ↦
            if J ∈ conf ∧ I_o = I then I.length * (J.length / wc) else dc J I_o
          have hsum_add : ∑ J ∈ conf, I.length * (J.length / wc) = I.length := by
            have h : ∑ J ∈ conf, I.length * (J.length / wc) =
                (I.length / wc) * ∑ J ∈ conf, J.length := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro J _; ring
            rw [h, ← conflictWeight_eq_sum]
            change (I.length / wc) * wc = I.length
            field_simp [ne_of_gt hwc_pos]
          have hdc'_sum_J : ∀ J ∈ st.sol, ∑ I_o ∈ opt, dc' J I_o =
              (∑ I_o ∈ opt, dc J I_o) + if J ∈ conf then I.length * (J.length / wc) else 0 := by
            intro J hJS
            have hdc_I_zero : dc J I = 0 := by
              by_contra hne0
              exact hInot_inst (hdc_prop J hJS I hIopt hne0).1
            rw [← Finset.add_sum_erase _ _ hIopt, ← Finset.add_sum_erase _ (dc J) hIopt,
              hdc_I_zero, zero_add]
            have her : ∑ I_o ∈ opt.erase I, dc' J I_o = ∑ I_o ∈ opt.erase I, dc J I_o := by
              apply Finset.sum_congr rfl
              intro I_o hIo
              have hne := (Finset.mem_erase.mp hIo).1
              simp [dc', hne]
            rw [her]
            dsimp only [dc']
            by_cases hJc : J ∈ conf
            · simp [hJc]; ring
            · simp [hJc, hdc_I_zero]
          refine ⟨byMain, tc, dc', hS'_sub, by rw [hst']; exact hMain_of_notP,
            by rw [hst']; exact htc_nn, ?_, ?_, by rw [hst']; exact htc_main,
            by rw [hst']; exact htc_all, ?_⟩
          · rw [hst']
            intro J hJS I_o hIo
            dsimp only [dc']
            split_ifs
            · exact mul_nonneg I.length_nonneg (div_nonneg J.length_nonneg (le_of_lt hwc_pos))
            · exact hdc_nn J hJS I_o hIo
          · rw [hst']
            intro J hJS I_o hIo hne0
            by_cases hadd : J ∈ conf ∧ I_o = I
            · obtain ⟨hJconf, hIoI⟩ := hadd
              rw [hIoI]
              have hconfIJ := (Finset.mem_filter.mp hJconf).2
              refine ⟨by rw [hinst_mem]; exact Or.inr rfl, conflicts_symm hconfIJ, Or.inr ?_⟩
              have hdc'_val : dc' J I = I.length * (J.length / wc) := by simp [dc', hJconf]
              rw [hdc'_val]
              have hJle : J.length ≤ wc := by
                dsimp only [wc]
                rw [conflictWeight_eq_sum]
                exact Finset.single_le_sum (fun K _ ↦ K.length_nonneg) hJconf
              constructor
              · have hdiv : J.length / wc ≤ 1 := (div_le_one hwc_pos).mpr hJle
                nlinarith [I.length_pos]
              · have hdiv : I.length / wc ≤ lam := (div_le_iff₀ hwc_pos).mpr (le_of_lt hI_lt)
                have heq : I.length * (J.length / wc) = (I.length / wc) * J.length := by ring
                rw [heq]; exact mul_le_mul_of_nonneg_right hdiv J.length_nonneg
            · simp only [dc', hadd, ↓reduceIte] at hne0 ⊢
              have ⟨h1, h2, h3⟩ := hdc_prop J hJS I_o hIo hne0
              exact ⟨by rw [hinst_mem]; exact Or.inl h1, h2, h3⟩
          · rw [hst', hopt_seen_split]
            simp only [hIopt, ↓reduceIte]
            have htot : ∑ J ∈ st.sol, (tc J + ∑ I_o ∈ opt, dc' J I_o) =
                (∑ J ∈ st.sol, (tc J + ∑ I_o ∈ opt, dc J I_o)) +
                ∑ J ∈ conf, I.length * (J.length / wc) := by
              have h1 : ∑ J ∈ st.sol, (tc J + ∑ I_o ∈ opt, dc' J I_o) =
                  ∑ J ∈ st.sol, ((tc J + ∑ I_o ∈ opt, dc J I_o) +
                    if J ∈ conf then I.length * (J.length / wc) else 0) := by
                apply Finset.sum_congr rfl
                intro J hJS; rw [hdc'_sum_J J hJS]; ring
              rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem,
                Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
            rw [htot, hsum_add, hcons]
        · refine ⟨byMain, tc, dc, hS'_sub, by rw [hst']; exact hMain_of_notP,
            by rw [hst']; exact htc_nn, by rw [hst']; exact hdc_nn, ?_,
            by rw [hst']; exact htc_main, by rw [hst']; exact htc_all, ?_⟩
          · rw [hst']
            intro J hJS I_o hIo hne0
            have ⟨h1, h2, h3⟩ := hdc_prop J hJS I_o hIo hne0
            exact ⟨by rw [hinst_mem]; exact Or.inl h1, h2, h3⟩
          · rw [hst', hopt_seen_split]
            simp only [hIopt, ↓reduceIte, add_zero]
            exact hcons

/-- **Theorem 4.11** (`main.tex:540-565`): For `λ > 1`, Algorithm `Revoke-Proportional` is
`((4λ² + 2λ) / (λ - 1))`-robust for proportional weights. -/
public theorem revokePropAlg_robust {lam : ℝ} (hlam : 1 < lam) :
    IsRobust (revokePropAlg lam) propWeight ((4 * lam ^ 2 + 2 * lam) / (lam - 1)) := by
  classical
  rw [isRobust_iff]
  intro seq hnodup opt prd hopt
  obtain ⟨_, tc, dc, _, _, _, hdc_nn, hdc_prop, _, htc_all, hcons⟩ :=
    revokeProp_robust_invariant hlam opt hopt.isIndependent seq hnodup prd
  have hopt_filt : opt.filter (fun K ↦ K ∈ intervalFinset seq) = opt :=
    Finset.filter_true_of_mem fun K hK ↦ hopt.subset hK
  rw [hopt_filt] at hcons
  have hlam1_ne : lam - 1 ≠ 0 := by linarith
  have hbound_eq : (2 * lam ^ 2 + 3 * lam + 1) / (lam - 1) + (2 * lam + 1) =
      (4 * lam ^ 2 + 2 * lam) / (lam - 1) := by
    field_simp [hlam1_ne]; ring
  rw [revokePropAlg_run_eq_sol, totalWeight_propWeight, totalWeight_propWeight, ← hcons,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro J hJS
  have htcJ := htc_all J hJS
  have hdcJ : ∑ I_o ∈ opt, dc J I_o ≤ (2 * lam + 1) * J.length := by
    apply sum_directCharge_le hopt.isIndependent (by linarith) (hdc_nn J hJS)
    intro I_o hIo
    by_cases h0 : dc J I_o = 0
    · exact Or.inl h0
    · have ⟨_, hcJI, hcase⟩ := hdc_prop J hJS I_o hIo h0
      exact Or.inr ⟨hcJI, hcase⟩
  have hsum_eq : ((2 * lam ^ 2 + 3 * lam + 1) / (lam - 1) + (2 * lam + 1)) * J.length =
      (4 * lam ^ 2 + 2 * lam) / (lam - 1) * J.length := by
    rw [hbound_eq]
  linarith

/-! ### Threshold Comparison Against `2φ + 1` (`main.tex:580`) & Non-Vacuity Witness -/

/-- Exact threshold comparison (`main.tex:580`, abstract `main.tex:86`): for `λ > 1`, the
consistency bound `3λ / (λ - 1)` of `Revoke-Proportional` is strictly better than the optimal
online ratio `2φ + 1` of Garay et al.'s `LR` iff `λ > (2 + √5) / (√5 - 1)`. -/
public theorem revokePropAlg_consistency_lt_lr_iff {lam : ℝ} (hlam : 1 < lam) :
    3 * lam / (lam - 1) < 2 * Real.goldenRatio + 1 ↔
      (2 + Real.sqrt 5) / (Real.sqrt 5 - 1) < lam := by
  have hsqrt5_gt : 2 < Real.sqrt 5 := by
    have h4 : (2 : ℝ) ^ 2 < 5 := by norm_num
    have hsq : Real.sqrt ((2 : ℝ) ^ 2) < Real.sqrt 5 :=
      Real.sqrt_lt_sqrt (by norm_num) h4
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hphi_eq : 2 * Real.goldenRatio + 1 = 2 + Real.sqrt 5 := by
    rw [Real.goldenRatio]; ring
  have hden1 : 0 < lam - 1 := by linarith
  have hden2 : 0 < Real.sqrt 5 - 1 := by linarith
  rw [hphi_eq, div_lt_iff₀ hden1, div_lt_iff₀ hden2]
  constructor <;> intro h <;> nlinarith

/-- Non-vacuity witness for Section 4 (proportional weights): `Revoke-Proportional` with `λ = 4`
beats `2φ + 1` in consistency (`3 * 4 / 3 = 4 < 2φ + 1`), is `24`-robust, and outputs the full
optimal weight `6` on a non-degenerate 3-interval instance with accurate predictions. -/
public theorem section4_prop_nonvacuity_witness :
    IsConsistent (revokePropAlg 4) propWeight 4 ∧
    IsRobust (revokePropAlg 4) propWeight 24 ∧
    (4 : ℝ) < 2 * Real.goldenRatio + 1 ∧
    ∃ (seq : List RealInterval) (opt : Finset RealInterval) (prd : RealInterval → Bool),
      seq.Nodup ∧ (intervalFinset seq).card = 3 ∧ opt.card = 2 ∧
      IsOptimal propWeight (intervalFinset seq) opt ∧
      IsAccurate (intervalFinset seq) opt prd ∧
      totalWeight propWeight opt ≤
        4 * totalWeight propWeight ((revokePropAlg 4).run (stream seq prd)) := by
  classical
  have hcons : IsConsistent (revokePropAlg 4) propWeight 4 := by
    have h := revokePropAlg_consistent (lam := 4) (by norm_num)
    have heq : (3 * (4 : ℝ) / (4 - 1)) = 4 := by norm_num
    rwa [heq] at h
  have hrob : IsRobust (revokePropAlg 4) propWeight 24 := by
    have h := revokePropAlg_robust (lam := 4) (by norm_num)
    have heq : ((4 * (4 : ℝ) ^ 2 + 2 * 4) / (4 - 1)) = 24 := by norm_num
    rwa [heq] at h
  have hlt : (4 : ℝ) < 2 * Real.goldenRatio + 1 := by
    have hsqrt5_gt : 2 < Real.sqrt 5 := by
      have hsq := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 2)
        (by norm_num : (2 : ℝ) ^ 2 < 5)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    rw [Real.goldenRatio]; linarith
  let i1 : RealInterval := ⟨0, 3, by norm_num⟩
  let i2 : RealInterval := ⟨4, 7, by norm_num⟩
  let i3 : RealInterval := ⟨2, 5, by norm_num⟩
  have h12 : ¬ Conflicts i1 i2 := by rw [conflicts_iff]; norm_num
  have h13 : Conflicts i1 i3 := conflicts_iff.mpr ⟨by norm_num, by norm_num⟩
  have h23 : Conflicts i2 i3 := conflicts_iff.mpr ⟨by norm_num, by norm_num⟩
  have hne12 : i1 ≠ i2 := fun h ↦ by have := congrArg RealInterval.start h; norm_num at this
  have hne13 : i1 ≠ i3 := fun h ↦ by have := congrArg RealInterval.start h; norm_num at this
  have hne23 : i2 ≠ i3 := fun h ↦ by have := congrArg RealInterval.start h; norm_num at this
  let seq : List RealInterval := [i3, i1, i2]
  let opt : Finset RealInterval := {i1, i2}
  let prd : RealInterval → Bool := fun I ↦ decide (I = i1 ∨ I = i2)
  have hnodup : seq.Nodup := by simp [seq, hne12, hne13.symm, hne23.symm]
  have hinst : intervalFinset seq = {i3, i1, i2} := by ext J; simp [seq]
  have hopt_w : totalWeight propWeight opt = 6 := by
    rw [totalWeight_eq_sum, Finset.sum_pair hne12]
    simp only [propWeight_eq, i1, i2, RealInterval.length_mk]; norm_num
  have hopt : IsOptimal propWeight (intervalFinset seq) opt := by
    refine ⟨?_, isIndependent_pair h12, fun S hS hSi ↦ ?_⟩
    · intro J hJ; rw [hinst]
      simp only [opt, Finset.mem_insert, Finset.mem_singleton] at hJ ⊢
      rcases hJ with rfl | rfl <;> simp
    · by_cases h3m : i3 ∈ S
      · have hSeq : S = {i3} := by
          ext J; simp only [Finset.mem_singleton]
          constructor
          · intro hJ; have := hS hJ; rw [hinst] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · rfl
            · exact (hSi.not_conflicts h3m hJ hne13.symm (conflicts_symm h13)).elim
            · exact (hSi.not_conflicts h3m hJ hne23.symm (conflicts_symm h23)).elim
          · rintro rfl; exact h3m
        rw [hSeq, totalWeight_singleton, hopt_w, propWeight_eq]
        dsimp [i3]; norm_num
      · have hSsub : S ⊆ opt := by
          intro J hJ; have := hS hJ; rw [hinst] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact (h3m hJ).elim
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact totalWeight_mono propWeight_nonneg hSsub
  have hacc : IsAccurate (intervalFinset seq) opt prd := by
    rw [isAccurate_iff]; intro J _; simp [opt, prd]
  refine ⟨hcons, hrob, hlt, seq, opt, prd, hnodup, ?_, Finset.card_pair hne12, hopt, hacc,
    (isConsistent_iff.mp hcons) seq hnodup opt prd hopt hacc⟩
  rw [card_intervalFinset_of_nodup hnodup]; rfl

end Papers.arxiv_2502_10314

end
