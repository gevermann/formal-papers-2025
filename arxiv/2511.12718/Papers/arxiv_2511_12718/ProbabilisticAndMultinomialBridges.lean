module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Fogel, Meir Feder, "Leave-One-Out
   Learning with Log-Loss", arXiv:2511.12718 (v1), https://arxiv.org/abs/2511.12718v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12718.MultinomialEqualizer
public import Papers.arxiv_2511_12718.MultinomialBounds
public import Papers.arxiv_2511_12718.ProbabilisticTwoGroup

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.GroupTheory.Perm.Fin

/-!
# Sequence-Level Multinomial Bridges and General Subclass Regret Bounds

Bridge results connecting sequence-level and empirical-count-level multinomial leave-one-out
learning (Theorems 1–3) together with Gibbs non-negativity, hypothesis-class monotonicity,
subclass VC-dimension regret bounds (Theorem 9), and explicit non-degenerate witnesses for
"Leave-One-Out Learning with Log-Loss" (`arXiv:2511.12718v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_12718.exists_isMinimaxLooOptimal_multinomialClass`,
  `Papers.arxiv_2511_12718.seq_minimax_is_equalizer_multinomial`: existence of a sequence-level
  minimax-optimal leave-one-out learner for `multinomialClass m` and the sequence-level equalizer
  property (Theorem 1).
- `Papers.arxiv_2511_12718.minimaxLooRegretReal_multinomialClass_eq`,
  `Papers.arxiv_2511_12718.minimaxLooRegretReal_multinomialClass_lower_bound`,
  `Papers.arxiv_2511_12718.minimaxLooRegretReal_multinomialClass_first_order`,
  `Papers.arxiv_2511_12718.exists_nontrivial_multinomial_full_support_witness`: sequence-level
  first-order minimax regret characterization $R^*_{\mathrm{loo}} = \frac{m - 1}{N} + o(1/N)$
  (Theorem 2) and a non-degenerate full-support witness for the second-order shrinkage expansion
  (Theorem 3).
- `Papers.arxiv_2511_12718.minimaxLooRegret_nonneg_of_nonempty`,
  `Papers.arxiv_2511_12718.minimaxLooRegretReal_mono`,
  `Papers.arxiv_2511_12718.probabilistic_twoGroup_subset_vcDim_regret_bound`,
  `Papers.arxiv_2511_12718.exists_nontrivial_twoGroupProbClass_vcDim_one_witness`: Gibbs
  non-negativity of minimax leave-one-out regret, monotonicity in the hypothesis class, Theorem 9
  for arbitrary nonempty subclasses of `twoGroupProbClass`, and a concrete $d = 1$ witness on
  `closedLeftHalfRays`.

## Source correspondence

Corresponds to `arXiv:2511.12718v1`:
- `sections/Multinomial.tex`:
  `exists_isMinimaxLooOptimal_multinomialClass`, `seq_minimax_is_equalizer_multinomial`,
  `minimaxLooRegretReal_multinomialClass_eq`,
  `minimaxLooRegretReal_multinomialClass_lower_bound`,
  `minimaxLooRegretReal_multinomialClass_first_order`,
  `exists_nontrivial_multinomial_full_support_witness`.
- `sections/non_deterministic_hypothesis_classes.tex`:
  `minimaxLooRegret_nonneg_of_nonempty`, `minimaxLooRegretReal_mono`,
  `probabilistic_twoGroup_subset_vcDim_regret_bound`,
  `exists_nontrivial_twoGroupProbClass_vcDim_one_witness`.

## Formalization Notes

See `Papers/arxiv_2511_12718/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_12718

open Asymptotics Convexity Finset Filter ProbabilityTheory Real Set
open scoped BigOperators Topology

/-! ### 1. Sequence-Level Multinomial Equalizer & First-Order Bridges (Theorems 1–3) -/

private lemma hypLooRegret_eq_toEReal_bridge {N : ℕ} {X Y : Type*} (hN : N ≠ 0)
    (x : Fin N → X) (y : Fin N → Y) (θ : CondHypothesis X Y) (q : LooLearner N X Y)
    (hθ : ∀ t : Fin N, 0 < (θ (x t)).weights (y t))
    (hq : ∀ t : Fin N, 0 < (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) :
    hypLooRegret x y θ q = Real.toEReal ((N : ℝ)⁻¹ * ∑ t : Fin N,
      Real.log ((θ (x t)).weights (y t) /
        (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t))) := by
  rw [hypLooRegret_eq_coe_of_pos hN x y θ q hθ hq, EReal.coe_mul]

private def countRegretRealBridge {m N : ℕ} (v : EmpiricalCountVec m N)
    (q : MultinomialCountLearner m N) : ℝ :=
  ∑ j : Fin m, if hj : 1 ≤ v.1 j then
    ((v.1 j : ℝ) / (N : ℝ)) *
      Real.log (((v.1 j : ℝ) / (N : ℝ)) / (q (subUnitCount v j hj)).weights j)
  else 0

private lemma ereal_coe_sum_bridge {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.toEReal (∑ i ∈ s, f i) = ∑ i ∈ s, Real.toEReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma multinomialLooRegret_eq_toEReal_bridge {m N : ℕ} (hN : N ≠ 0)
    (v : EmpiricalCountVec m N) (q : MultinomialCountLearner m N)
    (hq : ∀ (j : Fin m) (hj : 1 ≤ v.1 j), 0 < (q (subUnitCount v j hj)).weights j) :
    multinomialLooRegret v q = Real.toEReal (countRegretRealBridge v q) := by
  rw [multinomialLooRegret_eq_coe hN v q hq, countRegretRealBridge, ereal_coe_sum_bridge]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rw [EReal.coe_mul, EReal.coe_div, EReal.coe_natCast, EReal.coe_natCast]
  · rfl

private def empiricalSimplexBridge {m N : ℕ} (hN : 1 ≤ N) (v : EmpiricalCountVec m N) :
    StdSimplex ℝ (Fin m) :=
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  mkStdSimplex (fun j ↦ (v.1 j : ℝ) / (N : ℝ)) (fun _ ↦ by positivity) (by
    rw [← Finset.sum_div]
    have hsum : (∑ j : Fin m, (v.1 j : ℝ)) = (N : ℝ) := by exact_mod_cast v.2
    rw [hsum, div_self hN_pos.ne'])

private lemma empiricalSimplexBridge_pos_at {m N : ℕ} (hN : 1 ≤ N) (y : Fin N → Fin m)
    (t : Fin N) :
    0 < (empiricalSimplexBridge hN (empiricalCounts y)).weights (y t) := by
  rw [empiricalSimplexBridge, mkStdSimplex_weights_apply]
  have ht : (1 : ℝ) ≤ ((empiricalCounts y).1 (y t) : ℝ) := by
    exact_mod_cast one_le_empiricalCounts_at y t
  exact div_pos (by linarith) (Nat.cast_pos.mpr hN)

private def avgStdSimplexBridge {ι Y : Type*} [Fintype ι] [Nonempty ι] [Fintype Y]
    (f : ι → StdSimplex ℝ Y) : StdSimplex ℝ Y :=
  mkStdSimplex (fun y ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i).weights y)
    (fun y ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (f i).weights_nonneg y))
    (by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      simp [StdSimplex.total_of_fintype, hcard.ne'])

private lemma avgStdSimplexBridge_weights_apply {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [Fintype Y] (f : ι → StdSimplex ℝ Y) (y : Y) :
    (avgStdSimplexBridge f).weights y = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i).weights y :=
  mkStdSimplex_weights_apply _ _ _ y

private lemma empiricalCounts_apply_sum_bridge {m K : ℕ} (u : Fin K → Fin m) (j : Fin m) :
    (empiricalCounts u).1 j = ∑ t : Fin K, if u t = j then 1 else 0 := by
  rw [empiricalCounts_apply, Finset.card_filter]

private lemma empiricalCounts_comp_perm_bridge {m K : ℕ} (u : Fin K → Fin m)
    (τ : Equiv.Perm (Fin K)) :
    empiricalCounts (u ∘ τ) = empiricalCounts u := by
  ext j; rw [empiricalCounts_apply_sum_bridge, empiricalCounts_apply_sum_bridge]
  exact Equiv.sum_comp τ (fun i ↦ if u i = j then 1 else 0)

private lemma exists_perm_of_empiricalCounts_eq_bridge {m K : ℕ} {u₁ u₂ : Fin K → Fin m}
    (h : empiricalCounts u₁ = empiricalCounts u₂) :
    ∃ τ : Equiv.Perm (Fin K), u₁ ∘ τ = u₂ := by
  induction K with
  | zero => exact ⟨1, funext fun x ↦ Fin.elim0 x⟩
  | succ k ih =>
    have hcard : #{i : Fin (k + 1) | u₁ i = u₂ 0} = #{i : Fin (k + 1) | u₂ i = u₂ 0} := by
      simpa only [empiricalCounts_apply] using congrArg (fun v ↦ v.1 (u₂ 0)) h
    have hpos : 0 < #{i : Fin (k + 1) | u₁ i = u₂ 0} := by
      rw [hcard]; exact Finset.card_pos.mpr ⟨0, by simp⟩
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
    have hi₀_eq : u₁ i₀ = u₂ 0 := (Finset.mem_filter.mp hi₀).2
    let u₁' : Fin (k + 1) → Fin m := u₁ ∘ Equiv.swap 0 i₀
    have hu₁'0 : u₁' 0 = u₂ 0 := by simp [u₁', hi₀_eq]
    have hcounts' : empiricalCounts u₁' = empiricalCounts u₂ := by
      rw [empiricalCounts_comp_perm_bridge, h]
    have htail : empiricalCounts (u₁' ∘ Fin.succ) = empiricalCounts (u₂ ∘ Fin.succ) := by
      ext j
      have hj := congrArg (fun v ↦ v.1 j) hcounts'
      rw [empiricalCounts_apply_sum_bridge, Fin.sum_univ_succ,
        empiricalCounts_apply_sum_bridge, Fin.sum_univ_succ] at hj
      rw [empiricalCounts_apply_sum_bridge, empiricalCounts_apply_sum_bridge]
      simp only [Function.comp_apply, hu₁'0] at hj ⊢; omega
    obtain ⟨τ', hτ'⟩ := ih htail
    refine ⟨Equiv.swap 0 i₀ * Equiv.Perm.decomposeFin.symm (0, τ'), funext fun x ↦ ?_⟩
    refine Fin.cases (by simp [Equiv.Perm.decomposeFin_symm_apply_zero, hi₀_eq]) (fun i ↦ ?_) x
    simpa [u₁', Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ] using congrFun hτ' i

private lemma log_div_avg_le_avg_log_div_bridge {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ}
    (hp : 0 < p) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    Real.log (p / ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, a i)) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.log (p / a i) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set bar := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, a i
  have hbar : 0 < bar :=
    mul_pos (inv_pos.mpr hcard) (Finset.sum_pos (fun i _ ↦ ha i) univ_nonempty)
  have hdiff : ∑ i : ι, (Real.log (p / bar) - Real.log (p / a i)) ≤ 0 := by
    have hterm : ∀ i : ι, Real.log (p / bar) - Real.log (p / a i) ≤ a i / bar - 1 := fun i ↦ by
      have hlog : Real.log (p / bar) - Real.log (p / a i) = Real.log (a i / bar) := by
        rw [Real.log_div hp.ne' hbar.ne', Real.log_div hp.ne' (ha i).ne',
          Real.log_div (ha i).ne' hbar.ne']; ring
      rw [hlog]; exact Real.log_le_sub_one_of_pos (div_pos (ha i) hbar)
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hsum : ∑ i : ι, a i = (Fintype.card ι : ℝ) * bar := by
      dsimp only [bar]; rw [mul_inv_cancel_left₀ hcard.ne']
    rw [hsum, mul_div_cancel_right₀ _ hbar.ne', sub_self]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sub_nonpos] at hdiff
  calc
    Real.log (p / bar) =
        (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * Real.log (p / bar)) := by
      rw [inv_mul_cancel_left₀ hcard.ne']
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Real.log (p / a i) :=
      mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hcard.le)

private lemma leaveOneOut_succ_eq_succAbove_bridge {α : Type*} {n : ℕ} (z : Fin (n + 1) → α)
    (t : Fin (n + 1)) (i : Fin n) :
    leaveOneOut z t i = z (t.succAbove i) := by
  rw [leaveOneOut_apply]; congr 1; ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl

private lemma perm_sum_leaveOneOut_eq_bridge {m n : ℕ} (y : Fin (n + 2) → Fin m)
    (F : Fin m → (Fin (n + 1) → Unit × Fin m) → ℝ) (t : Fin (n + 2)) :
    (∑ σ : Equiv.Perm (Fin (n + 2)),
      F (y (σ t)) (leaveOneOut (pairedSeq (fun _ ↦ ()) (y ∘ σ)) t)) =
    ∑ s : Fin (n + 2), ∑ τ : Equiv.Perm (Fin (n + 1)),
      F (y s) (fun i ↦ ((), leaveOneOut y s (τ i))) := by
  let πt : Equiv.Perm (Fin (n + 2)) := Equiv.Perm.decomposeFin'Symm t 1
  let φt : Fin (n + 2) × Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin (n + 2)) :=
    Equiv.Perm.decomposeFin'.symm.trans (Equiv.mulRight πt.symm)
  rw [← Equiv.sum_comp φt, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  have hπ0 : πt.symm t = 0 := by simp [πt]
  have hσt : φt (s, τ) t = s := by
    change (Equiv.Perm.decomposeFin'Symm s τ * πt.symm) t = s
    simp [Equiv.Perm.mul_apply, hπ0, Equiv.Perm.decomposeFin'Symm_zero]
  have hloo_eq : leaveOneOut (pairedSeq (fun _ ↦ ()) (y ∘ φt (s, τ))) t =
      fun i ↦ ((), leaveOneOut y s (τ i)) := funext fun i ↦ by
    rw [leaveOneOut_succ_eq_succAbove_bridge, pairedSeq_apply, leaveOneOut_succ_eq_succAbove_bridge]
    simp only [Function.comp_apply]
    have hπsucc : πt.symm (t.succAbove i) = i.succ := by
      simpa [πt] using Equiv.Perm.decomposeFin'Symm_symm_succAbove t 1 i
    change ((), y ((Equiv.Perm.decomposeFin'Symm s τ * πt.symm) (t.succAbove i))) =
      ((), y (s.succAbove (τ i)))
    simp [Equiv.Perm.mul_apply, hπsucc, Equiv.Perm.decomposeFin'Symm_succ]
  change F (y (φt (s, τ) t)) (leaveOneOut (pairedSeq (fun _ ↦ ()) (y ∘ φt (s, τ))) t) = _
  rw [hσt, hloo_eq]

private lemma weights_pos_of_seq_worstRegret_ne_top_bridge {m k : ℕ} (hm : 1 ≤ m)
    {Q : LooLearner (k + 1) Unit (Fin m)}
    (hQtop : worstCaseLooRegret (fun _ : Fin (k + 1) ↦ ()) (multinomialClass m) Q ≠ ⊤)
    (u : Fin k → Fin m) (j : Fin m) :
    0 < (Q () (fun i ↦ ((), u i))).weights j := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  by_contra hle
  have h0 : (Q () (fun i ↦ ((), u i))).weights j = 0 :=
    le_antisymm (not_lt.mp hle) ((Q () (fun i ↦ ((), u i))).weights_nonneg j)
  let y₀ : Fin (k + 1) → Fin m := Fin.cons j u
  have hloo0 : leaveOneOut (pairedSeq (fun _ : Fin (k + 1) ↦ ()) y₀) 0 = fun i ↦ ((), u i) :=
    funext fun i ↦ by
      rw [leaveOneOut_succ_eq_succAbove_bridge, pairedSeq_apply, Fin.succAbove_zero]; simp [y₀]
  have hunif_pos : ∀ t : Fin (k + 1), 0 < (uniformSimplex (Fin m)).weights (y₀ t) :=
    fun _ ↦ by simp [Nat.cast_pos.mpr hm]
  have hq0 : (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y₀) 0)).weights (y₀ 0) = 0 := by
    rw [hloo0]; simpa [y₀] using h0
  have htop_hyp := hypLooRegret_eq_top_of_q_zero (Nat.succ_ne_zero k) (fun _ ↦ ()) y₀
    (fun _ ↦ uniformSimplex (Fin m)) Q hunif_pos ⟨0, hq0⟩
  have htop_loo : looRegret (fun _ : Fin (k + 1) ↦ ()) y₀ (multinomialClass m) Q = ⊤ := by
    rw [looRegret_def, eq_top_iff, ← htop_hyp]
    exact le_sSup ⟨fun _ ↦ uniformSimplex (Fin m),
      mem_multinomialClass_iff.mpr ⟨uniformSimplex (Fin m), rfl⟩, rfl⟩
  exact hQtop (eq_top_iff.mpr (htop_loo ▸ worstCaseLooRegret_def _ _ _ ▸
    le_iSup (fun y ↦ looRegret (fun _ : Fin (k + 1) ↦ ()) y (multinomialClass m) Q) y₀))

private lemma seq_sum_eq_countRegretReal_bridge {m N : ℕ} (hN : 1 ≤ N) (y : Fin N → Fin m)
    (q : MultinomialCountLearner m N) :
    (N : ℝ)⁻¹ * ∑ t : Fin N,
      Real.log ((empiricalSimplexBridge hN (empiricalCounts y)).weights (y t) /
        (countLearnerToLoo q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t)).weights (y t)) =
      countRegretRealBridge (empiricalCounts y) q := by
  rw [countRegretRealBridge, ← Finset.sum_fiberwise_of_maps_to (g := y) (t := Finset.univ)
    (fun t _ ↦ Finset.mem_univ (y t)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · have hcongr : ∑ t ∈ Finset.univ with y t = j,
          Real.log ((empiricalSimplexBridge hN (empiricalCounts y)).weights (y t) /
            (countLearnerToLoo q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t)).weights (y t)) =
        ∑ _t ∈ Finset.univ with y _t = j,
          Real.log ((((empiricalCounts y).1 j : ℝ) / (N : ℝ)) /
            (q (subUnitCount (empiricalCounts y) j hj)).weights j) :=
      Finset.sum_congr rfl fun t ht ↦ by
        have hyt : y t = j := (Finset.mem_filter.mp ht).2
        have h2 : (fun i : Fin (N - 1) ↦ (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t i).2) =
            leaveOneOut y t := funext fun i ↦ by simp
        rw [countLearnerToLoo_apply, h2, empiricalCounts_leaveOneOut]
        subst hyt
        rw [empiricalSimplexBridge, mkStdSimplex_weights_apply]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← empiricalCounts_apply y j]; ring
  · have hemp : ({t : Fin N | y t = j} : Finset (Fin N)) = ∅ := by
      rw [← Finset.card_eq_zero, ← empiricalCounts_apply y j]; exact Nat.eq_zero_of_not_pos hj
    simp [hemp]

private lemma looRegret_eq_minimax_of_seq_optimal {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Q : LooLearner N Unit (Fin m)}
    (hQ : IsMinimaxLooOptimal (fun _ ↦ ()) (multinomialClass m) Q)
    (y : Fin N → Fin m) :
    looRegret (fun _ ↦ ()) y (multinomialClass m) Q = multinomialMinimaxRegret m N := by
  have hQ_worst : worstCaseLooRegret (fun _ ↦ ()) (multinomialClass m) Q =
      multinomialMinimaxRegret m N :=
    (isMinimaxLooOptimal_iff _ _ _).mp hQ |>.trans (minimaxLooRegret_multinomialClass hm hN)
  have hQtop : worstCaseLooRegret (fun _ ↦ ()) (multinomialClass m) Q ≠ ⊤ :=
    ne_of_lt (hQ_worst ▸ (multinomialMinimaxRegret_le_log hm hN).trans_lt (EReal.coe_lt_top _))
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  have hQ_pos := weights_pos_of_seq_worstRegret_ne_top_bridge hm hQtop
  let avgQ : (Fin k → Fin m) → StdSimplex ℝ (Fin m) := fun u ↦
    avgStdSimplexBridge (fun τ : Equiv.Perm (Fin k) ↦ Q () (fun i ↦ ((), u (τ i))))
  have havgQ_perm : ∀ {u₁ u₂ : Fin k → Fin m},
      empiricalCounts u₁ = empiricalCounts u₂ → avgQ u₁ = avgQ u₂ := fun {u₁ u₂} heq ↦ by
    obtain ⟨τ₀, rfl⟩ := exists_perm_of_empiricalCounts_eq_bridge heq
    ext j; rw [avgStdSimplexBridge_weights_apply, avgStdSimplexBridge_weights_apply]; congr 1
    exact (Equiv.sum_comp (Equiv.mulLeft τ₀)
      (fun τ : Equiv.Perm (Fin k) ↦ (Q () (fun i ↦ ((), u₁ (τ i)))).weights j)).symm
  let rep : EmpiricalCountVec m k → (Fin k → Fin m) := fun e ↦
    (empiricalCounts_surjective hm e).choose
  let qSym : MultinomialCountLearner m (k + 1) := fun e ↦ avgQ (rep e)
  have hqSym_eq : ∀ u : Fin k → Fin m, qSym (empiricalCounts u) = avgQ u := fun u ↦
    havgQ_perm (empiricalCounts_surjective hm (empiricalCounts u)).choose_spec
  have hqSym_pos : ∀ (e : EmpiricalCountVec m k) (j : Fin m), 0 < (qSym e).weights j :=
    fun e j ↦ by
      change 0 < (avgQ (rep e)).weights j; rw [avgStdSimplexBridge_weights_apply]
      exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
        (Finset.sum_pos (fun τ _ ↦ hQ_pos (rep e ∘ τ) j) univ_nonempty)
  let R : ℝ := multinomialMinimaxRegretReal m (k + 1)
  have hR_coe : (R : EReal) = multinomialMinimaxRegret m (k + 1) :=
    coe_multinomialMinimaxRegretReal hm hN
  let seqScore : (Fin (k + 1) → Fin m) → Equiv.Perm (Fin (k + 1)) → ℝ := fun z σ ↦
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (k + 1),
      Real.log ((empiricalSimplexBridge hN (empiricalCounts z)).weights (z (σ t)) /
        (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) (z ∘ σ)) t)).weights (z (σ t)))
  have hσ_le : ∀ (z : Fin (k + 1) → Fin m) (σ : Equiv.Perm (Fin (k + 1))),
      seqScore z σ ≤ R := fun z σ ↦ by
    set θz := empiricalSimplexBridge hN (empiricalCounts z)
    have hθ_pos : ∀ t : Fin (k + 1), 0 < θz.weights (z (σ t)) := fun t ↦
      empiricalSimplexBridge_pos_at hN z (σ t)
    have hQ_seq_pos : ∀ t : Fin (k + 1),
        0 < (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) (z ∘ σ)) t)).weights (z (σ t)) :=
      fun t ↦ by
        have hrew : leaveOneOut (pairedSeq (fun _ ↦ ()) (z ∘ σ)) t =
            fun i ↦ ((), leaveOneOut (z ∘ σ) t i) := funext fun i ↦ by simp
        rw [hrew]; exact hQ_pos (leaveOneOut (z ∘ σ) t) (z (σ t))
    have hhyp_eq := hypLooRegret_eq_toEReal_bridge hN0 (fun _ : Fin (k + 1) ↦ ()) (z ∘ σ)
      (fun _ ↦ θz) Q hθ_pos hQ_seq_pos
    dsimp only [Function.comp_apply] at hhyp_eq
    have hle_R : Real.toEReal (seqScore z σ) ≤ (R : EReal) := by
      have h1 : hypLooRegret (fun _ : Fin (k + 1) ↦ ()) (z ∘ σ) (fun _ ↦ θz) Q ≤
          looRegret (fun _ : Fin (k + 1) ↦ ()) (z ∘ σ) (multinomialClass m) Q := by
        rw [looRegret_def]
        exact le_sSup ⟨(fun _ : Unit ↦ θz), mem_multinomialClass_iff.mpr ⟨θz, rfl⟩, rfl⟩
      rw [hR_coe, ← hQ_worst, ← hhyp_eq, worstCaseLooRegret_def]
      exact h1.trans (le_iSup
        (fun y' ↦ looRegret (fun _ : Fin (k + 1) ↦ ()) y' (multinomialClass m) Q) (z ∘ σ))
    exact EReal.coe_le_coe_iff.mp hle_R
  have havg_bound : ∀ z : Fin (k + 1) → Fin m,
      countRegretRealBridge (empiricalCounts z) qSym ≤
        (Fintype.card (Equiv.Perm (Fin (k + 1))) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (k + 1)), seqScore z σ := fun z ↦ by
    rw [← seq_sum_eq_countRegretReal_bridge hN z qSym]
    have hrew_avg : ∑ s : Fin (k + 1),
          Real.log ((empiricalSimplexBridge hN (empiricalCounts z)).weights (z s) /
            (countLearnerToLoo qSym () (leaveOneOut (pairedSeq (fun _ ↦ ()) z) s)).weights (z s)) =
        ∑ s : Fin (k + 1),
          Real.log ((empiricalSimplexBridge hN (empiricalCounts z)).weights (z s) /
            (avgQ (leaveOneOut z s)).weights (z s)) :=
      Finset.sum_congr rfl fun s _ ↦ by
        have h2 : (fun i : Fin (k + 1 - 1) ↦ (leaveOneOut (pairedSeq (fun _ ↦ ()) z) s i).2) =
            leaveOneOut z s := funext fun i ↦ by simp
        rw [countLearnerToLoo_apply, h2, hqSym_eq]
    rw [hrew_avg]
    cases k with
    | zero =>
      have hcard1 : Fintype.card (Equiv.Perm (Fin (0 + 1))) = 1 := by simp
      have huniv1 : (Finset.univ : Finset (Equiv.Perm (Fin (0 + 1)))) = {1} := by
        ext σ
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Equiv.ext fun x : Fin (0 + 1) ↦ Fin.ext (by
          have h1 := (σ x).2
          have h2 := x.2
          omega)
      rw [hcard1, huniv1, Finset.sum_singleton]
      simp only [Nat.cast_one, inv_one, one_mul, seqScore]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
      have havg1 : (avgQ (leaveOneOut z t)).weights (z t) =
          (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) z) t)).weights (z t) := by
        rw [avgStdSimplexBridge_weights_apply]
        have hcard0 : Fintype.card (Equiv.Perm (Fin 0)) = 1 := by simp
        have huniv0 : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
          ext τ; simp [Subsingleton.elim τ 1]
        rw [hcard0, huniv0, Finset.sum_singleton]
        simp only [Nat.cast_one, inv_one, one_mul]
        exact congrArg (fun f ↦ (Q () f).weights (z t)) (funext fun i ↦ Fin.elim0 i)
      exact le_of_eq (congrArg (fun w ↦
        Real.log ((empiricalSimplexBridge hN (empiricalCounts z)).weights (z t) / w)) havg1)
    | succ n =>
      have hjensen : ∀ s : Fin (n + 2),
          Real.log ((empiricalSimplexBridge hN (empiricalCounts z)).weights (z s) /
              (avgQ (leaveOneOut z s)).weights (z s)) ≤
            (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)⁻¹ *
              ∑ τ : Equiv.Perm (Fin (n + 1)),
                Real.log ((empiricalSimplexBridge hN (empiricalCounts z)).weights (z s) /
                  (Q () (fun i ↦ ((), leaveOneOut z s (τ i)))).weights (z s)) := fun s ↦ by
        rw [avgStdSimplexBridge_weights_apply]
        exact log_div_avg_le_avg_log_div_bridge (empiricalSimplexBridge_pos_at hN z s)
          (fun τ ↦ hQ_pos (leaveOneOut z s ∘ τ) (z s))
      have hcard_perm : (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℝ) =
          ((n + 2 : ℕ) : ℝ) * (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) := by
        rw [Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
          Nat.factorial_succ, Nat.cast_mul]
      have hperm_t : ∀ t : Fin (n + 2),
          (∑ σ : Equiv.Perm (Fin (n + 2)),
            Real.log ((empiricalSimplexBridge hN (empiricalCounts z)).weights (z (σ t)) /
              (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) (z ∘ σ)) t)).weights (z (σ t)))) =
          ∑ s : Fin (n + 2), ∑ τ : Equiv.Perm (Fin (n + 1)),
            Real.log ((empiricalSimplexBridge hN (empiricalCounts z)).weights (z s) /
              (Q () (fun i ↦ ((), leaveOneOut z s (τ i)))).weights (z s)) := fun t ↦
        perm_sum_leaveOneOut_eq_bridge z
          (fun a w ↦ Real.log ((empiricalSimplexBridge hN (empiricalCounts z)).weights a /
            (Q () w).weights a)) t
      calc
        ((n + 2 : ℕ) : ℝ)⁻¹ * ∑ s : Fin (n + 2),
            Real.log ((empiricalSimplexBridge hN (empiricalCounts z)).weights (z s) /
              (avgQ (leaveOneOut z s)).weights (z s))
          ≤ ((n + 2 : ℕ) : ℝ)⁻¹ * ∑ s : Fin (n + 2),
              (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)⁻¹ *
                ∑ τ : Equiv.Perm (Fin (n + 1)),
                  Real.log ((empiricalSimplexBridge hN (empiricalCounts z)).weights (z s) /
                    (Q () (fun i ↦ ((), leaveOneOut z s (τ i)))).weights (z s)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hjensen s)
              (inv_nonneg.mpr hN_pos.le)
        _ = (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℝ)⁻¹ *
              ∑ σ : Equiv.Perm (Fin (n + 2)), seqScore z σ := by
            dsimp only [seqScore]
            symm
            rw [← Finset.mul_sum, Finset.sum_comm]
            simp_rw [hperm_t]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum, hcard_perm, mul_inv]
            have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := hN_pos.ne'
            field_simp [hn2]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (k + 1))) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hqSym_opt : multinomialWorstRegret m (k + 1) qSym = multinomialMinimaxRegret m (k + 1) := by
    refine le_antisymm ?_ (by rw [multinomialMinimaxRegret_def]; exact iInf_le _ qSym)
    rw [← hR_coe, multinomialWorstRegret_def, iSup_le_iff]; intro v
    obtain ⟨z, rfl⟩ := empiricalCounts_surjective hm v
    rw [multinomialLooRegret_eq_toEReal_bridge hN0 (empiricalCounts z) qSym
      (fun j _ ↦ hqSym_pos _ j), EReal.coe_le_coe_iff]
    calc countRegretRealBridge (empiricalCounts z) qSym
        ≤ (Fintype.card (Equiv.Perm (Fin (k + 1))) : ℝ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin (k + 1)), seqScore z σ := havg_bound z
      _ ≤ (Fintype.card (Equiv.Perm (Fin (k + 1))) : ℝ)⁻¹ *
            ∑ _σ : Equiv.Perm (Fin (k + 1)), R :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hσ_le z σ)
            (inv_nonneg.mpr hcard_pos.le)
      _ = R := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']
  have hy_eq_R : countRegretRealBridge (empiricalCounts y) qSym = R := by
    have h1 := multinomialLooRegret_eq_minimax_of_optimal hm hN hqSym_opt (empiricalCounts y)
    rw [multinomialLooRegret_eq_toEReal_bridge hN0 (empiricalCounts y) qSym
      (fun j _ ↦ hqSym_pos _ j), ← hR_coe, EReal.coe_eq_coe_iff] at h1
    exact h1
  have hsum_eq : ∑ σ : Equiv.Perm (Fin (k + 1)), seqScore y σ =
      ∑ _σ : Equiv.Perm (Fin (k + 1)), R := by
    refine le_antisymm (Finset.sum_le_sum fun σ _ ↦ hσ_le y σ) ?_
    have havg := (le_inv_mul_iff₀ hcard_pos).mp (hy_eq_R.symm.le.trans (havg_bound y))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact havg
  have h1_eq_R : seqScore y 1 = R := by
    have hall := (Finset.sum_eq_sum_iff_of_le (fun σ _ ↦ hσ_le y σ)).mp hsum_eq
    exact hall 1 (Finset.mem_univ 1)
  set θy := empiricalSimplexBridge hN (empiricalCounts y)
  have hθy_pos : ∀ t : Fin (k + 1), 0 < θy.weights (y t) := empiricalSimplexBridge_pos_at hN y
  have hQy_pos : ∀ t : Fin (k + 1),
      0 < (Q () (leaveOneOut (pairedSeq (fun _ ↦ ()) y) t)).weights (y t) := fun t ↦ by
    have hrew : leaveOneOut (pairedSeq (fun _ ↦ ()) y) t =
        fun i ↦ ((), leaveOneOut y t i) := funext fun i ↦ by simp
    rw [hrew]; exact hQ_pos (leaveOneOut y t) (y t)
  have hhyp_y : hypLooRegret (fun _ : Fin (k + 1) ↦ ()) y (fun _ ↦ θy) Q = (R : EReal) := by
    rw [hypLooRegret_eq_toEReal_bridge hN0 (fun _ : Fin (k + 1) ↦ ()) y (fun _ ↦ θy) Q
      hθy_pos hQy_pos]
    exact congrArg Real.toEReal h1_eq_R
  refine le_antisymm ?_ ?_
  · rw [← hQ_worst, worstCaseLooRegret_def]
    exact le_iSup (fun y' ↦ looRegret (fun _ : Fin (k + 1) ↦ ()) y' (multinomialClass m) Q) y
  · rw [← hR_coe, ← hhyp_y, looRegret_def]
    exact le_sSup ⟨fun _ ↦ θy, mem_multinomialClass_iff.mpr ⟨θy, rfl⟩, rfl⟩

/-- **Theorem 1 (existence)**: for every alphabet size $m \ge 1$ and sample length $N \ge 1$,
there exists a sequence-level minimax-optimal leave-one-out learner for `multinomialClass m`. -/
theorem exists_isMinimaxLooOptimal_multinomialClass {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ∃ Q : LooLearner N Unit (Fin m),
      IsMinimaxLooOptimal (fun _ ↦ ()) (multinomialClass m) Q := by
  obtain ⟨q, hq⟩ := exists_minimax_multinomialCountLearner hm hN
  refine ⟨countLearnerToLoo q, ?_⟩
  rw [isMinimaxLooOptimal_iff, worstCaseLooRegret_countLearnerToLoo hm hN q, hq,
    minimaxLooRegret_multinomialClass hm hN]

/-- **Theorem 1 (sequence equalizer)**: every sequence-level minimax-optimal leave-one-out
learner for `multinomialClass m` is an equalizer, inducing identical leave-one-out regret across
all outcome sequences $y_1, y_2 : \mathrm{Fin}\,N \to \mathrm{Fin}\,m$. -/
theorem seq_minimax_is_equalizer_multinomial {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Q : LooLearner N Unit (Fin m)}
    (hQ : IsMinimaxLooOptimal (fun _ ↦ ()) (multinomialClass m) Q)
    (y₁ y₂ : Fin N → Fin m) :
    looRegret (fun _ ↦ ()) y₁ (multinomialClass m) Q =
      looRegret (fun _ ↦ ()) y₂ (multinomialClass m) Q :=
  (looRegret_eq_minimax_of_seq_optimal hm hN hQ y₁).trans
    (looRegret_eq_minimax_of_seq_optimal hm hN hQ y₂).symm

/-- Equality between real-valued sequence minimax leave-one-out regret over `multinomialClass m`
and the count-based minimax regret `multinomialMinimaxRegretReal m N`. -/
theorem minimaxLooRegretReal_multinomialClass_eq {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    minimaxLooRegretReal (fun _ : Fin N ↦ ()) (multinomialClass m) =
      multinomialMinimaxRegretReal m N := by
  rw [minimaxLooRegretReal_def, multinomialMinimaxRegretReal_def,
    minimaxLooRegret_multinomialClass hm hN]

/-- **Theorem 2 (sequence lower bound)**: the positive shortfall of sequence-level minimax
leave-one-out regret over `multinomialClass m` below $\frac{m - 1}{N}$ is $o(1 / N)$ as
$N \to \infty$. -/
theorem minimaxLooRegretReal_multinomialClass_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    (fun N : ℕ ↦ max 0 (((m : ℝ) - 1) / (N : ℝ) -
      minimaxLooRegretReal (fun _ : Fin N ↦ ()) (multinomialClass m)))
      =o[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  refine (multinomial_minimax_regret_lower_bound hm).congr' ?_ EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [minimaxLooRegretReal_multinomialClass_eq hm hN]

/-- **Theorem 2 (sequence first-order rate)**: sequence-level minimax leave-one-out regret over
`multinomialClass m` satisfies $R^*_{\mathrm{loo}} = \frac{m - 1}{N} + o(1 / N)$ as
$N \to \infty$. -/
theorem minimaxLooRegretReal_multinomialClass_first_order {m : ℕ} (hm : 1 ≤ m) :
    (fun N : ℕ ↦ minimaxLooRegretReal (fun _ : Fin N ↦ ()) (multinomialClass m) -
      ((m : ℝ) - 1) / (N : ℝ))
      =o[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  refine (multinomial_minimax_regret_first_order hm).congr' ?_ EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [minimaxLooRegretReal_multinomialClass_eq hm hN]

/-- **Theorem 3 (non-degenerate full-support witness)**: for binary alphabet $m = 2$, the balanced
empirical count sequence $\vec{v}_N = (\lfloor N/2 \rfloor, N - \lfloor N/2 \rfloor)$ has full
support for all $N \ge 2$ and satisfies the second-order shrinkage asymptotic
$R_{\mathrm{loo}}(\vec{v}_N, q_{\mathrm{add\text{-}1}}) = \frac{1}{N} - \frac{1}{2(N-1)^2} +
o(1 / N^2)$. -/
theorem exists_nontrivial_multinomial_full_support_witness :
    ∃ v : ∀ N : ℕ, EmpiricalCountVec 2 N,
      (∀ᶠ N in Filter.atTop, ∀ j : Fin 2, 1 ≤ (v N).1 j) ∧
      (fun N : ℕ ↦
        (if hN : 2 + 1 ≤ N then
          (multinomialLooRegret (v N) (modifiedAddOneLearner (by decide : 1 ≤ 2) hN)).toReal
        else 0) - (1 / (N : ℝ) - 1 / (2 * ((N - 1 : ℕ) : ℝ) ^ 2)))
        =o[Filter.atTop] (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) ^ 2)) := by
  let v : ∀ N : ℕ, EmpiricalCountVec 2 N := fun N ↦
    ⟨fun j : Fin 2 ↦ if j = 0 then N / 2 else N - N / 2, by rw [Fin.sum_univ_two]; simp; omega⟩
  have hsupp : ∀ᶠ N in Filter.atTop, ∀ j : Fin 2, 1 ≤ (v N).1 j := by
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN j
    fin_cases j <;> dsimp [v] <;> omega
  refine ⟨v, hsupp, ?_⟩
  convert modifiedAddOne_regret_full_support (by decide : 1 ≤ 2) v hsupp using 2
  norm_num

/-! ### 2. Gibbs Non-Negativity, Monotonicity, Subclass Theorem 9, and $d = 1$ Witness -/

private def insertNthEquiv {n : ℕ} {Y : Type*} (t : Fin (n + 1)) :
    Y × (Fin n → Y) ≃ (Fin (n + 1) → Y) where
  toFun p := Fin.insertNth t p.1 p.2
  invFun y := (y t, fun i : Fin n ↦ y (t.succAbove i))
  left_inv p := Prod.ext (Fin.insertNth_apply_same (α := fun _ ↦ Y) t p.1 p.2)
    (funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ Y) t p.1 p.2 i)
  right_inv y := funext fun s ↦ by
    by_cases hst : s = t
    · subst hst; exact Fin.insertNth_apply_same (α := fun _ ↦ Y) _ _ _
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hst
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Y) _ _ _ _

@[simp]
private lemma insertNthEquiv_apply {n : ℕ} {Y : Type*} (t : Fin (n + 1)) (b : Y)
    (u : Fin n → Y) : insertNthEquiv t (b, u) = Fin.insertNth t b u := rfl

private lemma leaveOneOut_pairedSeq_insertNth {n : ℕ} {X Y : Type*} (x : Fin (n + 1) → X)
    (t : Fin (n + 1)) (b : Y) (u : Fin n → Y) :
    leaveOneOut (pairedSeq x (Fin.insertNth t b u)) t =
      fun i : Fin n ↦ (x (t.succAbove i), u i) := by
  ext i <;>
    simp only [leaveOneOut_succ_eq_succAbove_bridge, pairedSeq_apply, Fin.insertNth_apply_succAbove]

private lemma gibbs_weighted_sum_nonneg {n : ℕ} {X Y : Type*} [Fintype Y]
    (x : Fin (n + 1) → X) (θ : CondHypothesis X Y) (q : LooLearner (n + 1) X Y)
    (hq : ∀ y : Fin (n + 1) → Y, 0 < (∏ t : Fin (n + 1), (θ (x t)).weights (y t)) →
      ∀ t : Fin (n + 1), 0 < (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) :
    0 ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin (n + 1) → Y ↦
        0 < ∏ t : Fin (n + 1), (θ (x t)).weights (y t)),
      (∏ t : Fin (n + 1), (θ (x t)).weights (y t)) *
        (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (n + 1),
          Real.log ((θ (x t)).weights (y t) /
            (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t))) := by
  let p : Fin (n + 1) → Y → ℝ := fun t b ↦ (θ (x t)).weights b
  let P : (Fin (n + 1) → Y) → ℝ := fun y ↦ ∏ t : Fin (n + 1), p t (y t)
  let S : Finset (Fin (n + 1) → Y) := Finset.univ.filter fun y ↦ 0 < P y
  have hrew : (∑ y ∈ S, P y * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (n + 1),
        Real.log (p t (y t) / (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)))) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (n + 1), ∑ y ∈ S,
        P y * Real.log (p t (y t) / (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) := by
    calc ∑ y ∈ S, P y * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (n + 1),
            Real.log (p t (y t) / (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)))
        = ∑ y ∈ S, ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (n + 1),
            P y * Real.log (p t (y t) / (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [← mul_assoc, mul_comm (P y), mul_assoc, Finset.mul_sum]
      _ = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (n + 1), ∑ y ∈ S,
            P y * Real.log (p t (y t) / (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t))
              := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hrew]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)
  let P_minus : (Fin n → Y) → ℝ := fun u ↦ ∏ i : Fin n, p (t.succAbove i) (u i)
  let q_u : (Fin n → Y) → StdSimplex ℝ Y := fun u ↦
    q (x t) (fun i : Fin n ↦ (x (t.succAbove i), u i))
  have hP_split : ∀ (b : Y) (u : Fin n → Y),
      P (insertNthEquiv t (b, u)) = p t b * P_minus u := fun b u ↦ by
    dsimp only [P, P_minus, insertNthEquiv, Equiv.coe_fn_mk]
    have hprod := Fin.prod_univ_succAbove
      (fun s : Fin (n + 1) ↦ p s (Fin.insertNth (α := fun _ ↦ Y) t b u s)) t
    rw [Fin.insertNth_apply_same (α := fun _ ↦ Y)] at hprod
    refine hprod.trans (congrArg (p t b * ·) ?_)
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.insertNth_apply_succAbove]
  have hP_pos_iff : ∀ (b : Y) (u : Fin n → Y),
      0 < P (insertNthEquiv t (b, u)) ↔ 0 < p t b ∧ 0 < P_minus u := fun b u ↦ by
    rw [hP_split]
    have hpb_nn : 0 ≤ p t b := (θ (x t)).weights_nonneg b
    have hPu_nn : 0 ≤ P_minus u :=
      Finset.prod_nonneg fun i _ ↦ (θ (x (t.succAbove i))).weights_nonneg (u i)
    refine ⟨fun hmul ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ mul_pos h1 h2⟩
    · by_contra hle
      have h0 : p t b = 0 := le_antisymm (not_lt.mp hle) hpb_nn
      rw [h0, zero_mul] at hmul; exact lt_irrefl 0 hmul
    · by_contra hle
      have h0 : P_minus u = 0 := le_antisymm (not_lt.mp hle) hPu_nn
      rw [h0, mul_zero] at hmul; exact lt_irrefl 0 hmul
  have hbij : (∑ y ∈ S,
        P y * Real.log (p t (y t) / (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t))) =
      ∑ u : Fin n → Y, if hPu : 0 < P_minus u then
        P_minus u * ∑ b ∈ Finset.univ.filter (fun b : Y ↦ 0 < p t b),
          p t b * Real.log (p t b / (q_u u).weights b) else 0 := by
    rw [Finset.sum_filter, ← Equiv.sum_comp (insertNthEquiv t), Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hPu : 0 < P_minus u
    · simp only [hPu, ↓reduceDIte, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [hP_pos_iff]
      by_cases hpb : 0 < p t b
      · simp only [hpb, hPu, and_self, ↓reduceIte]
        rw [hP_split]
        simp only [insertNthEquiv_apply, Fin.insertNth_apply_same, leaveOneOut_pairedSeq_insertNth]
        change (p t b * P_minus u) * Real.log (p t b / (q_u u).weights b) = _
        ring
      · simp [hpb]
    · simp only [hPu, ↓reduceDIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp only [hP_pos_iff, hPu, and_false, ↓reduceIte]
  rw [hbij]
  refine Finset.sum_nonneg fun u _ ↦ ?_
  split_ifs with hPu
  · refine mul_nonneg hPu.le ?_
    let Sb : Finset Y := Finset.univ.filter (fun b : Y ↦ 0 < p t b)
    have hgibbs : ∑ b ∈ Sb, (p t b - (q_u u).weights b) ≤
        ∑ b ∈ Sb, p t b * Real.log (p t b / (q_u u).weights b) := by
      refine Finset.sum_le_sum fun b hb ↦ ?_
      have hpb : 0 < p t b := (Finset.mem_filter.mp hb).2
      have hPy : 0 < P (insertNthEquiv t (b, u)) := (hP_pos_iff b u).mpr ⟨hpb, hPu⟩
      have hqb : 0 < (q_u u).weights b := by
        have h1 := hq (insertNthEquiv t (b, u)) hPy t
        simp only [insertNthEquiv_apply, leaveOneOut_pairedSeq_insertNth,
          Fin.insertNth_apply_same] at h1
        exact h1
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqb hpb)
      have hlog_inv : Real.log ((q_u u).weights b / p t b) =
          -Real.log (p t b / (q_u u).weights b) := by
        rw [Real.log_div hqb.ne' hpb.ne', Real.log_div hpb.ne' hqb.ne']; ring
      rw [hlog_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (q_u u).weights b / p t b ≤
        Real.log (p t b / (q_u u).weights b)) hpb.le
      have hid : p t b * (1 - (q_u u).weights b / p t b) = p t b - (q_u u).weights b := by
        field_simp [hpb.ne']
      linarith
    have hp_tot : ∑ b ∈ Sb, p t b = 1 := by
      have hfull : ∑ b : Y, p t b = 1 := (θ (x t)).total_of_fintype
      refine (Finset.sum_subset (Finset.subset_univ Sb) fun b _ hb ↦ ?_).trans hfull
      have hnot : ¬ 0 < p t b := fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
      exact le_antisymm (not_lt.mp hnot) ((θ (x t)).weights_nonneg b)
    have hq_le : ∑ b ∈ Sb, (q_u u).weights b ≤ 1 := by
      calc ∑ b ∈ Sb, (q_u u).weights b
          ≤ ∑ b : Y, (q_u u).weights b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sb)
              fun b _ _ ↦ (q_u u).weights_nonneg b
        _ = 1 := (q_u u).total_of_fintype
    have hsub_nn : 0 ≤ ∑ b ∈ Sb, (p t b - (q_u u).weights b) := by
      rw [Finset.sum_sub_distrib, hp_tot]; linarith
    exact hsub_nn.trans hgibbs
  · exact le_rfl

/-- **Gibbs non-negativity of minimax leave-one-out regret**: for every nonempty hypothesis class
$\Theta$ and sample length $N \ge 1$, the minimax leave-one-out regret `minimaxLooRegret x Θ` is
at least $0$ in `EReal`. -/
theorem minimaxLooRegret_nonneg_of_nonempty {N : ℕ} {X Y : Type*} [Finite Y]
    (hN : 1 ≤ N) (x : Fin N → X) {Θ : Set (CondHypothesis X Y)} (hΘ : Θ.Nonempty) :
    (0 : EReal) ≤ minimaxLooRegret x Θ := by
  cases nonempty_fintype Y
  obtain ⟨θ, hθ⟩ := hΘ
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
  have hN0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  rw [minimaxLooRegret_def]; refine le_iInf fun q ↦ ?_
  suffices hex : ∃ y : Fin (n + 1) → Y, (0 : EReal) ≤ hypLooRegret x y θ q by
    obtain ⟨y, hy⟩ := hex
    rw [worstCaseLooRegret_def]
    refine hy.trans (le_trans ?_ (le_iSup (fun y' ↦ looRegret x y' Θ q) y))
    rw [looRegret_def]
    exact le_sSup ⟨θ, hθ, rfl⟩
  let P : (Fin (n + 1) → Y) → ℝ := fun y ↦ ∏ t : Fin (n + 1), (θ (x t)).weights (y t)
  by_cases hq0 : ∃ y : Fin (n + 1) → Y,
      0 < P y ∧ ∃ t : Fin (n + 1), (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) = 0
  · obtain ⟨y, hPy, t₀, hqt₀⟩ := hq0
    have hθ_pos : ∀ t : Fin (n + 1), 0 < (θ (x t)).weights (y t) := fun t ↦ by
      by_contra hle
      have h0 : (θ (x t)).weights (y t) = 0 :=
        le_antisymm (not_lt.mp hle) ((θ (x t)).weights_nonneg (y t))
      have hP0 : P y = 0 := Finset.prod_eq_zero (Finset.mem_univ t) h0
      linarith
    refine ⟨y, ?_⟩
    rw [hypLooRegret_eq_top_of_q_zero hN0 x y θ q hθ_pos ⟨t₀, hqt₀⟩]
    exact le_top
  · push Not at hq0
    have hq_pos : ∀ y : Fin (n + 1) → Y, 0 < P y →
        ∀ t : Fin (n + 1), 0 < (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) :=
      fun y hPy t ↦
        lt_of_le_of_ne ((q (x t) (leaveOneOut (pairedSeq x y) t)).weights_nonneg (y t))
          (hq0 y hPy t).symm
    let S : Finset (Fin (n + 1) → Y) := Finset.univ.filter fun y ↦ 0 < P y
    have hP_sum : ∑ y ∈ S, P y = 1 := by
      have hfull : ∑ y : Fin (n + 1) → Y, P y = 1 := by
        dsimp only [P]
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun t _ ↦ (θ (x t)).total_of_fintype
      refine (Finset.sum_subset (Finset.subset_univ S) fun y _ hy ↦ ?_).trans hfull
      have hnot : ¬ 0 < P y := fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
      exact le_antisymm (not_lt.mp hnot)
        (Finset.prod_nonneg fun t _ ↦ (θ (x t)).weights_nonneg (y t))
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hP_sum
    let R : (Fin (n + 1) → Y) → ℝ := fun y ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (n + 1),
      Real.log ((θ (x t)).weights (y t) /
        (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t))
    have hsum_nn : 0 ≤ ∑ y ∈ S, P y * R y := gibbs_weighted_sum_nonneg x θ q hq_pos
    have hex_y : ∃ y ∈ S, 0 ≤ R y := by
      by_contra! hall
      have hneg : ∑ y ∈ S, P y * R y < 0 :=
        Finset.sum_neg (fun y hy ↦ mul_neg_of_pos_of_neg ((Finset.mem_filter.mp hy).2) (hall y hy))
          hS_ne
      linarith
    obtain ⟨y, hyS, hyR⟩ := hex_y
    have hPy : 0 < P y := (Finset.mem_filter.mp hyS).2
    have hθ_pos : ∀ t : Fin (n + 1), 0 < (θ (x t)).weights (y t) := fun t ↦ by
      by_contra hle
      have h0 : (θ (x t)).weights (y t) = 0 :=
        le_antisymm (not_lt.mp hle) ((θ (x t)).weights_nonneg (y t))
      have hP0 : P y = 0 := Finset.prod_eq_zero (Finset.mem_univ t) h0
      linarith
    refine ⟨y, ?_⟩
    rw [hypLooRegret_eq_coe_of_pos hN0 x y θ q hθ_pos (hq_pos y hPy), ← EReal.coe_mul]
    exact EReal.coe_nonneg.mpr hyR

/-- **Monotonicity of real-valued minimax leave-one-out regret**: for any finite nonempty outcome
type $Y$, $N \ge 1$, and nonempty hypothesis classes $\Theta_1 \subseteq \Theta_2$,
`minimaxLooRegretReal x Θ₁ ≤ minimaxLooRegretReal x Θ₂`. -/
theorem minimaxLooRegretReal_mono {N : ℕ} {X Y : Type*} [Finite Y] [Nonempty Y]
    (hN : 1 ≤ N) (x : Fin N → X) {Θ₁ Θ₂ : Set (CondHypothesis X Y)}
    (hsub : Θ₁ ⊆ Θ₂) (hΘ₁ : Θ₁.Nonempty) :
    minimaxLooRegretReal x Θ₁ ≤ minimaxLooRegretReal x Θ₂ := by
  cases nonempty_fintype Y
  have hmono : minimaxLooRegret x Θ₁ ≤ minimaxLooRegret x Θ₂ := by
    rw [minimaxLooRegret_def, minimaxLooRegret_def]
    refine iInf_mono fun q ↦ ?_
    rw [worstCaseLooRegret_def, worstCaseLooRegret_def]
    refine iSup_mono fun y ↦ ?_
    rw [looRegret_def, looRegret_def]
    exact sSup_le_sSup (Set.image_mono hsub)
  have h0 := minimaxLooRegret_nonneg_of_nonempty hN x hΘ₁
  have htop := minimaxLooRegret_le_log_card hN x Θ₂
  rw [minimaxLooRegretReal_def, minimaxLooRegretReal_def]
  cases h1 : minimaxLooRegret x Θ₁ with
  | bot => simp [h1] at h0
  | top =>
      rw [h1] at hmono
      exact absurd (hmono.trans htop) (not_le_of_gt (EReal.coe_lt_top _))
  | coe r₁ =>
      cases h2 : minimaxLooRegret x Θ₂ with
      | bot =>
          have h := h0.trans hmono
          simp [h2] at h
      | top => simp [h2] at htop
      | coe r₂ =>
          rw [h1, h2, EReal.coe_le_coe_iff] at hmono
          exact hmono

/-- **Theorem 9 (general subclass form)**: for any nonempty subclass
$\Theta \subseteq \mathrm{twoGroupProbClass}(\mathcal{G})$ where $\mathcal{G}$ has
VC-dimension at most $d$, there exists $r(N) = o(\log N / N)$ such that
`minimaxLooRegretReal x Θ ≤ d * Real.log N / N + r N` for all $N \ge 2$ and injective
$x : \mathrm{Fin}\,N \to X$. -/
theorem probabilistic_twoGroup_subset_vcDim_regret_bound {X Y : Type*} [Finite Y] [Nonempty Y]
    (d : ℕ) {𝒢 : Set (Set X)} (hvc : ProbabilityTheory.HasVCDimLe 𝒢 d)
    {Θ : Set (CondHypothesis X Y)} (hΘ : Θ.Nonempty)
    (hsub : Θ ⊆ twoGroupProbClass (Y := Y) 𝒢) :
    ∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ x : Fin N → X, Function.Injective x →
        minimaxLooRegretReal x Θ ≤ (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) + r N := by
  obtain ⟨θ, hθ⟩ := hΘ
  obtain ⟨G, hG, _⟩ := mem_twoGroupProbClass_iff.mp (hsub hθ)
  obtain ⟨r, ho, hb⟩ := probabilistic_twoGroup_vcDim_regret_bound (Y := Y) d ⟨G, hG⟩ hvc
  refine ⟨r, ho, fun N hN x hx ↦ ?_⟩
  exact (minimaxLooRegretReal_mono (by omega : 1 ≤ N) x hsub ⟨θ, hθ⟩).trans (hb N hN x hx)

/-- **Non-degenerate $d = 1$ witness for Theorem 9**: the family `closedLeftHalfRays` of closed
left half-rays $(-\infty, t]$ on $\mathbb{R}$ is nonempty, has VC-dimension exactly $1$
(`HasVCDimLe 1` and `¬ HasVCDimLe 0`), and its ternary two-group probabilistic class
`twoGroupProbClass (Y := Fin 3) closedLeftHalfRays` satisfies
`minimaxLooRegretReal x Θ ≤ Real.log N / N + o(log N / N)` on injective feature sequences. -/
theorem exists_nontrivial_twoGroupProbClass_vcDim_one_witness :
    (ProbabilityTheory.closedLeftHalfRays : Set (Set ℝ)).Nonempty ∧
    ProbabilityTheory.HasVCDimLe ProbabilityTheory.closedLeftHalfRays 1 ∧
    ¬ ProbabilityTheory.HasVCDimLe ProbabilityTheory.closedLeftHalfRays 0 ∧
    (∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ x : Fin N → ℝ, Function.Injective x →
        minimaxLooRegretReal x
            (twoGroupProbClass (Y := Fin 3) ProbabilityTheory.closedLeftHalfRays) ≤
          Real.log (N : ℝ) / (N : ℝ) + r N) := by
  have hne : (ProbabilityTheory.closedLeftHalfRays : Set (Set ℝ)).Nonempty :=
    ⟨Set.Iic 0, ProbabilityTheory.mem_closedLeftHalfRays_iff.mpr ⟨0, rfl⟩⟩
  obtain ⟨r, ho, hb⟩ := probabilistic_twoGroup_vcDim_regret_bound (X := ℝ) (Y := Fin 3) 1 hne
    ProbabilityTheory.hasVCDimLe_closedLeftHalfRays_one
  refine ⟨hne, ProbabilityTheory.hasVCDimLe_closedLeftHalfRays_one,
    ProbabilityTheory.not_hasVCDimLe_closedLeftHalfRays_zero, r, ho, fun N hN x hx ↦ ?_⟩
  simpa using hb N hN x hx

end Papers.arxiv_2511_12718
