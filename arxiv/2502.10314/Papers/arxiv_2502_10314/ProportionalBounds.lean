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

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2502_10314.Defs
public import Papers.arxiv_2502_10314.Irrevocable

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interval Selection with Binary Predictions — Proportional-Weight Bounds & `LR`

Formalization of Lemma 4.5 (Garay et al. 1997, Algorithm 3 `LR`, `main.tex:413-427`),
Observation 4.6 (`main.tex:430-435`), Observation 4.7 (`main.tex:437-439`), Definition 4.8
(`main.tex:441-444`), and Lemma 4.9 (`main.tex:445-478`, including both the counterexample to the
unqualified non-greedy statement via `Naive` and the sharp repaired consistency lower bound under
bounded robustness or greediness) for Christodoulos Karavasilis, *Interval Selection with Binary
Predictions* (`arXiv:2502.10314`).

## Main definitions

- `lrAlg`: Algorithm 3 (`LR`, Garay et al. 1997, `alg:garay_prop`, `main.tex:416-427`).

## Main results

- `lrAlg_competitive`: Lemma 4.5 (`main.tex:413-415`), `LR` with `β ≥ φ` is `(2β + 1)`-competitive.
- `lrAlg_isAlphaIncreasing`: `LR` with `β ≥ 0` is `β`-increasing (`main.tex:479`).
- `no_one_consistent_and_bounded_robust`: Observation 4.6 (`main.tex:430-435`).
- `bounded_robust_must_accept_large`, `bounded_robust_must_reject_small`: Observation 4.7
  (`main.tex:437-439`).
- `naiveAlg_alpha_increasing_counterexample`: counterexample showing that an arbitrary non-greedy
  `α`-increasing algorithm without bounded robustness can be `1`-consistent (clarifying Lemma 4.9).
- `alpha_increasing_consistency_lower_bound_of_robust`,
  `alpha_increasing_consistency_lower_bound_of_greedy`: sharp repaired Lemma 4.9
  (`main.tex:445-478`).
-/

public section

namespace Papers.arxiv_2502_10314

/-! ### Algorithm 3 (`LR`) and Lemma 4.5 (Garay et al. 1997) -/

/-- Acceptance condition of Algorithm `LR` with parameter `β`: `I` is strictly longer than `β`
times every conflicting interval currently in `S` (in particular, always accepts when there is no
conflict, `main.tex:422`). -/
private def lrAccept (β : ℝ) (S : Finset RealInterval) (I : RealInterval) : Prop :=
  ∀ J ∈ S, Conflicts I J → β * J.length < I.length

/-- One-step state transition of Algorithm `LR`. -/
private noncomputable def lrStep (β : ℝ) (S : Finset RealInterval) (x : RealInterval × Bool) :
    Finset RealInterval := by
  classical
  exact if lrAccept β S x.1 then insert x.1 (S.filter fun J ↦ ¬ Conflicts x.1 J) else S

/-- Folded solution state of Algorithm `LR` on a stream prefix. -/
private noncomputable def lrFold (β : ℝ) (xs : List (RealInterval × Bool)) : Finset RealInterval :=
  xs.foldl (lrStep β) ∅

/-- Algorithm 3 (`LR`, Garay et al. 1997, `alg:garay_prop`, `main.tex:416-427`) with parameter
`β`: accept arriving interval `I` (displacing conflicts) iff `w(I) > β * max_{J ∈ I_s} w(J)`. -/
public noncomputable def lrAlg (β : ℝ) : OnlineAlg where
  decide hist I _ := by
    classical
    exact decide (lrAccept β (lrFold β hist) I)

private theorem lrAlg_run_eq_fold (β : ℝ) (xs : List (RealInterval × Bool)) :
    (lrAlg β).run xs = lrFold β xs := by
  classical
  induction xs using List.reverseRecOn with
  | nil => simp [lrFold]
  | append_singleton hist x ih =>
    rcases x with ⟨I, p⟩
    have hfold : lrFold β (hist ++ [(I, p)]) = lrStep β (lrFold β hist) (I, p) := by
      simp [lrFold]
    rw [hfold]
    ext J
    rw [OnlineAlg.mem_run_append_singleton, ih]
    dsimp only [lrStep]
    have hdec : (lrAlg β).decide hist I p = true ↔ lrAccept β (lrFold β hist) I := by
      change decide _ = true ↔ _
      exact decide_eq_true_iff
    by_cases hacc : lrAccept β (lrFold β hist) I
    · have hd : (lrAlg β).decide hist I p = true := hdec.mpr hacc
      simp [hd, hacc]
    · have hd : ¬ ((lrAlg β).decide hist I p = true) := fun h ↦ hacc (hdec.mp h)
      simp [hd, hacc]

/-- Decision characterization of `lrAlg β`. -/
public theorem lrAlg_decide_iff (β : ℝ) (hist : List (RealInterval × Bool)) (I : RealInterval)
    (p : Bool) :
    (lrAlg β).decide hist I p = true ↔
      ∀ J ∈ (lrAlg β).run hist, Conflicts I J → β * J.length < I.length := by
  classical
  rw [lrAlg_run_eq_fold]
  change decide _ = true ↔ _
  exact decide_eq_true_iff

/-- Algorithm `LR` with parameter `β` is `β`-increasing (`main.tex:479`). -/
public theorem lrAlg_isAlphaIncreasing (β : ℝ) : (lrAlg β).IsAlphaIncreasing β := by
  rw [OnlineAlg.isAlphaIncreasing_iff]
  intro hist I p hd J hJ hc
  exact le_of_lt ((lrAlg_decide_iff β hist I p).mp hd J hJ hc)

/-- Algorithm `LR` is greedy (always accepts non-conflicting intervals). -/
public theorem lrAlg_isGreedy (β : ℝ) : (lrAlg β).IsGreedy := by
  rw [OnlineAlg.isGreedy_iff]
  intro hist I p hno
  rw [lrAlg_decide_iff]
  intro J hJ hc
  exact (hno J hJ hc).elim

/-- Extended interval `[I.start - β * I.length, I.finish + β * I.length)` used in the
Garay et al. (1997) coverage proof of Lemma 4.5. -/
private def lrExt (β : ℝ) (I : RealInterval) : Set ℝ :=
  Set.Ico (I.start - β * I.length) (I.finish + β * I.length)

private theorem toSet_subset_lrExt {β : ℝ} (hβ : 0 ≤ β) (I : RealInterval) :
    I.toSet ⊆ lrExt β I := by
  intro x hx
  rw [RealInterval.mem_toSet_iff] at hx
  have hlen : 0 ≤ β * I.length := mul_nonneg hβ I.length_nonneg
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem lrExt_mono_of_displace {β : ℝ} (hβ : Real.goldenRatio ≤ β)
    {I J : RealInterval} (hc : Conflicts I J) (hbig : β * J.length < I.length) :
    lrExt β J ⊆ lrExt β I := by
  have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hsq : β + 1 ≤ β ^ 2 := by
    have hφsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    nlinarith
  have hlen_ineq : (β + 1) * J.length ≤ β * I.length := by
    have h1 : (β + 1) * J.length ≤ β ^ 2 * J.length :=
      mul_le_mul_of_nonneg_right hsq J.length_nonneg
    have h2 : β ^ 2 * J.length = β * (β * J.length) := by ring
    have h3 : β * (β * J.length) ≤ β * I.length :=
      mul_le_mul_of_nonneg_left (le_of_lt hbig) (by linarith)
    linarith
  have ⟨hc1, hc2⟩ := conflicts_iff.mp hc
  have hJlen : J.length = J.finish - J.start := J.length_eq
  intro x ⟨hx1, hx2⟩
  exact ⟨by linarith, by linarith⟩

private theorem toSet_subset_lrExt_of_reject {β : ℝ} {O J : RealInterval}
    (hc : Conflicts O J) (hle : O.length ≤ β * J.length) :
    O.toSet ⊆ lrExt β J := by
  have ⟨hc1, hc2⟩ := conflicts_iff.mp hc
  have hOlen : O.length = O.finish - O.start := O.length_eq
  intro x hx
  rw [RealInterval.mem_toSet_iff] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Coverage invariant for `lrAlg β`: every interval arriving so far is covered by the extended
interval `lrExt β K` of some interval `K` currently held by `lrAlg β`. -/
private theorem lrAlg_extended_cover {β : ℝ} (hβ : Real.goldenRatio ≤ β)
    (xs : List (RealInterval × Bool)) :
    ∀ I ∈ xs.map Prod.fst, ∃ K ∈ (lrAlg β).run xs, I.toSet ⊆ lrExt β K := by
  have hβ0 : 0 ≤ β := by linarith [Real.one_lt_goldenRatio]
  induction xs using List.reverseRecOn with
  | nil => intro I hI; simp at hI
  | append_singleton hist x ih =>
    rcases x with ⟨I, p⟩
    intro A hA
    simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hA
    by_cases hd : (lrAlg β).decide hist I p = true
    · have hacc := (lrAlg_decide_iff β hist I p).mp hd
      rcases hA with hAold | rfl
      · obtain ⟨K, hKrun, hAsub⟩ := ih A hAold
        by_cases hc : Conflicts I K
        · refine ⟨I, ?_, hAsub.trans (lrExt_mono_of_displace hβ hc (hacc K hKrun hc))⟩
          rw [OnlineAlg.mem_run_append_singleton]; simp [hd]
        · refine ⟨K, ?_, hAsub⟩
          rw [OnlineAlg.mem_run_append_singleton]; simp [hd, hKrun, hc]
      · refine ⟨A, ?_, toSet_subset_lrExt hβ0 A⟩
        rw [OnlineAlg.mem_run_append_singleton]; simp [hd]
    · have hrun_eq : (lrAlg β).run (hist ++ [(I, p)]) = (lrAlg β).run hist := by
        ext J; rw [OnlineAlg.mem_run_append_singleton]; simp [hd]
      rw [hrun_eq]
      rcases hA with hAold | rfl
      · exact ih A hAold
      · have hnotacc : ¬ ∀ J ∈ (lrAlg β).run hist, Conflicts A J → β * J.length < A.length := by
          intro h; exact hd ((lrAlg_decide_iff β hist A p).mpr h)
        push Not at hnotacc
        obtain ⟨J, hJrun, hc, hle⟩ := hnotacc
        exact ⟨J, hJrun, toSet_subset_lrExt_of_reject hc hle⟩

/-- **Lemma 4.5** (Garay et al. 1997, `main.tex:413-415`): Algorithm `LR` with parameter `β ≥ φ`
(`Real.goldenRatio`) is `(2β + 1)`-competitive (robust across all predictions) for interval
selection with proportional weights. -/
public theorem lrAlg_competitive {β : ℝ} (hβ : Real.goldenRatio ≤ β) :
    IsRobust (lrAlg β) propWeight (2 * β + 1) := by
  rw [isRobust_iff]
  intro seq _ opt prd hopt
  have hβ0 : 0 ≤ β := by linarith [Real.one_lt_goldenRatio]
  set alg := (lrAlg β).run (stream seq prd)
  have hcov : (⋃ O ∈ opt, O.toSet) ⊆
      ⋃ K ∈ alg, Set.Ico (K.start - β * K.length) (K.finish + β * K.length) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨O, hOopt, hxO⟩
    have hOseq : O ∈ (stream seq prd).map Prod.fst := by
      rw [map_fst_stream]
      exact mem_intervalFinset.mp (hopt.subset hOopt)
    obtain ⟨K, hKalg, hOsub⟩ := lrAlg_extended_cover hβ (stream seq prd) O hOseq
    exact Set.mem_biUnion hKalg (hOsub hxO)
  have hlr : ∀ K ∈ alg, K.start - β * K.length ≤ K.finish + β * K.length := by
    intro K _
    have := K.start_lt_finish
    have := mul_nonneg hβ0 K.length_nonneg
    linarith
  have hsum := sum_length_le_sum_cover hopt.isIndependent hlr hcov
  rw [totalWeight_propWeight, totalWeight_propWeight]
  have hrhs : ∑ K ∈ alg, (K.finish + β * K.length - (K.start - β * K.length)) =
      (2 * β + 1) * ∑ K ∈ alg, K.length := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro K _
    rw [K.length_eq]
    ring
  linarith

/-! ### Observations 4.6 & 4.7: Impossibility of `1`-Consistency with Bounded Robustness -/

/-- **Observation 4.6** (`main.tex:430-435`): For proportional weights, `1`-consistency is
unattainable while maintaining bounded robustness (no deterministic revocable algorithm is both
`1`-consistent and `ζ`-robust for any `ζ : ℝ`). -/
public theorem no_one_consistent_and_bounded_robust (A : OnlineAlg) (ζ : ℝ) :
    ¬ (IsConsistent A propWeight 1 ∧ IsRobust A propWeight ζ) := by
  classical
  rintro ⟨hcons, hrob⟩
  rw [isConsistent_iff] at hcons
  rw [isRobust_iff] at hrob
  let M : ℝ := max ζ 2 + 1
  have hM_gt_ζ : ζ < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hM_gt_2 : 2 < M := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  let i1 : RealInterval := ⟨0, M, by linarith⟩
  let i2 : RealInterval := ⟨0, 1, by norm_num⟩
  let i3 : RealInterval := ⟨1, 2 * M, by linarith⟩
  have hne12 : i1 ≠ i2 := fun h ↦ by
    have := congrArg RealInterval.finish h; dsimp [i1, i2] at this; linarith
  have hne13 : i1 ≠ i3 := fun h ↦ by
    have := congrArg RealInterval.start h; dsimp [i1, i3] at this; linarith
  have hne23 : i2 ≠ i3 := fun h ↦ by
    have := congrArg RealInterval.start h; dsimp [i2, i3] at this; linarith
  have h12 : Conflicts i1 i2 :=
    conflicts_iff.mpr ⟨by dsimp [i1, i2]; linarith, by dsimp [i1, i2]; linarith⟩
  have h13 : Conflicts i1 i3 :=
    conflicts_iff.mpr ⟨by dsimp [i1, i3]; linarith, by dsimp [i1, i3]; linarith⟩
  have h23 : ¬ Conflicts i2 i3 := by
    rw [conflicts_iff]; rintro ⟨h1, h2⟩; dsimp [i2, i3] at h1 h2; linarith
  -- Step 1: A must accept i1 on empty history (else robustness fails on [i1])
  have hacc1 : A.decide [] i1 false = true := by
    by_contra hrej
    have hnodup1 : ([i1] : List RealInterval).Nodup := List.nodup_singleton i1
    have hinst1 : intervalFinset [i1] = {i1} := by ext J; simp
    have hopt1 : IsOptimal propWeight (intervalFinset [i1]) {i1} := by
      refine ⟨by rw [hinst1], isIndependent_singleton i1, fun S hS _ ↦ ?_⟩
      rw [hinst1] at hS; exact totalWeight_mono propWeight_nonneg hS
    have hrun1 : A.run (stream [i1] (fun _ ↦ false)) = ∅ := by
      ext J
      have hstr : stream [i1] (fun _ ↦ false) = [] ++ [(i1, false)] := by simp
      rw [hstr, OnlineAlg.mem_run_append_singleton]; simp [hrej]
    have hle := hrob [i1] hnodup1 {i1} (fun _ ↦ false) hopt1
    rw [hrun1, totalWeight_empty, mul_zero, totalWeight_singleton, propWeight_eq] at hle
    simp only [i1, RealInterval.length_mk] at hle; linarith
  have hrun1 : A.run [(i1, false)] = {i1} := by
    ext J
    have h := A.mem_run_append_singleton [] i1 false J
    simpa [hacc1] using h
  -- Step 2: Case split on whether A accepts i2 after [(i1, false)]
  by_cases hacc2 : A.decide [(i1, false)] i2 true = true
  · -- A accepts i2 (displacing i1); stop at [i1, i2], violating ζ-robustness
    let seq2 : List RealInterval := [i1, i2]
    let prd2 : RealInterval → Bool := fun I ↦ decide (I = i2)
    have hnodup2 : seq2.Nodup := by simp [seq2, hne12]
    have hinst2 : intervalFinset seq2 = {i1, i2} := by ext J; simp [seq2]
    have hopt2 : IsOptimal propWeight (intervalFinset seq2) {i1} := by
      refine ⟨by rw [hinst2]; intro J hJ; rw [Finset.mem_singleton.mp hJ]; simp,
        isIndependent_singleton i1, fun S hS hSi ↦ ?_⟩
      by_cases h1m : i1 ∈ S
      · have hSeq : S = {i1} := by
          ext J; simp only [Finset.mem_singleton]
          constructor
          · intro hJ; have := hS hJ; rw [hinst2] at this
            rcases Finset.mem_insert.mp this with rfl | hJ'
            · rfl
            · rw [Finset.mem_singleton.mp hJ'] at hJ
              exact (hSi.not_conflicts h1m hJ hne12 h12).elim
          · rintro rfl; exact h1m
        rw [hSeq]
      · have hSsub : S ⊆ {i2} := by
          intro J hJ; have := hS hJ; rw [hinst2] at this
          rcases Finset.mem_insert.mp this with rfl | hJ'
          · exact (h1m hJ).elim
          · exact hJ'
        have hle := totalWeight_mono propWeight_nonneg hSsub
        rw [totalWeight_singleton, propWeight_eq] at hle ⊢
        simp only [i1, i2, RealInterval.length_mk] at hle ⊢; linarith
    have hrun2 : A.run (stream seq2 prd2) = {i2} := by
      have hstr : stream seq2 prd2 = [(i1, false)] ++ [(i2, true)] := by simp [seq2, prd2, hne12]
      ext J
      rw [hstr, OnlineAlg.mem_run_append_singleton, hrun1]
      simp only [hacc2, ↓reduceIte, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim id fun ⟨h1, hnc⟩ ↦ (hnc (h1 ▸ conflicts_symm h12)).elim, Or.inl⟩
    have hle := hrob seq2 hnodup2 {i1} prd2 hopt2
    rw [hrun2, totalWeight_singleton, totalWeight_singleton, propWeight_eq, propWeight_eq] at hle
    simp only [i1, i2, RealInterval.length_mk] at hle; linarith
  · -- A rejects i2; send i3 (prd = true), so opt = {i2, i3} with accurate predictions
    let seq3 : List RealInterval := [i1, i2, i3]
    let opt3 : Finset RealInterval := {i2, i3}
    let prd3 : RealInterval → Bool := fun I ↦ decide (I = i2 ∨ I = i3)
    have hnodup3 : seq3.Nodup := by simp [seq3, hne12, hne13, hne23]
    have hinst3 : intervalFinset seq3 = {i1, i2, i3} := by ext J; simp [seq3]
    have hopt3_w : totalWeight propWeight opt3 = 2 * M := by
      rw [totalWeight_eq_sum, Finset.sum_pair hne23]
      simp only [propWeight_eq, i2, i3, RealInterval.length_mk]; linarith
    have hopt3 : IsOptimal propWeight (intervalFinset seq3) opt3 := by
      refine ⟨?_, isIndependent_pair h23, fun S hS hSi ↦ ?_⟩
      · intro J hJ; rw [hinst3]
        simp only [opt3, Finset.mem_insert, Finset.mem_singleton] at hJ ⊢
        rcases hJ with rfl | rfl <;> simp
      · by_cases h1m : i1 ∈ S
        · have hSeq : S = {i1} := by
            ext J; simp only [Finset.mem_singleton]
            constructor
            · intro hJ; have := hS hJ; rw [hinst3] at this
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl
              · rfl
              · exact (hSi.not_conflicts h1m hJ hne12 h12).elim
              · exact (hSi.not_conflicts h1m hJ hne13 h13).elim
            · rintro rfl; exact h1m
          rw [hSeq, totalWeight_singleton, hopt3_w, propWeight_eq]
          simp only [i1, RealInterval.length_mk]; linarith
        · have hSsub : S ⊆ opt3 := by
            intro J hJ; have := hS hJ; rw [hinst3] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact (h1m hJ).elim
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact totalWeight_mono propWeight_nonneg hSsub
    have hacc3 : IsAccurate (intervalFinset seq3) opt3 prd3 := by
      rw [isAccurate_iff]
      intro J _; simp [opt3, prd3]
    have hrun2 : A.run [(i1, false), (i2, true)] = {i1} := by
      have hstr : ([(i1, false), (i2, true)] : List (RealInterval × Bool)) =
          [(i1, false)] ++ [(i2, true)] := rfl
      ext J
      rw [hstr, OnlineAlg.mem_run_append_singleton, hrun1]
      simp [hacc2]
    have hrun3_le : totalWeight propWeight (A.run (stream seq3 prd3)) ≤ 2 * M - 1 := by
      have hstr : stream seq3 prd3 = [(i1, false), (i2, true)] ++ [(i3, true)] := by
        simp [seq3, prd3, hne12, hne13]
      by_cases hd3 : A.decide [(i1, false), (i2, true)] i3 true = true
      · have hrun3 : A.run (stream seq3 prd3) = {i3} := by
          ext J
          rw [hstr, OnlineAlg.mem_run_append_singleton, hrun2]
          simp only [hd3, ↓reduceIte, Finset.mem_singleton]
          exact ⟨fun h ↦ h.elim id fun ⟨h1, hnc⟩ ↦ (hnc (h1 ▸ conflicts_symm h13)).elim, Or.inl⟩
        rw [hrun3, totalWeight_singleton, propWeight_eq]
        simp only [i3, RealInterval.length_mk]; linarith
      · have hrun3 : A.run (stream seq3 prd3) = {i1} := by
          ext J
          rw [hstr, OnlineAlg.mem_run_append_singleton, hrun2]
          simp [hd3]
        rw [hrun3, totalWeight_singleton, propWeight_eq]
        simp only [i1, RealInterval.length_mk]; linarith
    have hle := hcons seq3 hnodup3 opt3 prd3 hopt3 hacc3
    rw [hopt3_w, one_mul] at hle
    linarith

/-- **Observation 4.7 (Part 1, `main.tex:437-439`)**: For a `ζ`-robust algorithm (proportional
weights), any newly arriving interval strictly larger than `ζ * ALG` must be accepted. -/
public theorem bounded_robust_must_accept_large {A : OnlineAlg} {ζ : ℝ}
    (hrob : IsRobust A propWeight ζ) {seq : List RealInterval} (hnodup : seq.Nodup)
    (prd : RealInterval → Bool) {I : RealInterval} (hInot : I ∉ seq)
    (hlarge : ζ * totalWeight propWeight (A.run (stream seq prd)) < I.length) :
    A.decide (stream seq prd) I (prd I) = true := by
  by_contra hrej
  have hnodup' : (seq ++ [I]).Nodup :=
    List.nodup_append.mpr ⟨hnodup, List.nodup_singleton I, fun J hJ K hK hJK ↦ by
      have hKe : K = I := List.mem_singleton.mp hK
      subst hKe; subst hJK; exact hInot hJ⟩
  have hrun_eq : A.run (stream (seq ++ [I]) prd) = A.run (stream seq prd) := by
    ext J
    rw [stream_append, stream_cons, stream_nil, OnlineAlg.mem_run_append_singleton]
    simp [hrej]
  obtain ⟨opt, hopt⟩ := exists_isOptimal propWeight (intervalFinset (seq ++ [I]))
  have hopt_ge : I.length ≤ totalWeight propWeight opt := by
    have hsub : {I} ⊆ intervalFinset (seq ++ [I]) := by
      intro J hJ; rw [Finset.mem_singleton.mp hJ, mem_intervalFinset]; simp
    have hle := hopt.le_of_isIndependent {I} hsub (isIndependent_singleton I)
    simpa [totalWeight_singleton, propWeight_eq] using hle
  have hle := (isRobust_iff.mp hrob) (seq ++ [I]) hnodup' opt prd hopt
  rw [hrun_eq] at hle
  linarith

/-- **Observation 4.7 (Part 2, `main.tex:437-439` & Footnote 2)**: For a `ζ`-robust algorithm
(proportional weights), any newly arriving interval whose acceptance would reduce `ALG` strictly
below `ALG_prev / ζ` must be rejected. -/
public theorem bounded_robust_must_reject_small {A : OnlineAlg} {ζ : ℝ}
    (hrob : IsRobust A propWeight ζ) {seq : List RealInterval} (hnodup : seq.Nodup)
    (prd : RealInterval → Bool) {I : RealInterval} (hInot : I ∉ seq)
    [DecidablePred fun J ↦ ¬ Conflicts I J]
    (hsmall : ζ * (I.length +
        totalWeight propWeight ((A.run (stream seq prd)).filter fun J ↦ ¬ Conflicts I J)) <
      totalWeight propWeight (A.run (stream seq prd))) :
    A.decide (stream seq prd) I (prd I) = false := by
  classical
  cases hd : A.decide (stream seq prd) I (prd I) with
  | false => rfl
  | true =>
    exfalso
    have hnodup' : (seq ++ [I]).Nodup :=
      List.nodup_append.mpr ⟨hnodup, List.nodup_singleton I, fun J hJ K hK hJK ↦ by
        have hKe : K = I := List.mem_singleton.mp hK
        subst hKe; subst hJK; exact hInot hJ⟩
    have hrun_eq : A.run (stream (seq ++ [I]) prd) =
        insert I ((A.run (stream seq prd)).filter fun J ↦ ¬ Conflicts I J) := by
      ext J
      rw [stream_append, stream_cons, stream_nil, OnlineAlg.mem_run_append_singleton]
      simp [hd]
    have hInot_filt : I ∉ (A.run (stream seq prd)).filter (fun J ↦ ¬ Conflicts I J) := by
      intro hm; exact (Finset.mem_filter.mp hm).2 (conflicts_refl I)
    have hnew_w : totalWeight propWeight (A.run (stream (seq ++ [I]) prd)) =
        I.length +
          totalWeight propWeight ((A.run (stream seq prd)).filter fun J ↦ ¬ Conflicts I J) := by
      rw [hrun_eq, totalWeight_eq_sum, Finset.sum_insert hInot_filt, propWeight_eq,
        totalWeight_eq_sum]
    obtain ⟨opt, hopt⟩ := exists_isOptimal propWeight (intervalFinset (seq ++ [I]))
    have hold_sub : A.run (stream seq prd) ⊆ intervalFinset (seq ++ [I]) := by
      intro J hJ
      have hJpre := A.run_subset (stream seq prd) hJ
      rw [map_fst_stream, mem_intervalFinset] at hJpre
      rw [mem_intervalFinset]; exact List.mem_append_left _ hJpre
    have hopt_ge : totalWeight propWeight (A.run (stream seq prd)) ≤
        totalWeight propWeight opt :=
      hopt.le_of_isIndependent _ hold_sub (A.run_isIndependent _)
    have hle := (isRobust_iff.mp hrob) (seq ++ [I]) hnodup' opt prd hopt
    rw [hnew_w] at hle
    linarith

/-! ### Lemma 4.9: Consistency Lower Bound for `α`-Increasing Algorithms -/

/-- Counterexample showing why Lemma 4.9 (`main.tex:445-447`) requires bounded robustness or
greediness: `naiveAlg` is a non-greedy deterministic algorithm that is vacuously `α`-increasing
for every `α : ℝ` yet achieves `1`-consistency (`< 2α + 1` for all `α > 0`). -/
public theorem naiveAlg_alpha_increasing_counterexample (α : ℝ) (hα : 0 < α) :
    ¬ naiveAlg.IsGreedy ∧ naiveAlg.IsAlphaIncreasing α ∧
      IsConsistent naiveAlg propWeight 1 ∧ (1 : ℝ) < 2 * α + 1 := by
  refine ⟨fun hg ↦ ?_, naiveAlg_isIrrevocable.isAlphaIncreasing α,
    naiveAlg_prop_one_consistent, by linarith⟩
  have hd : naiveAlg.decide [] ⟨0, 1, zero_lt_one⟩ false = true :=
    (OnlineAlg.isGreedy_iff.mp hg) [] ⟨0, 1, zero_lt_one⟩ false (by simp)
  exact Bool.false_ne_true ((naiveAlg_decide_iff [] ⟨0, 1, zero_lt_one⟩ false).mp hd).1

/-- Core construction for Lemma 4.9 (`main.tex:445-478`, Fig. 5): any `α`-increasing algorithm
(`α > 0`) that accepts `I₁ = [0, 1)` on empty history with `prd = false` cannot be `γ`-consistent
for any `γ < 2α + 1`. Arriving in order `[I₁, I₂, I₃, I₄]` covers both `α ≥ 1` and `0 < α < 1`. -/
private theorem alpha_increasing_not_consistent_of_accepts_first {A : OnlineAlg} {α γ : ℝ}
    (hα : 0 < α) (hinc : A.IsAlphaIncreasing α) (hγ : γ < 2 * α + 1)
    (hacc1 : A.decide [] ⟨0, 1, zero_lt_one⟩ false = true) :
    ¬ IsConsistent A propWeight γ := by
  classical
  intro hcons
  rw [isConsistent_iff] at hcons
  let ε : ℝ := min (min (α / 4) (1 / 4)) ((2 * α + 1 - γ) / 8)
  have hε_pos : 0 < ε := by
    have h1 : 0 < α / 4 := by linarith
    have h2 : (0 : ℝ) < 1 / 4 := by norm_num
    have h3 : 0 < (2 * α + 1 - γ) / 8 := by linarith
    exact lt_min (lt_min h1 h2) h3
  have hε_le_α : ε ≤ α / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le_1 : ε ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le_γ : ε ≤ (2 * α + 1 - γ) / 8 := min_le_right _ _
  let i1 : RealInterval := ⟨0, 1, zero_lt_one⟩
  let i2 : RealInterval := ⟨2 * ε - α, ε, by linarith⟩
  let i3 : RealInterval := ⟨1 - ε, 1 + α - 2 * ε, by linarith⟩
  let i4 : RealInterval := ⟨ε, 1 - ε, by linarith⟩
  have h12 : Conflicts i1 i2 :=
    conflicts_iff.mpr ⟨by dsimp [i1, i2]; linarith, by dsimp [i1, i2]; linarith⟩
  have h13 : Conflicts i1 i3 :=
    conflicts_iff.mpr ⟨by dsimp [i1, i3]; linarith, by dsimp [i1, i3]; linarith⟩
  have h14 : Conflicts i1 i4 :=
    conflicts_iff.mpr ⟨by dsimp [i1, i4]; linarith, by dsimp [i1, i4]; linarith⟩
  have h23 : ¬ Conflicts i2 i3 := by
    rw [conflicts_iff]; rintro ⟨h1, h2⟩; dsimp [i2, i3] at h1 h2; linarith
  have h24 : ¬ Conflicts i2 i4 := by
    rw [conflicts_iff]; rintro ⟨h1, h2⟩; dsimp [i2, i4] at h1 h2; linarith
  have h34 : ¬ Conflicts i3 i4 := by
    rw [conflicts_iff]; rintro ⟨h1, h2⟩; dsimp [i3, i4] at h1 h2; linarith
  have hne12 : i1 ≠ i2 := fun h ↦ by
    have := congrArg RealInterval.start h; dsimp [i1, i2] at this; linarith
  have hne13 : i1 ≠ i3 := fun h ↦ by
    have := congrArg RealInterval.start h; dsimp [i1, i3] at this; linarith
  have hne14 : i1 ≠ i4 := fun h ↦ by
    have := congrArg RealInterval.start h; dsimp [i1, i4] at this; linarith
  have hne23 : i2 ≠ i3 := fun h ↦ by
    have := congrArg RealInterval.start h; dsimp [i2, i3] at this; linarith
  have hne24 : i2 ≠ i4 := fun h ↦ by
    have := congrArg RealInterval.start h; dsimp [i2, i4] at this; linarith
  have hne34 : i3 ≠ i4 := fun h ↦ by
    have := congrArg RealInterval.start h; dsimp [i3, i4] at this; linarith
  let seq : List RealInterval := [i1, i2, i3, i4]
  let opt : Finset RealInterval := {i2, i3, i4}
  let prd : RealInterval → Bool := fun I ↦ decide (I = i2 ∨ I = i3 ∨ I = i4)
  have hnodup : seq.Nodup := by simp [seq, hne12, hne13, hne14, hne23, hne24, hne34]
  have hinst : intervalFinset seq = {i1, i2, i3, i4} := by ext J; simp [seq]
  have hind_opt : IsIndependent opt := by
    rw [isIndependent_iff]
    intro X hX Y hY hXY
    simp only [opt, Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    · exact (hXY rfl).elim
    · exact h23
    · exact h24
    · exact fun hc ↦ h23 (conflicts_symm hc)
    · exact (hXY rfl).elim
    · exact h34
    · exact fun hc ↦ h24 (conflicts_symm hc)
    · exact fun hc ↦ h34 (conflicts_symm hc)
    · exact (hXY rfl).elim
  have hopt_w : totalWeight propWeight opt = 2 * α + 1 - 4 * ε := by
    rw [totalWeight_eq_sum, Finset.sum_insert (by simp [hne23, hne24]), Finset.sum_pair hne34]
    simp only [propWeight_eq, i2, i3, i4, RealInterval.length_mk]; ring
  have hopt : IsOptimal propWeight (intervalFinset seq) opt := by
    refine ⟨?_, hind_opt, fun S hS hSi ↦ ?_⟩
    · intro J hJ; rw [hinst]
      simp only [opt, Finset.mem_insert, Finset.mem_singleton] at hJ ⊢
      rcases hJ with rfl | rfl | rfl <;> simp
    · by_cases h1m : i1 ∈ S
      · have hSeq : S = {i1} := by
          ext J; simp only [Finset.mem_singleton]
          constructor
          · intro hJ; have := hS hJ; rw [hinst] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl | rfl
            · rfl
            · exact (hSi.not_conflicts h1m hJ hne12 h12).elim
            · exact (hSi.not_conflicts h1m hJ hne13 h13).elim
            · exact (hSi.not_conflicts h1m hJ hne14 h14).elim
          · rintro rfl; exact h1m
        rw [hSeq, totalWeight_singleton, hopt_w, propWeight_eq]
        simp only [i1, RealInterval.length_mk]; linarith
      · have hSsub : S ⊆ opt := by
          intro J hJ; have := hS hJ; rw [hinst] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl | rfl
          · exact (h1m hJ).elim
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact totalWeight_mono propWeight_nonneg hSsub
  have hacc : IsAccurate (intervalFinset seq) opt prd := by
    rw [isAccurate_iff]; intro J _; simp [opt, prd]
  -- Trace A on [(i1, false), (i2, true), (i3, true), (i4, true)]
  have hrun1 : A.run [(i1, false)] = {i1} := by
    ext J; have h := A.mem_run_append_singleton [] i1 false J; simpa [i1, hacc1] using h
  have hrej2 : A.decide [(i1, false)] i2 true ≠ true := by
    intro hd
    have hle := (OnlineAlg.isAlphaIncreasing_iff.mp hinc) [(i1, false)] i2 true hd i1
      (by rw [hrun1]; exact Finset.mem_singleton_self _) (conflicts_symm h12)
    dsimp [i1, i2] at hle; simp only [RealInterval.length_mk] at hle; linarith
  have hrun2 : A.run [(i1, false), (i2, true)] = {i1} := by
    have hstr : ([(i1, false), (i2, true)] : List (RealInterval × Bool)) =
        [(i1, false)] ++ [(i2, true)] := rfl
    ext J; rw [hstr, OnlineAlg.mem_run_append_singleton, hrun1]; simp [hrej2]
  have hrej3 : A.decide [(i1, false), (i2, true)] i3 true ≠ true := by
    intro hd
    have hle := (OnlineAlg.isAlphaIncreasing_iff.mp hinc) [(i1, false), (i2, true)] i3 true hd i1
      (by rw [hrun2]; exact Finset.mem_singleton_self _) (conflicts_symm h13)
    dsimp [i1, i3] at hle; simp only [RealInterval.length_mk] at hle; linarith
  have hrun3 : A.run [(i1, false), (i2, true), (i3, true)] = {i1} := by
    have hstr : ([(i1, false), (i2, true), (i3, true)] : List (RealInterval × Bool)) =
        [(i1, false), (i2, true)] ++ [(i3, true)] := rfl
    ext J; rw [hstr, OnlineAlg.mem_run_append_singleton, hrun2]; simp [hrej3]
  have halg_le_1 : totalWeight propWeight (A.run (stream seq prd)) ≤ 1 := by
    have hstr : stream seq prd = [(i1, false), (i2, true), (i3, true)] ++ [(i4, true)] := by
      simp [seq, prd, hne12, hne13, hne14]
    by_cases hd4 : A.decide [(i1, false), (i2, true), (i3, true)] i4 true = true
    · have hrun4 : A.run (stream seq prd) = {i4} := by
        ext J; rw [hstr, OnlineAlg.mem_run_append_singleton, hrun3]
        simp only [hd4, ↓reduceIte, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim id fun ⟨h1, hnc⟩ ↦ (hnc (h1 ▸ conflicts_symm h14)).elim, Or.inl⟩
      rw [hrun4, totalWeight_singleton, propWeight_eq]
      simp only [i4, RealInterval.length_mk]; linarith
    · have hrun4 : A.run (stream seq prd) = {i1} := by
        ext J; rw [hstr, OnlineAlg.mem_run_append_singleton, hrun3]; simp [hd4]
      rw [hrun4, totalWeight_singleton, propWeight_eq]
      simp only [i1, RealInterval.length_mk]; linarith
  have hγ_nonneg : 0 ≤ γ ∨ γ < 0 := le_or_gt 0 γ
  have hcons_ineq := hcons seq hnodup opt prd hopt hacc
  rw [hopt_w] at hcons_ineq
  have halg_nonneg : 0 ≤ totalWeight propWeight (A.run (stream seq prd)) :=
    totalWeight_nonneg propWeight_nonneg _
  rcases hγ_nonneg with hγ0 | hγneg
  · have : γ * totalWeight propWeight (A.run (stream seq prd)) ≤ γ * 1 :=
      mul_le_mul_of_nonneg_left halg_le_1 hγ0
    linarith
  · have : γ * totalWeight propWeight (A.run (stream seq prd)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hγneg) halg_nonneg
    linarith

/-- **Lemma 4.9 (repaired for bounded-robustness algorithms, `main.tex:445-478`)**: Every
`α`-increasing algorithm (`α > 0`) that maintains bounded robustness cannot be `γ`-consistent for
any `γ < 2α + 1`. -/
public theorem alpha_increasing_consistency_lower_bound_of_robust {A : OnlineAlg} {α γ ζ : ℝ}
    (hα : 0 < α) (hinc : A.IsAlphaIncreasing α) (hrob : IsRobust A propWeight ζ)
    (hγ : γ < 2 * α + 1) : ¬ IsConsistent A propWeight γ := by
  apply alpha_increasing_not_consistent_of_accepts_first hα hinc hγ
  have h := bounded_robust_must_accept_large hrob List.nodup_nil (fun _ ↦ false)
    (I := ⟨0, 1, zero_lt_one⟩) (by simp)
  simpa using h

/-- **Lemma 4.9 (repaired for greedy algorithms, `main.tex:445-478`)**: Every greedy
`α`-increasing algorithm (`α > 0`) cannot be `γ`-consistent for any `γ < 2α + 1`. -/
public theorem alpha_increasing_consistency_lower_bound_of_greedy {A : OnlineAlg} {α γ : ℝ}
    (hα : 0 < α) (hinc : A.IsAlphaIncreasing α) (hgreedy : A.IsGreedy)
    (hγ : γ < 2 * α + 1) : ¬ IsConsistent A propWeight γ := by
  apply alpha_increasing_not_consistent_of_accepts_first hα hinc hγ
  exact (OnlineAlg.isGreedy_iff.mp hgreedy) [] ⟨0, 1, zero_lt_one⟩ false (by simp)

end Papers.arxiv_2502_10314

end
