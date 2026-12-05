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

public import Papers.arxiv_2502_10314.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interval Selection with Binary Predictions — Irrevocable Acceptances

Formalization of Section 3 (*Irrevocable Acceptances*, `main.tex:198-315`) of Christodoulos
Karavasilis, *Interval Selection with Binary Predictions* (`arXiv:2502.10314`).

## Main definitions

- `naiveAlg`: Algorithm 1 (`Naive`, `alg:naive`, `main.tex:201-210`), accepting an arriving
  interval iff `Prd(I) = 1` and it does not conflict with the current solution.

## Main results

- `naiveAlg_isIrrevocable`: `naiveAlg` is irrevocable.
- `naiveAlg_weight_ge_opt_sub_error`: general `ALG ≥ OPT - η` bound for any nonnegative weight.
- `naiveAlg_unit_performance`: Theorem 3.1 (`theo:unw-naive-pos`, `main.tex:214-223`).
- `naiveAlg_unit_one_consistent`, `naiveAlg_prop_one_consistent`: Corollary 3.2
  (`main.tex:224-226`).
- `irrevocable_unit_lower_bound`: Theorem 3.3 (`theo:unw-naive-neg`, `main.tex:228-257`).
- `naiveAlg_unit_optimal`: Corollary 3.4 (`main.tex:259-261`).
- `naiveAlg_prop_performance`: Theorem 3.5 (`theo:prop-naive-pos`, `main.tex:266-275`).
- `irrevocable_prop_lower_bound`: Theorem 3.6 (`theo:prop-naive-neg`, `main.tex:276-310`).
- `naiveAlg_prop_optimal`: Corollary 3.7 (`main.tex:312-314`).
-/

public section

namespace Papers.arxiv_2502_10314

/-! ### Algorithm 1: `Naive` -/

/-- One-step state transition of Algorithm `Naive`. -/
private noncomputable def naiveStep (S : Finset RealInterval) (x : RealInterval × Bool) :
    Finset RealInterval := by
  classical
  exact if x.2 = true ∧ ∀ J ∈ S, ¬ Conflicts x.1 J then insert x.1 S else S

/-- Folded solution state of Algorithm `Naive` on an arrival prefix. -/
private noncomputable def naiveFold (xs : List (RealInterval × Bool)) : Finset RealInterval :=
  xs.foldl naiveStep ∅

/-- Algorithm 1 (`Naive`, `alg:naive`, `main.tex:201-210`): accept arriving interval `I` with
prediction `p` iff `p = true` and `I` conflicts with no interval currently in the solution. -/
public noncomputable def naiveAlg : OnlineAlg where
  decide hist I p := by
    classical
    exact p && decide (∀ J ∈ naiveFold hist, ¬ Conflicts I J)

private theorem naiveAlg_run_eq_fold (xs : List (RealInterval × Bool)) :
    naiveAlg.run xs = naiveFold xs := by
  classical
  induction xs using List.reverseRecOn with
  | nil => simp [naiveFold]
  | append_singleton hist x ih =>
    rcases x with ⟨I, p⟩
    ext J
    rw [OnlineAlg.mem_run_append_singleton, ih]
    have hfold : naiveFold (hist ++ [(I, p)]) = naiveStep (naiveFold hist) (I, p) := by
      simp [naiveFold]
    rw [hfold]
    dsimp only [naiveStep]
    have hdec : naiveAlg.decide hist I p = true ↔
        p = true ∧ ∀ K ∈ naiveFold hist, ¬ Conflicts I K := by
      change (p && decide (∀ K ∈ naiveFold hist, ¬ Conflicts I K)) = true ↔ _
      simp [Bool.and_eq_true]
    split_ifs with h1 h2 h2
    · rw [Finset.mem_insert]
      exact ⟨fun h ↦ h.imp id And.left, fun h ↦ h.imp id fun hJ ↦ ⟨hJ, h2.2 J hJ⟩⟩
    · exact (h2 (hdec.mp h1)).elim
    · exact (h1 (hdec.mpr h2)).elim
    · rfl

/-- Decision characterization of `naiveAlg`. -/
public theorem naiveAlg_decide_iff (hist : List (RealInterval × Bool)) (I : RealInterval)
    (p : Bool) :
    naiveAlg.decide hist I p = true ↔ p = true ∧ ∀ J ∈ naiveAlg.run hist, ¬ Conflicts I J := by
  classical
  rw [naiveAlg_run_eq_fold]
  change (p && decide (∀ J ∈ naiveFold hist, ¬ Conflicts I J)) = true ↔ _
  simp [Bool.and_eq_true]

/-- Algorithm `Naive` is irrevocable (`main.tex:198-210`). -/
public theorem naiveAlg_isIrrevocable : naiveAlg.IsIrrevocable := by
  rw [OnlineAlg.isIrrevocable_iff]
  intro hist I p hd
  exact ((naiveAlg_decide_iff hist I p).mp hd).2

/-- Every interval accepted by `naiveAlg` had prediction `true`. -/
public theorem prd_eq_true_of_mem_naiveAlg_run {seq : List RealInterval}
    {prd : RealInterval → Bool} {I : RealInterval}
    (hI : I ∈ naiveAlg.run (stream seq prd)) : prd I = true := by
  induction seq using List.reverseRecOn with
  | nil => simp at hI
  | append_singleton pre K ih =>
    rw [stream_append, stream_cons, stream_nil, OnlineAlg.mem_run_append_singleton] at hI
    split_ifs at hI with hd
    · rcases hI with rfl | ⟨hI', _⟩
      · exact ((naiveAlg_decide_iff _ _ _).mp hd).1
      · exact ih hI'
    · exact ih hI

/-- Any interval in `seq` rejected by `naiveAlg` either had prediction `false` or conflicted with
some interval accepted by `naiveAlg`. -/
public theorem prd_false_or_exists_conflict_of_not_mem_naiveAlg_run {seq : List RealInterval}
    {prd : RealInterval → Bool} {I : RealInterval} (hIseq : I ∈ seq)
    (hInot : I ∉ naiveAlg.run (stream seq prd)) :
    prd I = false ∨ ∃ J ∈ naiveAlg.run (stream seq prd), Conflicts I J := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hIseq
  have hpre_sub : naiveAlg.run (stream (pre ++ [I]) prd) ⊆
      naiveAlg.run (stream (pre ++ I :: post) prd) := by
    have hstr : stream (pre ++ I :: post) prd = stream (pre ++ [I]) prd ++ stream post prd := by
      simp [List.append_assoc]
    rw [hstr]
    exact naiveAlg_isIrrevocable.run_subset_append _ _
  have hInot_step : I ∉ naiveAlg.run (stream (pre ++ [I]) prd) := fun h ↦ hInot (hpre_sub h)
  rw [stream_append, stream_cons, stream_nil, OnlineAlg.mem_run_append_singleton] at hInot_step
  have hdec_false : ¬ (naiveAlg.decide (stream pre prd) I (prd I) = true) := by
    intro hd
    exact hInot_step (by simp [hd])
  rw [naiveAlg_decide_iff] at hdec_false
  by_cases hp : prd I = true
  · right
    have hnotall : ¬ ∀ J ∈ naiveAlg.run (stream pre prd), ¬ Conflicts I J := fun h ↦
      hdec_false ⟨hp, h⟩
    push Not at hnotall
    obtain ⟨J, hJpre, hc⟩ := hnotall
    have hJstep : J ∈ naiveAlg.run (stream (pre ++ [I]) prd) := by
      rw [stream_append, stream_cons, stream_nil]
      exact naiveAlg_isIrrevocable.run_subset_append_singleton _ _ _ hJpre
    exact ⟨J, hpre_sub hJstep, hc⟩
  · left
    exact Bool.eq_false_iff.mpr hp

/-! ### Positive Performance Bounds for `Naive` (Theorems 3.1 & 3.5, Corollary 3.2) -/

/-- General performance guarantee for `Naive`: for any nonnegative weight function `w`,
`ALG ≥ OPT - η`. Unifies Theorems 3.1 (`theo:unw-naive-pos`) and 3.5 (`theo:prop-naive-pos`)
directly over `ℝ`. -/
public theorem naiveAlg_weight_ge_opt_sub_error {w : RealInterval → ℝ} (hw : ∀ I, 0 ≤ w I)
    (seq : List RealInterval) (opt : Finset RealInterval) (prd : RealInterval → Bool)
    (hopt : IsOptimal w (intervalFinset seq) opt) :
    totalWeight w opt - totalError w (intervalFinset seq) opt prd ≤
      totalWeight w (naiveAlg.run (stream seq prd)) := by
  classical
  set inst := intervalFinset seq
  set alg := naiveAlg.run (stream seq prd)
  let optConf := opt.filter fun J ↦ ∃ I ∈ alg, Conflicts I J
  let optMiss := opt.filter fun J ↦ ¬ ∃ I ∈ alg, Conflicts I J
  have hopt_split : totalWeight w opt = totalWeight w optConf + totalWeight w optMiss := by
    simp only [totalWeight_eq_sum, optConf, optMiss]
    exact (Finset.sum_filter_add_sum_filter_not opt (fun J ↦ ∃ I ∈ alg, Conflicts I J) w).symm
  have hconf_sub : optConf ⊆ alg.biUnion fun I ↦ opt.filter (fun J ↦ Conflicts I J) := by
    intro J hJ
    obtain ⟨hJopt, I, hIalg, hc⟩ := Finset.mem_filter.mp hJ
    exact Finset.mem_biUnion.mpr ⟨I, hIalg, Finset.mem_filter.mpr ⟨hJopt, hc⟩⟩
  have hconf_le : totalWeight w optConf ≤
      totalWeight w alg + ∑ I ∈ alg, intervalError w opt prd I := by
    rw [totalWeight_eq_sum, totalWeight_eq_sum]
    calc ∑ J ∈ optConf, w J
        ≤ ∑ J ∈ alg.biUnion (fun I ↦ opt.filter fun J ↦ Conflicts I J), w J :=
          Finset.sum_le_sum_of_subset_of_nonneg hconf_sub fun J _ _ ↦ hw J
      _ ≤ ∑ I ∈ alg, ∑ J ∈ opt.filter (fun J ↦ Conflicts I J), w J :=
          sum_biUnion_le_sum hw
      _ = ∑ I ∈ alg, (w I + intervalError w opt prd I) := by
          apply Finset.sum_congr rfl
          intro I hIalg
          exact (weight_add_intervalError_of_prd_true hopt.isIndependent
            (prd_eq_true_of_mem_naiveAlg_run hIalg)).symm
      _ = (∑ I ∈ alg, w I) + ∑ I ∈ alg, intervalError w opt prd I :=
          Finset.sum_add_distrib
  have hmiss_eq : totalWeight w optMiss = ∑ J ∈ optMiss, intervalError w opt prd J := by
    rw [totalWeight_eq_sum]
    apply Finset.sum_congr rfl
    intro J hJ
    obtain ⟨hJopt, hJnc⟩ := Finset.mem_filter.mp hJ
    have hJnot_alg : J ∉ alg := fun hJalg ↦ hJnc ⟨J, hJalg, conflicts_refl J⟩
    have hJseq : J ∈ seq := mem_intervalFinset.mp (hopt.subset hJopt)
    rcases prd_false_or_exists_conflict_of_not_mem_naiveAlg_run hJseq hJnot_alg with
      hp | ⟨I, hI, hc⟩
    · rw [intervalError_of_mem hJopt, hp]; simp
    · exact (hJnc ⟨I, hI, conflicts_symm hc⟩).elim
  have hdisj : Disjoint alg optMiss := by
    rw [Finset.disjoint_left]
    intro J hJalg hJmiss
    exact (Finset.mem_filter.mp hJmiss).2 ⟨J, hJalg, conflicts_refl J⟩
  have hunion_sub : alg ∪ optMiss ⊆ inst := by
    refine Finset.union_subset ?_ ((Finset.filter_subset _ _).trans hopt.subset)
    have hsub := naiveAlg.run_subset (stream seq prd)
    simpa [inst, alg] using hsub
  have herr_le : (∑ I ∈ alg, intervalError w opt prd I) +
      (∑ J ∈ optMiss, intervalError w opt prd J) ≤ totalError w inst opt prd := by
    rw [totalError_eq_sum, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hunion_sub fun K hK _ ↦
      intervalError_nonneg hw hopt hK
  linarith

/-- **Theorem 3.1** (`theo:unw-naive-pos`, `main.tex:214-223`): Algorithm `Naive` achieves
`ALG ≥ OPT - η` for interval selection with unit weights. -/
public theorem naiveAlg_unit_performance (seq : List RealInterval) (opt : Finset RealInterval)
    (prd : RealInterval → Bool) (hopt : IsOptimal unitWeight (intervalFinset seq) opt) :
    totalWeight unitWeight opt - totalError unitWeight (intervalFinset seq) opt prd ≤
      totalWeight unitWeight (naiveAlg.run (stream seq prd)) :=
  naiveAlg_weight_ge_opt_sub_error unitWeight_nonneg seq opt prd hopt

/-- **Theorem 3.5** (`theo:prop-naive-pos`, `main.tex:266-275`): Algorithm `Naive` achieves
`ALG ≥ OPT - η` for interval selection with proportional weights. -/
public theorem naiveAlg_prop_performance (seq : List RealInterval) (opt : Finset RealInterval)
    (prd : RealInterval → Bool) (hopt : IsOptimal propWeight (intervalFinset seq) opt) :
    totalWeight propWeight opt - totalError propWeight (intervalFinset seq) opt prd ≤
      totalWeight propWeight (naiveAlg.run (stream seq prd)) :=
  naiveAlg_weight_ge_opt_sub_error propWeight_nonneg seq opt prd hopt

/-- **Corollary 3.2** (`main.tex:224-226`, unit weights): Algorithm `Naive` is `1`-consistent
for unit weights. -/
public theorem naiveAlg_unit_one_consistent : IsConsistent naiveAlg unitWeight 1 := by
  rw [isConsistent_iff]
  intro seq _ opt prd hopt hacc
  have hperf := naiveAlg_unit_performance seq opt prd hopt
  rw [totalError_eq_zero_of_isAccurate hacc] at hperf
  linarith

/-- **Corollary 3.2** (proportional weights): Algorithm `Naive` is `1`-consistent for proportional
weights. -/
public theorem naiveAlg_prop_one_consistent : IsConsistent naiveAlg propWeight 1 := by
  rw [isConsistent_iff]
  intro seq _ opt prd hopt hacc
  have hperf := naiveAlg_prop_performance seq opt prd hopt
  rw [totalError_eq_zero_of_isAccurate hacc] at hperf
  linarith

/-! ### Lower Bounds and Optimality for Irrevocable Algorithms (Thms. 3.3, 3.6; Cor. 3.4, 3.7) -/

/-- **Theorem 3.3** (`theo:unw-naive-neg`, `main.tex:228-257`): For every deterministic irrevocable
algorithm, there exist a `Nodup` unit-weight instance, an optimal solution `opt`, and predictions
with `η > 0` such that `ALG = OPT - η`. -/
public theorem irrevocable_unit_lower_bound (A : OnlineAlg) (hA : A.IsIrrevocable) :
    ∃ (seq : List RealInterval) (opt : Finset RealInterval) (prd : RealInterval → Bool),
      seq.Nodup ∧ IsOptimal unitWeight (intervalFinset seq) opt ∧
      0 < totalError unitWeight (intervalFinset seq) opt prd ∧
      totalWeight unitWeight (A.run (stream seq prd)) =
        totalWeight unitWeight opt - totalError unitWeight (intervalFinset seq) opt prd := by
  classical
  let ibig : RealInterval := ⟨-8, 8, by norm_num⟩
  let i1 : RealInterval := ⟨-6, -1, by norm_num⟩
  let i2 : RealInterval := ⟨0, 5, by norm_num⟩
  have hbig_i1 : Conflicts ibig i1 := conflicts_iff.mpr ⟨by norm_num, by norm_num⟩
  have hbig_i2 : Conflicts ibig i2 := conflicts_iff.mpr ⟨by norm_num, by norm_num⟩
  have hi1_i2 : ¬ Conflicts i1 i2 := by rw [conflicts_iff]; norm_num
  have hne_b1 : ibig ≠ i1 := fun h ↦ by have := congrArg RealInterval.start h; norm_num at this
  have hne_b2 : ibig ≠ i2 := fun h ↦ by have := congrArg RealInterval.start h; norm_num at this
  have hne_12 : i1 ≠ i2 := fun h ↦ by have := congrArg RealInterval.start h; norm_num at this
  by_cases hacc : A.decide [] ibig false = true
  · let seq : List RealInterval := [ibig, i1, i2]
    let opt : Finset RealInterval := {i1, i2}
    let prd : RealInterval → Bool := fun I ↦ decide (I = i2)
    have hnodup : seq.Nodup := by
      simp [seq, hne_b1, hne_b2, hne_12]
    have hinst : intervalFinset seq = {ibig, i1, i2} := by
      ext J; simp [seq]
    have hind_opt : IsIndependent opt := isIndependent_pair hi1_i2
    have hopt : IsOptimal unitWeight (intervalFinset seq) opt := by
      refine ⟨?_, hind_opt, fun S hS hSi ↦ ?_⟩
      · intro J hJ; rw [hinst]
        simp only [opt, Finset.mem_insert, Finset.mem_singleton] at hJ ⊢
        rcases hJ with rfl | rfl <;> simp
      · rw [totalWeight_unitWeight, totalWeight_unitWeight]
        have hopt_card : opt.card = 2 := Finset.card_pair hne_12
        rw [hopt_card]
        by_cases hbm : ibig ∈ S
        · have hS_eq : S = {ibig} := by
            ext J
            simp only [Finset.mem_singleton]
            constructor
            · intro hJS
              have hJi := hS hJS; rw [hinst] at hJi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hJi
              rcases hJi with rfl | rfl | rfl
              · rfl
              · exact (hSi.not_conflicts hbm hJS hne_b1 hbig_i1).elim
              · exact (hSi.not_conflicts hbm hJS hne_b2 hbig_i2).elim
            · rintro rfl; exact hbm
          rw [hS_eq]; norm_num
        · have hSsub : S ⊆ opt := by
            intro J hJS
            have hJi := hS hJS; rw [hinst] at hJi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hJi
            rcases hJi with rfl | rfl | rfl
            · exact (hbm hJS).elim
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hcle : S.card ≤ opt.card := Finset.card_le_card hSsub
          rw [hopt_card] at hcle
          exact_mod_cast hcle
    have hrun1 : A.run [(ibig, false)] = {ibig} := by
      ext J
      have h := A.mem_run_append_singleton [] ibig false J
      simpa [hacc] using h
    have hrun_eq : A.run (stream seq prd) = {ibig} := by
      have hstr : stream seq prd = [(ibig, false)] ++ [(i1, false), (i2, true)] := by
        simp [seq, prd, hne_b2, hne_12]
      have hbig_mem : ibig ∈ A.run (stream seq prd) := by
        rw [hstr]
        exact hA.run_subset_append [(ibig, false)] [(i1, false), (i2, true)]
          (by rw [hrun1]; exact Finset.mem_singleton_self _)
      ext J
      simp only [Finset.mem_singleton]
      constructor
      · intro hJ
        have hJi : J ∈ intervalFinset seq := by
          have hs := A.run_subset (stream seq prd) hJ
          simpa using hs
        rw [hinst] at hJi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hJi
        rcases hJi with rfl | rfl | rfl
        · rfl
        · exact ((A.run_isIndependent _).not_conflicts hbig_mem hJ hne_b1 hbig_i1).elim
        · exact ((A.run_isIndependent _).not_conflicts hbig_mem hJ hne_b2 hbig_i2).elim
      · rintro rfl; exact hbig_mem
    have herr : totalError unitWeight (intervalFinset seq) opt prd = 1 := by
      rw [totalError_eq_sum, hinst, Finset.sum_insert (by simp [hne_b1, hne_b2]),
        Finset.sum_pair hne_12]
      have hb : intervalError unitWeight opt prd ibig = 0 := by
        rw [intervalError_of_not_mem (by simp [opt, hne_b1, hne_b2])]
        simp [prd, hne_b2]
      have h1 : intervalError unitWeight opt prd i1 = 1 := by
        rw [intervalError_of_mem (by simp [opt])]
        simp [prd, hne_12]
      have h2 : intervalError unitWeight opt prd i2 = 0 := by
        rw [intervalError_of_mem (by simp [opt])]
        simp [prd]
      linarith
    refine ⟨seq, opt, prd, hnodup, hopt, by linarith, ?_⟩
    rw [hrun_eq, herr, totalWeight_singleton, totalWeight_unitWeight, Finset.card_pair hne_12]
    norm_num
  · let seq : List RealInterval := [ibig]
    let opt : Finset RealInterval := {ibig}
    let prd : RealInterval → Bool := fun _ ↦ false
    have hnodup : seq.Nodup := List.nodup_singleton ibig
    have hinst : intervalFinset seq = {ibig} := by ext J; simp [seq]
    have hopt : IsOptimal unitWeight (intervalFinset seq) opt := by
      refine ⟨by rw [hinst], isIndependent_singleton ibig, fun S hS _ ↦ ?_⟩
      rw [hinst] at hS
      exact totalWeight_mono unitWeight_nonneg hS
    have hrun_eq : A.run (stream seq prd) = ∅ := by
      ext J
      have h := A.mem_run_append_singleton [] ibig false J
      have hstr : stream seq prd = [] ++ [(ibig, false)] := by simp [seq, prd]
      rw [hstr, h]
      simp [hacc]
    have herr : totalError unitWeight (intervalFinset seq) opt prd = 1 := by
      rw [totalError_eq_sum, hinst, Finset.sum_singleton,
        intervalError_of_mem (Finset.mem_singleton_self _)]
      simp [prd]
    refine ⟨seq, opt, prd, hnodup, hopt, by linarith, ?_⟩
    rw [hrun_eq, herr, totalWeight_empty, totalWeight_singleton]
    norm_num

/-- **Corollary 3.4** (`main.tex:259-261`): Algorithm `Naive` is optimal for unit weights in the
irrevocable model: it always achieves `ALG ≥ OPT - η`, while no deterministic irrevocable algorithm
can guarantee `ALG ≥ OPT - c * η` for any `c < 1`. -/
public theorem naiveAlg_unit_optimal :
    (∀ (seq : List RealInterval) (opt : Finset RealInterval) (prd : RealInterval → Bool),
      IsOptimal unitWeight (intervalFinset seq) opt →
      totalWeight unitWeight opt - totalError unitWeight (intervalFinset seq) opt prd ≤
        totalWeight unitWeight (naiveAlg.run (stream seq prd))) ∧
    (∀ (A : OnlineAlg), A.IsIrrevocable → ∀ c : ℝ, c < 1 →
      ∃ (seq : List RealInterval) (opt : Finset RealInterval) (prd : RealInterval → Bool),
        seq.Nodup ∧ IsOptimal unitWeight (intervalFinset seq) opt ∧
        totalWeight unitWeight (A.run (stream seq prd)) <
          totalWeight unitWeight opt - c * totalError unitWeight (intervalFinset seq) opt prd) := by
  refine ⟨naiveAlg_unit_performance, fun A hA c hc ↦ ?_⟩
  obtain ⟨seq, opt, prd, hnodup, hopt, herr_pos, heq⟩ := irrevocable_unit_lower_bound A hA
  refine ⟨seq, opt, prd, hnodup, hopt, ?_⟩
  nlinarith

/-- **Theorem 3.6** (`theo:prop-naive-neg`, `main.tex:276-310`): For every deterministic irrevocable
algorithm, there exist a `Nodup` proportional-weight instance, an optimal solution `opt`, and
predictions with `η > 0` such that `ALG = OPT - η`. -/
public theorem irrevocable_prop_lower_bound (A : OnlineAlg) (hA : A.IsIrrevocable) :
    ∃ (seq : List RealInterval) (opt : Finset RealInterval) (prd : RealInterval → Bool),
      seq.Nodup ∧ IsOptimal propWeight (intervalFinset seq) opt ∧
      0 < totalError propWeight (intervalFinset seq) opt prd ∧
      totalWeight propWeight (A.run (stream seq prd)) =
        totalWeight propWeight opt - totalError propWeight (intervalFinset seq) opt prd := by
  classical
  -- Exact geometry of Figure 3 (`fig:prop-neg-no-rev`, `main.tex:284-310`):
  -- w(i1) = 5, w(i2) = 5 = w(i1), w(i3) = 10 = 2 * w(i1).
  let i1 : RealInterval := ⟨-7.5, -2.5, by norm_num⟩
  let i2 : RealInterval := ⟨-10.5, -5.5, by norm_num⟩
  let i3 : RealInterval := ⟨-5, 5, by norm_num⟩
  have h12 : Conflicts i1 i2 := conflicts_iff.mpr ⟨by norm_num, by norm_num⟩
  have h13 : Conflicts i1 i3 := conflicts_iff.mpr ⟨by norm_num, by norm_num⟩
  have h23 : ¬ Conflicts i2 i3 := by rw [conflicts_iff]; norm_num
  have hne12 : i1 ≠ i2 := fun h ↦ by have := congrArg RealInterval.start h; norm_num at this
  have hne13 : i1 ≠ i3 := fun h ↦ by have := congrArg RealInterval.start h; norm_num at this
  have hne23 : i2 ≠ i3 := fun h ↦ by have := congrArg RealInterval.start h; norm_num at this
  by_cases hacc : A.decide [] i1 false = true
  · let seq : List RealInterval := [i1, i2, i3]
    let opt : Finset RealInterval := {i2, i3}
    let prd : RealInterval → Bool := fun I ↦ decide (I = i2)
    have hnodup : seq.Nodup := by simp [seq, hne12, hne13, hne23]
    have hinst : intervalFinset seq = {i1, i2, i3} := by ext J; simp [seq]
    have hind_opt : IsIndependent opt := isIndependent_pair h23
    have hopt_w : totalWeight propWeight opt = 15 := by
      rw [totalWeight_eq_sum, Finset.sum_pair hne23]
      simp only [propWeight_eq, i2, i3, RealInterval.length_mk]
      norm_num
    have hopt : IsOptimal propWeight (intervalFinset seq) opt := by
      refine ⟨?_, hind_opt, fun S hS hSi ↦ ?_⟩
      · intro J hJ; rw [hinst]
        simp only [opt, Finset.mem_insert, Finset.mem_singleton] at hJ ⊢
        rcases hJ with rfl | rfl <;> simp
      · by_cases h1m : i1 ∈ S
        · have hS_eq : S = {i1} := by
            ext J
            simp only [Finset.mem_singleton]
            constructor
            · intro hJS
              have hJi := hS hJS; rw [hinst] at hJi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hJi
              rcases hJi with rfl | rfl | rfl
              · rfl
              · exact (hSi.not_conflicts h1m hJS hne12 h12).elim
              · exact (hSi.not_conflicts h1m hJS hne13 h13).elim
            · rintro rfl; exact h1m
          rw [hS_eq, totalWeight_singleton, hopt_w]
          simp only [propWeight_eq, i1, RealInterval.length_mk]
          norm_num
        · have hSsub : S ⊆ opt := by
            intro J hJS
            have hJi := hS hJS; rw [hinst] at hJi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hJi
            rcases hJi with rfl | rfl | rfl
            · exact (h1m hJS).elim
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact totalWeight_mono propWeight_nonneg hSsub
    have hrun1 : A.run [(i1, false)] = {i1} := by
      ext J
      have h := A.mem_run_append_singleton [] i1 false J
      simpa [hacc] using h
    have hrun_eq : A.run (stream seq prd) = {i1} := by
      have hstr : stream seq prd = [(i1, false)] ++ [(i2, true), (i3, false)] := by
        simp [seq, prd, hne12, hne23.symm]
      have h1_mem : i1 ∈ A.run (stream seq prd) := by
        rw [hstr]
        exact hA.run_subset_append [(i1, false)] [(i2, true), (i3, false)]
          (by rw [hrun1]; exact Finset.mem_singleton_self _)
      ext J
      simp only [Finset.mem_singleton]
      constructor
      · intro hJ
        have hJi : J ∈ intervalFinset seq := by
          have hs := A.run_subset (stream seq prd) hJ
          simpa using hs
        rw [hinst] at hJi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hJi
        rcases hJi with rfl | rfl | rfl
        · rfl
        · exact ((A.run_isIndependent _).not_conflicts h1_mem hJ hne12 h12).elim
        · exact ((A.run_isIndependent _).not_conflicts h1_mem hJ hne13 h13).elim
      · rintro rfl; exact h1_mem
    have herr : totalError propWeight (intervalFinset seq) opt prd = 10 := by
      rw [totalError_eq_sum, hinst, Finset.sum_insert (by simp [hne12, hne13]),
        Finset.sum_pair hne23]
      have he1 : intervalError propWeight opt prd i1 = 0 := by
        rw [intervalError_of_not_mem (by simp [opt, hne12, hne13])]
        simp [prd, hne12]
      have he2 : intervalError propWeight opt prd i2 = 0 := by
        rw [intervalError_of_mem (by simp [opt])]
        simp [prd]
      have he3 : intervalError propWeight opt prd i3 = 10 := by
        rw [intervalError_of_mem (by simp [opt])]
        simp only [prd, decide_eq_false_iff_not.mpr hne23.symm, ↓reduceIte, propWeight_eq,
          i3, RealInterval.length_mk]
        norm_num
      linarith
    refine ⟨seq, opt, prd, hnodup, hopt, by linarith, ?_⟩
    rw [hrun_eq, herr, hopt_w, totalWeight_singleton]
    simp only [propWeight_eq, i1, RealInterval.length_mk]
    norm_num
  · let seq : List RealInterval := [i1]
    let opt : Finset RealInterval := {i1}
    let prd : RealInterval → Bool := fun _ ↦ false
    have hnodup : seq.Nodup := List.nodup_singleton i1
    have hinst : intervalFinset seq = {i1} := by ext J; simp [seq]
    have hopt : IsOptimal propWeight (intervalFinset seq) opt := by
      refine ⟨by rw [hinst], isIndependent_singleton i1, fun S hS _ ↦ ?_⟩
      rw [hinst] at hS
      exact totalWeight_mono propWeight_nonneg hS
    have hrun_eq : A.run (stream seq prd) = ∅ := by
      ext J
      have h := A.mem_run_append_singleton [] i1 false J
      have hstr : stream seq prd = [] ++ [(i1, false)] := by simp [seq, prd]
      rw [hstr, h]
      simp [hacc]
    have herr : totalError propWeight (intervalFinset seq) opt prd = 5 := by
      rw [totalError_eq_sum, hinst, Finset.sum_singleton,
        intervalError_of_mem (Finset.mem_singleton_self _)]
      simp only [prd, ↓reduceIte, propWeight_eq, i1, RealInterval.length_mk]
      norm_num
    refine ⟨seq, opt, prd, hnodup, hopt, by linarith, ?_⟩
    rw [hrun_eq, herr, totalWeight_empty, totalWeight_singleton]
    simp only [propWeight_eq, i1, RealInterval.length_mk]
    norm_num

/-- **Corollary 3.7** (`main.tex:312-314`): Algorithm `Naive` is optimal for proportional weights
in the irrevocable model: it always achieves `ALG ≥ OPT - η`, while no deterministic irrevocable
algorithm can guarantee `ALG ≥ OPT - c * η` for any `c < 1`. -/
public theorem naiveAlg_prop_optimal :
    (∀ (seq : List RealInterval) (opt : Finset RealInterval) (prd : RealInterval → Bool),
      IsOptimal propWeight (intervalFinset seq) opt →
      totalWeight propWeight opt - totalError propWeight (intervalFinset seq) opt prd ≤
        totalWeight propWeight (naiveAlg.run (stream seq prd))) ∧
    (∀ (A : OnlineAlg), A.IsIrrevocable → ∀ c : ℝ, c < 1 →
      ∃ (seq : List RealInterval) (opt : Finset RealInterval) (prd : RealInterval → Bool),
        seq.Nodup ∧ IsOptimal propWeight (intervalFinset seq) opt ∧
        totalWeight propWeight (A.run (stream seq prd)) <
          totalWeight propWeight opt - c * totalError propWeight (intervalFinset seq) opt prd) := by
  refine ⟨naiveAlg_prop_performance, fun A hA c hc ↦ ?_⟩
  obtain ⟨seq, opt, prd, hnodup, hopt, herr_pos, heq⟩ := irrevocable_prop_lower_bound A hA
  refine ⟨seq, opt, prd, hnodup, hopt, ?_⟩
  nlinarith

/-- Non-vacuity witness for Section 3: a non-degenerate 3-interval instance with accurate
predictions and nontrivial optimal set of size 2 where `naiveAlg` matches `OPT`. -/
public theorem section3_nonvacuity_witness :
    ∃ (seq : List RealInterval) (opt : Finset RealInterval) (prd : RealInterval → Bool),
      seq.Nodup ∧ (intervalFinset seq).card = 3 ∧ opt.card = 2 ∧
      IsOptimal unitWeight (intervalFinset seq) opt ∧
      IsOptimal propWeight (intervalFinset seq) opt ∧
      IsAccurate (intervalFinset seq) opt prd ∧
      totalWeight unitWeight (naiveAlg.run (stream seq prd)) = 2 := by
  classical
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
  have hind : IsIndependent opt := isIndependent_pair h12
  have hopt_u : IsOptimal unitWeight (intervalFinset seq) opt := by
    refine ⟨?_, hind, fun S hS hSi ↦ ?_⟩
    · intro J hJ
      rw [hinst]
      simp only [opt, Finset.mem_insert, Finset.mem_singleton] at hJ ⊢
      rcases hJ with rfl | rfl <;> simp
    rw [totalWeight_unitWeight, totalWeight_unitWeight, Finset.card_pair hne12]
    by_cases h3m : i3 ∈ S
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
      rw [hSeq]; norm_num
    · have hSsub : S ⊆ opt := by
        intro J hJ; have := hS hJ; rw [hinst] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact (h3m hJ).elim
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hcle := Finset.card_le_card hSsub
      rw [Finset.card_pair hne12] at hcle
      exact_mod_cast hcle
  have hopt_p : IsOptimal propWeight (intervalFinset seq) opt := by
    refine ⟨hopt_u.subset, hind, fun S hS hSi ↦ ?_⟩
    have hw_eq : ∀ J ∈ intervalFinset seq, propWeight J = 3 * unitWeight J := by
      intro J hJ; rw [hinst] at hJ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl | rfl <;>
        simp only [propWeight_eq, unitWeight_eq, i1, i2, i3, RealInterval.length_mk] <;> norm_num
    have hS_eq : totalWeight propWeight S = 3 * totalWeight unitWeight S := by
      rw [totalWeight_eq_sum, totalWeight_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun J hJ ↦ hw_eq J (hS hJ)
    have hO_eq : totalWeight propWeight opt = 3 * totalWeight unitWeight opt := by
      rw [totalWeight_eq_sum, totalWeight_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun J hJ ↦ hw_eq J (hopt_u.subset hJ)
    rw [hS_eq, hO_eq]
    linarith [hopt_u.le_of_isIndependent S hS hSi]
  have hacc : IsAccurate (intervalFinset seq) opt prd := by
    rw [isAccurate_iff]
    intro J _; simp [opt, prd]
  have halg_ge := (isConsistent_iff.mp naiveAlg_unit_one_consistent) seq hnodup opt prd hopt_u hacc
  have halg_le : totalWeight unitWeight (naiveAlg.run (stream seq prd)) ≤
      totalWeight unitWeight opt := by
    apply hopt_u.le_of_isIndependent
    · have hs := naiveAlg.run_subset (stream seq prd)
      simpa using hs
    · exact naiveAlg.run_isIndependent _
  have hopt_val : totalWeight unitWeight opt = 2 := by
    rw [totalWeight_unitWeight, Finset.card_pair hne12]; norm_num
  refine ⟨seq, opt, prd, hnodup, ?_, Finset.card_pair hne12, hopt_u, hopt_p, hacc, ?_⟩
  · rw [card_intervalFinset_of_nodup hnodup]; rfl
  · linarith

end Papers.arxiv_2502_10314

end
