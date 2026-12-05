module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10178.MarkovDefs

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Path-Law Bridge and Sequence Marginal Weights for Order-`k` Markov Chains

Connects the infinite-path Markov law `orderKChainLaw` (`TauCeti.Probability.markovChainLaw`) to
the finite-horizon sequence distribution `markovSeqPMF`, establishes count-update and product
factorization identities for `markovSeqWeight`, and defines the Bayesian marginal weights
`seqMarginalWeight` and `seqMarginalPMF` under the product Dirichlet prior `dirichletKernelPrior`.

## Main declarations

- Path-law bridge: `orderKChainLaw_map_extractPrefix_singleton`, `orderKChainLaw_map_extractPrefix`.
- Finite-horizon weights & counts: `firstContext_snoc`, `markovSeqWeight_snoc_sum`,
  `transitionCount_snoc_eq`, `markovSeqWeight_eq_prod_counts`.
- Bayesian marginal distribution: `seqMarginalWeight`, `measurable_markovSeqWeight`,
  `integrable_markovSeqWeight`, `seqMarginalWeight_nonneg`, `sum_seqMarginalWeight`,
  `seqMarginalWeight_snoc_sum`, `seqMarginalPMF`.

## Source correspondence

From `arXiv:2502.10178`:
- `background.tex`: equivalence between the infinite-path Markov
  process `orderKChainLaw` and finite-horizon sequence distributions `markovSeqPMF`.
- `appendix.tex`: marginalization and count factorization identities used in
  the proof of Laplacian smoothing optimality.

## Formalization notes

None in this module; see `Papers/arxiv_2502_10178/README.md` (`## Formalization Notes`) for
notes on `theory.tex` and `appendix.tex`.
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory

/-! ### Path-law bridge: `orderKChainLaw` and `markovSeqPMF` -/

private lemma measurable_extractPrefix (k : ℕ) (hk : 0 < k) (t : ℕ) :
    Measurable (extractPrefix k hk t) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [extractPrefix_apply]
  split_ifs with hi
  · exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin k)).comp (measurable_pi_apply (0 : ℕ))
  · exact (measurable_pi_apply (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k)).comp
      (measurable_pi_apply (i.1 - k + 1))

private lemma shiftContext_last {k : ℕ} (hk : 0 < k) (u : Fin k → Bool) (b : Bool) :
    shiftContext u b ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = b := by
  rw [shiftContext_apply]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp; omega)

private lemma shiftContext_injective {k : ℕ} (hk : 0 < k) (u : Fin k → Bool) :
    Function.Injective (shiftContext u) := fun _ _ h ↦ by
  have hlast := congrFun h ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  simpa only [shiftContext_last hk] using hlast

private lemma markovOrderKernel_singleton {k : ℕ} (hk : 0 < k)
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (u v : Fin k → Bool) :
    markovOrderKernel k P u {v} =
      if v = shiftContext u (v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) then
        InformationTheory.bernoulliPMF (P u 1) (v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
      else 0 := by
  classical
  rw [markovOrderKernel_apply,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton v)]
  let b₀ : Bool := v ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  split_ifs with hv
  · have hpre : shiftContext u ⁻¹' {v} = {b₀} := by
      ext b
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hb ↦ shiftContext_injective hk u (hb.trans hv), fun hb ↦ hb ▸ hv.symm⟩
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  · have hpre : shiftContext u ⁻¹' {v} = ∅ := by
      ext b
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hb
      exact hv (by rw [← hb, shiftContext_last hk])
    rw [hpre, measure_empty]

private def projPrefix (k : ℕ) (hk : 0 < k) (t : ℕ)
    (w : Fin (t - k + 1) → Fin k → Bool) (i : Fin t) : Bool :=
  if hi : i.1 < k then w 0 ⟨i.1, hi⟩
  else w ⟨i.1 - k + 1, by omega⟩ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩

private def trajOfPrefix {k t : ℕ} (hkt : k ≤ t) (x : Fin t → Bool) :
    Fin (t - k + 1) → Fin k → Bool :=
  fun i j ↦ x ⟨i.1 + j.1, by omega⟩

private lemma projPrefix_trajOfPrefix {k t : ℕ} (hk : 0 < k) (hkt : k ≤ t) (x : Fin t → Bool) :
    projPrefix k hk t (trajOfPrefix hkt x) = x := by
  ext i
  dsimp only [projPrefix, trajOfPrefix]
  split_ifs with hi
  · exact congrArg x (Fin.ext (Nat.zero_add i.1))
  · exact congrArg x (Fin.ext (by dsimp; omega))

private lemma trajOfPrefix_zero {k t : ℕ} (hkt : k ≤ t) (x : Fin t → Bool) :
    trajOfPrefix hkt x 0 = firstContext k t hkt x := by
  ext j
  rw [firstContext_apply]
  exact congrArg x (Fin.ext (Nat.zero_add j.1))

private lemma trajOfPrefix_castSucc {k t : ℕ} (hkt : k ≤ t) (x : Fin t → Bool)
    (i : Fin (t - k)) :
    trajOfPrefix hkt x i.castSucc = contextAt k t x (k + i.1) (by omega) (by omega) := by
  ext j
  rw [contextAt_apply]
  exact congrArg x (Fin.ext (by dsimp; omega))

private lemma trajOfPrefix_succ {k t : ℕ} (hkt : k ≤ t) (x : Fin t → Bool)
    (i : Fin (t - k)) :
    trajOfPrefix hkt x i.succ =
      shiftContext (trajOfPrefix hkt x i.castSucc) (x ⟨k + i.1, by omega⟩) := by
  ext j
  rw [shiftContext_apply]
  dsimp only [trajOfPrefix]
  split_ifs with hj
  · exact congrArg x (Fin.ext (by dsimp; omega))
  · exact congrArg x (Fin.ext (by dsimp; omega))

private lemma trajOfPrefix_succ_last {k t : ℕ} (hk : 0 < k) (hkt : k ≤ t) (x : Fin t → Bool)
    (i : Fin (t - k)) :
    trajOfPrefix hkt x i.succ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = x ⟨k + i.1, by omega⟩ :=
  congrArg x (Fin.ext (by dsimp; omega))

private lemma eq_trajOfPrefix_of_step {k t : ℕ} (hk : 0 < k) (hkt : k ≤ t)
    {x : Fin t → Bool} {w : Fin (t - k + 1) → Fin k → Bool}
    (hp : projPrefix k hk t w = x)
    (hs : ∀ i : Fin (t - k),
      w i.succ = shiftContext (w i.castSucc)
        (w i.succ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)) :
    w = trajOfPrefix hkt x := by
  have hstep : ∀ m (hm : m < t - k + 1), w ⟨m, hm⟩ = trajOfPrefix hkt x ⟨m, hm⟩ := by
    intro m hm
    induction m with
    | zero =>
      ext r
      have h0 : (⟨0, hm⟩ : Fin (t - k + 1)) = 0 := Fin.ext rfl
      have hpr : w 0 r = projPrefix k hk t w ⟨r.1, by omega⟩ := by
        dsimp only [projPrefix]
        exact (dite_eq_left_iff.mpr fun h ↦ absurd r.2 h).symm
      rw [h0, hpr, hp]
      exact congrArg x (Fin.ext (Nat.zero_add r.1).symm)
    | succ m ih =>
      have hm0 : m < t - k + 1 := by omega
      have hwi := hs ⟨m, by omega⟩
      have him : (⟨m, by omega⟩ : Fin (t - k)).castSucc = ⟨m, hm0⟩ := Fin.ext rfl
      have his : (⟨m, by omega⟩ : Fin (t - k)).succ = ⟨m + 1, hm⟩ := Fin.ext rfl
      rw [him, his, ih hm0] at hwi
      have hp_at := congrFun hp ⟨k + m, by omega⟩
      dsimp only [projPrefix] at hp_at
      split_ifs at hp_at with hlt
      · omega
      · have hidx : (⟨k + m - k + 1, by omega⟩ : Fin (t - k + 1)) = ⟨m + 1, hm⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hp_at
        rw [hwi, hp_at]
        exact (trajOfPrefix_succ hkt x ⟨m, by omega⟩).symm
  ext i j
  exact congrFun (hstep i.1 i.2) j

/-- Pushing `orderKChainLaw` forward by `extractPrefix` yields `markovSeqPMF` on singletons. -/
theorem orderKChainLaw_map_extractPrefix_singleton {k : ℕ} (hk : 0 < k)
    (ν : PMF (Fin k → Bool)) (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2))
    (t : ℕ) (x : Fin t → Bool) :
    ((orderKChainLaw k ν.toMeasure P).map (extractPrefix k hk t)) {x} =
      markovSeqPMF k ν P t x := by
  classical
  by_cases hkt : k ≤ t
  · let π : (ℕ → Fin k → Bool) → (Fin (t - k + 1) → Fin k → Bool) := fun z i ↦ z i.1
    have hπ : Measurable π := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
    have hcomp : extractPrefix k hk t = projPrefix k hk t ∘ π := by
      ext z i
      simp only [Function.comp_apply, extractPrefix_apply, projPrefix, π]
      split_ifs <;> rfl
    let μ : Measure (Fin (t - k + 1) → Fin k → Bool) :=
      (TauCeti.Probability.markovChainLaw ν.toMeasure (markovOrderKernel k P)).map π
    rw [hcomp, ← Measure.map_map Measurable.of_discrete hπ, orderKChainLaw_def]
    change (μ.map (projPrefix k hk t)) {x} = markovSeqPMF k ν P t x
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton x)]
    have hpre : projPrefix k hk t ⁻¹' {x} =
        ↑(Finset.univ.filter fun w : Fin (t - k + 1) → Fin k → Bool ↦
          projPrefix k hk t w = x) := by
      ext w; simp [Set.mem_preimage, Set.mem_singleton_iff]
    rw [hpre, ← sum_measure_singleton, Finset.sum_filter]
    have hsum : (∑ w : Fin (t - k + 1) → Fin k → Bool,
        if projPrefix k hk t w = x then μ {w} else 0) = μ {trajOfPrefix hkt x} := by
      rw [Finset.sum_eq_single (trajOfPrefix hkt x)]
      · simp [projPrefix_trajOfPrefix hk hkt x]
      · intro w _ hw
        split_ifs with hp
        · have hlaw := TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
            (ν := ν.toMeasure) (κ := markovOrderKernel k P) (t - k) w
          change μ {w} = _ at hlaw
          rw [hlaw]
          by_cases hs : ∀ i : Fin (t - k),
              w i.succ = shiftContext (w i.castSucc)
                (w i.succ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
          · exact absurd (eq_trajOfPrefix_of_step hk hkt hp hs) hw
          · push Not at hs
            obtain ⟨i₀, hi₀⟩ := hs
            have hzero : markovOrderKernel k P (w i₀.castSucc) {w i₀.succ} = 0 := by
              rw [markovOrderKernel_singleton hk, ite_eq_right_iff.mpr fun h ↦ absurd h hi₀]
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero]
        · rfl
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum]
    have hlaw := TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
      (ν := ν.toMeasure) (κ := markovOrderKernel k P) (t - k) (trajOfPrefix hkt x)
    change μ {trajOfPrefix hkt x} = _ at hlaw
    rw [hlaw, trajOfPrefix_zero, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have hfac : ∀ i : Fin (t - k),
        markovOrderKernel k P (trajOfPrefix hkt x i.castSucc) {trajOfPrefix hkt x i.succ} =
        ENNReal.ofReal (boolWeight (P (contextAt k t x (k + i.1) (by omega) (by omega)) 1)
          (x ⟨k + i.1, by omega⟩)) := fun i ↦ by
      rw [markovOrderKernel_singleton hk, trajOfPrefix_succ_last hk hkt x i,
        trajOfPrefix_castSucc hkt x i,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by
          rw [← trajOfPrefix_castSucc hkt x i, ← trajOfPrefix_succ hkt x i]) h),
        bernoulliPMF_apply_eq]
    simp_rw [hfac]
    rw [markovSeqPMF_apply, markovSeqWeight_ge hkt,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ν.apply_ne_top _),
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ boolWeight_nonneg _ _)]
  · have hlt : t < k := lt_of_not_ge hkt
    let restr : (Fin k → Bool) → (Fin t → Bool) := fun u i ↦ u ⟨i.1, by omega⟩
    have hcomp : extractPrefix k hk t = restr ∘ (fun z : ℕ → Fin k → Bool ↦ z 0) := by
      ext z i
      simp only [Function.comp_apply, extractPrefix_apply, restr]
      split_ifs with hi
      · rfl
      · exact absurd (lt_trans i.2 hlt) hi
    have hmeas0 : Measurable (fun z : ℕ → Fin k → Bool ↦ z 0) := measurable_pi_apply (0 : ℕ)
    rw [hcomp, ← Measure.map_map (Measurable.of_discrete : Measurable restr) hmeas0,
      orderKChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero,
      Measure.map_apply (Measurable.of_discrete : Measurable restr) (measurableSet_singleton x)]
    have hpre : restr ⁻¹' {x} =
        ↑(Finset.univ.filter fun u : Fin k → Bool ↦ ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i) := by
      ext u; simp [restr, funext_iff]
    rw [hpre, ← sum_measure_singleton, Finset.sum_filter]
    have hsum : (∑ u : Fin k → Bool,
        if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then ν.toMeasure {u} else 0) =
        ∑ u : Fin k → Bool,
          if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then ν u else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton ν u (measurableSet_singleton u)]
    rw [hsum, markovSeqPMF_apply, markovSeqWeight_lt hlt,
      ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs
    · exact (ENNReal.ofReal_toReal (ν.apply_ne_top u)).symm
    · exact ENNReal.ofReal_zero.symm

/-- Equality of the pushed-forward infinite-path law and the finite-horizon sequence measure. -/
theorem orderKChainLaw_map_extractPrefix {k : ℕ} (hk : 0 < k)
    (ν : PMF (Fin k → Bool)) (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    (orderKChainLaw k ν.toMeasure P).map (extractPrefix k hk t) =
      (markovSeqPMF k ν P t).toMeasure := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [orderKChainLaw_map_extractPrefix_singleton hk ν P t x,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]

/-! ### Finite-horizon sequence weight identities and count factorization -/

private lemma snoc_val_lt {t : ℕ} (x : Fin t → Bool) (b : Bool) {i : ℕ} (hi : i < t) :
    Fin.snoc (α := fun _ ↦ Bool) x b ⟨i, Nat.lt_succ_of_lt hi⟩ = x ⟨i, hi⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ Bool) (p := x) (x := b) (i := ⟨i, hi⟩)

private lemma snoc_val_last {t : ℕ} (x : Fin t → Bool) (b : Bool) (h : t < t + 1) :
    Fin.snoc (α := fun _ ↦ Bool) x b ⟨t, h⟩ = b :=
  Fin.snoc_last (α := fun _ ↦ Bool) b x

/-- Updating `firstContext` under `Fin.snoc` preserves the initial `k`-context when `k ≤ t`. -/
lemma firstContext_snoc {k t : ℕ} (hkt : k ≤ t) (x : Fin t → Bool) (b : Bool) :
    firstContext k (t + 1) (Nat.le_succ_of_le hkt) (Fin.snoc x b) = firstContext k t hkt x := by
  ext j
  rw [firstContext_apply, firstContext_apply]
  exact snoc_val_lt x b (lt_of_lt_of_le j.2 hkt)

private lemma contextAt_snoc_of_lt {k t : ℕ} (x : Fin t → Bool) (b : Bool) {i : ℕ}
    (hik : k ≤ i) (hit : i < t) :
    contextAt k (t + 1) (Fin.snoc x b) i hik (Nat.lt_succ_of_lt hit) =
      contextAt k t x i hik hit := by
  ext j
  rw [contextAt_apply, contextAt_apply]
  exact snoc_val_lt x b (by omega)

/-- Marginalization over `Fin.snoc x b` recovers `markovSeqWeight` at length `t`. -/
theorem markovSeqWeight_snoc_sum (k : ℕ) (ν : PMF (Fin k → Bool))
    (P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (x : Fin t → Bool) :
    markovSeqWeight k ν P (t + 1) (Fin.snoc x false) +
      markovSeqWeight k ν P (t + 1) (Fin.snoc x true) = markovSeqWeight k ν P t x := by
  by_cases hkt : k ≤ t
  · have hkt1 : k ≤ t + 1 := Nat.le_succ_of_le hkt
    rw [markovSeqWeight_ge hkt1, markovSeqWeight_ge hkt1, markovSeqWeight_ge hkt,
      firstContext_snoc hkt x false, firstContext_snoc hkt x true]
    let e : Fin (t + 1 - k) ≃ Fin ((t - k) + 1) := finCongr (by omega)
    have hprod : ∀ b : Bool,
        (∏ i : Fin (t + 1 - k),
          boolWeight (P (contextAt k (t + 1) (Fin.snoc x b) (k + i.1) (by omega) (by omega)) 1)
            (Fin.snoc (α := fun _ ↦ Bool) x b ⟨k + i.1, by omega⟩)) =
        (∏ i : Fin (t - k),
          boolWeight (P (contextAt k t x (k + i.1) (by omega) (by omega)) 1)
            (x ⟨k + i.1, by omega⟩)) *
          boolWeight (P (lastContext k t hkt x) 1) b := fun b ↦ by
      rw [← Equiv.prod_comp e.symm, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : (e.symm i.castSucc).1 = i.1 := by simp [e]
        have hlt : k + (e.symm i.castSucc).1 < t := by rw [hi]; omega
        have hctx : contextAt k (t + 1) (Fin.snoc x b)
            (k + (e.symm i.castSucc).1) (by omega) (by omega) =
            contextAt k t x (k + i.1) (by omega) (by omega) := by
          ext j; rw [contextAt_apply, contextAt_apply, snoc_val_lt x b (by omega)]
          exact congrArg x (Fin.ext (by dsimp; omega))
        have hbit : Fin.snoc (α := fun _ ↦ Bool) x b ⟨k + (e.symm i.castSucc).1, by omega⟩ =
            x ⟨k + i.1, by omega⟩ := by
          rw [snoc_val_lt x b hlt]; exact congrArg x (Fin.ext (by dsimp; omega))
        rw [hctx, hbit]
      · have hil : (e.symm (Fin.last (t - k))).1 = t - k := by simp [e]
        have hctx : contextAt k (t + 1) (Fin.snoc x b)
            (k + (e.symm (Fin.last (t - k))).1) (by omega) (by omega) =
            lastContext k t hkt x := by
          ext j; rw [contextAt_apply, lastContext_apply, snoc_val_lt x b (by omega)]
          exact congrArg x (Fin.ext (by dsimp; omega))
        have hbit : Fin.snoc (α := fun _ ↦ Bool) x b
            ⟨k + (e.symm (Fin.last (t - k))).1, by omega⟩ = b := by
          have hlast : (⟨k + (e.symm (Fin.last (t - k))).1, by omega⟩ : Fin (t + 1)) =
              ⟨t, Nat.lt_succ_self t⟩ := Fin.ext (by dsimp; rw [hil]; omega)
          rw [hlast]; exact snoc_val_last x b (Nat.lt_succ_self t)
        rw [hctx, hbit]
    rw [hprod false, hprod true, ← mul_add, ← mul_add, boolWeight_sum, mul_one]
  · have hlt : t < k := lt_of_not_ge hkt
    rw [markovSeqWeight_lt hlt]
    by_cases htk : t + 1 = k
    · have hkt1 : k ≤ t + 1 := by omega
      rw [markovSeqWeight_ge hkt1, markovSeqWeight_ge hkt1]
      have hprod1 : ∀ b : Bool,
          (∏ i : Fin (t + 1 - k),
            boolWeight (P (contextAt k (t + 1) (Fin.snoc x b) (k + i.1) (by omega) (by omega)) 1)
              (Fin.snoc (α := fun _ ↦ Bool) x b ⟨k + i.1, by omega⟩)) = 1 :=
        fun _ ↦ Finset.prod_eq_one fun i _ ↦ absurd i.2 (by omega)
      rw [hprod1 false, hprod1 true, mul_one, mul_one]
      let e0 : (Fin (t + 1) → Bool) ≃ (Fin k → Bool) :=
        { toFun := firstContext k (t + 1) hkt1
          invFun := fun u i ↦ u ⟨i.1, by omega⟩
          left_inv := fun y ↦ funext fun i ↦ by dsimp only; rw [firstContext_apply]
          right_inv := fun u ↦ funext fun i ↦ by rw [firstContext_apply] }
      have hpart : ∀ u : Fin k → Bool,
          (if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0) =
          (if u = e0 (Fin.snoc x false) then (ν u).toReal else 0) +
          (if u = e0 (Fin.snoc x true) then (ν u).toReal else 0) := fun u ↦ by
        by_cases hu : ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i
        · have heq : u = e0 (Fin.snoc x (u ⟨t, hlt⟩)) := by
            ext j
            dsimp only [e0, Equiv.coe_fn_mk]
            rw [firstContext_apply]
            by_cases hj : j.1 < t
            · rw [snoc_val_lt x _ hj]; exact hu ⟨j.1, hj⟩
            · have hjt : j.1 = t := by omega
              have hlast : (⟨j.1, by omega⟩ : Fin (t + 1)) = ⟨t, Nat.lt_succ_self t⟩ :=
                Fin.ext hjt
              rw [hlast, snoc_val_last]; exact congrArg u (Fin.ext hjt)
          have hne : e0 (Fin.snoc x false) ≠ e0 (Fin.snoc x true) := fun hc ↦ by
            have hlast := congrFun (e0.injective hc) ⟨t, Nat.lt_succ_self t⟩
            rw [snoc_val_last, snoc_val_last] at hlast
            exact Bool.false_ne_true hlast
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
          cases hb : u ⟨t, hlt⟩
          · rw [hb] at heq
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (heq ▸ hne)), add_zero]
          · rw [hb] at heq
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (heq ▸ hne.symm)), zero_add]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
          have hne_fn : ∀ b, u ≠ e0 (Fin.snoc x b) := fun b heq ↦ hu fun i ↦ by
            rw [heq]; dsimp only [e0, Equiv.coe_fn_mk]; rw [firstContext_apply]
            exact snoc_val_lt x b i.2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hne_fn false)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (hne_fn true)), add_zero]
      simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rfl
    · have hlt1 : t + 1 < k := by omega
      rw [markovSeqWeight_lt hlt1, markovSeqWeight_lt hlt1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hext : ∀ b : Bool,
          (∀ i : Fin (t + 1), u ⟨i.1, by omega⟩ = Fin.snoc (α := fun _ ↦ Bool) x b i) ↔
            ((∀ i : Fin t, u ⟨i.1, by omega⟩ = x i) ∧ u ⟨t, hlt⟩ = b) := fun b ↦ by
        constructor
        · intro h
          refine ⟨fun i ↦ ?_, ?_⟩
          · have hi := h i.castSucc
            rwa [Fin.snoc_castSucc (α := fun _ ↦ Bool) (p := x) (x := b) (i := i)] at hi
          · have hl := h (Fin.last t)
            rwa [Fin.snoc_last (α := fun _ ↦ Bool) b x] at hl
        · rintro ⟨hx, hb⟩ i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · rw [Fin.snoc_last (α := fun _ ↦ Bool) b x]; exact hb
          · rw [Fin.snoc_castSucc (α := fun _ ↦ Bool) (p := x) (x := b) (i := j)]; exact hx j
      simp_rw [hext false, hext true]
      by_cases hu : ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i
      · cases hb : u ⟨t, hlt⟩ <;> simp [hu]
      · simp [hu]

/-- Transition count update under `Fin.snoc`: only `(lastContext k t hkt x, b₀)` increments by
`1`. -/
theorem transitionCount_snoc_eq {k t : ℕ} (hkt : k ≤ t) (x : Fin t → Bool) (b₀ : Bool)
    (u : Fin k → Bool) (b : Bool) :
    transitionCount k (t + 1) (Fin.snoc x b₀) u b =
      if u = lastContext k t hkt x ∧ b = b₀ then transitionCount k t x u b + 1
      else transitionCount k t x u b := by
  classical
  rw [transitionCount_def, transitionCount_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_castSucc]
  have hhead : (∑ i : Fin t,
      if ∃ h : k ≤ i.castSucc.1,
          contextAt k (t + 1) (Fin.snoc x b₀) i.castSucc.1 h i.castSucc.2 = u ∧
          Fin.snoc (α := fun _ ↦ Bool) x b₀ i.castSucc = b
      then 1 else 0) =
      ∑ i : Fin t,
        if ∃ h : k ≤ i.1, contextAt k t x i.1 h i.2 = u ∧ x i = b then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : (∃ h : k ≤ i.castSucc.1,
        contextAt k (t + 1) (Fin.snoc x b₀) i.castSucc.1 h i.castSucc.2 = u ∧
        Fin.snoc (α := fun _ ↦ Bool) x b₀ i.castSucc = b) ↔
        (∃ h : k ≤ i.1, contextAt k t x i.1 h i.2 = u ∧ x i = b) := by
      constructor
      · rintro ⟨h, hc, hb⟩
        refine ⟨h, (contextAt_snoc_of_lt x b₀ h i.2).symm.trans hc, ?_⟩
        rwa [Fin.snoc_castSucc (α := fun _ ↦ Bool) (p := x) (x := b₀) (i := i)] at hb
      · rintro ⟨h, hc, hb⟩
        refine ⟨h, (contextAt_snoc_of_lt x b₀ h i.2).trans hc, ?_⟩
        rwa [Fin.snoc_castSucc (α := fun _ ↦ Bool) (p := x) (x := b₀) (i := i)]
    simp only [hiff]
  have htail : (if ∃ h : k ≤ (Fin.last t).1,
      contextAt k (t + 1) (Fin.snoc x b₀) (Fin.last t).1 h (Fin.last t).2 = u ∧
      Fin.snoc (α := fun _ ↦ Bool) x b₀ (Fin.last t) = b then 1 else 0) =
      if u = lastContext k t hkt x ∧ b = b₀ then 1 else 0 := by
    have hiff : (∃ h : k ≤ (Fin.last t).1,
        contextAt k (t + 1) (Fin.snoc x b₀) (Fin.last t).1 h (Fin.last t).2 = u ∧
        Fin.snoc (α := fun _ ↦ Bool) x b₀ (Fin.last t) = b) ↔
        u = lastContext k t hkt x ∧ b = b₀ := by
      constructor
      · rintro ⟨_, hc, hb⟩
        rw [Fin.snoc_last (α := fun _ ↦ Bool) b₀ x] at hb
        refine ⟨?_, hb.symm⟩
        rw [← hc]
        ext j; rw [lastContext_apply, contextAt_apply, snoc_val_lt x b₀ (by dsimp; omega)]
        exact congrArg x (Fin.ext rfl)
      · rintro ⟨hu, hb⟩
        refine ⟨hkt, ?_, ?_⟩
        · rw [hu]; ext j
          rw [contextAt_apply, lastContext_apply, snoc_val_lt x b₀ (by dsimp; omega)]
          exact congrArg x (Fin.ext rfl)
        · rw [Fin.snoc_last (α := fun _ ↦ Bool) b₀ x, hb]
    simp only [hiff]
  rw [hhead, htail]
  split_ifs <;> ring

/-- Factoring `markovSeqWeight` by transition counts when `k ≤ t` and `P u 1 ∈ [0, 1]`. -/
theorem markovSeqWeight_eq_prod_counts {k t : ℕ} (hkt : k ≤ t)
    (ν : PMF (Fin k → Bool)) {P : (Fin k → Bool) → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ u, P u 1 ∈ Set.Icc (0 : ℝ) 1) (x : Fin t → Bool) :
    markovSeqWeight k ν P t x =
      (ν (firstContext k t hkt x)).toReal *
        ∏ u : Fin k → Bool,
          (P u 1) ^ transitionCount k t x u true *
            (1 - P u 1) ^ transitionCount k t x u false := by
  classical
  rw [markovSeqWeight_ge hkt]
  congr 1
  have hbw : ∀ (u : Fin k → Bool) (b : Bool),
      boolWeight (P u 1) b = if b then P u 1 else 1 - P u 1 := fun u b ↦ by
    rw [boolWeight_eq_of_mem_Icc (hP u)]
  let f : Fin (t - k) → (Fin k → Bool) × Bool := fun i ↦
    (contextAt k t x (k + i.1) (by omega) (by omega), x ⟨k + i.1, by omega⟩)
  have hprod :
      (∏ i : Fin (t - k),
        boolWeight (P (contextAt k t x (k + i.1) (by omega) (by omega)) 1)
          (x ⟨k + i.1, by omega⟩)) =
      ∏ p : (Fin k → Bool) × Bool,
        (if p.2 then P p.1 1 else 1 - P p.1 1) ^
          (Finset.univ.filter fun i : Fin (t - k) ↦ f i = p).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hcongr : (∏ i ∈ Finset.univ.filter (fun i : Fin (t - k) ↦ f i = p),
        boolWeight (P (contextAt k t x (k + i.1) (by omega) (by omega)) 1)
          (x ⟨k + i.1, by omega⟩)) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin (t - k) ↦ f i = p),
          (if p.2 then P p.1 1 else 1 - P p.1 1) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      have h1 : contextAt k t x (k + i.1) (by omega) (by omega) = p.1 := congrArg Prod.fst hi.2
      have h2 : x ⟨k + i.1, by omega⟩ = p.2 := congrArg Prod.snd hi.2
      rw [h1, h2, hbw]
    rw [hcongr, Finset.prod_const]
  have hcard : ∀ (u : Fin k → Bool) (b : Bool),
      (Finset.univ.filter fun i : Fin (t - k) ↦ f i = (u, b)).card =
        transitionCount k t x u b := fun u b ↦ by
    rw [transitionCount_def]
    refine Finset.card_bij (fun i _ ↦ ⟨k + i.1, by omega⟩) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, (by dsimp; omega),
        by simpa only [f, Prod.ext_iff] using hi.2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
    · intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨_, hjk, hc, hb⟩ := hj
      have hjv : j.1 < t := j.2
      refine ⟨⟨j.1 - k, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩
      · dsimp only [f]; rw [← hc]; ext r; rw [contextAt_apply, contextAt_apply]
        exact congrArg x (Fin.ext (by dsimp; omega))
      · dsimp only [f]; rw [← hb]; exact congrArg x (Fin.ext (by dsimp; omega))
  rw [hprod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [Fintype.prod_bool, hcard u true, hcard u false]
  simp only [↓reduceIte, Bool.false_eq_true]

/-! ### Bayesian marginal weights -/

/-- Bayesian marginal probability weight `∫ P, markovSeqWeight k ν P t x ∂dirichletKernelPrior k β`.
-/
noncomputable def seqMarginalWeight (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (t : ℕ)
    (x : Fin t → Bool) : ℝ :=
  ∫ P, markovSeqWeight k ν P t x ∂dirichletKernelPrior k β

lemma seqMarginalWeight_def (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (t : ℕ)
    (x : Fin t → Bool) :
    seqMarginalWeight k ν β t x =
      ∫ P, markovSeqWeight k ν P t x ∂dirichletKernelPrior k β := by rfl

private lemma continuous_boolWeight (b : Bool) : Continuous (fun r : ℝ ↦ boolWeight r b) := by
  have hc : Continuous (fun r : ℝ ↦ min (max r 0) 1) :=
    (continuous_id.max continuous_const).min continuous_const
  cases b
  · have hb : (fun r : ℝ ↦ boolWeight r false) = fun r ↦ 1 - min (max r 0) 1 :=
      funext fun r ↦ by rw [boolWeight_def]; rfl
    rw [hb]
    exact continuous_const.sub hc
  · have hb : (fun r : ℝ ↦ boolWeight r true) = fun r ↦ min (max r 0) 1 :=
      funext fun r ↦ by rw [boolWeight_def]; rfl
    rw [hb]
    exact hc

/-- Continuity (hence measurability) of `P ↦ markovSeqWeight k ν P t x`. -/
lemma measurable_markovSeqWeight (k : ℕ) (ν : PMF (Fin k → Bool)) (t : ℕ)
    (x : Fin t → Bool) :
    Measurable (fun P ↦ markovSeqWeight k ν P t x) := by
  refine Continuous.measurable ?_
  by_cases hkt : k ≤ t
  · have hfn : (fun P ↦ markovSeqWeight k ν P t x) = fun P ↦
        (ν (firstContext k t hkt x)).toReal *
          ∏ i : Fin (t - k), boolWeight (P (contextAt k t x (k + i.1) (by omega) (by omega)) 1)
            (x ⟨k + i.1, by omega⟩) :=
      funext fun P ↦ markovSeqWeight_ge hkt ν P x
    rw [hfn]
    refine continuous_const.mul (continuous_finsetProd Finset.univ fun i _ ↦ ?_)
    exact (continuous_boolWeight _).comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp (continuous_apply _))
  · have hlt : t < k := lt_of_not_ge hkt
    have hfn : (fun P ↦ markovSeqWeight k ν P t x) = fun _ ↦
        ∑ u : Fin k → Bool, if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0 :=
      funext fun P ↦ markovSeqWeight_lt hlt ν P x
    rw [hfn]
    exact continuous_const

/-- Integrability of `P ↦ markovSeqWeight k ν P t x` under `dirichletKernelPrior k β`. -/
lemma integrable_markovSeqWeight (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ} (hβ : 0 < β)
    (t : ℕ) (x : Fin t → Bool) :
    Integrable (fun P ↦ markovSeqWeight k ν P t x) (dirichletKernelPrior k β) := by
  have : IsProbabilityMeasure (dirichletKernelPrior k β) :=
    isProbabilityMeasure_dirichletKernelPrior k hβ
  refine Integrable.of_mem_Icc 0 1 (measurable_markovSeqWeight k ν t x).aemeasurable
    (Filter.Eventually.of_forall fun P ↦ ⟨markovSeqWeight_nonneg k ν P t x, ?_⟩)
  calc
    markovSeqWeight k ν P t x ≤ ∑ y : Fin t → Bool, markovSeqWeight k ν P t y :=
      Finset.single_le_sum (fun y _ ↦ markovSeqWeight_nonneg k ν P t y) (Finset.mem_univ x)
    _ = 1 := sum_markovSeqWeight k ν P t

/-- Nonnegativity of `seqMarginalWeight`. -/
lemma seqMarginalWeight_nonneg (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (t : ℕ)
    (x : Fin t → Bool) :
    0 ≤ seqMarginalWeight k ν β t x := by
  rw [seqMarginalWeight_def]
  exact integral_nonneg fun P ↦ markovSeqWeight_nonneg k ν P t x

/-- Total Bayesian marginal probability mass over `Fin t → Bool` equals `1`. -/
theorem sum_seqMarginalWeight (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ} (hβ : 0 < β) (t : ℕ) :
    ∑ x : Fin t → Bool, seqMarginalWeight k ν β t x = 1 := by
  have : IsProbabilityMeasure (dirichletKernelPrior k β) :=
    isProbabilityMeasure_dirichletKernelPrior k hβ
  simp_rw [seqMarginalWeight_def]
  rw [← integral_finsetSum Finset.univ fun x _ ↦ integrable_markovSeqWeight k ν hβ t x]
  simp_rw [sum_markovSeqWeight, integral_const, smul_eq_mul, mul_one, probReal_univ]

/-- Marginalization of `seqMarginalWeight` under `Fin.snoc`. -/
theorem seqMarginalWeight_snoc_sum (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ} (hβ : 0 < β)
    (t : ℕ) (x : Fin t → Bool) :
    seqMarginalWeight k ν β (t + 1) (Fin.snoc x false) +
      seqMarginalWeight k ν β (t + 1) (Fin.snoc x true) = seqMarginalWeight k ν β t x := by
  rw [seqMarginalWeight_def, seqMarginalWeight_def, seqMarginalWeight_def,
    ← integral_add (integrable_markovSeqWeight k ν hβ (t + 1) (Fin.snoc x false))
      (integrable_markovSeqWeight k ν hβ (t + 1) (Fin.snoc x true))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun P ↦ markovSeqWeight_snoc_sum k ν P t x)

/-- Bayesian marginal sequence `PMF` over `Fin t → Bool`. -/
noncomputable def seqMarginalPMF (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ} (hβ : 0 < β)
    (t : ℕ) : PMF (Fin t → Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (seqMarginalWeight k ν β t x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ seqMarginalWeight_nonneg k ν β t x),
      sum_seqMarginalWeight k ν hβ t, ENNReal.ofReal_one])

@[simp]
lemma seqMarginalPMF_apply (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ} (hβ : 0 < β)
    (t : ℕ) (x : Fin t → Bool) :
    seqMarginalPMF k ν hβ t x = ENNReal.ofReal (seqMarginalWeight k ν β t x) := by
  simp [seqMarginalPMF]

end Papers.arxiv_2502_10178
