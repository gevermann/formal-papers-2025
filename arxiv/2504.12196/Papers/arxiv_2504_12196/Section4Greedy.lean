module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Alan Frieze, Wesley Pegden,
   "Loose paths in random ordered hypergraphs", arXiv:2504.12196,
   https://arxiv.org/abs/2504.12196. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2504_12196.Defs
public import Papers.arxiv_2504_12196.SecondMoment

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Section 4: Greedy Lower Bound for $\Omega(1/n^{(r-1)/2}) = p = O(\sqrt{\log n}/n^{(r-1)/4})$

Formalization of Section 4 of Dudek–Frieze–Pegden (*Loose paths in random
ordered hypergraphs*, `arXiv:2504.12196`, rev. 2026-04-02), establishing the short-jump edge
property (`Claim 4.1`), deterministic greedy path extraction, and the
a.a.s. lower bound $\ell_{\max} = \Omega(n (p / \log n)^{1/(r-1)})$ in Theorem 1.5.

## Main declarations

- `Papers.arxiv_2504_12196.HasMinJumpProperty`: minimum-jump hyperedge coverage property.
- `Papers.arxiv_2504_12196.hasMinJumpProperty_failure_le`: finite-`n` union bound on failure of
  `HasMinJumpProperty`.
- `Papers.arxiv_2504_12196.claim_length_e`: Claim 4.1, a.a.s.
  `HasMinJumpProperty` for `p = Ω((log n) / n^(r - 1))`.
- `Papers.arxiv_2504_12196.div_le_maxOrderedLoosePathLength_of_hasMinJumpProperty`:
  deterministic greedy extraction of an ordered loose path of length at least `(n - 1) / d`.
- `Papers.arxiv_2504_12196.sec4_lower_bound`: Section 4 a.a.s. lower bound for
  `p = Ω(1 / n^((r - 1) / 2))`.

## Source correspondence

- `LongOrderedPaths_rev_4_1_2026.tex`, Section 4 (`\label{sec:4}`, L598–618):
  - Claim 4.1 (`\label{claim:length_e}`, L607–616): `HasMinJumpProperty`,
    `hasMinJumpProperty_failure_le`, `claim_length_e`.
  - Greedy path extraction (L600–603, L617):
    `div_le_maxOrderedLoosePathLength_of_hasMinJumpProperty`, `sec4_lower_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12196

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Real
open scoped unitInterval

/-! ### Minimum-jump property and Claim 4.1 -/

section MinJumpProperty

/-- Minimum-jump property on `Fin n`: every vertex `i` with `i + d < n` starts some edge `e` of
`H` whose maximum vertex is at most `i + d`. -/
def HasMinJumpProperty (r d : ℕ) {n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) : Prop :=
  ∀ i : Fin n, i.1 + d < n →
    ∃ e ∈ H.edges, ∃ hne : e.Nonempty, (e.min' hne : ℕ) = i.1 ∧ (e.max' hne : ℕ) ≤ i.1 + d

/-- Definitional unfolding of `HasMinJumpProperty`. -/
lemma hasMinJumpProperty_def (r d : ℕ) {n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) :
    HasMinJumpProperty r d H =
      (∀ i : Fin n, i.1 + d < n →
        ∃ e ∈ H.edges, ∃ hne : e.Nonempty, (e.min' hne : ℕ) = i.1 ∧ (e.max' hne : ℕ) ≤ i.1 + d) :=
  by rfl

/-- Characterization of `HasMinJumpProperty`. -/
@[simp]
lemma hasMinJumpProperty_iff (r d : ℕ) {n : ℕ} (H : TauCeti.UniformHypergraph r (Fin n)) :
    HasMinJumpProperty r d H ↔
      ∀ i : Fin n, i.1 + d < n →
        ∃ e ∈ H.edges, ∃ hne : e.Nonempty,
          (e.min' hne : ℕ) = i.1 ∧ (e.max' hne : ℕ) ≤ i.1 + d := by
  rw [hasMinJumpProperty_def]

private lemma pow_le_choose_mul_pow {m k : ℕ} (hkm : k ≤ m) :
    m ^ k ≤ m.choose k * k ^ k := by
  have hprod : ∏ a ∈ range k, m * (k - a) ≤ ∏ a ∈ range k, (m - a) * k := by
    refine Finset.prod_le_prod fun a ha ↦ ?_
    have hak : a < k := mem_range.mp ha
    zify [hak.le, hak.le.trans hkm]
    nlinarith
  rw [prod_mul_distrib, prod_const, card_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_self, prod_mul_distrib, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, prod_const, card_range] at hprod
  have hfac_pos : 0 < Nat.factorial k := Nat.factorial_pos k
  nlinarith

private lemma div_pow_le_choose_real {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ((m : ℝ) / (k : ℝ)) ^ k ≤ (m.choose k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [div_pow, div_le_iff₀ (pow_pos hkpos k)]
  exact_mod_cast pow_le_choose_mul_pow hkm

private lemma hypergraphMeasure_real_forall_false_fin {r n : ℕ} (p : I)
    (S : Finset (EdgeIndex r (Fin n))) :
    (hypergraphMeasure r (Fin n) p).real
        (⋂ e ∈ S, (fun ω : EdgeConfig r (Fin n) ↦ ω e) ⁻¹' {false}) =
      (1 - (p : ℝ)) ^ #S := by
  have hind :=
    (iIndepFun_eval_bernoulliProdMeasure (fun _ : EdgeIndex r (Fin n) ↦ p)).meas_biInter
    (S := S) (s := fun e ↦ (fun ω : EdgeConfig r (Fin n) ↦ ω e) ⁻¹' {false}) fun e _ ↦
      MeasurableSet.preimage (measurableSet_singleton false) (comap_measurable _)
  rw [hypergraphMeasure_def, measureReal_def, bernoulliHomMeasure_def, hind, ENNReal.toReal_prod]
  have hterm : ∀ e ∈ S, (bernoulliProdMeasure (fun _ : EdgeIndex r (Fin n) ↦ p)
      ((fun ω : EdgeConfig r (Fin n) ↦ ω e) ⁻¹' {false})).toReal = 1 - (p : ℝ) := fun e _ ↦ by
    rw [← measureReal_def]
    exact bernoulliProdMeasure_real_eval_false (fun _ : EdgeIndex r (Fin n) ↦ p) e
  rw [prod_congr rfl hterm, prod_const]

private def tailWindow {n : ℕ} (i : Fin n) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1 ∧ j.1 ≤ i.1 + d)

private lemma card_tailWindow {n : ℕ} {i : Fin n} {d : ℕ} (hi : i.1 + d < n) :
    #(tailWindow i d) = d := by
  have hcard : #(Finset.univ : Finset (Fin d)) = #(tailWindow i d) := by
    refine Finset.card_bij (fun k _ ↦ ⟨i.1 + 1 + k.1, by have hk := k.2; omega⟩) ?_ ?_ ?_
    · intro k _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · intro k₁ _ k₂ _ heq
      exact Fin.ext (by have hv := congrArg Fin.val heq; dsimp at hv; omega)
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨_, hlt, hle⟩
      refine ⟨⟨j.1 - (i.1 + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  simpa using hcard.symm

private noncomputable def jumpEdgesFrom {r n : ℕ} (hr : 2 ≤ r) (i : Fin n) (d : ℕ) :
    Finset (EdgeIndex r (Fin n)) :=
  ((tailWindow i d).powersetCard (r - 1)).attach.map
    ⟨fun t ↦ ⟨insert i t.1, by
      have ht := mem_powersetCard.mp t.2
      have hni : i ∉ t.1 := fun hmem ↦ by
        have hlt := (Finset.mem_filter.mp (ht.1 hmem)).2.1
        exact lt_irrefl i.1 hlt
      rw [Finset.card_insert_of_notMem hni, ht.2]
      omega⟩,
     fun t₁ t₂ heq ↦ by
      have ht₁ := mem_powersetCard.mp t₁.2
      have ht₂ := mem_powersetCard.mp t₂.2
      have hni₁ : i ∉ t₁.1 := fun hmem ↦
        lt_irrefl i.1 (Finset.mem_filter.mp (ht₁.1 hmem)).2.1
      have hni₂ : i ∉ t₂.1 := fun hmem ↦
        lt_irrefl i.1 (Finset.mem_filter.mp (ht₂.1 hmem)).2.1
      have hval : insert i t₁.1 = insert i t₂.1 := congrArg Subtype.val heq
      have her := congrArg (fun s : Finset (Fin n) ↦ s.erase i) hval
      rw [Finset.erase_insert hni₁, Finset.erase_insert hni₂] at her
      exact Subtype.ext her⟩

private lemma card_jumpEdgesFrom {r n : ℕ} (hr : 2 ≤ r) {i : Fin n} {d : ℕ}
    (hi : i.1 + d < n) :
    #(jumpEdgesFrom hr i d) = d.choose (r - 1) := by
  rw [jumpEdgesFrom, Finset.card_map, Finset.card_attach, Finset.card_powersetCard,
    card_tailWindow hi]

private lemma mem_jumpEdgesFrom_witness {r n : ℕ} {hr : 2 ≤ r} {i : Fin n} {d : ℕ}
    {e : EdgeIndex r (Fin n)} (he : e ∈ jumpEdgesFrom hr i d) :
    ∃ hne : e.1.Nonempty, (e.1.min' hne : ℕ) = i.1 ∧ (e.1.max' hne : ℕ) ≤ i.1 + d := by
  rcases Finset.mem_map.mp he with ⟨t, _, rfl⟩
  have ht := (mem_powersetCard.mp t.2).1
  have hne : (insert i t.1).Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
  refine ⟨hne, ?_, ?_⟩
  · have hmin : (insert i t.1).min' hne = i := by
      rw [Finset.min'_eq_iff]
      refine ⟨Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact le_rfl
      · exact Fin.le_def.mpr (le_of_lt (Finset.mem_filter.mp (ht hxt)).2.1)
    exact congrArg Fin.val hmin
  · have hall : ∀ x ∈ insert i t.1, (x : ℕ) ≤ i.1 + d := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxi | hxt
      · rw [hxi]; exact Nat.le_add_right i.1 d
      · exact (Finset.mem_filter.mp (ht hxt)).2.2
    exact hall _ (Finset.max'_mem _ hne)

/-- Finite-`n` union bound on failure of `HasMinJumpProperty`: for `2 ≤ r` and `r - 1 ≤ d`,
`ℙ(¬ HasMinJumpProperty r d H) ≤ n * exp(-p * (d / (r - 1))^(r - 1))`. -/
theorem hasMinJumpProperty_failure_le {r d n : ℕ} (hr : 2 ≤ r) {p : I} (hd_low : r - 1 ≤ d) :
    (hypergraphMeasure r (Fin n) p).real {ω | ¬ HasMinJumpProperty r d (fromEdgeConfig ω)} ≤
      (n : ℝ) * Real.exp (-(p : ℝ) * ((d : ℝ) / ((r : ℝ) - 1)) ^ (r - 1)) := by
  let badIdx : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 + d < n)
  let failEvent : Fin n → Set (EdgeConfig r (Fin n)) := fun i ↦
    ⋂ e ∈ jumpEdgesFrom hr i d, (fun ω : EdgeConfig r (Fin n) ↦ ω e) ⁻¹' {false}
  have hsub : {ω : EdgeConfig r (Fin n) | ¬ HasMinJumpProperty r d (fromEdgeConfig ω)} ⊆
      ⋃ i ∈ badIdx, failEvent i := by
    intro ω hω
    rw [Set.mem_ofPred_eq, hasMinJumpProperty_iff] at hω
    push Not at hω
    rcases hω with ⟨i, hi, hno⟩
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, ?_⟩
    simp only [failEvent, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    intro e he
    by_contra htrue
    have hbt : ω e = true := Bool.eq_true_of_not_eq_false htrue
    rcases mem_jumpEdgesFrom_witness he with ⟨hne, hmin, hmax⟩
    exact absurd hmax (not_le_of_gt (hno e.1 ((mem_edges_fromEdgeConfig_of_card e.2).mpr hbt)
      hne hmin))
  have hterm : ∀ i ∈ badIdx,
      (hypergraphMeasure r (Fin n) p).real (failEvent i) =
        (1 - (p : ℝ)) ^ (d.choose (r - 1)) := fun i hi ↦ by
    have hi_lt : i.1 + d < n := (Finset.mem_filter.mp hi).2
    dsimp only [failEvent]
    rw [hypergraphMeasure_real_forall_false_fin, card_jumpEdgesFrom hr hi_lt]
  have hcard : (#badIdx : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
  have h1p_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have h1p_exp : (1 - (p : ℝ)) ^ (d.choose (r - 1)) ≤
      Real.exp (-(p : ℝ) * (d.choose (r - 1) : ℝ)) := by
    calc (1 - (p : ℝ)) ^ (d.choose (r - 1))
        ≤ (Real.exp (-(p : ℝ))) ^ (d.choose (r - 1)) :=
          pow_le_pow_left₀ h1p_nn (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (-(p : ℝ) * (d.choose (r - 1) : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
  have hch_lb : ((d : ℝ) / ((r : ℝ) - 1)) ^ (r - 1) ≤ (d.choose (r - 1) : ℝ) := by
    have h := div_pow_le_choose_real (m := d) (k := r - 1) (by omega) hd_low
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h
  have hexp_le : Real.exp (-(p : ℝ) * (d.choose (r - 1) : ℝ)) ≤
      Real.exp (-(p : ℝ) * ((d : ℝ) / ((r : ℝ) - 1)) ^ (r - 1)) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hch_lb p.2.1
    linarith [show -(p : ℝ) * (d.choose (r - 1) : ℝ) =
        -((p : ℝ) * (d.choose (r - 1) : ℝ)) by ring,
      show -(p : ℝ) * ((d : ℝ) / ((r : ℝ) - 1)) ^ (r - 1) =
        -((p : ℝ) * ((d : ℝ) / ((r : ℝ) - 1)) ^ (r - 1)) by ring]
  calc (hypergraphMeasure r (Fin n) p).real
        {ω | ¬ HasMinJumpProperty r d (fromEdgeConfig ω)}
      ≤ (hypergraphMeasure r (Fin n) p).real (⋃ i ∈ badIdx, failEvent i) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ badIdx, (hypergraphMeasure r (Fin n) p).real (failEvent i) :=
        measureReal_biUnion_finset_le badIdx failEvent
    _ = (#badIdx : ℝ) * (1 - (p : ℝ)) ^ (d.choose (r - 1)) := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * Real.exp (-(p : ℝ) * (d.choose (r - 1) : ℝ)) :=
        mul_le_mul hcard h1p_exp (pow_nonneg h1p_nn _) (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) * Real.exp (-(p : ℝ) * ((d : ℝ) / ((r : ℝ) - 1)) ^ (r - 1)) :=
        mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)

private lemma eventually_pos_of_log_div_pow_bigO {r : ℕ} {p : ℕ → I}
    (hp : (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (r - 1)) =O[Filter.atTop]
      (fun n ↦ (p n : ℝ))) :
    ∀ᶠ n in Filter.atTop, 0 < (p n : ℝ) := by
  rcases hp.bound with ⟨C, hC⟩
  filter_upwards [hC, Filter.eventually_ge_atTop 2] with n hn hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (p n).2.1] at hn
  have hC_pos : 0 < C := by
    have hlhs : 0 < Real.log (n : ℝ) / (n : ℝ) ^ (r - 1) := by positivity
    by_contra hle; push Not at hle; nlinarith [(p n).2.1]
  exact (mul_pos_iff_of_pos_left hC_pos).mp (lt_of_lt_of_le (by positivity) hn)

/-- **Claim 4.1** (`\label{claim:length_e}`, `L607–616`): if `2 ≤ r`,
`p = Ω((log n) / n^(r - 1))`, and `(r - 1) * (2 * log n / p)^(1 / (r - 1)) ≤ d n ≤ n`
eventually, then `HasMinJumpProperty r (d n) H` holds a.a.s. -/
theorem claim_length_e {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hp : (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (r - 1)) =O[Filter.atTop]
      (fun n ↦ (p n : ℝ)))
    {d : ℕ → ℕ}
    (hd : ∀ᶠ n : ℕ in Filter.atTop,
      ((r : ℝ) - 1) * (2 * Real.log (n : ℝ) / (p n : ℝ)) ^ (1 / ((r : ℝ) - 1)) ≤ (d n : ℝ) ∧
        d n ≤ n) :
    HoldsAAS (r := r) p (fun n H ↦ HasMinJumpProperty r (d n) H) := by
  have hp_pos := eventually_pos_of_log_div_pow_bigO hp
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr; linarith
  have h_inv_tendsto : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hr1_lb : ∀ᶠ n in Filter.atTop, r - 1 ≤ d n := by
    have hlog_top : Filter.Tendsto
        (fun n : ℕ ↦ ((r : ℝ) - 1) * (2 * Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hr1_pos
        ((tendsto_rpow_atTop (by positivity)).comp
          (Filter.Tendsto.const_mul_atTop (by norm_num)
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
    filter_upwards [hd, hp_pos, Filter.eventually_ge_atTop 1,
      hlog_top.eventually_ge_atTop ((r - 1 : ℕ) : ℝ)] with n ⟨hd_low, _⟩ hpn hn1 hbig
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have h2 : 2 * Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) / (p n : ℝ) := by
      rw [le_div_iff₀ hpn]
      exact mul_le_of_le_one_right (by positivity) (p n).2.2
    have hrp : (2 * Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)) ≤
        (2 * Real.log (n : ℝ) / (p n : ℝ)) ^ (1 / ((r : ℝ) - 1)) :=
      Real.rpow_le_rpow (by positivity) h2 (by positivity)
    have hmul : ((r - 1 : ℕ) : ℝ) ≤ (d n : ℝ) :=
      hbig.trans ((mul_le_mul_of_nonneg_left hrp hr1_pos.le).trans hd_low)
    exact_mod_cast hmul
  refine holdsAAS_of_compl_tendsto_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h_inv_tendsto (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_)
  filter_upwards [Filter.eventually_ge_atTop 3, hp_pos, hd, hr1_lb] with n hn3 hpn
    ⟨hd_low, _⟩ hr1d
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hfail := hasMinJumpProperty_failure_le (n := n) hr (p := p n) hr1d
  have hdiv : (2 * Real.log (n : ℝ) / (p n : ℝ)) ^ (1 / ((r : ℝ) - 1)) ≤
      (d n : ℝ) / ((r : ℝ) - 1) :=
    (le_div_iff₀' hr1_pos).mpr hd_low
  have hpow := Real.rpow_le_rpow (by positivity) hdiv hr1_pos.le
  have hr1_cast : ((r : ℝ) - 1) = ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr1_pos.ne', Real.rpow_one] at hpow
  have hpow_nat : 2 * Real.log (n : ℝ) / (p n : ℝ) ≤ ((d n : ℝ) / ((r : ℝ) - 1)) ^ (r - 1) := by
    rw [← Real.rpow_natCast, ← hr1_cast]
    exact hpow
  have hp_mul : 2 * Real.log (n : ℝ) ≤ (p n : ℝ) * ((d n : ℝ) / ((r : ℝ) - 1)) ^ (r - 1) := by
    have := mul_le_mul_of_nonneg_left hpow_nat hpn.le
    rwa [mul_div_cancel₀ _ hpn.ne'] at this
  have hexp_n : Real.exp (-(p n : ℝ) * ((d n : ℝ) / ((r : ℝ) - 1)) ^ (r - 1)) ≤
      Real.exp (-2 * Real.log (n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_inv : (n : ℝ) * Real.exp (-2 * Real.log (n : ℝ)) = (n : ℝ)⁻¹ := by
    rw [show (-2 : ℝ) * Real.log (n : ℝ) = Real.log ((n : ℝ)⁻¹ ^ 2) by
      rw [Real.log_pow, Real.log_inv]; ring,
      Real.exp_log (pow_pos (inv_pos.mpr hn_pos) 2)]
    field_simp [hn_pos.ne']
  calc (hypergraphMeasure r (Fin n) (p n)).real
        {ω | ¬ HasMinJumpProperty r (d n) (fromEdgeConfig ω)}
      ≤ (n : ℝ) * Real.exp (-(p n : ℝ) * ((d n : ℝ) / ((r : ℝ) - 1)) ^ (r - 1)) := hfail
    _ ≤ (n : ℝ) * Real.exp (-2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_n hn_pos.le
    _ = (n : ℝ)⁻¹ := hexp_inv

end MinJumpProperty

/-! ### Greedy extraction and Section 4 lower bound -/

section GreedyExtraction

private lemma exists_path_length_le_mul_of_hasMinJumpProperty {r d n : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} (hjump : HasMinJumpProperty r d H)
    (hr : 2 ≤ r) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∀ k : ℕ, k ≤ (n - 1) / d →
      ∃ es : List (Finset (Fin n)), IsOrderedLoosePath H es ∧ es.length = k ∧
        ∀ hne : es ≠ [], ∃ hlast : (es.getLast hne).Nonempty,
          ((es.getLast hne).max' hlast : ℕ) ≤ k * d
  | 0, _ => ⟨[], isOrderedLoosePath_nil H, rfl, fun hne ↦ absurd rfl hne⟩
  | k + 1, hk => by
    obtain ⟨es, hes, hlen, hlast_le⟩ :=
      exists_path_length_le_mul_of_hasMinJumpProperty hjump hr hd hn k (Nat.le_of_succ_le hk)
    let v : ℕ :=
      if hne : es = [] then 0
      else ((es.getLast hne).max'
        (hes.nonempty_of_mem (by omega) (List.getLast_mem hne)) : ℕ)
    have hv_le : v ≤ k * d := by
      by_cases hne : es = []
      · simp [v, hne]
      · simp only [v, hne, ↓reduceDIte]
        obtain ⟨hl, hle⟩ := hlast_le hne
        exact hle
    have hmul : (k + 1) * d ≤ n - 1 := (Nat.le_div_iff_mul_le (by omega)).mp hk
    have hv_add : v + d < n := by
      have : k * d + d = (k + 1) * d := by ring
      omega
    obtain ⟨e, heH, hne_e, hmin_e, hmax_e⟩ := hjump ⟨v, by omega⟩ hv_add
    refine ⟨es ++ [e], ?_, by simp [hlen], ?_⟩
    · rw [IsOrderedLoosePath.append_iff]
      refine ⟨hes, (isOrderedLoosePath_singleton H e).mpr heH, ?_⟩
      intro e₁ he₁ e₂ he₂
      have he₂_eq : e₂ = e := by simpa [eq_comm] using he₂
      subst he₂_eq
      by_cases hne : es = []
      · subst hne; simp at he₁
      · rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at he₁
        subst he₁
        have h1 : (es.getLast hne).Nonempty :=
          hes.nonempty_of_mem (by omega) (List.getLast_mem hne)
        refine ⟨h1, hne_e, Fin.ext ?_⟩
        have hv_eq : v = ((es.getLast hne).max' h1 : ℕ) := by simp [v, hne]
        exact (hmin_e.trans hv_eq).symm
    · intro hne_app
      simp only [List.getLast_append_singleton]
      refine ⟨hne_e, ?_⟩
      dsimp only at hmax_e
      have h1 : (k + 1) * d = k * d + d := by ring
      omega

/-- Deterministic greedy extraction: if `H` satisfies `HasMinJumpProperty r d H` with `2 ≤ r`,
`1 ≤ d`, `1 ≤ n`, then `maxOrderedLoosePathLength H ≥ (n - 1) / d`. -/
theorem div_le_maxOrderedLoosePathLength_of_hasMinJumpProperty {r d n : ℕ}
    {H : TauCeti.UniformHypergraph r (Fin n)} (hjump : HasMinJumpProperty r d H)
    (hr : 2 ≤ r) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (n - 1) / d ≤ maxOrderedLoosePathLength H := by
  obtain ⟨es, hes, hlen, _⟩ :=
    exists_path_length_le_mul_of_hasMinJumpProperty hjump hr hd hn ((n - 1) / d) le_rfl
  exact (le_maxOrderedLoosePathLength_iff hr).mpr ⟨es, hes, hlen⟩

private lemma real_div_sub_one_lt_nat_div {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 < ((a / b : ℕ) : ℝ) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hlt : a < (a / b + 1) * b := by
    have hmod := Nat.mod_lt a hb
    have hdiv := Nat.div_add_mod a b
    nlinarith
  have hreal : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hlt
  linarith [(div_lt_iff₀ hb_pos).mpr hreal]

/-- **Section 4 lower bound** (`L598–618`, lower bound of Theorem 1.5): for `2 ≤ r` and
`p = Ω(1 / n^((r - 1) / 2))`, there exists `c₁ > 0` such that a.a.s.
`c₁ * n * (p / log n)^(1 / (r - 1)) ≤ maxOrderedLoosePathLength H`. -/
theorem sec4_lower_bound {r : ℕ} (hr : 2 ≤ r) {p : ℕ → I}
    (hp_low : (fun n : ℕ ↦ 1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2)) =O[Filter.atTop]
      (fun n ↦ (p n : ℝ))) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      HoldsAAS (r := r) p (fun n H ↦
        c₁ * (n : ℝ) * ((p n : ℝ) / Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)) ≤
          (maxOrderedLoosePathLength H : ℝ)) := by
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr; linarith
  have hr1_cast : ((r : ℝ) - 1) = ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rcases hp_low.bound with ⟨C, hC⟩
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlog_rpow : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) ≤ (n : ℝ) ^ (((r : ℝ) - 1) / 4) := by
    have hlo : (fun x : ℝ ↦ Real.log x) =o[Filter.atTop]
        (fun x : ℝ ↦ x ^ (((r : ℝ) - 1) / 4)) :=
      _root_.isLittleO_log_rpow_atTop (by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (hlo.bound zero_lt_one),
      Filter.eventually_ge_atTop 1] with n hn hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    rw [one_mul, Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hn
    exact hn
  have hp_lower : ∀ᶠ n : ℕ in Filter.atTop,
      1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2) ≤ C' * (p n : ℝ) ∧ 0 < (p n : ℝ) := by
    filter_upwards [hC, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (p n).2.1] at hn
    have hle : 1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2) ≤ C' * (p n : ℝ) :=
      hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (p n).2.1)
    exact ⟨hle, by nlinarith [show 0 < 1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2) by positivity]⟩
  have hp_log_bigO : (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (r - 1)) =O[Filter.atTop]
      (fun n ↦ (p n : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C', ?_⟩
    filter_upwards [hp_lower, hlog_rpow, Filter.eventually_ge_atTop 1] with n ⟨hle, _⟩ hlog hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (p n).2.1]
    have hpow_le : (n : ℝ) ^ (((r : ℝ) - 1) / 2) * (n : ℝ) ^ (((r : ℝ) - 1) / 4) ≤
        (n : ℝ) ^ (r - 1) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_natCast, ← hr1_cast]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    calc Real.log (n : ℝ) / (n : ℝ) ^ (r - 1)
        ≤ (n : ℝ) ^ (((r : ℝ) - 1) / 4) / (n : ℝ) ^ (r - 1) :=
          div_le_div_of_nonneg_right hlog (by positivity)
      _ ≤ 1 / (n : ℝ) ^ (((r : ℝ) - 1) / 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          linarith [hpow_le]
      _ ≤ C' * (p n : ℝ) := hle
  let u : ℕ → ℝ := fun n ↦
    ((r : ℝ) - 1) * (2 * Real.log (n : ℝ) / (p n : ℝ)) ^ (1 / ((r : ℝ) - 1))
  let d : ℕ → ℕ := fun n ↦ ⌈u n⌉₊
  have hu_top : Filter.Tendsto u Filter.atTop Filter.atTop := by
    have hlb : ∀ᶠ n : ℕ in Filter.atTop,
        ((r : ℝ) - 1) * (2 * Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)) ≤ u n := by
      filter_upwards [hp_lower, Filter.eventually_ge_atTop 1] with n ⟨_, hpn⟩ hn1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have h2 : 2 * Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) / (p n : ℝ) := by
        rw [le_div_iff₀ hpn]
        exact mul_le_of_le_one_right (by positivity) (p n).2.2
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) h2 (by positivity)) hr1_pos.le
    exact Filter.tendsto_atTop_mono' Filter.atTop hlb
      (Filter.Tendsto.const_mul_atTop hr1_pos
        ((tendsto_rpow_atTop (by positivity)).comp
          (Filter.Tendsto.const_mul_atTop (by norm_num)
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))))
  have hd_le_n : ∀ᶠ n : ℕ in Filter.atTop, d n ≤ n := by
    let K : ℝ := ((r : ℝ) - 1) * (2 * C') ^ (1 / ((r : ℝ) - 1))
    have hK_nn : 0 ≤ K := by positivity
    have hn_quarter : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hp_lower, hlog_rpow, hn_quarter.eventually_ge_atTop (2 * K),
      Filter.eventually_ge_atTop 2] with n ⟨hp_ge, hpn⟩ hlog hK hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hinv_p : (p n : ℝ)⁻¹ ≤ C' * (n : ℝ) ^ (((r : ℝ) - 1) / 2) := by
      rw [← one_div, div_le_iff₀ hpn]
      have h1 := (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ (((r : ℝ) - 1) / 2))).mp hp_ge
      linarith
    have harg : 2 * Real.log (n : ℝ) / (p n : ℝ) ≤
        2 * C' * (n : ℝ) ^ (3 / 4 * ((r : ℝ) - 1)) := by
      have hprod : (n : ℝ) ^ (((r : ℝ) - 1) / 4) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) =
          (n : ℝ) ^ (3 / 4 * ((r : ℝ) - 1)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      calc 2 * Real.log (n : ℝ) / (p n : ℝ)
          = 2 * Real.log (n : ℝ) * (p n : ℝ)⁻¹ := div_eq_mul_inv _ _
        _ ≤ 2 * (n : ℝ) ^ (((r : ℝ) - 1) / 4) * (C' * (n : ℝ) ^ (((r : ℝ) - 1) / 2)) :=
            mul_le_mul (by linarith) hinv_p (by positivity) (by positivity)
        _ = 2 * C' * ((n : ℝ) ^ (((r : ℝ) - 1) / 4) * (n : ℝ) ^ (((r : ℝ) - 1) / 2)) := by ring
        _ = 2 * C' * (n : ℝ) ^ (3 / 4 * ((r : ℝ) - 1)) := by rw [hprod]
    have hu_le : u n ≤ K * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hrp := Real.rpow_le_rpow (by positivity) harg (by positivity : 0 ≤ 1 / ((r : ℝ) - 1))
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
        show 3 / 4 * ((r : ℝ) - 1) * (1 / ((r : ℝ) - 1)) = 3 / 4 by
          field_simp [hr1_pos.ne']] at hrp
      calc u n ≤ ((r : ℝ) - 1) * ((2 * C') ^ (1 / ((r : ℝ) - 1)) * (n : ℝ) ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrp hr1_pos.le
        _ = K * (n : ℝ) ^ (3 / 4 : ℝ) := by dsimp [K]; ring
    have hK_half : K * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ (n : ℝ) ^ (3 / 4 : ℝ))
      rw [← Real.rpow_add hn_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hmul
      linarith
    have hn_half : (1 : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2; linarith
    have hceil_lt : (d n : ℝ) < u n + 1 := Nat.ceil_lt_add_one (by positivity)
    exact_mod_cast (by linarith : (d n : ℝ) ≤ (n : ℝ))
  have haas_jump : HoldsAAS (r := r) p (fun n H ↦ HasMinJumpProperty r (d n) H) := by
    refine claim_length_e hr hp_log_bigO ?_
    filter_upwards [hd_le_n] with n hdn
    exact ⟨Nat.le_ceil _, hdn⟩
  let c₁ : ℝ := 1 / (8 * ((r : ℝ) - 1) * (2 : ℝ) ^ (1 / ((r : ℝ) - 1)))
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, hc₁_pos, haas_jump.mono_eventually ?_⟩
  have htarget_top : Filter.Tendsto
      (fun n : ℕ ↦ c₁ * (n : ℝ) * ((p n : ℝ) / Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)))
      Filter.atTop Filter.atTop := by
    have h_lb : ∀ᶠ n : ℕ in Filter.atTop,
        c₁ * (C'⁻¹) ^ (1 / ((r : ℝ) - 1)) * (n : ℝ) ^ (1 / 4 : ℝ) ≤
          c₁ * (n : ℝ) * ((p n : ℝ) / Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)) := by
      filter_upwards [hp_lower, hlog_rpow, Filter.eventually_ge_atTop 2] with
        n ⟨hp_ge, _⟩ hlog hn2
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hdiv : C'⁻¹ / (n : ℝ) ^ (3 / 4 * ((r : ℝ) - 1)) ≤ (p n : ℝ) / Real.log (n : ℝ) := by
        have h1 : C'⁻¹ / (n : ℝ) ^ (((r : ℝ) - 1) / 2) ≤ (p n : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          calc C'⁻¹ = C'⁻¹ * 1 := (mul_one _).symm
            _ ≤ C'⁻¹ * (C' * (p n : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2)) := by
                have : 1 ≤ C' * (p n : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) :=
                  (div_le_iff₀ (by positivity)).mp hp_ge
                exact mul_le_mul_of_nonneg_left this (by positivity)
            _ = (p n : ℝ) * (n : ℝ) ^ (((r : ℝ) - 1) / 2) := by
                field_simp [hC'_pos.ne']
        have hprod : (n : ℝ) ^ (((r : ℝ) - 1) / 2) * (n : ℝ) ^ (((r : ℝ) - 1) / 4) =
            (n : ℝ) ^ (3 / 4 * ((r : ℝ) - 1)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        calc C'⁻¹ / (n : ℝ) ^ (3 / 4 * ((r : ℝ) - 1))
            = (C'⁻¹ / (n : ℝ) ^ (((r : ℝ) - 1) / 2)) / (n : ℝ) ^ (((r : ℝ) - 1) / 4) := by
              rw [div_div, hprod]
          _ ≤ (p n : ℝ) / Real.log (n : ℝ) :=
              div_le_div₀ (by positivity) h1 hlog_pos hlog
      have hrp := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / ((r : ℝ) - 1))
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
        show 3 / 4 * ((r : ℝ) - 1) * (1 / ((r : ℝ) - 1)) = 3 / 4 by
          field_simp [hr1_pos.ne']] at hrp
      have h_n : (n : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [div_eq_iff (by positivity), ← Real.rpow_add hn_pos,
          show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
      calc c₁ * (C'⁻¹) ^ (1 / ((r : ℝ) - 1)) * (n : ℝ) ^ (1 / 4 : ℝ)
          = c₁ * (n : ℝ) * ((C'⁻¹) ^ (1 / ((r : ℝ) - 1)) / (n : ℝ) ^ (3 / 4 : ℝ)) := by
            rw [← h_n]; ring
        _ ≤ c₁ * (n : ℝ) * ((p n : ℝ) / Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hrp (by positivity)
    exact Filter.tendsto_atTop_mono' Filter.atTop h_lb
      (Filter.Tendsto.const_mul_atTop (by positivity)
        ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop))
  filter_upwards [Filter.eventually_ge_atTop 2, hp_lower, hu_top.eventually_ge_atTop 1,
    htarget_top.eventually_ge_atTop 1] with n hn2 ⟨_, hpn⟩ hu1 htarget1 H hjump
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hd1 : 1 ≤ d n := Nat.one_le_cast.mp (hu1.trans (Nat.le_ceil _))
  have hdet := div_le_maxOrderedLoosePathLength_of_hasMinJumpProperty hjump hr hd1 (by omega)
  have hd_pos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr hd1
  have hd_ub : (d n : ℝ) ≤ 2 * u n := by
    have hceil_lt : (d n : ℝ) < u n + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hn_sub : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
    linarith
  have hu_eq : u n = ((r : ℝ) - 1) * (2 : ℝ) ^ (1 / ((r : ℝ) - 1)) *
      (Real.log (n : ℝ) / (p n : ℝ)) ^ (1 / ((r : ℝ) - 1)) := by
    dsimp only [u]
    rw [show 2 * Real.log (n : ℝ) / (p n : ℝ) = 2 * (Real.log (n : ℝ) / (p n : ℝ)) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
    ring
  have hinv_rpow : ((Real.log (n : ℝ) / (p n : ℝ)) ^ (1 / ((r : ℝ) - 1)))⁻¹ =
      ((p n : ℝ) / Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)) := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  have h_div_ge : 2 * (c₁ * (n : ℝ) * ((p n : ℝ) / Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1))) ≤
      ((n - 1 : ℕ) : ℝ) / (d n : ℝ) := by
    have h2rp : (2 : ℝ) ^ (1 / ((r : ℝ) - 1)) ≠ 0 := by positivity
    have hlogp_ne : (Real.log (n : ℝ) / (p n : ℝ)) ^ (1 / ((r : ℝ) - 1)) ≠ 0 := by positivity
    calc 2 * (c₁ * (n : ℝ) * ((p n : ℝ) / Real.log (n : ℝ)) ^ (1 / ((r : ℝ) - 1)))
        = ((n : ℝ) / 2) / (2 * u n) := by
          rw [hu_eq, ← hinv_rpow]
          dsimp only [c₁]
          field_simp [hr1_pos.ne', h2rp, hlogp_ne]
          ring
      _ ≤ ((n - 1 : ℕ) : ℝ) / (d n : ℝ) :=
          div_le_div₀ (by positivity) hn_sub hd_pos hd_ub
  have h_nat_div : ((n - 1 : ℕ) : ℝ) / (d n : ℝ) - 1 < (((n - 1) / d n : ℕ) : ℝ) :=
    real_div_sub_one_lt_nat_div hd1
  have h_max : (((n - 1) / d n : ℕ) : ℝ) ≤ (maxOrderedLoosePathLength H : ℝ) :=
    Nat.cast_le.mpr hdet
  linarith

end GreedyExtraction

end Papers.arxiv_2504_12196
