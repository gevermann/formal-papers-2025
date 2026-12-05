module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Matthew Kwan, Lisa Sauermann,
   "Exponential anticoncentration of the permanent", arXiv:2509.22577,
   https://arxiv.org/abs/2509.22577. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22577.HardBound
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Data.Set.Card

/-!
# Main Permanent Anticoncentration Theorems and Exponential Range

Formalizes Sections 1, 2, and 4 of `arXiv:2509.22577`:
1. The recursive anticoncentration bound `inductive_bound_pos` (`thm:inductive` for `1 ≤ t`)
   obtained by combining `easy_bound_inter`, `easy_bound_inter_good`, `markov_bound`, and
   `hard_bound`.
2. Exponential decay `permMaxConc_exp_decay` of `permMaxConc p n`, defining `permExpConst p`,
   and extending `inductive_bound` (`thm:inductive`) to all `t : ℕ` including `t = 0`.
3. The main theorem `main_theorem_at_const` / `main_theorem` (`thm:main`), the uniform `±1`
   entry law `signEntryLaw` / `uniformSignMatLaw` and `baby_main_theorem` (`thm:baby-main`), and
   the permanent range lower bound `exponential_range` (`cor:exponential-range`).
4. Non-vacuity witness `main_theorem_nonvacuity_witness`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_22577

/-! ### 1. Positive-`t` Inductive Recursive Bound (`thm:inductive` for `1 ≤ t`) -/

section InductiveBoundPos

private def αDown (α : ℝ) (t : ℕ) : ℕ → ℝ
  | 0 => α
  | k + 1 => αDown α t k / (4 * ((t - k : ℕ) : ℝ))

private def αAt (α : ℝ) (t s : ℕ) : ℝ := αDown α t (t - s)

private lemma αAt_self (α : ℝ) (t : ℕ) : αAt α t t = α := by simp [αAt, αDown]

private lemma αAt_sub_one {α : ℝ} {t s : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    αAt α t (s - 1) = αAt α t s / (4 * (s : ℝ)) := by
  have hk : t - (s - 1) = (t - s) + 1 := by omega
  have hsub : t - (t - s) = s := by omega
  rw [αAt, hk, αDown, hsub]; rfl

private lemma αDown_pos_le {α : ℝ} (hα : 0 < α) {t k : ℕ} (hk : k ≤ t) :
    0 < αDown α t k ∧ αDown α t k ≤ α := by
  induction k with
  | zero => exact ⟨hα, le_rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
    have hden : (1 : ℝ) ≤ 4 * ((t - k : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((t - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - k)
      linarith
    refine ⟨div_pos ih1 (by linarith), (div_le_self ih1.le hden).trans ih2⟩

private lemma αAt_pos_le {α : ℝ} (hα : 0 < α) (t s : ℕ) :
    0 < αAt α t s ∧ αAt α t s ≤ α :=
  αDown_pos_le hα (Nat.sub_le t s)

private lemma measureReal_compl_inter_le_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (E : ℕ → Set Ω) {a b : ℕ} (hab : a ≤ b) :
    P.real ((E a)ᶜ ∩ E b) ≤ ∑ s ∈ Finset.Icc (a + 1) b, P.real ((E (s - 1))ᶜ ∩ E s) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hsub : (E a)ᶜ ∩ E (b + 1) ⊆ ((E a)ᶜ ∩ E b) ∪ ((E b)ᶜ ∩ E (b + 1)) := fun ω hω ↦ by
      by_cases hb : ω ∈ E b
      · exact Or.inl ⟨hω.1, hb⟩
      · exact Or.inr ⟨hb, hω.2⟩
    have h1 := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    have hnot : b + 1 ∉ Finset.Icc (a + 1) b := by simp
    have hIcc : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert hnot]
    simp only [Nat.add_sub_cancel]
    linarith

private lemma exists_hard_bound_for_finset {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ s ∈ S, 0 < f s) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, 1 ≤ N ∧ ∀ s ∈ S,
      ∀ {n T : ℕ}, N ≤ n → 1 ≤ s → s ≤ n →
        ∀ (Afix : Matrix (Fin T) (Fin (n + T)) ℝ), hasTrailingNonzeroPerm Afix →
        ∀ (μ : Fin n → Fin (n + T) → Measure ℝ), IsValidEntryLaws p μ → ∀ z : ℝ,
          (matLaw μ).real ((eventGoodZ Afix z (s - 1) 0)ᶜ ∩ eventGoodZ Afix 0 s (f s)) ≤
            (matLaw μ).real ((eventGoodZ Afix z (s - 1) (f s / (4 * s)))ᶜ ∩
              eventGoodZ Afix 0 s (f s)) ∧
          (matLaw μ).real ((eventGoodZ Afix z (s - 1) (f s / (4 * s)))ᶜ ∩
              eventGoodZ Afix 0 s (f s)) ≤
            f s * p ^ s * permMaxConc p (n - s) + Real.exp (-c * (n : ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 1, le_rfl, fun _ hs ↦ by simp at hs⟩
  | @insert a S ha ih =>
    obtain ⟨c₁, hc₁, N₁, hN₁, hS⟩ := ih fun s hs ↦ hf s (Finset.mem_insert_of_mem hs)
    obtain ⟨c₂, hc₂, N₂, hN₂, ha_bd⟩ := hard_bound hp₀ hp₁ (hf a (Finset.mem_insert_self a S))
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max N₁ N₂, le_trans hN₁ (le_max_left _ _), ?_⟩
    intro s hs n T hn hs1 hsn Afix hA μ hμ z
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · obtain ⟨h1, h2⟩ := ha_bd (le_trans (le_max_right _ _) hn) hs1 hsn Afix hA μ hμ z
      refine ⟨h1, h2.trans ?_⟩
      gcongr; exact min_le_right c₁ c₂
    · obtain ⟨h1, h2⟩ := hS s hs' (le_trans (le_max_left _ _) hn) hs1 hsn Afix hA μ hμ z
      refine ⟨h1, h2.trans ?_⟩
      gcongr; exact min_le_left c₁ c₂

private lemma nat_mul_exp_neg_le {c₀ : ℝ} (hc₀ : 0 < c₀) {n : ℕ}
    (hn : Nat.ceil (8 / c₀ ^ 2) + 1 ≤ n) :
    (n : ℝ) * Real.exp (-c₀ * (n : ℝ)) ≤ Real.exp (-(c₀ / 2) * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hceil : 8 / c₀ ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (8 / c₀ ^ 2) ≤ n))
  have hx : 0 ≤ (c₀ / 2) * (n : ℝ) := by positivity
  have htaylor := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at htaylor
  have hquad : (n : ℝ) ≤ ((c₀ / 2) * (n : ℝ)) ^ 2 / 2 := by
    have h8 : 8 ≤ c₀ ^ 2 * (n : ℝ) := by
      linarith [(div_le_iff₀ (sq_pos_of_pos hc₀)).mp hceil]
    nlinarith
  have hexp_n : (n : ℝ) ≤ Real.exp ((c₀ / 2) * (n : ℝ)) := by linarith
  calc
    (n : ℝ) * Real.exp (-c₀ * (n : ℝ))
        ≤ Real.exp ((c₀ / 2) * (n : ℝ)) * Real.exp (-c₀ * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hexp_n (Real.exp_pos _).le
    _ = Real.exp (-(c₀ / 2) * (n : ℝ)) := by rw [← Real.exp_add]; ring_nf

private lemma last_rows_compl_inter_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {n T t : ℕ}
    (ht : 1 ≤ t) (htn : t ≤ n) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    {Afix : Matrix (Fin T) (Fin (n + T)) ℝ} (hA : hasTrailingNonzeroPerm Afix)
    {μ : Fin n → Fin (n + T) → Measure ℝ} (hμ : IsValidEntryLaws p μ) (z : ℝ) :
    (matLaw μ).real
        ((eventGoodZ Afix z 0 0)ᶜ ∩ (eventGoodZ Afix 0 t 0 \ eventGoodZ Afix 0 t α)) ≤
      (1 + 2 * α) * tau p * permMaxConc p (n - t) := by
  have := isProbabilityMeasure_matLaw hμ
  let Gt := eventGoodZ Afix 0 t 0 \ eventGoodZ Afix 0 t α
  let goodMid (k : ℕ) := Gt ∩ ⋂ j ∈ Finset.Icc k t, eventGoodZ Afix 0 j 0
  have hGt_meas : MeasurableSet Gt :=
    (measurableSet_eventGoodZ Afix 0 t 0).diff (measurableSet_eventGoodZ Afix 0 t α)
  have hgood_meas (k : ℕ) : MeasurableSet (goodMid k) :=
    hGt_meas.inter (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_eventGoodZ Afix 0 j 0)
  have hgood_sub (k : ℕ) (hk : k ≤ t) : goodMid k ⊆ eventGoodZ Afix 0 k 0 := fun _ hx ↦
    mem_iInter₂.mp hx.2 k (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
  have hgood_indep (k : ℕ) (hk : k ≤ t) (A₁ A₂ : Fin n → Fin (n + T) → ℝ)
      (h : ∀ r : Fin n, r.1 < n - k → A₁ r = A₂ r) : A₁ ∈ goodMid k ↔ A₂ ∈ goodMid k := by
    have hGt_ind : A₁ ∈ Gt ↔ A₂ ∈ Gt := and_congr
      (eventGoodZ_indep_of_ge Afix 0 t 0 fun r hr ↦ h r (by omega))
      (not_congr (eventGoodZ_indep_of_ge Afix 0 t α fun r hr ↦ h r (by omega)))
    simp only [goodMid, mem_inter_iff, mem_iInter]
    exact and_congr hGt_ind (forall₂_congr fun j hj ↦
      eventGoodZ_indep_of_ge Afix 0 j 0 fun r hr ↦ h r (by have := (Finset.mem_Icc.mp hj).1; omega))
  have hstep (m : ℕ) (hm : m < t) :
      (∏ k ∈ Finset.range m, (1 - p ^ (t - k))) * (matLaw μ).real Gt ≤
        (matLaw μ).real (goodMid (t - m)) := by
    induction m with
    | zero =>
      rw [Finset.prod_range_zero, one_mul, Nat.sub_zero]
      have hEq : goodMid t = Gt := by
        ext x; simp only [goodMid, mem_inter_iff, mem_iInter, Finset.mem_Icc,
          and_iff_left_iff_imp]
        intro hx j ⟨hj1, hj2⟩
        rw [show j = t by omega]; exact hx.1
      rw [hEq]
    | succ m ih =>
      have ih' := ih (Nat.lt_of_succ_lt hm)
      let s : ℕ := t - m
      have hbound := easy_bound_inter_good (by omega : 1 ≤ s) (by omega : s ≤ n) 0 hμ
        (hgood_meas s) (hgood_sub s (Nat.sub_le t m)) (hgood_indep s (Nat.sub_le t m))
      have hEq : eventGoodZ Afix 0 (s - 1) 0 ∩ goodMid s = goodMid (s - 1) := by
        ext x; simp only [goodMid, mem_inter_iff, mem_iInter, Finset.mem_Icc]
        refine ⟨fun ⟨h0, hxGt, hs⟩ ↦ ⟨hxGt, fun j ⟨hj1, hj2⟩ ↦ (eq_or_lt_of_le hj1).elim
          (· ▸ h0) fun h ↦ hs j ⟨by omega, hj2⟩⟩,
          fun ⟨hxGt, h⟩ ↦ ⟨h (s - 1) ⟨le_rfl, by omega⟩, hxGt,
            fun j ⟨hj1, hj2⟩ ↦ h j ⟨by omega, hj2⟩⟩⟩
      rw [hEq] at hbound
      rw [Finset.prod_range_succ, mul_comm _ (1 - p ^ s), mul_assoc,
        show t - (m + 1) = s - 1 by omega]
      exact (mul_le_mul_of_nonneg_left ih'
        (by linarith [(pow_le_one₀ hp₀.le hp₁.le : p ^ s ≤ 1)])).trans hbound
  have hm_one := hstep (t - 1) (by omega)
  rw [show t - (t - 1) = 1 by omega] at hm_one
  have hlast := easy_bound_inter_good (s := 1) le_rfl (by omega : 1 ≤ n) z hμ
    (hgood_meas 1) (hgood_sub 1 ht) (hgood_indep 1 ht)
  have hprod_le :
      (∏ s ∈ Finset.range t, (1 - p ^ (s + 1))) * (matLaw μ).real Gt ≤
        (matLaw μ).real (eventGoodZ Afix z 0 0 ∩ Gt) := by
    have hprod_eq : ∏ s ∈ Finset.range t, (1 - p ^ (s + 1)) =
        (1 - p ^ 1) * ∏ k ∈ Finset.range (t - 1), (1 - p ^ (t - k)) := by
      rw [← Finset.prod_range_reflect (fun k ↦ 1 - p ^ (k + 1)) t,
        Finset.prod_congr rfl fun j hj ↦ by
          rw [show t - 1 - j + 1 = t - j by have := Finset.mem_range.mp hj; omega],
        show t = (t - 1) + 1 by omega, Finset.prod_range_succ,
        show t - 1 + 1 - (t - 1) = 1 by omega, mul_comm]; rfl
    rw [hprod_eq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hm_one (by linarith)).trans
      (hlast.trans (measureReal_mono (Set.inter_subset_inter_right _ Set.inter_subset_left)
        (measure_ne_top _ _)))
  have hadd := measureReal_inter_add_sdiff (μ := matLaw μ) (s := Gt)
    (measurableSet_eventGoodZ Afix z 0 0)
  rw [Set.inter_comm Gt (eventGoodZ Afix z 0 0), Set.sdiff_eq_compl_inter] at hadd
  have hcompl_le : (matLaw μ).real ((eventGoodZ Afix z 0 0)ᶜ ∩ Gt) ≤
      (1 - ∏ s ∈ Finset.range t, (1 - p ^ (s + 1))) * (matLaw μ).real Gt := by linarith
  have hmk := (markov_bound htn hα₀ hα₁ hA hμ).2
  have hGt_le : (matLaw μ).real Gt ≤ (1 + 2 * α) * permMaxConc p (n - t) :=
    (measureReal_mono (fun _ (hx : _ ∈ Gt) ↦ hx.2) (measure_ne_top _ _)).trans hmk
  calc
    (matLaw μ).real ((eventGoodZ Afix z 0 0)ᶜ ∩ Gt)
        ≤ (1 - ∏ s ∈ Finset.range t, (1 - p ^ (s + 1))) * (matLaw μ).real Gt := hcompl_le
    _ ≤ tau p * (matLaw μ).real Gt :=
        mul_le_mul_of_nonneg_right (one_sub_prod_le_tau hp₀ hp₁ t) measureReal_nonneg
    _ ≤ tau p * ((1 + 2 * α) * permMaxConc p (n - t)) :=
        mul_le_mul_of_nonneg_left hGt_le (tau_nonneg hp₀ hp₁)
    _ = (1 + 2 * α) * tau p * permMaxConc p (n - t) := by ring

/-- Positive-`t` recursive anticoncentration bound (`thm:inductive` for `1 ≤ t`,
`main.tex:706-743`). -/
theorem inductive_bound_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {t : ℕ} (ht : 1 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
      permMaxConc p n ≤
        Real.exp (-δ * (n : ℝ)) +
          ε * ∑ s ∈ Finset.Icc 1 t, p ^ s * permMaxConc p (n - s) +
          (1 + ε) * tau p * permMaxConc p (n - t) +
          (1 + ε) * ∑ s ∈ Finset.Icc (t + 1) n, p ^ s * permMaxConc p (n - s) := by
  let α : ℝ := min (ε / 3) (1 / 4)
  have hα₀ : 0 < α := lt_min (by positivity) (by norm_num)
  have hα₁ : α < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hα_le : α ≤ ε / 3 := min_le_left _ _
  have hα_two : 1 + 2 * α ≤ 1 + ε := by linarith
  have hα_three : 1 + 3 * α ≤ 1 + ε := by linarith
  obtain ⟨c_α, hc_α, N_α, hN_α, hhard_α⟩ := hard_bound hp₀ hp₁ hα₀
  obtain ⟨c_f, hc_f, N_f, hN_f, hhard_f⟩ := exists_hard_bound_for_finset hp₀ hp₁
    (Finset.Icc 1 t) (αAt α t) fun s _ ↦ (αAt_pos_le hα₀ t s).1
  let c₀ : ℝ := min c_α c_f
  have hc₀ : 0 < c₀ := lt_min hc_α hc_f
  let N₀ : ℕ := max (t + 1) (max N_α N_f)
  let δ : ℝ := c₀ / 2
  let N : ℕ := max N₀ (Nat.ceil (8 / c₀ ^ 2) + 1)
  refine ⟨δ, by positivity, N, fun {n} hn ↦ ?_⟩
  have hn_t1 : t + 1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn_α : N_α ≤ n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hn)
  have hn_f : N_f ≤ n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hn)
  have hn_ceil : Nat.ceil (8 / c₀ ^ 2) + 1 ≤ n := (le_max_right _ _).trans hn
  have htn : t ≤ n := by omega
  have hRHS_nonneg : 0 ≤ Real.exp (-δ * (n : ℝ)) +
      ε * ∑ s ∈ Finset.Icc 1 t, p ^ s * permMaxConc p (n - s) +
      (1 + ε) * tau p * permMaxConc p (n - t) +
      (1 + ε) * ∑ s ∈ Finset.Icc (t + 1) n, p ^ s * permMaxConc p (n - s) := by
    have hsum1 : 0 ≤ ∑ s ∈ Finset.Icc 1 t, p ^ s * permMaxConc p (n - s) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hp₀.le _) (permMaxConc_nonneg _ _)
    have hsum2 : 0 ≤ ∑ s ∈ Finset.Icc (t + 1) n, p ^ s * permMaxConc p (n - s) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hp₀.le _) (permMaxConc_nonneg _ _)
    have htau := tau_nonneg hp₀ hp₁
    have hconc := permMaxConc_nonneg p (n - t)
    have hterm : 0 ≤ (1 + ε) * tau p * permMaxConc p (n - t) := by positivity
    linarith [Real.exp_pos (-δ * (n : ℝ)), mul_nonneg hε.le hsum1,
      mul_nonneg (by linarith : 0 ≤ 1 + ε) hsum2]
  refine permMaxConc_le_of_forall_trailing hRHS_nonneg fun T Afix μ hA hμ ↦ ?_
  have := isProbabilityMeasure_matLaw hμ
  refine ProbabilityTheory.levyConc_le_of_forall fun z ↦ ?_
  have hset_eq : {Arand : Fin n → Fin (n + T) → ℝ |
      |(concatMat Afix (Matrix.of Arand)).permanent - z| ≤ 0} =
      (eventGoodZ Afix z 0 0)ᶜ ∩ eventGoodZ Afix 0 n 0 := by
    rw [eventGoodZ_top_eq_univ hA, Set.inter_univ]
    ext Arand
    simp only [mem_ofPred_eq, mem_compl_iff, eventGoodZ_zero_zero_iff, abs_nonpos_iff, sub_eq_zero,
      not_not]
  rw [hset_eq]
  have hevent_sub : (eventGoodZ Afix z 0 0)ᶜ ∩ eventGoodZ Afix 0 n 0 ⊆
      ((eventGoodZ Afix z 0 0)ᶜ ∩ eventGoodZ Afix 0 t 0) ∪
        ((eventGoodZ Afix 0 t 0)ᶜ ∩ eventGoodZ Afix 0 n 0) := fun Arand hAr ↦ by
    by_cases htmem : Arand ∈ eventGoodZ Afix 0 t 0
    · exact Or.inl ⟨hAr.1, htmem⟩
    · exact Or.inr ⟨htmem, hAr.2⟩
  have hevent_bd : (matLaw μ).real ((eventGoodZ Afix z 0 0)ᶜ ∩ eventGoodZ Afix 0 n 0) ≤
      (matLaw μ).real ((eventGoodZ Afix z 0 0)ᶜ ∩ eventGoodZ Afix 0 t 0) +
        ∑ s ∈ Finset.Icc (t + 1) n,
          (matLaw μ).real ((eventGoodZ Afix 0 (s - 1) 0)ᶜ ∩ eventGoodZ Afix 0 s 0) := by
    have h1 := (measureReal_mono hevent_sub (measure_ne_top (matLaw μ) _)).trans
      (measureReal_union_le _ _)
    have h2 := measureReal_compl_inter_le_sum (matLaw μ) (fun s ↦ eventGoodZ Afix 0 s 0) htn
    linarith
  have hGt_split : (eventGoodZ Afix z 0 0)ᶜ ∩ eventGoodZ Afix 0 t 0 ⊆
      ((eventGoodZ Afix z 0 0)ᶜ ∩ (eventGoodZ Afix 0 t 0 \ eventGoodZ Afix 0 t α)) ∪
        ((eventGoodZ Afix z 0 0)ᶜ ∩ eventGoodZ Afix 0 t (αAt α t t)) := fun Arand hAr ↦ by
    rw [αAt_self]
    by_cases hαmem : Arand ∈ eventGoodZ Afix 0 t α
    · exact Or.inr ⟨hAr.1, hαmem⟩
    · exact Or.inl ⟨hAr.1, hAr.2, hαmem⟩
  have hlast_sub : (eventGoodZ Afix z 0 0)ᶜ ∩ eventGoodZ Afix 0 t (αAt α t t) ⊆
      ((eventGoodZ Afix z 0 0)ᶜ ∩ eventGoodZ Afix 0 1 (αAt α t 1)) ∪
        ((eventGoodZ Afix 0 1 (αAt α t 1))ᶜ ∩ eventGoodZ Afix 0 t (αAt α t t)) :=
    fun Arand hAr ↦ by
      by_cases h1mem : Arand ∈ eventGoodZ Afix 0 1 (αAt α t 1)
      · exact Or.inl ⟨hAr.1, h1mem⟩
      · exact Or.inr ⟨h1mem, hAr.2⟩
  have hGt_bd := last_rows_compl_inter_le hp₀ hp₁ ht htn hα₀ hα₁ hA hμ z
  have hterm1_bd : (matLaw μ).real ((eventGoodZ Afix z 0 0)ᶜ ∩ eventGoodZ Afix 0 1 (αAt α t 1)) ≤
      α * p ^ 1 * permMaxConc p (n - 1) + Real.exp (-c₀ * (n : ℝ)) := by
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨le_rfl, ht⟩
    obtain ⟨h1, h2⟩ := hhard_f 1 hmem hn_f le_rfl (by omega) Afix hA μ hμ z
    have hα_s := (αAt_pos_le hα₀ t 1).2
    have hexp_le : Real.exp (-c_f * (n : ℝ)) ≤ Real.exp (-c₀ * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right c_α c_f])
    have hmul_le : αAt α t 1 * p ^ 1 * permMaxConc p (n - 1) ≤
        α * p ^ 1 * permMaxConc p (n - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_s (pow_nonneg hp₀.le 1))
        (permMaxConc_nonneg _ _)
    linarith
  have hterms_bd : ∀ s ∈ Finset.Icc 2 t,
      (matLaw μ).real ((eventGoodZ Afix 0 (s - 1) (αAt α t (s - 1)))ᶜ ∩
        eventGoodZ Afix 0 s (αAt α t s)) ≤
        α * p ^ s * permMaxConc p (n - s) + Real.exp (-c₀ * (n : ℝ)) := by
    intro s hs
    have hs_ge : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_le : s ≤ t := (Finset.mem_Icc.mp hs).2
    have hmem : s ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, hs_le⟩
    obtain ⟨_, h2⟩ := hhard_f s hmem hn_f (by omega) (by omega) Afix hA μ hμ 0
    rw [← αAt_sub_one (by omega : 1 ≤ s) hs_le] at h2
    have hα_s := (αAt_pos_le hα₀ t s).2
    have hexp_le : Real.exp (-c_f * (n : ℝ)) ≤ Real.exp (-c₀ * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right c_α c_f])
    have hmul_le : αAt α t s * p ^ s * permMaxConc p (n - s) ≤
        α * p ^ s * permMaxConc p (n - s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_s (pow_nonneg hp₀.le s))
        (permMaxConc_nonneg _ _)
    linarith
  have hlast_rows_sum :
      (matLaw μ).real ((eventGoodZ Afix z 0 0)ᶜ ∩ eventGoodZ Afix 0 t (αAt α t t)) ≤
        (∑ s ∈ Finset.Icc 1 t, α * p ^ s * permMaxConc p (n - s)) +
          (t : ℝ) * Real.exp (-c₀ * (n : ℝ)) := by
    have hsplit_m := (measureReal_mono hlast_sub (measure_ne_top (matLaw μ) _)).trans
      (measureReal_union_le _ _)
    have htail_m := measureReal_compl_inter_le_sum (matLaw μ)
      (fun s ↦ eventGoodZ Afix 0 s (αAt α t s)) ht
    have hsum_le : ∑ s ∈ Finset.Icc 2 t,
        (matLaw μ).real ((eventGoodZ Afix 0 (s - 1) (αAt α t (s - 1)))ᶜ ∩
          eventGoodZ Afix 0 s (αAt α t s)) ≤
        ∑ s ∈ Finset.Icc 2 t, (α * p ^ s * permMaxConc p (n - s) + Real.exp (-c₀ * (n : ℝ))) :=
      Finset.sum_le_sum hterms_bd
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_le
    have hIcc1 : Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 t := by simp
    rw [hIcc1, Finset.sum_insert h1not]
    have hcast : (1 : ℝ) + ((t + 1 - 2 : ℕ) : ℝ) = (t : ℝ) := by
      have hcard : 1 + (t + 1 - 2) = t := by omega
      exact_mod_cast hcard
    have htail_m' : (matLaw μ).real ((eventGoodZ Afix 0 1 (αAt α t 1))ᶜ ∩
        eventGoodZ Afix 0 t (αAt α t t)) ≤
        ∑ s ∈ Finset.Icc 2 t, (matLaw μ).real
          ((eventGoodZ Afix 0 (s - 1) (αAt α t (s - 1)))ᶜ ∩ eventGoodZ Afix 0 s (αAt α t s)) :=
      htail_m
    rw [← hcast, add_mul, one_mul]
    linarith
  have hGt_total : (matLaw μ).real ((eventGoodZ Afix z 0 0)ᶜ ∩ eventGoodZ Afix 0 t 0) ≤
      (1 + ε) * tau p * permMaxConc p (n - t) +
        ε * (∑ s ∈ Finset.Icc 1 t, p ^ s * permMaxConc p (n - s)) +
        (t : ℝ) * Real.exp (-c₀ * (n : ℝ)) := by
    have hsplit_gt :=
      (measureReal_mono hGt_split (measure_ne_top (matLaw μ) _)).trans (measureReal_union_le _ _)
    have htau_le : (1 + 2 * α) * tau p * permMaxConc p (n - t) ≤
        (1 + ε) * tau p * permMaxConc p (n - t) := by
      gcongr
      · exact permMaxConc_nonneg _ _
      · exact tau_nonneg hp₀ hp₁
    have hsum_α : ∑ s ∈ Finset.Icc 1 t, α * p ^ s * permMaxConc p (n - s) =
        α * ∑ s ∈ Finset.Icc 1 t, p ^ s * permMaxConc p (n - s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
    have hsum_ε : α * ∑ s ∈ Finset.Icc 1 t, p ^ s * permMaxConc p (n - s) ≤
        ε * ∑ s ∈ Finset.Icc 1 t, p ^ s * permMaxConc p (n - s) := by
      gcongr
      · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hp₀.le _) (permMaxConc_nonneg _ _)
      · linarith
    linarith
  have hupper_bd : ∀ s ∈ Finset.Icc (t + 1) n,
      (matLaw μ).real ((eventGoodZ Afix 0 (s - 1) 0)ᶜ ∩ eventGoodZ Afix 0 s 0) ≤
        (1 + ε) * (p ^ s * permMaxConc p (n - s)) + Real.exp (-c₀ * (n : ℝ)) := by
    intro s hs
    have hs_ge : t + 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_le : s ≤ n := (Finset.mem_Icc.mp hs).2
    have hsplit_s : (eventGoodZ Afix 0 (s - 1) 0)ᶜ ∩ eventGoodZ Afix 0 s 0 ⊆
        ((eventGoodZ Afix 0 (s - 1) 0)ᶜ ∩ (eventGoodZ Afix 0 s 0 \ eventGoodZ Afix 0 s α)) ∪
          ((eventGoodZ Afix 0 (s - 1) 0)ᶜ ∩ eventGoodZ Afix 0 s α) := fun Arand hAr ↦ by
      by_cases hαmem : Arand ∈ eventGoodZ Afix 0 s α
      · exact Or.inr ⟨hAr.1, hαmem⟩
      · exact Or.inl ⟨hAr.1, hAr.2, hαmem⟩
    have hm_split :=
      (measureReal_mono hsplit_s (measure_ne_top (matLaw μ) _)).trans (measureReal_union_le _ _)
    let Gs := eventGoodZ Afix 0 s 0 \ eventGoodZ Afix 0 s α
    have hGs_meas : MeasurableSet Gs :=
      (measurableSet_eventGoodZ Afix 0 s 0).diff (measurableSet_eventGoodZ Afix 0 s α)
    have hGs_ind : ∀ A₁ A₂ : Fin n → Fin (n + T) → ℝ,
        (∀ r : Fin n, r.1 < n - s → A₁ r = A₂ r) → (A₁ ∈ Gs ↔ A₂ ∈ Gs) := fun A₁ A₂ h ↦
      and_congr (eventGoodZ_indep_of_ge Afix 0 s 0 h)
        (not_congr (eventGoodZ_indep_of_ge Afix 0 s α h))
    have heasy := easy_bound_inter (by omega : 1 ≤ s) hs_le 0 hμ hGs_meas Set.sdiff_subset hGs_ind
    have hmk := (markov_bound hs_le hα₀ hα₁ hA hμ).2
    have hGs_bd : (matLaw μ).real Gs ≤ (1 + 2 * α) * permMaxConc p (n - s) :=
      (measureReal_mono (fun _ (hx : _ ∈ Gs) ↦ hx.2) (measure_ne_top _ _)).trans hmk
    have hfirst : (matLaw μ).real ((eventGoodZ Afix 0 (s - 1) 0)ᶜ ∩ Gs) ≤
        (1 + 2 * α) * (p ^ s * permMaxConc p (n - s)) := by
      have := mul_le_mul_of_nonneg_left hGs_bd (pow_nonneg hp₀.le s)
      linarith
    obtain ⟨hhard1, hhard2⟩ := hhard_α hn_α (by omega : 1 ≤ s) hs_le Afix hA μ hμ 0
    have hexp_le : Real.exp (-c_α * (n : ℝ)) ≤ Real.exp (-c₀ * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left c_α c_f])
    have hsecond : (matLaw μ).real ((eventGoodZ Afix 0 (s - 1) 0)ᶜ ∩ eventGoodZ Afix 0 s α) ≤
        α * (p ^ s * permMaxConc p (n - s)) + Real.exp (-c₀ * (n : ℝ)) := by linarith
    have hcomb : (1 + 2 * α) * (p ^ s * permMaxConc p (n - s)) +
        α * (p ^ s * permMaxConc p (n - s)) ≤ (1 + ε) * (p ^ s * permMaxConc p (n - s)) := by
      have hpnc : 0 ≤ p ^ s * permMaxConc p (n - s) :=
        mul_nonneg (pow_nonneg hp₀.le s) (permMaxConc_nonneg _ _)
      nlinarith
    linarith
  have hupper_sum : ∑ s ∈ Finset.Icc (t + 1) n,
        (matLaw μ).real ((eventGoodZ Afix 0 (s - 1) 0)ᶜ ∩ eventGoodZ Afix 0 s 0) ≤
      (1 + ε) * ∑ s ∈ Finset.Icc (t + 1) n, p ^ s * permMaxConc p (n - s) +
        ((n - t : ℕ) : ℝ) * Real.exp (-c₀ * (n : ℝ)) := by
    have hsum := Finset.sum_le_sum hupper_bd
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      show n + 1 - (t + 1) = n - t by omega, nsmul_eq_mul] at hsum
    exact hsum
  have htn_sum : (t : ℝ) * Real.exp (-c₀ * (n : ℝ)) +
      ((n - t : ℕ) : ℝ) * Real.exp (-c₀ * (n : ℝ)) = (n : ℝ) * Real.exp (-c₀ * (n : ℝ)) := by
    have hadd : t + (n - t) = n := Nat.add_sub_of_le htn
    have hcast : (t : ℝ) + ((n - t : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hadd
    rw [← add_mul, hcast]
  have hexp_err := nat_mul_exp_neg_le hc₀ hn_ceil
  change (matLaw μ).real ((eventGoodZ Afix z 0 0)ᶜ ∩ eventGoodZ Afix 0 n 0) ≤ _
  linarith

end InductiveBoundPos

/-! ### 2. Exponential Decay of `permMaxConc p n` and Complete `thm:inductive` -/

section ExpDecay

private lemma geom_Icc_one_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ s ∈ Finset.Icc 1 n, r ^ s ≤ (1 - r)⁻¹ := by
  have hIcc : Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨s - 1, by omega, by omega⟩, fun ⟨k, hk, hks⟩ ↦ by subst hks; omega⟩
  rw [hIcc, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, pow_succ', ← Finset.mul_sum]
  have hgeom : ∑ x ∈ Finset.range n, r ^ x ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div (1 - r)]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) (sub_pos.mpr hr1).le
  calc
    r * ∑ x ∈ Finset.range n, r ^ x ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom hr0
    _ ≤ 1 * (1 - r)⁻¹ :=
      mul_le_mul_of_nonneg_right hr1.le (inv_nonneg.mpr (sub_pos.mpr hr1).le)
    _ = (1 - r)⁻¹ := one_mul _

private lemma geom_Icc_shift_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {t n : ℕ} (htn : t ≤ n) :
    ∑ s ∈ Finset.Icc (t + 1) n, r ^ s ≤ r ^ t * (1 - r)⁻¹ := by
  have hIcc : Finset.Icc (t + 1) n = (Finset.range (n - t)).map (addLeftEmbedding (t + 1)) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨s - (t + 1), by omega, by omega⟩, fun ⟨k, hk, hks⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_map]
  simp_rw [addLeftEmbedding_apply, pow_add r (t + 1), ← Finset.mul_sum]
  have hgeom : ∑ x ∈ Finset.range (n - t), r ^ x ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div (1 - r)]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (n - t)]) (sub_pos.mpr hr1).le
  have hpow : r ^ (t + 1) ≤ r ^ t := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr0 t) hr1.le
  calc
    r ^ (t + 1) * ∑ x ∈ Finset.range (n - t), r ^ x
        ≤ r ^ (t + 1) * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr0 _)
    _ ≤ r ^ t * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr (sub_pos.mpr hr1).le)

/-- Exponential decay of `permMaxConc p n` (`main.tex:342-361`) for `0 < p < 1`. -/
theorem permMaxConc_exp_decay {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, permMaxConc p n ≤ Real.exp (-c * (n : ℝ)) := by
  have htau0 : 0 ≤ tau p := tau_nonneg hp₀ hp₁
  have htau1 : tau p < 1 := tau_lt_one hp₀ hp₁
  let μ₀ : ℝ := (1 - tau p) / 6
  have hμ₀_pos : 0 < μ₀ := by dsimp [μ₀]; linarith
  have hμ₀_le : μ₀ ≤ 1 / 6 := by dsimp [μ₀]; linarith
  have htau_lt : tau p < 1 - 5 * μ₀ := by dsimp [μ₀]; linarith
  have h1m4_pos : 0 < 1 - 4 * μ₀ := by linarith
  have h1m3_pos : 0 < 1 - 3 * μ₀ := by linarith
  let r : ℝ := Real.sqrt p
  have hr0 : 0 < r := Real.sqrt_pos.mpr hp₀
  have hr1 : r < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num; exact hp₁)
  have hr_sq : r * r = p := Real.mul_self_sqrt hp₀.le
  let ε : ℝ := min ((1 - r) * μ₀ / 2) (μ₀ / 2)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_sqrt : ε < (1 - r) * μ₀ :=
    (min_le_left _ _).trans_lt (by linarith [mul_pos h1mr_pos hμ₀_pos])
  have hε_tau : (1 + ε) * tau p ≤ 1 - 4 * μ₀ := by
    have hε_half : ε ≤ μ₀ / 2 := min_le_right _ _
    have h1 : (1 + ε) * tau p ≤ (1 + μ₀ / 2) * (1 - 5 * μ₀) :=
      mul_le_mul (by linarith) htau_lt.le htau0 (by positivity)
    nlinarith
  obtain ⟨t₀, ht₀⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).eventually_lt_const
    (mul_pos h1mr_pos hμ₀_pos) |>.exists
  let t : ℕ := max t₀ 1
  have ht1 : 1 ≤ t := le_max_right _ _
  have hrt : r ^ t < (1 - r) * μ₀ :=
    (pow_le_pow_of_le_one hr0.le hr1.le (le_max_left t₀ 1)).trans_lt ht₀
  obtain ⟨δ, hδ, N₀, hbd⟩ := inductive_bound_pos hp₀ hp₁ ht1 hε_pos
  let N : ℕ := max N₀ (max t (max 1 (Nat.ceil (2 / (δ * μ₀)) + 1)))
  have hN_N₀ : N₀ ≤ N := le_max_left _ _
  have hN_t : t ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN_1 : 1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hN_ceil : Nat.ceil (2 / (δ * μ₀)) + 1 ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hN_exp : Real.exp (-δ * (N : ℝ) / 2) ≤ μ₀ := by
    have h1 : 2 / (δ * μ₀) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / (δ * μ₀)) ≤ N))
    have h2 : 1 / μ₀ ≤ (δ / 2) * (N : ℝ) := by
      have := (div_le_iff₀ (mul_pos hδ hμ₀_pos)).mp h1
      rw [div_le_iff₀ hμ₀_pos]; linarith
    have h3 : 1 / μ₀ ≤ Real.exp ((δ / 2) * (N : ℝ)) :=
      h2.trans (by linarith [Real.add_one_le_exp ((δ / 2) * (N : ℝ))])
    have h4 : (Real.exp ((δ / 2) * (N : ℝ)))⁻¹ ≤ (1 / μ₀)⁻¹ :=
      inv_anti₀ (div_pos one_pos hμ₀_pos) h3
    rw [← Real.exp_neg, inv_div, div_one] at h4
    exact le_trans (by ring_nf; rfl) h4
  let baseDecay (k : ℕ) : ℝ := (-Real.log (max (permMaxConc p k) (1 / 2))) / (k : ℝ)
  have hbase_pos (k : ℕ) (hk1 : 1 ≤ k) : 0 < baseDecay k := by
    have hm1 : max (permMaxConc p k) (1 / 2) < 1 :=
      max_lt (prop_easy_lt_one hp₀ hp₁ hk1) (by norm_num)
    have hm0 : 0 < max (permMaxConc p k) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    exact div_pos (neg_pos.mpr (Real.log_neg hm0 hm1)) (Nat.cast_pos.mpr hk1)
  have hIcc_ne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN_1⟩⟩
  let c₁ : ℝ := (Finset.Icc 1 N).inf' hIcc_ne baseDecay
  have hc₁ : 0 < c₁ := (Finset.lt_inf'_iff hIcc_ne).mpr fun k hk ↦
    hbase_pos k (Finset.mem_Icc.mp hk).1
  let c₂ : ℝ := Real.log (r⁻¹)
  have hc₂ : 0 < c₂ := Real.log_pos ((one_lt_inv₀ hr0).mpr hr1)
  let c₃ : ℝ := Real.log ((1 - 3 * μ₀) / (1 - 4 * μ₀)) / (t : ℝ)
  have hc₃ : 0 < c₃ := div_pos (Real.log_pos ((one_lt_div h1m4_pos).mpr (by linarith)))
    (Nat.cast_pos.mpr ht1)
  let c : ℝ := min c₁ (min (δ / 2) (min c₂ c₃))
  have hc_pos : 0 < c := lt_min hc₁ (lt_min (by positivity) (lt_min hc₂ hc₃))
  have hc_le_δ : c ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_exp_r : Real.exp c ≤ r⁻¹ := by
    rw [← Real.exp_log (inv_pos.mpr hr0)]
    exact Real.exp_le_exp.mpr
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc_t_bd : (1 - 4 * μ₀) * Real.exp (c * (t : ℝ)) ≤ 1 - 3 * μ₀ := by
    have hct : c * (t : ℝ) ≤ Real.log ((1 - 3 * μ₀) / (1 - 4 * μ₀)) :=
      (le_div_iff₀ (Nat.cast_pos.mpr ht1)).mp
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hexp : Real.exp (c * (t : ℝ)) ≤ (1 - 3 * μ₀) / (1 - 4 * μ₀) := by
      rw [← Real.exp_log (div_pos h1m3_pos h1m4_pos)]
      exact Real.exp_le_exp.mpr hct
    exact (mul_le_mul_of_nonneg_left hexp h1m4_pos.le).trans_eq
      (mul_div_cancel₀ _ h1m4_pos.ne')
  refine ⟨c, hc_pos, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [permMaxConc_zero]; simp
    · by_cases hnN : n ≤ N
      · have hn_mem : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hnN⟩
        have hc_n : c ≤ baseDecay n := (min_le_left _ _).trans (Finset.inf'_le baseDecay hn_mem)
        have hcn : c * (n : ℝ) ≤ -Real.log (max (permMaxConc p n) (1 / 2)) :=
          (le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n))).mp hc_n
        have hm0 : 0 < max (permMaxConc p n) (1 / 2) :=
          lt_of_lt_of_le (by norm_num) (le_max_right _ _)
        calc
          permMaxConc p n ≤ max (permMaxConc p n) (1 / 2) := le_max_left _ _
          _ = Real.exp (Real.log (max (permMaxConc p n) (1 / 2))) := (Real.exp_log hm0).symm
          _ ≤ Real.exp (-c * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      · have hn_gt : N < n := Nat.lt_of_not_ge hnN
        have htn : t ≤ n := hN_t.trans hn_gt.le
        have hN₀n : N₀ ≤ n := hN_N₀.trans hn_gt.le
        have hrec := hbd hN₀n
        have h_sub_le (s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ n) :
            p ^ s * permMaxConc p (n - s) ≤ r ^ s * Real.exp (-c * (n : ℝ)) := by
          have ih_s : permMaxConc p (n - s) ≤ Real.exp (-c * ((n - s : ℕ) : ℝ)) :=
            ih (n - s) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) hs1)
          have hcast : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hs
          have hexp_split : Real.exp (-c * ((n - s : ℕ) : ℝ)) =
              Real.exp (c * (s : ℝ)) * Real.exp (-c * (n : ℝ)) := by
            rw [hcast, ← Real.exp_add]; congr 1; ring
          have hpr : p * Real.exp c ≤ r := by
            calc
              p * Real.exp c ≤ p * r⁻¹ := mul_le_mul_of_nonneg_left hc_exp_r hp₀.le
              _ = (r * r) * r⁻¹ := by rw [hr_sq]
              _ = r := by rw [mul_assoc, mul_inv_cancel₀ hr0.ne', mul_one]
          have hpow_le : p ^ s * Real.exp (c * (s : ℝ)) ≤ r ^ s := by
            rw [show c * (s : ℝ) = (s : ℕ) • c by rw [nsmul_eq_mul, mul_comm],
              Real.exp_nsmul, ← mul_pow]
            exact pow_le_pow_left₀ (mul_nonneg hp₀.le (Real.exp_pos _).le) hpr s
          calc
            p ^ s * permMaxConc p (n - s)
                ≤ p ^ s * (Real.exp (c * (s : ℝ)) * Real.exp (-c * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left (ih_s.trans_eq hexp_split) (pow_nonneg hp₀.le s)
            _ = (p ^ s * Real.exp (c * (s : ℝ))) * Real.exp (-c * (n : ℝ)) := by ring
            _ ≤ r ^ s * Real.exp (-c * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
        have hterm_delta : Real.exp (-δ * (n : ℝ)) ≤ μ₀ * Real.exp (-c * (n : ℝ)) := by
          have h1 : Real.exp (-δ * (n : ℝ)) =
              Real.exp (-(δ - c) * (n : ℝ)) * Real.exp (-c * (n : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          have h2 : -(δ - c) * (n : ℝ) ≤ -δ * (N : ℝ) / 2 := by
            have hnN_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gt.le
            have hdc : δ / 2 ≤ δ - c := by linarith
            nlinarith
          rw [h1]
          exact mul_le_mul_of_nonneg_right
            ((Real.exp_le_exp.mpr h2).trans hN_exp) (Real.exp_pos _).le
        have hterm_tau :
            (1 + ε) * tau p * permMaxConc p (n - t) ≤ (1 - 3 * μ₀) * Real.exp (-c * (n : ℝ)) := by
          have ih_t := ih (n - t) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) ht1)
          have hcast : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub htn
          have hexp_split : Real.exp (-c * ((n - t : ℕ) : ℝ)) =
              Real.exp (c * (t : ℝ)) * Real.exp (-c * (n : ℝ)) := by
            rw [hcast, ← Real.exp_add]; congr 1; ring
          calc
            (1 + ε) * tau p * permMaxConc p (n - t)
                ≤ (1 - 4 * μ₀) * (Real.exp (c * (t : ℝ)) * Real.exp (-c * (n : ℝ))) :=
              mul_le_mul hε_tau (ih_t.trans_eq hexp_split) (permMaxConc_nonneg _ _) h1m4_pos.le
            _ = ((1 - 4 * μ₀) * Real.exp (c * (t : ℝ))) * Real.exp (-c * (n : ℝ)) := by ring
            _ ≤ (1 - 3 * μ₀) * Real.exp (-c * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hc_t_bd (Real.exp_pos _).le
        have hsum1_bd : ∑ s ∈ Finset.Icc 1 t, p ^ s * permMaxConc p (n - s) ≤
            (∑ s ∈ Finset.Icc 1 t, r ^ s) * Real.exp (-c * (n : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun s hs ↦
            h_sub_le s (Finset.mem_Icc.mp hs).1 ((Finset.mem_Icc.mp hs).2.trans htn)
        have hsum2_bd : ∑ s ∈ Finset.Icc (t + 1) n, p ^ s * permMaxConc p (n - s) ≤
            (∑ s ∈ Finset.Icc (t + 1) n, r ^ s) * Real.exp (-c * (n : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun s hs ↦
            h_sub_le s (by have := (Finset.mem_Icc.mp hs).1; omega) (Finset.mem_Icc.mp hs).2
        have hsplit_geom :
            ε * ∑ s ∈ Finset.Icc 1 t, r ^ s + (1 + ε) * ∑ s ∈ Finset.Icc (t + 1) n, r ^ s =
              ε * ∑ s ∈ Finset.Icc 1 n, r ^ s + ∑ s ∈ Finset.Icc (t + 1) n, r ^ s := by
          have hdisj : Disjoint (Finset.Icc 1 t) (Finset.Icc (t + 1) n) :=
            Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
              have := (Finset.mem_Icc.mp hs1).2; have := (Finset.mem_Icc.mp hs2).1; omega
          have hunion : Finset.Icc 1 t ∪ Finset.Icc (t + 1) n = Finset.Icc 1 n := by
            ext s; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          have hsum_union : ∑ s ∈ Finset.Icc 1 t, r ^ s + ∑ s ∈ Finset.Icc (t + 1) n, r ^ s =
              ∑ s ∈ Finset.Icc 1 n, r ^ s := by
            rw [← Finset.sum_union hdisj, hunion]
          rw [← hsum_union]; ring
        have hgeom1 : ε * ∑ s ∈ Finset.Icc 1 n, r ^ s ≤ μ₀ := by
          have h1 := mul_le_mul_of_nonneg_left (geom_Icc_one_le hr0.le hr1 n) hε_pos.le
          have h2 : ε * (1 - r)⁻¹ ≤ ((1 - r) * μ₀) * (1 - r)⁻¹ :=
            mul_le_mul_of_nonneg_right hε_sqrt.le (inv_nonneg.mpr h1mr_pos.le)
          rw [mul_right_comm, mul_inv_cancel₀ h1mr_pos.ne', one_mul] at h2
          exact h1.trans h2
        have hgeom2 : ∑ s ∈ Finset.Icc (t + 1) n, r ^ s ≤ μ₀ := by
          have h1 := geom_Icc_shift_le hr0.le hr1 htn
          have h2 : r ^ t * (1 - r)⁻¹ ≤ ((1 - r) * μ₀) * (1 - r)⁻¹ :=
            mul_le_mul_of_nonneg_right hrt.le (inv_nonneg.mpr h1mr_pos.le)
          rw [mul_right_comm, mul_inv_cancel₀ h1mr_pos.ne', one_mul] at h2
          exact h1.trans h2
        calc
          permMaxConc p n
              ≤ Real.exp (-δ * (n : ℝ)) +
                  ε * ∑ s ∈ Finset.Icc 1 t, p ^ s * permMaxConc p (n - s) +
                  (1 + ε) * tau p * permMaxConc p (n - t) +
                  (1 + ε) * ∑ s ∈ Finset.Icc (t + 1) n, p ^ s * permMaxConc p (n - s) := hrec
          _ ≤ μ₀ * Real.exp (-c * (n : ℝ)) +
                ε * ((∑ s ∈ Finset.Icc 1 t, r ^ s) * Real.exp (-c * (n : ℝ))) +
                (1 - 3 * μ₀) * Real.exp (-c * (n : ℝ)) +
                (1 + ε) * ((∑ s ∈ Finset.Icc (t + 1) n, r ^ s) * Real.exp (-c * (n : ℝ))) := by
              gcongr
          _ = (μ₀ + (1 - 3 * μ₀) + (ε * ∑ s ∈ Finset.Icc 1 t, r ^ s +
                (1 + ε) * ∑ s ∈ Finset.Icc (t + 1) n, r ^ s)) * Real.exp (-c * (n : ℝ)) := by ring
          _ = (μ₀ + (1 - 3 * μ₀) + (ε * ∑ s ∈ Finset.Icc 1 n, r ^ s +
                ∑ s ∈ Finset.Icc (t + 1) n, r ^ s)) * Real.exp (-c * (n : ℝ)) := by
              rw [hsplit_geom]
          _ ≤ (μ₀ + (1 - 3 * μ₀) + (μ₀ + μ₀)) * Real.exp (-c * (n : ℝ)) := by
              gcongr
          _ = Real.exp (-c * (n : ℝ)) := by ring

/-- Explicit exponential decay constant `c_p > 0` for `permMaxConc p n` when `0 < p < 1`. -/
def permExpConst (p : ℝ) : ℝ :=
  if hp : 0 < p ∧ p < 1 then (permMaxConc_exp_decay hp.1 hp.2).choose else 0

/-- Definitional unfolding of `permExpConst`. -/
theorem permExpConst_def (p : ℝ) :
    permExpConst p = if hp : 0 < p ∧ p < 1 then (permMaxConc_exp_decay hp.1 hp.2).choose else 0 :=
  by rfl

/-- Positivity of `permExpConst p` for `0 < p < 1`. -/
theorem permExpConst_pos {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) : 0 < permExpConst p := by
  simp only [permExpConst_def, hp₀, hp₁, and_self, ↓reduceDIte]
  exact (permMaxConc_exp_decay hp₀ hp₁).choose_spec.1

/-- Exponential decay bound `permMaxConc p n ≤ Real.exp (-permExpConst p * n)` for `0 < p < 1`. -/
theorem permMaxConc_le_exp_permExpConst {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (n : ℕ) :
    permMaxConc p n ≤ Real.exp (-permExpConst p * (n : ℝ)) := by
  simp only [permExpConst_def, hp₀, hp₁, and_self, ↓reduceDIte]
  exact (permMaxConc_exp_decay hp₀ hp₁).choose_spec.2 n

/-- Complete recursive anticoncentration bound (`thm:inductive`, `main.tex:328-334`) for all
`t : ℕ` including `t = 0`. -/
theorem inductive_bound {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
      permMaxConc p n ≤
        Real.exp (-δ * (n : ℝ)) +
          ε * ∑ s ∈ Finset.Icc 1 t, p ^ s * permMaxConc p (n - s) +
          (1 + ε) * tau p * permMaxConc p (n - t) +
          (1 + ε) * ∑ s ∈ Finset.Icc (t + 1) n, p ^ s * permMaxConc p (n - s) := by
  by_cases ht : 1 ≤ t
  · exact inductive_bound_pos hp₀ hp₁ ht hε
  · have ht0 : t = 0 := by omega
    subst ht0
    refine ⟨permExpConst p, permExpConst_pos hp₀ hp₁, 0, fun {n} _ ↦ ?_⟩
    have hdec := permMaxConc_le_exp_permExpConst hp₀ hp₁ n
    have hsum : 0 ≤ ∑ s ∈ Finset.Icc 1 n, p ^ s * permMaxConc p (n - s) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hp₀.le _) (permMaxConc_nonneg _ _)
    have htau := tau_nonneg hp₀ hp₁
    have hconc := permMaxConc_nonneg p (n - 0)
    have hterm : 0 ≤ (1 + ε) * tau p * permMaxConc p (n - 0) := by positivity
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, mul_zero,
      add_zero, zero_add]
    linarith [mul_nonneg (by linarith : 0 ≤ 1 + ε) hsum]

end ExpDecay

/-! ### 3. Main Theorem (`thm:main`), `±1` Theorem (`thm:baby-main`), and Exponential Range -/

section MainTheorems

/-- Main theorem (`thm:main`) at the explicit constant `permExpConst p`: any random `n × n` matrix
with independent entries satisfying `levyConc (A · i j) P 0 ≤ p` has permanent concentration at
most `Real.exp (-permExpConst p * n)`. -/
theorem main_theorem_at_const {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hind : ProbabilityTheory.iIndepFun (fun (idx : Fin n × Fin n) ω ↦ A ω idx.1 idx.2) P)
    (hmeas : ∀ i j, Measurable (fun ω ↦ A ω i j))
    (hconc : ∀ i j, ProbabilityTheory.levyConc (fun ω ↦ A ω i j) P 0 ≤ p) :
    ProbabilityTheory.levyConc (fun ω ↦ (A ω).permanent) P 0 ≤
      Real.exp (-permExpConst p * (n : ℝ)) := by
  let Afix : Matrix (Fin 0) (Fin (n + 0)) ℝ := fun i ↦ Fin.elim0 i
  have hAfix : hasNonzeroPermSubmatrix Afix :=
    (hasNonzeroPermSubmatrix_iff Afix).mpr
      ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, by simp [Matrix.permanent_isEmpty]⟩
  have hconcat (ω : Ω) : concatMat Afix (A ω) = A ω := by
    ext i j
    rw [concatMat_def]; simp
  have hle := le_permMaxConc_of_iIndepFun hAfix (A_rand := A) hind hmeas hconc
  simp_rw [hconcat] at hle
  exact hle.trans (permMaxConc_le_exp_permExpConst hp₀ hp₁ n)

/-- Main theorem (`thm:main`, `main.tex:240-247`): for any `0 < p < 1`, there exists `c > 0`
such that every `n × n` random matrix with independent entries satisfying `Q[A_{ij}] ≤ p` obeys
`Q[per(A)] ≤ exp (-c * n)`. -/
theorem main_theorem {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∃ c > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {n : ℕ} (A : Ω → Matrix (Fin n) (Fin n) ℝ),
      ProbabilityTheory.iIndepFun (fun (idx : Fin n × Fin n) ω ↦ A ω idx.1 idx.2) P →
      (∀ i j, Measurable (fun ω ↦ A ω i j)) →
      (∀ i j, ProbabilityTheory.levyConc (fun ω ↦ A ω i j) P 0 ≤ p) →
      ProbabilityTheory.levyConc (fun ω ↦ (A ω).permanent) P 0 ≤ Real.exp (-c * (n : ℝ)) := by
  refine ⟨permExpConst p, permExpConst_pos hp₀ hp₁, ?_⟩
  intro Ω _ P _ n A hind hmeas hconc
  exact main_theorem_at_const hp₀ hp₁ P A hind hmeas hconc

private def twoPointLaw (a b : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b

private lemma isProbabilityMeasure_twoPointLaw (a b : ℝ) :
    IsProbabilityMeasure (twoPointLaw a b) := by
  refine ⟨?_⟩
  simp only [twoPointLaw, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [ENNReal.add_halves]

private lemma twoPointLaw_pair_eq_one (a b : ℝ) :
    twoPointLaw a b ({a, b} : Set ℝ) = 1 := by
  have := isProbabilityMeasure_twoPointLaw a b
  have h1 : (twoPointLaw a b) ({a, b} : Set ℝ) = (twoPointLaw a b) Set.univ := by
    simp [twoPointLaw]
  rw [h1, measure_univ]

private lemma levyConc_twoPointLaw_le_half {a b : ℝ} (hab : a ≠ b) :
    ProbabilityTheory.levyConc id (twoPointLaw a b) 0 ≤ 1 / 2 := by
  have := isProbabilityMeasure_twoPointLaw a b
  refine ProbabilityTheory.levyConc_zero_le_of_forall fun x ↦ ?_
  rw [measureReal_def]
  have hsub : (twoPointLaw a b) {ω | ω = x} ≤ ENNReal.ofReal (1 / 2) := by
    simp only [twoPointLaw, add_apply, smul_apply, smul_eq_mul]
    rw [show {ω : ℝ | ω = x} = {x} from rfl,
      Measure.dirac_apply' _ (measurableSet_singleton x),
      Measure.dirac_apply' _ (measurableSet_singleton x)]
    by_cases hxa : a = x
    · have hxb : b ≠ x := fun h ↦ hab (hxa.trans h.symm)
      simp [hxa, hxb]
    · by_cases hxb : b = x
      · simp [hxa, hxb]
      · simp [hxa, hxb]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hsub

/-- Uniform `±1` entry probability measure `(1 / 2) δ₁ + (1 / 2) δ₋₁`. -/
def signEntryLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

/-- Definitional unfolding of `signEntryLaw`. -/
theorem signEntryLaw_def :
    signEntryLaw = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) :=
  by rfl

/-- `signEntryLaw` equals `TauCeti.Probability.rademacherMeasure`. -/
theorem signEntryLaw_eq_rademacherMeasure :
    signEntryLaw = TauCeti.Probability.rademacherMeasure := by
  rw [signEntryLaw_def, TauCeti.Probability.rademacherMeasure_eq, add_comm]
  congr 1 <;> congr 1 <;> norm_num

/-- `signEntryLaw` is a probability measure. -/
theorem isProbabilityMeasure_signEntryLaw : IsProbabilityMeasure signEntryLaw :=
  isProbabilityMeasure_twoPointLaw 1 (-1)

/-- Point concentration of `signEntryLaw` is `1 / 2`. -/
theorem levyConc_signEntryLaw : ProbabilityTheory.levyConc id signEntryLaw 0 = 1 / 2 := by
  have := isProbabilityMeasure_signEntryLaw
  refine le_antisymm (levyConc_twoPointLaw_le_half (by norm_num)) ?_
  have hpt := ProbabilityTheory.measureReal_eq_le_levyConc_zero id signEntryLaw 1
  dsimp only [id_eq] at hpt
  have h1 : signEntryLaw {ω : ℝ | ω = 1} = (1 / 2 : ℝ≥0∞) := by
    simp [signEntryLaw_def, show (-1 : ℝ) ≠ 1 by norm_num]
  rw [measureReal_def, h1, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hpt
  exact hpt

/-- Canonical law on `Matrix (Fin n) (Fin n) ℝ` of independent uniform `±1` entries. -/
def uniformSignMatLaw (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (Measure.pi fun _ : Fin n × Fin n ↦ signEntryLaw).map
    (fun (f : Fin n × Fin n → ℝ) ↦ Matrix.of fun i j ↦ f (i, j))

/-- Definitional unfolding of `uniformSignMatLaw`. -/
theorem uniformSignMatLaw_def (n : ℕ) :
    uniformSignMatLaw n =
      (Measure.pi fun _ : Fin n × Fin n ↦ signEntryLaw).map
        (fun (f : Fin n × Fin n → ℝ) ↦ Matrix.of fun i j ↦ f (i, j)) := by rfl

/-- `uniformSignMatLaw n` is a probability measure. -/
theorem isProbabilityMeasure_uniformSignMatLaw (n : ℕ) :
    IsProbabilityMeasure (uniformSignMatLaw n) := by
  have := isProbabilityMeasure_signEntryLaw
  rw [uniformSignMatLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)).aemeasurable).mpr
    inferInstance

/-- `uniformSignMatLaw n` equals the pushforward of the uniform measure on `Fin n → Fin n → Bool`
along `B ↦ Matrix.of (fun i j ↦ if B i j then 1 else -1)`. -/
theorem uniformSignMatLaw_eq_map_bool (n : ℕ) :
    uniformSignMatLaw n =
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Fin n → Bool))).map
        (fun (B : Fin n → Fin n → Bool) ↦ Matrix.of fun i j ↦ if B i j then (1 : ℝ) else -1) := by
  let coin : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hcoin_prob : IsProbabilityMeasure coin := by
    refine ⟨?_⟩
    simp only [coin, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [ENNReal.add_halves]
  let val : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hval_meas : Measurable val := measurable_of_countable val
  have hcoin_map : coin.map val = signEntryLaw := by
    rw [Measure.map_add _ _ hval_meas, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hval_meas true, Measure.map_dirac' hval_meas false, signEntryLaw_def]
    · simp [val]
    · exact hval_meas.aemeasurable
    · exact hval_meas.aemeasurable
  let unif := Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Fin n → Bool))
  let flat : (Fin n → Fin n → Bool) → (Fin n × Fin n → Bool) := fun B idx ↦ B idx.1 idx.2
  have hflat_meas : Measurable flat := measurable_of_countable flat
  have hpi_coin : Measure.pi (fun _ : Fin n × Fin n ↦ coin) = unif.map flat := by
    refine Measure.ext_of_singleton fun f ↦ ?_
    have hf_sing : ({f} : Set (Fin n × Fin n → Bool)) = Set.univ.pi fun idx ↦ {f idx} := by
      ext g; simp [funext_iff]
    rw [hf_sing, Measure.pi_pi]
    have hcoin_sing (b : Bool) : coin {b} = (1 / 2 : ℝ≥0∞) := by
      cases b <;> simp [coin, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp_rw [hcoin_sing, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hmap_sing : (unif.map flat) (Set.univ.pi fun idx ↦ {f idx}) =
        unif {B | ∀ idx, B idx.1 idx.2 = f idx} := by
      rw [Measure.map_apply hflat_meas (MeasurableSet.pi Set.countable_univ fun _ _ ↦
        measurableSet_singleton _)]
      congr 1; ext B; simp [flat]
    rw [hmap_sing]
    let B₀ : Fin n → Fin n → Bool := fun i j ↦ f (i, j)
    have hset : {B : Fin n → Fin n → Bool | ∀ idx : Fin n × Fin n, B idx.1 idx.2 = f idx} =
        {B₀} := by
      ext B; simp only [mem_ofPred_eq, mem_singleton_iff, B₀, funext_iff, Prod.forall]
    rw [hset, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ B₀),
      Finset.card_univ, Fintype.card_pi, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [one_div, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  let lift : (Fin n × Fin n → Bool) → (Fin n × Fin n → ℝ) := fun f idx ↦ val (f idx)
  let pack : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun f ↦ Matrix.of fun i j ↦ f (i, j)
  have hpack_meas : Measurable pack :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
  have hlift_meas : Measurable lift :=
    Measurable.of_eval fun idx ↦ hval_meas.comp (measurable_pi_apply idx)
  have hpi_map : (Measure.pi fun _ : Fin n × Fin n ↦ coin).map lift =
      Measure.pi fun _ : Fin n × Fin n ↦ signEntryLaw := by
    rw [show lift = fun f idx ↦ val (f idx) from rfl,
      Measure.pi_map_pi fun _ ↦ hval_meas.aemeasurable]
    simp_rw [hcoin_map]
  rw [uniformSignMatLaw_def, ← hpi_map, hpi_coin,
    Measure.map_map hpack_meas hlift_meas, Measure.map_map (hpack_meas.comp hlift_meas) hflat_meas]
  rfl

/-- Explicit-constant form of `thm:baby-main` for the canonical law `uniformSignMatLaw n`. -/
theorem baby_main_theorem_uniformSignMatLaw (n : ℕ) (x : ℝ) :
    (uniformSignMatLaw n).real {A : Matrix (Fin n) (Fin n) ℝ | A.permanent = x} ≤
      Real.exp (-permExpConst (1 / 2) * (n : ℝ)) := by
  let P : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ ↦ signEntryLaw
  have := isProbabilityMeasure_signEntryLaw
  let A : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ Matrix.of fun i j ↦ ω (i, j)
  have hA_meas : Measurable A :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
  have hind : ProbabilityTheory.iIndepFun (fun (idx : Fin n × Fin n) ω ↦ A ω idx.1 idx.2) P :=
    ProbabilityTheory.iIndepFun_pi fun idx ↦ aemeasurable_id
  have hmeas : ∀ i j, Measurable (fun ω ↦ A ω i j) := fun i j ↦ measurable_pi_apply (i, j)
  have hconc : ∀ i j, ProbabilityTheory.levyConc (fun ω ↦ A ω i j) P 0 ≤ 1 / 2 := fun i j ↦ by
    have mp := measurePreserving_eval (fun _ : Fin n × Fin n ↦ signEntryLaw) (i, j)
    have hmap : P.map (fun ω ↦ A ω i j) = signEntryLaw := mp.map_eq
    rw [← ProbabilityTheory.levyConc_zero_id_map (hmeas i j).aemeasurable, hmap,
      levyConc_signEntryLaw]
  have hmain := main_theorem_at_const (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) P A hind hmeas hconc
  have hpt := (ProbabilityTheory.measureReal_eq_le_levyConc_zero
    (fun ω ↦ (A ω).permanent) P x).trans hmain
  have hperm_meas : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.permanent) := by
    change Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
      ∑ σ : Equiv.Perm (Fin n), ∏ i, M (σ i) i
    exact Finset.measurable_sum _ fun σ _ ↦ Finset.measurable_prod _ fun i _ ↦
      Matrix.measurable_apply
  have heq : (uniformSignMatLaw n).real {M : Matrix (Fin n) (Fin n) ℝ | M.permanent = x} =
      P.real {ω | (A ω).permanent = x} := by
    rw [uniformSignMatLaw_def, measureReal_def, measureReal_def, Measure.map_apply hA_meas]
    · rfl
    · exact (measurableSet_singleton x).preimage hperm_meas
  exact heq ▸ hpt

/-- Existential uniform `±1` theorem (`thm:baby-main`, `main.tex:219-222`): for any random
`n × n` matrix with independent uniform `±1` entries, `Pr[per(A) = x] ≤ exp (-c * n)`. -/
theorem baby_main_theorem :
    ∃ c > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {n : ℕ} (A : Ω → Matrix (Fin n) (Fin n) ℝ),
      ProbabilityTheory.iIndepFun (fun (idx : Fin n × Fin n) ω ↦ A ω idx.1 idx.2) P →
      (∀ i j, Measurable (fun ω ↦ A ω i j)) →
      (∀ i j, P.map (fun ω ↦ A ω i j) = signEntryLaw) →
      ∀ x : ℝ, P.real {ω | (A ω).permanent = x} ≤ Real.exp (-c * (n : ℝ)) := by
  refine ⟨permExpConst (1 / 2), permExpConst_pos (by norm_num) (by norm_num), ?_⟩
  intro Ω _ P _ n A hind hmeas hlaw x
  have hconc : ∀ i j, ProbabilityTheory.levyConc (fun ω ↦ A ω i j) P 0 ≤ 1 / 2 := fun i j ↦ by
    rw [← ProbabilityTheory.levyConc_zero_id_map (hmeas i j).aemeasurable, hlaw i j,
      levyConc_signEntryLaw]
  have hmain := main_theorem_at_const (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) P A hind hmeas hconc
  exact (ProbabilityTheory.measureReal_eq_le_levyConc_zero (fun ω ↦ (A ω).permanent) P x).trans
    hmain

/-- Permanent range `Φ_S(n)` (`main.tex:251`): all permanents of `n × n` matrices with entries in
`S`. -/
def permRange (S : Set ℝ) (n : ℕ) : Set ℝ :=
  {x : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, A i j ∈ S) ∧ A.permanent = x}

/-- Definitional unfolding of `permRange`. -/
theorem permRange_def (S : Set ℝ) (n : ℕ) :
    permRange S n =
      {x : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, A i j ∈ S) ∧ A.permanent = x} := by rfl

/-- Membership characterization for `permRange`. -/
@[simp] theorem mem_permRange_iff (S : Set ℝ) (n : ℕ) (x : ℝ) :
    x ∈ permRange S n ↔
      ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, A i j ∈ S) ∧ A.permanent = x := by rfl

/-- Exponential lower bound on the permanent range (`cor:exponential-range`, `main.tex:254-257`):
for any `S ⊆ ℝ` with `2 ≤ S.encard` and `c := permExpConst (1 / 2)`, `permRange S n` contains a
finset of size at least `exp (c * n)`, and consequently satisfies both `Infinite ∨ exp(cn) ≤ ncard`
and `ENNReal.ofReal (exp (c * n)) ≤ encard`. -/
theorem exponential_range {S : Set ℝ} (hS : 2 ≤ S.encard) (n : ℕ) :
    (∃ F : Finset ℝ, (↑F : Set ℝ) ⊆ permRange S n ∧
      Real.exp (permExpConst (1 / 2) * (n : ℝ)) ≤ (F.card : ℝ)) ∧
    ((permRange S n).Infinite ∨
      Real.exp (permExpConst (1 / 2) * (n : ℝ)) ≤ ((permRange S n).ncard : ℝ)) ∧
    ENNReal.ofReal (Real.exp (permExpConst (1 / 2) * (n : ℝ))) ≤
      ((permRange S n).encard : ℝ≥0∞) := by
  have h1lt : 1 < S.encard := lt_of_lt_of_le (by norm_num) hS
  obtain ⟨a, b, ha, hb, hab⟩ := Set.one_lt_encard_iff.mp h1lt
  let matOfBool : (Fin n → Fin n → Bool) → Matrix (Fin n) (Fin n) ℝ :=
    fun B ↦ Matrix.of fun i j ↦ if B i j then a else b
  let F : Finset ℝ := Finset.univ.image fun B ↦ (matOfBool B).permanent
  have hF_sub : (↑F : Set ℝ) ⊆ permRange S n := by
    intro x hx
    rcases Finset.mem_coe.mp hx |> Finset.mem_image.mp with ⟨B, _, rfl⟩
    refine ⟨matOfBool B, fun i j ↦ ?_, rfl⟩
    dsimp [matOfBool]; split_ifs <;> [exact ha; exact hb]
  let P : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ ↦ twoPointLaw a b
  have : IsProbabilityMeasure (twoPointLaw a b) := isProbabilityMeasure_twoPointLaw a b
  let A : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ Matrix.of fun i j ↦ ω (i, j)
  have hind : ProbabilityTheory.iIndepFun (fun (idx : Fin n × Fin n) ω ↦ A ω idx.1 idx.2) P :=
    ProbabilityTheory.iIndepFun_pi fun idx ↦ aemeasurable_id
  have hmeas : ∀ i j, Measurable (fun ω ↦ A ω i j) := fun i j ↦ measurable_pi_apply (i, j)
  have hconc : ∀ i j, ProbabilityTheory.levyConc (fun ω ↦ A ω i j) P 0 ≤ 1 / 2 := fun i j ↦ by
    have mp := measurePreserving_eval (fun _ : Fin n × Fin n ↦ twoPointLaw a b) (i, j)
    have hmap : P.map (fun ω ↦ A ω i j) = twoPointLaw a b := mp.map_eq
    rw [← ProbabilityTheory.levyConc_zero_id_map (hmeas i j).aemeasurable, hmap]
    exact levyConc_twoPointLaw_le_half hab
  have hmain := main_theorem_at_const (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) P A hind hmeas hconc
  let c : ℝ := permExpConst (1 / 2)
  have hpt (x : ℝ) : P.real {ω | (A ω).permanent = x} ≤ Real.exp (-c * (n : ℝ)) :=
    (ProbabilityTheory.measureReal_eq_le_levyConc_zero (fun ω ↦ (A ω).permanent) P x).trans hmain
  have hbox_prob : P (Set.univ.pi fun _ : Fin n × Fin n ↦ ({a, b} : Set ℝ)) = 1 := by
    rw [Measure.pi_pi, Finset.prod_eq_one fun _ _ ↦ twoPointLaw_pair_eq_one a b]
  have hbox_sub : Set.univ.pi (fun _ : Fin n × Fin n ↦ ({a, b} : Set ℝ)) ⊆
      ⋃ x ∈ F, {ω | (A ω).permanent = x} := by
    intro ω hω
    let B : Fin n → Fin n → Bool := fun i j ↦ decide (ω (i, j) = a)
    have hperm_eq : (A ω).permanent = (matOfBool B).permanent := by
      congr 1; ext i j
      have hij : ω (i, j) = a ∨ ω (i, j) = b := by
        simpa using hω (i, j) (Set.mem_univ _)
      dsimp [A, matOfBool, B]
      rcases hij with h | h
      · simp [h]
      · simp [h, hab.symm]
    refine Set.mem_iUnion₂.mpr ⟨(matOfBool B).permanent,
      Finset.mem_image.mpr ⟨B, Finset.mem_univ B, rfl⟩, hperm_eq⟩
  have hsum_ge : 1 ≤ ∑ x ∈ F, P.real {ω | (A ω).permanent = x} := by
    have h1 : (1 : ℝ) = P.real (Set.univ.pi fun _ : Fin n × Fin n ↦ ({a, b} : Set ℝ)) := by
      rw [measureReal_def, hbox_prob, ENNReal.toReal_one]
    rw [h1]
    exact (measureReal_mono hbox_sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have hcard_ge : Real.exp (c * (n : ℝ)) ≤ (F.card : ℝ) := by
    have h2 :
        ∑ x ∈ F, P.real {ω | (A ω).permanent = x} ≤ (F.card : ℝ) * Real.exp (-c * (n : ℝ)) :=
      (Finset.sum_le_card_nsmul F _ _ fun x _ ↦ hpt x).trans_eq (nsmul_eq_mul _ _)
    have h3 : 1 ≤ (F.card : ℝ) * Real.exp (-c * (n : ℝ)) := hsum_ge.trans h2
    calc
      Real.exp (c * (n : ℝ)) = 1 * Real.exp (c * (n : ℝ)) := (one_mul _).symm
      _ ≤ ((F.card : ℝ) * Real.exp (-c * (n : ℝ))) * Real.exp (c * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = (F.card : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, show -c * (n : ℝ) + c * (n : ℝ) = 0 by ring,
          Real.exp_zero, mul_one]
  refine ⟨⟨F, hF_sub, hcard_ge⟩, ?_, ?_⟩
  · by_cases hinf : (permRange S n).Infinite
    · exact Or.inl hinf
    · right
      have hfin : (permRange S n).Finite := Set.not_infinite.mp hinf
      have hle : F.card ≤ (permRange S n).ncard := by
        rw [← Set.ncard_coe_finset F]
        exact Set.ncard_le_ncard hF_sub hfin
      exact hcard_ge.trans (Nat.cast_le.mpr hle)
  · by_cases hinf : (permRange S n).Infinite
    · rw [Set.Infinite.encard_eq hinf]; simp
    · have hle : (F.card : ℕ∞) ≤ (permRange S n).encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard F]
        exact Set.encard_le_encard hF_sub
      have hle_enn : (F.card : ℝ≥0∞) ≤ ((permRange S n).encard : ℝ≥0∞) :=
        ENat.toENNReal_mono hle
      exact (ENNReal.ofReal_le_ofReal hcard_ge).trans
        (by simpa [ENNReal.ofReal_natCast] using hle_enn)

/-- Finite-range specialization of `exponential_range`: when `permRange S n` is finite (for
instance `S = {-1, 1}`), `Real.exp (permExpConst (1 / 2) * n) ≤ (permRange S n).ncard`. -/
theorem exponential_range_finite {S : Set ℝ} (hS : 2 ≤ S.encard) (n : ℕ)
    (hfin : (permRange S n).Finite) :
    Real.exp (permExpConst (1 / 2) * (n : ℝ)) ≤ ((permRange S n).ncard : ℝ) :=
  (exponential_range hS n).2.1.resolve_left (Set.not_infinite.mpr hfin)

end MainTheorems

/-! ### 4. Non-Vacuity Witness -/

section NonVacuity

/-- Joint non-vacuity witness on `uniformSignMatLaw 2` (`n = 2`, `p = 1 / 2`, `S = {-1, 1}`): all
hypotheses and conclusions of `main_theorem`, `baby_main_theorem`, and `exponential_range` hold
jointly on a non-degenerate ensemble. -/
theorem main_theorem_nonvacuity_witness :
    0 < permExpConst (1 / 2) ∧
    IsProbabilityMeasure (uniformSignMatLaw 2) ∧
    (∀ x : ℝ, (uniformSignMatLaw 2).real {A : Matrix (Fin 2) (Fin 2) ℝ | A.permanent = x} ≤
      Real.exp (-permExpConst (1 / 2) * (2 : ℝ))) ∧
    (2 : ℕ∞) ≤ ({(-1 : ℝ), 1} : Set ℝ).encard ∧
    (permRange {(-1 : ℝ), 1} 2).Finite ∧
    Real.exp (permExpConst (1 / 2) * (2 : ℝ)) ≤ ((permRange {(-1 : ℝ), 1} 2).ncard : ℝ) := by
  have hS : (2 : ℕ∞) ≤ ({(-1 : ℝ), 1} : Set ℝ).encard := by
    rw [Set.encard_pair (by norm_num)]
  have hfin : (permRange {(-1 : ℝ), 1} 2).Finite := by
    refine ((Finset.univ : Finset (Fin 2 → Fin 2 → Bool)).image
      fun B ↦ (Matrix.of fun i j ↦ if B i j then (1 : ℝ) else -1).permanent).finite_toSet.subset ?_
    rintro x ⟨A, hA, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun i j ↦ decide (A i j = 1),
      Finset.mem_univ _, ?_⟩)
    congr 1; ext i j
    have hij : A i j = -1 ∨ A i j = 1 := by simpa using hA i j
    rcases hij with h | h <;> simp [h, show (-1 : ℝ) ≠ 1 by norm_num]
  refine ⟨permExpConst_pos (by norm_num) (by norm_num),
    isProbabilityMeasure_uniformSignMatLaw 2,
    fun x ↦ baby_main_theorem_uniformSignMatLaw 2 x,
    hS, hfin, exponential_range_finite hS 2 hfin⟩

end NonVacuity

end Papers.arxiv_2509_22577
